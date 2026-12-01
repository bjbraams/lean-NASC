module

public import NASC.Conditioning
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Matrix.Triangular
/-!
# Eigenvalue and singular value computations

Schur and singular value factorizations, power and Rayleigh quotient iterations, the QR
algorithm, Hessenberg reduction and shifted QR steps, backward error of unitary reductions,
Arnoldi and Lanczos (Kaniel–Paige–Saad), Golub–Kahan bidiagonalization, Keldysh's theorem and
block companion linearizations of matrix polynomials. The singular value factorization uses
TauCeti’s rectangular operator decomposition. Shifted QR uses TauCeti’s diagonal formula
for the inverse of an upper triangular matrix. The Arnoldi frame uses Mathlib's
normalized Gram–Schmidt construction. Gap numbers refer to section 4 of `GAPS.md`.

## Notation

* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`.
* `hA.eigenvalues₀` lists the eigenvalues of a Hermitian matrix in decreasing order, from zero.

## Main definitions

* `powerStep`, `IsQRIteration`, `accumulatedQ`, `accumulatedR`, `IsUnreducedHessenberg`,
  `krylovSubmodule`, `blockCompanionPencil`.

## Main results

* `exists_schur_of_roots`, `exists_unitary_conjTranspose_mul_eq_singularValueDiagonal`.
* `exists_phase_norm_powerStep_iterate_sub_le` (power method),
  `exists_norm_rayleighQuotientStep_sub_le_cube` (Rayleigh quotient iteration).
* `IsQRIteration.eq_conjTranspose_mul_mul`, `IsQRIteration.pow_eq_mul_accumulatedR`,
  `IsQRIteration.exists_tendsto_conjTranspose_mul`: the QR algorithm.
* `exists_unitary_conjTranspose_mul_upperHessenberg` in
  `NASC.EigenvalueMethods.Hessenberg`, `IsUnreducedHessenberg.shifted_qr_step`.
* `norm_conjTranspose_mul_sub_le_of_reductions`, `exists_arnoldiFrame`, `kaniel_paige_saad`,
  `exists_unitary_conjTranspose_mul_bidiagonal` in `NASC.EigenvalueMethods.Hessenberg`.
* `exists_analyticOnNhd_sub_inv_pole_of_simple_eigenvalue` (Keldysh),
  `det_blockCompanionPencil`, `blockCompanionPencil_mulVec_eq_zero_iff`.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter Matrix Polynomial

/-- The equivalence `Fin (n + 1) ≃ Fin 1 ⊕ Fin n` sending `0` to the left summand and
`i.succ` to the right summand. -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv x := by
    cases x with
    | inl i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
    | inr i => rfl

@[simp] lemma finSuccSumEquiv_zero (n : ℕ) : finSuccSumEquiv n 0 = Sum.inl 0 := by
  simp [finSuccSumEquiv]

@[simp] lemma finSuccSumEquiv_succ (n : ℕ) (i : Fin n) :
    finSuccSumEquiv n i.succ = Sum.inr i := by
  simp [finSuccSumEquiv]

@[simp] lemma finSuccSumEquiv_symm_inl (n : ℕ) (i : Fin 1) :
    (finSuccSumEquiv n).symm (Sum.inl i) = 0 := by
  simp [finSuccSumEquiv]

@[simp] lemma finSuccSumEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (finSuccSumEquiv n).symm (Sum.inr i) = i.succ := by
  simp [finSuccSumEquiv]

/-- The characteristic polynomial of a one-by-one matrix is the linear factor of its entry. -/
lemma charpoly_fin_one {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.charpoly = X - C (A 0 0) := by
  rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq]

/-- A vanishing lower-left block multiplies the characteristic polynomials of the diagonal
blocks. -/
lemma charpoly_toBlocks₂₂_of_toBlocks₂₁_eq_zero {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.toBlocks₂₁ = 0) :
    M.charpoly = M.toBlocks₁₁.charpoly * M.toBlocks₂₂.charpoly := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [h, charpoly_fromBlocks_zero₂₁]

/-- A scalar leading block and an upper-triangular trailing block reindex to an upper-triangular
matrix on `Fin (n + 1)`, with the same diagonal. -/
lemma isUpperTriangular_reindex_finSuccSumEquiv {R : Type*} [CommRing R] {n : ℕ} (a : R)
    (row : Matrix (Fin 1) (Fin n) R) {D : Matrix (Fin n) (Fin n) R}
    (hD : D.IsUpperTriangular)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : M = (fromBlocks (of fun _ _ : Fin 1 => a) row (0 : Matrix (Fin n) (Fin 1) R) D).reindex
      (finSuccSumEquiv n).symm (finSuccSumEquiv n).symm) :
    M.IsUpperTriangular ∧ M 0 0 = a ∧ ∀ i : Fin n, M i.succ i.succ = D i i := by
  have hApply (i j : Fin (n + 1)) :
      M i j = fromBlocks (of fun _ _ : Fin 1 => a) row 0 D
        (finSuccSumEquiv n i) (finSuccSumEquiv n j) := by
    simp [hM, reindex_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hApply]
    cases hEi : finSuccSumEquiv n i with
    | inl i1 =>
      cases hEj : finSuccSumEquiv n j with
      | inl j1 =>
        have hi : i = 0 := by simpa using congrArg (finSuccSumEquiv n).symm hEi
        have hj : j = 0 := by simpa using congrArg (finSuccSumEquiv n).symm hEj
        simp [hi, hj] at hij
      | inr j2 =>
        have hi : i = 0 := by simpa using congrArg (finSuccSumEquiv n).symm hEi
        have hj : j = j2.succ := by simpa using congrArg (finSuccSumEquiv n).symm hEj
        simp [hi, hj] at hij
    | inr i2 =>
      cases hEj : finSuccSumEquiv n j with
      | inl j1 => rfl
      | inr j2 =>
        have hi : i = i2.succ := by simpa using congrArg (finSuccSumEquiv n).symm hEi
        have hj : j = j2.succ := by simpa using congrArg (finSuccSumEquiv n).symm hEj
        have hlt : j2 < i2 := by simpa [hi, hj, Fin.succ_lt_succ_iff] using hij
        simpa [hEi, hEj] using hD hlt
  · rw [hApply]
    simp
  · intro i
    rw [hApply]
    simp

/-- **Gap 4.1.** Schur triangularization with the characteristic roots in the supplied order. -/
theorem exists_schur_of_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (eigs : Fin n → ℂ) (h : Multiset.ofList (List.ofFn eigs) = A.charpoly.roots) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
      (Uᴴ * A * U).IsUpperTriangular ∧ ∀ i, (Uᴴ * A * U) i i = eigs i := by
  induction n with
  | zero =>
    exact ⟨1, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hroot : eigs 0 ∈ A.charpoly.roots := by
      rw [← h]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨0, rfl⟩)
    have hIsRoot : A.charpoly.IsRoot (eigs 0) :=
      (mem_roots A.charpoly_monic.ne_zero).mp hroot
    have hHas : Module.End.HasEigenvalue A.toEuclideanLin (eigs 0) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
      simpa [toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin] using hIsRoot
    obtain ⟨v, hv⟩ := hHas.exists_hasEigenvector
    set u : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu_def
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.2)]
    have hu_eig : A.toEuclideanLin u = eigs 0 • u := by
      rw [hu_def, map_smul, hv.apply_eq_smul, smul_comm]
    let s : Set (Fin (n + 1)) := {0}
    have hor : Orthonormal ℂ (s.domRestrict fun i => if i = 0 then u else 0) := by
      rw [orthonormal_subsingleton_iff]
      intro i
      simp [s, Set.domRestrict, show (i : Fin (n + 1)) = 0 from i.property, hu]
    obtain ⟨b, hb⟩ := hor.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
    have hb0 : b 0 = u := by simpa [s] using hb 0 rfl
    let std := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
    let U₀ := std.toBasis.toMatrix b.toBasis
    have hU₀ : U₀ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      std.toMatrix_orthonormalBasis_mem_unitary b
    have hU₀inv : b.toBasis.toMatrix std.toBasis = U₀ᴴ := by
      have hL : U₀ᴴ * U₀ = 1 := std.toMatrix_orthonormalBasis_conjTranspose_mul_self b
      have hR : U₀ * b.toBasis.toMatrix std.toBasis = 1 :=
        std.toBasis.toMatrix_mul_toMatrix_flip b.toBasis
      calc
        b.toBasis.toMatrix std.toBasis = 1 * b.toBasis.toMatrix std.toBasis := by
          rw [Matrix.one_mul]
        _ = (U₀ᴴ * U₀) * b.toBasis.toMatrix std.toBasis := by rw [hL]
        _ = U₀ᴴ * (U₀ * b.toBasis.toMatrix std.toBasis) := by rw [Matrix.mul_assoc]
        _ = U₀ᴴ * 1 := by rw [hR]
        _ = U₀ᴴ := by rw [Matrix.mul_one]
    have hU₀def : std.toBasis.toMatrix b.toBasis = U₀ := rfl
    let S := U₀ᴴ * A * U₀
    have hS : S = A.toEuclideanLin.toMatrix b.toBasis b.toBasis := by
      have hform := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b.toBasis
        std.toBasis b.toBasis std.toBasis A.toEuclideanLin
      rw [hU₀inv, hU₀def, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin,
        ← toEuclideanLin_eq_toLin_orthonormal] at hform
      simpa [S, Matrix.mul_assoc] using hform
    have hCol (i : Fin (n + 1)) : S i 0 = if i = 0 then eigs 0 else 0 := by
      have hfu : A.toEuclideanLin (b 0) = eigs 0 • b 0 := by
        simpa [hb0] using hu_eig
      simp [hS, LinearMap.toMatrix_apply, hfu, map_smul, Finsupp.smul_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_self, PiLp.single_apply, mul_ite]
    let e := finSuccSumEquiv n
    have h21 : (S.reindex e e).toBlocks₂₁ = 0 := by
      ext i j
      simp [e, reindex_apply, toBlocks₂₁, finSuccSumEquiv_symm_inl, finSuccSumEquiv_symm_inr,
        hCol, Fin.succ_ne_zero]
    let B := (S.reindex e e).toBlocks₂₂
    have h00 : (S.reindex e e).toBlocks₁₁ 0 0 = eigs 0 := by
      simp [e, reindex_apply, toBlocks₁₁, finSuccSumEquiv_symm_inl, hCol]
    have hFac : S.charpoly = (X - C (eigs 0)) * B.charpoly := by
      rw [← charpoly_reindex e S, charpoly_toBlocks₂₂_of_toBlocks₂₁_eq_zero h21, charpoly_fin_one,
        h00]
    have hChar : A.charpoly = S.charpoly := by
      have hdet : U₀.det ≠ 0 := by
        intro hzero
        have hunit := (Matrix.det_of_mem_unitary hU₀).1
        simp [hzero] at hunit
      have hcomm : A * U₀ = U₀ * S := by
        dsimp only [S]
        rw [← Matrix.mul_assoc U₀ (U₀ᴴ * A) U₀, ← Matrix.mul_assoc U₀ U₀ᴴ A,
          ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU₀, Matrix.one_mul]
      exact charpoly_eq_of_mul_eq_mul hdet hcomm
    have hRoots : Multiset.ofList (List.ofFn fun i : Fin n => eigs i.succ) = B.charpoly.roots := by
      have hne : (X - C (eigs 0)) * B.charpoly ≠ 0 :=
        ((monic_X_sub_C (eigs 0)).mul B.charpoly_monic).ne_zero
      have hsum : S.charpoly.roots = {eigs 0} + B.charpoly.roots := by
        rw [hFac, roots_mul hne, roots_X_sub_C]
      rw [← hChar, ← h, List.ofFn_succ, ← Multiset.cons_coe, ← Multiset.singleton_add] at hsum
      exact add_left_cancel hsum
    obtain ⟨V, hV, hVtri, hVdiag⟩ := ih B (fun i => eigs i.succ) hRoots
    let Vblk := fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin n) ℂ)
      (0 : Matrix (Fin n) (Fin 1) ℂ) V
    have hVstar : Vᴴ * V = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
    have hVstar' : V * Vᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV
    have hVblk : Vblk ∈ unitary (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) := by
      rw [Unitary.mem_iff]
      constructor
      · simp only [Vblk, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one,
          conjTranspose_zero, fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul,
          Matrix.mul_zero, zero_add, add_zero, hVstar, fromBlocks_one]
      · simp only [Vblk, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one,
          conjTranspose_zero, fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul,
          Matrix.mul_zero, zero_add, add_zero, hVstar', fromBlocks_one]
    let Q := Vblk.reindex e.symm e.symm
    have hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      rw [Unitary.mem_iff]
      constructor
      · simpa [Q, coe_reindexStarAlgEquiv, map_mul, map_star, map_one] using
          congrArg (reindexStarAlgEquiv ℂ ℂ e.symm) hVblk.1
      · simpa [Q, coe_reindexStarAlgEquiv, map_mul, map_star, map_one] using
          congrArg (reindexStarAlgEquiv ℂ ℂ e.symm) hVblk.2
    have hRe : (Qᴴ * S * Q).reindex e e =
        fromBlocks (S.reindex e e).toBlocks₁₁ ((S.reindex e e).toBlocks₁₂ * V) 0
          (Vᴴ * B * V) := by
      have hQre : Q.reindex e e = Vblk := by
        simp [Q, reindex_apply, submatrix_submatrix]
      have hmul : (Qᴴ * S * Q).reindex e e =
          (Q.reindex e e)ᴴ * S.reindex e e * Q.reindex e e := by
        simp only [reindex_apply]
        rw [← submatrix_mul_equiv (Qᴴ * S) Q e.symm e.symm e.symm,
          ← submatrix_mul_equiv Qᴴ S e.symm e.symm e.symm]
        simp [conjTranspose_submatrix]
      rw [hmul, hQre]
      conv_lhs => rw [← fromBlocks_toBlocks (S.reindex e e)]
      simp only [Vblk, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
        fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        zero_add, add_zero, h21, B]
    have hR : Qᴴ * S * Q =
        ((Qᴴ * S * Q).reindex e e).reindex e.symm e.symm := by
      simp [reindex_apply, submatrix_submatrix, submatrix_id_id]
    have hBlock : Qᴴ * S * Q =
        (fromBlocks (of fun _ _ : Fin 1 => eigs 0) ((S.reindex e e).toBlocks₁₂ * V)
          (0 : Matrix (Fin n) (Fin 1) ℂ) (Vᴴ * B * V)).reindex e.symm e.symm := by
      rw [hR, hRe]
      refine congrArg (reindex e.symm e.symm) ?_
      rw [fromBlocks_inj]
      refine ⟨?_, rfl, rfl, rfl⟩
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      simp only [hi, hj, reindex_apply]
      exact h00
    have hSim : (U₀ * Q)ᴴ * A * (U₀ * Q) = Qᴴ * S * Q := by
      simp only [conjTranspose_mul, S, Matrix.mul_assoc]
    obtain ⟨hTri, hDiag0, hDiagSucc⟩ :=
      isUpperTriangular_reindex_finSuccSumEquiv (eigs 0) ((S.reindex e e).toBlocks₁₂ * V)
        (D := Vᴴ * B * V) hVtri hBlock
    refine ⟨U₀ * Q, mul_mem hU₀ hQ, ?_, ?_⟩
    · rw [hSim]
      exact hTri
    · intro i
      rw [hSim]
      induction i using Fin.cases with
      | zero => exact hDiag0
      | succ i => rw [hDiagSucc, hVdiag]

/-- **Gap 4.3.** Full singular-value decomposition over the real or complex field. -/
theorem exists_unitary_conjTranspose_mul_eq_singularValueDiagonal
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜),
      U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧ V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
      Uᴴ * A * V = singularValueDiagonal A := by
  -- TauCeti's rectangular operator SVD in the standard Euclidean bases.
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨u, v, h⟩ := A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U := u.toMatrix f.toBasis f.toBasis
  let V := v.toMatrix e.toBasis e.toBasis
  have hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) := u.toMatrix_mem_unitaryGroup f f
  have hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := v.toMatrix_mem_unitaryGroup e e
  have hu : (u : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      u.toLinearEquiv.toLinearMap := rfl
  have hv : (v : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      v.toLinearEquiv.toLinearMap := rfl
  rw [hu, hv] at h
  have hA : A = U * singularValueDiagonal A * V := by
    have hdiag : singularValueDiagonal A =
        Matrix.of (fun (j : Fin m) (i : Fin n) ↦
          if (j : ℕ) = i then (A.toEuclideanLin.singularValues i : 𝕜) else 0) := by
      ext j i
      by_cases hij : j.val = i.val <;> simp [singularValueDiagonal_apply, hij]
    rw [hdiag]
    simpa only [U, V, e, f, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis, LinearMap.toMatrix_toLin,
      Matrix.mul_assoc] using congrArg (LinearMap.toMatrix e.toBasis f.toBasis) h
  refine ⟨U, Vᴴ, hU, Unitary.star_mem hV, ?_⟩
  have h₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h₂ : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  nth_rw 1 [hA]
  rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, h₁, Matrix.one_mul,
    Matrix.mul_assoc, h₂, Matrix.mul_one]

/-- Normalize the new vector in one power iteration. When `A x = 0` the step returns `0`. -/
def powerStep {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →ₗ[𝕜] E) (x : E) : E :=
  ((‖A x‖⁻¹ : ℝ) : 𝕜) • A x

/-- A power step scales `A x` by the inverse of its norm. -/
theorem powerStep_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →ₗ[𝕜] E) (x : E) : powerStep A x = ((‖A x‖⁻¹ : ℝ) : 𝕜) • A x := (rfl)

/-- A nonzero orbit is normalized after each step, equivalently after the full power. -/
theorem powerStep_iterate_eq_inv_norm_smul_pow {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →ₗ[𝕜] E) (v : E)
    (hv : ‖v‖ = 1) (hne : ∀ k, (A ^ k) v ≠ 0) (k : ℕ) :
    (powerStep A)^[k] v = (↑‖(A ^ k) v‖⁻¹ : 𝕜) • (A ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, powerStep_def, map_smul, ← mul_apply_eq_comp,
      ← pow_succ', norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      smul_smul, ← RCLike.ofReal_mul]
    have hz : ‖(A ^ k) v‖ ≠ 0 := norm_ne_zero_iff.mpr (hne k)
    have hS : ‖(A ^ (k + 1)) v‖ ≠ 0 := norm_ne_zero_iff.mpr (hne (k + 1))
    congr 2
    field_simp

/-- Normalization changes the error from a unit vector by at most a factor of two. -/
theorem norm_normalize_sub_le_two_mul_norm_sub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {v u : E} (hv : v ≠ 0) (hu : ‖u‖ = 1) :
    ‖(↑‖v‖⁻¹ : 𝕜) • v - u‖ ≤ 2 * ‖v - u‖ := by
  let r : 𝕜 := ↑‖v‖⁻¹
  have h₀ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hdiff : ‖r • v - v‖ = |1 - ‖v‖| := by
    have hh : r • v - v = (r - 1) • v := by rw [sub_smul, one_smul]
    rw [hh, norm_smul]
    have hnorm : ‖r - 1‖ = |‖v‖⁻¹ - 1| := by
      rw [← RCLike.norm_ofReal (K := 𝕜), RCLike.ofReal_sub, RCLike.ofReal_one]
    calc
      _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [hnorm, abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ h₀, one_mul]
  calc
    _ ≤ ‖r • v - v‖ + ‖v - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      have h := abs_norm_sub_norm_le v u
      rw [hu, abs_sub_comm] at h
      linarith only [h, hdiff]

/-- The coefficient of an eigenbasis vector in a power of an endomorphism is the original
coefficient multiplied by the corresponding power of its eigenvalue. -/
theorem repr_pow_apply_of_eigenbasis {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (A : E →ₗ[𝕜] E) (B : Module.Basis ι 𝕜 E) (eigs : ι → 𝕜)
    (hB : ∀ i, A (B i) = eigs i • B i) (v : E) (k : ℕ) (i : ι) :
    B.repr ((A ^ k) v) i = eigs i ^ k * B.repr v i := by
  have hpow (j : ι) : (A ^ k) (B j) = eigs j ^ k • B j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hB, smul_smul, pow_succ]
  classical
  let e : E →ₗ[𝕜] 𝕜 := (Finsupp.lapply i).comp B.repr.toLinearMap
  have hmap : e ∘ₗ (A ^ k) = eigs i ^ k • e := by
    apply B.ext
    intro j
    simp only [LinearMap.comp_apply, e, LinearMap.smul_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, hpow, map_smul, Module.Basis.repr_self, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  exact congrFun (congrArg DFunLike.coe hmap) v

/-- If one basis coordinate is one, the distance to that basis vector is bounded
by the sum of the norms of the other terms in the basis expansion. -/
theorem norm_sub_basis_le_sum_norm_repr {𝕜 E ι : Type*} [Field 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [Fintype ι] [DecidableEq ι] (B : Module.Basis ι 𝕜 E) {v : E} {i₀ : ι}
    (h : B.repr v i₀ = 1) :
    ‖v - B i₀‖ ≤ ∑ i ∈ Finset.univ.erase i₀, ‖B.repr v i • B i‖ := by
  have he := Finset.add_sum_erase Finset.univ (fun i ↦ B.repr v i • B i) (Finset.mem_univ i₀)
  rw [B.sum_repr, h, one_smul] at he
  have ht : v - B i₀ = ∑ i ∈ Finset.univ.erase i₀, B.repr v i • B i := by
    calc
      v - B i₀ = (B i₀ + ∑ i ∈ Finset.univ.erase i₀, B.repr v i • B i) - B i₀ :=
        congrArg (fun x ↦ x - B i₀) he.symm
      _ = _ := add_sub_cancel_left _ _
  rw [ht]
  exact norm_sum_le _ _

/-- **Gap 4.4.** The normalized power method converges up to a unit phase to a dominant unit
eigenvector, at a rate fixed by the spectral ratio. The space is any normed space with an
eigenbasis indexed by a finite type. Gap 4.4 specifies a nonnegative spectral ratio smaller
than one. The finite-step estimate also follows from the eigenvalue comparisons alone. -/
theorem exists_phase_norm_powerStep_iterate_sub_le {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] (A : E →ₗ[𝕜] E)
    (B : Module.Basis ι 𝕜 E) (i₀ : ι) (eigs : ι → 𝕜) (v : E) {q : ℝ}
    (hB : ∀ i, A (B i) = eigs i • B i) (hunit : ‖B i₀‖ = 1) (hv : ‖v‖ = 1)
    (hcoord : B.repr v i₀ ≠ 0) (h₀ : eigs i₀ ≠ 0) (_hq : 0 ≤ q) (_hq' : q < 1)
    (hgap : ∀ i ≠ i₀, ‖eigs i‖ ≤ q * ‖eigs i₀‖) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∃ phase : 𝕜, ‖phase‖ = 1 ∧
      ‖(powerStep A)^[k] v‖ = 1 ∧ ‖phase • (powerStep A)^[k] v - B i₀‖ ≤ C * q ^ k := by
  classical
  let c (k : ℕ) := eigs i₀ ^ k * B.repr v i₀
  have hc (k : ℕ) : c k ≠ 0 := mul_ne_zero (pow_ne_zero _ h₀) hcoord
  have hne (k : ℕ) : (A ^ k) v ≠ 0 := fun h ↦ hc k (by
    simpa only [h, map_zero, Finsupp.zero_apply] using (repr_pow_apply_of_eigenbasis A B eigs hB
      v k i₀).symm)
  let a (i : ι) := ‖B.repr v i‖ / ‖B.repr v i₀‖ * ‖B i‖
  let C := ∑ i ∈ Finset.univ.erase i₀, a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by dsimp only [a]; positivity
  refine ⟨2 * C, by positivity, fun k ↦ ?_⟩
  let w := (c k)⁻¹ • (A ^ k) v
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero (hc k)) (hne k)
  have hcoef (i : ι) : B.repr w i = (c k)⁻¹ * (eigs i ^ k * B.repr v i) := by
    simp only [w, map_smul, Finsupp.smul_apply, smul_eq_mul,
      repr_pow_apply_of_eigenbasis A B eigs hB]
  have hnear : ‖w - B i₀‖ ≤ C * q ^ k := by
    have hhead : B.repr w i₀ = 1 := by rw [hcoef, ← (rfl : c k = _), inv_mul_cancel₀ (hc k)]
    rw [Finset.sum_mul]
    refine (norm_sub_basis_le_sum_norm_repr B hhead).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' := (Finset.mem_erase.mp hi).1
    have hratio : ‖eigs i‖ / ‖eigs i₀‖ ≤ q :=
      (div_le_iff₀ (norm_pos_iff.mpr h₀)).mpr (hgap i hi')
    have hrearrange :
        ‖B.repr w i • B i‖ = a i * (‖eigs i‖ / ‖eigs i₀‖) ^ k := by
      rw [hcoef, norm_smul, norm_mul, norm_mul, norm_inv, norm_pow]
      dsimp only [a, c]
      rw [norm_mul, norm_pow, div_pow]
      field_simp [norm_ne_zero_iff.mpr h₀, norm_ne_zero_iff.mpr hcoord]
    rw [hrearrange]
    exact mul_le_mul (le_refl _) (pow_le_pow_left₀ (by positivity) hratio _)
      (pow_nonneg (by positivity) _) (by dsimp only [a]; positivity)
  let phase : 𝕜 := (↑‖c k‖ : 𝕜) * (c k)⁻¹
  have hphase : ‖phase‖ = 1 := by
    simp only [phase, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_inv]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hc k))
  have hiter := powerStep_iterate_eq_inv_norm_smul_pow A v hv hne k
  have hunit' : ‖(powerStep A)^[k] v‖ = 1 := by
    rw [hiter, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k))]
  refine ⟨phase, hphase, hunit', ?_⟩
  have heq : phase • (powerStep A)^[k] v = (↑‖w‖⁻¹ : 𝕜) • w := by
    rw [hiter]
    simp only [w, phase, norm_smul, norm_inv, mul_inv, smul_smul,
      RCLike.ofReal_mul, inv_inv, mul_right_comm]
  rw [heq, mul_assoc]
  exact (norm_normalize_sub_le_two_mul_norm_sub hw hunit).trans
    (mul_le_mul_of_nonneg_left hnear zero_le_two)

/-- Error from unit `q` after normalizing `t • q + r`, for `t > 0` and `q` orthogonal to `r`. -/
private theorem norm_normalize_orthogonal_add_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q r : E} {t : ℝ} (hq : ‖q‖ = 1) (ht : 0 < t) (horth : inner ℝ q r = 0) :
    ‖(‖t • q + r‖⁻¹) • (t • q + r) - q‖ ≤ ‖r‖ / t + (‖r‖ / t) ^ 2 := by
  let u := t • q + r
  have hsq : ‖u‖ ^ 2 = t ^ 2 + ‖r‖ ^ 2 := by
    dsimp only [u]; rw [norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hq, mul_one]
  have hge : t ≤ ‖u‖ :=
    le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hpos : 0 < ‖u‖ := lt_of_lt_of_le ht hge
  have hdiff : (‖u‖⁻¹) • u - q = (t / ‖u‖ - 1) • q + (‖u‖⁻¹) • r := by
    dsimp only [u]; rw [smul_add, smul_smul, mul_comm, ← div_eq_mul_inv, add_sub_right_comm]
    nth_rw 3 [← one_smul ℝ q]; rw [← sub_smul]
  have hsub : ‖u‖ - t = ‖r‖ ^ 2 / (‖u‖ + t) := by rw [eq_div_iff (by positivity)]; nlinarith [hsq]
  have hden : t ^ 2 ≤ (‖u‖ + t) * ‖u‖ := by
    rw [sq, add_mul]; exact (mul_le_mul hge hge ht.le (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg ht.le (norm_nonneg _)))
  calc
    ‖(‖u‖⁻¹) • u - q‖ ≤ ‖(t / ‖u‖ - 1) • q‖ + ‖(‖u‖⁻¹) • r‖ := by
      rw [hdiff]; exact norm_add_le _ _
    _ = (‖u‖ - t) / ‖u‖ + ‖r‖ / ‖u‖ := by
      rw [norm_smul, norm_smul, hq, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by rw [sub_nonneg]; exact (div_le_one₀ hpos).mpr hge),
        ← div_self (ne_of_gt hpos), div_sub_div_same,
        abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_comm, ← div_eq_mul_inv]
    _ = ‖r‖ ^ 2 / ((‖u‖ + t) * ‖u‖) + ‖r‖ / ‖u‖ := by rw [hsub, div_div]
    _ ≤ ‖r‖ ^ 2 / t ^ 2 + ‖r‖ / t := add_le_add
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
      (div_le_div_of_nonneg_left (norm_nonneg _) ht hge)
    _ = ‖r‖ / t + (‖r‖ / t) ^ 2 := by rw [div_pow, add_comm]

/-- Squared norm of a sum of orthonormal basis vectors equals the sum of squared coefficients. -/
private theorem sq_norm_sum_orthonormal {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E)
    (c : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  let x := ∑ i ∈ s, c i • b i
  have hinner (j : ι) : inner ℝ (b j) x = if j ∈ s then c j else 0 := by
    simp only [x, inner_sum, real_inner_smul_right]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp [hj]
      · exact fun i _ hne => by simp [b.inner_eq_zero hne.symm]
    · rw [ite_eq_right hj, Finset.sum_eq_zero (fun i hi => by
        simp [b.inner_eq_zero (fun (h : j = i) => hj (h.symm ▸ hi))])]
  rw [← b.sum_sq_inner_right x]
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hj])]
  refine Finset.sum_congr rfl fun j hj => by simp [hj]

/-- **Gap 4.5.** Local cubic error for Rayleigh quotient iteration at a simple real
symmetric eigenpair, whenever the shifted linear solve is nonsingular. -/
theorem exists_norm_rayleighQuotientStep_sub_le_cube {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (e : ℝ) (q : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ = 1)
    (he : A.toEuclideanLin q = e • q)
    (hsimple : Module.finrank ℝ
      (LinearMap.ker (A.toEuclideanLin - e • LinearMap.id)) = 1) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ‖v - q‖ ≤ δ →
      let shift := inner ℝ v (A.toEuclideanLin v)
      let M := A - shift • (1 : Matrix (Fin n) (Fin n) ℝ)
      M.det ≠ 0 → ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        ‖sign • powerStep (M⁻¹).toEuclideanLin v - q‖ ≤ C * ‖v - q‖ ^ 3 := by
  classical
  let T := A.toEuclideanLin
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let μ : Fin n → ℝ := hT.eigenvalues hn
  have hTb (i : Fin n) : T (b i) = μ i • b i := by
    simp [b, μ, id_eq, RCLike.ofReal_real_eq_id]
  have hcard : ({i | μ i = e} : Finset (Fin n)).card = 1 := by
    have hc := hT.card_filter_eigenvalues_eq hn e
    dsimp only [μ, T] at hc ⊢
    rw [Module.End.eigenspace_def, Module.End.one_eq_id] at hc
    exact hc.trans hsimple
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hμ0 : μ i₀ = e := by
    simpa using (hi₀.symm ▸ Finset.mem_singleton_self i₀ :
      i₀ ∈ ({i | μ i = e} : Finset (Fin n)))
  have hμne (i : Fin n) (hi : i ≠ i₀) : μ i ≠ e := fun heq => hi <| by
    rw [← Finset.mem_singleton, ← hi₀]; simpa using heq
  let σ : ℝ := inner ℝ (b i₀) q
  have hαq (i : Fin n) : b.repr q i = if i = i₀ then σ else 0 := by
    by_cases hi : i = i₀
    · simp [hi, b.repr_apply_apply, σ]
    · have hL : ⟪b i, T q⟫_ℝ = μ i * ⟪b i, q⟫_ℝ := by
        rw [← (hT (b i) q), hTb i, real_inner_smul_left]
      have hR : ⟪b i, T q⟫_ℝ = e * ⟪b i, q⟫_ℝ := by rw [he, real_inner_smul_right]
      have h0 : ⟪b i, q⟫_ℝ = 0 := by
        have : (μ i - e) * ⟪b i, q⟫_ℝ = 0 := by rw [sub_mul, ← hL, hR]; exact sub_self _
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hμne i hi))
      simpa [hi, b.repr_apply_apply] using h0
  have hqexp : q = σ • b i₀ := by
    rw [← b.sum_repr q, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
    · simp [hαq]
    · intro i _ hi
      simp [hαq, hi]
  have hσsq : σ ^ 2 = 1 := by
    have hsum := b.sum_sq_inner_right q
    rw [hq, one_pow] at hsum
    simp_rw [← b.repr_apply_apply] at hsum
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
      (fun i _ hi => by simp [hαq, hi])] at hsum
    simpa [hαq] using hsum
  have hσ : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by rw [mul_comm, ← sq_sub_sq, hσsq, one_pow, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (eq_of_sub_eq_zero h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let others := Finset.univ.erase i₀
  by_cases hothers : others.Nonempty
  · let γ := others.inf' hothers fun i => |μ i - e|
    let R := ∑ i, |μ i - e|
    have hγpos : 0 < γ := by
      obtain ⟨j, hj, hjγ⟩ := Finset.exists_mem_eq_inf' hothers fun i => |μ i - e|
      simpa [γ, ← hjγ] using abs_pos.mpr (sub_ne_zero.mpr (hμne j (Finset.mem_erase.mp hj).1))
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hγleR : γ ≤ R := by
      obtain ⟨j, _, hjγ⟩ := Finset.exists_mem_eq_inf' hothers fun i => |μ i - e|
      simpa [γ, R, ← hjγ] using
        Finset.single_le_sum (fun i _ => abs_nonneg (μ i - e)) (Finset.mem_univ j)
    have hRδ : R * (γ / (4 * (R + 1))) ^ 2 ≤ γ / 2 := by
      field_simp; nlinarith [hγleR, hγpos, sq_nonneg (R + 1)]
    have hηδ : (4 * R / γ) * (γ / (4 * (R + 1))) ^ 3 ≤ 1 := by
      have hle : R ≤ R + 1 := le_add_of_nonneg_right zero_le_one
      have hc : R * γ ^ 2 ≤ (R + 1) ^ 3 :=
        (mul_le_mul hle (pow_le_pow_left₀ hγpos.le (hγleR.trans hle) 2) (sq_nonneg γ)
          (hR0.trans hle)).trans (by rw [mul_comm, ← pow_succ])
      field_simp; nlinarith [hc]
    refine ⟨γ / (4 * (R + 1)), by positivity, 8 * R / γ, by positivity, ?_⟩
    intro v hv hclose shift M hdet
    let α (i : Fin n) : ℝ := inner ℝ (b i) v
    have hα1 : ∑ i, α i ^ 2 = 1 := by simp_rw [α]; rw [b.sum_sq_inner_right, hv, one_pow]
    let s2 := ∑ i ∈ others, α i ^ 2
    have hs2eq : s2 = 1 - α i₀ ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun i => α i ^ 2) (Finset.mem_univ i₀)
      rw [hα1] at h; linarith
    have hd2 : ‖v - q‖ ^ 2 = 2 * (1 - inner ℝ q v) := by
      rw [norm_sub_sq_real, hq, hv, real_inner_comm]; linarith
    have hinner : (1 / 2 : ℝ) ≤ inner ℝ q v := by
      have hle : ‖v - q‖ ≤ 1 :=
        hclose.trans ((div_le_one₀ (by positivity)).2 (by linarith [hγleR]))
      nlinarith [hd2, hle, norm_nonneg (v - q)]
    have hqi : inner ℝ q v = σ * α i₀ := by rw [hqexp, real_inner_smul_left]
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hαabs : |α i₀| = inner ℝ q v := by
      have hnn : 0 ≤ inner ℝ q v := by linarith [hinner]
      rw [← abs_of_nonneg hnn, hqi, abs_mul, hσabs, one_mul]
    have hs2le : s2 ≤ ‖v - q‖ ^ 2 := by
      have hine : |inner ℝ q v| ≤ 1 := by simpa [hq, hv] using abs_real_inner_le_norm q v
      rw [hs2eq, ← sq_abs, hαabs]
      nlinarith [hd2, hine]
    have hshift : shift = ∑ i, μ i * α i ^ 2 := by
      dsimp only [shift]; rw [← b.sum_inner_mul_inner v (T v)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      nth_rw 1 [real_inner_comm]
      rw [← (hT (b i) v), hTb i, real_inner_smul_left, mul_left_comm, ← sq]
    have hdiff : shift - e = ∑ i ∈ others, (μ i - e) * α i ^ 2 := by
      have hsum : ∑ i, (μ i - e) * α i ^ 2 = shift - e := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hshift, ← Finset.mul_sum, hα1, mul_one]
      rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hμ0, sub_self,
        zero_mul, zero_add]
    have hρle : |shift - e| ≤ R * s2 := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul, abs_sq]
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (μ j - e)) (Finset.mem_univ i))
        (sq_nonneg (α i))).trans ?_
      dsimp only [R, s2]; rw [← Finset.mul_sum]
    have hρhalf : |shift - e| ≤ γ / 2 :=
      (hρle.trans (mul_le_mul_of_nonneg_left hs2le hR0)).trans <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hclose 2) hR0).trans hRδ
    have hlin : M.toEuclideanLin = T - shift • LinearMap.id := by
      simp [M, T, map_sub, map_smul, Matrix.toLpLin_one]
    have hμneρ (i : Fin n) : μ i ≠ shift := by
      intro hi
      have hker : M.toEuclideanLin.ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
        ⟨b i, LinearMap.mem_ker.mpr <| by rw [hlin, LinearMap.sub_apply, hTb i, hi,
          LinearMap.smul_apply, LinearMap.id_apply, sub_self],
          fun h0 => by simpa [h0] using b.norm_eq_one i⟩
      exact hdet <| by simpa [LinearMap.det_toLpLin] using
        LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
    have hsep (i) (hi : i ∈ others) : γ / 2 ≤ |μ i - shift| := by
      have h3 := abs_sub_abs_le_abs_sub (μ i - e) (shift - e)
      rw [sub_sub_sub_cancel_right] at h3
      linarith [Finset.inf'_le (fun j => |μ j - e|) hi, hρhalf, h3]
    let coeff (i : Fin n) : ℝ := α i / (μ i - shift)
    let y : EuclideanSpace ℝ (Fin n) := ∑ i, coeff i • b i
    have hSy : M.toEuclideanLin y = v := by
      have hterm (i : Fin n) : M.toEuclideanLin (coeff i • b i) = α i • b i := by
        rw [hlin, LinearMap.sub_apply, map_smul, hTb i, LinearMap.smul_apply,
          LinearMap.id_apply, smul_smul, smul_smul, ← sub_smul,
          mul_comm shift (coeff i), ← mul_sub]
        dsimp only [coeff]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hμneρ i))]
      dsimp only [y]; rw [map_sum]
      simp_rw [hterm]; rw [← b.sum_repr' v]
    have hInv : (M⁻¹).toEuclideanLin v = y := by
      have happ : M.toEuclideanLin ((M⁻¹).toEuclideanLin v) = v := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.toLpLin_one,
          LinearMap.id_apply]
      have hinj : Function.Injective M.toEuclideanLin := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hker
        exact hdet <| by simpa [LinearMap.det_toLpLin] using
          LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
      exact hinj (happ.trans hSy.symm)
    let β : ℝ := coeff i₀
    let r : EuclideanSpace ℝ (Fin n) := ∑ i ∈ others, coeff i • b i
    have hy : y = β • b i₀ + r := by
      dsimp only [y, r, β]
      rw [← Finset.add_sum_erase Finset.univ (fun i => coeff i • b i) (Finset.mem_univ i₀)]
    have hβform : β = α i₀ / (e - shift) := by dsimp only [β, coeff]; rw [hμ0]
    have hαne : α i₀ ≠ 0 := abs_pos.mp <|
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hαabs]; exact hinner)
    have hβne : β ≠ 0 := by
      rw [hβform]
      exact div_ne_zero hαne (sub_ne_zero.mpr (by simpa [hμ0] using hμneρ i₀))
    have horthq : inner ℝ q r = 0 := by
      dsimp only [r]; rw [hqexp, real_inner_smul_left, inner_sum]
      exact mul_eq_zero.mpr <| Or.inr <| Finset.sum_eq_zero fun i hi => by
        rw [real_inner_smul_right, b.inner_eq_zero (Finset.mem_erase.mp hi).1.symm, mul_zero]
    have hrle : ‖r‖ ≤ (2 / γ) * Real.sqrt s2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_norm_sum_orthonormal b coeff others, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc
        ∑ i ∈ others, coeff i ^ 2 ≤ ∑ i ∈ others, (|α i| / (γ / 2)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          dsimp only [coeff]; rw [← sq_abs, abs_div]
          exact pow_le_pow_left₀ (div_nonneg (abs_nonneg (α i)) (abs_nonneg (μ i - shift)))
            (div_le_div_of_nonneg_left (abs_nonneg (α i)) (by positivity) (hsep i hi)) 2
        _ = (2 / γ) ^ 2 * s2 := by
          have hcoeff (i) (_ : i ∈ others) :
              (|α i| / (γ / 2)) ^ 2 = (2 / γ) ^ 2 * α i ^ 2 := by
            rw [div_div_eq_mul_div]
            nth_rw 1 [mul_comm]
            rw [mul_div_right_comm, mul_pow, sq_abs]
          rw [Finset.sum_congr rfl hcoeff]; dsimp only [s2]; rw [← Finset.mul_sum]
    have hβabs : |β| = |α i₀| / |e - shift| := by rw [hβform, abs_div]
    have hprod : s2 * Real.sqrt s2 ≤ ‖v - q‖ ^ 3 := by
      refine (mul_le_mul hs2le (Real.sqrt_le_sqrt hs2le) (Real.sqrt_nonneg _)
        (sq_nonneg _)).trans ?_
      rw [Real.sqrt_sq (norm_nonneg _), ← pow_succ]
    have hη : ‖r‖ / |β| ≤ (4 * R / γ) * ‖v - q‖ ^ 3 := by
      have habs : |e - shift| ≤ R * s2 := by rw [abs_sub_comm]; exact hρle
      have hnum : ‖r‖ * |e - shift| ≤ (2 / γ) * Real.sqrt s2 * (R * s2) :=
        mul_le_mul hrle habs (abs_nonneg _) (by positivity)
      have hhalf : (1 / 2 : ℝ) ≤ |α i₀| := by rw [hαabs]; exact hinner
      calc
        ‖r‖ / |β| = ‖r‖ * |e - shift| / |α i₀| := by rw [hβabs, div_div_eq_mul_div]
        _ ≤ ((2 / γ) * Real.sqrt s2 * (R * s2)) / |α i₀| := by
          exact div_le_div_of_nonneg_right hnum (by linarith [hαne, hαabs])
        _ ≤ ((2 / γ) * Real.sqrt s2 * (R * s2)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
        _ = (4 * R / γ) * (s2 * Real.sqrt s2) := by field_simp; ring
        _ ≤ (4 * R / γ) * ‖v - q‖ ^ 3 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    have hη1 : ‖r‖ / |β| ≤ 1 := (hη.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hclose 3) (by positivity))).trans hηδ
    let φ : ℝ := σ * Real.sign β
    have hφ : φ = 1 ∨ φ = -1 := (abs_eq zero_le_one).mp <| by
      dsimp only [φ]; rw [abs_mul, hσabs, one_mul]
      rcases Real.sign_apply_eq_of_ne_zero β hβne with h | h <;> simp [h]
    have hsignβ : Real.sign β * β = |β| := by
      rcases hβne.lt_or_gt with hβ | hβ
      · rw [Real.sign_of_neg hβ, abs_of_neg hβ, neg_one_mul]
      · rw [Real.sign_of_pos hβ, abs_of_pos hβ, one_mul]
    have hφy : φ • y = |β| • q + φ • r := by
      dsimp only [φ]; rw [hy, smul_add, smul_smul, mul_assoc, hsignβ, mul_comm σ,
        ← smul_smul, ← hqexp]
    have hφ1 : |φ| = 1 := by rcases hφ with h | h <;> simp [h]
    have hstep : φ • powerStep (M⁻¹).toEuclideanLin v =
        (‖|β| • q + φ • r‖⁻¹) • (|β| • q + φ • r) := by
      have hny : ‖φ • y‖ = ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, hφ1, one_mul]
      rw [powerStep_def, hInv, ← hφy, smul_smul, smul_smul, hny, mul_comm]; norm_cast
    have herr := norm_normalize_orthogonal_add_le (r := φ • r) (t := |β|) hq
      (abs_pos.mpr hβne) (by rw [real_inner_smul_right, horthq, mul_zero])
    have hrφ : ‖φ • r‖ = ‖r‖ := by rw [norm_smul, Real.norm_eq_abs, hφ1, one_mul]
    have hquad : ‖r‖ / |β| + (‖r‖ / |β|) ^ 2 ≤ 2 * (‖r‖ / |β|) := by
      rw [sq, two_mul, add_comm]
      exact add_le_add_left ((mul_le_mul_of_nonneg_left hη1
        (div_nonneg (norm_nonneg r) (abs_nonneg β))).trans_eq (mul_one _)) _
    refine ⟨φ, hφ, ?_⟩
    calc
      ‖φ • powerStep (M⁻¹).toEuclideanLin v - q‖ ≤ ‖r‖ / |β| + (‖r‖ / |β|) ^ 2 := by
        rw [hstep, ← hrφ]; exact herr
      _ ≤ 2 * (‖r‖ / |β|) := hquad
      _ ≤ 2 * ((4 * R / γ) * ‖v - q‖ ^ 3) := mul_le_mul_of_nonneg_left hη zero_le_two
      _ = (8 * R / γ) * ‖v - q‖ ^ 3 := by
        rw [← mul_assoc, show (2 : ℝ) * (4 * R / γ) = 8 * R / γ by field_simp; ring]
  · refine ⟨1, by positivity, 0, le_rfl, ?_⟩
    intro v hv _ shift M hdet; exfalso
    have honly (i : Fin n) : i = i₀ := by
      by_contra hi; exact hothers ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    have hvexp : v = inner ℝ (b i₀) v • b i₀ := by
      nth_rw 1 [← b.sum_repr v]; rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
        (fun i _ hi => (hi (honly i)).elim), b.repr_apply_apply]
    have hTv : T v = e • v := by
      rw [hvexp, map_smul, hTb i₀, hμ0, smul_smul, mul_comm, ← smul_smul, ← hvexp]
    have hshift : shift = e := by
      dsimp only [shift]; rw [hTv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
        one_pow, mul_one]
    apply hdet
    have hker : M.toEuclideanLin.ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨b i₀,
      LinearMap.mem_ker.mpr <| by rw [show M.toEuclideanLin = T - shift • LinearMap.id by
          simp [M, T, map_sub, map_smul, Matrix.toLpLin_one], LinearMap.sub_apply,
          hTb i₀, hshift, hμ0, LinearMap.smul_apply, LinearMap.id_apply, sub_self],
      fun h0 => by simpa [h0] using b.norm_eq_one i₀⟩
    simpa [LinearMap.det_toLpLin] using LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker

/-- An exact unshifted QR iteration, numbered from zero. -/
def IsQRIteration {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  B 0 = A ∧ ∀ k,
    Q k ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (R k).IsUpperTriangular ∧
    B k = Q k * R k ∧ B (k + 1) = R k * Q k

/-- An unshifted QR iteration starts at `A` and passes from `B k = Q k R k` to `R k Q k`. -/
theorem isQRIteration_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} :
    IsQRIteration A B Q R ↔ B 0 = A ∧ ∀ k,
      Q k ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (R k).IsUpperTriangular ∧
      B k = Q k * R k ∧ B (k + 1) = R k * Q k := Iff.rfl

/-- The accumulated unitary factor `Q₀ Q₁ ⋯ Q_{k-1}` of a QR iteration. -/
def accumulatedQ {M : Type*} [Monoid M] (Q : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => accumulatedQ Q k * Q k

/-- The empty accumulated unitary factor is the identity. -/
@[simp]
theorem accumulatedQ_zero {M : Type*} [Monoid M] (Q : ℕ → M) : accumulatedQ Q 0 = 1 := (rfl)

/-- The accumulated unitary factor multiplies by the next factor on the right. -/
theorem accumulatedQ_succ {M : Type*} [Monoid M] (Q : ℕ → M) (k : ℕ) :
    accumulatedQ Q (k + 1) = accumulatedQ Q k * Q k := (rfl)

/-- The accumulated triangular factor `R_{k-1} ⋯ R₁ R₀` of a QR iteration. -/
def accumulatedR {M : Type*} [Monoid M] (R : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => R k * accumulatedR R k

/-- The empty accumulated triangular factor is the identity. -/
@[simp]
theorem accumulatedR_zero {M : Type*} [Monoid M] (R : ℕ → M) : accumulatedR R 0 = 1 := (rfl)

/-- The accumulated triangular factor multiplies by the next factor on the left. -/
theorem accumulatedR_succ {M : Type*} [Monoid M] (R : ℕ → M) (k : ℕ) :
    accumulatedR R (k + 1) = R k * accumulatedR R k := (rfl)

section IsQRIteration

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
  {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜}

/-- **Gap 4.6.** The accumulated unitary factor of a QR iteration is unitary and conjugates
`A` to the current iterate. -/
theorem IsQRIteration.conjTranspose_accumulatedQ_mul_self_and_mul_eq
    (h : IsQRIteration A B Q R) (k : ℕ) :
    (accumulatedQ Q k)ᴴ * accumulatedQ Q k = 1 ∧ A * accumulatedQ Q k = accumulatedQ Q k * B k := by
  induction k with
  | zero => simp only [accumulatedQ_zero, h.1, conjTranspose_one, one_mul, mul_one, and_self]
  | succ k ih =>
    obtain ⟨hQ, -, hk, hnext⟩ := h.2 k
    have hs : (Q k)ᴴ * Q k = 1 := Unitary.star_mul_self_of_mem hQ
    constructor
    · rw [accumulatedQ_succ, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (accumulatedQ Q k)ᴴ, ih.1, one_mul, hs]
    · rw [accumulatedQ_succ, ← Matrix.mul_assoc, ih.2, hk, hnext]
      simp only [Matrix.mul_assoc]

/-- **Gap 4.6.** Each QR iterate is the unitary conjugate of `A` by the accumulated factor. -/
theorem IsQRIteration.eq_conjTranspose_mul_mul (h : IsQRIteration A B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k := by
  obtain ⟨h₁, h₂⟩ := h.conjTranspose_accumulatedQ_mul_self_and_mul_eq k
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, one_mul]

/-- **Gap 4.6.** One more QR step: `A P_k = P_{k+1} R_k` for the accumulated factor `P_k`. -/
theorem IsQRIteration.mul_accumulatedQ_eq (h : IsQRIteration A B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q (k + 1) * R k := by
  rw [accumulatedQ_succ, Matrix.mul_assoc, ← (h.2 k).2.2.1,
    (h.conjTranspose_accumulatedQ_mul_self_and_mul_eq k).2]

/-- **Gap 4.6.** The accumulated factors give the QR factorization of the powers of `A`. -/
theorem IsQRIteration.pow_eq_mul_accumulatedR (h : IsQRIteration A B Q R) (k : ℕ) :
    A ^ k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp only [accumulatedQ_zero, accumulatedR_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ', ih, ← Matrix.mul_assoc, h.mul_accumulatedQ_eq, accumulatedR_succ,
      Matrix.mul_assoc]

end IsQRIteration

/-- **Gap 4.7.** Unshifted QR converges, modulo diagonal phases, to the triangular
conjugate of an eigenbasis whose inverse admits elimination without pivoting. -/
theorem IsQRIteration.exists_tendsto_conjTranspose_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {B Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsQRIteration A B Q R) (X : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eigs : Fin n → ℂ) (hord : StrictAnti fun i ↦ ‖eigs i‖) (hne : ∀ i, eigs i ≠ 0)
    (hX : A = (X : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal eigs *
      (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (hLU' : ∀ (k : ℕ) (hk : k < n),
      (((↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ)).submatrix (Fin.castLE hk.le)
        (Fin.castLE hk.le)).det ≠ 0)
    {U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (hT : T.IsUpperTriangular) (hQT : U * T = X.val) :
    ∃ phase : ℕ → Fin n → ℂ, (∀ k i, ‖phase k i‖ = 1) ∧
      Tendsto (fun k ↦ (Matrix.diagonal (phase k))ᴴ * B k * Matrix.diagonal (phase k))
        atTop (nhds (T * Matrix.diagonal eigs * T⁻¹)) := by
  sorry

/-- An unreduced upper Hessenberg matrix: upper Hessenberg with nonzero subdiagonal. -/
def IsUnreducedHessenberg {R : Type*} [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  H.IsUpperHessenberg ∧ ∀ i j : Fin n, i.val = j.val + 1 → H i j ≠ 0

/-- An unreduced Hessenberg matrix vanishes below the subdiagonal and not on it. -/
theorem isUnreducedHessenberg_iff {R : Type*} [Zero R] {n : ℕ} {H : Matrix (Fin n) (Fin n) R} :
    IsUnreducedHessenberg H ↔
      (∀ i j : Fin n, j.val + 1 < i.val → H i j = 0) ∧
        ∀ i j : Fin n, i.val = j.val + 1 → H i j ≠ 0 := by
  rw [IsUnreducedHessenberg, Matrix.isUpperHessenberg_fin_iff]

/-- Right multiplication by an upper triangular matrix scales each Hessenberg entry
on or below the subdiagonal by the corresponding column's diagonal entry. -/
theorem mul_apply_of_isUpperHessenberg_of_isUpperTriangular
    {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) R} (hH : H.IsUpperHessenberg)
    (hU : U.IsUpperTriangular) {i j : Fin n} (hij : j.val + 1 ≤ i.val) :
    (H * U) i j = H i j * U j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · have hv : k.val < j.val := h
    rw [Matrix.isUpperHessenberg_fin_iff.mp hH i k (by omega), zero_mul]
  · rw [hU h, mul_zero]

/-- Left multiplication by an upper triangular matrix scales each Hessenberg entry
on or below the subdiagonal by the corresponding row's diagonal entry. -/
theorem mul_apply_of_isUpperTriangular_of_isUpperHessenberg
    {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular)
    (hH : H.IsUpperHessenberg) {i j : Fin n} (hij : j.val + 1 ≤ i.val) :
    (U * H) i j = U i i * H i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hU h, zero_mul]
  · have hv : i.val < k.val := h
    rw [Matrix.isUpperHessenberg_fin_iff.mp hH k j (by omega), mul_zero]

/-- **Gap 4.8.** A nonsingular shifted QR step is a unitary similarity and preserves the
unreduced Hessenberg form. -/
theorem IsUnreducedHessenberg.shifted_qr_step {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {H Q R : Matrix (Fin n) (Fin n) 𝕜} (shift : 𝕜) (hH : IsUnreducedHessenberg H)
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hR : R.IsUpperTriangular)
    (hQR : H - shift • 1 = Q * R) (hne : R.det ≠ 0) :
    R * Q + shift • 1 = Qᴴ * H * Q ∧ IsUnreducedHessenberg (R * Q + shift • 1) := by
  have hQQ : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hne
  let _ : Invertible R.det := hu.invertible
  let _ : Invertible R := Matrix.invertibleOfDetInvertible R
  have hRi : (R⁻¹).IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have hscale (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      (shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) i j = 0 := by
    have hn : i ≠ j := fun h ↦ by
      have := Fin.val_eq_of_eq h
      omega
    rw [Matrix.smul_apply, Matrix.one_apply_ne hn, smul_zero]
  have hS : (H - shift • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsUpperHessenberg :=
    Matrix.isUpperHessenberg_fin_iff.mpr fun i j h ↦ by
      rw [Matrix.sub_apply, hscale i j h.le, sub_zero,
        Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h]
  have hqeq (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      Q i j = H i j * (R⁻¹) j j := by
    have he : Q = (H - shift • 1) * R⁻¹ := by
      rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [he, mul_apply_of_isUpperHessenberg_of_isUpperTriangular hS hRi hij, Matrix.sub_apply,
      hscale i j hij, sub_zero]
  have hQH : Q.IsUpperHessenberg := Matrix.isUpperHessenberg_fin_iff.mpr fun i j h ↦ by
    rw [hqeq i j h.le, Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h, zero_mul]
  have hentry (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      (R * Q + shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) i j =
        R i i * H i j * (R⁻¹) j j := by
    rw [Matrix.add_apply, hscale i j hij, add_zero,
      mul_apply_of_isUpperTriangular_of_isUpperHessenberg hR hQH hij, hqeq i j hij,
      mul_assoc]
  have hsimilar : Qᴴ * (H - shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) * Q = R * Q := by
    rw [hQR, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hshift : Qᴴ * (shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) * Q = shift • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQ]
  rw [Matrix.mul_sub, Matrix.sub_mul, hshift] at hsimilar
  refine ⟨eq_sub_iff_add_eq.mp hsimilar.symm, Matrix.isUpperHessenberg_fin_iff.mpr ?_, ?_⟩
  · intro i j h
    rw [hentry i j h.le, Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h, mul_zero, zero_mul]
  · intro i j h
    rw [hentry i j h.ge]
    -- TauCeti gives the diagonal entries of the inverse of the triangular factor.
    exact mul_ne_zero (mul_ne_zero (hR.det_ne_zero_iff.mp hne i) (hH.2 i j h))
      (left_ne_zero_of_mul (Matrix.inv_apply_diag_mul_of_isUpperTriangular hR j ▸ one_ne_zero))

/-- **Gap 4.10.** Backward errors for successive unitary reductions add, with the
second error budget scaled by the first perturbed matrix norm. -/
theorem norm_conjTranspose_mul_sub_le_of_reductions {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A H D P Q : Matrix (Fin n) (Fin n) 𝕜} {u a b : ℝ}
    (hP : P ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hbu : 0 ≤ b * u)
    (h₁ : ‖P * H * Pᴴ - A‖ ≤ a * u * ‖A‖) (h₂ : ‖Q * D * Qᴴ - H‖ ≤ b * u * ‖H‖) :
    ‖(P * Q) * D * (P * Q)ᴴ - A‖ ≤ (a + b * (1 + a * u)) * u * ‖A‖ := by
  let E₂ := D - Qᴴ * H * Q
  have hQQ : Q * Qᴴ = 1 := Unitary.mul_star_self_of_mem hQ
  have hQres : Q * E₂ * Qᴴ = Q * D * Qᴴ - H := by
    dsimp only [E₂]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Q (Qᴴ * H), ← Matrix.mul_assoc Q Qᴴ,
      hQQ, one_mul, Matrix.mul_assoc H, hQQ, mul_one]
  have h₂' : ‖E₂‖ ≤ b * u * ‖H‖ := by
    rwa [← hQres, l2_opNorm_unitary_mul_mul_conjTranspose hQ] at h₂
  have hH : ‖H‖ ≤ (1 + a * u) * ‖A‖ := by
    calc
      ‖H‖ = ‖P * H * Pᴴ‖ := (l2_opNorm_unitary_mul_mul_conjTranspose hP H).symm
      _ ≤ ‖P * H * Pᴴ - A‖ + ‖A‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 + a * u) * ‖A‖ := by nlinarith only [h₁]
  have hres : (P * Q) * E₂ * (P * Q)ᴴ = P * (Q * D * Qᴴ - H) * Pᴴ := by
    rw [← hQres, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsplit : (P * Q) * D * (P * Q)ᴴ - A =
      (P * Q) * E₂ * (P * Q)ᴴ + (P * H * Pᴴ - A) := by
    rw [hres]
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_add_sub_cancel]
    simp only [Matrix.mul_assoc]
  have hscalar (t : ℝ) : b * u * ((1 + a * u) * t) + a * u * t =
      (a + b * (1 + a * u)) * u * t := by ring
  calc
    ‖(P * Q) * D * (P * Q)ᴴ - A‖
      ≤ ‖(P * Q) * E₂ * (P * Q)ᴴ‖ + ‖P * H * Pᴴ - A‖ := by
        rw [hsplit]
        exact norm_add_le ((P * Q) * E₂ * (P * Q)ᴴ) (P * H * Pᴴ - A)
    _ = ‖E₂‖ + ‖P * H * Pᴴ - A‖ := by
      rw [l2_opNorm_unitary_mul_mul_conjTranspose (mul_mem hP hQ)]
    _ ≤ b * u * ‖H‖ + a * u * ‖A‖ := add_le_add h₂' h₁
    _ ≤ b * u * ((1 + a * u) * ‖A‖) + a * u * ‖A‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hH hbu) le_rfl
    _ = _ := hscalar ‖A‖

/-- The span of the first $k$ iterates of a vector under an endomorphism. -/
def krylovSubmodule {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A ^ j.val) b)

/-- The Krylov space of order `k` is spanned by `b, A b, …, A ^ (k - 1) b`. -/
theorem krylovSubmodule_def {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) :
    krylovSubmodule A b k = Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A ^ j.val) b) := (rfl)

/-- The Krylov space of order zero is trivial. -/
@[simp]
theorem krylovSubmodule_zero {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) : krylovSubmodule A b 0 = ⊥ := by
  rw [krylovSubmodule_def, Set.range_eq_empty, Submodule.span_empty]

/-- Krylov spaces increase with the order. -/
theorem krylovSubmodule_mono {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) {k l : ℕ} (hkl : k ≤ l) :
    krylovSubmodule A b k ≤ krylovSubmodule A b l := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hkl j, rfl⟩

/-- Applying an endomorphism raises the order of its Krylov space by at most one. -/
theorem map_krylovSubmodule_le_succ {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) :
    (krylovSubmodule A b k).map A ≤ krylovSubmodule A b (k + 1) := by
  rw [krylovSubmodule_def, krylovSubmodule_def, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨j.succ, by simp only [Fin.val_succ, pow_succ', mul_apply_eq_comp]⟩

/-- The span of any initial segment of a finite vector family is unchanged by
normalized Gram–Schmidt. -/
private theorem span_range_gramSchmidtNormed_krylov {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {k m : ℕ} (A : E →ₗ[𝕜] E) (b : E) (hk : k ≤ m) :
    Submodule.span 𝕜 (Set.range fun j : Fin k ↦
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun i : Fin m ↦ (A ^ i.val) b) (Fin.castLE hk j)) =
      krylovSubmodule A b k := by
  rw [krylovSubmodule_def]
  let f (i : Fin m) := (A ^ i.val) b
  -- The two indexings differ by the inclusion of the shorter finite type.
  change Submodule.span 𝕜 (Set.range fun j : Fin k ↦
    InnerProductSpace.gramSchmidtNormed 𝕜 f (Fin.castLE hk j)) =
    Submodule.span 𝕜 (Set.range fun j : Fin k ↦ f (Fin.castLE hk j))

  cases k with
  | zero => simp [Set.range_eq_empty]
  | succ k =>
    let j : Fin m := ⟨k, by omega⟩
    have him (g : Fin m → E) :
        Set.range (fun i : Fin (k + 1) ↦ g (Fin.castLE hk i)) = g '' Set.Iic j := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castLE hk i, by
          have := i.isLt
          change i.val ≤ k
          omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hle : i.val ≤ k := hi
        exact ⟨⟨i.val, by omega⟩, rfl⟩
    -- Mathlib's prefix-span theorem applies before normalizing the orthogonal vectors.
    rw [him, him, InnerProductSpace.span_gramSchmidtNormed,
      InnerProductSpace.span_gramSchmidt_Iic]

/-- A column of a matrix is the image of the corresponding Euclidean basis vector. -/
theorem toEuclideanLin_basisFun_eq_toLp_col {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι κ 𝕜) (j : κ) :
    Q.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 j) =
      WithLp.toLp 2 (Q.col j) := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  -- A single basis vector is the lift of its one-hot coordinate function.
  change WithLp.toLp 2 (Q *ᵥ Pi.single j 1) = WithLp.toLp 2 (Q.col j)
  rw [Matrix.mulVec_single_one]

/-- A Krylov prefix frame has zero compressed entries strictly below the subdiagonal,
because one application of the operator increases the Krylov order by at most one. -/
theorem inner_apply_eq_zero_of_orthonormal_krylov_prefix {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : ℕ}
    (L : E →ₗ[𝕜] E) (b : E) (q : Fin m → E) (ho : Orthonormal 𝕜 q)
    (hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ q (Fin.castLE hk j)) =
        krylovSubmodule L b k)
    {i j : Fin m} (hij : j.val + 1 < i.val) : ⟪q i, L (q j)⟫_𝕜 = 0 := by
  have hj : j.val + 1 ≤ m := j.isLt
  have hj' : j.val + 2 ≤ m := by omega
  have hqj : q j ∈ krylovSubmodule L b (j.val + 1) := by
    rw [← hprefix (j.val + 1) hj]
    exact Submodule.subset_span ⟨Fin.last _, rfl⟩
  have hAq := map_krylovSubmodule_le_succ L b (j.val + 1)
    (Submodule.mem_map_of_mem hqj)
  rw [← hprefix (j.val + 2) hj'] at hAq
  have hle : Submodule.span 𝕜
      (Set.range fun j' : Fin (j.val + 2) ↦ q (Fin.castLE hj' j')) ≤
      ((innerSL 𝕜 (q i)).toLinearMap).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j', rfl⟩
    apply LinearMap.mem_ker.mpr
    have horth := (orthonormal_iff_ite.mp ho i (Fin.castLE hj' j')).trans
      (ite_eq_right fun h ↦ by
        have hv : i.val = j'.val := Fin.val_eq_of_eq h
        have := j'.isLt
        omega)
    simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using horth
  exact hle hAq

/-- **Gap 4.13.** A full-dimensional Krylov space has a prefix-compatible orthonormal
Arnoldi frame whose compressed operator is upper Hessenberg. -/
theorem exists_arnoldiFrame {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (h : Module.finrank 𝕜 (krylovSubmodule A.toEuclideanLin b m) = m) :
    ∃ Q : Matrix (Fin n) (Fin m) 𝕜, Qᴴ * Q = 1 ∧
      (∀ (k : ℕ) (hk : k ≤ m),
        (Q.submatrix id (Fin.castLE hk)).toEuclideanLin.range =
          krylovSubmodule A.toEuclideanLin b k) ∧
      (Qᴴ * A * Q).IsUpperHessenberg := by
  classical
  let L := A.toEuclideanLin
  let f (j : Fin m) := (L ^ j.val) b
  let q := InnerProductSpace.gramSchmidtNormed 𝕜 f
  have hspan : Submodule.span 𝕜 (Set.range f) = krylovSubmodule A.toEuclideanLin b m := rfl
  have hf : LinearIndependent 𝕜 f := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank, Fintype.card_fin, hspan, h])
  have ho : Orthonormal 𝕜 q := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  let Q : Matrix (Fin n) (Fin m) 𝕜 := Matrix.of fun i j ↦ q j i
  have hq (i : Fin m) : Q.toEuclideanLin (EuclideanSpace.basisFun (Fin m) 𝕜 i) = q i := by
    rw [toEuclideanLin_basisFun_eq_toLp_col]
    rfl
  have he (M : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin m) :
      (Qᴴ * M * Q) i j = ⟪q i, M.toEuclideanLin (q j)⟫_𝕜 := by
    let e := EuclideanSpace.basisFun (Fin m) 𝕜
    calc
      _ = ⟪e i, (Qᴴ * M * Q).toEuclideanLin (e j)⟫_𝕜 := by
        rw [EuclideanSpace.basisFun_inner, toEuclideanLin_basisFun_eq_toLp_col]
        rfl
      _ = _ := by
        rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
          LinearMap.comp_apply, LinearMap.comp_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hq, hq]
  have hprefix (k : ℕ) (hk : k ≤ m) :
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ q (Fin.castLE hk j)) =
        krylovSubmodule L b k := span_range_gramSchmidtNormed_krylov L b hk
  refine ⟨Q, ?_, ?_, Matrix.isUpperHessenberg_fin_iff.mpr ?_⟩
  · ext i j
    rw [← Matrix.mul_one Qᴴ, he, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.one_apply, orthonormal_iff_ite.mp ho]
  · intro k hk
    let e := EuclideanSpace.basisFun (Fin k) 𝕜
    let T := (Q.submatrix id (Fin.castLE hk)).toEuclideanLin
    have hTe (j : Fin k) : T (e j) = q (Fin.castLE hk j) := by
      dsimp only [T]
      rw [toEuclideanLin_basisFun_eq_toLp_col]
      rfl
    calc
      T.range = (Submodule.span 𝕜 (Set.range e)).map T := by
        rw [← OrthonormalBasis.coe_toBasis, e.toBasis.span_eq, Submodule.map_top]
      _ = _ := by
        rw [Submodule.map_span, ← Set.range_comp]
        refine Eq.trans ?_ (hprefix k hk)
        exact congrArg (fun g ↦ Submodule.span 𝕜 (Set.range g)) (funext hTe)
  · intro i j hij
    rw [he]
    exact inner_apply_eq_zero_of_orthonormal_krylov_prefix L b q ho hprefix hij

/-- **Gap 4.14.** Kaniel–Paige–Saad: the upper Ritz value has the Chebyshev lower bound from
the leading spectral separation and the angle of the initial vector. -/
theorem kaniel_paige_saad {n m : ℕ}
    (A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hA : A.IsHermitian)
    (b q : EuclideanSpace ℝ (Fin (n + 3))) (hb : ‖b‖ = 1) (hq : ‖q‖ = 1)
    (hvec : A.toEuclideanLin q = hA.eigenvalues₀ 0 • q)
    (hc : ⟪q, b⟫_ℝ ≠ 0)
    (hgap : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm (Fin.last (n + 2))) <
      hA.eigenvalues₀ 1)
    (Q : Matrix (Fin (n + 3)) (Fin (m + 1)) ℝ) (hQ : Qᴴ * Q = 1)
    (hK : Q.toEuclideanLin.range = krylovSubmodule A.toEuclideanLin b (m + 1)) :
    let top := hA.eigenvalues₀ 0
    let second := hA.eigenvalues₀ 1
    let bottom := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm (Fin.last (n + 2)))
    let angle := (1 - ⟪q, b⟫_ℝ ^ 2) / ⟪q, b⟫_ℝ ^ 2
    let t := (Polynomial.Chebyshev.T ℝ m).eval (1 + 2 * (top - second) / (second - bottom))
    let ritz := (isHermitian_conjTranspose_mul_mul Q hA).eigenvalues₀ 0
    top - (top - bottom) * angle / t ^ 2 ≤ ritz ∧ ritz ≤ top := by
  sorry

/-- **Gap 4.18.** Keldysh's local residue formula at a simple nonlinear eigenvalue. -/
theorem exists_analyticOnNhd_sub_inv_pole_of_simple_eigenvalue {n : ℕ}
    (F : ℂ → Matrix (Fin n) (Fin n) ℂ) {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀)
    (hd : (F z₀).det = 0) (hd' : deriv (fun z ↦ (F z).det) z₀ ≠ 0) :
    ∃ (v w : Fin n → ℂ) (r : ℝ) (R : ℂ → Matrix (Fin n) (Fin n) ℂ), 0 < r ∧
      F z₀ *ᵥ v = 0 ∧ (F z₀)ᴴ *ᵥ w = 0 ∧ dotProduct (star w) (deriv F z₀ *ᵥ v) = 1 ∧
      AnalyticOnNhd ℂ R (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, z ≠ z₀ → (F z).det ≠ 0 ∧
        (F z)⁻¹ = (z - z₀)⁻¹ • Matrix.vecMulVec v (star w) + R z := by
  sorry

/-- The block companion pencil, evaluated at `z`, of the matrix polynomial
`∑_{j ≤ d + 1} z ^ j D j` of degree at most `d + 1`: the first block row holds the
coefficients, with `z D (d + 1)` added in the last block column, and the other block rows
are `I` on the block diagonal and `-z I` on the block subdiagonal. -/
def blockCompanionPencil {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R :=
  fun (i, a) (j, b) ↦
    if i.val = 0 then D j.val a b + (if j.val = d then z * D (d + 1) a b else 0)
    else if a ≠ b then 0
    else if i = j then 1
    else if i.val = j.val + 1 then -z else 0

/-- The entries of the block companion pencil. -/
theorem blockCompanionPencil_apply {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (i j : Fin (d + 1)) (a b : Fin n) :
    blockCompanionPencil d D z (i, a) (j, b) =
      if i.val = 0 then D j.val a b + (if j.val = d then z * D (d + 1) a b else 0)
      else if a ≠ b then 0
      else if i = j then 1
      else if i.val = j.val + 1 then -z else 0 := (rfl)

/-- The lower rows of a block companion pencil encode the shift equations. -/
private theorem blockCompanionPencil_mulVec_succ {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (x : Fin (d + 1) × Fin n → R)
    (i : Fin d) (a : Fin n) :
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) =
      x (i.succ, a) - z * x (i.castSucc, a) := by
  have hentry (j : Fin (d + 1)) :
      (if i.succ = j then (1 : R) else if i.succ.val = j.val + 1 then -z else 0) *
        x (j, a) =
      (if j = i.succ then x (i.succ, a) else 0) -
        (if j = i.castSucc then z * x (i.castSucc, a) else 0) := by
    have h₁ : i.succ ≠ i.castSucc := by intro h; exact Nat.succ_ne_self _ (Fin.val_eq_of_eq h)
    have h₂ : i.succ.val = j.val + 1 ↔ j = i.castSucc := by
      simp only [Fin.val_succ, Nat.add_right_cancel_iff, Fin.ext_iff, Fin.val_castSucc, eq_comm]
    by_cases hs : j = i.succ
    · subst j
      simp [h₁]
    · by_cases hc : j = i.castSucc
      · subst j
        simp [h₁, Ne.symm h₁]
      · have heq : i.succ.val ≠ j.val + 1 := fun h ↦ hc (h₂.mp h)
        simp only [ite_eq_right (Ne.symm hs), ite_eq_right heq, ite_eq_right hs,
          ite_eq_right hc, zero_mul, sub_zero]
  calc
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) =
        ∑ j, ((if i.succ = j then 1 else if i.succ.val = j.val + 1 then -z else 0) *
          x (j, a)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a _ (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
      · simp only [blockCompanionPencil_apply, Fin.val_succ, Nat.succ_ne_zero, ite_false,
          ne_self_iff_false]
      · intro b _ hb
        simp [blockCompanionPencil_apply, Ne.symm hb]
    _ = _ := by
      simp only [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The leading row of the pencil evaluates the matrix polynomial on a lifted vector. -/
private theorem blockCompanionPencil_mulVec_zero {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (v : Fin n → R) (a : Fin n) :
    (blockCompanionPencil d D z *ᵥ fun x ↦ z ^ x.1.val * v x.2) (0, a) =
      ((∑ j ∈ Finset.range (d + 2), z ^ j • D j) *ᵥ v) a := by
  have hentry (j : Fin (d + 1)) (b : Fin n) :
      blockCompanionPencil d D z (0, a) (j, b) * (z ^ j.val * v b) =
      z ^ j.val * (D j.val a b * v b) +
        (if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0) := by
    by_cases hj : j = Fin.last d
    · subst j
      simp only [blockCompanionPencil_apply, Fin.val_zero, ite_true, Fin.val_last, pow_succ]
      ring
    · have hj' : j.val ≠ d := by simpa only [Fin.ext_iff, Fin.val_last] using hj
      simp only [blockCompanionPencil_apply, Fin.val_zero, hj', hj, ite_true, ite_false,
        add_zero]
      ring
  calc
    (blockCompanionPencil d D z *ᵥ fun x ↦ z ^ x.1.val * v x.2) (0, a) =
        (∑ j : Fin (d + 1), z ^ j.val * (D j.val *ᵥ v) a) +
          z ^ (d + 1) * (D (d + 1) *ᵥ v) a := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hentry, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j : Fin (d + 1) ↦ fun b : Fin n ↦
          if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j * (D j *ᵥ v) a), ← Finset.sum_range_succ,
        Matrix.sum_mulVec]
      simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The nonleading principal part of the companion pencil is block lower triangular
with identity blocks. -/
private theorem det_blockCompanionPencil_submatrix_succ {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    ((blockCompanionPencil d D z).submatrix
      (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
      (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))).det = 1 := by
  classical
  let B := (blockCompanionPencil d D z).submatrix
    (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
    (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
  let b (i : Fin d × Fin n) : (Fin d)ᵒᵈ := OrderDual.toDual i.1
  have hB : B.BlockTriangular b := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    have hij : i.val < j.val := h
    have hs : i.succ ≠ j.succ := fun he ↦ by
      have := Fin.val_eq_of_eq he
      simp only [Fin.val_succ] at this
      omega
    have hs' : i.val ≠ j.val + 1 := by omega
    simp [B, blockCompanionPencil_apply, hs, hs']
  rw [hB.det]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  suffices B.toSquareBlock b j = 1 by rw [this, Matrix.det_one]
  ext i k
  have h : i.1.1 = k.1.1 := i.2.trans k.2.symm
  have hk : i = k ↔ i.1.2 = k.1.2 := by
    constructor
    · exact fun he ↦ congrArg (fun t ↦ t.1.2) he
    · exact fun he ↦ Subtype.ext (Prod.ext h he)
  simp [B, Matrix.toSquareBlock_def, blockCompanionPencil_apply, h, Matrix.one_apply, hk]

/-- **Gap 4.19.** The determinant of the block companion pencil equals the polynomial
determinant, including the singular-polynomial case. -/
theorem det_blockCompanionPencil {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    (blockCompanionPencil d D z).det = (∑ j ∈ Finset.range (d + 2), z ^ j • D j).det := by
  classical
  let e : Fin n ⊕ (Fin d × Fin n) ≃ Fin (d + 1) × Fin n :=
    { toFun := Sum.elim (fun a ↦ (0, a)) (fun i ↦ (i.1.succ, i.2))
      invFun := fun i ↦ Fin.cases (.inl i.2) (fun k ↦ .inr (k, i.2)) i.1
      left_inv := by rintro (a | ⟨i, a⟩) <;> simp
      right_inv := by
        rintro ⟨i, a⟩
        induction i using Fin.cases <;> simp }
  let M := blockCompanionPencil d D z
  let S := M.submatrix e e
  let P := ∑ j ∈ Finset.range (d + 2), z ^ j • D j
  let delta (a : Fin n) : Fin n → R := Pi.single a 1
  let L : Matrix (Fin d × Fin n) (Fin n) R :=
    fun i a ↦ z ^ i.1.succ.val * delta a i.2
  let T : Matrix (Fin n ⊕ (Fin d × Fin n)) (Fin n ⊕ (Fin d × Fin n)) R :=
    fromBlocks 1 0 L 1
  have hT : T.det = 1 := by
    simp [T]
  have hcol (i : Fin n ⊕ (Fin d × Fin n)) (a : Fin n) :
      T i (.inl a) = z ^ (e i).1.val * delta a (e i).2 := by
    cases i with
    | inl b =>
      simp only [T, e, Equiv.coe_fn_mk, Sum.elim_inl, fromBlocks_apply₁₁,
        Fin.val_zero, pow_zero, one_mul, delta, Pi.single_apply, Matrix.one_apply, eq_comm]
    | inr b => rfl
  have hSTcol (i : Fin n ⊕ (Fin d × Fin n)) (a : Fin n) :
      (S * T) i (.inl a) =
        (M *ᵥ fun j ↦ z ^ j.1.val * delta a j.2) (e i) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
    simp only [S, Matrix.submatrix_apply, hcol]
  have h₁₁ : (S * T).toBlocks₁₁ = P := by
    ext a b
    dsimp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    rw [hSTcol]
    dsimp only [M, P, e, Equiv.coe_fn_mk, Sum.elim_inl]
    rw [blockCompanionPencil_mulVec_zero]
    dsimp only [delta]
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have h₂₁ : (S * T).toBlocks₂₁ = 0 := by
    ext p b
    rcases p with ⟨i, a⟩
    dsimp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    rw [hSTcol]
    dsimp only [M, e, Equiv.coe_fn_mk, Sum.elim_inr]
    rw [blockCompanionPencil_mulVec_succ, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  have h₂₂ : (S * T).toBlocks₂₂ = S.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    simp [T, Matrix.fromBlocks_multiply]
  have hS : S.toBlocks₂₂.det = 1 := det_blockCompanionPencil_submatrix_succ D z
  rw [← Matrix.det_submatrix_equiv_self e M, ← mul_one S.det, ← hT, ← Matrix.det_mul,
    ← Matrix.fromBlocks_toBlocks (S * T), h₁₁, h₂₁, h₂₂, Matrix.det_fromBlocks_zero₂₁,
    hS, mul_one]

/-- **Gap 4.19.** Kernel vectors of the pencil are exactly lifted polynomial kernel vectors. -/
theorem blockCompanionPencil_mulVec_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R)
    (x : Fin (d + 1) × Fin n → R) :
    blockCompanionPencil d D z *ᵥ x = 0 ↔
      ∃ v : Fin n → R, (∑ j ∈ Finset.range (d + 2), z ^ j • D j) *ᵥ v = 0 ∧
        ∀ i a, x (i, a) = z ^ i.val * v a := by
  constructor
  · intro h
    let v (a : Fin n) := x (0, a)
    have hlift (i : Fin (d + 1)) (a : Fin n) : x (i, a) = z ^ i.val * v a := by
      induction i using Fin.induction with
      | zero => simp [v]
      | succ i ih =>
        have hrow := congrFun h (i.succ, a)
        rw [blockCompanionPencil_mulVec_succ, Pi.zero_apply, sub_eq_zero] at hrow
        rw [hrow, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
    have hx : x = fun p ↦ z ^ p.1.val * v p.2 := funext fun (i, a) ↦ hlift i a
    refine ⟨v, funext fun a ↦ ?_, hlift⟩
    have hrow := congrFun h (0, a)
    rw [hx, blockCompanionPencil_mulVec_zero] at hrow
    exact hrow
  · rintro ⟨v, hv, hlift⟩
    have hx : x = fun p ↦ z ^ p.1.val * v p.2 := funext fun (i, a) ↦ hlift i a
    ext ⟨i, a⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [hx, blockCompanionPencil_mulVec_zero, hv]
      rfl
    · rw [blockCompanionPencil_mulVec_succ, hlift, hlift, Fin.val_succ, Fin.val_castSucc,
        pow_succ', mul_assoc, sub_self, Pi.zero_apply]

end NASC
