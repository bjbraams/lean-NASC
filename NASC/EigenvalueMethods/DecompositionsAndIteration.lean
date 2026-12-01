/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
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
# Matrix decompositions and eigenvector iteration

Schur and singular value decompositions, power iteration, Rayleigh quotient iteration and
resolvent poles at simple eigenvalues.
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

end NASC
