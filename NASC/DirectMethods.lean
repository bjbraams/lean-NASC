module

public import NASC.Conditioning
public import NASC.FloatingPoint.RoundingError
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Direct methods

LU, Cholesky and QR factorizations, exact partial pivoting and rounded elimination, Householder
error accumulation, normal equations, iterative refinement and elimination graphs. Gap numbers
refer to section 3 of `GAPS.md`. The least-squares proofs use Mathlib's adjoint criterion for a
residual minimizer. Thin QR uses TauCeti's Cholesky factorization and triangular unitary
uniqueness.

## Notation

* `u` is the unit roundoff and `γₙ = roundingGamma u n`, as in `NASC.FloatingPoint`.
* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`. The Householder accumulation uses the Frobenius norm.
  Positivity of an `RCLike` scalar uses `ComplexOrder`.

## Main definitions

* `IsLU`, `partialPivotStep`, `IsPartialPivotElimination`, `IsRoundedElimination`,
  `IsRoundedCholesky`, `eliminateVertex`, `eliminateVertices`.

## Main results

* `existsUnique_isLU_iff`, `IsLU.det_submatrix_castLE`, `IsLU.det_eq`: existence, uniqueness
  and pivots of the LU factorization.
* `exists_isLU_permuted_norm_le_one`: LU with partial pivoting.
* `IsPartialPivotElimination.norm_entry_le_two_pow`: growth by at most two per stage.
* `IsRoundedElimination.abs_residual_le`, `IsRoundedCholesky.abs_residual_le`: componentwise
  backward error of rounded elimination and Cholesky.
* `exists_unitary_mul_upperTrapezoidal`, `existsUnique_thinQR`: full and thin QR.
* `exists_orthogonal_mul_of_householder_step_bound`: accumulation of Householder errors.
* `minimizesLeastSquares_iff_normalEquation`, `minimizesLeastSquares_iff_of_thinQR`.
* `limsup_le_div_one_sub_of_le_mul_add`, `limsup_norm_le_of_refinement_bound`: the error floor
  of iterative refinement.
* `eliminateVertices_adj_iff_exists_walk`: the fill-path theorem.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

/-- `L U` is a factorization of `A` with `L` unit lower triangular and `U` upper triangular. -/
def IsLU {R : Type*} [CommRing R] {n : ℕ} (A L U : Matrix (Fin n) (Fin n) R) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A

/-- An LU factorization consists of the two triangularity conditions, the unit diagonal of
`L` and the product identity. -/
theorem isLU_iff {R : Type*} [CommRing R] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) R} :
    IsLU A L U ↔
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A := Iff.rfl

/-- **Gap 3.1.** The proper leading principal minors characterize uniqueness of LU. -/
theorem existsUnique_isLU_iff {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∃! LU : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜, IsLU A LU.1 LU.2) ↔
      ∀ (k : ℕ) (hk : k < n),
        (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
  sorry

/-- **Gap 3.1.** Leading principal determinants are products of the corresponding pivots. -/
theorem IsLU.det_submatrix_castLE {R : Type*} [CommRing R] {n k : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R} (h : IsLU A L U) (hk : k ≤ n) :
    (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  obtain ⟨hL, hdiag, hU, hmul⟩ := h
  let e := Fin.castLEEmb hk
  have hsub : (L * U).submatrix e e = L.submatrix e e * U.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_map Finset.univ e (fun a ↦ L (e i) a * U a (e j))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hka : k ≤ a.val := by
      by_contra! hak
      exact ha (Finset.mem_map.mpr ⟨⟨a.val, hak⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hia : e i < a := (Fin.is_lt i).trans_le hka
    simp only [hL (i := e i) (j := a) hia, zero_mul]
  have hL' : (L.submatrix e e).IsLowerTriangular :=
    fun _ _ hij ↦ hL hij
  have hU' : (U.submatrix e e).IsUpperTriangular :=
    fun _ _ hij ↦ hU hij
  calc
    _ = (L.submatrix e e * U.submatrix e e).det := by
      rw [← hsub, hmul]
      simp only [e, Fin.coe_castLEEmb]
    _ = _ := by
      rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL',
        Matrix.det_of_isUpperTriangular hU']
      simp only [Matrix.submatrix_apply, hdiag, Finset.prod_const_one, one_mul, e,
        Fin.coe_castLEEmb]

/-- The determinant of a matrix with an LU factorization is the determinant of `U`. -/
theorem IsLU.det_eq {R : Type*} [CommRing R] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) R}
    (h : IsLU A L U) : A.det = U.det := by
  rw [← h.2.2.2, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ h.1]
  simp only [h.2.1, Finset.prod_const_one, one_mul]

/-- **Gap 3.2.** Row pivots give an LU factorization with multipliers bounded by one. Then
`U.det ≠ 0 ↔ A.det ≠ 0` by `IsLU.det_eq` and `Matrix.det_permute`. -/
theorem exists_isLU_permuted_norm_le_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ (p : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜),
      IsLU (A.submatrix p id) L U ∧ ∀ i j, j < i → ‖L i j‖ ≤ 1 := by
  sorry

/-- A pivot step swaps the chosen row with the pivot position and performs elimination in
the trailing block. A zero pivot leaves the trailing rows unchanged. -/
def partialPivotStep {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k p : Fin n) : Matrix (Fin n) (Fin n) 𝕜 :=
  let B := A.submatrix (Equiv.swap k p) id
  fun i j ↦ if k < i ∧ k ≤ j then B i j - B i k / B k k * B k j else B i j

/-- The entries of a pivot step, in terms of the matrix with rows `k` and `p` swapped. -/
theorem partialPivotStep_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k p i j : Fin n) :
    partialPivotStep A k p i j =
      let B := A.submatrix (Equiv.swap k p) id
      if k < i ∧ k ≤ j then B i j - B i k / B k k * B k j else B i j := (rfl)

/-- A sequence of exact partial-pivoting stages, including the initial and final matrices. -/
def IsPartialPivotElimination {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  B 0 = A ∧ ∀ (k : Fin n), ∃ p : Fin n, k ≤ p ∧
    (∀ i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc p k‖) ∧
    B k.succ = partialPivotStep (B k.castSucc) k p

/-- A partial-pivoting elimination starts at `A` and passes from each stage to the next by a
pivot step at a row of maximal magnitude in the active column. -/
theorem isPartialPivotElimination_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} :
    IsPartialPivotElimination A B ↔ B 0 = A ∧ ∀ (k : Fin n), ∃ p : Fin n, k ≤ p ∧
      (∀ i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc p k‖) ∧
      B k.succ = partialPivotStep (B k.castSucc) k p := Iff.rfl

/-- **Gap 3.5.** Every entry grows by at most a factor of two per elimination stage, at every
stage including the final one. -/
theorem IsPartialPivotElimination.norm_entry_le_two_pow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}
    (h : IsPartialPivotElimination A B) {M : ℝ} (hM : ∀ i j, ‖A i j‖ ≤ M)
    (k : Fin (n + 1)) (i j : Fin n) :
    ‖B k i j‖ ≤ (2 : ℝ) ^ k.val * M := by
  have hbound (l : Fin (n + 1)) : ∀ i j, ‖B l i j‖ ≤ (2 : ℝ) ^ l.val * M := by
    induction l using Fin.induction with
    | zero => simpa only [h.1, Fin.val_zero, pow_zero, one_mul] using hM
    | succ l ih =>
      obtain ⟨p, _, hmax, hnext⟩ := h.2 l
      intro i j
      rw [hnext]
      let C := (B l.castSucc).submatrix (Equiv.swap l p) id
      have hC (a b : Fin n) : ‖C a b‖ ≤ 2 ^ l.val * M := ih (Equiv.swap l p a) b
      have hCn : 0 ≤ (2 : ℝ) ^ l.val * M := (norm_nonneg _).trans (hC i j)
      rw [Fin.val_succ, pow_succ]
      have hdouble : (2 : ℝ) ^ l.val * 2 * M = 2 ^ l.val * M + 2 ^ l.val * M := by ring
      rw [hdouble]
      dsimp only [partialPivotStep]
      split
      · rename_i hij
        have hdiv : ‖C i l / C l l‖ ≤ 1 := by
          rw [norm_div]
          by_cases h0 : ‖C l l‖ = 0
          · rw [h0, div_zero]
            exact zero_le_one
          · refine (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr ?_
            have hswap : l ≤ Equiv.swap l p i := by
              by_cases hip : i = p
              · simp [hip]
              · rw [Equiv.swap_apply_of_ne_of_ne hij.1.ne' hip]
                exact hij.1.le
            simpa only [C, Matrix.submatrix_apply, Equiv.swap_apply_left, id_eq] using hmax _ hswap
        refine (norm_sub_le _ _).trans (add_le_add (hC i j) ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans
          (by simpa only [one_mul] using hC l j)
      · exact (hC i j).trans (le_add_of_nonneg_right hCn)
  exact hbound k i j

/-- The computed stages of unpivoted Gaussian elimination, with independently rounded
divisions, products and subtractions. The first n pivot rows lie in the m input rows. -/
def IsRoundedElimination {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (u : ℝ)
    (B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  B 0 = A ∧ ∀ k : Fin n,
    let row := Fin.castLE hnm k
    (∀ j, k ≤ j → U k j = B k.castSucc row j) ∧
    (∀ j, j < k → U k j = 0) ∧
    L row k = 1 ∧
    (∀ i, i < row → L i k = 0) ∧
    (∀ i, row < i → B k.castSucc row k ≠ 0 ∧
      HasRelativeError u (B k.castSucc i k / B k.castSucc row k) (L i k) ∧
      ∀ j, k < j → ∃ p : ℝ, HasRelativeError u (L i k * U k j) p ∧
        HasRelativeError u (B k.castSucc i j - p) (B k.succ i j))

/-- Rounded elimination starts at `A`, reads row `k` of stage `k` into `U`, has a unit pivot in
`L`, and rounds each multiplier, product and subtraction below the pivot. -/
theorem isRoundedElimination_iff {m n : ℕ} {hnm : n ≤ m} {A L : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {u : ℝ} {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ} :
    IsRoundedElimination hnm A L U u B ↔ B 0 = A ∧ ∀ k : Fin n,
      (∀ j, k ≤ j → U k j = B k.castSucc (Fin.castLE hnm k) j) ∧
      (∀ j, j < k → U k j = 0) ∧
      L (Fin.castLE hnm k) k = 1 ∧
      (∀ i, i < Fin.castLE hnm k → L i k = 0) ∧
      (∀ i, Fin.castLE hnm k < i → B k.castSucc (Fin.castLE hnm k) k ≠ 0 ∧
        HasRelativeError u (B k.castSucc i k / B k.castSucc (Fin.castLE hnm k) k) (L i k) ∧
        ∀ j, k < j → ∃ p : ℝ, HasRelativeError u (L i k * U k j) p ∧
          HasRelativeError u (B k.castSucc i j - p) (B k.succ i j)) := Iff.rfl

/-- **Gap 3.3.** Rounded elimination yields an entrywise residual bound in terms of the
computed factors. -/
theorem IsRoundedElimination.abs_residual_le {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ}
    (h : IsRoundedElimination hnm A L U u B) (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1)
    (i : Fin m) (j : Fin n) :
    |(L * U) i j - A i j| ≤ roundingGamma u n * ∑ k, |L i k| * |U k j| := by
  sorry

/-- Upper triangular Cholesky data with the relative rounding model at each dot-product,
subtraction, square-root and division operation. -/
def IsRoundedCholesky {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : Prop :=
  R.IsUpperTriangular ∧ ∀ i j, i ≤ j →
    ∃ s : ℝ, ∃ sums : Fin (n + 1) → ℝ,
      sums 0 = 0 ∧
      s = sums i.castSucc ∧
      (∀ k : Fin n, k < i → ∃ q : ℝ,
        HasRelativeError u (R k i * R k j) q ∧
        (if k.val = 0 then sums k.succ = q else
          HasRelativeError u (sums k.castSucc + q) (sums k.succ))) ∧
      ∃ a : ℝ, (if i.val = 0 then a = A i j else HasRelativeError u (A i j - s) a) ∧
        if i = j then 0 < a ∧ HasRelativeError u (Real.sqrt a) (R i j)
        else R i i ≠ 0 ∧ HasRelativeError u (a / R i i) (R i j)

/-- Rounded Cholesky data: `R` is upper triangular and each entry with `i ≤ j` comes from a
rounded partial dot product, a rounded subtraction and a rounded square root or division. -/
theorem isRoundedCholesky_iff {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} {u : ℝ} :
    IsRoundedCholesky A R u ↔ R.IsUpperTriangular ∧ ∀ i j, i ≤ j →
      ∃ s : ℝ, ∃ sums : Fin (n + 1) → ℝ,
        sums 0 = 0 ∧
        s = sums i.castSucc ∧
        (∀ k : Fin n, k < i → ∃ q : ℝ,
          HasRelativeError u (R k i * R k j) q ∧
          (if k.val = 0 then sums k.succ = q else
            HasRelativeError u (sums k.castSucc + q) (sums k.succ))) ∧
        ∃ a : ℝ, (if i.val = 0 then a = A i j else HasRelativeError u (A i j - s) a) ∧
          if i = j then 0 < a ∧ HasRelativeError u (Real.sqrt a) (R i j)
          else R i i ≠ 0 ∧ HasRelativeError u (a / R i i) (R i j) := Iff.rfl

/-- **Gap 3.8.** A completed rounded Cholesky factorization has componentwise backward error
controlled by the Gram product of the entrywise absolute factor. -/
theorem IsRoundedCholesky.abs_residual_le {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ} (h : IsRoundedCholesky A R u) (hA : A.IsHermitian)
    (hu : 0 ≤ u) (hn : ((n + 1 : ℕ) : ℝ) * u < 1) (i j : Fin n) :
    |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * ∑ k, |R k i| * |R k j| := by
  sorry

/-- **Gap 3.9.** Full QR factorization of a matrix of any shape, including rank-deficient
input. -/
theorem exists_unitary_mul_upperTrapezoidal {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜),
      Q ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
        (∀ i j, j.val < i.val → R i j = 0) ∧ Q * R = A := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let g := EuclideanSpace.basisFun (Fin n) 𝕜
  let f (j : Fin m) := if h : j.val < n then A.toEuclideanLin (g ⟨j.val, h⟩) else 0
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let u := LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin m))
  let Q := u.toMatrix q.toBasis e.toBasis
  let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨Q, R, u.toMatrix_mem_unitaryGroup q e, ?_, ?_⟩
  · intro i j hij
    have hj : j.val < m := hij.trans i.isLt
    let j' : Fin m := ⟨j.val, hj⟩
    have hf : f j' = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      rfl
    rw [hR, ← hf]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f (hij : j' < i)
  · have hQ : Q = LinearMap.toMatrix q.toBasis e.toBasis LinearMap.id := rfl
    rw [hQ, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- An upper triangular matrix with nonzero diagonal is invertible. -/
private theorem isUnit_det_of_isUpperTriangular {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.IsUpperTriangular) (hd : ∀ i, R i i ≠ 0) :
    IsUnit R.det := by
  rw [det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- Upper triangular factors with positive diagonal have unique products with isometric columns. -/
private theorem thinQR_unique {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {Q Q' : Matrix (Fin m) (Fin n) 𝕜} {R R' : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Qᴴ * Q = 1) (hQ' : Q'ᴴ * Q' = 1) (hR : R.IsUpperTriangular)
    (hR' : R'.IsUpperTriangular) (hp : ∀ i, 0 < R i i) (hp' : ∀ i, 0 < R' i i)
    (h : Q' * R' = Q * R) : Q' = Q ∧ R' = R := by
  have hd := isUnit_det_of_isUpperTriangular hR (fun i ↦ (hp i).ne')
  let : Invertible R := Matrix.invertibleOfIsUnitDet R hd
  let W := R' * R⁻¹
  have hWq : Q' * W = Q := by
    have hW : W = R' * R⁻¹ := rfl
    rw [hW, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  have hWu : W ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    calc
      Wᴴ * W = (Q' * W)ᴴ * (Q' * W) := by
        have hc : (Q' * W)ᴴ = Wᴴ * Q'ᴴ := conjTranspose_mul _ _
        rw [hc, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Q'ᴴ, hQ', Matrix.one_mul]
      _ = 1 := by rw [hWq, hQ]
  have hir : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  have hwp (i : Fin n) : 0 < W i i := by
    have hdiag : W i i = R' i i * R⁻¹ i i :=
      Matrix.mul_apply_diag_of_isUpperTriangular hR' hir i
    have heq : R⁻¹ i i = (R i i)⁻¹ :=
      eq_inv_of_mul_eq_one_left (Matrix.inv_apply_diag_mul_of_isUpperTriangular hR i)
    rw [hdiag, heq]
    exact mul_pos (hp' i) (RCLike.inv_pos_of_pos (hp i))
  -- TauCeti's upper triangular unitary uniqueness applies to the change of factor.
  have hw : W = 1 :=
    Matrix.IsUpperTriangular.eq_one_of_mem_unitaryGroup (M := W) (hR'.mul hir) hWu hwp
  refine ⟨by simpa only [hw, Matrix.mul_one] using hWq, ?_⟩
  calc
    R' = W * R := by
      have hW : W = R' * R⁻¹ := rfl
      rw [hW, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    _ = R := by rw [hw, Matrix.one_mul]

/-- **Gap 3.9.** The thin QR factorization with positive diagonal is unique at full rank. -/
theorem existsUnique_thinQR {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : Function.Injective A.toEuclideanLin) :
    ∃! QR : Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      QR.1ᴴ * QR.1 = 1 ∧ QR.2.IsUpperTriangular ∧
      (∀ i, 0 < QR.2 i i) ∧ QR.1 * QR.2 = A := by
  have hmul : Function.Injective A.mulVec := by
    intro x y h
    have hxy : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) :=
      congrArg (WithLp.toLp 2) h
    exact congrArg WithLp.ofLp (hA hxy)
  -- TauCeti's Cholesky factor gives the positive diagonal and normalizes the column Gram matrix.
  have hGram := Matrix.PosDef.conjTranspose_mul_self A hmul
  obtain ⟨R, hRt, hRp, hR⟩ := hGram.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hd := isUnit_det_of_isUpperTriangular hRt (fun i ↦ (hRp i).ne')
  let Q := A * R⁻¹
  have hQ : Qᴴ * Q = 1 := calc
    Qᴴ * Q = (R⁻¹)ᴴ * (Aᴴ * A) * R⁻¹ := by simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
    _ = (R * R⁻¹)ᴴ * (R * R⁻¹) := by
      simp only [← hR, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hd, conjTranspose_one, Matrix.one_mul]
  have hQR : Q * R = A := by
    have hQc : Q = A * R⁻¹ := rfl
    rw [hQc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  refine ⟨(Q, R), ⟨hQ, hRt, hRp, hQR⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨hQ', hRt', hRp', hQR'⟩
  have ⟨hq, hr⟩ := thinQR_unique hQ hQ' hRt hRt' hRp hRp' (hQR'.trans hQR.symm)
  exact Prod.ext hq hr

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- The squared Frobenius norm of a real matrix is the sum of its squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The trace of the column Gram matrix is the squared Frobenius norm. -/
theorem trace_transpose_mul_eq_frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (Aᵀ * A).trace = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  exact Finset.sum_comm

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_of_transpose_mul_eq_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (hQ : Qᵀ * Q = 1) : ‖Q * B‖ = ‖B‖ := by
  have he : ‖Q * B‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [← trace_transpose_mul_eq_frobenius_norm_sq, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, trace_transpose_mul_eq_frobenius_norm_sq]
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.ge)

/-- The product of the inverse updates returns a perturbed orthogonal iteration to
its initial frame, with multiplicative accumulation of its relative local errors. -/
theorem exists_frobenius_norm_mul_sub_le_of_orthogonal_step {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {k : ℕ}
    (B : Fin (k + 1) → Matrix ι κ ℝ) (H : Fin k → Matrix ι ι ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hH : ∀ i, (H i)ᵀ * H i = 1)
    (hstep : ∀ i, ‖B i.succ - H i * B i.castSucc‖ ≤ η * ‖B i.castSucc‖) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧
      ‖Q * B (Fin.last k) - B 0‖ ≤ ((1 + η) ^ k - 1) * ‖B 0‖ := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    let B' (i : Fin (k + 1)) := B i.castSucc
    let H' (i : Fin k) := H i.castSucc
    obtain ⟨Q, hQ, herr⟩ := ih B' H' (fun i ↦ hH i.castSucc) fun i ↦ by
      simpa only [B', H', Fin.castSucc_succ] using hstep i.castSucc
    let j := Fin.last k
    let P := Q * (H j)ᵀ
    have hP : Pᵀ * P = 1 := by
      have hright : H j * (H j)ᵀ = 1 := mul_eq_one_comm.mp (hH j)
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, hright]
    have hcopy₀ : B' 0 = B 0 := rfl
    have hcopy₁ : B' (Fin.last k) = B j.castSucc := rfl
    rw [hcopy₀, hcopy₁] at herr
    have hprev : ‖B j.castSucc‖ ≤ (1 + η) ^ k * ‖B 0‖ := by
      calc
        _ = ‖Q * B j.castSucc‖ := (frobenius_norm_mul_of_transpose_mul_eq_one Q _ hQ).symm
        _ ≤ ‖Q * B j.castSucc - B 0‖ + ‖B 0‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith only [herr]
    have hbalance : P * B j.succ - B 0 =
        P * (B j.succ - H j * B j.castSucc) + (Q * B j.castSucc - B 0) := by
      have hc : P * (H j * B j.castSucc) = Q * B j.castSucc := by
        dsimp only [P]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H j)ᵀ, hH j, Matrix.one_mul]
      rw [Matrix.mul_sub, hc]
      abel
    refine ⟨P, hP, ?_⟩
    have hj : j.succ = Fin.last (k + 1) := Fin.succ_last k
    rw [← hj, hbalance]
    calc
      _ ≤ ‖P * (B j.succ - H j * B j.castSucc)‖ + ‖Q * B j.castSucc - B 0‖ := norm_add_le _ _
      _ ≤ η * ‖B j.castSucc‖ + ((1 + η) ^ k - 1) * ‖B 0‖ := by
        rw [frobenius_norm_mul_of_transpose_mul_eq_one P _ hP]
        exact add_le_add (hstep j) herr
      _ ≤ ((1 + η) ^ (k + 1) - 1) * ‖B 0‖ := by
        have hs := mul_le_mul_of_nonneg_left hprev hη
        rw [pow_succ]
        linarith only [hs]

/-- The reflection with unit normal vector is orthogonal. -/
theorem transpose_mul_householder_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    ((1 : Matrix ι ι ℝ) - 2 • Matrix.vecMulVec v v)ᵀ * (1 - 2 • Matrix.vecMulVec v v) = 1 := by
  let P := Matrix.vecMulVec v v
  have hs : Pᵀ = P := by
    ext i j
    exact mul_comm (v j) (v i)
  have hp : P * P = P := by
    ext i j
    calc
      (P * P) i j = v i * (∑ a, v a ^ 2) * v j := by
        simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ ↦ by ring)
      _ = P i j := by rw [h, mul_one]; rfl
  -- Naming the rank-one matrix lets the idempotence relation simplify the expansion.
  change ((1 : Matrix ι ι ℝ) - 2 • P)ᵀ * (1 - 2 • P) = 1
  simp only [two_nsmul, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hs,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hp]
  abel

/-- **Gap 3.10.** Accumulation of local normwise backward errors in a sequence of
orthogonal Householder updates. The input per-stage bound is relative to the current block. -/
theorem exists_orthogonal_mul_of_householder_step_bound {m n k : ℕ}
    (B : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → Fin m → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hv : ∀ i, ∑ j, v i j ^ 2 = 1)
    (hstep : ∀ i : Fin k,
      let H : Matrix (Fin m) (Fin m) ℝ := 1 - 2 • (Matrix.vecMulVec (v i) (v i))
      ∑ j, ∑ l, (B i.succ j l - (H * B i.castSucc) j l) ^ 2 ≤
        η ^ 2 * ∑ j, ∑ l, (B i.castSucc j l) ^ 2) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, Qᵀ * Q = 1 ∧
      ∑ j, ∑ l, ((Q * B (Fin.last k)) j l - B 0 j l) ^ 2 ≤
        ((1 + η) ^ k - 1) ^ 2 * ∑ j, ∑ l, (B 0 j l) ^ 2 := by
  let H (i : Fin k) := 1 - 2 • Matrix.vecMulVec (v i) (v i)
  have hH (i : Fin k) := transpose_mul_householder_eq_one (v i) (hv i)
  have hs (i : Fin k) : ‖B i.succ - H i * B i.castSucc‖ ≤ η * ‖B i.castSucc‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hη (norm_nonneg _))
    simpa only [mul_pow, frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply] using hstep i
  obtain ⟨Q, hQ, hB⟩ := exists_frobenius_norm_mul_sub_le_of_orthogonal_step B H hη hH hs
  refine ⟨Q, hQ, ?_⟩
  simpa only [mul_pow, frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply] using
    pow_le_pow_left₀ (norm_nonneg _) hB 2

end Frobenius

/-- **Gap 3.11.** Euclidean least-squares minimizers are exactly the solutions of the
matrix normal equations. -/
theorem minimizesLeastSquares_iff_normalEquation {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin m))
    (x : EuclideanSpace 𝕜 (Fin n)) :
    MinimizesLeastSquares A b x ↔
      (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b := by
  rw [minimizesLeastSquares_iff]
  have h := ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero
    A.toEuclideanLin.toContinuousLinearMap b x
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  have h' : (∀ y, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖) ↔
      Aᴴ.toEuclideanLin (b - A.toEuclideanLin x) = 0 := h
  rw [map_sub, sub_eq_zero] at h'
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, eq_comm]
  exact h'

/-- **Gap 3.11.** A thin QR factorization reduces least squares to a triangular solve. -/
theorem minimizesLeastSquares_iff_of_thinQR {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A Q : Matrix (Fin m) (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}
    {b : EuclideanSpace 𝕜 (Fin m)} {x : EuclideanSpace 𝕜 (Fin n)}
    (hA : Q * R = A) (hQ : Qᴴ * Q = 1) (hR : R.det ≠ 0) :
    MinimizesLeastSquares A b x ↔ x = (R⁻¹).toEuclideanLin (Qᴴ.toEuclideanLin b) := by
  rw [minimizesLeastSquares_iff_normalEquation, ← hA, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (Rᴴ) Qᴴ (Q * R), ← Matrix.mul_assoc Qᴴ Q R, hQ, one_mul,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply]
  have hU : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hinv (S : Matrix (Fin n) (Fin n) 𝕜) (hS : IsUnit S.det) (v : EuclideanSpace 𝕜 (Fin n)) :
      (S⁻¹).toEuclideanLin (S.toEuclideanLin v) = v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul S hS,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hconj : IsUnit Rᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr hR
  have hinj : Function.Injective (Rᴴ.toEuclideanLin) :=
    Function.LeftInverse.injective (hinv _ hconj)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (hinv R hU x).symm.trans (congrArg (R⁻¹).toEuclideanLin (hinj h))
  · subst x
    rw [← LinearMap.comp_apply R.toEuclideanLin (R⁻¹).toEuclideanLin,
      ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv R hU, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- **Gap 3.14.** A nonnegative sequence with `aᵢ₊₁ ≤ q aᵢ + c` and `0 ≤ q < 1` has
`limsup aᵢ ≤ c / (1 - q)`. The hypothesis `0 ≤ q` is needed: `q = -1`, `c = 1` and the
sequence `1, 0, 1, 0, …` give limsup `1 > 1 / 2`. -/
theorem limsup_le_div_one_sub_of_le_mul_add (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {q c : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (h : ∀ i, a (i + 1) ≤ q * a i + c) :
    Filter.limsup a Filter.atTop ≤ c / (1 - q) := by
  let d := c / (1 - q)
  have hqd : q * d + c = d := by
    dsimp only [d]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq')
    field_simp
    ring
  have hbound (i : ℕ) : a i ≤ q ^ i * (a 0 - d) + d := by
    induction i with
    | zero => simp only [pow_zero, one_mul, sub_add_cancel, le_refl]
    | succ i ih =>
      calc
        _ ≤ q * a i + c := h i
        _ ≤ q * (q ^ i * (a 0 - d) + d) + c := add_le_add_left (mul_le_mul_of_nonneg_left ih hq) c
        _ = _ := by rw [pow_succ]; nlinarith only [hqd]
  have hlim : Filter.Tendsto (fun i : ℕ ↦ q ^ i * (a 0 - d) + d) Filter.atTop (nhds d) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (a 0 - d)).add_const d
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop ha
  · exact (hlim.eventually_le_const hb).mono fun i hi ↦ (hbound i).trans hi

/-- **Gap 3.14.** A uniform contraction bound and a bounded perturbation give the
limiting error floor for iterative refinement. -/
theorem limsup_norm_le_of_refinement_bound {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) {q c : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ i, ‖x (i + 1) - x₀‖ ≤ q * ‖x i - x₀‖ + c) :
    Filter.limsup (fun i ↦ ‖x i - x₀‖) Filter.atTop ≤ c / (1 - q) :=
  limsup_le_div_one_sub_of_le_mul_add _ (fun _ ↦ norm_nonneg _) hq hq' h

/-- An elimination graph on the same vertices after making a vertex's neighbors a clique
and isolating that vertex. -/
def eliminateVertex {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j)
  symm := by
    constructor
    intro i j h
    obtain ⟨hij, hiv, hjv, h⟩ := h
    exact ⟨hij.symm, hjv, hiv, h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- After eliminating `v`, two distinct vertices other than `v` are adjacent when they were
adjacent or both were adjacent to `v`. -/
theorem eliminateVertex_adj {V : Type*} {G : SimpleGraph V} {v i j : V} :
    (eliminateVertex G v).Adj i j ↔
      i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j) := Iff.rfl

/-- Eliminate the vertices in an ordered list from a graph. -/
def eliminateVertices {V : Type*} (G : SimpleGraph V) (vs : List V) : SimpleGraph V :=
  vs.foldl eliminateVertex G

/-- Eliminating no vertex leaves the graph unchanged. -/
@[simp]
theorem eliminateVertices_nil {V : Type*} (G : SimpleGraph V) : eliminateVertices G [] = G :=
  (rfl)

/-- Eliminating `v :: vs` eliminates `v` first and then the vertices of `vs` in order. -/
@[simp]
theorem eliminateVertices_cons {V : Type*} (G : SimpleGraph V) (v : V) (vs : List V) :
    eliminateVertices G (v :: vs) = eliminateVertices (eliminateVertex G v) vs := (rfl)

/-- Expanding the edges of an elimination-graph walk inserts only the eliminated vertex. -/
private theorem exists_walk_of_eliminateVertex_walk {V : Type*} {G : SimpleGraph V} {v i j : V}
    (w : (eliminateVertex G v).Walk i j) :
    ∃ u : G.Walk i j, ∀ a ∈ u.support, a = v ∨ a ∈ w.support := by
  induction w with
  | nil => exact ⟨.nil, fun _ h ↦ Or.inr h⟩
  | @cons i k j h w ih =>
    obtain ⟨u, hu⟩ := ih
    rcases (eliminateVertex_adj.mp h).2.2.2 with hG | ⟨hiv, hvk⟩
    · refine ⟨u.cons hG, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)
    · refine ⟨(u.cons hvk).cons hiv, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)

/-- A walk whose endpoints survive elimination can be shortened to avoid the eliminated vertex. -/
private theorem exists_eliminateVertex_walk_of_walk {V : Type*} {G : SimpleGraph V}
    {v i j : V} (w : G.Walk i j) (hi : i ≠ v) (hj : j ≠ v) :
    ∃ u : (eliminateVertex G v).Walk i j, u.support ⊆ w.support := by
  classical
  suffices h : ∀ N : ℕ, ∀ {a b : V} (p : G.Walk a b), a ≠ v → b ≠ v →
      p.length ≤ N → ∃ u : (eliminateVertex G v).Walk a b, u.support ⊆ p.support by
    exact h w.length w hi hj le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro i j w hi hj hlen
    cases w with
    | nil => exact ⟨.nil, List.Subset.refl _⟩
    | @cons i k j hik w =>
      by_cases hk : k = v
      · subst k
        cases w with
        | nil => exact (hj rfl).elim
        | @cons k l j hkl w =>
          have hshort : w.length < N := by
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          obtain ⟨u, hu⟩ := ih w.length hshort w hkl.ne.symm hj le_rfl
          by_cases hil : i = l
          · subst l
            exact ⟨u, fun _ ha ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))⟩
          · have he : (eliminateVertex G v).Adj i l :=
              eliminateVertex_adj.mpr ⟨hil, hi, hkl.ne.symm, Or.inr ⟨hik, hkl⟩⟩
            refine ⟨u.cons he, fun a ha ↦ ?_⟩
            rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))
      · have hshort : w.length < N := by
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
        obtain ⟨u, hu⟩ := ih w.length hshort w hk hj le_rfl
        have he : (eliminateVertex G v).Adj i k :=
          eliminateVertex_adj.mpr ⟨hik.ne, hi, hk, Or.inl hik⟩
        refine ⟨u.cons he, fun a ha ↦ ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hu ha)

/-- An eliminated vertex cannot occur along a walk starting at a surviving vertex. -/
private theorem ne_of_mem_eliminateVertex_walk {V : Type*} {G : SimpleGraph V}
    {v i j a : V} (w : (eliminateVertex G v).Walk i j) (hi : i ≠ v)
    (ha : a ∈ w.support) : a ≠ v := by
  induction w with
  | nil => exact fun h ↦ hi ((List.mem_singleton.mp ha).symm.trans h)
  | @cons s k t h w ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hi
    · exact ih (eliminateVertex_adj.mp h).2.2.1 hm

/-- **Gap 3.15.** The fill-path characterization after eliminating a list of vertices.
The walk formulation allows loop removal without changing the surviving endpoints. -/
theorem eliminateVertices_adj_iff_exists_walk {V : Type*} (G : SimpleGraph V)
    (vs : List V) {i j : V} (hij : i ≠ j) (hi : i ∉ vs) (hj : j ∉ vs) :
    (eliminateVertices G vs).Adj i j ↔
      ∃ w : G.Walk i j, ∀ v ∈ w.support, v = i ∨ v = j ∨ v ∈ vs := by
  induction vs generalizing G with
  | nil =>
    rw [eliminateVertices_nil]
    refine ⟨fun h ↦ ⟨h.toWalk, ?_⟩, ?_⟩
    · simp [SimpleGraph.Walk.support]
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact (hij rfl).elim
      | @cons i k j h w =>
        have hk := hw k (List.mem_cons_of_mem _ w.start_mem_support)
        rcases hk with he | he | he
        · exact (h.ne he.symm).elim
        · exact he ▸ h
        · exact (List.not_mem_nil he).elim
  | cons v vs ih =>
    have hi' : i ≠ v := fun h ↦ hi (List.mem_cons.mpr (Or.inl h))
    have hj' : j ≠ v := fun h ↦ hj (List.mem_cons.mpr (Or.inl h))
    rw [eliminateVertices_cons,
      ih (eliminateVertex G v) (fun h ↦ hi (List.mem_cons_of_mem _ h))
        (fun h ↦ hj (List.mem_cons_of_mem _ h))]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_walk_of_eliminateVertex_walk w
      refine ⟨u, fun a ha ↦ ?_⟩
      rcases hu a ha with h | h
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
      · exact (hw a h).imp_right (Or.imp_right (List.mem_cons_of_mem _))
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_eliminateVertex_walk_of_walk w hi' hj'
      refine ⟨u, fun a ha ↦ ?_⟩
      have hav := ne_of_mem_eliminateVertex_walk u hi' ha
      exact (hw a (hu ha)).imp_right (Or.imp_right fun h ↦ (List.mem_cons.mp h).resolve_left hav)

end NASC
