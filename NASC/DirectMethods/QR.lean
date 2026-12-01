/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Conditioning
public import NASC.FloatingPoint.RoundingError
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import NASC.Support.Algebra
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# QR factorization and least squares

Full and thin QR, Householder error accumulation, least squares and iterative refinement.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

/-- **Gap 3.9.** Full QR factorization of a matrix of any shape, including rank-deficient
input. -/
theorem exists_unitary_mul_upperTrapezoidal {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜),
      Q ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
        (∀ i j, j.val < i.val → R i j = 0) ∧ Q * R = A := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜; let g := EuclideanSpace.basisFun (Fin n) 𝕜
  let f (j : Fin m) := if h : j.val < n then A.toEuclideanLin (g ⟨j.val, h⟩) else 0
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let u := LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin m))
  let Q := u.toMatrix q.toBasis e.toBasis; let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨Q, R, u.toMatrix_mem_unitaryGroup q e, ?_, ?_⟩
  · intro i j hij
    have hj : j.val < m := hij.trans i.isLt; let j' : Fin m := ⟨j.val, hj⟩
    have hf : f j' = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]; rfl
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
  let : Invertible R := Matrix.invertibleOfIsUnitDet R hd; let W := R' * R⁻¹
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
    rw [hdiag, heq]; exact mul_pos (hp' i) (RCLike.inv_pos_of_pos (hp i))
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
  have hd := isUnit_det_of_isUpperTriangular hRt (fun i ↦ (hRp i).ne'); let Q := A * R⁻¹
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
    let B' (i : Fin (k + 1)) := B i.castSucc; let H' (i : Fin k) := H i.castSucc
    obtain ⟨Q, hQ, herr⟩ := ih B' H' (fun i ↦ hH i.castSucc) fun i ↦ by
      simpa only [B', H', Fin.castSucc_succ] using hstep i.castSucc
    let j := Fin.last k; let P := Q * (H j)ᵀ; have hP : Pᵀ * P = 1 := by
      have hright : H j * (H j)ᵀ = 1 := mul_eq_one_comm.mp (hH j)
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, hright]
    have hcopy₀ : B' 0 = B 0 := rfl; have hcopy₁ : B' (Fin.last k) = B j.castSucc := rfl
    rw [hcopy₀, hcopy₁] at herr; have hprev : ‖B j.castSucc‖ ≤ (1 + η) ^ k * ‖B 0‖ := by
      calc
        _ = ‖Q * B j.castSucc‖ := (frobenius_norm_mul_of_transpose_mul_eq_one Q _ hQ).symm
        _ ≤ ‖Q * B j.castSucc - B 0‖ + ‖B 0‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith only [herr]
    have hbalance : P * B j.succ - B 0 =
        P * (B j.succ - H j * B j.castSucc) + (Q * B j.castSucc - B 0) := by
      have hc : P * (H j * B j.castSucc) = Q * B j.castSucc := by
        dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H j)ᵀ, hH j, Matrix.one_mul]
      rw [Matrix.mul_sub, hc]; abel
    refine ⟨P, hP, ?_⟩; have hj : j.succ = Fin.last (k + 1) := Fin.succ_last k; rw [← hj, hbalance]
    calc
      _ ≤ ‖P * (B j.succ - H j * B j.castSucc)‖ + ‖Q * B j.castSucc - B 0‖ := norm_add_le _ _
      _ ≤ η * ‖B j.castSucc‖ + ((1 + η) ^ k - 1) * ‖B 0‖ := by
        rw [frobenius_norm_mul_of_transpose_mul_eq_one P _ hP]; exact add_le_add (hstep j) herr
      _ ≤ ((1 + η) ^ (k + 1) - 1) * ‖B 0‖ := by
        have hs := mul_le_mul_of_nonneg_left hprev hη; rw [pow_succ]; linarith only [hs]

/-- The reflection with unit normal vector is orthogonal. -/
theorem transpose_mul_householder_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    ((1 : Matrix ι ι ℝ) - 2 • Matrix.vecMulVec v v)ᵀ * (1 - 2 • Matrix.vecMulVec v v) = 1 := by
  let P := Matrix.vecMulVec v v; have hs : Pᵀ = P := by
    ext i j; exact mul_comm (v j) (v i)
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
  refine ⟨Q, hQ, ?_⟩; simpa only [mul_pow, frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply] using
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
  rw [map_sub, sub_eq_zero] at h'; rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, eq_comm]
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
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]; exact star_ne_zero.mpr hR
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
  let d := c / (1 - q); have hqd : q * d + c = d := by
    dsimp only [d]; have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq'); field_simp; ring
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

end NASC
