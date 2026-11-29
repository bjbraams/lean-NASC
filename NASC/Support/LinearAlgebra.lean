module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Matrix and inner-product helpers

Topic-free linear algebra used by several files of the library.

## Main definitions

* `NASC.det_symmTridiagonal_succ_succ`: determinant recurrence for symmetric tridiagonal matrices.
* `NASC.symmTridiagonal d e n`: the symmetric tridiagonal matrix with diagonal `d` and
  off-diagonal `e`.

## Main results

* `NASC.sum_mul_real_inner_nonneg_of_posSemidef`: nonnegativity of the Hilbert-space
  form of a positive semidefinite matrix, using Mathlib’s matrix square root.
* `NASC.l2_opNorm_unitary_mul_mul_conjTranspose`: unitary similarity preserves the Euclidean
  operator norm.
* `NASC.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one`: in a complex Banach algebra,
  `aᵏ → 0` iff the spectral radius of `a` is less than one.
* `NASC.tendsto_matrix_zero_of_tendsto_toEuclideanLin_single`: convergence of matrices from
  convergence on the coordinate vectors.
* `NASC.sq_sum_inner_le_sum_mul_sum_div`: the weighted Cauchy–Schwarz inequality for a finite
  sum of inner products.
* `NASC.norm_comp_starProjection_eq_norm_comp_subtypeL`: the restricted operator norm.
* `NASC.exists_unit_eq_smul_of_inner_eq_norm_sq_sub`: the bottom Rayleigh eigenvector
  for a norm-difference quadratic form, using Mathlib’s Rayleigh extremum theorem.
* `NASC.norm_symm_le_of_mul_sq_le_real_inner`: a coercive bound for an inverse.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter

/-- The symmetric tridiagonal matrix of order `n` with diagonal entries `d i` and the entry
`e (i + 1)` in positions `(i, i + 1)` and `(i + 1, i)`. The value `e 0` is not used. -/
def symmTridiagonal {R : Type*} [Zero R] (d e : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then d i.val else if i.val + 1 = j.val then e j.val
    else if j.val + 1 = i.val then e i.val else 0

/-- The entries of `symmTridiagonal d e n`. -/
theorem symmTridiagonal_apply {R : Type*} [Zero R] (d e : ℕ → R) (n : ℕ) (i j : Fin n) :
    symmTridiagonal d e n i j =
      if i = j then d i.val else if i.val + 1 = j.val then e j.val
        else if j.val + 1 = i.val then e i.val else 0 := by
  unfold symmTridiagonal
  rfl

/-- A symmetric tridiagonal matrix is symmetric. -/
theorem symmTridiagonal_isSymm {R : Type*} [Zero R] (d e : ℕ → R) (n : ℕ) :
    (symmTridiagonal d e n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmTridiagonal_apply, eq_comm (a := j)]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)

/-- Removing the last row and column of a symmetric tridiagonal matrix gives the
leading tridiagonal section. -/
theorem symmTridiagonal_submatrix_castSucc {R : Type*} [Zero R] (d e : ℕ → R) (n : ℕ) :
    (symmTridiagonal d e (n + 1)).submatrix Fin.castSucc Fin.castSucc =
      symmTridiagonal d e n := by
  ext i j
  simp only [Matrix.submatrix_apply, symmTridiagonal_apply, Fin.castSucc_inj, Fin.val_castSucc]

/-- The cofactor deleting the last row and next-to-last column has a single nonzero entry
in its last column, with the trailing off-diagonal entry at the bottom. The argument
uses the same Laplace expansion as Mathlib's path-matrix recurrence. -/
private theorem det_symmTridiagonal_submatrix_last_previous {R : Type*} [CommRing R]
    (d e : ℕ → R) (n : ℕ) :
    ((symmTridiagonal d e (n + 2)).submatrix Fin.castSucc
      (Fin.castSucc (Fin.last n)).succAbove).det =
      e (n + 1) * (symmTridiagonal d e n).det := by
  let B := (symmTridiagonal d e (n + 2)).submatrix Fin.castSucc
    (Fin.castSucc (Fin.last n)).succAbove
  have hlast : B (Fin.last n) (Fin.last n) = e (n + 1) := by
    simp [B, symmTridiagonal_apply, Fin.castSucc_ne_last]
  have hzero (i : Fin n) : B i.castSucc (Fin.last n) = 0 := by
    simp only [B, Matrix.submatrix_apply, Fin.succAbove_castSucc_self, Fin.succ_last,
      symmTridiagonal_apply, Fin.castSucc_ne_last, Fin.val_castSucc, Fin.val_last, ite_false]
    have hi := i.isLt
    split_ifs <;> first | rfl | omega
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = symmTridiagonal d e n := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Fin.succAbove_castSucc_of_lt _ _ j.castSucc_lt_last,
      symmTridiagonal_apply, Fin.castSucc_inj, Fin.val_castSucc]
  have hdet : B.det = e (n + 1) * (symmTridiagonal d e n).det := by
    rw [Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
    simp only [Fin.succAbove_last, Fin.val_last, hlast, hzero, hminor, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Even.neg_one_pow (⟨n, rfl⟩ : Even (n + n)), one_mul]
  exact hdet

/-- Expanding along the last row gives the determinant recurrence for a symmetric
tridiagonal matrix, where the second term uses the square of the last off-diagonal entry.
This adapts the path-matrix recurrence in Mathlib's Cartan matrix development. -/
theorem det_symmTridiagonal_succ_succ {R : Type*} [CommRing R] (d e : ℕ → R) (n : ℕ) :
    (symmTridiagonal d e (n + 2)).det =
      d (n + 1) * (symmTridiagonal d e (n + 1)).det -
        e (n + 1) ^ 2 * (symmTridiagonal d e n).det := by
  rw [Matrix.det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  simp only [Fin.succAbove_last, symmTridiagonal_submatrix_castSucc, Fin.val_last,
    Even.neg_one_pow (⟨n + 1, rfl⟩ : Even (n + 1 + (n + 1))), one_mul]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [det_symmTridiagonal_submatrix_last_previous, Fin.val_castSucc, Fin.val_last,
      Odd.neg_one_pow ⟨n, by omega⟩]
    have hnot : n + 1 + 1 ≠ n := by omega
    simp only [symmTridiagonal_apply, Ne.symm (Fin.castSucc_ne_last _),
      Fin.val_last, Fin.val_castSucc, ite_true, ite_false, hnot]
    ring
  · intro j _ hj
    have hjlt : j.val < n := by
      have hj' := Fin.val_ne_of_ne hj
      have hjb := j.isLt
      simp only [Fin.val_last] at hj'
      omega
    have hzero : symmTridiagonal d e (n + 2) (Fin.last (n + 1)) j.castSucc = 0 := by
      simp only [symmTridiagonal_apply, Ne.symm (Fin.castSucc_ne_last _), Fin.val_castSucc,
        Fin.val_last, ite_false]
      split_ifs <;> first | rfl | omega
    rw [hzero, mul_zero, zero_mul]

/-- Unitary similarity preserves the Euclidean operator norm. -/
theorem l2_opNorm_unitary_mul_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) 𝕜} (hW : W ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (Y : Matrix (Fin n) (Fin n) 𝕜) : ‖W * Y * Wᴴ‖ = ‖Y‖ := by
  rw [← Matrix.star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW),
    CStarRing.norm_mem_unitary_mul _ hW]

/-- In a complex Banach algebra, powers tend to zero precisely below spectral radius one. -/
theorem tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    Tendsto (fun k : ℕ ↦ a ^ k) atTop (nhds 0) ↔ spectralRadius ℂ a < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one,
    tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro h
    obtain ⟨k, hk, hnorm⟩ := ((eventually_ne_atTop (0 : ℕ)).and
      (h.eventually_lt_const zero_lt_one)).exists
    exact (pow_lt_one_iff_of_nonneg (gelfandRadius_nonneg a) hk).mp
      ((gelfandRadius_pow_le_norm_pow a hk).trans_lt hnorm)
  · intro h
    obtain ⟨q, haq, hq⟩ := exists_between h
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a haq
    have hlim : Tendsto (fun k : ℕ ↦ C * q ^ k) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          ((gelfandRadius_nonneg a).trans haq.le) hq).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) hC

/-- A sequence of square matrices whose action on each coordinate vector tends to zero
converges to zero in the operator norm. -/
theorem tendsto_matrix_zero_of_tendsto_toEuclideanLin_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) 𝕜}
    (h : ∀ j : Fin n, Tendsto (fun k ↦ (A k).toEuclideanLin (EuclideanSpace.single j 1))
      atTop (nhds 0)) : Tendsto A atTop (nhds 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) i).continuousAt.tendsto.comp (h j)
  simpa only [Function.comp_def, EuclideanSpace.single, Matrix.toLpLin_apply, PiLp.ofLp_single,
    WithLp.ofLp_toLp, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    PiLp.zero_apply, Matrix.zero_apply] using hcoord

/-- Weighted Cauchy--Schwarz inequality for a finite sum of inner products:
`(∑ ⟪aᵢ, bᵢ⟫)² ≤ (∑ wᵢ ‖aᵢ‖²) (∑ ‖bᵢ‖² / wᵢ)` for positive weights. -/
theorem sq_sum_inner_le_sum_mul_sum_div {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (a b : ι → H) :
    (∑ i ∈ s, inner ℝ (a i) (b i)) ^ 2 ≤
      (∑ i ∈ s, w i * ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 / w i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    fun i hi ↦ ?_
  · exact mul_nonneg (hw i hi).le (sq_nonneg _)
  · exact div_nonneg (sq_nonneg _) (hw i hi).le
  calc
    inner ℝ (a i) (b i) ^ 2 ≤ (‖a i‖ * ‖b i‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = w i * ‖a i‖ ^ 2 * (‖b i‖ ^ 2 / w i) := by field_simp [(hw i hi).ne']

open scoped MatrixOrder in
/-- A positive semidefinite matrix gives a nonnegative quadratic form on tuples in a real
inner product space, using the inner product in place of real multiplication. -/
theorem sum_mul_real_inner_nonneg_of_posSemidef {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : ι → H) :
    0 ≤ ∑ i, ∑ j, M i j * inner ℝ (x i) (x j) := by
  classical
  let A := CFC.sqrt M
  have hAt : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hA : Aᵀ * A = M := by
    rw [hAt, ← sq]
    exact CFC.sq_sqrt M (Matrix.nonneg_iff_posSemidef.mpr hM)
  have hentry (i j : ι) : M i j = ∑ k, A k i * A k j := by
    have h := congrArg (fun P : Matrix ι ι ℝ ↦ P i j) hA.symm
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hs :
      (∑ k, ‖∑ i, A k i • x i‖ ^ 2) = ∑ k, ∑ i, ∑ j, A k i * A k j * inner ℝ (x i) (x j) := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (x i) (x j)]
      ring
  calc
    0 ≤ ∑ k, ‖∑ i, A k i • x i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = ∑ k, ∑ i, ∑ j, A k i * A k j * inner ℝ (x i) (x j) := hs
    _ = ∑ i, ∑ j, ∑ k, A k i * A k j * inner ℝ (x i) (x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [hentry, Finset.sum_mul]

/-- A similarity intertwining two matrices transfers uniform bounds on powers, with a
factor given by the norms of the change of basis and its inverse. -/
theorem exists_norm_pow_le_of_unit_mul_eq_mul {R : Type*} [NormedRing R]
    {A B : R} (U : Rˣ)
    (h : (U : R) * A = B * (U : R))
    (hA : ∃ R : ℝ, ∀ k : ℕ, ‖A ^ k‖ ≤ R) :
    ∃ R : ℝ, ∀ k : ℕ, ‖B ^ k‖ ≤ R := by
  obtain ⟨C, hC⟩ := hA
  have hpow (k : ℕ) : (U : R) * A ^ k = B ^ k * U := by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ k ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, h, mul_assoc]
  refine ⟨‖(U : R)‖ * C * ‖(↑(U⁻¹) : R)‖, fun k ↦ ?_⟩
  have he : B ^ k = (U : R) * A ^ k * (↑(U⁻¹) : R) := by
    rw [hpow, mul_assoc, U.mul_inv, mul_one]
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))) (norm_nonneg _))

/-- A self-adjoint operator with quadratic form `‖x‖² - ‖F x‖²` has a unit minimizer
on the sphere of a nonzero finite-dimensional space. -/
theorem exists_unit_eq_smul_of_inner_eq_norm_sq_sub {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] E) (hT : IsSelfAdjoint T) (L : E →L[ℝ] F)
    (hform : ∀ x, inner ℝ (T x) x = ‖x‖ ^ 2 - ‖L x‖ ^ 2) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = (1 - ‖L‖ ^ 2) • x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)) L.continuous.norm.continuousOn
  have hx₁ : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hL : ‖L‖ = ‖L x‖ := le_antisymm
    (L.opNorm_le_of_unit_norm (norm_nonneg _) fun y hy ↦
      hmax (by simpa only [Metric.mem_sphere, dist_zero_right] using hy))
    (by simpa only [hx₁, mul_one] using L.le_opNorm x)
  have hmin : IsMinOn T.reApplyInnerSelf (Metric.sphere (0 : E) ‖x‖) x := by
    rw [hx₁]
    intro y hy
    have hy₁ : ‖y‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hy
    have he (z : E) : T.reApplyInnerSelf z = ‖z‖ ^ 2 - ‖L z‖ ^ 2 := by
      simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real] using hform z
    -- Unfold membership in the comparison set for the minimum.
    change T.reApplyInnerSelf x ≤ T.reApplyInnerSelf y
    rw [he x, he y, hx₁, hy₁]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (hmax hy) 2) _
  -- Mathlib's Rayleigh extremum theorem turns the minimizing vector into an eigenvector.
  have he := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.isLocalMinOn)
  refine ⟨x, hx₁, ?_⟩
  rw [he]
  have h := hform x
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, hx₁, one_pow, div_one, h, ← hL]
  rfl

/-- The norm of a map restricted to a projected subspace equals the norm of
its composition with the orthogonal projection onto that subspace. -/
theorem norm_comp_starProjection_eq_norm_comp_subtypeL {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (S : E →L[𝕜] F) :
    ‖S.comp V.starProjection‖ = ‖S.comp V.subtypeL‖ := by
  let L := S.comp V.subtypeL
  have he : S.comp V.starProjection = L.comp V.orthogonalProjectionOnto := rfl
  refine le_antisymm ?_ (L.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
  · rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) V.orthogonalProjectionOnto_norm_le)
  have hx : L x = (S.comp V.starProjection) x.val := by
    simp only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      V.starProjection_eq_self_iff.mpr x.property]
  rw [hx]
  exact (S.comp V.starProjection).le_opNorm x.val

/-- A positive quadratic lower bound controls the norm of the inverse operator. -/
theorem norm_symm_le_of_mul_sq_le_real_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : E ≃L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ y, c * ‖y‖ ^ 2 ≤ inner ℝ (C y) y) (x : E) :
    ‖C.symm x‖ ≤ c⁻¹ * ‖x‖ := by
  let y := C.symm x
  by_cases hy : y = 0
  · simp only [← show y = C.symm x from rfl, hy, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
  apply (le_inv_mul_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  rw [mul_assoc, ← pow_two]
  calc
    _ ≤ inner ℝ (C y) y := hcoer y
    _ ≤ ‖C y‖ * ‖y‖ := real_inner_le_norm _ _
    _ = ‖x‖ * ‖y‖ := by rw [C.apply_symm_apply]

end NASC
