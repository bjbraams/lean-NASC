module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import NASC.Support.GaussianMatrix

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Low-rank, randomized and tensor approximation

Frobenius approximation, Gaussian sketches, tensor rank and unfoldings, and Taylor
approximation of separated kernels. The Frobenius approximation uses TauCeti's right singular
basis and mixed-index inequality for approximation numbers. See gaps 6.8–6.16.

## Main definitions

* `NASC.CoordinateTensor 𝕜 dims`, `NASC.HasTensorRankLE`, `NASC.modeUnfold`, `NASC.cutUnfold`
  and `NASC.HasTensorTrain`.

## Main results

* `NASC.exists_finrank_eq_sum_sq_norm_sub_projection_eq`,
  `NASC.isLeast_rankApproximation_frobenius_sq`: Eckart--Young in the Frobenius norm.
* `NASC.rangeFinder_error_le`: the deterministic range-finder bound.
* `NASC.gaussianMatrixLaw_exists_distorted_pair_le`: the Gaussian Johnson--Lindenstrauss bound.
* `NASC.isClosed_setOf_hasTensorRankLE_one`, `NASC.exists_borderRankTwo_not_rankTwo`:
  closedness of rank one and failure of closedness of rank two.
* `NASC.hosvd_projection_error_sq_le`: the HOSVD error bound.
* `NASC.hasTensorTrain_iff_cutRank_le`: tensor-train ranks and cut ranks.
* `NASC.exists_separatedApproximation_of_fderiv_bound`: separable Taylor approximation.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

/-- Squared Frobenius energy computed from entries or from an orthonormal source basis. -/
private theorem sum_sq_norm_entries_eq_sum_sq_norm_apply {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {ι : Type*} [Fintype ι] (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ∑ j, ‖A.toEuclideanLin (b j)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  rw [← A.toEuclideanLin.sum_norm_apply_sq_eq_sum_norm_apply_sq e b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.toLpLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    EuclideanSpace.norm_sq_eq, Matrix.col_apply]

/-- Projecting the input onto the first right singular vectors realizes the squared Frobenius
tail. The projection has rank `min n k` when the matrix has `n` columns. -/
theorem exists_finrank_eq_sum_sq_norm_sub_projection_eq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)), Module.finrank 𝕜 V = min n k ∧
      let B := Matrix.toEuclideanLin.symm (A.toEuclideanLin.comp V.starProjection.toLinearMap)
      ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 =
        ∑ i ∈ Finset.Ico k (min m n), A.toEuclideanLin.singularValues i ^ 2 := by
  classical
  let T := A.toEuclideanLin
  let b := T.rightSingularBasis
  let V := b.spanIndices ↑({i | (i : ℕ) < k} : Finset (Fin (Module.finrank 𝕜
    (EuclideanSpace 𝕜 (Fin n)))))
  let P := V.starProjection.toLinearMap
  let B := Matrix.toEuclideanLin.symm (T.comp P)
  have hB : B.toEuclideanLin = T.comp P := Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨V, ?_, ?_⟩
  · dsimp only [V]
    rw [b.finrank_spanIndices, Fin.card_filter_val_lt, finrank_euclideanSpace, Fintype.card_fin]
  · have hvalue (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) :
        ‖(A - B).toEuclideanLin (b i)‖ ^ 2 =
          if k ≤ i.val then T.singularValues i ^ 2 else 0 := by
      have hAv : A.toEuclideanLin (b i) = T (b i) := rfl
      rw [map_sub, LinearMap.sub_apply, hB, LinearMap.comp_apply, hAv]
      by_cases hi : i.val < k
      · have hmem : b i ∈ V := b.mem_spanIndices_of_mem (by simp [hi])
        have hPi : P (b i) = b i := V.starProjection_eq_self_iff.mpr hmem
        simp only [hPi, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
          ite_eq_right (not_le.mpr hi)]
      · have hmem : b i ∈ Vᗮ := by
          dsimp only [V]
          rw [b.orthogonal_spanIndices]
          exact b.mem_spanIndices_of_mem (by simp [hi])
        have hPi : P (b i) = 0 := V.starProjection_apply_eq_zero_iff.mpr hmem
        simp only [hPi, map_zero, sub_zero, ite_eq_left (le_of_not_gt hi),
          b, T.norm_apply_rightSingularBasis]
    have henergy := sum_sq_norm_entries_eq_sum_sq_norm_apply (A - B) b
    simp only [Matrix.sub_apply] at henergy
    refine henergy.trans ?_
    simp only [hvalue]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then T.singularValues i ^ 2 else 0),
      finrank_euclideanSpace, Fintype.card_fin, ← Finset.sum_filter]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hin ↦ ?_) |>.symm
    · rw [Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.2.trans_le (min_le_right _ _)), hi.1⟩
    · obtain ⟨hin', hki⟩ := Finset.mem_filter.mp hi
      have hm : m ≤ i := by
        have hn := Finset.mem_range.mp hin'
        simp only [Finset.mem_Ico, hki, true_and, lt_min_iff, hn, and_true, not_lt] at hin
        exact hin
      rw [T.singularValues_of_finrank_le_right (by simpa [finrank_euclideanSpace] using hm)]
      norm_num

/-- **Gap 6.8.** Truncated singular expansion attains the Frobenius optimum. The statement
uses squared Frobenius errors and zero-extended singular values. -/
theorem isLeast_rankApproximation_frobenius_sq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ k ∧
      t = ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2}
      (∑ i ∈ Finset.Ico k (min m n), A.toEuclideanLin.singularValues i ^ 2) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hval⟩ := exists_finrank_eq_sum_sq_norm_sub_projection_eq A k
    let B := Matrix.toEuclideanLin.symm (A.toEuclideanLin.comp V.starProjection.toLinearMap)
    refine ⟨B, ?_, hval.symm⟩
    have hB : B.toEuclideanLin = A.toEuclideanLin.comp V.starProjection.toLinearMap :=
      Matrix.toEuclideanLin.apply_symm_apply _
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hB, LinearMap.range_comp,
      V.range_starProjection]
    exact (Submodule.finrank_map_le _ _).trans (hV.trans_le (min_le_right _ _))
  · rintro _ ⟨B, hB, rfl⟩
    let T := A.toEuclideanLin
    let S := B.toEuclideanLin
    let C := (A - B).toEuclideanLin
    let clm := LinearMap.toContinuousLinearMap (𝕜 := 𝕜)
      (E := EuclideanSpace 𝕜 (Fin n)) (F' := EuclideanSpace 𝕜 (Fin m))
    have hsum : clm C + clm S = clm T := by
      rw [← map_add]
      congr 1
      dsimp only [C, S, T]
      rw [← map_add, sub_add_cancel]
    have hv (i : ℕ) : T.singularValues (i + k) ≤ C.singularValues i := by
      -- The mixed-index inequality for TauCeti's approximation numbers drops the rank-k term.
      have hv := (clm C).singularValue_add_index_le (clm S) i k
      rw [hsum] at hv
      have hv' : T.singularValues (i + k) ≤ C.singularValues i + S.singularValues k := by
        simpa only [NNReal.coe_add, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
          clm, LinearMap.coe_toContinuousLinearMap] using NNReal.coe_le_coe.mpr hv
      have hRank : Module.finrank 𝕜 S.range = B.rank :=
        B.rank_eq_finrank_range_toEuclideanLin.symm
      rwa [S.singularValues_eq_zero_iff_le_finrank_range.mpr (hRank.trans_le hB), add_zero] at hv'
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm k]
    calc
      _ ≤ ∑ i ∈ Finset.range (min m n - k), C.singularValues i ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (T.singularValues_nonneg _) (hv i) _
      _ ≤ ∑ i ∈ Finset.range n, C.singularValues i ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ ↦ sq_nonneg _
        exact (Nat.sub_le _ _).trans (min_le_right _ _)
      _ = _ := by
        have h := sum_sq_norm_entries_eq_sum_sq_norm_apply (A - B) C.rightSingularBasis
        have hC : (A - B).toEuclideanLin = C := rfl
        simp only [Matrix.sub_apply, hC, LinearMap.norm_apply_rightSingularBasis] at h
        rw [h, Fin.sum_univ_eq_sum_range (fun i ↦ C.singularValues i ^ 2),
          finrank_euclideanSpace, Fintype.card_fin]

/-- **Gap 6.9.** Deterministic range-finder error for a square input (zero-padded if needed).
The right inverse recovers the leading coordinates of the probe in the singular basis. -/
theorem rangeFinder_error_le {k r l : ℕ}
    (B V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ)
    (X : Matrix (Fin (k + r)) (Fin l) ℝ) (J : Matrix (Fin l) (Fin k) ℝ)
    (hV : V ∈ unitary (Matrix (Fin (k + r)) (Fin (k + r)) ℝ))
    (hdiag : Vᵀ * Bᵀ * B * V =
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues i.val ^ 2)
    (hJ : ((Vᵀ * X).submatrix (Fin.castAdd r) id) * J = 1) :
    let Y := (B * X).toEuclideanLin.range
    let tail := (Vᵀ * X).submatrix (Fin.natAdd k) id
    let S : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues (k + i.val)
    ‖(1 - Y.starProjection) * (Matrix.toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B)‖ ≤
      B.toEuclideanLin.singularValues k + ‖S * tail * J‖ := by
  sorry

/-- **Gap 6.10.** Gaussian Johnson--Lindenstrauss embedding for a finite Euclidean
configuration, with a dimension bound stated as two explicit tails. -/
theorem gaussianMatrixLaw_exists_distorted_pair_le {m n N : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin n))
    (hm : 0 < m) (hN : 2 ≤ N) (ha : Function.Injective a) {ε t : ℝ}
    (ht : 0 < t) (hε : ε < 1)
    (hsize : (1 + Real.sqrt (2 * Real.log ((N : ℝ) * (N - 1 : ℕ) / 2))) /
      Real.sqrt m + t ≤ ε) :
    gaussianMatrixLaw m n (1 / (m : ℝ≥0))
      {G | ∃ i j, i ≠ j ∧
        let v := Matrix.toEuclideanLin (m := Fin m) (n := Fin n) (𝕜 := ℝ) G (a i - a j)
        ‖v‖ < (1 - ε) * ‖a i - a j‖ ∨ (1 + ε) * ‖a i - a j‖ < ‖v‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * t ^ 2 / 2)) := by
  sorry

/-- Coordinate tensors indexed by one finite index set per mode. -/
abbrev CoordinateTensor (𝕜 : Type*) {d : ℕ} (dims : Fin d → ℕ) :=
  (∀ j, Fin (dims j)) → 𝕜

/-- A tensor is a linear combination of at most $r$ decomposable tensors. Zero coefficients
pad a shorter sum, so the predicate is monotone in `r`. For `d = 0` a tensor is a scalar, of
rank at most one, and of rank at most zero exactly when it vanishes. -/
def HasTensorRankLE {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} (dims : Fin d → ℕ)
    (T : CoordinateTensor 𝕜 dims) (r : ℕ) : Prop :=
  ∃ (c : Fin r → 𝕜) (u : Fin r → ∀ j, Fin (dims j) → 𝕜),
    ∀ i, T i = ∑ k, c k * ∏ j, u k j (i j)

/-- The defining property of `HasTensorRankLE`. -/
theorem hasTensorRankLE_iff {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    {T : CoordinateTensor 𝕜 dims} {r : ℕ} :
    HasTensorRankLE dims T r ↔ ∃ (c : Fin r → 𝕜) (u : Fin r → ∀ j, Fin (dims j) → 𝕜),
      ∀ i, T i = ∑ k, c k * ∏ j, u k j (i j) := by
  unfold HasTensorRankLE
  exact Iff.rfl

/-- Exchanging one coordinate between two index tuples preserves the product of the
corresponding tensor entries precisely for tensors of rank at most one. -/
theorem hasTensorRankLE_one_iff_swap {𝕜 : Type*} [Field 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    {T : CoordinateTensor 𝕜 dims} :
    HasTensorRankLE dims T 1 ↔ ∀ i p j,
      T i * T p = T (Function.update p j (i j)) * T (Function.update i j (p j)) := by
  classical
  constructor
  · rintro ⟨c, u, h⟩ i p j
    have hT (v) : T v = c 0 * ∏ k, u 0 k (v k) := by simpa only [Fin.sum_univ_one] using h v
    have hprod (v : ∀ k, Fin (dims k)) (b : Fin (dims j)) :
        T (Function.update v j b) =
          c 0 * (u 0 j b * ∏ k ∈ Finset.univ.erase j, u 0 k (v k)) := by
      rw [hT, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ u 0 k (Function.update v j b k)) (Finset.mem_univ j), Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    have hi := hprod i (i j)
    have hp := hprod p (p j)
    rw [Function.update_eq_self] at hi hp
    rw [hi, hp, hprod, hprod]
    ring
  · intro h
    by_cases hzero : T = 0
    · exact ⟨0, 0, fun i ↦ by simp [hzero]⟩
    obtain ⟨p, hp⟩ : ∃ p, T p ≠ 0 := by
      by_contra! he
      exact hzero (funext he)
    let u (j : Fin d) (a : Fin (dims j)) := T (Function.update p j a) / T p
    refine ⟨fun _ ↦ T p, fun _ ↦ u, fun i ↦ ?_⟩
    have hpartial (s : Finset (Fin d)) :
        T (s.piecewise i p) = T p * ∏ j ∈ s, u j (i j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        let w := s.piecewise i p
        have hback : Function.update (Function.update w j (i j)) j (p j) = w := by
          rw [Function.update_idem]
          have hw : w j = p j := Finset.piecewise_eq_of_notMem s i p hj
          rw [← hw, Function.update_eq_self]
        have he := h (Function.update w j (i j)) p j
        rw [Function.update_self, hback] at he
        have hstep : T (Function.update w j (i j)) = u j (i j) * T w := by
          dsimp only [u]
          rw [div_mul_eq_mul_div]
          exact (eq_div_iff hp).mpr he
        rw [Finset.piecewise_insert, hstep, Finset.prod_insert hj]
        dsimp only [w]
        rw [ih]
        ring
    simpa only [Fin.sum_univ_one, Finset.piecewise_univ] using hpartial Finset.univ

/-- **Gap 6.12.** The tensors of rank at most one form a closed set. -/
theorem isClosed_setOf_hasTensorRankLE_one {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} (dims : Fin d → ℕ) :
    IsClosed {T : CoordinateTensor 𝕜 dims | HasTensorRankLE dims T 1} := by
  classical
  simp only [hasTensorRankLE_one_iff_swap, Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun p ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_eq ((continuous_apply i).mul (continuous_apply p))
    ((continuous_apply (Function.update p j (i j))).mul
      (continuous_apply (Function.update i j (p j))))

/-- A coordinate tensor with exactly one index equal to one in every nonzero entry. -/
private def tensorRankThreeWitness (𝕜 : Type*) [Field 𝕜] :
    CoordinateTensor 𝕜 (fun _ : Fin 3 ↦ 2) :=
  fun i ↦
    (if i 0 = 1 ∧ i 1 = 0 ∧ i 2 = 0 then 1 else 0) +
    (if i 0 = 0 ∧ i 1 = 1 ∧ i 2 = 0 then 1 else 0) +
    (if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 1 then 1 else 0)

/-- The matrix slice combination of this tensor has constant nonzero determinant. -/
private theorem tensorRankThreeWitness_det {𝕜 : Type*} [Field 𝕜] (t : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦ tensorRankThreeWitness 𝕜 ![0, i, j] +
      t * tensorRankThreeWitness 𝕜 ![1, i, j]).det = -1 := by
  simp [Matrix.det_fin_two, tensorRankThreeWitness]

/-- In a two-term representation, each matrix slice combination is a product with
the two slice coefficients on a diagonal. -/
private theorem tensor_slice_add_smul_rankTwo_representation {𝕜 : Type*} [Field 𝕜]
    {T : CoordinateTensor 𝕜 (fun _ : Fin 3 ↦ 2)} {c : Fin 2 → 𝕜}
    {u : Fin 2 → Fin 3 → Fin 2 → 𝕜}
    (h : ∀ i, T i = ∑ k, c k * ∏ j, u k j (i j)) (t : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦ T ![0, i, j] + t * T ![1, i, j]) =
      (Matrix.of fun (i : Fin 2) k ↦ u k 1 i) *
        Matrix.diagonal (fun k ↦ c k * (u k 0 0 + t * u k 0 1)) *
        (Matrix.of fun k (j : Fin 2) ↦ u k 2 j) := by
  ext i j
  rw [Matrix.mul_apply]
  have hidx : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  simp only [Matrix.mul_diagonal, Matrix.of_apply, h, Fin.sum_univ_two, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, hidx]
  ring

/-- The nonzero slice at first index one cannot occur in a two-term decomposition
whose slice combinations are all invertible. -/
private theorem not_hasTensorRankLE_two_tensorRankThreeWitness {𝕜 : Type*} [Field 𝕜] :
    ¬HasTensorRankLE (fun _ : Fin 3 ↦ 2) (tensorRankThreeWitness 𝕜) 2 := by
  rintro ⟨c, u, h⟩
  have hz (k : Fin 2) : u k 0 1 = 0 := by
    by_contra! hk
    let t : 𝕜 := -(u k 0 0) / (u k 0 1)
    have hzero : u k 0 0 + t * u k 0 1 = 0 := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ hk, add_neg_cancel]
    have hd := tensorRankThreeWitness_det (𝕜 := 𝕜) t
    rw [tensor_slice_add_smul_rankTwo_representation h, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hzero, mul_zero]),
      mul_zero, zero_mul] at hd
    exact (neg_ne_zero.mpr one_ne_zero) hd.symm
  have hw := h ![1, 0, 0]
  simp [tensorRankThreeWitness, Fin.prod_univ_three, hz] at hw

/-- The sum of three one-hot products realizes the rank-three witness. -/
private theorem hasTensorRankLE_three_tensorRankThreeWitness {𝕜 : Type*} [Field 𝕜] :
    HasTensorRankLE (fun _ : Fin 3 ↦ 2) (tensorRankThreeWitness 𝕜) 3 := by
  refine ⟨fun _ ↦ 1, fun k j i ↦ if i = (if k = j then 1 else 0) then 1 else 0, fun i ↦ ?_⟩
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]
  simp [tensorRankThreeWitness, ← ite_and, and_assoc, and_comm]

/-- The rank-three witness is the limit of scaled differences of rank-one tensors. -/
private theorem tensorRankThreeWitness_mem_closure_rankTwo {𝕜 : Type*} [RCLike 𝕜] :
    tensorRankThreeWitness 𝕜 ∈
      closure {T | HasTensorRankLE (fun _ : Fin 3 ↦ 2) T 2} := by
  let S (t : 𝕜) : CoordinateTensor 𝕜 (fun _ : Fin 3 ↦ 2) :=
    fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 0
      else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then t ^ 2
      else if (i 0 = 1 ∧ i 1 = 1) ∨ (i 0 = 1 ∧ i 2 = 1) ∨ (i 1 = 1 ∧ i 2 = 1) then t
      else 1
  have hS : Continuous S := by
    apply continuous_pi
    intro i
    dsimp only [S]
    split_ifs <;> fun_prop
  have fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hS0 : S 0 = tensorRankThreeWitness 𝕜 := by
    funext i
    rcases fin2 (i 0) with h0 | h0 <;>
      rcases fin2 (i 1) with h1 | h1 <;>
      rcases fin2 (i 2) with h2 | h2 <;>
      simp [S, tensorRankThreeWitness, h0, h1, h2]
  rw [← hS0]
  have hcl : (0 : 𝕜) ∈ closure ({0} : Set 𝕜)ᶜ := by
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  have hc : ContinuousAt S 0 := hS.continuousAt
  refine closure_mono ?_ (mem_closure_image hc hcl)
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ≠ 0 := ht
  refine ⟨![t⁻¹, -t⁻¹], fun k _ i ↦ if k = 0 then (if i = 0 then 1 else t)
    else (if i = 0 then 1 else 0), fun i ↦ ?_⟩
  rcases fin2 (i 0) with h0 | h0 <;>
      rcases fin2 (i 1) with h1 | h1 <;>
      rcases fin2 (i 2) with h2 | h2 <;>
    simp [S, Fin.sum_univ_two, Fin.prod_univ_three, h0, h1, h2] <;>
    field_simp [ht']

/-- **Gap 6.12.** Over three two-dimensional modes, tensors of rank at most two are
not closed. -/
theorem exists_borderRankTwo_not_rankTwo {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : CoordinateTensor 𝕜 (fun _ : Fin 3 ↦ 2),
      T ∈ closure {S | HasTensorRankLE (fun _ : Fin 3 ↦ 2) S 2} ∧
        ¬HasTensorRankLE (fun _ : Fin 3 ↦ 2) T 2 ∧
        HasTensorRankLE (fun _ : Fin 3 ↦ 2) T 3 := by
  exact ⟨tensorRankThreeWitness 𝕜, tensorRankThreeWitness_mem_closure_rankTwo,
    not_hasTensorRankLE_two_tensorRankThreeWitness, hasTensorRankLE_three_tensorRankThreeWitness⟩

/-- The mode-$j$ matricization with repeated columns avoided by indexing only the
other modes. -/
def modeUnfold {𝕜 : Type*} {d : ℕ} {dims : Fin d → ℕ} (T : CoordinateTensor 𝕜 dims)
    (j : Fin d) : Matrix (Fin (dims j)) (∀ k : {k : Fin d // k ≠ j}, Fin (dims k.val)) 𝕜 :=
  fun a b ↦ T fun k ↦ if h : k = j then h.symm ▸ a else b ⟨k, h⟩

/-- The entries of the mode-$j$ matricization. -/
theorem modeUnfold_apply {𝕜 : Type*} {d : ℕ} {dims : Fin d → ℕ} (T : CoordinateTensor 𝕜 dims)
    (j : Fin d) (a : Fin (dims j)) (b : ∀ k : {k : Fin d // k ≠ j}, Fin (dims k.val)) :
    modeUnfold T j a b = T fun k ↦ if h : k = j then h.symm ▸ a else b ⟨k, h⟩ := by
  unfold modeUnfold
  rfl

/-- **Gap 6.13.** Projecting onto leading mode subspaces gives the HOSVD tail bound.
Each frame is orthonormal and matches the corresponding leading Gram spectrum. -/
theorem hosvd_projection_error_sq_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {dims r : Fin d → ℕ} (T : CoordinateTensor 𝕜 dims)
    (U : ∀ j, Matrix (Fin (dims j)) (Fin (r j)) 𝕜)
    (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmode : ∀ j,
      modeUnfold T j * (modeUnfold T j)ᴴ * U j =
        U j * Matrix.diagonal (fun i : Fin (r j) ↦
          (((modeUnfold T j).toEuclideanLin.singularValues i.val ^ 2 : ℝ) : 𝕜))) :
    let P := fun j ↦ U j * (U j)ᴴ
    let A : CoordinateTensor 𝕜 dims := fun i ↦ ∑ k, (∏ j, P j (i j) (k j)) * T k
    ∑ i, ‖T i - A i‖ ^ 2 ≤ ∑ j, ∑ k ∈ Finset.Ico (r j) (dims j),
      (modeUnfold T j).toEuclideanLin.singularValues k ^ 2 := by
  sorry

/-- Flattening at the cut between the first $k$ modes and the remaining modes. -/
def cutUnfold {𝕜 : Type*} {d : ℕ} {dims : Fin d → ℕ}
    (T : CoordinateTensor 𝕜 dims) (k : ℕ) :
    Matrix (∀ j : {j : Fin d // j.val < k}, Fin (dims j.val))
      (∀ j : {j : Fin d // k ≤ j.val}, Fin (dims j.val)) 𝕜 :=
  fun a b ↦ T fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩

/-- The entries of the cut unfolding. -/
theorem cutUnfold_apply {𝕜 : Type*} {d : ℕ} {dims : Fin d → ℕ}
    (T : CoordinateTensor 𝕜 dims) (k : ℕ) (a : ∀ j : {j : Fin d // j.val < k}, Fin (dims j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (dims j.val)) :
    cutUnfold T k a b =
      T fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩ := by
  unfold cutUnfold
  rfl

/-- A tensor train contracts cores along finite bond indices with trivial endpoint ranks,
up to a scalar factor. For `d ≥ 1` the factor can be absorbed into a core; for `d = 0` it
makes every scalar a tensor train. -/
def HasTensorTrain {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (T : CoordinateTensor 𝕜 dims) (r : Fin (d + 1) → ℕ) : Prop :=
  r 0 = 1 ∧ r (Fin.last d) = 1 ∧
    ∃ (c : 𝕜) (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (dims j) → 𝕜),
      ∀ i, T i = c * ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (i j)

/-- The defining property of `HasTensorTrain`. -/
theorem hasTensorTrain_iff {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    {T : CoordinateTensor 𝕜 dims} {r : Fin (d + 1) → ℕ} :
    HasTensorTrain T r ↔ r 0 = 1 ∧ r (Fin.last d) = 1 ∧
      ∃ (c : 𝕜) (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (dims j) → 𝕜),
        ∀ i, T i = c * ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (i j) := by
  unfold HasTensorTrain
  exact Iff.rfl

/-- **Gap 6.14.** Feasible tensor train ranks are exactly the upper bounds on the
ranks of all interior cut unfoldings. -/
theorem hasTensorTrain_iff_cutRank_le {𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {dims : Fin d → ℕ} (T : CoordinateTensor 𝕜 dims) (r : Fin (d + 1) → ℕ)
    (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1) :
    HasTensorTrain T r ↔ ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      (cutUnfold T k.val).rank ≤ r k := by
  sorry

/-- **Gap 6.16.** Directional derivative bounds on a separated convex block give a
uniform separable Taylor approximation. Derivative norms are in Euclidean coordinates. For
`q = 0` the bound is `|κ x y| ≤ M`, attained by the zero approximation. -/
theorem exists_separatedApproximation_of_fderiv_bound {m q : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin m))} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hX : Convex ℝ X) (hx₀ : x₀ ∈ X)
    (κ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hκ : ∀ y ∈ Y, ContDiff ℝ q (fun x ↦ κ x y)) {D M : ℝ}
    (hdiam : ∀ x ∈ X, ‖x - x₀‖ ≤ D)
    (hderiv : ∀ x ∈ X, ∀ y ∈ Y, ‖iteratedFDeriv ℝ q (fun z ↦ κ z y) x‖ ≤ M) :
    ∃ (f g : Fin ((q - 1 + m).choose m) → EuclideanSpace ℝ (Fin m) → ℝ),
      ∀ x ∈ X, ∀ y ∈ Y, |κ x y - ∑ i, f i x * g i y| ≤ M * D ^ q / q.factorial := by
  sorry

end NASC
