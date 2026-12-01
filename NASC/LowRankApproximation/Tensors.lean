/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import NASC.Support.GaussianMatrix

import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Low-rank tensor approximation

Tensor rank, higher-order singular value decomposition and tensor trains.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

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

/-- A Hermitian idempotent splits the Euclidean norm into the projected vector and the residual. -/
private theorem norm_sq_eq_add_norm_sq_hermitian_idempotent {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) 𝕜) (hHerm : Pᴴ = P) (hIdem : P * P = P)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖v‖ ^ 2 = ‖P.toEuclideanLin v‖ ^ 2 + ‖(1 - P).toEuclideanLin v‖ ^ 2 := open Matrix in by
  set Q := P.toEuclideanLin
  have hsym : Q.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hsub : (1 - P).toEuclideanLin v = v - Q v := by
    rw [map_sub, LinearMap.sub_apply]
    simp [Q, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hidem : Q (Q v) = Q v := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hIdem]
  have horth : inner 𝕜 (Q v) (v - Q v) = 0 := by
    rw [inner_sub_right, hsym v v, hsym v (Q v), hidem, sub_self]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q v) (v - Q v) horth
  have hadd : Q v + (v - Q v) = v := by simp
  rw [hadd, ← pow_two, ← pow_two, ← pow_two, ← hsub] at hpy
  exact hpy

/-- Orthonormal columns preserve the squared Euclidean norm. -/
private theorem sq_norm_toEuclideanLin_eq_of_conjTranspose_mul {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) 𝕜) (hU : Uᴴ * U = 1) (w : EuclideanSpace 𝕜 (Fin r)) :
    ‖U.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := open Matrix in by
  have h := inner_toEuclideanLin_toEuclideanLin U (1 : Matrix (Fin n) (Fin n) 𝕜) w
  rw [Matrix.mul_one, hU] at h
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact RCLike.ofReal_injective (by simpa [RCLike.ofReal_pow] using h)

/-- Entrywise squared norm of a real or complex matrix, summed over both indices. -/
private def sumSqEntries {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- The squared Frobenius energy is the sum of the squared singular values up to the row count. -/
private theorem sumSqEntries_eq_sum_range_sq_singularValues {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Matrix (Fin n) ι 𝕜) :
    sumSqEntries A = ∑ k ∈ Finset.range n, A.toEuclideanLin.singularValues k ^ 2 := by
  classical
  set σ := A.toEuclideanLin.singularValues
  let b := EuclideanSpace.basisFun ι 𝕜
  have hbasis : ∑ j, ‖A.toEuclideanLin (b j)‖ ^ 2 = sumSqEntries A := by
    unfold sumSqEntries
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      EuclideanSpace.norm_sq_eq, Matrix.col_apply]
  have hzero_src {k : ℕ} (hk : Fintype.card ι ≤ k) : σ k = 0 := by
    have hk' : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) ≤ k := by
      simpa [finrank_euclideanSpace] using hk
    simpa [σ] using A.toEuclideanLin.singularValues_of_finrank_le hk'
  have hzero_tgt {k : ℕ} (hk : n ≤ k) : σ k = 0 := by
    have hle : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ n := by
      simpa [finrank_euclideanSpace_fin] using (LinearMap.range A.toEuclideanLin).finrank_le
    exact A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr (hle.trans hk)
  have hvanish {k : ℕ} (hk : min (Fintype.card ι) n ≤ k) : σ k = 0 := by
    rcases le_total (Fintype.card ι) n with hι | hn
    · rw [min_eq_left hι] at hk
      exact hzero_src hk
    · rw [min_eq_right hn] at hk
      exact hzero_tgt hk
  have hcut (m : ℕ) (hm : min (Fintype.card ι) n ≤ m) :
      ∑ k ∈ Finset.range m, σ k ^ 2 =
        ∑ k ∈ Finset.range (min (Fintype.card ι) n), σ k ^ 2 := by
    refine (Finset.sum_subset (Finset.range_mono hm) ?_).symm
    intro k hk hknot
    have hkmin : min (Fintype.card ι) n ≤ k := by
      rw [Finset.mem_range] at hk hknot
      exact le_of_not_gt hknot
    simp [hvanish hkmin]
  have hfin : ∑ i : Fin (Fintype.card ι), σ i.val ^ 2 = sumSqEntries A := by
    have hfrob := TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b A.toEuclideanLin
    rw [A.toEuclideanLin.sq_frobenius_apply_eq_sum_sq_singularValues, finrank_euclideanSpace,
      hbasis] at hfrob
    simpa [σ] using hfrob
  calc
    sumSqEntries A = ∑ i : Fin (Fintype.card ι), σ i.val ^ 2 := hfin.symm
    _ = ∑ k ∈ Finset.range (Fintype.card ι), σ k ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ σ k ^ 2) (Fintype.card ι)
    _ = ∑ k ∈ Finset.range (min (Fintype.card ι) n), σ k ^ 2 :=
      hcut _ (min_le_left _ _)
    _ = ∑ k ∈ Finset.range n, σ k ^ 2 := (hcut n (min_le_right _ _)).symm

/-- The frame `U * Uᴴ` is the orthogonal projector onto the column span. -/
private theorem frame_conjTranspose_hermitian_idempotent {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) 𝕜) (hU : Uᴴ * U = 1) :
    (U * Uᴴ)ᴴ = U * Uᴴ ∧ (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := open Matrix in by
  refine ⟨?_, ?_⟩
  · simp [conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc (U * Uᴴ) U Uᴴ, Matrix.mul_assoc U Uᴴ U, hU, Matrix.mul_one]

/-- Removing a Hermitian idempotent splits the entrywise squared norm. -/
private theorem sumSqEntries_eq_add_compl {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) 𝕜) (hHerm : Pᴴ = P) (hIdem : P * P = P)
    (M : Matrix (Fin n) ι 𝕜) :
    sumSqEntries M = sumSqEntries (P * M) + sumSqEntries ((1 - P) * M) := open Matrix in by
  let R : Matrix (Fin n) (Fin n) 𝕜 := 1 - P
  have hcol (c : ι) :
      ∑ a, ‖M a c‖ ^ 2 = ∑ a, ‖(P * M) a c‖ ^ 2 + ∑ a, ‖(R * M) a c‖ ^ 2 := by
    let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun a ↦ M a c
    have hv := norm_sq_eq_add_norm_sq_hermitian_idempotent P hHerm hIdem v
    have hPv : P.toEuclideanLin v = WithLp.toLp 2 fun a ↦ (P * M) a c := by
      ext a
      simp only [v, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply]
      rw [Matrix.mulVec_apply_eq_sum]
      exact Matrix.mul_apply.symm
    have hRv : R.toEuclideanLin v = WithLp.toLp 2 fun a ↦ (R * M) a c := by
      ext a
      simp only [v, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply]
      rw [Matrix.mulVec_apply_eq_sum]
      exact Matrix.mul_apply.symm
    rw [EuclideanSpace.norm_sq_eq, hPv, hRv, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq] at hv
    simpa [v, R, PiLp.toLp_apply] using hv
  have hswap (B : Matrix (Fin n) ι 𝕜) : ∑ c, ∑ a, ‖B a c‖ ^ 2 = sumSqEntries B := by
    unfold sumSqEntries
    rw [Finset.sum_comm]
  rw [← hswap M, ← hswap (P * M), ← hswap ((1 - P) * M)]
  simp_rw [hcol, Finset.sum_add_distrib]
  simp [R]

/-- A tall isometry preserves the entrywise squared norm. -/
private theorem sumSqEntries_mul_frame_eq {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) 𝕜) (hU : Uᴴ * U = 1) (N : Matrix (Fin r) ι 𝕜) :
    sumSqEntries (U * N) = sumSqEntries N := open Matrix in by
  have hcol (c : ι) : ∑ a, ‖(U * N) a c‖ ^ 2 = ∑ i, ‖N i c‖ ^ 2 := by
    let w : EuclideanSpace 𝕜 (Fin r) := WithLp.toLp 2 fun i ↦ N i c
    have hw := sq_norm_toEuclideanLin_eq_of_conjTranspose_mul U hU w
    have hUw : U.toEuclideanLin w = WithLp.toLp 2 fun a ↦ (U * N) a c := by
      ext a
      simp only [w, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply]
      rw [Matrix.mulVec_apply_eq_sum]
      exact Matrix.mul_apply.symm
    rw [hUw, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hw
    simpa [w, PiLp.toLp_apply] using hw
  unfold sumSqEntries
  rw [Finset.sum_comm]
  simp_rw [hcol]
  rw [Finset.sum_comm]

/-- Captured energy of a leading singular frame is the head singular-value sum. -/
private theorem sumSqEntries_conjTranspose_mul_eq_sum_sigma {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n r : ℕ}
    (M : Matrix (Fin n) ι 𝕜) (U : Matrix (Fin n) (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hmode : M * Mᴴ * U = U * Matrix.diagonal fun i : Fin r ↦
      ((M.toEuclideanLin.singularValues i.val ^ 2 : ℝ) : 𝕜)) :
    sumSqEntries (Uᴴ * M) = ∑ i : Fin r, M.toEuclideanLin.singularValues i.val ^ 2 :=
    open Matrix in by
  set σ := M.toEuclideanLin.singularValues
  have hBB : (Uᴴ * M) * (Uᴴ * M)ᴴ =
      diagonal fun i ↦ ((σ i.val ^ 2 : ℝ) : 𝕜) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ M (Mᴴ * U),
      ← Matrix.mul_assoc M Mᴴ U, hmode, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hhead (i : Fin r) : ∑ c, ‖(Uᴴ * M) i c‖ ^ 2 = σ i.val ^ 2 := by
    have hii := congrFun (congrFun hBB i) i
    rw [Matrix.mul_apply, diagonal_apply_eq] at hii
    simp only [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj] at hii
    simp_rw [← RCLike.ofReal_pow] at hii
    rw [← RCLike.ofReal_sum] at hii
    exact RCLike.ofReal_injective hii
  unfold sumSqEntries
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [σ] using hhead i

/-- The squared residual of a leading singular frame is the tail of the singular values. -/
private theorem sumSqEntries_sub_frame_eq_tail {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n r : ℕ}
    (M : Matrix (Fin n) ι 𝕜) (U : Matrix (Fin n) (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hmode : M * Mᴴ * U = U * Matrix.diagonal fun i : Fin r ↦
      ((M.toEuclideanLin.singularValues i.val ^ 2 : ℝ) : 𝕜)) :
    sumSqEntries ((1 - U * Uᴴ) * M) =
      ∑ k ∈ Finset.Ico r n, M.toEuclideanLin.singularValues k ^ 2 := open Matrix in by
  set σ := M.toEuclideanLin.singularValues
  obtain ⟨hHerm, hIdem⟩ := frame_conjTranspose_hermitian_idempotent U hU
  have hsplit := sumSqEntries_eq_add_compl (U * Uᴴ) hHerm hIdem M
  have hPM : sumSqEntries ((U * Uᴴ) * M) = ∑ k ∈ Finset.range r, σ k ^ 2 := by
    rw [Matrix.mul_assoc U Uᴴ M, sumSqEntries_mul_frame_eq U hU (Uᴴ * M),
      sumSqEntries_conjTranspose_mul_eq_sum_sigma M U hU hmode,
      Fin.sum_univ_eq_sum_range (fun k ↦ σ k ^ 2) r]
  have htot := sumSqEntries_eq_sum_range_sq_singularValues M
  have hres : sumSqEntries ((1 - U * Uᴴ) * M) =
      ∑ k ∈ Finset.range n, σ k ^ 2 - ∑ k ∈ Finset.range r, σ k ^ 2 := by
    rw [← hPM, ← htot, hsplit, add_sub_cancel_left]
  have hzero {k : ℕ} (hk : n ≤ k) : σ k = 0 := by
    have hle : Module.finrank 𝕜 (LinearMap.range M.toEuclideanLin) ≤ n := by
      simpa [finrank_euclideanSpace_fin] using (LinearMap.range M.toEuclideanLin).finrank_le
    simpa [σ] using M.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr (hle.trans hk)
  by_cases hr : r ≤ n
  · rw [hres, ← Finset.sum_range_add_sum_Ico (fun k ↦ σ k ^ 2) hr, add_sub_cancel_left]
  · have hrn : n ≤ r := le_of_not_ge hr
    have hIco : Finset.Ico r n = ∅ := Finset.Ico_eq_empty_of_le hrn
    have hheads : ∑ k ∈ Finset.range r, σ k ^ 2 = ∑ k ∈ Finset.range n, σ k ^ 2 := by
      refine (Finset.sum_subset (Finset.range_mono hrn) ?_).symm
      intro k hk hknot
      have hkn : n ≤ k := by
        rw [Finset.mem_range] at hk hknot
        exact le_of_not_gt hknot
      simp [hzero hkn]
    rw [hres, hheads, sub_self, hIco, Finset.sum_empty]

/-- Multiplication by a square matrix along one mode. -/
private def modeMul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (T : CoordinateTensor 𝕜 dims) :
    CoordinateTensor 𝕜 dims :=
  fun i ↦ ∑ b, A (i j) b * T (Function.update i j b)

private theorem modeMul_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (T : CoordinateTensor 𝕜 dims) :
    modeMul j (1 : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) T = T := by
  ext i
  unfold modeMul
  simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul, eq_comm]
  simpa [Function.update_eq_self, Finset.mem_univ] using
    Finset.sum_ite_eq Finset.univ (i j) (fun b ↦ T (Function.update i j b))

private theorem modeMul_sub_left {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A B : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (T : CoordinateTensor 𝕜 dims) :
    modeMul j (A - B) T = modeMul j A T - modeMul j B T := by
  ext i
  unfold modeMul
  simp [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]

private theorem modeMul_sub_right {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (S R : CoordinateTensor 𝕜 dims) :
    modeMul j A (S - R) = modeMul j A S - modeMul j A R := by
  ext i
  unfold modeMul
  simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem modeMul_mul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A B : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (T : CoordinateTensor 𝕜 dims) :
    modeMul j A (modeMul j B T) = modeMul j (A * B) T := by
  ext i
  unfold modeMul
  calc
    ∑ b, A (i j) b * ∑ c, B (Function.update i j b j) c *
        T (Function.update (Function.update i j b) j c) =
        ∑ b, ∑ c, A (i j) b * B b c * T (Function.update i j c) := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Function.update_self, Function.update_idem, ← mul_assoc]
    _ = ∑ c, (∑ b, A (i j) b * B b c) * T (Function.update i j c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ b, (A * B) (i j) b * T (Function.update i j b) := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Matrix.mul_apply]

private theorem modeMul_comm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} {j k : Fin d}
    (hjk : j ≠ k) (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜)
    (B : Matrix (Fin (dims k)) (Fin (dims k)) 𝕜) (T : CoordinateTensor 𝕜 dims) :
    modeMul j A (modeMul k B T) = modeMul k B (modeMul j A T) := by
  ext i
  unfold modeMul
  simp_rw [Function.update_of_ne hjk.symm, Function.update_of_ne hjk, Function.update_comm hjk,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem modeUnfold_eq_piSplitAt {𝕜 : Type*} {d : ℕ} {dims : Fin d → ℕ}
    (T : CoordinateTensor 𝕜 dims) (j : Fin d) (a : Fin (dims j))
    (b : ∀ k : {k : Fin d // k ≠ j}, Fin (dims k.val)) :
    modeUnfold T j a b =
      T ((Equiv.piSplitAt j (fun k ↦ Fin (dims k))).symm (a, b)) := by
  unfold modeUnfold
  rfl

private theorem piSplitAt_symm_mode {d : ℕ} {dims : Fin d → ℕ} (j : Fin d) (a : Fin (dims j))
    (t : ∀ k : {k : Fin d // k ≠ j}, Fin (dims k.val)) :
    ((Equiv.piSplitAt j (fun k ↦ Fin (dims k))).symm (a, t)) j = a := by
  simp [Equiv.piSplitAt_symm_apply]

private theorem update_eq_piSplitAt_symm {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (a b : Fin (dims j)) (t : ∀ k : {k : Fin d // k ≠ j}, Fin (dims k.val)) :
    Function.update ((Equiv.piSplitAt j (fun k ↦ Fin (dims k))).symm (a, t)) j b =
      (Equiv.piSplitAt j (fun k ↦ Fin (dims k))).symm (b, t) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [Equiv.piSplitAt_symm_apply]
  · simp [hk, Equiv.piSplitAt_symm_apply, Function.update_of_ne hk]

private theorem modeUnfold_modeMul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (T : CoordinateTensor 𝕜 dims) :
    modeUnfold (modeMul j A T) j = A * modeUnfold T j := by
  ext a b
  rw [modeUnfold_eq_piSplitAt, modeMul, Matrix.mul_apply]
  simp_rw [piSplitAt_symm_mode, update_eq_piSplitAt_symm, modeUnfold_eq_piSplitAt]

private theorem sum_norm_sq_eq_sumSqEntries_modeUnfold {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {dims : Fin d → ℕ} (j : Fin d) (T : CoordinateTensor 𝕜 dims) :
    ∑ i, ‖T i‖ ^ 2 = sumSqEntries (modeUnfold T j) := by
  let e := Equiv.piSplitAt j (fun k ↦ Fin (dims k))
  unfold sumSqEntries
  rw [← e.symm.sum_comp (fun i ↦ ‖T i‖ ^ 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [e, modeUnfold_eq_piSplitAt]

/-- Swap the outer summation index with the innermost one, leaving the middle index fixed. -/
private theorem sum_comm_fst_thd {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc
    ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem inner_modeMul_comm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ} (j : Fin d)
    (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (hA : Aᴴ = A) (S R : CoordinateTensor 𝕜 dims) :
    inner 𝕜 (WithLp.toLp 2 (modeMul j A S)) (WithLp.toLp 2 R) =
      inner 𝕜 (WithLp.toLp 2 S) (WithLp.toLp 2 (modeMul j A R)) := by
  let e := Equiv.piSplitAt j (fun k ↦ Fin (dims k))
  have hstar (x y : Fin (dims j)) : star (A x y) = A y x := by
    have hxy : Aᴴ y x = A y x := congrFun (congrFun hA y) x
    rwa [Matrix.conjTranspose_apply] at hxy
  have hsmul (z w : 𝕜) : star (z * w) = star z * star w := by rw [star_mul, mul_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
  have hL : ∑ i, R i * star (modeMul j A S i) =
      ∑ a, ∑ t, ∑ b, R (e.symm (a, t)) * A b a * star (S (e.symm (b, t))) := by
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [modeMul, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsmul, hstar, piSplitAt_symm_mode, update_eq_piSplitAt_symm, mul_assoc]
  have hR : ∑ i, modeMul j A R i * star (S i) =
      ∑ a, ∑ t, ∑ b, A a b * R (e.symm (b, t)) * star (S (e.symm (a, t))) := by
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [modeMul, Finset.sum_mul, piSplitAt_symm_mode]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [update_eq_piSplitAt_symm]
  rw [hL, hR, sum_comm_fst_thd]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem sum_norm_sq_eq_add_modeMul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (j : Fin d) (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (hA : Aᴴ = A) (hIdem : A * A = A)
    (W : CoordinateTensor 𝕜 dims) :
    ∑ i, ‖W i‖ ^ 2 =
      ∑ i, ‖modeMul j A W i‖ ^ 2 + ∑ i, ‖(W - modeMul j A W) i‖ ^ 2 := by
  let x := WithLp.toLp 2 (modeMul j A W)
  let y := WithLp.toLp 2 (W - modeMul j A W)
  have hy : y = WithLp.toLp 2 W - x := by
    simp [x, y, WithLp.toLp_sub]
  have hid : modeMul j A (modeMul j A W) = modeMul j A W := by
    rw [modeMul_mul, hIdem]
  have horth : inner 𝕜 x y = 0 := by
    rw [hy, inner_sub_right]
    have h1 := inner_modeMul_comm j A hA W W
    have h2 := inner_modeMul_comm j A hA W (modeMul j A W)
    simp only [x, hid] at h1 h2
    rw [h1, h2, sub_self]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y horth
  have hadd : y + x = WithLp.toLp 2 W := by
    rw [hy, sub_add_cancel]
  rw [add_comm x y, hadd, ← pow_two, ← pow_two, ← pow_two] at hpy
  simpa [x, y, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using hpy

private theorem sum_norm_sq_modeMul_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (j : Fin d) (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (hA : Aᴴ = A) (hIdem : A * A = A)
    (W : CoordinateTensor 𝕜 dims) :
    ∑ i, ‖modeMul j A W i‖ ^ 2 ≤ ∑ i, ‖W i‖ ^ 2 := by
  calc
    ∑ i, ‖modeMul j A W i‖ ^ 2
        ≤ ∑ i, ‖modeMul j A W i‖ ^ 2 + ∑ i, ‖(W - modeMul j A W) i‖ ^ 2 :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ i, ‖W i‖ ^ 2 := (sum_norm_sq_eq_add_modeMul j A hA hIdem W).symm

/-- The newest mode is innermost, so each new residual stays orthogonal to the previous image. -/
private def prefixMul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) :
    ℕ → CoordinateTensor 𝕜 dims → CoordinateTensor 𝕜 dims
  | 0, T => T
  | n + 1, T =>
      if h : n < d then prefixMul P n (modeMul ⟨n, h⟩ (P ⟨n, h⟩) T) else prefixMul P n T

private theorem prefixMul_modeMul_comm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (j : Fin d)
    (A : Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) :
    ∀ n, n ≤ j.val → ∀ T : CoordinateTensor 𝕜 dims,
      prefixMul P n (modeMul j A T) = modeMul j A (prefixMul P n T) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
      intro hn T
      have hlt : n < j.val := Nat.lt_of_succ_le hn
      have hnd : n < d := hlt.trans j.isLt
      have hne : (⟨n, hnd⟩ : Fin d) ≠ j := by
        intro h
        exact hlt.ne (congrArg Fin.val h)
      unfold prefixMul
      simp only [hnd, dite_true]
      rw [modeMul_comm hne, ih (Nat.le_of_lt hlt)]

private def hosvdWeight {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (n : ℕ)
    (i k : ∀ j, Fin (dims j)) : 𝕜 :=
  ∏ j, if j.val < n then P j (i j) (k j) else if k j = i j then 1 else 0

private theorem prod_indicator_eq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (i k : ∀ j, Fin (dims j)) :
    (∏ j, if k j = i j then (1 : 𝕜) else 0) = if k = i then 1 else 0 := by
  by_cases hk : k = i
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    have h0 : (∏ j, if k j = i j then (1 : 𝕜) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [h0, hk]

private theorem hosvdWeight_succ {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) {n : ℕ} (hn : n < d)
    (i p : ∀ j, Fin (dims j)) (b : Fin (dims ⟨n, hn⟩)) :
    hosvdWeight P n i p * P ⟨n, hn⟩ (p ⟨n, hn⟩) b =
      if p ⟨n, hn⟩ = i ⟨n, hn⟩ then
        hosvdWeight P (n + 1) i (Function.update p ⟨n, hn⟩ b) else 0 := by
  by_cases ha : p ⟨n, hn⟩ = i ⟨n, hn⟩
  · simp only [ha, if_true]
    let jn : Fin d := ⟨n, hn⟩
    unfold hosvdWeight
    set f : Fin d → 𝕜 := fun j ↦
      if j.val < n then P j (i j) (p j) else if p j = i j then 1 else 0
    set g : Fin d → 𝕜 := fun j ↦
      if j.val < n + 1 then P j (i j) (Function.update p jn b j)
      else if Function.update p jn b j = i j then 1 else 0
    have hfj : f jn = 1 := by simp [f, jn, ha, Nat.lt_irrefl]
    have hgj : g jn = P jn (i jn) b := by
      simp [g, jn, Function.update_self, Nat.lt_succ_self]
    have hfg : ∀ j ∈ Finset.univ.erase jn, f j = g j := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hjv : j.val ≠ n := fun hv ↦ hj (Fin.ext hv)
      by_cases hlt : j.val < n
      · have hlt1 : j.val < n + 1 := Nat.lt_succ_of_lt hlt
        simp only [f, g, if_pos hlt, if_pos hlt1, Function.update_of_ne hj]
      · have hge : ¬ j.val < n + 1 :=
          not_lt.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hlt) hjv.symm))
        simp only [f, g, if_neg hlt, if_neg hge, Function.update_of_ne hj]
    calc
      (∏ j, f j) * P jn (i jn) b
          = ((∏ j ∈ Finset.univ.erase jn, f j) * f jn) * P jn (i jn) b := by
            rw [← Finset.prod_erase_mul _ f (Finset.mem_univ jn)]
      _ = (∏ j ∈ Finset.univ.erase jn, f j) * P jn (i jn) b := by rw [hfj, mul_one]
      _ = (∏ j ∈ Finset.univ.erase jn, g j) * g jn := by rw [← hgj, Finset.prod_congr rfl hfg]
      _ = ∏ j, g j := Finset.prod_erase_mul _ g (Finset.mem_univ jn)
  · have hzero : hosvdWeight P n i p = 0 := by
      unfold hosvdWeight
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨n, hn⟩) (by simp [ha, Nat.lt_irrefl])
    simp [ha, hzero]

private theorem sum_hosvdWeight_modeMul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) {n : ℕ} (hn : n < d)
    (i : ∀ j, Fin (dims j)) (T : CoordinateTensor 𝕜 dims) :
    ∑ k, hosvdWeight P n i k * modeMul ⟨n, hn⟩ (P ⟨n, hn⟩) T k =
      ∑ k, hosvdWeight P (n + 1) i k * T k := by
  let jn : Fin d := ⟨n, hn⟩
  let e := Equiv.piSplitAt jn (fun j ↦ Fin (dims j))
  have hexp (k) : hosvdWeight P n i k * modeMul jn (P jn) T k =
      ∑ b, (if k jn = i jn then hosvdWeight P (n + 1) i (Function.update k jn b) else 0) *
        T (Function.update k jn b) := by
    rw [modeMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, hosvdWeight_succ P hn i, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hexp k, ← e.symm.sum_comp]
  simp only [e, Fintype.sum_prod_type, piSplitAt_symm_mode, update_eq_piSplitAt_symm, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_ite_eq' _ (i jn), if_pos (Finset.mem_univ _), Finset.sum_comm]
  have hsum := e.symm.sum_comp (fun k ↦ hosvdWeight P (n + 1) i k * T k)
  simpa [Fintype.sum_prod_type] using hsum

private theorem prefixMul_apply_eq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜) (n : ℕ)
    (T : CoordinateTensor 𝕜 dims) (i : ∀ j, Fin (dims j)) :
    prefixMul P n T i = ∑ k, hosvdWeight P n i k * T k := by
  induction n generalizing T with
  | zero =>
      unfold prefixMul hosvdWeight
      have h0 (j : Fin d) : ¬ j.val < 0 := Nat.not_lt_zero _
      simp only [h0, ite_false]
      simp_rw [prod_indicator_eq, ite_mul, one_mul, zero_mul]
      simp [Finset.mem_univ]
  | succ n ih =>
      by_cases hn : n < d
      · unfold prefixMul
        simp only [hn, dite_true, ih]
        exact sum_hosvdWeight_modeMul P hn i T
      · unfold prefixMul
        simp only [hn, dite_false, ih]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        unfold hosvdWeight
        refine congrArg (fun w ↦ w * T k) (Finset.prod_congr rfl fun j _ ↦ ?_)
        have hj : j.val < n := lt_of_lt_of_le j.isLt (not_lt.mp hn)
        simp [hj, Nat.lt_succ_of_lt hj]

private theorem hosvdWeight_eq_prod {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜)
    (i k : ∀ j, Fin (dims j)) :
    hosvdWeight P d i k = ∏ j, P j (i j) (k j) := by
  unfold hosvdWeight
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

private theorem sum_norm_sq_sub_prefixMul_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {dims : Fin d → ℕ}
    (P : ∀ j : Fin d, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜)
    (hA : ∀ j, (P j)ᴴ = P j) (hId : ∀ j, P j * P j = P j) (T : CoordinateTensor 𝕜 dims) (n : ℕ) :
    ∑ i, ‖(T - prefixMul P n T) i‖ ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < n),
        ∑ i, ‖(T - modeMul j (P j) T) i‖ ^ 2 := by
  induction n with
  | zero =>
      simp [prefixMul, sub_self, norm_zero, Nat.not_lt_zero]
  | succ n ih =>
      by_cases hn : n < d
      · let jn : Fin d := ⟨n, hn⟩
        let M : CoordinateTensor 𝕜 dims → CoordinateTensor 𝕜 dims := modeMul jn (P jn)
        let Q : CoordinateTensor 𝕜 dims → CoordinateTensor 𝕜 dims := prefixMul P n
        have hpre : prefixMul P (n + 1) T = Q (M T) := by
          unfold prefixMul
          rw [dif_pos hn]
        have hcomm : Q (M T) = M (Q T) :=
          prefixMul_modeMul_comm P jn (P jn) n (Nat.le_refl n) T
        let X : CoordinateTensor 𝕜 dims := T - M T
        let Z : CoordinateTensor 𝕜 dims := T - Q T
        have hMZ : M Z = M T - Q (M T) := by
          change modeMul jn (P jn) (T - Q T) =
            modeMul jn (P jn) T - Q (modeMul jn (P jn) T)
          rw [modeMul_sub_right]
          exact congrArg (modeMul jn (P jn) T - ·) (by simpa [M] using hcomm.symm)
        have hX : M X = 0 := by
          change modeMul jn (P jn) (T - M T) = 0
          rw [modeMul_sub_right, modeMul_mul, hId jn, sub_self]
        have horth : inner 𝕜 (WithLp.toLp 2 X) (WithLp.toLp 2 (M Z)) = 0 := by
          have hsym := inner_modeMul_comm jn (P jn) (hA jn) X Z
          simpa [hX, M] using hsym.symm
        have hadd : WithLp.toLp 2 X + WithLp.toLp 2 (M Z) =
            WithLp.toLp 2 (T - Q (M T)) := by
          rw [← WithLp.toLp_add]
          congr 1
          ext i
          simp only [X, Z, hMZ, Pi.add_apply, Pi.sub_apply]
          abel
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (WithLp.toLp 2 X) (WithLp.toLp 2 (M Z)) horth
        rw [hadd, ← pow_two, ← pow_two, ← pow_two] at hpy
        have hsplit : ∑ i, ‖(T - Q (M T)) i‖ ^ 2 =
            ∑ i, ‖X i‖ ^ 2 + ∑ i, ‖(M Z) i‖ ^ 2 := by
          simpa [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using hpy
        have hleZ : ∑ i, ‖(M Z) i‖ ^ 2 ≤ ∑ i, ‖Z i‖ ^ 2 :=
          sum_norm_sq_modeMul_le jn (P jn) (hA jn) (hId jn) Z
        have hnot : jn ∉ Finset.univ.filter (fun j : Fin d ↦ j.val < n) := by simp [jn]
        have hins : Finset.univ.filter (fun j : Fin d ↦ j.val < n + 1) =
            insert jn (Finset.univ.filter (fun j : Fin d ↦ j.val < n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (heq.trans (by simp [jn])))
          · intro hj
            rcases hj with rfl | hlt
            · simpa [jn] using Nat.lt_succ_self n
            · exact Nat.lt_succ_of_lt hlt
        calc
          ∑ i, ‖(T - prefixMul P (n + 1) T) i‖ ^ 2
              = ∑ i, ‖X i‖ ^ 2 + ∑ i, ‖(M Z) i‖ ^ 2 := by rw [hpre, hsplit]
          _ ≤ ∑ i, ‖X i‖ ^ 2 + ∑ i, ‖Z i‖ ^ 2 := by gcongr
          _ ≤ ∑ i, ‖(T - M T) i‖ ^ 2 +
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < n),
                  ∑ i, ‖(T - modeMul j (P j) T) i‖ ^ 2 := by
                have hle := add_le_add_left ih (∑ i, ‖X i‖ ^ 2)
                simpa [X, Z, Q] using hle
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < n + 1),
                ∑ i, ‖(T - modeMul j (P j) T) i‖ ^ 2 := by
              rw [hins, Finset.sum_insert hnot]
      · have hpre : prefixMul P (n + 1) T = prefixMul P n T := by
          simp [prefixMul, hn]
        have hfilter : Finset.univ.filter (fun j : Fin d ↦ j.val < n + 1) =
            Finset.univ.filter (fun j : Fin d ↦ j.val < n) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ lt_of_lt_of_le j.isLt (not_lt.mp hn), fun h ↦ Nat.lt_succ_of_lt h⟩
        rw [hpre, hfilter]
        exact ih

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
  classical
  let P : ∀ j, Matrix (Fin (dims j)) (Fin (dims j)) 𝕜 := fun j ↦ U j * (U j)ᴴ
  have hP (j : Fin d) : (P j)ᴴ = P j ∧ (P j) * P j = P j :=
    frame_conjTranspose_hermitian_idempotent (U j) (hU j)
  have herr (j : Fin d) :
      ∑ i, ‖(T - modeMul j (P j) T) i‖ ^ 2 =
        ∑ k ∈ Finset.Ico (r j) (dims j),
          (modeUnfold T j).toEuclideanLin.singularValues k ^ 2 := by
    rw [show T - modeMul j (P j) T = modeMul j (1 - P j) T by rw [modeMul_sub_left, modeMul_one]]
    rw [sum_norm_sq_eq_sumSqEntries_modeUnfold, modeUnfold_modeMul]
    simpa [P] using
      sumSqEntries_sub_frame_eq_tail (modeUnfold T j) (U j) (hU j) (hmode j)
  have hfun : prefixMul P d T = fun i ↦ ∑ k, (∏ j, P j (i j) (k j)) * T k := by
    ext i
    simp_rw [prefixMul_apply_eq, hosvdWeight_eq_prod]
  suffices ∑ i, ‖T i - prefixMul P d T i‖ ^ 2 ≤
      ∑ j, ∑ k ∈ Finset.Ico (r j) (dims j),
        (modeUnfold T j).toEuclideanLin.singularValues k ^ 2 by
    simpa [hfun] using this
  refine (sum_norm_sq_sub_prefixMul_le P (fun j ↦ (hP j).1) (fun j ↦ (hP j).2) T d).trans ?_
  have huniv : Finset.univ.filter (fun j : Fin d ↦ j.val < d) = Finset.univ := by
    ext j
    simp [j.isLt]
  rw [huniv]
  exact Finset.sum_le_sum fun j _ ↦ (herr j).le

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
