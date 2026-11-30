module

public import NASC.Support.GaussianMatrix

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort

/-!
# Sparse recovery

The null space property, robust recovery, the restricted isometry threshold, and
Gaussian measurements. The Gaussian law is the independent entry law of the range finder.
Coordinates are indexed by an arbitrary finite type `ι` and scalars lie in an `RCLike` field;
the Gaussian measurement theorem is stated for real matrices with `Fin` indices.

## Main definitions

* `NASC.restrictedL1`, `NASC.restrictedL2`: the `ℓ¹` and `ℓ²` norms over a set of coordinates.
* `NASC.IsSparse`: at most `s` nonzero coordinates.
* `NASC.HasNullSpaceProperty`: the strict null space property of order `s`.
* `NASC.HasRobustNullSpaceProperty`: the robust `ℓ²` null space property with constants `ρ, τ`.
* `NASC.HasRestrictedIsometry`: the restricted isometry property of order `s` with constant `δ`.

## Main results

* `NASC.nullSpaceProperty_iff_basisPursuit_unique`: exact recovery by basis pursuit.
* `NASC.recovery_error_le_of_robustNullSpace`: the robust recovery error bound.
* `NASC.hasRobustNullSpaceProperty_of_restrictedIsometry`: the `4/√41` threshold.
* `NASC.gaussianMatrixLaw_not_restrictedIsometry_le`: Gaussian matrices have the restricted
  isometry property with high probability.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix ENNReal NNReal

variable {𝕜 ι κ : Type*}

/-- Sum of absolute coordinates over a finite subset. -/
def restrictedL1 [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) : ℝ :=
  ∑ i ∈ S, ‖x i‖

/-- The defining formula of `restrictedL1`. -/
theorem restrictedL1_def [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) :
    restrictedL1 S x = ∑ i ∈ S, ‖x i‖ := by
  rfl

/-- Euclidean length restricted to a finite subset of coordinates. -/
def restrictedL2 [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) : ℝ :=
  Real.sqrt (∑ i ∈ S, ‖x i‖ ^ 2)

/-- The defining formula of `restrictedL2`. -/
theorem restrictedL2_def [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) :
    restrictedL2 S x = Real.sqrt (∑ i ∈ S, ‖x i‖ ^ 2) := by
  rfl

/-- The vector is supported on at most $s$ coordinates. -/
def IsSparse [Zero 𝕜] (s : ℕ) (x : ι → 𝕜) : Prop :=
  ∃ S : Finset ι, S.card ≤ s ∧ ∀ i ∉ S, x i = 0

/-- The defining property of `IsSparse`. -/
theorem isSparse_iff [Zero 𝕜] (s : ℕ) (x : ι → 𝕜) :
    IsSparse s x ↔ ∃ S : Finset ι, S.card ≤ s ∧ ∀ i ∉ S, x i = 0 :=
  Iff.rfl

/-- The strict null space property of order $s$: on every nonzero kernel vector, the `ℓ¹`
mass on any set of at most $s$ coordinates is smaller than the mass on its complement. -/
def HasNullSpaceProperty [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (s : ℕ) : Prop :=
  ∀ v : ι → 𝕜, v ≠ 0 → A *ᵥ v = 0 →
    ∀ S : Finset ι, S.card ≤ s → restrictedL1 S v < restrictedL1 Sᶜ v

/-- The defining property of `HasNullSpaceProperty`. -/
theorem hasNullSpaceProperty_iff [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (s : ℕ) :
    HasNullSpaceProperty A s ↔ ∀ v : ι → 𝕜, v ≠ 0 → A *ᵥ v = 0 →
      ∀ S : Finset ι, S.card ≤ s → restrictedL1 S v < restrictedL1 Sᶜ v :=
  Iff.rfl

/-- **Gap 13.12.** The strict null space property is necessary and sufficient
for exact basis pursuit on every sparse input. -/
theorem nullSpaceProperty_iff_basisPursuit_unique [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (s : ℕ) :
    HasNullSpaceProperty A s ↔
      ∀ x, IsSparse s x → ∀ z, A *ᵥ z = A *ᵥ x → z ≠ x →
        restrictedL1 Finset.univ x < restrictedL1 Finset.univ z := by
  have hsplit (S : Finset ι) (v : ι → 𝕜) :
      restrictedL1 S v + restrictedL1 Sᶜ v = restrictedL1 Finset.univ v :=
    S.sum_add_sum_compl (fun i ↦ ‖v i‖)
  constructor
  · intro h x ⟨S, hS, hx⟩ z hz hne
    have hker : A *ᵥ (z - x) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hlt := h (z - x) (sub_ne_zero.mpr hne) hker S hS
    have hsum : restrictedL1 S x ≤ restrictedL1 S z + restrictedL1 S (z - x) := by
      rw [restrictedL1_def, restrictedL1_def S z, restrictedL1_def S (z - x),
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Pi.sub_apply, norm_sub_rev (z i) (x i)]
      exact norm_le_insert' _ _
    have hxzero : restrictedL1 Sᶜ x = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hx i (Finset.mem_compl.mp hi), norm_zero]
    have hzcomp : restrictedL1 Sᶜ (z - x) = restrictedL1 Sᶜ z := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Pi.sub_apply, hx i (Finset.mem_compl.mp hi), sub_zero]
    rw [← hsplit S x, ← hsplit S z, hxzero, add_zero]
    linarith only [hsum, hlt, hzcomp]
  · intro h v hv hvA S hS
    let x : ι → 𝕜 := fun i ↦ if i ∈ S then -v i else 0
    let z := x + v
    have hx : IsSparse s x := ⟨S, hS, fun i hi ↦ ite_eq_right hi⟩
    have hz : A *ᵥ z = A *ᵥ x := by
      dsimp only [z]
      rw [Matrix.mulVec_add, hvA, add_zero]
    have hne : z ≠ x := fun he ↦ hv (add_right_inj x |>.mp (he.trans (add_zero x).symm))
    have hxS : restrictedL1 S x = restrictedL1 S v := by
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [x, ite_eq_left hi, norm_neg]
    have hxC : restrictedL1 Sᶜ x = 0 := by
      exact Finset.sum_eq_zero fun i hi ↦ by simp only [x, ite_eq_right (Finset.mem_compl.mp hi),
        norm_zero]
    have hzS : restrictedL1 S z = 0 := by
      exact Finset.sum_eq_zero fun i hi ↦ by
        simp only [z, x, Pi.add_apply, ite_eq_left hi, neg_add_cancel, norm_zero]
    have hzC : restrictedL1 Sᶜ z = restrictedL1 Sᶜ v := by
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp only [z, x, Pi.add_apply, ite_eq_right (Finset.mem_compl.mp hi), zero_add]
    simpa only [← hsplit S x, ← hsplit S z, hxS, hxC, hzS, hzC, add_zero, zero_add] using
      h x hx z hz hne

/-- The robust Euclidean null space property with constants $\rho,\tau$. -/
def HasRobustNullSpaceProperty [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι 𝕜) (s : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ (v : ι → 𝕜) (S : Finset ι), S.card ≤ s →
    restrictedL2 S v ≤ ρ / Real.sqrt s * restrictedL1 Sᶜ v +
      τ * restrictedL2 Finset.univ (A *ᵥ v)

/-- The defining property of `HasRobustNullSpaceProperty`. -/
theorem hasRobustNullSpaceProperty_iff [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι 𝕜) (s : ℕ) (ρ τ : ℝ) :
    HasRobustNullSpaceProperty A s ρ τ ↔ ∀ (v : ι → 𝕜) (S : Finset ι), S.card ≤ s →
      restrictedL2 S v ≤ ρ / Real.sqrt s * restrictedL1 Sᶜ v +
        τ * restrictedL2 Finset.univ (A *ᵥ v) :=
  Iff.rfl

/-- Restricted `ℓ¹` mass is a sum of norms, hence nonnegative. -/
theorem restrictedL1_nonneg [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) : 0 ≤ restrictedL1 S x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Restricted Euclidean length is a square root, hence nonnegative. -/
theorem restrictedL2_nonneg [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) : 0 ≤ restrictedL2 S x := by
  rw [restrictedL2_def]
  exact Real.sqrt_nonneg _

/-- The square of the restricted Euclidean length is the sum of squared coordinates. -/
theorem restrictedL2_sq [RCLike 𝕜] (S : Finset ι) (x : ι → 𝕜) :
    restrictedL2 S x ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 2 := by
  rw [restrictedL2_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Cauchy–Schwarz: on at most `s` coordinates, `ℓ¹` mass is at most `√s` times `ℓ²` mass. -/
theorem restrictedL1_le_sqrt_mul_restrictedL2 [RCLike 𝕜] {s : ℕ} (S : Finset ι) (x : ι → 𝕜)
    (hS : S.card ≤ s) :
    restrictedL1 S x ≤ Real.sqrt s * restrictedL2 S x := by
  have hsum : ∑ i ∈ S, (1 : ℝ) ^ 2 = S.card := by
    simp [one_pow, Finset.sum_const, nsmul_eq_mul]
  calc
    restrictedL1 S x = ∑ i ∈ S, ‖x i‖ * (1 : ℝ) := by
      simp [restrictedL1_def]
    _ ≤ Real.sqrt (∑ i ∈ S, ‖x i‖ ^ 2) *
        Real.sqrt (∑ i ∈ S, (1 : ℝ) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = restrictedL2 S x * Real.sqrt S.card := by
      rw [hsum, ← restrictedL2_def, mul_comm]
    _ ≤ Real.sqrt s * restrictedL2 S x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hS))
        (restrictedL2_nonneg _ _)

/-- The Euclidean norm splits across a set and its complement by the triangle inequality. -/
theorem restrictedL2_le_add_compl [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (v : ι → 𝕜) :
    restrictedL2 Finset.univ v ≤ restrictedL2 S v + restrictedL2 Sᶜ v := by
  have hsplit := S.sum_add_sum_compl (fun i ↦ ‖v i‖ ^ 2)
  have ha : 0 ≤ ∑ i ∈ S, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ Sᶜ, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [restrictedL2_def, restrictedL2_def, restrictedL2_def,
    ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [← hsplit, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hcross : 0 ≤ 2 * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) *
      Real.sqrt (∑ i ∈ Sᶜ, ‖v i‖ ^ 2) := by
    positivity
  linarith

/-- Moving from `x` to `z` charges the complement `ℓ¹` mass by the full `ℓ¹` gap on `S`. -/
theorem restrictedL1_compl_sub_le [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (x z : ι → 𝕜)
    (S : Finset ι) :
    restrictedL1 Sᶜ (z - x) ≤ restrictedL1 Finset.univ z - restrictedL1 Finset.univ x +
      2 * restrictedL1 Sᶜ x + restrictedL1 S (z - x) := by
  have hsplit (w : ι → 𝕜) :
      restrictedL1 S w + restrictedL1 Sᶜ w = restrictedL1 Finset.univ w :=
    S.sum_add_sum_compl fun i ↦ ‖w i‖
  have hcompl : restrictedL1 Sᶜ (z - x) ≤ restrictedL1 Sᶜ z + restrictedL1 Sᶜ x := by
    rw [restrictedL1_def, restrictedL1_def, restrictedL1_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ norm_sub_le _ _
  have hS : restrictedL1 S x ≤ restrictedL1 S z + restrictedL1 S (z - x) := by
    rw [restrictedL1_def, restrictedL1_def, restrictedL1_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx : x i = z i - (z - x) i := by simp [Pi.sub_apply]
    rw [hx]
    exact norm_sub_le _ _
  linarith [hsplit z, hsplit x, hcompl, hS]

/-- A coordinate set of cardinality `t` maximizing the `ℓ¹` mass. -/
theorem exists_finset_max_restrictedL1 [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (v : ι → 𝕜)
    (t : ℕ) (ht : t ≤ Fintype.card ι) :
    ∃ T : Finset ι, T.card = t ∧
      ∀ U : Finset ι, U.card = t → restrictedL1 U v ≤ restrictedL1 T v := by
  obtain ⟨T, hTmem, hmax⟩ := (Finset.univ.powersetCard t).exists_max_image
    (fun U ↦ restrictedL1 U v)
    (Finset.powersetCard_nonempty.2 (by simpa [Finset.card_univ] using ht))
  refine ⟨T, (Finset.mem_powersetCard.1 hTmem).2, fun U hU ↦ ?_⟩
  exact hmax U (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU⟩)

/-- Every coordinate outside a maximal `ℓ¹` set is at most every coordinate inside it. -/
theorem norm_le_norm_of_max_restrictedL1 [RCLike 𝕜] [DecidableEq ι] {t : ℕ} {T : Finset ι}
    {v : ι → 𝕜} (hT : T.card = t)
    (hmax : ∀ U : Finset ι, U.card = t → restrictedL1 U v ≤ restrictedL1 T v) {i j : ι}
    (hi : i ∉ T) (hj : j ∈ T) : ‖v i‖ ≤ ‖v j‖ := by
  let U := insert i (T.erase j)
  have hiU : i ∉ T.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  have ht : 1 ≤ t := by
    rw [← hT]
    exact Finset.one_le_card.mpr ⟨j, hj⟩
  have hUcard : U.card = t := by
    rw [Finset.card_insert_of_notMem hiU, Finset.card_erase_of_mem hj, hT,
      Nat.sub_add_cancel ht]
  have hUle := hmax U hUcard
  rw [restrictedL1_def, restrictedL1_def, Finset.sum_insert hiU,
    ← Finset.sum_erase_add T (fun k ↦ ‖v k‖) hj] at hUle
  linarith

/-- Off a largest block of size `min s (card ι)`, Euclidean mass is at most the full `ℓ¹`
mass divided by `√s`. -/
theorem restrictedL2_compl_le_div_sqrt [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : 0 < s) (v : ι → 𝕜) (T : Finset ι) (hT : T.card = min s (Fintype.card ι))
    (hord : ∀ i ∉ T, ∀ j ∈ T, ‖v i‖ ≤ ‖v j‖) :
    restrictedL2 Tᶜ v ≤ restrictedL1 Finset.univ v / Real.sqrt s := by
  rcases Tᶜ.eq_empty_or_nonempty with hTc | hTc
  · rw [hTc, restrictedL2_def, Finset.sum_empty, Real.sqrt_zero]
    exact div_nonneg (restrictedL1_nonneg _ _) (Real.sqrt_nonneg _)
  · have hlt : T.card < Fintype.card ι := by
      have hpos : 0 < Fintype.card ι - T.card := by
        rw [← Finset.card_compl]
        exact Finset.card_pos.mpr hTc
      have hle : T.card ≤ Fintype.card ι := Finset.card_le_card (Finset.subset_univ _)
      omega
    have hsle : s ≤ Fintype.card ι := by
      by_contra h
      have hltc : Fintype.card ι < s := Nat.lt_of_not_ge h
      rw [hT, min_eq_right hltc.le] at hlt
      exact lt_irrefl _ hlt
    have hcard : T.card = s := by rw [hT, min_eq_left hsle]
    have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hs)
    obtain ⟨j, hj, hjmin⟩ := T.exists_max_image (fun k ↦ -‖v k‖) hTne
    have hm : ‖v j‖ ≤ restrictedL1 Finset.univ v / s := by
      have havg : (T.card : ℝ) * ‖v j‖ ≤ restrictedL1 T v := by
        rw [restrictedL1_def, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have := hjmin k hk
        linarith
      rw [hcard] at havg
      have hTle : restrictedL1 T v ≤ restrictedL1 Finset.univ v := by
        rw [restrictedL1_def, restrictedL1_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ norm_nonneg _
      rw [le_div_iff₀ (Nat.cast_pos.mpr hs), mul_comm]
      exact havg.trans hTle
    have hsq : ∑ i ∈ Tᶜ, ‖v i‖ ^ 2 ≤ restrictedL1 Finset.univ v ^ 2 / s := by
      have hterm : ∀ i ∈ Tᶜ, ‖v i‖ ^ 2 ≤
          restrictedL1 Finset.univ v / s * ‖v i‖ := by
        intro i hi
        have hine : ‖v i‖ ≤ ‖v j‖ := hord i (Finset.mem_compl.mp hi) j hj
        calc
          ‖v i‖ ^ 2 = ‖v i‖ * ‖v i‖ := by ring
          _ ≤ ‖v i‖ * (restrictedL1 Finset.univ v / s) :=
            mul_le_mul_of_nonneg_left (hine.trans hm) (norm_nonneg _)
          _ = restrictedL1 Finset.univ v / s * ‖v i‖ := by ring
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum
      have hcompl : restrictedL1 Tᶜ v ≤ restrictedL1 Finset.univ v := by
        rw [restrictedL1_def, restrictedL1_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ norm_nonneg _
      calc
        ∑ i ∈ Tᶜ, ‖v i‖ ^ 2 ≤
            restrictedL1 Finset.univ v / s * restrictedL1 Tᶜ v := hsum
        _ ≤ restrictedL1 Finset.univ v / s * restrictedL1 Finset.univ v :=
          mul_le_mul_of_nonneg_left hcompl
            (div_nonneg (restrictedL1_nonneg _ _) (Nat.cast_nonneg _))
        _ = restrictedL1 Finset.univ v ^ 2 / s := by ring
    rw [restrictedL2_def, ← Real.sqrt_sq (div_nonneg (restrictedL1_nonneg _ _)
      (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    exact hsq

/-- Robust null space control and the support gap bound the full `ℓ¹` mass of `z - x`. -/
theorem restrictedL1_le_of_robustNullSpace [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℕ} (hs : 0 < s) (A : Matrix κ ι 𝕜) {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hA : HasRobustNullSpaceProperty A s ρ τ) (x z : ι → 𝕜) (S : Finset ι) (hS : S.card ≤ s) :
    restrictedL1 Finset.univ (z - x) ≤ (1 + ρ) / (1 - ρ) *
        (restrictedL1 Finset.univ z - restrictedL1 Finset.univ x + 2 * restrictedL1 Sᶜ x) +
      2 * τ * Real.sqrt s / (1 - ρ) * restrictedL2 Finset.univ (A *ᵥ (z - x)) := by
  set v := z - x
  generalize hσdef :
    restrictedL1 Finset.univ z - restrictedL1 Finset.univ x + 2 * restrictedL1 Sᶜ x = σ
  set R := restrictedL2 Finset.univ (A *ᵥ v)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hs)).ne'
  have hsplit : restrictedL1 S v + restrictedL1 Sᶜ v = restrictedL1 Finset.univ v :=
    S.sum_add_sum_compl fun i ↦ ‖v i‖
  have hcompl : restrictedL1 Sᶜ v ≤ σ + restrictedL1 S v := by
    simpa [v, ← hσdef] using restrictedL1_compl_sub_le x z S
  have hL1s : restrictedL1 S v ≤ ρ * restrictedL1 Sᶜ v + τ * Real.sqrt s * R := by
    have hNSP := hA v S hS
    have hmul := mul_le_mul_of_nonneg_left hNSP (Real.sqrt_nonneg s)
    have hCS := restrictedL1_le_sqrt_mul_restrictedL2 S v hS
    calc
      restrictedL1 S v ≤ Real.sqrt s * restrictedL2 S v := hCS
      _ ≤ Real.sqrt s * (ρ / Real.sqrt s * restrictedL1 Sᶜ v + τ * R) := hmul
      _ = ρ * restrictedL1 Sᶜ v + Real.sqrt s * (τ * R) := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hsqrt]
      _ = ρ * restrictedL1 Sᶜ v + τ * Real.sqrt s * R := by
        rw [mul_left_comm (Real.sqrt s) τ R, mul_assoc]
  have hclear : (1 - ρ) * restrictedL1 Finset.univ v ≤
      (1 + ρ) * σ + 2 * τ * Real.sqrt s * R := by
    have hsum : restrictedL1 Finset.univ v = restrictedL1 S v + restrictedL1 Sᶜ v :=
      hsplit.symm
    nlinarith [hρ]
  rw [← mul_le_mul_iff_of_pos_left h1ρ]
  refine hclear.trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ (1 + ρ) h1ρ.ne',
    mul_div_cancel₀ (2 * τ * Real.sqrt s) h1ρ.ne']

/-- A largest coordinate block and robust null space control bound the Euclidean norm by the
full `ℓ¹` mass. -/
theorem restrictedL2_le_mul_restrictedL1_of_robustNullSpace [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {s : ℕ} (hs : 0 < s) (A : Matrix κ ι 𝕜) {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hA : HasRobustNullSpaceProperty A s ρ τ) (v : ι → 𝕜) :
    restrictedL2 Finset.univ v ≤ (1 + ρ) / Real.sqrt s * restrictedL1 Finset.univ v +
      τ * restrictedL2 Finset.univ (A *ᵥ v) := by
  obtain ⟨T, hTcard, hmax⟩ := exists_finset_max_restrictedL1 v (min s (Fintype.card ι))
    (min_le_right _ _)
  have hord : ∀ i ∉ T, ∀ j ∈ T, ‖v i‖ ≤ ‖v j‖ :=
    fun i hi j hj ↦ norm_le_norm_of_max_restrictedL1 hTcard hmax hi hj
  have hStech := restrictedL2_compl_le_div_sqrt hs v T hTcard hord
  have hcard : T.card ≤ s := by rw [hTcard]; exact min_le_left _ _
  have hNSP := hA v T hcard
  set R := restrictedL2 Finset.univ (A *ᵥ v)
  have hT2 : restrictedL2 T v ≤ ρ / Real.sqrt s * restrictedL1 Finset.univ v + τ * R := by
    have hmono : restrictedL1 Tᶜ v ≤ restrictedL1 Finset.univ v := by
      rw [restrictedL1_def, restrictedL1_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ norm_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hρ (Real.sqrt_nonneg s))
    have hNSP' : restrictedL2 T v ≤ ρ / Real.sqrt s * restrictedL1 Tᶜ v + τ * R := hNSP
    linarith
  calc
    restrictedL2 Finset.univ v ≤ restrictedL2 T v + restrictedL2 Tᶜ v :=
      restrictedL2_le_add_compl T v
    _ ≤ (ρ / Real.sqrt s * restrictedL1 Finset.univ v + τ * R) +
        restrictedL1 Finset.univ v / Real.sqrt s := add_le_add hT2 hStech
    _ = (1 + ρ) / Real.sqrt s * restrictedL1 Finset.univ v + τ * R := by ring

/-- **Gap 13.13.** Robust null space control yields the quantitative Euclidean
recovery error, for any choice of a support of size at most $s$. -/
theorem recovery_error_le_of_robustNullSpace [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {s : ℕ} (hs : 0 < s)
    (A : Matrix κ ι 𝕜) {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hτ : 0 < τ)
    (hA : HasRobustNullSpaceProperty A s ρ τ) (x z : ι → 𝕜)
    (S : Finset ι) (hS : S.card ≤ s) :
    restrictedL2 Finset.univ (z - x) ≤ (1 + ρ) ^ 2 / ((1 - ρ) * Real.sqrt s) *
      (restrictedL1 Finset.univ z - restrictedL1 Finset.univ x + 2 * restrictedL1 Sᶜ x) +
      (3 + ρ) * τ / (1 - ρ) * restrictedL2 Finset.univ (A *ᵥ (z - x)) := by
  have hτ0 : 0 ≤ τ := hτ.le
  set v := z - x
  set σ := restrictedL1 Finset.univ z - restrictedL1 Finset.univ x + 2 * restrictedL1 Sᶜ x
  set R := restrictedL2 Finset.univ (A *ᵥ v)
  have hL1 : restrictedL1 Finset.univ v ≤ (1 + ρ) / (1 - ρ) * σ +
      2 * τ * Real.sqrt s / (1 - ρ) * R := by
    simpa [v, σ, R] using restrictedL1_le_of_robustNullSpace hs A hρ hρ' hA x z S hS
  have hL2 : restrictedL2 Finset.univ v ≤
      (1 + ρ) / Real.sqrt s * restrictedL1 Finset.univ v + τ * R := by
    simpa [v, R] using restrictedL2_le_mul_restrictedL1_of_robustNullSpace hs A hρ hA v
  have hcoef : 0 ≤ (1 + ρ) / Real.sqrt s :=
    div_nonneg (by linarith [hρ, hτ0]) (Real.sqrt_nonneg _)
  calc
    restrictedL2 Finset.univ v ≤ (1 + ρ) / Real.sqrt s * restrictedL1 Finset.univ v +
        τ * R := hL2
    _ ≤ (1 + ρ) / Real.sqrt s * ((1 + ρ) / (1 - ρ) * σ +
        2 * τ * Real.sqrt s / (1 - ρ) * R) + τ * R := by
      have hmul := mul_le_mul_of_nonneg_left hL1 hcoef
      linarith
    _ = (1 + ρ) ^ 2 / ((1 - ρ) * Real.sqrt s) * σ + (3 + ρ) * τ / (1 - ρ) * R := by
      have hb : (1 - ρ) ≠ 0 := by linarith [hρ']
      have hq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hs)).ne'
      have hσ : (1 + ρ) / Real.sqrt s * ((1 + ρ) / (1 - ρ) * σ) =
          (1 + ρ) ^ 2 / ((1 - ρ) * Real.sqrt s) * σ := by
        rw [← mul_assoc, div_mul_div_comm, ← sq, mul_comm (Real.sqrt s) (1 - ρ)]
      have hscale : (1 + ρ) / Real.sqrt s * (2 * τ * Real.sqrt s / (1 - ρ)) =
          (1 + ρ) * (2 * τ) / (1 - ρ) := by
        rw [div_mul_div_comm, ← mul_assoc, mul_comm (Real.sqrt s) (1 - ρ),
          mul_div_mul_right _ _ hq]
      have hR : (1 + ρ) / Real.sqrt s * (2 * τ * Real.sqrt s / (1 - ρ) * R) =
          (1 + ρ) * (2 * τ) / (1 - ρ) * R := by
        rw [← mul_assoc, hscale]
      rw [mul_add, hσ, hR, add_assoc]
      have hcoefR : (1 + ρ) * (2 * τ) / (1 - ρ) + τ = (3 + ρ) * τ / (1 - ρ) := by
        apply mul_left_cancel₀ hb
        rw [mul_add, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb]
        ring
      rw [← add_mul, hcoefR]

/-- A restricted isometry estimate for all vectors of sparsity at most $s$. -/
def HasRestrictedIsometry [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix κ ι 𝕜) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ x, IsSparse s x →
    (1 - δ) * restrictedL2 Finset.univ x ^ 2 ≤ restrictedL2 Finset.univ (A *ᵥ x) ^ 2 ∧
    restrictedL2 Finset.univ (A *ᵥ x) ^ 2 ≤ (1 + δ) * restrictedL2 Finset.univ x ^ 2

/-- The defining property of `HasRestrictedIsometry`. -/
theorem hasRestrictedIsometry_iff [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix κ ι 𝕜) (s : ℕ) (δ : ℝ) :
    HasRestrictedIsometry A s δ ↔ ∀ x, IsSparse s x →
      (1 - δ) * restrictedL2 Finset.univ x ^ 2 ≤ restrictedL2 Finset.univ (A *ᵥ x) ^ 2 ∧
      restrictedL2 Finset.univ (A *ᵥ x) ^ 2 ≤ (1 + δ) * restrictedL2 Finset.univ x ^ 2 :=
  Iff.rfl

/-- Every constant strictly below $4/\sqrt{41}$ is strictly less than one. -/
theorem four_div_sqrt_fortyOne_lt_one : (4 : ℝ) / Real.sqrt 41 < 1 := by
  have hsqrt : 0 < Real.sqrt (41 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_one hsqrt, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Below the restricted-isometry threshold, `δ² < 16/41` and `1 - δ²` stays positive. -/
theorem delta_sq_lt_sixteen_div_fortyOne {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ < 4 / Real.sqrt 41) :
    δ ^ 2 < 16 / 41 ∧ δ < 1 ∧ 0 < 1 - δ ^ 2 := by
  have h4lt : (4 : ℝ) / Real.sqrt 41 < 1 := four_div_sqrt_fortyOne_lt_one
  have hδ1 : δ < 1 := lt_trans hδ h4lt
  have hpos4 : 0 ≤ (4 : ℝ) / Real.sqrt 41 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsqδ : δ ^ 2 < ((4 : ℝ) / Real.sqrt 41) ^ 2 :=
    (sq_lt_sq).2 <| by rw [abs_of_nonneg h₀, abs_of_nonneg hpos4]; exact hδ
  have hsq41 : ((4 : ℝ) / Real.sqrt 41) ^ 2 = 16 / 41 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)]
    norm_num
  have h1641 : δ ^ 2 < 16 / 41 := by rwa [hsq41] at hsqδ
  have h1 : δ ^ 2 < 1 := by
    have : (16 : ℝ) / 41 < 1 := by norm_num
    exact lt_trans h1641 this
  exact ⟨h1641, hδ1, by linarith⟩

/-- The denominator `√(1 - δ²) - δ/4` is positive for `δ < 4/√41`. -/
theorem robustDenominator_pos {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ < 4 / Real.sqrt 41) :
    0 < Real.sqrt (1 - δ ^ 2) - δ / 4 := by
  obtain ⟨h1641, -, h1δ2⟩ := delta_sq_lt_sixteen_div_fortyOne h₀ hδ
  have h1617 : (16 : ℝ) / 41 < 16 / 17 := by norm_num
  have h17 : (17 : ℝ) * δ ^ 2 < 16 := by
    have hδ17 : δ ^ 2 < 16 / 17 := lt_trans h1641 h1617
    have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 17)).1 hδ17
    linarith
  have hquad : (δ / 4) ^ 2 < 1 - δ ^ 2 := by
    have hdiv : δ ^ 2 / 16 < 1 - δ ^ 2 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 16)]
      linarith
    have hpow : (δ / 4) ^ 2 = δ ^ 2 / 16 := by rw [div_pow]; norm_num
    rwa [hpow]
  have hδ4 : 0 ≤ δ / 4 := div_nonneg h₀ (by norm_num)
  have hlt : δ / 4 < Real.sqrt (1 - δ ^ 2) := by
    rw [← Real.sqrt_sq hδ4]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hquad
  linarith

/-- `√(δ² - t²) / (1 + t) ≤ δ / √(1 - δ²)` whenever `|t| ≤ δ < 1`. -/
theorem sqrt_sub_sq_div_le {δ t : ℝ} (h₀ : 0 ≤ δ) (hδ1 : δ < 1) (ht : |t| ≤ δ) :
    Real.sqrt (δ ^ 2 - t ^ 2) / (1 + t) ≤ δ / Real.sqrt (1 - δ ^ 2) := by
  have h1t : 0 < 1 + t := by rw [abs_le] at ht; linarith
  have hδsq : δ ^ 2 < 1 := by
    have h : δ ^ 2 < 1 ^ 2 := (sq_lt_sq).2 <| by
      rw [abs_of_nonneg h₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      exact hδ1
    simpa using h
  have h1δ2 : 0 < 1 - δ ^ 2 := by linarith
  have ht2 : t ^ 2 ≤ δ ^ 2 := (sq_le_sq).2 <| by rw [abs_of_nonneg h₀]; exact ht
  have hnum : (δ ^ 2 - t ^ 2) * (1 - δ ^ 2) ≤ δ ^ 2 * (1 + t) ^ 2 := by
    have hdiff : δ ^ 2 * (1 + t) ^ 2 - (δ ^ 2 - t ^ 2) * (1 - δ ^ 2) =
        (t + δ ^ 2) ^ 2 := by ring
    linarith [sq_nonneg (t + δ ^ 2)]
  have hfrac : (δ ^ 2 - t ^ 2) / (1 + t) ^ 2 ≤ δ ^ 2 / (1 - δ ^ 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1t) h1δ2]
    simpa [mul_comm] using hnum
  have hsq : (Real.sqrt (δ ^ 2 - t ^ 2) / (1 + t)) ^ 2 ≤
      (δ / Real.sqrt (1 - δ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (sub_nonneg.2 ht2), Real.sq_sqrt (le_of_lt h1δ2)]
    exact hfrac
  have hleft : 0 ≤ Real.sqrt (δ ^ 2 - t ^ 2) / (1 + t) :=
    div_nonneg (Real.sqrt_nonneg _) h1t.le
  have hright : 0 ≤ δ / Real.sqrt (1 - δ ^ 2) := div_nonneg h₀ (Real.sqrt_nonneg _)
  have habs : |Real.sqrt (δ ^ 2 - t ^ 2) / (1 + t)| ≤ |δ / Real.sqrt (1 - δ ^ 2)| :=
    (sq_le_sq).1 hsq
  rwa [abs_of_nonneg hleft, abs_of_nonneg hright] at habs

/-- On the unit scale, `1/√(1 + t) ≤ 1/√(1 - δ)` for `t ≥ -δ`. -/
theorem inv_sqrt_one_add_le {δ t : ℝ} (hδ1 : δ < 1) (ht : -δ ≤ t) :
    1 / Real.sqrt (1 + t) ≤ 1 / Real.sqrt (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hle : 1 - δ ≤ 1 + t := by linarith
  have hsqrt := Real.sqrt_le_sqrt hle
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h1δ) hsqrt

/-- The vector supported on `S`, and zero off `S`. -/
def coordRestrict [RCLike 𝕜] [DecidableEq ι] (S : Finset ι) (v : ι → 𝕜) : ι → 𝕜 :=
  fun i ↦ if i ∈ S then v i else 0

/-- The defining formula of `coordRestrict`. -/
theorem coordRestrict_def [RCLike 𝕜] [DecidableEq ι] (S : Finset ι) (v : ι → 𝕜) :
    coordRestrict S v = fun i ↦ if i ∈ S then v i else 0 := by rfl

/-- A coordinate restriction is sparse of order the cardinality of its support. -/
theorem isSparse_coordRestrict [RCLike 𝕜] [DecidableEq ι] (S : Finset ι) (v : ι → 𝕜) :
    IsSparse S.card (coordRestrict S v) :=
  ⟨S, le_rfl, fun i hi ↦ by simp [coordRestrict_def, hi]⟩

/-- Sparsity of a smaller order implies sparsity of a larger order. -/
theorem isSparse_of_le [Zero 𝕜] {s t : ℕ} {x : ι → 𝕜} (hst : s ≤ t) (hx : IsSparse s x) :
    IsSparse t x := by
  obtain ⟨S, hS, hx0⟩ := hx
  exact ⟨S, hS.trans hst, hx0⟩

/-- Negation preserves sparsity. -/
theorem isSparse_neg [RCLike 𝕜] {s : ℕ} {x : ι → 𝕜} (hx : IsSparse s x) : IsSparse s (-x) := by
  obtain ⟨S, hS, hx0⟩ := hx
  exact ⟨S, hS, fun i hi ↦ by simp [hx0 i hi]⟩

/-- Scaling by a real number preserves sparsity. -/
theorem isSparse_real_smul [RCLike 𝕜] {s : ℕ} (c : ℝ) {x : ι → 𝕜} (hx : IsSparse s x) :
    IsSparse s (c • x) := by
  obtain ⟨S, hS, hx0⟩ := hx
  exact ⟨S, hS, fun i hi ↦ by rw [Pi.smul_apply, hx0 i hi, smul_zero]⟩

/-- Euclidean length is unchanged by global negation. -/
theorem restrictedL2_neg [RCLike 𝕜] (S : Finset ι) (v : ι → 𝕜) :
    restrictedL2 S (-v) = restrictedL2 S v := by
  simp only [restrictedL2_def, Pi.neg_apply, norm_neg]

/-- Off `S`, the restricted vector vanishes, so the full Euclidean length is the length on `S`. -/
theorem restrictedL2_coordRestrict [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (v : ι → 𝕜) :
    restrictedL2 Finset.univ (coordRestrict S v) = restrictedL2 S v := by
  rw [restrictedL2_def, restrictedL2_def]
  refine congrArg Real.sqrt ?_
  have hzero : ∀ i ∈ Finset.univ, i ∉ S → ‖coordRestrict S v i‖ ^ 2 = 0 := by
    intro i _ hi
    simp [coordRestrict_def, hi, norm_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [coordRestrict_def, hi]

/-- The same identity for the `ℓ¹` mass. -/
theorem restrictedL1_coordRestrict [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (v : ι → 𝕜) :
    restrictedL1 Finset.univ (coordRestrict S v) = restrictedL1 S v := by
  rw [restrictedL1_def, restrictedL1_def]
  have hzero : ∀ i ∈ Finset.univ, i ∉ S → ‖coordRestrict S v i‖ = 0 := by
    intro i _ hi
    simp [coordRestrict_def, hi, norm_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [coordRestrict_def, hi]

/-- A vector is the sum of its restrictions to `S` and to the complement. -/
theorem coordRestrict_add_compl [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (v : ι → 𝕜) : coordRestrict S v + coordRestrict Sᶜ v = v := by
  ext i
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
    simp only [coordRestrict, Pi.add_apply, hi, hc, ite_true, ite_false, add_zero]
  · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    simp only [coordRestrict, Pi.add_apply, hi, hc, ite_true, ite_false, zero_add]

/-- Real part of the coordinatewise Hermitian product on the measurement space. -/
def coordInner [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) : ℝ :=
  RCLike.re (∑ i, x i * star (y i))

/-- The defining formula of `coordInner`. -/
theorem coordInner_def [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) :
    coordInner x y = RCLike.re (∑ i, x i * star (y i)) := by rfl

/-- The Hermitian product of a vector with itself is its squared Euclidean length. -/
theorem coordInner_self [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) :
    coordInner x x = restrictedL2 Finset.univ x ^ 2 := by
  rw [coordInner_def, restrictedL2_sq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The real Hermitian product is additive in the second argument. -/
theorem coordInner_add_right [RCLike 𝕜] [Fintype κ] (x y z : κ → 𝕜) :
    coordInner x (y + z) = coordInner x y + coordInner x z := by
  rw [coordInner_def, coordInner_def, coordInner_def]
  have h : ∑ i, x i * star ((y + z) i) =
      ∑ i, x i * star (y i) + ∑ i, x i * star (z i) := by
    simp only [Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
  rw [h, map_add]

/-- Real scaling in the second argument factors out of the real Hermitian product. -/
theorem coordInner_real_smul_right [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) (c : ℝ) (y : κ → 𝕜) :
    coordInner x (c • y) = c * coordInner x y := by
  rw [coordInner_def, coordInner_def]
  have hsum : ∑ i, x i * star ((c • y) i) = ∑ i, (c : 𝕜) * (x i * star (y i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, star_mul, RCLike.star_def,
      RCLike.conj_ofReal, ← mul_assoc, mul_comm]
  rw [hsum, ← Finset.mul_sum, RCLike.re_ofReal_mul]

/-- Real scaling in the first argument factors out of the real Hermitian product. -/
theorem coordInner_real_smul_left [RCLike 𝕜] [Fintype κ] (c : ℝ) (x y : κ → 𝕜) :
    coordInner (c • x) y = c * coordInner x y := by
  rw [coordInner_def, coordInner_def]
  have hsum : ∑ i, (c • x) i * star (y i) = ∑ i, (c : 𝕜) * (x i * star (y i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, mul_assoc]
  rw [hsum, ← Finset.mul_sum, RCLike.re_ofReal_mul]

/-- Negating the second argument negates the real Hermitian product. -/
theorem coordInner_neg_right [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) :
    coordInner x (-y) = -coordInner x y := by
  have h : -y = (-1 : ℝ) • y := by
    ext i
    rw [Pi.neg_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_neg,
      RCLike.ofReal_one, neg_mul, one_mul]
  rw [h, coordInner_real_smul_right, neg_one_mul]

/-- The absolute value of the real Hermitian product is at most the product of Euclidean lengths. -/
theorem abs_coordInner_le [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) :
    |coordInner x y| ≤ restrictedL2 Finset.univ x * restrictedL2 Finset.univ y := by
  have hsum : |coordInner x y| ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    rw [coordInner_def]
    refine (RCLike.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, RCLike.star_def, RCLike.norm_conj]
  refine hsum.trans ?_
  calc
    ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) *
        Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = restrictedL2 Finset.univ x * restrictedL2 Finset.univ y := by
      rw [← restrictedL2_def, ← restrictedL2_def]

/-- Squared Euclidean length of a real scaling. -/
theorem restrictedL2_sq_real_smul [RCLike 𝕜] [Fintype ι] (c : ℝ) (v : ι → 𝕜) :
    restrictedL2 Finset.univ (c • v) ^ 2 = c ^ 2 * restrictedL2 Finset.univ v ^ 2 := by
  rw [restrictedL2_sq, restrictedL2_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- Disjointly supported vectors add in squared Euclidean length. -/
theorem restrictedL2_sq_add_of_disjoint [RCLike 𝕜] [Fintype ι] (u w : ι → 𝕜)
    (h : ∀ i, u i = 0 ∨ w i = 0) :
    restrictedL2 Finset.univ (u + w) ^ 2 =
      restrictedL2 Finset.univ u ^ 2 + restrictedL2 Finset.univ w ^ 2 := by
  rw [restrictedL2_sq, restrictedL2_sq, restrictedL2_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases h i with hu | hw
  · rw [Pi.add_apply, hu, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
  · rw [Pi.add_apply, hw, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Squared Euclidean length expands by the real Hermitian product. -/
theorem restrictedL2_sq_add_coordInner [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) :
    restrictedL2 Finset.univ (x + y) ^ 2 =
      restrictedL2 Finset.univ x ^ 2 + restrictedL2 Finset.univ y ^ 2 + 2 * coordInner x y := by
  rw [restrictedL2_sq, restrictedL2_sq, restrictedL2_sq, coordInner_def]
  have hpt (i : κ) : ‖(x + y) i‖ ^ 2 =
      ‖x i‖ ^ 2 + ‖y i‖ ^ 2 + 2 * RCLike.re (x i * star (y i)) := by
    rw [Pi.add_apply, ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
      ← RCLike.normSq_eq_def', RCLike.normSq_add, RCLike.star_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← map_sum]

/-- A real controlled by `δ / α` for every positive `α` is nonpositive. -/
theorem le_zero_of_forall_div {c δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ α, 0 < α → c ≤ δ / α) : c ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hα : 0 < δ / c + 1 := by linarith [div_nonneg hδ hpos.le]
  have hc : c * (δ / c) = δ := mul_div_cancel₀ δ hpos.ne'
  have hlt : δ / (δ / c + 1) < c := by
    rw [div_lt_iff₀ hα, mul_add, hc]
    linarith
  linarith [h (δ / c + 1) hα]

/-- Vanishing Euclidean length means the vector is zero. -/
theorem eq_zero_of_restrictedL2 [RCLike 𝕜] [Fintype ι] {v : ι → 𝕜}
    (h : restrictedL2 Finset.univ v = 0) : v = 0 := by
  ext i
  have hsq : ∑ j, ‖v j‖ ^ 2 = 0 := by rw [← restrictedL2_sq, h, zero_pow two_ne_zero]
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsq i (Finset.mem_univ _)
  rw [pow_two] at hi
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hi)

/-- Pointwise disjoint `s`-sparse vectors have a `2s`-sparse sum. -/
theorem isSparse_add_of_pointwise [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {s : ℕ}
    {u w : ι → 𝕜} (hu : IsSparse s u) (hw : IsSparse s w)
    (h : ∀ i, u i = 0 ∨ w i = 0) : IsSparse (2 * s) (u + w) := by
  let Su := Finset.univ.filter fun i ↦ u i ≠ 0
  let Sw := Finset.univ.filter fun i ↦ w i ≠ 0
  have hSu : Su.card ≤ s := by
    obtain ⟨S, hS, h0⟩ := hu
    refine (Finset.card_le_card ?_).trans hS
    intro i hi
    by_contra hmem
    exact (Finset.mem_filter.mp hi).2 (h0 i hmem)
  have hSw : Sw.card ≤ s := by
    obtain ⟨S, hS, h0⟩ := hw
    refine (Finset.card_le_card ?_).trans hS
    intro i hi
    by_contra hmem
    exact (Finset.mem_filter.mp hi).2 (h0 i hmem)
  have hdis : Disjoint Su Sw := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rcases h i with hu0 | hw0
    · exact (Finset.mem_filter.mp hi).2 hu0
    · exact (Finset.mem_filter.mp hj).2 hw0
  refine ⟨Su ∪ Sw, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, two_mul]
    exact Nat.add_le_add hSu hSw
  · intro i hi
    have hu0 : u i = 0 := by
      by_contra hne
      exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hw0 : w i = 0 := by
      by_contra hne
      exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    simp [Pi.add_apply, hu0, hw0]

/-- Real scalings polarize the squared Euclidean length into the real Hermitian product. -/
theorem coordInner_scale_diff [RCLike 𝕜] [Fintype κ] (x y : κ → 𝕜) (α β : ℝ) :
    restrictedL2 Finset.univ (α • x + y) ^ 2 - restrictedL2 Finset.univ (β • x - y) ^ 2 -
        (α ^ 2 - β ^ 2) * restrictedL2 Finset.univ x ^ 2 =
      2 * (α + β) * coordInner x y := by
  have hsub : β • x - y = β • x + -y := sub_eq_add_neg _ _
  rw [hsub, restrictedL2_sq_add_coordInner (α • x) y, restrictedL2_sq_add_coordInner (β • x) (-y),
    restrictedL2_sq_real_smul α x, restrictedL2_sq_real_smul β x,
    restrictedL2_neg Finset.univ y,
    coordInner_real_smul_left α x y, coordInner_neg_right (β • x) y,
    coordInner_real_smul_left β x y]
  ring

/-- A unit vector has a restricted-isometry factor `t` with `|t| ≤ δ`. -/
theorem exists_rip_ratio [RCLike 𝕜] [Fintype ι] [Fintype κ] {s : ℕ} (A : Matrix κ ι 𝕜)
    {δ : ℝ} (hA : HasRestrictedIsometry A s δ) {x : ι → 𝕜} (hx : IsSparse s x)
    (hx0 : restrictedL2 Finset.univ x ≠ 0) :
    ∃ t : ℝ, |t| ≤ δ ∧ restrictedL2 Finset.univ (A *ᵥ x) ^ 2 =
      (1 + t) * restrictedL2 Finset.univ x ^ 2 := by
  set n := restrictedL2 Finset.univ x
  set m := restrictedL2 Finset.univ (A *ᵥ x)
  have hn : 0 < n ^ 2 := by
    have hn0 : 0 < n := lt_of_le_of_ne (restrictedL2_nonneg _ _) (Ne.symm hx0)
    positivity
  have hrip := hA x hx
  refine ⟨m ^ 2 / n ^ 2 - 1, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have h1 : (1 - δ) * n ^ 2 ≤ m ^ 2 := by simpa [n, m] using hrip.1
      have hle : 1 - δ ≤ m ^ 2 / n ^ 2 := by rwa [le_div_iff₀ hn]
      linarith
    · have h2 : m ^ 2 ≤ (1 + δ) * n ^ 2 := by simpa [n, m] using hrip.2
      have hle : m ^ 2 / n ^ 2 ≤ 1 + δ := by rwa [div_le_iff₀ hn]
      linarith
  · have hnz : n ^ 2 ≠ 0 := hn.ne'
    rw [add_sub_cancel, div_mul_cancel₀ _ hnz]

/-- For real scales, disjoint unit vectors obey the restricted-isometry cross bound. -/
theorem coordInner_scale_le_of_rip [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℕ} {δ t : ℝ} (A : Matrix κ ι 𝕜) (hA : HasRestrictedIsometry A (2 * s) δ)
    (u w : ι → 𝕜) (hu : IsSparse s u) (hw : IsSparse s w)
    (hdisj : ∀ i, u i = 0 ∨ w i = 0)
    (huA : restrictedL2 Finset.univ (A *ᵥ u) ^ 2 = (1 + t) * restrictedL2 Finset.univ u ^ 2)
    (hu1 : restrictedL2 Finset.univ u = 1) (hw1 : restrictedL2 Finset.univ w = 1)
    (α β : ℝ) :
    2 * (α + β) * coordInner (A *ᵥ u) (A *ᵥ w) ≤
      α ^ 2 * (δ - t) + β ^ 2 * (δ + t) + 2 * δ := by
  have hdisα : ∀ i, (α • u) i = 0 ∨ w i = 0 := by
    intro i
    rcases hdisj i with hu0 | hw0
    · exact Or.inl <| by rw [Pi.smul_apply, hu0, smul_zero]
    · exact Or.inr hw0
  have hdisβ : ∀ i, (β • u) i = 0 ∨ (-w) i = 0 := by
    intro i
    rcases hdisj i with hu0 | hw0
    · exact Or.inl <| by rw [Pi.smul_apply, hu0, smul_zero]
    · exact Or.inr <| by simp [hw0]
  have hp : IsSparse (2 * s) (α • u + w) :=
    isSparse_add_of_pointwise (isSparse_real_smul α hu) hw hdisα
  have hq : IsSparse (2 * s) (β • u + -w) :=
    isSparse_add_of_pointwise (isSparse_real_smul β hu) (isSparse_neg hw) hdisβ
  have hu2 : restrictedL2 Finset.univ u ^ 2 = 1 := by rw [hu1, one_pow]
  have hw2 : restrictedL2 Finset.univ w ^ 2 = 1 := by rw [hw1, one_pow]
  have hnp : restrictedL2 Finset.univ (α • u + w) ^ 2 = α ^ 2 + 1 := by
    rw [restrictedL2_sq_add_of_disjoint _ _ hdisα, restrictedL2_sq_real_smul, hu2, hw2]
    ring
  have hnq : restrictedL2 Finset.univ (β • u - w) ^ 2 = β ^ 2 + 1 := by
    rw [sub_eq_add_neg, restrictedL2_sq_add_of_disjoint _ _ hdisβ, restrictedL2_sq_real_smul,
      restrictedL2_neg, hu2, hw2]
    ring
  have hAu : restrictedL2 Finset.univ (A *ᵥ u) ^ 2 = 1 + t := by rw [huA, hu2, mul_one]
  have happ : A *ᵥ (α • u + w) = α • (A *ᵥ u) + A *ᵥ w := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have happq : A *ᵥ (β • u - w) = β • (A *ᵥ u) - A *ᵥ w := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hup : restrictedL2 Finset.univ (A *ᵥ (α • u + w)) ^ 2 ≤ (1 + δ) * (α ^ 2 + 1) := by
    have hrip := (hA _ hp).2
    rw [hnp] at hrip
    simpa [sub_eq_add_neg] using hrip
  have hlow : (1 - δ) * (β ^ 2 + 1) ≤ restrictedL2 Finset.univ (A *ᵥ (β • u - w)) ^ 2 := by
    have hq' : IsSparse (2 * s) (β • u - w) := by rwa [sub_eq_add_neg]
    have hrip' := (hA _ hq').1
    rwa [hnq] at hrip'
  have hpol := coordInner_scale_diff (A *ᵥ u) (A *ᵥ w) α β
  rw [← happ, ← happq] at hpol
  have hcoef : (1 + δ) * (α ^ 2 + 1) - (1 - δ) * (β ^ 2 + 1) - (α ^ 2 - β ^ 2) * (1 + t) =
      α ^ 2 * (δ - t) + β ^ 2 * (δ + t) + 2 * δ := by ring
  have hle : restrictedL2 Finset.univ (A *ᵥ (α • u + w)) ^ 2 -
      restrictedL2 Finset.univ (A *ᵥ (β • u - w)) ^ 2 -
      (α ^ 2 - β ^ 2) * restrictedL2 Finset.univ (A *ᵥ u) ^ 2 ≤
      (1 + δ) * (α ^ 2 + 1) - (1 - δ) * (β ^ 2 + 1) - (α ^ 2 - β ^ 2) * (1 + t) := by
    rw [hAu]
    linarith [hup, hlow]
  linarith [hpol, hle, hcoef]

/-- Restricted isometry of a larger order restricts to every smaller order. -/
theorem hasRestrictedIsometry_of_le [RCLike 𝕜] [Fintype ι] [Fintype κ] {s t : ℕ}
    (hst : s ≤ t) {δ : ℝ} {A : Matrix κ ι 𝕜} (hA : HasRestrictedIsometry A t δ) :
    HasRestrictedIsometry A s δ :=
  fun x hx ↦ hA x (isSparse_of_le hst hx)

/-- The Euclidean length satisfies the triangle inequality. -/
theorem restrictedL2_add_le [RCLike 𝕜] [Fintype ι] (x y : ι → 𝕜) :
    restrictedL2 Finset.univ (x + y) ≤
      restrictedL2 Finset.univ x + restrictedL2 Finset.univ y := by
  have hle : coordInner x y ≤
      restrictedL2 Finset.univ x * restrictedL2 Finset.univ y :=
    (abs_le.mp (abs_coordInner_le x y)).2
  have hpoly : restrictedL2 Finset.univ x ^ 2 + restrictedL2 Finset.univ y ^ 2 +
      2 * (restrictedL2 Finset.univ x * restrictedL2 Finset.univ y) =
      (restrictedL2 Finset.univ x + restrictedL2 Finset.univ y) ^ 2 := by ring
  have hsq : restrictedL2 Finset.univ (x + y) ^ 2 ≤
      (restrictedL2 Finset.univ x + restrictedL2 Finset.univ y) ^ 2 := by
    rw [restrictedL2_sq_add_coordInner]
    linarith [hle, hpoly]
  exact le_of_sq_le_sq hsq (add_nonneg (restrictedL2_nonneg Finset.univ x)
    (restrictedL2_nonneg Finset.univ y))

/-- Real scaling multiplies Euclidean length by the absolute value of the scalar. -/
theorem restrictedL2_real_smul [RCLike 𝕜] [Fintype ι] (c : ℝ) (v : ι → 𝕜) :
    restrictedL2 Finset.univ (c • v) = |c| * restrictedL2 Finset.univ v := by
  have hsq : restrictedL2 Finset.univ (c • v) ^ 2 =
      (|c| * restrictedL2 Finset.univ v) ^ 2 := by
    rw [restrictedL2_sq_real_smul, mul_pow, sq_abs]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le
      (mul_nonneg (abs_nonneg _) (restrictedL2_nonneg Finset.univ v)))
    (le_of_sq_le_sq hsq.ge (restrictedL2_nonneg Finset.univ (c • v)))

/-- Euclidean length is subadditive over a finite sum of vectors. -/
theorem restrictedL2_finset_sum_le [RCLike 𝕜] [Fintype ι] {γ : Type*} (t : Finset γ)
    (f : γ → ι → 𝕜) :
    restrictedL2 Finset.univ (∑ k ∈ t, f k) ≤ ∑ k ∈ t, restrictedL2 Finset.univ (f k) := by
  induction t using Finset.cons_induction with
  | empty => simp [restrictedL2_def]
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (restrictedL2_add_le _ _).trans (add_le_add le_rfl ih)

/-- A matrix sends a list sum to the sum of the images. -/
theorem mulVec_list_sum [RCLike 𝕜] [Fintype ι] (A : Matrix κ ι 𝕜) (L : List (ι → 𝕜)) :
    A *ᵥ L.sum = (L.map (fun v ↦ A *ᵥ v)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, Matrix.mulVec_add, ih]

/-- The real Hermitian product passes inside a list sum in the second argument. -/
theorem coordInner_list_sum [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) (L : List (κ → 𝕜)) :
    coordInner x L.sum = (L.map (coordInner x)).sum := by
  induction L with
  | nil => simp [coordInner_def]
  | cons y ys ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, coordInner_add_right, ih]

/-- For every natural `m` and every positive `s`, `√m ≤ m/√s + √s/4`. -/
theorem sqrt_nat_le_div_sqrt_add {s m : ℕ} (hs : 0 < s) :
    Real.sqrt (m : ℝ) ≤ (m : ℝ) / Real.sqrt s + Real.sqrt s / 4 := by
  have hs0 : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hsqm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsqs : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hexp : (Real.sqrt (m : ℝ) - Real.sqrt s / 2) ^ 2 =
      (m : ℝ) + (s : ℝ) / 4 - Real.sqrt (m : ℝ) * Real.sqrt s := by
    rw [sub_sq, div_pow, hsqm, hsqs]
    ring
  have hmul : Real.sqrt (m : ℝ) * Real.sqrt s ≤ (m : ℝ) + (s : ℝ) / 4 := by
    linarith [sq_nonneg (Real.sqrt (m : ℝ) - Real.sqrt s / 2), hexp]
  have hquot : Real.sqrt (m : ℝ) ≤ ((m : ℝ) + (s : ℝ) / 4) / Real.sqrt s :=
    (le_div_iff₀ hs0).2 hmul
  have htail : (s : ℝ) / 4 / Real.sqrt s = Real.sqrt s / 4 := by
    rw [div_div]
    nth_rw 1 [← hsqs]
    rw [pow_two, mul_div_mul_right _ _ hs0.ne']
  exact hquot.trans_eq (by rw [add_div, htail])

/-- The real Hermitian product with the zero vector on the left vanishes. -/
theorem coordInner_zero_left [RCLike 𝕜] [Fintype κ] (y : κ → 𝕜) : coordInner 0 y = 0 := by
  simp [coordInner_def]

/-- The real Hermitian product with the zero vector on the right vanishes. -/
theorem coordInner_zero_right [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) : coordInner x 0 = 0 := by
  simp [coordInner_def]

/-- The two scales that turn the restricted-isometry cross bound into `√(δ² - t²)`. -/
theorem scale_pair_bounds {δ t : ℝ} (ht : |t| < δ) :
    let α := Real.sqrt ((δ + t) / (δ - t))
    let β := Real.sqrt ((δ - t) / (δ + t))
    α ^ 2 * (δ - t) + β ^ 2 * (δ + t) + 2 * δ = 4 * δ ∧
      (α + β) * Real.sqrt (δ ^ 2 - t ^ 2) = 2 * δ := by
  intro α β
  have hsub : 0 ≤ δ - t := by rw [abs_lt] at ht; linarith
  have hadd : 0 ≤ δ + t := by rw [abs_lt] at ht; linarith
  have hsub0 : δ - t ≠ 0 := by rw [abs_lt] at ht; linarith
  have hadd0 : δ + t ≠ 0 := by rw [abs_lt] at ht; linarith
  have hα2 : α ^ 2 = (δ + t) / (δ - t) := Real.sq_sqrt (div_nonneg hadd hsub)
  have hβ2 : β ^ 2 = (δ - t) / (δ + t) := Real.sq_sqrt (div_nonneg hsub hadd)
  refine ⟨?_, ?_⟩
  · rw [hα2, hβ2]
    field_simp [hsub0, hadd0]
    ring
  · have hdiff : δ ^ 2 - t ^ 2 = (δ - t) * (δ + t) := by ring
    have hαs : α * Real.sqrt (δ - t) = Real.sqrt (δ + t) := by
      rw [← Real.sqrt_mul (div_nonneg hadd hsub), div_mul_cancel₀ _ hsub0]
    have hβs : β * Real.sqrt (δ + t) = Real.sqrt (δ - t) := by
      rw [← Real.sqrt_mul (div_nonneg hsub hadd), div_mul_cancel₀ _ hadd0]
    calc
      (α + β) * Real.sqrt (δ ^ 2 - t ^ 2) =
          (α + β) * (Real.sqrt (δ - t) * Real.sqrt (δ + t)) := by
        rw [hdiff, Real.sqrt_mul hsub]
      _ = α * Real.sqrt (δ - t) * Real.sqrt (δ + t) +
          β * Real.sqrt (δ + t) * Real.sqrt (δ - t) := by ring
      _ = Real.sqrt (δ + t) * Real.sqrt (δ + t) +
          Real.sqrt (δ - t) * Real.sqrt (δ - t) := by rw [hαs, hβs]
      _ = (δ + t) + (δ - t) := by
        conv_rhs => rw [← Real.mul_self_sqrt hadd, ← Real.mul_self_sqrt hsub]
      _ = 2 * δ := by ring

/-- Disjoint unit vectors have real Hermitian product at most `√(δ² - t²)`. -/
theorem coordInner_le_sqrt_sub_sq_unit [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℕ} {δ t : ℝ} (h₀ : 0 ≤ δ) (A : Matrix κ ι 𝕜)
    (hA : HasRestrictedIsometry A (2 * s) δ) (u w : ι → 𝕜) (hu : IsSparse s u)
    (hw : IsSparse s w) (hdisj : ∀ i, u i = 0 ∨ w i = 0)
    (huA : restrictedL2 Finset.univ (A *ᵥ u) ^ 2 = (1 + t) * restrictedL2 Finset.univ u ^ 2)
    (hu1 : restrictedL2 Finset.univ u = 1) (hw1 : restrictedL2 Finset.univ w = 1)
    (ht : |t| ≤ δ) :
    coordInner (A *ᵥ u) (A *ᵥ w) ≤ Real.sqrt (δ ^ 2 - t ^ 2) := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · set α := Real.sqrt ((δ + t) / (δ - t))
    set β := Real.sqrt ((δ - t) / (δ + t))
    obtain ⟨hnum, hprod⟩ := scale_pair_bounds hlt
    have hsc := coordInner_scale_le_of_rip A hA u w hu hw hdisj huA hu1 hw1 α β
    rw [hnum] at hsc
    have hαβ : 0 < α + β := by
      have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg t) hlt
      have hpos : 0 < Real.sqrt (δ ^ 2 - t ^ 2) := by
        refine Real.sqrt_pos.2 ?_
        have ht2 : t ^ 2 < δ ^ 2 := (sq_lt_sq).2 <| by
          rw [abs_of_nonneg h₀]
          exact hlt
        linarith
      have hmul : 0 < (α + β) * Real.sqrt (δ ^ 2 - t ^ 2) := by rw [hprod]; positivity
      exact pos_of_mul_pos_left hmul (Real.sqrt_nonneg _)
    have hmul : coordInner (A *ᵥ u) (A *ᵥ w) * (2 * (α + β)) ≤ 4 * δ := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using hsc
    have hdiv : coordInner (A *ᵥ u) (A *ᵥ w) ≤ 4 * δ / (2 * (α + β)) :=
      (le_div_iff₀ (mul_pos two_pos hαβ)).2 hmul
    calc
      coordInner (A *ᵥ u) (A *ᵥ w) ≤ 4 * δ / (2 * (α + β)) := hdiv
      _ = 2 * δ / (α + β) := by field_simp [hαβ.ne']; ring
      _ = Real.sqrt (δ ^ 2 - t ^ 2) := by
        rw [div_eq_iff hαβ.ne', mul_comm (Real.sqrt (δ ^ 2 - t ^ 2)) (α + β)]
        exact hprod.symm
  · have hzero : Real.sqrt (δ ^ 2 - t ^ 2) = 0 := by
      have hsq : δ ^ 2 - t ^ 2 = 0 := by rw [← heq, sq_abs]; ring
      rw [hsq, Real.sqrt_zero]
    rw [hzero]
    obtain htδ | htδ := eq_or_eq_neg_of_abs_eq heq
    · apply le_zero_of_forall_div h₀
      intro α hα
      have hrhs : α ^ 2 * (δ - t) + (0 : ℝ) ^ 2 * (δ + t) + 2 * δ = 2 * δ := by
        rw [htδ]; ring
      have hsc := (coordInner_scale_le_of_rip A hA u w hu hw hdisj huA hu1 hw1 α 0).trans_eq hrhs
      have hmul : coordInner (A *ᵥ u) (A *ᵥ w) * (2 * α) ≤ 2 * δ := by
        simpa [mul_comm, mul_assoc] using hsc
      calc
        coordInner (A *ᵥ u) (A *ᵥ w) ≤ 2 * δ / (2 * α) :=
          (le_div_iff₀ (mul_pos two_pos hα)).2 hmul
        _ = δ / α := by ring
    · apply le_zero_of_forall_div h₀
      intro β hβ
      have hrhs : (0 : ℝ) ^ 2 * (δ - t) + β ^ 2 * (δ + t) + 2 * δ = 2 * δ := by
        rw [htδ]; ring
      have hsc := (coordInner_scale_le_of_rip A hA u w hu hw hdisj huA hu1 hw1 0 β).trans_eq hrhs
      have hmul : coordInner (A *ᵥ u) (A *ᵥ w) * (2 * β) ≤ 2 * δ := by
        simpa [mul_comm, mul_assoc] using hsc
      calc
        coordInner (A *ᵥ u) (A *ᵥ w) ≤ 2 * δ / (2 * β) :=
          (le_div_iff₀ (mul_pos two_pos hβ)).2 hmul
        _ = δ / β := by ring

/-- The same bound for the absolute value, by applying the estimate to `-w`. -/
theorem abs_coordInner_le_sqrt_sub_sq_unit [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℕ} {δ t : ℝ} (h₀ : 0 ≤ δ) (A : Matrix κ ι 𝕜)
    (hA : HasRestrictedIsometry A (2 * s) δ) (u w : ι → 𝕜) (hu : IsSparse s u)
    (hw : IsSparse s w) (hdisj : ∀ i, u i = 0 ∨ w i = 0)
    (huA : restrictedL2 Finset.univ (A *ᵥ u) ^ 2 = (1 + t) * restrictedL2 Finset.univ u ^ 2)
    (hu1 : restrictedL2 Finset.univ u = 1) (hw1 : restrictedL2 Finset.univ w = 1)
    (ht : |t| ≤ δ) :
    |coordInner (A *ᵥ u) (A *ᵥ w)| ≤ Real.sqrt (δ ^ 2 - t ^ 2) := by
  have hup := coordInner_le_sqrt_sub_sq_unit h₀ A hA u w hu hw hdisj huA hu1 hw1 ht
  have hdisNeg : ∀ i, u i = 0 ∨ (-w) i = 0 := by
    intro i
    rcases hdisj i with hu0 | hw0
    · exact Or.inl hu0
    · exact Or.inr (by simp [hw0])
  have hlow0 := coordInner_le_sqrt_sub_sq_unit h₀ A hA u (-w) hu (isSparse_neg hw) hdisNeg huA
    hu1 (by rw [restrictedL2_neg]; exact hw1) ht
  rw [Matrix.mulVec_neg, coordInner_neg_right] at hlow0
  have hlow : -Real.sqrt (δ ^ 2 - t ^ 2) ≤ coordInner (A *ᵥ u) (A *ᵥ w) := by
    simpa using neg_le_neg hlow0
  exact abs_le.mpr ⟨hlow, hup⟩

/-- Homogeneous form of the restricted-isometry cross bound. -/
theorem abs_coordInner_le_rip_cross [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℕ} {δ t : ℝ} (h₀ : 0 ≤ δ) (A : Matrix κ ι 𝕜)
    (hA : HasRestrictedIsometry A (2 * s) δ) (u w : ι → 𝕜) (hu : IsSparse s u)
    (hw : IsSparse s w) (hdisj : ∀ i, u i = 0 ∨ w i = 0)
    (huA : restrictedL2 Finset.univ (A *ᵥ u) ^ 2 = (1 + t) * restrictedL2 Finset.univ u ^ 2)
    (ht : |t| ≤ δ) :
    |coordInner (A *ᵥ u) (A *ᵥ w)| ≤ Real.sqrt (δ ^ 2 - t ^ 2) *
      restrictedL2 Finset.univ u * restrictedL2 Finset.univ w := by
  by_cases hu0 : restrictedL2 Finset.univ u = 0
  · have huv : u = 0 := eq_zero_of_restrictedL2 hu0
    rw [hu0, huv, Matrix.mulVec_zero, coordInner_zero_left, abs_zero, mul_zero, zero_mul]
  · by_cases hw0 : restrictedL2 Finset.univ w = 0
    · have hwv : w = 0 := eq_zero_of_restrictedL2 hw0
      rw [hw0, hwv, Matrix.mulVec_zero, coordInner_zero_right, abs_zero, mul_zero]
    · set Nu := restrictedL2 Finset.univ u
      set Nw := restrictedL2 Finset.univ w
      have hNu : 0 < Nu := lt_of_le_of_ne (restrictedL2_nonneg Finset.univ u) (Ne.symm hu0)
      have hNw : 0 < Nw := lt_of_le_of_ne (restrictedL2_nonneg Finset.univ w) (Ne.symm hw0)
      set u' := Nu⁻¹ • u
      set w' := Nw⁻¹ • w
      have hu' : restrictedL2 Finset.univ u' = 1 := by
        rw [restrictedL2_real_smul, abs_of_pos (inv_pos.2 hNu), inv_mul_cancel₀ hNu.ne']
      have hw' : restrictedL2 Finset.univ w' = 1 := by
        rw [restrictedL2_real_smul, abs_of_pos (inv_pos.2 hNw), inv_mul_cancel₀ hNw.ne']
      have huA' : restrictedL2 Finset.univ (A *ᵥ u') ^ 2 =
          (1 + t) * restrictedL2 Finset.univ u' ^ 2 := by
        rw [show A *ᵥ u' = Nu⁻¹ • (A *ᵥ u) from Matrix.mulVec_smul A _ _,
          restrictedL2_sq_real_smul, restrictedL2_sq_real_smul, huA]
        ring
      have hdis' : ∀ i, u' i = 0 ∨ w' i = 0 := by
        intro i
        rcases hdisj i with hui | hwi
        · exact Or.inl <| by simp [u', hui]
        · exact Or.inr <| by simp [w', hwi]
      have hunit := abs_coordInner_le_sqrt_sub_sq_unit h₀ A hA u' w'
        (isSparse_real_smul _ hu) (isSparse_real_smul _ hw) hdis' huA' hu' hw' ht
      have hu_smul : u = Nu • u' := by
        ext i
        simp [u', smul_smul, mul_inv_cancel₀ hNu.ne']
      have hw_smul : w = Nw • w' := by
        ext i
        simp [w', smul_smul, mul_inv_cancel₀ hNw.ne']
      rw [show A *ᵥ u = Nu • (A *ᵥ u') by rw [hu_smul, Matrix.mulVec_smul],
        show A *ᵥ w = Nw • (A *ᵥ w') by rw [hw_smul, Matrix.mulVec_smul],
        coordInner_real_smul_left, coordInner_real_smul_right, abs_mul, abs_mul,
        abs_of_pos hNu, abs_of_pos hNw, mul_assoc]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hunit (mul_nonneg hNu.le hNw.le)

/-- The Euclidean length of a sum is at most the sum of the Euclidean lengths. -/
theorem sqrt_sum_sq_add_le {n : ℕ} (x y : Fin n → ℝ) :
    Real.sqrt (∑ i, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, y i ^ 2) := by
  simpa [restrictedL2_def, Pi.add_apply, Real.norm_eq_abs, sq_abs] using
    restrictedL2_add_le x y

/-- A constant sequence of length `s` has Euclidean length `√s` times the constant. -/
theorem sqrt_sum_sq_const {s : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (∑ _ : Fin s, c ^ 2) = Real.sqrt (s : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, mul_comm]

/-- Telescoping differences along an integer interval. -/
theorem sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f k - f (k + 1)) = f m - f n := by
  induction n generalizing m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    simp
  | succ n ih =>
    by_cases hm : m = n + 1
    · simp [hm]
    · have hmn' : m ≤ n := by omega
      rw [Finset.sum_Ico_succ_top hmn', ih hmn']
      ring

/-- The initial segment `{i : Fin s | i.val ≤ k}` has `k + 1` elements. -/
theorem card_fin_val_le {s k : ℕ} (hk : k < s) :
    (Finset.univ.filter (fun i : Fin s => i.val ≤ k)).card = k + 1 := by
  let f : Fin (k + 1) → Fin s := fun i ↦ ⟨i.val, by omega⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    apply Fin.ext
    simpa [f] using congrArg Fin.val hij
  let e : Fin (k + 1) ↪ Fin s := ⟨f, hinj⟩
  have hEq : Finset.univ.map e =
      Finset.univ.filter (fun i : Fin s => i.val ≤ k) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hj : j.val ≤ k := by
        have := j.isLt
        omega
      simpa [e, f] using hj
    · intro hi
      have hik : i.val ≤ k := (Finset.mem_filter.1 hi).2
      refine Finset.mem_map.2 ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      rfl
  rw [← hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A nonnegative nonincreasing sequence of length `s`, ending at zero and starting at one,
obeys the normalized square-root lifting bound. -/
theorem unit_noninc_sqrt_le {s : ℕ} (hs : 2 ≤ s) (c : Fin s → ℝ)
    (hmono : ∀ i j : Fin s, i.val ≤ j.val → c j ≤ c i) (hnn : ∀ i, 0 ≤ c i)
    (h0 : c ⟨0, by omega⟩ = 1) (hlast : c ⟨s - 1, by omega⟩ = 0) :
    Real.sqrt (∑ i, c i ^ 2) ≤ (∑ i, c i) / Real.sqrt s + Real.sqrt s / 4 := by
  let f : ℕ → ℝ := fun k ↦ if h : k < s then c ⟨k, h⟩ else 0
  let w : ℕ → ℝ := fun k ↦ f k - f (k + 1)
  let e : ℕ → Fin s → ℝ := fun k i ↦ if i.val ≤ k then 1 else 0
  have hf (k : ℕ) (hk : k < s) : f k = c ⟨k, hk⟩ := by simp [f, hk]
  have hsumw : ∑ k ∈ Finset.range (s - 1), w k = 1 := by
    have htele := Finset.sum_range_sub' f (s - 1)
    rw [hf 0 (by omega), hf (s - 1) (by omega), h0, hlast] at htele
    simpa [w] using htele
  have hw_nn {k : ℕ} (hk : k < s - 1) : 0 ≤ w k := by
    rw [show w k = c ⟨k, by omega⟩ - c ⟨k + 1, by omega⟩ by
      simp [w, hf k (by omega), hf (k + 1) (by omega)]]
    exact sub_nonneg.2 (hmono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp))
  have hrep (i : Fin s) : c i = ∑ k ∈ Finset.range (s - 1), w k * e k i := by
    by_cases hi : s - 1 ≤ i.val
    · have hi' : i.val = s - 1 := by have := i.isLt; omega
      have hci : c i = 0 := by
        have hiEq : i = ⟨s - 1, by omega⟩ := by ext; exact hi'
        simpa [hiEq] using hlast
      rw [hci]
      exact (Finset.sum_eq_zero fun k hk ↦ by
        have hk' : k < s - 1 := Finset.mem_range.1 hk
        have hnot : ¬ i.val ≤ k := by omega
        simp [e, hnot]).symm
    · have hi' : i.val < s - 1 := by omega
      have hfilter : (Finset.range (s - 1)).filter (fun k ↦ i.val ≤ k) =
          Finset.Ico i.val (s - 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      have htele := sum_Ico_sub_succ f (m := i.val) (n := s - 1) (by omega)
      rw [hf i.val i.isLt, hf (s - 1) (by omega), hlast, sub_zero] at htele
      have hsum : ∑ k ∈ Finset.range (s - 1), (if i.val ≤ k then w k else 0) =
          ∑ k ∈ Finset.Ico i.val (s - 1), w k := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter]
      have hmul : ∑ k ∈ Finset.range (s - 1), w k * e k i =
          ∑ k ∈ Finset.range (s - 1), (if i.val ≤ k then w k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hik : i.val ≤ k
        · simp [e, hik]
        · simp [e, hik]
      rw [hmul, hsum]
      exact htele.symm
  let v : ℕ → Fin s → ℝ := fun k i ↦ w k * e k i
  have hv (k) : v k = w k • e k := by
    ext i
    simp [v, Pi.smul_apply, mul_comm]
  have hcEq : (∑ k ∈ Finset.range (s - 1), v k) = c := by
    ext i
    rw [Finset.sum_apply, hrep i]
  have htri := restrictedL2_finset_sum_le (Finset.range (s - 1)) v
  have hcL : restrictedL2 Finset.univ c = Real.sqrt (∑ i, c i ^ 2) := by
    rw [restrictedL2_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_of_nonneg (hnn i)]
  have hstep (k) (hk : k ∈ Finset.range (s - 1)) :
      restrictedL2 Finset.univ (v k) = w k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    have hklt : k < s := by have := Finset.mem_range.1 hk; omega
    rw [hv, restrictedL2_real_smul, abs_of_nonneg (hw_nn (Finset.mem_range.1 hk)),
      restrictedL2_def]
    congr 1
    have hterm : ∀ i, ‖e k i‖ ^ 2 = if i.val ≤ k then (1 : ℝ) else 0 := by
      intro i
      by_cases hik : i.val ≤ k
      · simp [e, hik]
      · simp [e, hik]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, card_fin_val_le hklt, nsmul_eq_mul, mul_one]
  have hsumL : ∑ k ∈ Finset.range (s - 1), restrictedL2 Finset.univ (v k) =
      ∑ k ∈ Finset.range (s - 1), w k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ hstep k hk
  have hcoord : ∑ i, c i =
      ∑ k ∈ Finset.range (s - 1), w k * ((k + 1 : ℕ) : ℝ) := by
    calc
      ∑ i, c i = ∑ i, ∑ k ∈ Finset.range (s - 1), w k * e k i := by
        refine Finset.sum_congr rfl fun i _ ↦ hrep i
      _ = ∑ k ∈ Finset.range (s - 1), ∑ i, w k * e k i := Finset.sum_comm
      _ = ∑ k ∈ Finset.range (s - 1), w k * ∑ i, e k i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (s - 1), w k * ((k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < s := by have := Finset.mem_range.1 hk; omega
        have hE : ∑ i, e k i =
            ∑ i : Fin s, if i.val ≤ k then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp [e]
        rw [hE, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          card_fin_val_le hklt, nsmul_eq_mul, mul_one]
  have hpt : ∑ k ∈ Finset.range (s - 1), w k * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
      (∑ i, c i) / Real.sqrt s + Real.sqrt s / 4 := by
    have hs0 : 0 < s := by omega
    have hle : ∑ k ∈ Finset.range (s - 1), w k * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (s - 1),
          w k * (((k + 1 : ℕ) : ℝ) / Real.sqrt s + Real.sqrt s / 4) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (sqrt_nat_le_div_sqrt_add (s := s) (m := k + 1) hs0)
        (hw_nn (Finset.mem_range.1 hk))
    refine hle.trans ?_
    have hterm : ∀ k, w k * (((k + 1 : ℕ) : ℝ) / Real.sqrt s + Real.sqrt s / 4) =
        w k * ((k + 1 : ℕ) : ℝ) / Real.sqrt s + Real.sqrt s / 4 * w k :=
      fun k ↦ by ring
    have hsplit : ∑ k ∈ Finset.range (s - 1),
        w k * (((k + 1 : ℕ) : ℝ) / Real.sqrt s + Real.sqrt s / 4) =
        (∑ k ∈ Finset.range (s - 1), w k * ((k + 1 : ℕ) : ℝ)) / Real.sqrt s +
          Real.sqrt s / 4 * ∑ k ∈ Finset.range (s - 1), w k := by
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.mul_sum]
    rw [hsplit, ← hcoord, hsumw, mul_one]
  have hL : Real.sqrt (∑ i, c i ^ 2) ≤
      ∑ k ∈ Finset.range (s - 1), w k * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [← hcL, ← hcEq, ← hsumL]
    exact htri
  exact hL.trans hpt

/-- Square-root lifting: a nonnegative nonincreasing sequence satisfies
`√(∑ a²) ≤ (∑ a)/√s + √s/4 · (a₁ - aₛ)`. -/
theorem sqrt_sum_sq_le_div_sqrt_add {s : ℕ} (hs : 0 < s) (a : Fin s → ℝ)
    (hmono : ∀ i j : Fin s, i.val ≤ j.val → a j ≤ a i) (hnn : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ (∑ i, a i) / Real.sqrt s +
      Real.sqrt s / 4 * (a ⟨0, by omega⟩ - a ⟨s - 1, by omega⟩) := by
  let z : Fin s := ⟨0, by omega⟩
  let last : Fin s := ⟨s - 1, by omega⟩
  let b : Fin s → ℝ := fun i ↦ a i - a last
  let cnst : Fin s → ℝ := fun _ ↦ a last
  have hlastLe (i : Fin s) : i.val ≤ last.val := by
    have hi := i.isLt
    simp only [last]
    omega
  have hbnn : ∀ i, 0 ≤ b i := fun i ↦ sub_nonneg.2 (hmono i last (hlastLe i))
  have hmono_b : ∀ i j : Fin s, i.val ≤ j.val → b j ≤ b i := fun i j hij ↦ by
    simp only [b]
    linarith [hmono i j hij]
  have hblast : b last = 0 := by
    change a last - a last = 0
    ring
  have hadd : ∀ i, a i = b i + cnst i := fun i ↦ by simp [b, cnst]
  have htri := sqrt_sum_sq_add_le b cnst
  have hconst := sqrt_sum_sq_const (s := s) (a last) (hnn last)
  have hsum : ∑ i, a i = ∑ i, b i + (s : ℝ) * a last := by
    simp_rw [hadd]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hsq : ∑ i, a i ^ 2 = ∑ i, (b i + cnst i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hadd]
  have hmain : Real.sqrt (∑ i, b i ^ 2) ≤
      (∑ i, b i) / Real.sqrt s + Real.sqrt s / 4 * b z := by
    by_cases hb0 : b z = 0
    · have hz : ∀ i, b i = 0 := fun i ↦
        le_antisymm (by simpa [hb0] using hmono_b z i (Nat.zero_le _)) (hbnn i)
      have hbzero : b = 0 := by ext i; exact hz i
      simp [hbzero, Real.sqrt_zero]
    · have hbpos : 0 < b z := lt_of_le_of_ne (hbnn z) (Ne.symm hb0)
      let c : Fin s → ℝ := fun i ↦ b i / b z
      have hc0 : c z = 1 := by simp [c, div_self hbpos.ne']
      have hclast : c last = 0 := by simp [c, hblast]
      have hcnn : ∀ i, 0 ≤ c i := fun i ↦ div_nonneg (hbnn i) hbpos.le
      have hcmono : ∀ i j : Fin s, i.val ≤ j.val → c j ≤ c i := fun i j hij ↦ by
        simp only [c]
        exact div_le_div_of_nonneg_right (hmono_b i j hij) hbpos.le
      have hs2 : 2 ≤ s := by
        by_contra hlt
        have hs1 : s = 1 := by omega
        have hlast0 : last = z := by
          ext
          simp [last, z, hs1]
        exact hb0 (by simpa [hlast0] using hblast)
      have hunit := unit_noninc_sqrt_le hs2 c hcmono hcnn hc0 hclast
      have hcsum : ∑ i, c i = (∑ i, b i) / b z := by
        simp_rw [c, ← Finset.sum_div]
      have hcsq : ∑ i, c i ^ 2 = (∑ i, b i ^ 2) / b z ^ 2 := by
        simp_rw [c, div_pow]
        rw [← Finset.sum_div]
      have hscale : Real.sqrt (∑ i, b i ^ 2) =
          b z * Real.sqrt (∑ i, c i ^ 2) := by
        rw [hcsq, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sqrt_sq hbpos.le, mul_div_cancel₀ _ hbpos.ne']
      have hmul := mul_le_mul_of_nonneg_left hunit hbpos.le
      rw [← hscale, hcsum] at hmul
      have hclear : b z * ((∑ i, b i) / b z / Real.sqrt s + Real.sqrt s / 4) =
          (∑ i, b i) / Real.sqrt s + Real.sqrt s / 4 * b z := by
        field_simp [hbpos.ne']
      rwa [hclear] at hmul
  have hs0 : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hdiv : (s : ℝ) * a last / Real.sqrt s = Real.sqrt s * a last := by
    rw [div_eq_iff hs0.ne']
    conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg s), pow_two]
    ring
  have hz : b z = a z - a last := by simp [b]
  have hfin : (∑ i, b i) / Real.sqrt s + Real.sqrt s / 4 * b z + Real.sqrt s * a last =
      (∑ i, a i) / Real.sqrt s + Real.sqrt s / 4 * (a z - a last) := by
    rw [hsum, hz, ← hdiv, add_div]
    ring
  calc
    Real.sqrt (∑ i, a i ^ 2) = Real.sqrt (∑ i, (b i + cnst i) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ i, b i ^ 2) + Real.sqrt (∑ i, cnst i ^ 2) := htri
    _ = Real.sqrt (∑ i, b i ^ 2) + Real.sqrt s * a last := by
      rw [show ∑ i, cnst i ^ 2 = ∑ _ : Fin s, (a last) ^ 2 by rfl, hconst]
    _ ≤ (∑ i, b i) / Real.sqrt s + Real.sqrt s / 4 * b z + Real.sqrt s * a last :=
      add_le_add hmain le_rfl
    _ = (∑ i, a i) / Real.sqrt s + Real.sqrt s / 4 * (a z - a last) := hfin


/-- **Gap 13.14.** Restricted isometry below the $4/\sqrt{41}$ threshold implies the
robust null space property. At `s = 0` only `S = ∅` occurs and the conclusion is trivial. -/
theorem hasRobustNullSpaceProperty_of_restrictedIsometry [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {s : ℕ} (A : Matrix κ ι 𝕜)
    {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ < 4 / Real.sqrt 41)
    (hA : HasRestrictedIsometry A (2 * s) δ) :
    let d := Real.sqrt (1 - δ ^ 2) - δ / 4
    HasRobustNullSpaceProperty A s (δ / d) (Real.sqrt (1 + δ) / d) := by
  sorry

/-- **Gap 13.15.** Independent Gaussian measurements satisfy restricted isometry
with the specified failure probability and sample dimension. -/
theorem gaussianMatrixLaw_not_restrictedIsometry_le {m n s : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hsn : s ≤ n) {η ε : ℝ}
    (hη : 0 < η) (hη' : η < 1) (hε : 0 < ε) (hε' : ε < 1)
    (hsize : 2 / η ^ 2 * (s * Real.log (Real.exp 1 * n / s) + Real.log (2 / ε)) ≤ m) :
    let γ := (Real.sqrt (2 * Real.log (Real.exp 1 * n / s)))⁻¹
    let δ := 2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2
    gaussianMatrixLaw m n (1 / (m : ℝ≥0))
      {G | ¬HasRestrictedIsometry (Matrix.of G) s δ} ≤ ENNReal.ofReal ε := by
  sorry

end NASC
