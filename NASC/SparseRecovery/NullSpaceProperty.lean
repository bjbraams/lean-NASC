/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Support.GaussianMatrix

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort

/-!
# Null-space properties and sparse recovery

Basis pursuit uniqueness and recovery bounds under the robust null-space property.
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

end NASC
