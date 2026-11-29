module

public import Mathlib.Data.EReal.Inv

import Mathlib.Data.Int.Log
import Mathlib.Order.Int.LeastGreatest

/-!
# Floating-point formats and correct rounding

Finite radix formats with gradual underflow, their numbers, spacing and range, correct
rounding in the four directions, the relative error of correct rounding, exact subnormal
addition, and the error-free transformations. The relative error proof uses Mathlib’s integer
logarithm and the floor function to locate the bracketing numbers.

## Notation

* `β = F.radix`, `p = F.precision`; a number is `F.value m e = m * β ^ (e - p + 1)` with
  `|m| < β ^ p` and `emin ≤ e ≤ emax`.
* `u = F.unitRoundoff mode` is `β ^ (1 - p) / 2` for rounding to nearest and `β ^ (1 - p)` for
  a directed rounding.

## Main definitions

* `NASC.FloatingPointFormat`, `FloatingPointFormat.numbers`, `FloatingPointFormat.spacing`,
  `FloatingPointFormat.minNormal`, `FloatingPointFormat.maxFinite`.
* `FloatingPointFormat.RoundingMode`, `FloatingPointFormat.IsRounding`,
  `FloatingPointFormat.unitRoundoff`, `FloatingPointFormat.Nearest`.
* `FloatingPointFormat.fastTwoSum`, `FloatingPointFormat.twoSum`,
  `FloatingPointFormat.twoMultFMA`.

## Main results

* `FloatingPointFormat.isLeast_spacing`, `FloatingPointFormat.isLeast_minNormal`,
  `FloatingPointFormat.isGreatest_maxFinite`,
  `FloatingPointFormat.numbers_subset_range_mul_spacing`,
  `FloatingPointFormat.neg_mem_numbers_iff`: the extrema, lattice and symmetry of the format.
* `FloatingPointFormat.exists_minimal_exponent`: the representation with least exponent is
  normalized or subnormal.
* `FloatingPointFormat.IsRounding.monotone`, `FloatingPointFormat.IsRounding.apply_coe_of_mem`:
  correct rounding is monotone and fixes numbers.
* `FloatingPointFormat.IsRounding.exists_eq_mul_one_add`: the relative error of correct
  rounding on the normal range, in both the multiplicative and the divisive form.
* `FloatingPointFormat.add_mem_numbers_of_abs_lt`: addition below the normal range is exact.
* `FloatingPointFormat.fastTwoSum_add`, `FloatingPointFormat.twoSum_add`,
  `FloatingPointFormat.twoMultFMA_add`: the error-free transformations.
-/

public section

noncomputable section

namespace NASC
/-- A finite-radix floating-point format with gradual underflow. -/
structure FloatingPointFormat where
  /-- Radix. -/
  radix : ℕ
  /-- Number of radix digits in the significand. -/
  precision : ℕ
  /-- Smallest exponent. -/
  emin : ℤ
  /-- Largest exponent. -/
  emax : ℤ
  /-- The radix is at least two. -/
  two_le_radix : 2 ≤ radix
  /-- The precision is at least two. -/
  two_le_precision : 2 ≤ precision
  /-- The exponent window is nonempty. -/
  emin_le_emax : emin ≤ emax

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- The real value of an integral significand at a specified exponent. -/
def value (m e : ℤ) : ℝ := (m : ℝ) * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1)

/-- The value of a significand and exponent is `m * β ^ (e - p + 1)`. -/
theorem value_def (m e : ℤ) :
    F.value m e = (m : ℝ) * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := (rfl)

/-- An admissible significand and exponent in the format. -/
def Valid (m e : ℤ) : Prop :=
  |m| < (F.radix : ℤ) ^ F.precision ∧ F.emin ≤ e ∧ e ≤ F.emax

/-- A significand and exponent are admissible when `|m| < β ^ p` and `emin ≤ e ≤ emax`. -/
theorem valid_iff {m e : ℤ} :
    F.Valid m e ↔ |m| < (F.radix : ℤ) ^ F.precision ∧ F.emin ≤ e ∧ e ≤ F.emax := Iff.rfl

/-- The real numbers representable in the format. -/
def numbers : Set ℝ := {x | ∃ m e : ℤ, F.Valid m e ∧ F.value m e = x}

/-- A representable number has a valid significand and exponent. -/
theorem mem_numbers_iff {x : ℝ} :
    x ∈ F.numbers ↔ ∃ m e : ℤ, F.Valid m e ∧ F.value m e = x := Iff.rfl

/-- The spacing at the bottom of the exponent range. -/
def spacing : ℝ := (F.radix : ℝ) ^ (F.emin - (F.precision : ℤ) + 1)

/-- The bottom spacing is `β ^ (emin - p + 1)`. -/
theorem spacing_def : F.spacing = (F.radix : ℝ) ^ (F.emin - (F.precision : ℤ) + 1) := (rfl)

/-- The smallest positive normal number. -/
def minNormal : ℝ := (F.radix : ℝ) ^ F.emin

/-- The smallest positive normal number is `β ^ emin`. -/
theorem minNormal_def : F.minNormal = (F.radix : ℝ) ^ F.emin := (rfl)

/-- The largest representable number. -/
def maxFinite : ℝ := F.value ((F.radix : ℤ) ^ F.precision - 1) F.emax

/-- The largest representable number has the largest significand at the top exponent. -/
theorem maxFinite_def : F.maxFinite = F.value ((F.radix : ℤ) ^ F.precision - 1) F.emax := (rfl)

/-- The normal real input range, including both signs. -/
def normalRange : Set ℝ := {x | F.minNormal ≤ |x| ∧ |x| ≤ F.maxFinite}

/-- Membership of the normal range is the pair of magnitude bounds. -/
theorem mem_normalRange_iff {x : ℝ} :
    x ∈ F.normalRange ↔ F.minNormal ≤ |x| ∧ |x| ≤ F.maxFinite := Iff.rfl

/-- The radix, as a real number, exceeds one. -/
theorem one_lt_radix : (1 : ℝ) < F.radix := by
  exact_mod_cast (Nat.one_lt_two.trans_le F.two_le_radix)

/-- The bottom spacing is positive. -/
theorem spacing_pos : 0 < F.spacing := zpow_pos (zero_lt_one.trans F.one_lt_radix) _

/-- At any lower exponent the same value is obtained by multiplying the significand
by the corresponding power of the radix. -/
theorem value_eq_value_of_le {m e f : ℤ} (h : f ≤ e) :
    F.value m e = F.value (m * (F.radix : ℤ) ^ (e - f).toNat) f := by
  have hr : (F.radix : ℝ) ≠ 0 := (zero_lt_one.trans F.one_lt_radix).ne'
  rw [value_def, value_def, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), mul_assoc, ← zpow_add₀ hr]
  congr 2
  omega

/-- A number at an exponent `e ≥ emin` is an integral multiple of the bottom spacing. -/
theorem value_eq_mul_spacing {m e : ℤ} (he : F.emin ≤ e) :
    F.value m e = ((m * (F.radix : ℤ) ^ (e - F.emin).toNat : ℤ) : ℝ) * F.spacing := by
  rw [F.value_eq_value_of_le he, value_def, spacing_def]

/-- **Gap 1.1.** Every number is an integral multiple of the bottom spacing. -/
theorem numbers_subset_range_mul_spacing :
    F.numbers ⊆ Set.range (fun m : ℤ ↦ (m : ℝ) * F.spacing) := by
  rintro x ⟨m, e, hv, rfl⟩
  exact ⟨_, (F.value_eq_mul_spacing hv.2.1).symm⟩

/-- **Gap 1.1.** The format is symmetric under negation. -/
theorem neg_mem_numbers_iff {x : ℝ} : -x ∈ F.numbers ↔ x ∈ F.numbers := by
  have key {y : ℝ} (hy : y ∈ F.numbers) : -y ∈ F.numbers := by
    obtain ⟨m, e, hv, rfl⟩ := hy
    refine ⟨-m, e, ⟨by rw [abs_neg]; exact hv.1, hv.2⟩, ?_⟩
    rw [value_def, value_def, Int.cast_neg, neg_mul]
  exact ⟨fun h ↦ by simpa only [neg_neg] using key h, key⟩

/-- **Gap 1.1.** The bottom spacing is the least positive number. -/
theorem isLeast_spacing : IsLeast {x ∈ F.numbers | 0 < x} F.spacing := by
  have hp : (1 : ℤ) < (F.radix : ℤ) ^ F.precision :=
    one_lt_pow₀ (by exact_mod_cast Nat.one_lt_two.trans_le F.two_le_radix)
      (by have := F.two_le_precision; omega)
  refine ⟨⟨⟨1, F.emin, ⟨by simpa only [abs_one] using hp, le_rfl, F.emin_le_emax⟩, ?_⟩,
    F.spacing_pos⟩, ?_⟩
  · rw [value_def, spacing_def, Int.cast_one, one_mul]
  rintro x ⟨hx, hx₀⟩
  obtain ⟨k, rfl⟩ := F.numbers_subset_range_mul_spacing hx
  have hk : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left hx₀ F.spacing_pos.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' F.spacing_pos.le

/-- **Gap 1.1.** The smallest positive normal number is a number of the format. -/
theorem minNormal_mem_numbers : F.minNormal ∈ F.numbers := by
  have hp := F.two_le_precision
  have hβ : (F.radix : ℝ) ≠ 0 := (zero_lt_one.trans F.one_lt_radix).ne'
  refine ⟨(F.radix : ℤ) ^ (F.precision - 1), F.emin, ⟨?_, le_rfl, F.emin_le_emax⟩, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact pow_lt_pow_right₀ (by exact_mod_cast Nat.one_lt_two.trans_le F.two_le_radix)
      (by omega)
  · rw [value_def, minNormal_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
      ← zpow_add₀ hβ, Nat.cast_sub (by omega)]
    ring_nf

/-- **Gap 1.1.** The smallest positive normal number is least among numbers above it. -/
theorem isLeast_minNormal : IsLeast {x ∈ F.numbers | F.minNormal ≤ x} F.minNormal :=
  ⟨⟨F.minNormal_mem_numbers, le_rfl⟩, fun _ hx ↦ hx.2⟩

/-- **Gap 1.1.** The largest number is `(β ^ p - 1) β ^ (emax - p + 1)`. -/
theorem isGreatest_maxFinite : IsGreatest F.numbers F.maxFinite := by
  have hβ1 := F.one_lt_radix
  have hr : (0 : ℤ) < (F.radix : ℤ) ^ F.precision :=
    pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) _
  have hr1 : (0 : ℤ) ≤ (F.radix : ℤ) ^ F.precision - 1 := by omega
  refine ⟨⟨_, F.emax, ⟨?_, F.emin_le_emax, le_rfl⟩, rfl⟩, ?_⟩
  · rw [abs_of_nonneg (by omega)]
    omega
  rintro x ⟨m, e, ⟨hm, -, he⟩, rfl⟩
  have hm' : ((|m| : ℤ) : ℝ) ≤ (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.le_sub_one_of_lt hm
  have hz : (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) ≤
      (F.radix : ℝ) ^ (F.emax - (F.precision : ℤ) + 1) :=
    zpow_le_zpow_right₀ hβ1.le (by omega)
  calc
    F.value m e ≤ |F.value m e| := le_abs_self _
    _ = ((|m| : ℤ) : ℝ) * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
      rw [value_def, abs_mul, abs_of_pos (zpow_pos (zero_lt_one.trans hβ1) _), Int.cast_abs]
    _ ≤ _ := by
      rw [maxFinite_def, value_def]
      exact mul_le_mul hm' hz (zpow_pos (zero_lt_one.trans hβ1) _).le (by exact_mod_cast hr1)

/-- **Gap 1.1.** A nonzero number has a least exponent representation with a normalized
significand or with a subnormal significand at the bottom exponent. The nonzero hypothesis
is the convention of Gap 1.1. -/
theorem exists_minimal_exponent {x : ℝ} (hx : x ∈ F.numbers) (_hx₀ : x ≠ 0) :
    ∃ m e : ℤ, F.Valid m e ∧ F.value m e = x ∧
      (∀ m' e', F.Valid m' e' → F.value m' e' = x → e ≤ e') ∧
      (F.minNormal ≤ |x| → (F.radix : ℤ) ^ (F.precision - 1) ≤ |m|) ∧
      (|x| < F.minNormal → e = F.emin ∧ |m| < (F.radix : ℤ) ^ (F.precision - 1)) := by
  let P (e : ℤ) : Prop := ∃ m, F.Valid m e ∧ F.value m e = x
  have hP : ∃ e, P e := by
    obtain ⟨m, e, hm, he⟩ := F.mem_numbers_iff.mp hx
    exact ⟨e, m, hm, he⟩
  obtain ⟨e, ⟨m, hm, heq⟩, hleast⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨F.emin, fun _ ⟨_, h, _⟩ ↦ h.2.1⟩ hP
  let p := F.precision - 1
  let b : ℤ := F.radix
  let β : ℝ := F.radix
  have hb : 0 < b := by
    dsimp only [b]
    exact_mod_cast (zero_lt_two.trans_le F.two_le_radix)
  have hβ : 0 < β := zero_lt_one.trans F.one_lt_radix
  have hp : p + 1 = F.precision := by dsimp only [p]; have := F.two_le_precision; omega
  have hshift (he : F.emin < e) : b ^ p ≤ |m| := by
    by_contra! hsmall
    have hm' : F.Valid (m * b) (e - 1) := by
      refine ⟨?_, by omega, by have := hm.2.2; omega⟩
      rw [← hp, pow_succ, abs_mul, abs_of_pos hb]
      exact mul_lt_mul_of_pos_right hsmall hb
    have hval : F.value (m * b) (e - 1) = F.value m e := by
      rw [value_def, value_def, Int.cast_mul, Int.cast_natCast, mul_assoc, ← zpow_one_add₀ hβ.ne']
      congr 2
      omega
    have hle := hleast (e - 1) ⟨m * b, hm', hval.trans heq⟩
    omega
  have hxp : |x| = (|m| : ℤ) * β ^ (e - (F.precision : ℤ) + 1) := by
    rw [← heq, value_def, abs_mul, abs_of_pos (zpow_pos hβ _), Int.cast_abs]
  have hthreshold : ((b ^ p : ℤ) : ℝ) * β ^ (e - (F.precision : ℤ) + 1) = β ^ e := by
    rw [Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ hβ.ne']
    congr 1
    omega
  refine ⟨m, e, hm, heq, fun m' e' hm' he' ↦ hleast e' ⟨m', hm', he'⟩, ?_, ?_⟩
  · intro hnormal
    rcases hm.2.1.eq_or_lt with h | h
    · have hc : ((b ^ p : ℤ) : ℝ) ≤ (|m| : ℤ) := by
        apply le_of_mul_le_mul_right _ (zpow_pos hβ (e - F.precision + 1))
        rw [hthreshold, ← hxp, ← h]
        exact hnormal
      exact_mod_cast hc
    · exact hshift h
  · intro hsub
    have hsmall : |m| < b ^ p := by
      by_contra! h
      have hc : ((b ^ p : ℤ) : ℝ) ≤ (|m| : ℤ) := by exact_mod_cast h
      have hl := mul_le_mul_of_nonneg_right hc (zpow_nonneg hβ.le (e - F.precision + 1))
      rw [hthreshold, ← hxp] at hl
      have hbnd : F.minNormal ≤ β ^ e := zpow_le_zpow_right₀ F.one_lt_radix.le hm.2.1
      exact hsub.not_ge (hbnd.trans hl)
    exact ⟨(le_of_not_gt fun h ↦ hsmall.not_ge (hshift h)).antisymm hm.2.1, hsmall⟩

/-- Representable extended values, including infinities for directed overflow. -/
def extendedNumbers : Set EReal := (fun x : ℝ ↦ (x : EReal)) '' F.numbers ∪ {⊥, ⊤}

/-- An extended number is a coerced number or one of the two infinities. -/
theorem mem_extendedNumbers_iff {y : EReal} :
    y ∈ F.extendedNumbers ↔ (∃ x ∈ F.numbers, (x : EReal) = y) ∨ y = ⊥ ∨ y = ⊤ := Iff.rfl

/-- The four rounding directions. -/
inductive RoundingMode
  /-- Rounding to a nearest number, with an arbitrary choice at ties. -/
  | nearest
  /-- Rounding downward, toward `-∞`. -/
  | down
  /-- Rounding upward, toward `+∞`. -/
  | up
  /-- Rounding toward zero. -/
  | towardZero
  deriving DecidableEq

/-- Correct rounding by the order or nearest-point rule, with an arbitrary choice at ties.
Rounding to nearest never overflows: it saturates at `±maxFinite`. The directed modes return
`⊥` or `⊤` beyond the finite range. -/
def IsRounding (mode : RoundingMode) (rnd : ℝ → EReal) : Prop :=
  match mode with
  | .nearest =>
    ∀ x, ∃ y ∈ F.numbers, rnd x = (y : EReal) ∧ ∀ t ∈ F.numbers, |y - x| ≤ |t - x|
  | .down => ∀ x : ℝ, IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)
  | .up => ∀ x : ℝ, IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x)
  | .towardZero =>
    (∀ (x : ℝ), 0 ≤ x → IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)) ∧
      (∀ (x : ℝ), x ≤ 0 → IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x))

/-- Rounding to nearest returns a nearest number. -/
theorem isRounding_nearest_iff {rnd : ℝ → EReal} :
    F.IsRounding .nearest rnd ↔
      ∀ x, ∃ y ∈ F.numbers, rnd x = (y : EReal) ∧ ∀ t ∈ F.numbers, |y - x| ≤ |t - x| :=
  Iff.rfl

/-- Rounding down returns the greatest extended number below the input. -/
theorem isRounding_down_iff {rnd : ℝ → EReal} :
    F.IsRounding .down rnd ↔
      ∀ x : ℝ, IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x) := Iff.rfl

/-- Rounding up returns the least extended number above the input. -/
theorem isRounding_up_iff {rnd : ℝ → EReal} :
    F.IsRounding .up rnd ↔
      ∀ x : ℝ, IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x) := Iff.rfl

/-- Rounding toward zero rounds down on nonnegative inputs and up on nonpositive inputs. -/
theorem isRounding_towardZero_iff {rnd : ℝ → EReal} :
    F.IsRounding .towardZero rnd ↔
      (∀ (x : ℝ), 0 ≤ x → IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)) ∧
        (∀ (x : ℝ), x ≤ 0 → IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x)) :=
  Iff.rfl

/-- Two rounded-down values are ordered like their inputs. -/
theorem isGreatest_rounding_mono {rnd : ℝ → EReal} {x y : ℝ} (hxy : x ≤ y)
    (hx : IsGreatest {z ∈ F.extendedNumbers | z ≤ (x : EReal)} (rnd x))
    (hy : IsGreatest {z ∈ F.extendedNumbers | z ≤ (y : EReal)} (rnd y)) : rnd x ≤ rnd y :=
  hy.2 ⟨hx.1.1, hx.1.2.trans (EReal.coe_le_coe_iff.mpr hxy)⟩

/-- Two rounded-up values are ordered like their inputs. -/
theorem isLeast_rounding_mono {rnd : ℝ → EReal} {x y : ℝ} (hxy : x ≤ y)
    (hx : IsLeast {z ∈ F.extendedNumbers | (x : EReal) ≤ z} (rnd x))
    (hy : IsLeast {z ∈ F.extendedNumbers | (y : EReal) ≤ z} (rnd y)) : rnd x ≤ rnd y :=
  hx.2 ⟨hy.1.1, (EReal.coe_le_coe_iff.mpr hxy).trans hy.1.2⟩

variable {F} in
/-- **Gap 1.3.** Rounding to nearest is monotone. -/
theorem IsRounding.monotone_nearest {rnd : ℝ → EReal} (h : F.IsRounding .nearest rnd) :
    Monotone rnd := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  obtain ⟨a, ha, hra, hxa⟩ := h x
  obtain ⟨b, hb, hrb, hyb⟩ := h y
  rw [hra, hrb, EReal.coe_le_coe_iff]
  by_contra! hab
  have square_le (u v : ℝ) (huv : |u| ≤ |v|) : u ^ 2 ≤ v ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) huv 2
  have hxa' := square_le _ _ (hxa b hb)
  have hyb' := square_le _ _ (hyb a ha)
  have hprod := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy)
  nlinarith only [hxa', hyb', hprod]

variable {F} in
/-- **Gap 1.3.** Correct rounding is monotone in every mode. -/
theorem IsRounding.monotone {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) : Monotone rnd := by
  cases mode with
  | nearest => exact h.monotone_nearest
  | down => exact fun _ _ hxy ↦ F.isGreatest_rounding_mono hxy (h _) (h _)
  | up => exact fun _ _ hxy ↦ F.isLeast_rounding_mono hxy (h _) (h _)
  | towardZero =>
      intro x y hxy
      rcases le_total 0 x with hx | hx
      · exact F.isGreatest_rounding_mono hxy (h.1 x hx) (h.1 y (hx.trans hxy))
      rcases le_total y 0 with hy | hy
      · exact F.isLeast_rounding_mono hxy (h.2 x hx) (h.2 y hy)
      exact (F.isLeast_rounding_mono hx (h.2 x hx) (h.2 0 le_rfl)).trans
        (F.isGreatest_rounding_mono hy (h.1 0 le_rfl) (h.1 y hy))

variable {F} in
/-- **Gap 1.3.** Correct rounding fixes every number of the format. -/
theorem IsRounding.apply_coe_of_mem {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) {x : ℝ} (hx : x ∈ F.numbers) : rnd x = (x : EReal) := by
  have hex : (x : EReal) ∈ F.extendedNumbers := Or.inl ⟨x, hx, rfl⟩
  cases mode with
  | nearest =>
      obtain ⟨a, _, hra, hxa⟩ := h x
      have hzero : |a - x| ≤ 0 := by simpa only [sub_self, abs_zero] using hxa x hx
      rw [hra, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))]
  | down => exact le_antisymm (h x).1.2 ((h x).2 ⟨hex, le_rfl⟩)
  | up => exact le_antisymm ((h x).2 ⟨hex, le_rfl⟩) (h x).1.2
  | towardZero =>
      rcases le_total 0 x with h₀ | h₀
      · exact le_antisymm (h.1 x h₀).1.2 ((h.1 x h₀).2 ⟨hex, le_rfl⟩)
      · exact le_antisymm ((h.2 x h₀).2 ⟨hex, le_rfl⟩) (h.2 x h₀).1.2

/-- The unit roundoff for a rounding mode. -/
def unitRoundoff (mode : RoundingMode) : ℝ :=
  (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) / (if mode = .nearest then 2 else 1)

/-- The unit roundoff is `β ^ (1 - p) / 2` for rounding to nearest and `β ^ (1 - p)`
otherwise. -/
theorem unitRoundoff_def (mode : RoundingMode) :
    F.unitRoundoff mode =
      (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) / (if mode = .nearest then 2 else 1) := (rfl)

/-- The least normalized significand represents the left endpoint of its binade. -/
theorem value_minSignificand (e : ℤ) :
    F.value ((F.radix : ℤ) ^ (F.precision - 1)) e = (F.radix : ℝ) ^ e := by
  have hp := F.two_le_precision
  have hβ := (zero_lt_one.trans F.one_lt_radix).ne'
  rw [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ hβ,
    Nat.cast_sub (by omega)]
  ring_nf

/-- At the carry out of a binade, the next number is represented at the next exponent. -/
theorem value_radixPow_precision (e : ℤ) :
    F.value ((F.radix : ℤ) ^ F.precision) e = (F.radix : ℝ) ^ (e + 1) := by
  have hβ := (zero_lt_one.trans F.one_lt_radix).ne'
  rw [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ hβ]
  ring_nf

/-- The next grid point is representable below the top of the format, including
a carry into the next binade. -/
theorem value_succ_mem_numbers {m e : ℤ} (hm₀ : 0 ≤ m) (hm : F.Valid m e)
    (hv : F.value m e < F.maxFinite) : F.value (m + 1) e ∈ F.numbers := by
  let mhi := (F.radix : ℤ) ^ F.precision
  have hmhi : m < mhi := by simpa only [abs_of_nonneg hm₀] using hm.1
  by_cases hh : m + 1 = mhi
  · have hetop : e < F.emax := by
      refine lt_of_le_of_ne hm.2.2 fun he ↦ hv.ne ?_
      have hmeq : m = mhi - 1 := by omega
      rw [he, hmeq, maxFinite_def]
    rw [hh, F.value_radixPow_precision, ← F.value_minSignificand]
    let mlo := (F.radix : ℤ) ^ (F.precision - 1)
    refine ⟨mlo, e + 1, ⟨?_, by have := hm.2.1; omega, by omega⟩, rfl⟩
    have hb : 1 < F.radix := Nat.one_lt_two.trans_le F.two_le_radix
    have hmlo₀ : 0 < mlo := pow_pos (by exact_mod_cast (zero_lt_one.trans hb)) _
    rw [abs_of_pos hmlo₀]
    exact pow_lt_pow_right₀ (by exact_mod_cast hb) (by have := F.two_le_precision; omega)
  · refine ⟨m + 1, e, ⟨?_, hm.2.1, hm.2.2⟩, rfl⟩
    rw [abs_of_pos (by omega)]
    omega

/-- The binade of a positive input in the normal range has a format exponent. -/
theorem exists_binade_of_minNormal_le_of_le_maxFinite {x : ℝ}
    (hxlo : F.minNormal ≤ x) (hxhi : x ≤ F.maxFinite) :
    ∃ e : ℤ, F.emin ≤ e ∧ e ≤ F.emax ∧
      (F.radix : ℝ) ^ e ≤ x ∧ x < (F.radix : ℝ) ^ (e + 1) := by
  let β : ℝ := F.radix
  have hβ : 0 < β := zero_lt_one.trans F.one_lt_radix
  have hb : 1 < F.radix := Nat.one_lt_two.trans_le F.two_le_radix
  let e := Int.log F.radix x
  have hx₀ : 0 < x := (zpow_pos hβ F.emin).trans_le hxlo
  have helo : β ^ e ≤ x := Int.zpow_log_le_self hb hx₀
  have hehi : x < β ^ (e + 1) := Int.lt_zpow_succ_log_self hb x
  have hmax : F.maxFinite < β ^ (F.emax + 1) := by
    rw [← F.value_radixPow_precision, maxFinite_def, value_def, value_def]
    refine mul_lt_mul_of_pos_right ?_ (zpow_pos hβ _)
    exact_mod_cast (sub_lt_self ((F.radix : ℤ) ^ F.precision) Int.zero_lt_one)
  have he₁ : F.emin ≤ e := by
    by_contra! hn
    -- Mathlib’s integer logarithm locates the input in its binade.
    exact (hehi.trans_le (zpow_le_zpow_right₀ F.one_lt_radix.le (by omega))).not_ge hxlo
  have he₂ : e ≤ F.emax := by
    by_contra! hn
    exact ((zpow_le_zpow_right₀ F.one_lt_radix.le (by omega)).trans
      (helo.trans hxhi)).not_gt hmax
  exact ⟨e, he₁, he₂, helo, hehi⟩

/-- A nonrepresentable positive normal input lies strictly between two consecutive
grid points of a binade. Their spacing relative to the lower endpoint is at most
the directed unit roundoff. -/
theorem exists_bracket_of_mem_normalRange {x : ℝ}
    (hxlo : F.minNormal ≤ x) (hxhi : x ≤ F.maxFinite) (hx : x ∉ F.numbers) :
    ∃ l ∈ F.numbers, ∃ u ∈ F.numbers, 0 < l ∧ l < x ∧ x < u ∧
      u - l ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * l := by
  obtain ⟨e, he₁, he₂, helo, hehi⟩ := F.exists_binade_of_minNormal_le_of_le_maxFinite hxlo hxhi
  let β : ℝ := F.radix
  have hβ : 0 < β := zero_lt_one.trans F.one_lt_radix
  have hb : 0 < F.radix := zero_lt_two.trans_le F.two_le_radix
  let s := β ^ (e - (F.precision : ℤ) + 1)
  have hs : 0 < s := zpow_pos hβ _
  let m := ⌊x / s⌋
  let mlo := (F.radix : ℤ) ^ (F.precision - 1)
  let mhi := (F.radix : ℤ) ^ F.precision
  have hmlo : mlo ≤ m := Int.le_floor.mpr <| (le_div_iff₀ hs).mpr (by
    rw [← F.value_def, F.value_minSignificand]
    exact helo)
  have hmhi : m < mhi := by
    have ht : x / s < (mhi : ℝ) := (div_lt_iff₀ hs).mpr (by
      rw [← F.value_def, F.value_radixPow_precision]
      exact hehi)
    exact Int.floor_lt.mpr ht
  have hm₀ : 0 < m := (pow_pos (by exact_mod_cast hb) _ : 0 < mlo).trans_le hmlo
  have hleft : F.value m e ∈ F.numbers :=
    ⟨m, e, ⟨by rwa [abs_of_pos hm₀], he₁, he₂⟩, rfl⟩
  have hl : F.value m e < x := by
    refine lt_of_le_of_ne ((le_div_iff₀ hs).mp (Int.floor_le (x / s))) ?_
    exact fun h ↦ hx (h ▸ hleft)
  have hright : F.value (m + 1) e ∈ F.numbers :=
    F.value_succ_mem_numbers hm₀.le ⟨by rwa [abs_of_pos hm₀], he₁, he₂⟩
      (hl.trans_le hxhi)
  have hu : x < F.value (m + 1) e := by
    rw [value_def, Int.cast_add, Int.cast_one]
    exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x / s))
  refine ⟨_, hleft, _, hright, mul_pos (by exact_mod_cast hm₀) hs, hl, hu, ?_⟩
  have hz : β ^ (1 - (F.precision : ℤ)) * β ^ e = s := by
    rw [← zpow_add₀ hβ.ne']
    dsimp only [s]
    congr 1
    omega
  have hshift : β ^ e ≤ F.value m e := by
    rw [← F.value_minSignificand, value_def, value_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmlo) hs.le
  calc
    F.value (m + 1) e - F.value m e = s := by
      rw [value_def, value_def, Int.cast_add, Int.cast_one]
      dsimp only [s, β]
      ring
    _ = β ^ (1 - (F.precision : ℤ)) * β ^ e := hz.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hshift (zpow_nonneg hβ.le _)

/-- Correct rounding stays between any two representable bracketing points. -/
theorem IsRounding.exists_coe_of_ge_of_le {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) {l u x : ℝ}
    (hl : l ∈ F.numbers) (hu : u ∈ F.numbers) (hlx : l ≤ x) (hxu : x ≤ u) :
    ∃ y : ℝ, rnd x = (y : EReal) ∧ l ≤ y ∧ y ≤ u := by
  have h₁ : (l : EReal) ≤ rnd x := (h.apply_coe_of_mem hl) ▸ h.monotone hlx
  have h₂ : rnd x ≤ (u : EReal) := (h.apply_coe_of_mem hu) ▸ h.monotone hxu
  have he := EReal.coe_toReal (h₂.trans_lt (EReal.coe_lt_top u)).ne
    ((EReal.bot_lt_coe l).trans_le h₁).ne'
  refine ⟨(rnd x).toReal, he.symm, EReal.coe_le_coe_iff.mp ?_, EReal.coe_le_coe_iff.mp ?_⟩
  · rwa [he]
  · rwa [he]

/-- For either sign of the input, the positive magnitude of a rounded value is
bracketed. In nearest mode the absolute error is at most the distance to either endpoint. -/
theorem IsRounding.exists_coe_with_abs_mem_Icc {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) {l u x : ℝ} (hl₀ : 0 < l)
    (hl : l ∈ F.numbers) (hu : u ∈ F.numbers) (hlx : l ≤ |x|) (hxu : |x| ≤ u) :
    ∃ y : ℝ, rnd x = (y : EReal) ∧ l ≤ |y| ∧ |y| ≤ u ∧
      |y - x| = abs (|y| - |x|) ∧
      (mode = .nearest → |y - x| ≤ min (|x| - l) (u - |x|)) := by
  have hnear (y t : ℝ) (hy : rnd x = (y : EReal)) (ht : t ∈ F.numbers)
      (hm : mode = .nearest) : |y - x| ≤ |t - x| := by
    subst mode
    obtain ⟨a, _, ha, hmin⟩ := h x
    have he : a = y := EReal.coe_injective (ha.symm.trans hy)
    simpa only [he] using hmin t ht
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hlx hxu
    obtain ⟨y, hy, hyl, hyu⟩ := IsRounding.exists_coe_of_ge_of_le F h hl hu hlx hxu
    rw [abs_of_nonneg hx]
    refine ⟨y, hy, ?_, ?_, ?_, fun hm ↦ le_min ?_ ?_⟩
    · rwa [abs_of_nonneg (hl₀.le.trans hyl)]
    · rwa [abs_of_nonneg (hl₀.le.trans hyl)]
    · rw [abs_of_nonneg (hl₀.le.trans hyl)]
    · simpa only [abs_sub_comm l x, abs_of_nonneg (sub_nonneg.mpr hlx)]
        using hnear y l hy hl hm
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hxu)] using hnear y u hy hu hm
  · rw [abs_of_nonpos hx] at hlx hxu
    have hu' := F.neg_mem_numbers_iff.mpr hu
    have hl' := F.neg_mem_numbers_iff.mpr hl
    obtain ⟨y, hy, hyu, hyl⟩ := IsRounding.exists_coe_of_ge_of_le F h hu' hl'
      (neg_le.mp hxu) (le_neg.mp hlx)
    have hy₀ : y ≤ 0 := hyl.trans (neg_nonpos.mpr hl₀.le)
    refine ⟨y, hy, ?_, ?_, ?_, fun hm ↦ le_min ?_ ?_⟩
    · rw [abs_of_nonpos hy₀]
      exact le_neg.mp hyl
    · rw [abs_of_nonpos hy₀]
      exact neg_le.mp hyu
    · rw [abs_of_nonpos hx, abs_of_nonpos hy₀, neg_sub_neg, abs_sub_comm]
    · rw [abs_of_nonpos hx]
      have e : -l - x = -x - l := by ring
      simpa only [e, abs_of_nonneg (sub_nonneg.mpr hlx)] using hnear y (-l) hy hl' hm
    · rw [abs_of_nonpos hx]
      have e : -u - x = -(u - -x) := by ring
      simpa only [e, abs_neg, abs_of_nonneg (sub_nonneg.mpr hxu)]
        using hnear y (-u) hy hu' hm

/-- A nearest point in a positive bracket has relative error at most
`k / (1 + k)` when the bracket width is at most `2 * k * l`. -/
theorem abs_sub_div_le_of_le_bracket_midpoint {l u x d k : ℝ} (hk : 0 ≤ k) (hx : 0 < x)
    (hd : d ≤ min (x - l) (u - x)) (hwidth : u - l ≤ 2 * k * l) :
    d / x ≤ k / (1 + k) := by
  have hl := hd.trans (min_le_left _ _)
  have hu := hd.trans (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_left hl hk
  apply (div_le_div_iff₀ hx (by positivity)).mpr
  nlinarith only [hl, hu, hmul, hwidth]

/-- The relative errors with the input and rounded magnitude as denominators,
and the sharp input-relative bound in nearest mode. -/
theorem relative_rounding_bounds {mode : RoundingMode} {l u x y d : ℝ}
    (hl₀ : 0 < l) (hlx : l < x) (hxu : x < u) (hyl : l ≤ y) (hyu : y ≤ u)
    (hgap : u - l ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * l)
    (he : d = |y - x|) (hnear : mode = .nearest → d ≤ min (x - l) (u - x)) :
    d / x < F.unitRoundoff mode ∧ d / y ≤ F.unitRoundoff mode ∧
      (mode = .nearest → d / x ≤ F.unitRoundoff mode / (1 + F.unitRoundoff mode)) := by
  let b := (F.radix : ℝ) ^ (1 - (F.precision : ℤ))
  have hb : 0 < b := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hx₀ : 0 < x := hl₀.trans hlx
  have hy₀ : 0 < y := hl₀.trans_le hyl
  refine ⟨?_, ?_, ?_⟩
  · by_cases hm : mode = .nearest
    · have huN : F.unitRoundoff mode = b / 2 := by simp only [unitRoundoff_def, hm, ite_true, b]
      rw [huN]
      have hd := hnear hm
      apply (div_lt_iff₀ hx₀).mpr
      have hlt := mul_lt_mul_of_pos_left hlx (show 0 < b / 2 from by positivity)
      nlinarith only [hd.trans (min_le_left _ _), hd.trans (min_le_right _ _), hgap, hlt]
    · have huD : F.unitRoundoff mode = b := by
        simp only [unitRoundoff_def, hm, ite_false, div_one, b]
      rw [huD, he]
      apply (div_lt_iff₀ hx₀).mpr
      have hbound := mul_lt_mul_of_pos_left hlx hb
      rw [abs_lt]
      constructor <;> linarith only [hyl, hyu, hlx, hxu, hbound, hgap]
  · apply (div_le_iff₀ hy₀).mpr
    by_cases hm : mode = .nearest
    · have huN : F.unitRoundoff mode = b / 2 := by simp only [unitRoundoff_def, hm, ite_true, b]
      rw [huN]
      have hd := hnear hm
      have hly := mul_le_mul_of_nonneg_left hyl (show 0 ≤ b / 2 by positivity)
      nlinarith only [hd.trans (min_le_left _ _), hd.trans (min_le_right _ _), hgap, hly]
    · have huD : F.unitRoundoff mode = b := by
        simp only [unitRoundoff_def, hm, ite_false, div_one, b]
      rw [huD, he, abs_le]
      have hly := mul_le_mul_of_nonneg_left hyl hb.le
      constructor <;> linarith only [hyl, hyu, hlx, hxu, hgap, hly]
  · intro hm
    have huN : F.unitRoundoff mode = b / 2 := by simp only [unitRoundoff_def, hm, ite_true, b]
    rw [huN]
    exact abs_sub_div_le_of_le_bracket_midpoint (by positivity) hx₀ (hnear hm)
      (by nlinarith only [hgap])

/-- **Gaps 1.4 and 1.5.** Both relative-error representations on the normal range, including
the sharper nearest-rounding bound. -/
theorem IsRounding.exists_eq_mul_one_add {mode : RoundingMode} {rnd : ℝ → EReal} {x : ℝ}
    (h : F.IsRounding mode rnd) (hx : x ∈ F.normalRange) :
    ∃ y δ ε : ℝ, rnd x = (y : EReal) ∧ y = x * (1 + δ) ∧ y = x / (1 + ε) ∧
      |δ| < F.unitRoundoff mode ∧ |ε| ≤ F.unitRoundoff mode ∧
      (mode = .nearest → |δ| ≤ F.unitRoundoff mode / (1 + F.unitRoundoff mode)) := by
  have hu₀ : 0 < F.unitRoundoff mode := by
    rw [unitRoundoff_def]
    exact div_pos (zpow_pos (zero_lt_one.trans F.one_lt_radix) _) (by split <;> norm_num)
  by_cases hmem : x ∈ F.numbers
  · refine ⟨x, 0, 0, h.apply_coe_of_mem hmem, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [add_zero, mul_one]
    · simp only [add_zero, div_one]
    · simpa only [abs_zero] using hu₀
    · simpa only [abs_zero] using hu₀.le
    · intro _
      simp only [abs_zero]
      positivity
  have hxabs : |x| ∉ F.numbers := by
    rcases le_total 0 x with hh | hh
    · rwa [abs_of_nonneg hh]
    · rwa [abs_of_nonpos hh, F.neg_mem_numbers_iff]
  obtain ⟨l, hl, u, hu, hl₀, hlx, hxu, hgap⟩ := F.exists_bracket_of_mem_normalRange
    hx.1 hx.2 hxabs
  obtain ⟨y, hy, hyl, hyu, he, hnear⟩ :=
    IsRounding.exists_coe_with_abs_mem_Icc F h hl₀ hl hu hlx.le hxu.le
  have hx₀ : 0 < |x| := hl₀.trans hlx
  have hy₀ : 0 < |y| := hl₀.trans_le hyl
  have hxne : x ≠ 0 := abs_pos.mp hx₀
  have hyne : y ≠ 0 := abs_pos.mp hy₀
  have hδ : |y / x - 1| = |y - x| / |x| := by rw [div_sub_one hxne, abs_div]
  have hε : |x / y - 1| = |y - x| / |y| := by rw [div_sub_one hyne, abs_div, abs_sub_comm x y]
  obtain ⟨he₁, he₂, he₃⟩ := F.relative_rounding_bounds hl₀ hlx hxu hyl hyu hgap he hnear
  refine ⟨y, y / x - 1, x / y - 1, hy, ?_, ?_, hδ.trans_lt he₁, hε.trans_le he₂,
    fun hm ↦ hδ.trans_le (he₃ hm)⟩
  · field_simp
    ring
  · rw [show 1 + (x / y - 1) = x / y from by ring, div_div_eq_mul_div]
    field_simp


/-- **Gap 1.5.** Addition below the normal range is exact with gradual underflow. -/
theorem add_mem_numbers_of_abs_lt {a b : ℝ} (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (h : |a + b| < F.minNormal) : a + b ∈ F.numbers := by
  obtain ⟨k₁, rfl⟩ := F.numbers_subset_range_mul_spacing ha
  obtain ⟨k₂, rfl⟩ := F.numbers_subset_range_mul_spacing hb
  have hβ : (F.radix : ℝ) ≠ 0 := (zero_lt_one.trans F.one_lt_radix).ne'
  have hsum : (k₁ : ℝ) * F.spacing + k₂ * F.spacing = ((k₁ + k₂ : ℤ) : ℝ) * F.spacing := by
    push_cast
    ring
  rw [hsum] at h ⊢
  have hmin : F.minNormal = (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) * F.spacing := by
    rw [minNormal_def, spacing_def, ← zpow_add₀ hβ]
    ring_nf
  rw [abs_mul, abs_of_pos F.spacing_pos, hmin] at h
  have hk : ((|k₁ + k₂| : ℤ) : ℝ) < ((F.radix : ℤ) ^ F.precision : ℤ) := by
    have h₁ := lt_of_mul_lt_mul_right h F.spacing_pos.le
    have h₂ : (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) ≤ (F.radix : ℝ) ^ (F.precision : ℤ) :=
      zpow_le_zpow_right₀ F.one_lt_radix.le (by omega)
    rw [zpow_natCast] at h₂
    rw [Int.cast_abs, Int.cast_pow, Int.cast_natCast]
    exact h₁.trans_le h₂
  refine ⟨k₁ + k₂, F.emin, ⟨by exact_mod_cast hk, le_rfl, F.emin_le_emax⟩, ?_⟩
  rw [value_def, spacing_def]

/-- A valid significand gives a magnitude strictly below the next power of the radix. -/
theorem abs_value_lt_radix_zpow_succ {m e : ℤ} (hm : F.Valid m e) :
    |F.value m e| < (F.radix : ℝ) ^ (e + 1) := by
  let b : ℝ := F.radix
  have hb : 0 < b := zero_lt_one.trans F.one_lt_radix
  have hm' : (|m| : ℤ) < b ^ F.precision := by
    dsimp only [b]
    exact_mod_cast hm.1
  rw [value_def, abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos hb _)]
  calc
    _ < b ^ F.precision * b ^ (e - (F.precision : ℤ) + 1) :=
      mul_lt_mul_of_pos_right hm' (zpow_pos hb _)
    _ = _ := by
      rw [← zpow_natCast, ← zpow_add₀ hb.ne']
      congr 1
      omega

/-- A normalized significand gives a magnitude at least the radix raised to its exponent. -/
theorem radix_zpow_le_abs_value {m e : ℤ}
    (hm : (F.radix : ℤ) ^ (F.precision - 1) ≤ |m|) :
    (F.radix : ℝ) ^ e ≤ |F.value m e| := by
  let b : ℝ := F.radix
  have hb : 0 < b := zero_lt_one.trans F.one_lt_radix
  have hp : 1 ≤ F.precision := one_le_two.trans F.two_le_precision
  have hm' : b ^ (F.precision - 1) ≤ (|m| : ℤ) := by
    dsimp only [b]
    exact_mod_cast hm
  rw [value_def, abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos hb _)]
  calc
    _ = b ^ (F.precision - 1) * b ^ (e - (F.precision : ℤ) + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hb.ne', Nat.cast_sub hp, Nat.cast_one]
      congr 1
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (zpow_pos hb _).le

/-- A nonnegative difference bounded by the smaller representable operand is representable. -/
theorem sub_mem_numbers_of_nonneg_of_sub_le {x y : ℝ}
    (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (hy₀ : 0 ≤ y)
    (hxy : y ≤ x) (hle : x - y ≤ y) : x - y ∈ F.numbers := by
  by_cases hyz : y = 0
  · simpa only [hyz, sub_zero] using hx
  have hypos := lt_of_le_of_ne hy₀ (Ne.symm hyz)
  obtain ⟨mx, ex, hmx, hxv, -, -, -⟩ :=
    F.exists_minimal_exponent hx (hypos.trans_le hxy).ne'
  obtain ⟨my, ey, hmy, hyv, -, hnorm, hsub⟩ := F.exists_minimal_exponent hy hyz
  have heyx : ey ≤ ex := by
    by_contra! h
    have hyorm : F.minNormal ≤ |y| := by
      by_contra! hs
      have he := (hsub hs).1
      exact h.not_ge (he.symm ▸ hmx.2.1)
    have hylo := F.radix_zpow_le_abs_value (e := ey) (hnorm hyorm)
    rw [hyv, abs_of_nonneg hy₀] at hylo
    have hxhi := F.abs_value_lt_radix_zpow_succ hmx
    rw [hxv, abs_of_nonneg (hy₀.trans hxy)] at hxhi
    exact (hxhi.trans_le ((zpow_le_zpow_right₀ F.one_lt_radix.le (by omega)).trans hylo)).not_ge hxy
  let m := mx * (F.radix : ℤ) ^ (ex - ey).toNat - my
  have hvalue : F.value m ey = x - y := by
    rw [← hxv, ← hyv]
    rw [F.value_eq_value_of_le heyx]
    simp only [m, value_def, Int.cast_sub, sub_mul]
  have hbound : |F.value m ey| ≤ |F.value my ey| := by
    rw [hvalue, hyv, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hy₀]
    exact hle
  have hb : 0 < (F.radix : ℝ) := zero_lt_one.trans F.one_lt_radix
  simp only [value_def, abs_mul, abs_of_pos (zpow_pos hb _)] at hbound
  have hmle : |m| ≤ |my| := by
    exact_mod_cast le_of_mul_le_mul_right hbound (zpow_pos hb _)
  exact ⟨m, ey, ⟨hmle.trans_lt hmy.1, hmy.2⟩, hvalue⟩

/-- **Gap 1.6.** Sterbenz's lemma for numbers at most a factor of two apart. -/
theorem sub_mem_numbers_of_half_le_of_le_two_mul {x y : ℝ}
    (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (h₁ : y / 2 ≤ x) (h₂ : x ≤ 2 * y) :
    x - y ∈ F.numbers := by
  have hy₀ : 0 ≤ y := by linarith only [h₁, h₂]
  rcases le_total y x with h | h
  · exact F.sub_mem_numbers_of_nonneg_of_sub_le hx hy hy₀ h (by linarith only [h₂])
  · have hx₀ : 0 ≤ x := by linarith only [hy₀, h₁]
    rw [← F.neg_mem_numbers_iff, neg_sub]
    exact F.sub_mem_numbers_of_nonneg_of_sub_le hy hx hx₀ h (by linarith only [h₁])

/-- A real-valued nearest-rounding operation in the finite format. -/
structure Nearest where
  /-- The rounding map. -/
  round : ℝ → ℝ
  /-- The map satisfies the nearest-point rule. -/
  isRounding : F.IsRounding .nearest (fun x ↦ (round x : EReal))

variable {F}

/-- A nearest rounding returns a number of the format. -/
theorem Nearest.round_mem (rnd : F.Nearest) (x : ℝ) : rnd.round x ∈ F.numbers := by
  obtain ⟨y, hy, hr, -⟩ := rnd.isRounding x
  rwa [EReal.coe_eq_coe_iff.mp hr]

/-- A nearest rounding is at least as close to the input as every number of the format. -/
theorem Nearest.abs_round_sub_le (rnd : F.Nearest) (x : ℝ) {t : ℝ} (ht : t ∈ F.numbers) :
    |rnd.round x - x| ≤ |t - x| := by
  obtain ⟨y, -, hr, hmin⟩ := rnd.isRounding x
  rw [EReal.coe_eq_coe_iff.mp hr]
  exact hmin t ht

variable (F)

/-- The Fast2Sum addition algorithm. -/
def fastTwoSum (rnd : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnd (a + b)
  (s, rnd (b - rnd (s - a)))

/-- Fast2Sum returns `s = ∘(a + b)` and `∘(b - ∘(s - a))`. -/
theorem fastTwoSum_def (rnd : ℝ → ℝ) (a b : ℝ) :
    fastTwoSum rnd a b = (rnd (a + b), rnd (b - rnd (rnd (a + b) - a))) := (rfl)

/-- The 2Sum addition algorithm. -/
def twoSum (rnd : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnd (a + b)
  let a' := rnd (s - b)
  let b' := rnd (s - a')
  (s, rnd (rnd (a - a') + rnd (b - b')))

/-- 2Sum returns `s = ∘(a + b)` and `∘(∘(a - a') + ∘(b - b'))`, where `a' = ∘(s - b)` and
`b' = ∘(s - a')`. -/
theorem twoSum_def (rnd : ℝ → ℝ) (a b : ℝ) :
    twoSum rnd a b =
      (rnd (a + b), rnd (rnd (a - rnd (rnd (a + b) - b)) +
        rnd (b - rnd (rnd (a + b) - rnd (rnd (a + b) - b))))) := (rfl)

/-- The product and its fused multiply-add residual: `p = ∘(x₁ x₂)` and `∘(x₁ x₂ - p)`. -/
def twoMultFMA (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ × ℝ :=
  (rnd (x₁ * x₂), rnd (x₁ * x₂ - rnd (x₁ * x₂)))

/-- TwoMultFMA returns `∘(x₁ x₂)` and `∘(x₁ x₂ - ∘(x₁ x₂))`. -/
theorem twoMultFMA_def (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) :
    twoMultFMA rnd x₁ x₂ = (rnd (x₁ * x₂), rnd (x₁ * x₂ - rnd (x₁ * x₂))) := (rfl)

/-- **Gap 1.7.** Fast2Sum is exact with ordered magnitudes and a radix at most three. -/
theorem fastTwoSum_add (rnd : F.Nearest) {a b : ℝ}
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hβ : F.radix ≤ 3)
    (hab : |b| ≤ |a|) (hrange : |a + b| ≤ F.maxFinite) :
    (fastTwoSum rnd.round a b).1 + (fastTwoSum rnd.round a b).2 = a + b := by
  sorry

/-- **Gap 1.7.** 2Sum is exact when each intermediate lies within range and, outside
radix two, each nonzero intermediate is normal. -/
theorem twoSum_add (rnd : F.Nearest) {a b : ℝ} (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (h : let s := rnd.round (a + b)
         let a' := rnd.round (s - b)
         let b' := rnd.round (s - a')
         ∀ z ∈ [a + b, s - b, s - a', a - a', b - b',
                 rnd.round (a - a') + rnd.round (b - b')],
           |z| ≤ F.maxFinite ∧ (F.radix = 2 ∨ z = 0 ∨ F.minNormal ≤ |z|)) :
    (twoSum rnd.round a b).1 + (twoSum rnd.round a b).2 = a + b := by
  sorry

/-- **Gap 1.7.** A rounded product and its fused multiply-add residual sum exactly when
the product lies within range and its lattice is no finer than the bottom spacing. -/
theorem twoMultFMA_add (rnd : F.Nearest) {m₁ m₂ e₁ e₂ : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite) :
    (twoMultFMA rnd.round (F.value m₁ e₁) (F.value m₂ e₂)).1 +
      (twoMultFMA rnd.round (F.value m₁ e₁) (F.value m₂ e₂)).2 =
        F.value m₁ e₁ * F.value m₂ e₂ := by
  sorry

end FloatingPointFormat

end NASC
