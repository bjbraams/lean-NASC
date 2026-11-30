module

public import NASC.FloatingPoint.Basic

import Mathlib.Data.Int.Log
import Mathlib.Order.Int.LeastGreatest

/-!
# Error-free floating-point transformations

Fast2Sum, 2Sum and the fused multiply-add residual, for the format in
`NASC.FloatingPoint.Basic`. Tie breaking is not assumed: nearest rounding is the
nearest-point property of `FloatingPointFormat.Nearest`.

## Main definitions

* `FloatingPointFormat.fastTwoSum`, `FloatingPointFormat.twoSum`,
  `FloatingPointFormat.twoMultFMA`.

## Main results

* `FloatingPointFormat.fastTwoSum_add`: Dekker's Fast2Sum, for a radix at most three
  and ordered magnitudes.
* `FloatingPointFormat.twoMultFMA_add`: a rounded product and its fused multiply-add
  residual sum to the exact product when that product lies within range and the
  exponent sum is at least `emin + precision - 1`.
* `FloatingPointFormat.twoSum_add`.
-/

public section

noncomputable section

namespace NASC

namespace FloatingPointFormat

variable {F : FloatingPointFormat}

/-- Zero is a number of the format. -/
theorem zero_mem_numbers : (0 : ℝ) ∈ F.numbers := by
  refine ⟨0, F.emin, ⟨?_, le_rfl, F.emin_le_emax⟩, ?_⟩
  · have hp : (0 : ℤ) < (F.radix : ℤ) ^ F.precision :=
      pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) _
    simpa only [abs_zero] using hp
  · simp only [value_def, Int.cast_zero, zero_mul]

/-- A nearest rounding fixes every number of the format. -/
theorem Nearest.round_eq_of_mem (rnd : F.Nearest) {x : ℝ} (hx : x ∈ F.numbers) :
    rnd.round x = x := by
  have h := IsRounding.apply_coe_of_mem rnd.isRounding hx
  exact EReal.coe_eq_coe_iff.mp h

/-- A nearest rounding is monotone. -/
theorem Nearest.monotone_round (rnd : F.Nearest) : Monotone rnd.round := by
  intro x y hxy
  exact EReal.coe_le_coe_iff.mp (rnd.isRounding.monotone hxy)

/-- A nearest rounding of an input within range stays within range. -/
theorem Nearest.abs_round_le_maxFinite (rnd : F.Nearest) {x : ℝ} (hx : |x| ≤ F.maxFinite) :
    |rnd.round x| ≤ F.maxFinite := by
  have hneg : -F.maxFinite ∈ F.numbers := F.neg_mem_numbers_iff.mpr F.isGreatest_maxFinite.1
  have hlo := rnd.monotone_round (neg_le_of_abs_le hx)
  have hhi := rnd.monotone_round (le_of_abs_le hx)
  rw [rnd.round_eq_of_mem hneg] at hlo
  rw [rnd.round_eq_of_mem F.isGreatest_maxFinite.1] at hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- A significand of absolute value at most `β ^ p` is representable, with a carry into the next
exponent when the absolute value equals `β ^ p`. -/
theorem value_mem_numbers_of_abs_le_radix_pow {m e : ℤ} (helo : F.emin ≤ e) (hehi : e ≤ F.emax)
    (hm : |m| ≤ (F.radix : ℤ) ^ F.precision)
    (hcarry : |m| = (F.radix : ℤ) ^ F.precision → e < F.emax) : F.value m e ∈ F.numbers := by
  rcases lt_or_eq_of_le hm with hm | hm
  · exact ⟨m, e, ⟨hm, helo, hehi⟩, rfl⟩
  · have he : e < F.emax := hcarry hm
    rcases le_total 0 m with hm0 | hm0
    · have hmpos : m = (F.radix : ℤ) ^ F.precision := by
        simpa only [abs_of_nonneg hm0] using hm
      rw [hmpos, F.value_radixPow_precision, ← F.value_minSignificand]
      refine ⟨(F.radix : ℤ) ^ (F.precision - 1), e + 1, ⟨?_, by omega, by omega⟩, rfl⟩
      have hb : 1 < F.radix := Nat.one_lt_two.trans_le F.two_le_radix
      rw [abs_of_nonneg (by positivity)]
      exact pow_lt_pow_right₀ (by exact_mod_cast hb) (by have := F.two_le_precision; omega)
    · have hmneg : m = -((F.radix : ℤ) ^ F.precision) := by
        have hmabs : -m = (F.radix : ℤ) ^ F.precision := by
          simpa only [abs_of_nonpos hm0] using hm
        omega
      have hneg : F.value (-((F.radix : ℤ) ^ F.precision)) e =
          -F.value ((F.radix : ℤ) ^ F.precision) e := by
        simp only [value_def, Int.cast_neg, neg_mul]
      rw [hmneg, hneg, F.value_radixPow_precision, ← F.value_minSignificand,
        neg_mem_numbers_iff]
      refine ⟨(F.radix : ℤ) ^ (F.precision - 1), e + 1, ⟨?_, by omega, by omega⟩, rfl⟩
      have hb : 1 < F.radix := Nat.one_lt_two.trans_le F.two_le_radix
      rw [abs_of_nonneg (by positivity)]
      exact pow_lt_pow_right₀ (by exact_mod_cast hb) (by have := F.two_le_precision; omega)

/-- Moving one unit toward the input produces a strictly closer format number when the error
exceeds half a unit. -/
theorem abs_succ_unit_lt {s x u : ℝ} (hu : 0 < u) (_hsx : s ≤ x) (herr : u / 2 < x - s) :
    |(s + u) - x| < |s - x| := by
  have hd : 0 < x - s := by linarith
  have habs : |s - x| = x - s := by rw [abs_sub_comm, abs_of_pos hd]
  have hring : (s + u) - x = u - (x - s) := by ring
  rw [habs, hring]
  rcases le_total (x - s) u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

/-- Moving one unit toward the input produces a strictly closer format number when the error
exceeds half a unit. -/
theorem abs_pred_unit_lt {s x u : ℝ} (hu : 0 < u) (_hxs : x ≤ s) (herr : u / 2 < s - x) :
    |(s - u) - x| < |s - x| := by
  have hd : 0 < s - x := by linarith
  have habs : |s - x| = s - x := abs_of_pos hd
  have hring : (s - u) - x = (s - x) - u := by ring
  rw [habs, hring]
  rcases le_total (s - x) u with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

/-- The integer one step above a valid significand fails to be valid only at the top
significand `β ^ p - 1`. -/
theorem eq_radix_pow_of_not_lt_abs_succ {m : ℤ} (hm : |m| < (F.radix : ℤ) ^ F.precision)
    (hfit : ¬ |m + 1| < (F.radix : ℤ) ^ F.precision) :
    m = (F.radix : ℤ) ^ F.precision - 1 := by
  have hpow : (2 : ℤ) ≤ (F.radix : ℤ) ^ F.precision := by
    have h1 : (1 : ℤ) < (F.radix : ℤ) ^ F.precision :=
      one_lt_pow₀ (by exact_mod_cast Nat.one_lt_two.trans_le F.two_le_radix)
        (by have := F.two_le_precision; omega)
    omega
  have hmabs : |m| ≤ (F.radix : ℤ) ^ F.precision - 1 := Int.le_sub_one_of_lt hm
  have hmhi : m + 1 ≤ (F.radix : ℤ) ^ F.precision := by
    have hmle : m ≤ |m| := le_abs_self m
    omega
  have hmlo : 1 - (F.radix : ℤ) ^ F.precision ≤ m := by
    have hmge : -|m| ≤ m := neg_abs_le m
    omega
  have habs : (F.radix : ℤ) ^ F.precision ≤ |m + 1| := not_lt.mp hfit
  have hnot : ¬ m + 1 ≤ -((F.radix : ℤ) ^ F.precision) := by omega
  rcases le_total (m + 1) 0 with hnonpos | hnonneg
  · have hle : m + 1 ≤ -((F.radix : ℤ) ^ F.precision) := by
      have habs' : |m + 1| = -(m + 1) := abs_of_nonpos hnonpos
      omega
    exact absurd hle hnot
  · have habs' : |m + 1| = m + 1 := abs_of_nonneg hnonneg
    have hge : (F.radix : ℤ) ^ F.precision ≤ m + 1 := by simpa only [habs'] using habs
    omega

/-- A nearest rounding of an input within range errs by at most half the unit of any
representation of the rounded value. -/
theorem Nearest.abs_sub_le_half_unit (rnd : F.Nearest) {x : ℝ} {m e : ℤ}
    (hx : |x| ≤ F.maxFinite) (hm : F.Valid m e) (hs : F.value m e = rnd.round x) :
    |rnd.round x - x| ≤ (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) / 2 := by
  set s : ℝ := rnd.round x with hsdef
  set u : ℝ := (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) with hudef
  have hu : 0 < u := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hs' : s = (m : ℝ) * u := by rw [← hs, value_def, ← hudef]
  by_contra h
  have herr : u / 2 < |s - x| := lt_of_not_ge h
  have hup : F.value (m + 1) e = s + u := by
    rw [value_def, hs', hudef]
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul]
  have hdown : F.value (m - 1) e = s - u := by
    rw [value_def, hs', hudef]
    simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul]
  rcases lt_trichotomy s x with hlt | heq | hgt
  · have hsx : s ≤ x := hlt.le
    have hd : u / 2 < x - s := by
      have habs : |s - x| = x - s := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      rwa [habs] at herr
    by_cases hfit : |m + 1| < (F.radix : ℤ) ^ F.precision
    · have ht : F.value (m + 1) e ∈ F.numbers := ⟨m + 1, e, ⟨hfit, hm.2.1, hm.2.2⟩, rfl⟩
      have hclose := abs_succ_unit_lt hu hsx hd
      rw [← hup] at hclose
      exact hclose.not_ge (rnd.abs_round_sub_le x ht)
    · have hm' := eq_radix_pow_of_not_lt_abs_succ hm.1 hfit
      rcases eq_or_lt_of_le hm.2.2 with he | he
      · have hsmax : s = F.maxFinite := by rw [← hs, he, hm', maxFinite_def]
        have hxeq : x = F.maxFinite := le_antisymm (le_of_abs_le hx) (hsmax ▸ hsx)
        exact (not_lt_of_ge (div_nonneg hu.le zero_le_two))
          (by simpa only [hsmax, hxeq, sub_self] using hd)
      · have hm1 : m + 1 = (F.radix : ℤ) ^ F.precision := by omega
        have habs : |m + 1| = (F.radix : ℤ) ^ F.precision := by
          rw [hm1, abs_of_nonneg (pow_nonneg (by exact_mod_cast Nat.zero_le _) _)]
        have ht := value_mem_numbers_of_abs_le_radix_pow (m := m + 1) (e := e) hm.2.1 hm.2.2
          habs.le (fun _ ↦ he)
        have hclose := abs_succ_unit_lt hu hsx hd
        rw [← hup] at hclose
        exact hclose.not_ge (rnd.abs_round_sub_le x ht)
  · rw [heq, sub_self, abs_zero] at herr
    exact (lt_irrefl (0 : ℝ)) (lt_of_le_of_lt (div_nonneg hu.le zero_le_two) herr)
  · have hxs : x < s := hgt
    have hd : u / 2 < s - x := by
      have habs : |s - x| = s - x := abs_of_pos (sub_pos.mpr hxs)
      rwa [habs] at herr
    by_cases hfit : |m - 1| < (F.radix : ℤ) ^ F.precision
    · have ht : F.value (m - 1) e ∈ F.numbers := ⟨m - 1, e, ⟨hfit, hm.2.1, hm.2.2⟩, rfl⟩
      have hclose := abs_pred_unit_lt hu hxs.le hd
      rw [← hdown] at hclose
      exact hclose.not_ge (rnd.abs_round_sub_le x ht)
    · have hm' : m = 1 - (F.radix : ℤ) ^ F.precision := by
        have hneg : |-m| < (F.radix : ℤ) ^ F.precision := by rw [abs_neg]; exact hm.1
        have hfit' : ¬ |-m + 1| < (F.radix : ℤ) ^ F.precision := by
          have hring : -m + 1 = -(m - 1) := by ring
          rwa [hring, abs_neg]
        have := eq_radix_pow_of_not_lt_abs_succ hneg hfit'
        omega
      rcases eq_or_lt_of_le hm.2.2 with he | he
      · have hid : 1 - (F.radix : ℤ) ^ F.precision = -((F.radix : ℤ) ^ F.precision - 1) := by
          omega
        have hsmin : s = -F.maxFinite := by
          rw [← hs, he, hm', hid, value_def, maxFinite_def, value_def, Int.cast_neg, neg_mul]
        have hxeq : x = -F.maxFinite :=
          le_antisymm (by linarith [hsmin, hxs]) (neg_le_of_abs_le hx)
        exact (not_lt_of_ge (div_nonneg hu.le zero_le_two))
          (by simpa only [hsmin, hxeq, sub_self] using hd)
      · have hm1 : m - 1 = -((F.radix : ℤ) ^ F.precision) := by omega
        have habs : |m - 1| = (F.radix : ℤ) ^ F.precision := by
          rw [hm1, abs_neg, abs_of_nonneg (pow_nonneg (by exact_mod_cast Nat.zero_le _) _)]
        have ht := value_mem_numbers_of_abs_le_radix_pow (m := m - 1) (e := e) hm.2.1 hm.2.2
          habs.le (fun _ ↦ he)
        have hclose := abs_pred_unit_lt hu hxs.le hd
        rw [← hdown] at hclose
        exact hclose.not_ge (rnd.abs_round_sub_le x ht)

/-- An integer of absolute value at most one half is zero. -/
theorem eq_zero_of_abs_cast_le_half {k : ℤ} (h : |(k : ℝ)| ≤ 1 / 2) : k = 0 := by
  by_contra hk
  have h1 : (1 : ℤ) ≤ |k| := by
    have : 0 < |k| := abs_pos.mpr hk
    omega
  have h1' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
  linarith

/-- A multiple of a positive scale, no larger than half the scale, is zero. -/
theorem eq_zero_of_abs_mul_le_half {k : ℤ} {u : ℝ} (hu : 0 < u)
    (h : |((k : ℤ) : ℝ)| * u ≤ u / 2) : k = 0 := by
  rw [← mul_one_div u 2, mul_comm u ((1 : ℝ) / 2)] at h
  exact eq_zero_of_abs_cast_le_half (le_of_mul_le_mul_right h hu)

/-- Of two nonzero minimal representations, the smaller magnitude has the smaller exponent. -/
theorem minimal_exponent_le_of_abs_le {x y : ℝ} {mx my ex ey : ℤ}
    (_hx : F.Valid mx ex) (hy : F.Valid my ey)
    (hxv : F.value mx ex = x) (hyv : F.value my ey = y)
    (hnorm : F.minNormal ≤ |x| → (F.radix : ℤ) ^ (F.precision - 1) ≤ |mx|)
    (hsub : |x| < F.minNormal → ex = F.emin ∧ |mx| < (F.radix : ℤ) ^ (F.precision - 1))
    (hle : |x| ≤ |y|) : ex ≤ ey := by
  by_contra hlt
  have hlt' : ey < ex := by omega
  have hxbig : F.minNormal ≤ |x| := by
    by_contra hsmall
    have hex : ex = F.emin := (hsub (lt_of_not_ge hsmall)).1
    exact (hex ▸ hlt').not_ge hy.2.1
  have hxlo := F.radix_zpow_le_abs_value (e := ex) (hnorm hxbig)
  rw [hxv] at hxlo
  have hyhi := F.abs_value_lt_radix_zpow_succ hy
  rw [hyv] at hyhi
  have hpow : (F.radix : ℝ) ^ (ey + 1) ≤ (F.radix : ℝ) ^ ex :=
    zpow_le_zpow_right₀ F.one_lt_radix.le (by omega)
  exact hle.not_gt (hyhi.trans_le (hpow.trans hxlo))

/-- The rounding error of a sum of two format numbers, within range, is a format number. -/
theorem add_sub_round_mem_numbers_of_le (rnd : F.Nearest) {a b : ℝ}
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hrange : |a + b| ≤ F.maxFinite)
    (hab : |b| ≤ |a|) : a + b - rnd.round (a + b) ∈ F.numbers := by
  by_cases hb0 : b = 0
  · have ha0 : rnd.round a = a := rnd.round_eq_of_mem ha
    simpa only [hb0, add_zero, ha0, sub_self] using F.zero_mem_numbers
  by_cases ha0 : a = 0
  · have hb' : b = 0 := by
      have : |b| ≤ 0 := by simpa only [ha0, abs_zero] using hab
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    exact absurd hb' hb0
  obtain ⟨mb, eb, hvb, hbv, -, hnormb, hsubb⟩ := F.exists_minimal_exponent hb hb0
  obtain ⟨ma, ea, _hva, hav, -, -, -⟩ := F.exists_minimal_exponent ha ha0
  have heb : eb ≤ ea :=
    F.minimal_exponent_le_of_abs_le hvb _hva hbv hav hnormb hsubb hab
  set s : ℝ := rnd.round (a + b) with hsdef
  set u : ℝ := (F.radix : ℝ) ^ (eb - (F.precision : ℤ) + 1) with hudef
  have hu : 0 < u := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hb_u : b = (mb : ℝ) * u := by rw [← hbv, value_def, ← hudef]
  have ha_u : a = ((ma * (F.radix : ℤ) ^ (ea - eb).toNat : ℤ) : ℝ) * u := by
    rw [← hav, F.value_eq_value_of_le heb, value_def, ← hudef]
  by_cases hs0 : s = 0
  · have hzero : F.Valid 0 F.emin :=
      ⟨by simpa only [abs_zero] using
          (pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) F.precision),
        le_rfl, F.emin_le_emax⟩
    have hhalf := rnd.abs_sub_le_half_unit hrange hzero
      (by rw [value_def, Int.cast_zero, zero_mul, ← hsdef, hs0])
    have habs : |a + b| ≤ F.spacing / 2 := by
      rw [← hsdef, hs0, zero_sub, abs_neg, ← spacing_def] at hhalf
      exact hhalf
    obtain ⟨k₁, hk₁⟩ := F.numbers_subset_range_mul_spacing ha
    obtain ⟨k₂, hk₂⟩ := F.numbers_subset_range_mul_spacing hb
    have hsum : a + b = ((k₁ + k₂ : ℤ) : ℝ) * F.spacing := by
      rw [← hk₁, ← hk₂, ← add_mul, Int.cast_add]
    have hcoeff : |((k₁ + k₂ : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hsum, abs_mul, abs_of_pos F.spacing_pos] at habs
      rw [← mul_one_div F.spacing 2, mul_comm F.spacing ((1 : ℝ) / 2)] at habs
      exact le_of_mul_le_mul_right habs F.spacing_pos
    have hk : k₁ + k₂ = 0 := eq_zero_of_abs_cast_le_half hcoeff
    have herr0 : a + b - rnd.round (a + b) = 0 := by
      rw [← hsdef, hs0, hsum, hk, Int.cast_zero, zero_mul, sub_zero]
    rw [herr0]
    exact zero_mem_numbers
  · obtain ⟨ms, es, hvs, hsv, -, -, -⟩ :=
      F.exists_minimal_exponent (rnd.round_mem (a + b)) (by rwa [← hsdef])
    have hhalf := rnd.abs_sub_le_half_unit hrange hvs (hsv.trans hsdef.symm)
    rcases lt_or_ge es eb with hes | hes
    · have hea : es ≤ ea := hes.le.trans heb
      let Ka := ma * (F.radix : ℤ) ^ (ea - es).toNat
      let Kb := mb * (F.radix : ℤ) ^ (eb - es).toNat
      set uf : ℝ := (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) with hufdef
      have huf : 0 < uf := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
      have hae : a = ((Ka : ℤ) : ℝ) * uf := by
        rw [← hav, F.value_eq_value_of_le hea, value_def, ← hufdef]
      have hbe : b = ((Kb : ℤ) : ℝ) * uf := by
        rw [← hbv, F.value_eq_value_of_le hes.le, value_def, ← hufdef]
      have hse : s = (ms : ℝ) * uf := by rw [hsdef, ← hsv, value_def, ← hufdef]
      have hlin : a + b - s = ((Ka + Kb - ms : ℤ) : ℝ) * uf := by
        rw [hae, hbe, hse]; push_cast; ring
      have herr : |((Ka + Kb - ms : ℤ) : ℝ) * uf| ≤ uf / 2 := by
        rw [← hlin, abs_sub_comm]; exact hhalf
      have hk0 : Ka + Kb - ms = 0 := by
        rw [abs_mul, abs_of_pos huf, ← mul_one_div, mul_comm uf ((1 : ℝ) / 2)] at herr
        exact eq_zero_of_abs_cast_le_half (le_of_mul_le_mul_right herr huf)
      have herr0 : a + b - rnd.round (a + b) = 0 := by
        rw [← hsdef, hlin, hk0, Int.cast_zero, zero_mul]
      rw [herr0]
      exact zero_mem_numbers
    · let Ka := ma * (F.radix : ℤ) ^ (ea - eb).toNat
      let Ks := ms * (F.radix : ℤ) ^ (es - eb).toNat
      have hae : a = ((Ka : ℤ) : ℝ) * u := ha_u
      have hse : s = ((Ks : ℤ) : ℝ) * u := by
        rw [hsdef, ← hsv, F.value_eq_value_of_le hes, value_def, ← hudef]
      let Z := Ka + mb - Ks
      have herrZ : a + b - s = ((Z : ℤ) : ℝ) * u := by
        rw [hae, hb_u, hse]; dsimp only [Z]; push_cast; ring
      have hZle : |(Z : ℝ)| ≤ |(mb : ℝ)| := by
        have hle := rnd.abs_round_sub_le (a + b) ha
        rw [← hsdef, abs_sub_comm] at hle
        have hsub : a - (a + b) = -b := by ring
        rw [herrZ, abs_mul, abs_of_pos hu] at hle
        rw [hsub, abs_neg, hb_u, abs_mul, abs_of_pos hu] at hle
        exact le_of_mul_le_mul_right hle hu
      have hZ : |Z| ≤ |mb| := by exact_mod_cast hZle
      have hZmem : F.value Z eb ∈ F.numbers :=
        ⟨Z, eb, ⟨hZ.trans_lt hvb.1, hvb.2⟩, rfl⟩
      rw [herrZ, hudef, ← value_def]
      exact hZmem

/-- The rounding error of a sum of two format numbers, within range, is a format number. -/
theorem add_sub_round_mem_numbers (rnd : F.Nearest) {a b : ℝ}
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hrange : |a + b| ≤ F.maxFinite) :
    a + b - rnd.round (a + b) ∈ F.numbers := by
  rcases le_total |b| |a| with hab | hab
  · exact F.add_sub_round_mem_numbers_of_le rnd ha hb hrange hab
  · simpa only [add_comm] using F.add_sub_round_mem_numbers_of_le rnd hb ha
      (by simpa only [add_comm] using hrange) hab

/-- The minimal exponent of a rounded sum is at most one more than an exponent of the
larger summand. -/
theorem minimal_exponent_round_add_le (rnd : F.Nearest) {a b : ℝ} {ma ea ms es : ℤ}
    (hab : |b| ≤ |a|) (hva : F.Valid ma ea) (hav : F.value ma ea = a)
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (a + b))
    (hs_norm : F.minNormal ≤ |rnd.round (a + b)| →
      (F.radix : ℤ) ^ (F.precision - 1) ≤ |ms|)
    (hs_sub : |rnd.round (a + b)| < F.minNormal →
      es = F.emin ∧ |ms| < (F.radix : ℤ) ^ (F.precision - 1)) :
    es ≤ ea + 1 := by
  set s : ℝ := rnd.round (a + b) with hsdef
  by_contra hlt
  have hlt' : ea + 2 ≤ es := by omega
  have hemin : F.emin ≤ ea := hva.2.1
  have hemax : es ≤ F.emax := hvs.2.2
  have hsbig : F.minNormal ≤ |s| := by
    by_contra hsmall
    have heq : es = F.emin := (hs_sub (lt_of_not_ge hsmall)).1
    rw [heq] at hlt'
    omega
  have hslo := F.radix_zpow_le_abs_value (e := es) (hs_norm hsbig)
  rw [hsv] at hslo
  have hpow : (F.radix : ℝ) ^ (ea + 2) ≤ (F.radix : ℝ) ^ es :=
    zpow_le_zpow_right₀ F.one_lt_radix.le hlt'
  let M : ℤ := (F.radix : ℤ) ^ F.precision - 1
  let V : ℝ := F.value M (ea + 1)
  have hVmem : V ∈ F.numbers := by
    refine ⟨M, ea + 1, ⟨?_, by omega, by omega⟩, rfl⟩
    have h1 : 1 ≤ (F.radix : ℤ) ^ F.precision :=
      le_of_lt (one_lt_pow₀ (by exact_mod_cast Nat.one_lt_two.trans_le F.two_le_radix)
        (by have := F.two_le_precision; omega))
    have hpos : 0 ≤ M := by dsimp only [M]; omega
    rw [abs_of_nonneg hpos]
    exact sub_lt_self _ one_pos
  have hu : 0 < (F.radix : ℝ) ^ (ea - (F.precision : ℤ) + 1) :=
    zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have haabs : |a| ≤ (M : ℝ) * (F.radix : ℝ) ^ (ea - (F.precision : ℤ) + 1) := by
    rw [← hav, value_def, abs_mul, abs_of_pos hu, ← Int.cast_abs]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Int.le_sub_one_of_lt hva.1 : |ma| ≤ M)) hu.le
  have hVdef : V = (M : ℝ) * (F.radix : ℝ) ^ (ea + 1 - (F.precision : ℤ) + 1) := by
    simp only [V, value_def]
  have hshift : (F.radix : ℝ) ^ (ea + 1 - (F.precision : ℤ) + 1) =
      (F.radix : ℝ) * (F.radix : ℝ) ^ (ea - (F.precision : ℤ) + 1) := by
    rw [show ea + 1 - (F.precision : ℤ) + 1 = 1 + (ea - (F.precision : ℤ) + 1) by omega,
      zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne', zpow_one]
  have h2a : 2 * |a| ≤ V := by
    rw [hVdef, hshift, mul_left_comm]
    have hβ : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
    have hmul : 2 * |a| ≤ F.radix * |a| :=
      mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
    have hscale : F.radix * |a| ≤ F.radix * ((M : ℝ) *
        (F.radix : ℝ) ^ (ea - (F.precision : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_left haabs (by positivity)
    linarith
  have hVpow : V < (F.radix : ℝ) ^ (ea + 2) := by
    rw [hVdef]
    have hlt : (M : ℝ) < (F.radix : ℝ) ^ F.precision := by
      exact_mod_cast sub_lt_self ((F.radix : ℤ) ^ F.precision) one_pos
    have hposp := zpow_pos (zero_lt_one.trans F.one_lt_radix)
      (ea + 1 - (F.precision : ℤ) + 1)
    calc
      _ < (F.radix : ℝ) ^ F.precision *
          (F.radix : ℝ) ^ (ea + 1 - (F.precision : ℤ) + 1) :=
        mul_lt_mul_of_pos_right hlt hposp
      _ = (F.radix : ℝ) ^ (ea + 2) := by
        rw [← zpow_natCast, ← zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne']
        congr 1
        omega
  have hclose {t : ℝ} (ht : t ∈ F.numbers)
      (hdist : |t - (a + b)| < |s - (a + b)|) : False := by
    have hle := rnd.abs_round_sub_le (a + b) ht
    rw [← hsdef] at hle
    exact hdist.not_ge hle
  rcases le_total 0 a with ha0 | ha0
  · have hbnd := abs_le.mp hab
    rw [abs_of_nonneg ha0] at hbnd
    have hsumlo : 0 ≤ a + b := by linarith [hbnd.1]
    have hsumhi : a + b ≤ V := by
      have htwo : a + b ≤ 2 * a := by linarith [hbnd.2]
      rw [abs_of_nonneg ha0] at h2a
      linarith
    have hsnonneg : 0 ≤ s := by
      by_contra hs
      apply hclose zero_mem_numbers
      rw [zero_sub, abs_neg, abs_of_nonneg hsumlo,
        abs_of_neg (by linarith : s - (a + b) < 0)]
      linarith
    have hsle : s ≤ V := by
      by_contra hs
      apply hclose hVmem
      rw [abs_of_nonneg (sub_nonneg.mpr hsumhi),
        abs_of_pos (by linarith : 0 < s - (a + b))]
      linarith
    have hsabs : |s| ≤ V := by rwa [abs_of_nonneg hsnonneg]
    exact (hsabs.trans_lt hVpow).not_ge (hpow.trans hslo)
  · rcases eq_or_lt_of_le ha0 with h0 | hneg
    · have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [h0] using hab) (abs_nonneg _))
      have hs0 : s = 0 := by
        rw [hsdef, h0, hb0, add_zero, rnd.round_eq_of_mem zero_mem_numbers]
      have hpos : (0 : ℝ) < F.minNormal := by
        rw [minNormal_def]
        exact zpow_pos (zero_lt_one.trans F.one_lt_radix) _
      exact hpos.not_ge (by simpa only [hs0, abs_zero, minNormal_def] using hsbig)
    · have hbnd := abs_le.mp hab
      rw [abs_of_neg hneg, neg_neg] at hbnd
      have hsumhi : a + b ≤ 0 := by linarith [hbnd.2]
      have hsumlo : -V ≤ a + b := by
        have htwo : 2 * a ≤ a + b := by linarith [hbnd.1]
        rw [abs_of_neg hneg] at h2a
        linarith
      have hsnonpos : s ≤ 0 := by
        by_contra hs
        apply hclose zero_mem_numbers
        rw [zero_sub, abs_neg, abs_of_nonpos hsumhi,
          abs_of_pos (by linarith : 0 < s - (a + b))]
        linarith
      have hsge : -V ≤ s := by
        by_contra hs
        apply hclose (F.neg_mem_numbers_iff.mpr hVmem)
        rw [abs_of_nonpos (by linarith : -V - (a + b) ≤ 0),
          abs_of_neg (by linarith : s - (a + b) < 0)]
        linarith
      have hsabs : |s| ≤ V := by rw [abs_of_nonpos hsnonpos]; linarith
      exact (hsabs.trans_lt hVpow).not_ge (hpow.trans hslo)

/-- Under the Fast2Sum hypotheses, `∘(a + b) - a` is a format number. -/
theorem fastTwoSum_sub_mem (rnd : F.Nearest) {a b : ℝ}
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hβ : F.radix ≤ 3)
    (hab : |b| ≤ |a|) (hrange : |a + b| ≤ F.maxFinite) :
    rnd.round (a + b) - a ∈ F.numbers := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa [ha0] using hab) (abs_nonneg _))
    rw [ha0, hb0, add_zero, rnd.round_eq_of_mem zero_mem_numbers, sub_self]
    exact zero_mem_numbers
  by_cases hb0 : b = 0
  · rw [hb0, add_zero, rnd.round_eq_of_mem ha, sub_self]
    exact zero_mem_numbers
  set s : ℝ := rnd.round (a + b) with hsdef
  by_cases hs0 : s = 0
  · rw [hs0, zero_sub]
    exact (F.neg_mem_numbers_iff).mpr ha
  obtain ⟨mb, eb, hvb, hbv, -, hnormb, hsubb⟩ := F.exists_minimal_exponent hb hb0
  obtain ⟨ma, ea, hva, hav, -, -, -⟩ := F.exists_minimal_exponent ha ha0
  obtain ⟨ms, es, hvs, hsv, -, hnorms, hsubs⟩ :=
    F.exists_minimal_exponent (rnd.round_mem (a + b)) (by rwa [← hsdef])
  have heb : eb ≤ ea :=
    F.minimal_exponent_le_of_abs_le hvb hva hbv hav hnormb hsubb hab
  have hesle : es ≤ ea + 1 :=
    F.minimal_exponent_round_add_le rnd hab hva hav hvs hsv hnorms hsubs
  have hhalf := rnd.abs_sub_le_half_unit hrange hvs hsv
  by_cases hseb : es ≤ eb
  · let Ka := ma * (F.radix : ℤ) ^ (ea - es).toNat
    let Kb := mb * (F.radix : ℤ) ^ (eb - es).toNat
    set uf : ℝ := (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) with hufdef
    have huf : 0 < uf := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
    have hae : a = ((Ka : ℤ) : ℝ) * uf := by
      rw [← hav, F.value_eq_value_of_le (hseb.trans heb), value_def, ← hufdef]
    have hbe : b = ((Kb : ℤ) : ℝ) * uf := by
      rw [← hbv, F.value_eq_value_of_le hseb, value_def, ← hufdef]
    have hse : s = (ms : ℝ) * uf := by rw [hsdef, ← hsv, value_def, ← hufdef]
    have hk0 : Ka + Kb - ms = 0 := by
      have hlin : a + b - s = (((Ka + Kb - ms : ℤ) : ℝ)) * uf := by
        rw [hae, hbe, hse]; push_cast; ring
      rw [abs_sub_comm, ← hsdef, hlin, abs_mul, abs_of_pos huf] at hhalf
      exact eq_zero_of_abs_mul_le_half huf hhalf
    have hs_eq : s = a + b := by
      have hlin0 : a + b - s = 0 := by
        have hlin : a + b - s = (((Ka + Kb - ms : ℤ) : ℝ)) * uf := by
          rw [hae, hbe, hse]; push_cast; ring
        rw [hlin, hk0, Int.cast_zero, zero_mul]
      exact (eq_of_sub_eq_zero hlin0).symm
    have : s - a = b := by rw [hs_eq]; ring
    rw [this]
    exact hb
  · by_cases hea : es ≤ ea
    · have heb' : eb < es := lt_of_not_ge hseb
      let Ka := ma * (F.radix : ℤ) ^ (ea - es).toNat
      let K := ms - Ka
      set uf : ℝ := (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) with hufdef
      have huf : 0 < uf := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
      have hae : a = ((Ka : ℤ) : ℝ) * uf := by
        rw [← hav, F.value_eq_value_of_le hea, value_def, ← hufdef]
      have hse : s = (ms : ℝ) * uf := by rw [hsdef, ← hsv, value_def, ← hufdef]
      have hbdiv : b = (mb : ℝ) * (F.radix : ℝ) ^ (eb - es) * uf := by
        rw [← hbv, value_def]
        have hexp : eb - (F.precision : ℤ) + 1 =
            (eb - es) + (es - (F.precision : ℤ) + 1) := by omega
        rw [hexp, zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne', ← hufdef, mul_assoc]
      have hsa : s - a = ((K : ℤ) : ℝ) * uf := by
        rw [hse, hae]; dsimp only [K]; push_cast; ring
      have hcoeff : |(K : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - es)| ≤ 1 / 2 := by
        have hlin : s - (a + b) =
            ((K : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - es)) * uf := by
          calc
            s - (a + b) = (s - a) - b := by ring
            _ = ((K : ℝ) * uf) - ((mb : ℝ) * (F.radix : ℝ) ^ (eb - es) * uf) := by
              rw [hsa, hbdiv]
            _ = ((K : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - es)) * uf := by ring
        rw [← hsdef, hlin, abs_mul, abs_of_pos huf, ← mul_one_div uf 2,
          mul_comm uf ((1 : ℝ) / 2)] at hhalf
        exact le_of_mul_le_mul_right hhalf huf
      have hpow : (F.radix : ℝ) ^ (eb - es) ≤ (F.radix : ℝ)⁻¹ := by
        have hleδ : eb - es ≤ -1 := by omega
        simpa only [zpow_neg_one] using
          zpow_le_zpow_right₀ (by exact_mod_cast one_le_two.trans F.two_le_radix) hleδ
      have habsK : |(K : ℝ)| ≤ |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - es) + 1 / 2 := by
        have hmul : |(mb : ℝ) * (F.radix : ℝ) ^ (eb - es)| =
            |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - es) := by
          rw [abs_mul, abs_of_pos (zpow_pos (zero_lt_one.trans F.one_lt_radix) _)]
        calc
          |(K : ℝ)| = |((K : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - es)) +
              (mb : ℝ) * (F.radix : ℝ) ^ (eb - es)| := by ring
          _ ≤ |((K : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - es))| +
              |(mb : ℝ) * (F.radix : ℝ) ^ (eb - es)| := abs_add_le _ _
          _ ≤ 1 / 2 + |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - es) := by
            rw [hmul]; linarith [hcoeff]
          _ = |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - es) + 1 / 2 := by ring
      have hmb : |(mb : ℝ)| ≤ (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) := by
        exact_mod_cast Int.le_sub_one_of_lt hvb.1
      have hstep : |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - es) ≤
          (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) * (F.radix : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg (mb : ℝ))).trans
          (mul_le_mul_of_nonneg_right hmb (inv_nonneg.mpr (by positivity)))
      have hdiv : (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) * (F.radix : ℝ)⁻¹ <
          (F.radix : ℝ) ^ (F.precision - 1) := by
        have hcast : (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) =
            (F.radix : ℝ) ^ F.precision - 1 := by
          rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one]
        rw [hcast]
        have hr : 0 < (F.radix : ℝ) := zero_lt_one.trans F.one_lt_radix
        have hp : F.precision = F.precision - 1 + 1 := by
          have := F.two_le_precision; omega
        have hpow : (F.radix : ℝ) ^ F.precision =
            (F.radix : ℝ) ^ (F.precision - 1) * F.radix := by
          conv_lhs => rw [hp]
          rw [pow_succ]
        have hlt : (F.radix : ℝ) ^ F.precision - 1 <
            (F.radix : ℝ) ^ (F.precision - 1) * F.radix := by
          rw [hpow]; exact sub_lt_self _ one_pos
        calc
          ((F.radix : ℝ) ^ F.precision - 1) * (F.radix : ℝ)⁻¹
            < ((F.radix : ℝ) ^ (F.precision - 1) * F.radix) * (F.radix : ℝ)⁻¹ :=
              mul_lt_mul_of_pos_right hlt (inv_pos.mpr hr)
          _ = (F.radix : ℝ) ^ (F.precision - 1) := by
              rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      have hKreal : |(K : ℝ)| < (F.radix : ℝ) ^ (F.precision - 1) + 1 / 2 := by
        linarith
      have hKint : |K| ≤ (F.radix : ℤ) ^ (F.precision - 1) := by
        by_contra h
        have hge : (F.radix : ℤ) ^ (F.precision - 1) + 1 ≤ |K| := by omega
        have hge' : (F.radix : ℝ) ^ (F.precision - 1) + 1 ≤ |(K : ℝ)| := by
          exact_mod_cast hge
        linarith
      have hltβ : (F.radix : ℤ) ^ (F.precision - 1) < (F.radix : ℤ) ^ F.precision :=
        pow_lt_pow_right₀ (by exact_mod_cast Nat.one_lt_two.trans_le F.two_le_radix)
          (by have := F.two_le_precision; omega)
      have hval : s - a = F.value K es := by rw [hsa, value_def, ← hufdef]
      rw [hval]
      exact ⟨K, es, ⟨hKint.trans_lt hltβ, hvb.2.1.trans heb'.le, hvs.2.2⟩, rfl⟩
    · have heq : es = ea + 1 := by omega
      let μ : ℤ := (F.radix : ℤ) * ms - ma
      set u : ℝ := (F.radix : ℝ) ^ (ea - (F.precision : ℤ) + 1) with hudef
      have hu : 0 < u := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
      have hae : a = (ma : ℝ) * u := by rw [← hav, value_def, ← hudef]
      have hse : s = (ms : ℝ) * (F.radix : ℝ) * u := by
        rw [hsdef, ← hsv, value_def]
        have hexp : es - (F.precision : ℤ) + 1 =
            1 + (ea - (F.precision : ℤ) + 1) := by omega
        rw [hexp, zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne', zpow_one, ← hudef]
        ring
      have hsa : s - a = (μ : ℝ) * u := by
        rw [hse, hae]; dsimp only [μ]; push_cast; ring
      have hbdiv : b = (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea) * u := by
        rw [← hbv, value_def]
        have hexp : eb - (F.precision : ℤ) + 1 =
            (eb - ea) + (ea - (F.precision : ℤ) + 1) := by omega
        rw [hexp, zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne', ← hudef, mul_assoc]
      have hunit : |s - (a + b)| ≤ (F.radix : ℝ) * u / 2 := by
        rw [← hsdef] at hhalf
        have hexp : (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) = (F.radix : ℝ) * u := by
          rw [heq, show ea + 1 - (F.precision : ℤ) + 1 =
              1 + (ea - (F.precision : ℤ) + 1) by omega,
            zpow_add₀ (zero_lt_one.trans F.one_lt_radix).ne', zpow_one, ← hudef]
        rwa [hexp] at hhalf
      have hcoeff : |(μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)| ≤
          (F.radix : ℝ) / 2 := by
        have hlin : s - (a + b) =
            ((μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)) * u := by
          calc
            s - (a + b) = (s - a) - b := by ring
            _ = ((μ : ℝ) * u) - ((mb : ℝ) * (F.radix : ℝ) ^ (eb - ea) * u) := by
              rw [hsa, hbdiv]
            _ = ((μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)) * u := by ring
        have hmul : |s - (a + b)| =
            |(μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)| * u := by
          rw [hlin, abs_mul, abs_of_pos hu]
        rw [hmul] at hunit
        have hdiv : (F.radix : ℝ) * u / 2 = ((F.radix : ℝ) / 2) * u := by ring
        rw [hdiv] at hunit
        exact le_of_mul_le_mul_right hunit hu
      have hpow : (F.radix : ℝ) ^ (eb - ea) ≤ 1 := by
        simpa [zpow_zero] using
          zpow_le_zpow_right₀ F.one_lt_radix.le (by omega : eb - ea ≤ 0)
      have hmul : |(mb : ℝ)| * (F.radix : ℝ) ^ (eb - ea) ≤ |(mb : ℝ)| := by
        simpa using mul_le_mul_of_nonneg_left hpow (abs_nonneg (mb : ℝ))
      have hμabs : |(μ : ℝ)| ≤ |(mb : ℝ)| + (F.radix : ℝ) / 2 := by
        calc
          |(μ : ℝ)| = |((μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)) +
              (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)| := by ring
          _ ≤ |((μ : ℝ) - (mb : ℝ) * (F.radix : ℝ) ^ (eb - ea))| +
              |(mb : ℝ) * (F.radix : ℝ) ^ (eb - ea)| := abs_add_le _ _
          _ ≤ (F.radix : ℝ) / 2 + |(mb : ℝ)| := by
            rw [abs_mul, abs_of_pos (zpow_pos (zero_lt_one.trans F.one_lt_radix) _)]
            linarith [hcoeff, hmul]
          _ = |(mb : ℝ)| + (F.radix : ℝ) / 2 := by ring
      have h32 : (F.radix : ℝ) / 2 ≤ 3 / 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hβ) (by norm_num)
      have hμint : |μ| ≤ |mb| + 1 := by
        by_contra h
        have hge : |mb| + 2 ≤ |μ| := by omega
        have hge' : |(mb : ℝ)| + 2 ≤ |(μ : ℝ)| := by exact_mod_cast hge
        linarith [hμabs, h32]
      have hμle : |μ| ≤ (F.radix : ℤ) ^ F.precision := by
        have hmb : |mb| ≤ (F.radix : ℤ) ^ F.precision - 1 := Int.le_sub_one_of_lt hvb.1
        omega
      have hmem := F.value_mem_numbers_of_abs_le_radix_pow (m := μ) (e := ea) hva.2.1
        hva.2.2 hμle (fun _ ↦ lt_of_lt_of_le (lt_add_one ea) (heq.symm ▸ hvs.2.2))
      have hval : s - a = F.value μ ea := by rw [hsa, value_def, ← hudef]
      rw [hval]
      exact hmem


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
  rw [fastTwoSum_def]
  have hsub : rnd.round (a + b) - a ∈ F.numbers :=
    fastTwoSum_sub_mem rnd ha hb hβ hab hrange
  have hz := rnd.round_eq_of_mem hsub
  have herr : b - (rnd.round (a + b) - a) ∈ F.numbers := by
    have heq : b - (rnd.round (a + b) - a) = a + b - rnd.round (a + b) := by ring
    rw [heq]
    exact add_sub_round_mem_numbers rnd ha hb hrange
  rw [hz, rnd.round_eq_of_mem herr]
  ring

/-- The product of two format values is the product significand on the lattice
`e₁ + e₂ - p + 1`. -/
theorem value_mul_value (m₁ m₂ e₁ e₂ : ℤ) :
    F.value m₁ e₁ * F.value m₂ e₂ =
      ((m₁ * m₂ : ℤ) : ℝ) *
        (F.radix : ℝ) ^ (e₁ + e₂ - 2 * (F.precision : ℤ) + 2) := by
  have hr : (F.radix : ℝ) ≠ 0 := (zero_lt_one.trans F.one_lt_radix).ne'
  rw [value_def, value_def, mul_assoc,
    mul_left_comm ((F.radix : ℝ) ^ _) (m₂ : ℝ) ((F.radix : ℝ) ^ _),
    ← mul_assoc, ← Int.cast_mul, ← zpow_add₀ hr]
  refine congrArg (((m₁ * m₂ : ℤ) : ℝ) * ·) (congrArg ((F.radix : ℝ) ^ ·) ?_)
  omega

/-- Moving across a positive gap that exceeds half the gap is strictly closer. -/
theorem abs_closer_of_half_gap {s x pred : ℝ} (hgap : 0 < s - pred) (hx : x < s)
    (herr : (s - pred) / 2 < s - x) : |pred - x| < |s - x| := by
  have hsx : 0 < s - x := by linarith
  rw [abs_of_pos hsx]
  by_cases h : x ≤ pred
  · rw [abs_of_nonneg (by linarith : 0 ≤ pred - x)]
    linarith
  · rw [abs_of_neg (by linarith : pred - x < 0)]
    linarith

/-- A nearest rounding of zero forces a product on the bottom lattice to vanish. -/
theorem mul_eq_zero_of_round_zero (rnd : F.Nearest) {m₁ m₂ e₁ e₂ : ℤ}
    (_h₁ : F.Valid m₁ e₁) (_h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hs0 : rnd.round (F.value m₁ e₁ * F.value m₂ e₂) = 0) :
    F.value m₁ e₁ * F.value m₂ e₂ = 0 := by
  set x : ℝ := F.value m₁ e₁ * F.value m₂ e₂
  have hzero : F.Valid 0 F.emin :=
    ⟨by simpa only [abs_zero] using
        (pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) F.precision),
      le_rfl, F.emin_le_emax⟩
  have hhalf := rnd.abs_sub_le_half_unit hrange hzero
    (by rw [value_def, Int.cast_zero, zero_mul, hs0])
  have habs : |x| ≤ F.spacing / 2 := by
    simpa only [hs0, zero_sub, abs_neg, spacing_def] using hhalf
  set M : ℤ := m₁ * m₂
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπdef
  have hexp : eπ - (F.precision : ℤ) + 1 = e₁ + e₂ - 2 * (F.precision : ℤ) + 2 := by
    rw [heπdef]
    ring
  have hx : x = ((M : ℤ) : ℝ) * (F.radix : ℝ) ^ (eπ - (F.precision : ℤ) + 1) := by
    rw [hexp]
    dsimp only [x, M]
    exact value_mul_value m₁ m₂ e₁ e₂
  by_contra hx0
  have hM : M ≠ 0 := by
    intro hM
    apply hx0
    simp only [hx, hM, Int.cast_zero, zero_mul]
  have hMabs : (1 : ℤ) ≤ |M| := by
    have := abs_pos.mpr hM
    omega
  have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hMabs
  have hu : F.spacing ≤ (F.radix : ℝ) ^ (eπ - (F.precision : ℤ) + 1) := by
    rw [spacing_def, heπdef]
    exact zpow_le_zpow_right₀ F.one_lt_radix.le (by linarith)
  have hxu : (F.radix : ℝ) ^ (eπ - (F.precision : ℤ) + 1) ≤ |x| := by
    rw [hx, abs_mul, abs_of_pos (zpow_pos (zero_lt_one.trans F.one_lt_radix) _)]
    exact le_mul_of_one_le_left (zpow_pos (zero_lt_one.trans F.one_lt_radix) _).le hM1
  linarith [F.spacing_pos]

/-- Below the product lattice, a rounded product agrees with the exact product. -/
theorem mul_sub_round_eq_zero_of_exponent_le (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (_h₁ : F.Valid m₁ e₁) (_h₂ : F.Valid m₂ e₂)
    (_he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hes : es ≤ e₁ + e₂ - (F.precision : ℤ) + 1) :
    F.value m₁ e₁ * F.value m₂ e₂ - rnd.round (F.value m₁ e₁ * F.value m₂ e₂) = 0 := by
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπdef
  set M : ℤ := m₁ * m₂
  set u : ℝ := (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) with hudef
  have hu : 0 < u := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hexp : eπ - (F.precision : ℤ) + 1 = e₁ + e₂ - 2 * (F.precision : ℤ) + 2 := by
    rw [heπdef]
    ring
  have hx0 : F.value M eπ = F.value m₁ e₁ * F.value m₂ e₂ := by
    rw [value_def, hexp]
    exact (value_mul_value m₁ m₂ e₁ e₂).symm
  have hx : F.value m₁ e₁ * F.value m₂ e₂ =
      (((M * (F.radix : ℤ) ^ (eπ - es).toNat : ℤ) : ℝ)) * u := by
    rw [← hx0, F.value_eq_value_of_le (by rwa [heπdef] : es ≤ eπ), value_def, hudef]
  set s : ℝ := rnd.round (F.value m₁ e₁ * F.value m₂ e₂)
  have hs : s = (ms : ℝ) * u := by rw [← hsv, value_def, hudef]
  have hhalf := rnd.abs_sub_le_half_unit hrange hvs hsv
  set K : ℤ := M * (F.radix : ℤ) ^ (eπ - es).toNat
  have hlin : F.value m₁ e₁ * F.value m₂ e₂ - s = (((K - ms : ℤ) : ℝ)) * u := by
    rw [hx, hs, ← sub_mul, ← Int.cast_sub]
  have hk : K - ms = 0 := by
    rw [abs_sub_comm, hlin, abs_mul, abs_of_pos hu, hudef] at hhalf
    exact eq_zero_of_abs_mul_le_half hu hhalf
  rw [hlin, hk, Int.cast_zero, zero_mul]

/-- The integer residual of a product against its rounded value, in product units. -/
theorem mul_residual_coeff (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hgt : e₁ + e₂ - (F.precision : ℤ) + 1 < es) :
    F.value m₁ e₁ * F.value m₂ e₂ - F.value ms es =
      ((m₁ * m₂ - ms * (F.radix : ℤ) ^
          (es - (e₁ + e₂ - (F.precision : ℤ) + 1)).toNat : ℤ) : ℝ) *
        (F.radix : ℝ) ^ (e₁ + e₂ - 2 * (F.precision : ℤ) + 2) ∧
      |((m₁ * m₂ - ms * (F.radix : ℤ) ^
          (es - (e₁ + e₂ - (F.precision : ℤ) + 1)).toNat : ℤ) : ℝ)| ≤
        (F.radix : ℝ) ^ (es - (e₁ + e₂ - (F.precision : ℤ) + 1)) / 2 := by
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπ
  set M : ℤ := m₁ * m₂ with hM
  set d : ℤ := es - eπ with hd
  set k : ℤ := M - ms * (F.radix : ℤ) ^ d.toNat with hkdef
  set uπ : ℝ := (F.radix : ℝ) ^ (eπ - (F.precision : ℤ) + 1) with huπ
  have hr : (F.radix : ℝ) ≠ 0 := (zero_lt_one.trans F.one_lt_radix).ne'
  have hd0 : 0 ≤ d := by rw [hd, heπ]; linarith
  have hu : 0 < uπ := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hexp : eπ - (F.precision : ℤ) + 1 = e₁ + e₂ - 2 * (F.precision : ℤ) + 2 := by
    rw [heπ]; ring
  have hx : F.value m₁ e₁ * F.value m₂ e₂ = ((M : ℤ) : ℝ) * uπ := by
    rw [hM, huπ, hexp]
    exact value_mul_value m₁ m₂ e₁ e₂
  have hs : F.value ms es = (ms : ℝ) * (F.radix : ℝ) ^ d * uπ := by
    rw [value_def, huπ, hd]
    have hsum : es - (F.precision : ℤ) + 1 =
        (es - eπ) + (eπ - (F.precision : ℤ) + 1) := by ring
    rw [hsum, zpow_add₀ hr, mul_assoc]
  have hpow : ((ms * (F.radix : ℤ) ^ d.toNat : ℤ) : ℝ) =
      (ms : ℝ) * (F.radix : ℝ) ^ d := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
      Int.toNat_of_nonneg hd0]
  have hk : F.value m₁ e₁ * F.value m₂ e₂ - F.value ms es = (k : ℝ) * uπ := by
    rw [hx, hs, ← hpow, ← sub_mul, ← Int.cast_sub, hkdef]
  have hhalf := rnd.abs_sub_le_half_unit hrange hvs hsv
  have hunit : (F.radix : ℝ) ^ (es - (F.precision : ℤ) + 1) =
      (F.radix : ℝ) ^ d * uπ := by
    rw [huπ, hd]
    have hsum : es - (F.precision : ℤ) + 1 =
        (es - eπ) + (eπ - (F.precision : ℤ) + 1) := by ring
    rw [hsum, zpow_add₀ hr]
  have habs : |(k : ℝ)| * uπ ≤ (F.radix : ℝ) ^ d * uπ / 2 := by
    rw [Eq.symm hsv, abs_sub_comm, hk, abs_mul, abs_of_pos hu, hunit] at hhalf
    exact hhalf
  have hdiv : (F.radix : ℝ) ^ d * uπ / 2 = (F.radix : ℝ) ^ d / 2 * uπ := by ring
  have hcoeff : |(k : ℝ)| ≤ (F.radix : ℝ) ^ d / 2 :=
    le_of_mul_le_mul_right (by rwa [hdiv] at habs) hu
  refine ⟨?_, ?_⟩
  · rw [← hexp, ← huπ]
    exact hk
  · exact hcoeff

/-- A product of admissible significands is at most `(β ^ p - 1) ^ 2`. -/
theorem mul_significand_abs_le {m₁ m₂ : ℤ}
    (h₁ : |m₁| < (F.radix : ℤ) ^ F.precision)
    (h₂ : |m₂| < (F.radix : ℤ) ^ F.precision) :
    |m₁ * m₂| ≤ ((F.radix : ℤ) ^ F.precision - 1) ^ 2 := by
  have h1 := Int.le_sub_one_of_lt h₁
  have h2 := Int.le_sub_one_of_lt h₂
  have hb : (0 : ℤ) ≤ (F.radix : ℤ) ^ F.precision - 1 := by
    have hpos : (0 : ℤ) < (F.radix : ℤ) ^ F.precision :=
      pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) _
    omega
  rw [abs_mul, pow_two]
  exact mul_le_mul h1 h2 (abs_nonneg _) hb

/-- `|ms| * u - |M|` is at most the residual, so half a scale leaves `u * (|ms| - 1/2)`. -/
theorem scaled_abs_lower {u ms M : ℝ} (hu : 0 ≤ u) (hdiff : |M - ms * u| ≤ u / 2) :
    u * (|ms| - 1 / 2) ≤ |M| := by
  have hsub : |ms| * u ≤ |M| + |M - ms * u| := by
    have habs : |ms| * u = |ms * u| := by rw [abs_mul, abs_of_nonneg hu]
    have htri : |ms * u| ≤ |M| + |M - ms * u| := by
      have h := abs_sub_le (ms * u) M (0 : ℝ)
      rwa [sub_zero, sub_zero, abs_sub_comm, add_comm] at h
    rw [habs]
    exact htri
  have hle : |ms| * u - u / 2 ≤ |M| := by
    linarith [hsub, hdiff]
  have hre : u * (|ms| - 1 / 2) = |ms| * u - u / 2 := by ring
  rw [hre]
  exact hle

/-- The gap from `β ^ es` down to the predecessor in the previous binade. -/
theorem minSignificand_pred_gap (es : ℤ) :
    (F.radix : ℝ) ^ es - F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1) =
      (F.radix : ℝ) ^ (es - (F.precision : ℤ)) := by
  have hr := (zero_lt_one.trans F.one_lt_radix).ne'
  have hpow : (((F.radix : ℤ) ^ F.precision - 1 : ℤ) : ℝ) =
      (F.radix : ℝ) ^ F.precision - 1 := by
    rw [Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast]
  rw [value_def, hpow]
  have hexp : es - 1 - (F.precision : ℤ) + 1 = es - (F.precision : ℤ) := by ring
  rw [hexp]
  have hs : (F.radix : ℝ) ^ es =
      (F.radix : ℝ) ^ F.precision * (F.radix : ℝ) ^ (es - (F.precision : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hr]
    congr 1
    omega
  rw [hs, ← sub_mul]
  have hcoe : (F.radix : ℝ) ^ F.precision - ((F.radix : ℝ) ^ F.precision - 1) = 1 := by
    ring
  rw [hcoe, one_mul]

/-- The predecessor of a positive binade endpoint is a format number below the top exponent. -/
theorem pred_pow_mem {es : ℤ} (helo : F.emin ≤ es - 1) (hehi : es ≤ F.emax) :
    F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1) ∈ F.numbers := by
  have hpos : (0 : ℤ) ≤ (F.radix : ℤ) ^ F.precision - 1 := by
    have hlt : (0 : ℤ) < (F.radix : ℤ) ^ F.precision :=
      pow_pos (by exact_mod_cast zero_lt_two.trans_le F.two_le_radix) _
    omega
  exact ⟨_, _, ⟨by rw [abs_of_nonneg hpos]; omega, helo, by omega⟩, rfl⟩

/-- Twice a normalized power exceeds the squared predecessor. -/
theorem two_pow_sub_one_gt_half :
    (F.radix : ℝ) ^ F.precision / 2 < 2 * (F.radix : ℝ) ^ F.precision - 1 := by
  have ht : (2 : ℝ) ≤ (F.radix : ℝ) ^ F.precision := by
    have hβ : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
    have h1 : (1 : ℝ) ≤ F.radix := by
      exact_mod_cast Nat.one_lt_two.le.trans F.two_le_radix
    calc
      (2 : ℝ) ≤ F.radix := hβ
      _ = F.radix ^ 1 := (pow_one _).symm
      _ ≤ F.radix ^ F.precision :=
        pow_le_pow_right₀ h1 (by have := F.two_le_precision; omega)
  linarith

/-- `(β ^ p - 1) ^ 2` lies strictly below `β ^ (2p + 1) - β ^ (p + 2) / 2`. -/
theorem pred_sq_lt_far_binade {β p : ℕ} (hβ : 2 ≤ β) (hp : 2 ≤ p) :
    (((β : ℤ) ^ p - 1) ^ 2 : ℝ) <
      (β : ℝ) ^ (2 * p + 1) - (β : ℝ) ^ (p + 2) / 2 := by
  have hβr : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  set t : ℝ := (β : ℝ) ^ p
  have h1 : (1 : ℝ) ≤ β := by exact_mod_cast Nat.one_lt_two.le.trans hβ
  have htlo : (2 : ℝ) ≤ t := by
    calc
      (2 : ℝ) ≤ β := hβr
      _ = β ^ 1 := (pow_one _).symm
      _ ≤ β ^ p := pow_le_pow_right₀ h1 (by omega)
      _ = t := rfl
  have htβ : (β : ℝ) ^ 2 ≤ t := pow_le_pow_right₀ h1 hp
  have hcast : (((β : ℤ) ^ p - 1) ^ 2 : ℝ) = (t - 1) ^ 2 := by
    rw [Int.cast_natCast]
  have hsq : (t - 1) ^ 2 = t ^ 2 - 2 * t + 1 := by ring
  have ht2 : t ^ 2 = (β : ℝ) ^ (2 * p) := by
    rw [← pow_mul]
    congr 1
    ring
  have htop : (β : ℝ) ^ (2 * p + 1) = β * t ^ 2 := by
    rw [pow_succ, ht2]
    ring
  have hmid : (β : ℝ) ^ (p + 2) = β ^ 2 * t := by
    rw [(by ring : p + 2 = 2 + p), pow_add]
  rw [hcast, hsq, htop, hmid]
  have hnn : (0 : ℝ) ≤ (β - 1) * t := by
    exact mul_nonneg (by linarith) (by positivity)
  have hlow : (β - 1) * β ^ 2 * t ≤ (β - 1) * t ^ 2 := by
    have hmul : β ^ 2 * ((β - 1) * t) ≤ t * ((β - 1) * t) :=
      mul_le_mul_of_nonneg_right htβ hnn
    linarith
  have hc : (4 : ℝ) ≤ (β - 1) * β ^ 2 + 2 - β ^ 2 / 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ β - 3 / 2 := by linarith
    have hsqβ : (4 : ℝ) ≤ β * β := by
      have : (2 : ℝ) * 2 ≤ β * β := mul_le_mul hβr hβr zero_le_two (by positivity)
      linarith
    have hprod : (2 : ℝ) ≤ (β * β) * (β - 3 / 2) := by
      have : (4 : ℝ) * (1 / 2) ≤ (β * β) * (β - 3 / 2) :=
        mul_le_mul hsqβ hhalf (by positivity) (by positivity)
      linarith
    have hpow2 : (β : ℝ) ^ 2 = β * β := by ring
    rw [hpow2]
    linarith
  have htail : 0 < t * ((β - 1) * β ^ 2 + 2 - β ^ 2 / 2) - 1 := by
    have htc : (2 : ℝ) * 4 ≤ t * ((β - 1) * β ^ 2 + 2 - β ^ 2 / 2) :=
      mul_le_mul htlo hc (by positivity) (by positivity)
    linarith
  linarith

/-- A binade endpoint is not nearest when the previous-binade predecessor is strictly closer. -/
theorem round_pow_pred_false (rnd : F.Nearest) {x : ℝ} {es : ℤ}
    (helo : F.emin ≤ es - 1) (hehi : es ≤ F.emax)
    (hs : rnd.round x = (F.radix : ℝ) ^ es)
    (herr : ((F.radix : ℝ) ^ es -
      F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1)) / 2 <
      (F.radix : ℝ) ^ es - x) : False := by
  have hpred := pred_pow_mem (F := F) helo hehi
  have hgap : 0 < (F.radix : ℝ) ^ es -
      F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1) := by
    rw [minSignificand_pred_gap]
    exact zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hx : x < (F.radix : ℝ) ^ es := by linarith
  have hclose := abs_closer_of_half_gap hgap hx herr
  have hle := rnd.abs_round_sub_le x hpred
  rw [hs] at hle
  exact hclose.not_ge hle

/-- The negative binade endpoint is not nearest when its successor toward zero is closer. -/
theorem round_neg_pow_pred_false (rnd : F.Nearest) {x : ℝ} {es : ℤ}
    (helo : F.emin ≤ es - 1) (hehi : es ≤ F.emax)
    (hs : rnd.round x = - (F.radix : ℝ) ^ es)
    (herr : ((F.radix : ℝ) ^ es -
      F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1)) / 2 <
      x - (- (F.radix : ℝ) ^ es)) : False := by
  set pred : ℝ := F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1)
  have hpred := pred_pow_mem (F := F) helo hehi
  have hgap : 0 < (F.radix : ℝ) ^ es - pred := by
    rw [minSignificand_pred_gap]
    exact zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hx : -x < (F.radix : ℝ) ^ es := by
    have herr' : ((F.radix : ℝ) ^ es - pred) / 2 < x - (- (F.radix : ℝ) ^ es) := by
      simpa only [pred] using herr
    linarith
  have hhalf : ((F.radix : ℝ) ^ es - pred) / 2 < (F.radix : ℝ) ^ es - (-x) := by
    linarith
  have hclose := abs_closer_of_half_gap hgap hx hhalf
  have hmem : -pred ∈ F.numbers := F.neg_mem_numbers_iff.mpr hpred
  have hle := rnd.abs_round_sub_le x hmem
  rw [hs] at hle
  have hlt : |-pred - x| < |-(F.radix : ℝ) ^ es - x| := by
    have hneg : |-pred - x| = |pred - (-x)| := by
      rw [(by ring : -pred - x = -(pred + x)), abs_neg,
        (by ring : pred - (-x) = pred + x)]
    have hnegs : |-(F.radix : ℝ) ^ es - x| = |(F.radix : ℝ) ^ es - (-x)| := by
      rw [(by ring : -(F.radix : ℝ) ^ es - x = -((F.radix : ℝ) ^ es + x)), abs_neg,
        (by ring : (F.radix : ℝ) ^ es - (-x) = (F.radix : ℝ) ^ es + x)]
    rw [hneg, hnegs]
    exact hclose
  exact hlt.not_ge hle

/-- A rounded product on a finer lattice errs by at least `(|ms| - 1/2)` product units. -/
theorem mul_scaled_residual_le (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hgt : e₁ + e₂ - (F.precision : ℤ) + 1 < es) :
    (F.radix : ℝ) ^ (es - (e₁ + e₂ - (F.precision : ℤ) + 1)) * (|(ms : ℝ)| - 1 / 2) ≤
      |((m₁ * m₂ : ℤ) : ℝ)| := by
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπ
  set d : ℤ := es - eπ with hd
  set M : ℤ := m₁ * m₂ with hM
  have hfull := mul_residual_coeff rnd hvs hsv hrange hgt
  have hd0 : 0 ≤ d := by rw [hd, heπ]; linarith
  have hpow : ((ms * (F.radix : ℤ) ^ d.toNat : ℤ) : ℝ) =
      (ms : ℝ) * (F.radix : ℝ) ^ d := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, Int.toNat_of_nonneg hd0]
  have hdiff : |((M : ℤ) : ℝ) - (ms : ℝ) * (F.radix : ℝ) ^ d| ≤
      (F.radix : ℝ) ^ d / 2 := by
    have habs := hfull.2
    rw [← heπ, ← hd, ← hM, Int.cast_sub, hpow] at habs
    exact habs
  have hlower := scaled_abs_lower (zpow_pos (zero_lt_one.trans F.one_lt_radix) _).le hdiff
  rw [hd, heπ, hM] at hlower
  exact hlower

/-- A significand past the minimum cannot sit `p + 1` binades above the product lattice. -/
theorem not_mul_wide (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hwide : (F.radix : ℤ) ^ (F.precision - 1) + 1 ≤ |ms|)
    (hgt : e₁ + e₂ - (F.precision : ℤ) + 1 + (F.precision : ℤ) < es) : False := by
  have hlower := mul_scaled_residual_le rnd hvs hsv hrange (by omega)
  have hd : (F.precision : ℤ) + 1 ≤ es - (e₁ + e₂ - (F.precision : ℤ) + 1) := by omega
  have hMle : |((m₁ * m₂ : ℤ) : ℝ)| ≤ (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) := by
    exact_mod_cast mul_significand_abs_le h₁.1 h₂.1
  have hpow : (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) =
      (F.radix : ℝ) ^ (F.precision - 1) := by
    have hc : ((F.precision - 1 : ℕ) : ℤ) = (F.precision : ℤ) - 1 := by
      rw [Nat.cast_sub (by have := F.two_le_precision; omega), Nat.cast_one]
    rw [← hc, zpow_natCast]
  have hms : (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) + 1 / 2 ≤ |(ms : ℝ)| - 1 / 2 := by
    have hcast : (F.radix : ℝ) ^ (F.precision - 1) + 1 ≤ |(ms : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hwide
    rw [hpow]
    linarith
  have hscale : (F.radix : ℝ) ^ ((F.precision : ℤ) + 1) ≤
      (F.radix : ℝ) ^ (es - (e₁ + e₂ - (F.precision : ℤ) + 1)) :=
    zpow_le_zpow_right₀ F.one_lt_radix.le hd
  have hz : (0 : ℝ) ≤ (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) :=
    (zpow_pos (zero_lt_one.trans F.one_lt_radix) _).le
  have hmul := mul_le_mul hscale hms (by linarith [hz])
    (zpow_pos (zero_lt_one.trans F.one_lt_radix) _).le
  have hr0 := (zero_lt_one.trans F.one_lt_radix).ne'
  have hid : (F.radix : ℝ) ^ ((F.precision : ℤ) + 1) *
      ((F.radix : ℝ) ^ ((F.precision : ℤ) - 1) + 1 / 2) =
      (F.radix : ℝ) ^ (2 * F.precision) + (F.radix : ℝ) ^ (F.precision + 1) / 2 := by
    rw [mul_add, ← zpow_add₀ hr0]
    have hexp : (F.precision : ℤ) + 1 + ((F.precision : ℤ) - 1) =
        ((2 * F.precision : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hdiv : (F.radix : ℝ) ^ ((F.precision : ℤ) + 1) * (1 / 2) =
        (F.radix : ℝ) ^ (F.precision + 1) / 2 := by
      rw [(by omega : (F.precision : ℤ) + 1 = ((F.precision + 1 : ℕ) : ℤ)),
        zpow_natCast, mul_one_div]
    rw [hdiv]
  have hcmp : (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) <
      (F.radix : ℝ) ^ (2 * F.precision) + (F.radix : ℝ) ^ (F.precision + 1) / 2 := by
    have hsq : (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) =
        ((F.radix : ℝ) ^ F.precision - 1) ^ 2 := by
      rw [Int.cast_natCast]
    have ht2 : ((F.radix : ℝ) ^ F.precision) ^ 2 = (F.radix : ℝ) ^ (2 * F.precision) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hsq, ← ht2]
    have ht : (2 : ℝ) ≤ (F.radix : ℝ) ^ F.precision := by
      have hβ : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
      have h1 : (1 : ℝ) ≤ F.radix := by
        exact_mod_cast Nat.one_lt_two.le.trans F.two_le_radix
      calc
        (2 : ℝ) ≤ F.radix := hβ
        _ = F.radix ^ 1 := (pow_one _).symm
        _ ≤ F.radix ^ F.precision :=
          pow_le_pow_right₀ h1 (by have := F.two_le_precision; omega)
    have hpos : (0 : ℝ) ≤ (F.radix : ℝ) ^ (F.precision + 1) / 2 :=
      div_nonneg (pow_nonneg (zero_lt_one.trans F.one_lt_radix).le _) zero_le_two
    linarith
  have hleM : (F.radix : ℝ) ^ (2 * F.precision) + (F.radix : ℝ) ^ (F.precision + 1) / 2 ≤
      |((m₁ * m₂ : ℤ) : ℝ)| := by
    rw [← hid]
    exact hmul.trans hlower
  exact (hcmp.trans_le hleM).not_ge hMle

/-- Two or more binades past the limit, even a minimal significand overshoots the product. -/
theorem not_mul_far (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hnorm : (F.radix : ℤ) ^ (F.precision - 1) ≤ |ms|)
    (hfar : e₁ + e₂ + 2 < es) : False := by
  have hgt : e₁ + e₂ - (F.precision : ℤ) + 1 < es := by omega
  have hlower := mul_scaled_residual_le rnd hvs hsv hrange hgt
  have hd : (F.precision : ℤ) + 2 ≤ es - (e₁ + e₂ - (F.precision : ℤ) + 1) := by omega
  have hMle : |((m₁ * m₂ : ℤ) : ℝ)| ≤ (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) := by
    exact_mod_cast mul_significand_abs_le h₁.1 h₂.1
  have hpow : (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) =
      (F.radix : ℝ) ^ (F.precision - 1) := by
    have hc : ((F.precision - 1 : ℕ) : ℤ) = (F.precision : ℤ) - 1 := by
      rw [Nat.cast_sub (by have := F.two_le_precision; omega), Nat.cast_one]
    rw [← hc, zpow_natCast]
  have hms : (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) - 1 / 2 ≤ |(ms : ℝ)| - 1 / 2 := by
    have hcast : (F.radix : ℝ) ^ (F.precision - 1) ≤ |(ms : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hnorm
    rw [hpow]
    linarith
  have hscale : (F.radix : ℝ) ^ ((F.precision : ℤ) + 2) ≤
      (F.radix : ℝ) ^ (es - (e₁ + e₂ - (F.precision : ℤ) + 1)) :=
    zpow_le_zpow_right₀ F.one_lt_radix.le hd
  have hz : (1 : ℝ) ≤ (F.radix : ℝ) ^ ((F.precision : ℤ) - 1) := by
    rw [hpow]
    have hβ : (1 : ℝ) ≤ F.radix := by
      exact_mod_cast Nat.one_lt_two.le.trans F.two_le_radix
    calc
      (1 : ℝ) = F.radix ^ 0 := by rw [pow_zero]
      _ ≤ F.radix ^ (F.precision - 1) :=
        pow_le_pow_right₀ hβ (by have := F.two_le_precision; omega)
  have hmul := mul_le_mul hscale hms (by linarith [hz])
    (zpow_pos (zero_lt_one.trans F.one_lt_radix) _).le
  have hr0 := (zero_lt_one.trans F.one_lt_radix).ne'
  have hid : (F.radix : ℝ) ^ ((F.precision : ℤ) + 2) *
      ((F.radix : ℝ) ^ ((F.precision : ℤ) - 1) - 1 / 2) =
      (F.radix : ℝ) ^ (2 * F.precision + 1) - (F.radix : ℝ) ^ (F.precision + 2) / 2 := by
    rw [mul_sub, ← zpow_add₀ hr0]
    have hexp : (F.precision : ℤ) + 2 + ((F.precision : ℤ) - 1) =
        ((2 * F.precision + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hdiv : (F.radix : ℝ) ^ ((F.precision : ℤ) + 2) * (1 / 2) =
        (F.radix : ℝ) ^ (F.precision + 2) / 2 := by
      rw [(by omega : (F.precision : ℤ) + 2 = ((F.precision + 2 : ℕ) : ℤ)),
        zpow_natCast, mul_one_div]
    rw [hdiv]
  have hcmp := pred_sq_lt_far_binade (β := F.radix) (p := F.precision) F.two_le_radix
    F.two_le_precision
  have hleM : (F.radix : ℝ) ^ (2 * F.precision + 1) - (F.radix : ℝ) ^ (F.precision + 2) / 2 ≤
      |((m₁ * m₂ : ℤ) : ℝ)| := by
    rw [← hid]
    exact hmul.trans hlower
  exact (hcmp.trans_le hleM).not_ge hMle

/-- The minimal significand one binade past the limit has a strictly closer predecessor. -/
theorem not_mul_min_boundary (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂) (hvs : F.Valid ms es)
    (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hms : |ms| = (F.radix : ℤ) ^ (F.precision - 1))
    (hes : es = e₁ + e₂ - (F.precision : ℤ) + 1 + (F.precision : ℤ) + 1) : False := by
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπ
  set M : ℤ := m₁ * m₂
  set uπ : ℝ := (F.radix : ℝ) ^ (eπ - (F.precision : ℤ) + 1) with huπ
  set x : ℝ := F.value m₁ e₁ * F.value m₂ e₂
  have hr := (zero_lt_one.trans F.one_lt_radix).ne'
  have hu : 0 < uπ := zpow_pos (zero_lt_one.trans F.one_lt_radix) _
  have hexp : eπ - (F.precision : ℤ) + 1 = e₁ + e₂ - 2 * (F.precision : ℤ) + 2 := by
    rw [heπ]; ring
  have hx : x = ((M : ℤ) : ℝ) * uπ := by rw [huπ, hexp]; exact value_mul_value m₁ m₂ e₁ e₂
  have hpow : (F.radix : ℝ) ^ es = (F.radix : ℝ) ^ (2 * F.precision) * uπ := by
    rw [huπ, ← zpow_natCast, ← zpow_add₀ hr]
    congr 1
    rw [heπ, hes]
    omega
  have hsq : (F.radix : ℝ) ^ (2 * F.precision) -
      (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) =
      2 * (F.radix : ℝ) ^ F.precision - 1 := by
    have ht2 : ((F.radix : ℝ) ^ F.precision) ^ 2 = (F.radix : ℝ) ^ (2 * F.precision) := by
      rw [← pow_mul]; congr 1; ring
    have hcast : (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) =
        ((F.radix : ℝ) ^ F.precision - 1) ^ 2 := by
      rw [Int.cast_natCast]
    rw [hcast, ← ht2]
    ring
  have hMle : ((M : ℤ) : ℝ) ≤ (((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) := by
    exact_mod_cast (le_abs_self M).trans (mul_significand_abs_le h₁.1 h₂.1)
  have hMge : -(((F.radix : ℤ) ^ F.precision - 1) ^ 2 : ℝ) ≤ ((M : ℤ) : ℝ) := by
    have hMint : -(((F.radix : ℤ) ^ F.precision - 1) ^ 2) ≤ M :=
      (neg_le_neg (mul_significand_abs_le h₁.1 h₂.1)).trans (neg_abs_le M)
    exact_mod_cast hMint
  have helo : F.emin ≤ es - 1 := by rw [hes]; linarith
  have hehi : es ≤ F.emax := hvs.2.2
  have hhalf : (F.radix : ℝ) ^ F.precision * uπ / 2 <
      (2 * (F.radix : ℝ) ^ F.precision - 1) * uπ := by
    have hmul : (F.radix : ℝ) ^ F.precision / 2 * uπ <
        (2 * (F.radix : ℝ) ^ F.precision - 1) * uπ :=
      mul_lt_mul_of_pos_right (two_pow_sub_one_gt_half (F := F)) hu
    rwa [div_mul_eq_mul_div] at hmul
  have hgap := minSignificand_pred_gap (F := F) es
  have hgu : (F.radix : ℝ) ^ (es - (F.precision : ℤ)) =
      (F.radix : ℝ) ^ F.precision * uπ := by
    rw [huπ, ← zpow_natCast, ← zpow_add₀ hr]
    congr 1
    rw [heπ, hes]
    omega
  rcases le_total 0 ms with hpos | hneg
  · have hms' : ms = (F.radix : ℤ) ^ (F.precision - 1) := by
      simpa [abs_of_nonneg hpos] using hms
    have hsval : rnd.round x = (F.radix : ℝ) ^ es := by
      rw [← hsv, hms', F.value_minSignificand]
    have hsx : (2 * (F.radix : ℝ) ^ F.precision - 1) * uπ ≤ (F.radix : ℝ) ^ es - x := by
      rw [hpow, hx, ← sub_mul]
      have hcoef : 2 * (F.radix : ℝ) ^ F.precision - 1 ≤
          (F.radix : ℝ) ^ (2 * F.precision) - (M : ℝ) := by
        rw [← hsq]
        linarith [hMle]
      exact mul_le_mul_of_nonneg_right hcoef hu.le
    have herr : ((F.radix : ℝ) ^ es -
        F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1)) / 2 <
        (F.radix : ℝ) ^ es - x := by
      rw [hgap, hgu]
      linarith
    exact round_pow_pred_false rnd helo hehi hsval herr
  · have hms' : ms = -((F.radix : ℤ) ^ (F.precision - 1)) := by
      have habs : -ms = (F.radix : ℤ) ^ (F.precision - 1) := by
        simpa [abs_of_nonpos hneg] using hms
      omega
    have hsval : rnd.round x = - (F.radix : ℝ) ^ es := by
      have hnegv : F.value (-((F.radix : ℤ) ^ (F.precision - 1))) es =
          -F.value ((F.radix : ℤ) ^ (F.precision - 1)) es := by
        simp only [value_def, Int.cast_neg, neg_mul]
      rw [← hsv, hms', hnegv, F.value_minSignificand]
    have hsx : (2 * (F.radix : ℝ) ^ F.precision - 1) * uπ ≤
        x - (- (F.radix : ℝ) ^ es) := by
      rw [hpow, hx]
      have hcoef : 2 * (F.radix : ℝ) ^ F.precision - 1 ≤
          (M : ℝ) + (F.radix : ℝ) ^ (2 * F.precision) := by
        rw [← hsq]
        linarith [hMge]
      have hmul := mul_le_mul_of_nonneg_right hcoef hu.le
      have hdistrib : ((M : ℝ) + (F.radix : ℝ) ^ (2 * F.precision)) * uπ =
          (M : ℝ) * uπ + (F.radix : ℝ) ^ (2 * F.precision) * uπ := by ring
      rw [hdistrib] at hmul
      linarith
    have herr : ((F.radix : ℝ) ^ es -
        F.value ((F.radix : ℤ) ^ F.precision - 1) (es - 1)) / 2 <
        x - (- (F.radix : ℝ) ^ es) := by
      rw [hgap, hgu]
      linarith
    exact round_neg_pow_pred_false rnd helo hehi hsval herr

/-- A product significand cannot sit more than `p` binades above its lattice. -/
theorem not_mul_round_exponent_gt (rnd : F.Nearest) {m₁ m₂ e₁ e₂ ms es : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite)
    (hvs : F.Valid ms es) (hsv : F.value ms es = rnd.round (F.value m₁ e₁ * F.value m₂ e₂))
    (hnorm : (F.radix : ℤ) ^ (F.precision - 1) ≤ |ms|)
    (hgt : e₁ + e₂ - (F.precision : ℤ) + 1 + (F.precision : ℤ) < es) : False := by
  by_cases hwide : (F.radix : ℤ) ^ (F.precision - 1) + 1 ≤ |ms|
  · exact not_mul_wide rnd h₁ h₂ hrange hvs hsv hwide hgt
  · by_cases hfar : e₁ + e₂ + 2 < es
    · exact not_mul_far rnd h₁ h₂ hrange hvs hsv hnorm hfar
    · have hes : es = e₁ + e₂ - (F.precision : ℤ) + 1 + (F.precision : ℤ) + 1 := by omega
      have hms : |ms| = (F.radix : ℤ) ^ (F.precision - 1) := by omega
      exact not_mul_min_boundary rnd h₁ h₂ he hvs hsv hms hes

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

/-- The residual of a product against nearest rounding is a format number. -/
theorem mul_sub_round_mem_numbers (rnd : F.Nearest) {m₁ m₂ e₁ e₂ : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite) :
    F.value m₁ e₁ * F.value m₂ e₂ -
      rnd.round (F.value m₁ e₁ * F.value m₂ e₂) ∈ F.numbers := by
  set x : ℝ := F.value m₁ e₁ * F.value m₂ e₂
  set s : ℝ := rnd.round x
  by_cases hs0 : s = 0
  · have hx0 : x = 0 := mul_eq_zero_of_round_zero rnd h₁ h₂ he hrange hs0
    rw [hx0, hs0, sub_self]
    exact zero_mem_numbers
  obtain ⟨ms, es, hvs, hsv, -, hnorm, hsub⟩ :=
    F.exists_minimal_exponent (rnd.round_mem x) hs0
  set eπ : ℤ := e₁ + e₂ - (F.precision : ℤ) + 1 with heπ
  have heπlo : F.emin ≤ eπ := by rw [heπ]; linarith
  by_cases hle : es ≤ eπ
  · rw [mul_sub_round_eq_zero_of_exponent_le rnd h₁ h₂ he hrange hvs hsv (by rwa [← heπ])]
    exact zero_mem_numbers
  have hgt : eπ < es := by omega
  have hbig : F.minNormal ≤ |s| := by
    by_contra hsmall
    have heq : es = F.emin := (hsub (lt_of_not_ge hsmall)).1
    rw [heq] at hgt
    omega
  have hcap : es ≤ eπ + (F.precision : ℤ) := by
    by_contra htoo
    exact not_mul_round_exponent_gt rnd h₁ h₂ he hrange hvs hsv (hnorm hbig)
      (by rw [heπ] at htoo; omega)
  have hfull := mul_residual_coeff rnd hvs hsv hrange (by rwa [← heπ])
  set d : ℤ := es - eπ with hd
  set k : ℤ := m₁ * m₂ - ms * (F.radix : ℤ) ^ d.toNat
  set uπ : ℝ := (F.radix : ℝ) ^ (e₁ + e₂ - 2 * (F.precision : ℤ) + 2) with huπ
  have hdle : d ≤ (F.precision : ℤ) := by rw [hd]; omega
  have habsk : |(k : ℝ)| ≤ (F.radix : ℝ) ^ d / 2 := hfull.2
  have habs : |(k : ℝ)| < (F.radix : ℝ) ^ F.precision := by
    have hpow : (F.radix : ℝ) ^ d / 2 ≤ (F.radix : ℝ) ^ F.precision / 2 := by
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ F.one_lt_radix.le hdle
    exact (habsk.trans hpow).trans_lt
      (half_lt_self (pow_pos (zero_lt_one.trans F.one_lt_radix) _))
  have hklt : |k| < (F.radix : ℤ) ^ F.precision := by
    have hcast : ((|k| : ℤ) : ℝ) <
        (((F.radix : ℤ) ^ F.precision : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_natCast]
      exact habs
    exact_mod_cast hcast
  have hehi : eπ ≤ F.emax := by
    have := hvs.2.2
    omega
  refine ⟨k, eπ, ⟨hklt, heπlo, hehi⟩, ?_⟩
  have hres : x - F.value ms es = (k : ℝ) * uπ := hfull.1
  have hsv' : s = F.value ms es := by rw [hsv]
  rw [hsv', hres, value_def]
  have hexp : eπ - (F.precision : ℤ) + 1 =
      e₁ + e₂ - 2 * (F.precision : ℤ) + 2 := by rw [heπ]; ring
  rw [hexp, huπ]

/-- **Gap 1.7.** A rounded product and its fused multiply-add residual sum exactly when
the product lies within range and its lattice is no finer than the bottom spacing. -/
theorem twoMultFMA_add (rnd : F.Nearest) {m₁ m₂ e₁ e₂ : ℤ}
    (h₁ : F.Valid m₁ e₁) (h₂ : F.Valid m₂ e₂)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ e₁ + e₂)
    (hrange : |F.value m₁ e₁ * F.value m₂ e₂| ≤ F.maxFinite) :
    (twoMultFMA rnd.round (F.value m₁ e₁) (F.value m₂ e₂)).1 +
      (twoMultFMA rnd.round (F.value m₁ e₁) (F.value m₂ e₂)).2 =
        F.value m₁ e₁ * F.value m₂ e₂ := by
  rw [twoMultFMA_def]
  rw [rnd.round_eq_of_mem (mul_sub_round_mem_numbers rnd h₁ h₂ he hrange)]
  ring


end FloatingPointFormat

end NASC
