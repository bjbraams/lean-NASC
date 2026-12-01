module

public import NASC.ConservationLaws.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Notation.Support
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Rarefaction waves

For a scalar flux of class `C²` whose derivative is strictly monotone, the centered rarefaction
between states `l < r` is the Kružkov entropy solution of the corresponding Riemann step.
On each side of the fan the state is constant. Between the characteristic speeds `f'(l)` and
`f'(r)` the state is the inverse of `f'`. Both interfaces are characteristics, so the
Rankine–Hugoniot defect vanishes, and the entropy inequality is an equality.

## Main results

* `NASC.isScalarEntropySolution_rarefaction`
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology Interval

/-- Self-similar profile of a rarefaction between states `l < r`. -/
@[expose]
def scalarRarefactionProfile (f : ℝ → ℝ) (l r ξ : ℝ) : ℝ :=
  if ξ ≤ deriv f l then l else if deriv f r ≤ ξ then r else Function.invFun (deriv f) ξ

/-- Defining formula of `scalarRarefactionProfile`. -/
theorem scalarRarefactionProfile_def (f : ℝ → ℝ) (l r ξ : ℝ) :
    scalarRarefactionProfile f l r ξ =
      if ξ ≤ deriv f l then l else if deriv f r ≤ ξ then r else Function.invFun (deriv f) ξ :=
  (rfl)

/-- Rarefaction wave, equal to the Riemann step at nonpositive times. -/
@[expose]
def scalarRarefaction (f : ℝ → ℝ) (l r t x : ℝ) : ℝ :=
  if t ≤ 0 then (if x < 0 then l else r) else scalarRarefactionProfile f l r (x / t)

/-- Defining formula of `scalarRarefaction`. -/
theorem scalarRarefaction_def (f : ℝ → ℝ) (l r t x : ℝ) :
    scalarRarefaction f l r t x =
      if t ≤ 0 then (if x < 0 then l else r) else scalarRarefactionProfile f l r (x / t) :=
  (rfl)

/-- Values of a strictly monotone derivative between `l` and `r` are hit exactly there. -/
theorem scalarRarefactionProfile_eq_of_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (_hlr : l < r) {ξ : ℝ}
    (hξ : ξ ∈ Icc (deriv f l) (deriv f r)) :
    scalarRarefactionProfile f l r ξ = Function.invFun (deriv f) ξ ∧
      Function.invFun (deriv f) ξ ∈ Icc l r ∧
      deriv f (Function.invFun (deriv f) ξ) = ξ := by
  have hσ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  obtain ⟨y, hy, rfl⟩ := (hσ.image_Icc_of_strictMono hcv).symm ▸ hξ
  have hinv : Function.invFun (deriv f) (deriv f y) = y :=
    Function.leftInverse_invFun hcv.injective y
  refine ⟨?_, ?_, ?_⟩
  · rw [scalarRarefactionProfile]
    split_ifs with h1 h2
    · rw [hinv]
      exact le_antisymm hy.1 ((hcv.le_iff_le).mp h1)
    · rw [hinv]
      exact le_antisymm ((hcv.le_iff_le).mp h2) hy.2
    · rfl
  · rw [hinv]
    exact hy
  · rw [hinv]

/-- The rarefaction profile takes values between the two end states. -/
theorem scalarRarefactionProfile_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) (ξ : ℝ) :
    scalarRarefactionProfile f l r ξ ∈ Icc l r := by
  unfold scalarRarefactionProfile
  split_ifs with h1 h2
  · exact ⟨le_rfl, hlr.le⟩
  · exact ⟨hlr.le, le_rfl⟩
  · exact ((scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr
      ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩).2).1

/-- Inside the fan the profile is the inverse derivative, including the endpoints. -/
theorem scalarRarefactionProfile_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {y : ℝ} (hy : y ∈ Icc l r) :
    scalarRarefactionProfile f l r (deriv f y) = y := by
  have hξ : deriv f y ∈ Icc (deriv f l) (deriv f r) := ⟨hcv.monotone hy.1, hcv.monotone hy.2⟩
  have h := scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr hξ
  rw [h.1, Function.leftInverse_invFun hcv.injective y]

/-- Continuity of the rarefaction profile at the left characteristic speed. -/
theorem continuousAt_scalarRarefactionProfile_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {ξ y : ℝ}
    (_hξ : ξ ∈ Icc (deriv f l) (deriv f r)) (hyl : y = l)
    (hPξ : scalarRarefactionProfile f l r ξ = y) (hσy : deriv f y = ξ) :
    ContinuousAt (scalarRarefactionProfile f l r) ξ := by
  rw [Metric.continuousAt_iff, hPξ]
  intro ε hε
  let ε' : ℝ := min (ε / 2) ((r - l) / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by linarith)
  have hε'le : ε' ≤ (r - l) / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε / 2 := min_le_left _ _
  have hyε : y + ε' < r := by
    rw [hyl]
    linarith [hε'le]
  have hδ : 0 < deriv f (y + ε') - ξ := by
    rw [← hσy]
    exact sub_pos.mpr (hcv (by linarith))
  refine ⟨deriv f (y + ε') - ξ, hδ, fun ζ hζ => ?_⟩
  rw [Real.dist_eq] at hζ
  rw [Real.dist_eq]
  by_cases hle : ζ ≤ deriv f l
  · rw [scalarRarefactionProfile, if_pos hle, hyl, sub_self, abs_zero]
    exact hε
  · have hζgt : deriv f l < ζ := lt_of_not_ge hle
    have hζlt : ζ < deriv f (y + ε') := by linarith [(abs_lt.mp hζ).2]
    have hup : deriv f (y + ε') < deriv f r := hcv hyε
    have hmem : ζ ∈ Icc (deriv f l) (deriv f r) := ⟨hζgt.le, hζlt.le.trans hup.le⟩
    obtain ⟨hPζ, -, hσz⟩ := scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr hmem
    rw [hPζ]
    have hζgt' : deriv f y < deriv f (Function.invFun (deriv f) ζ) := by
      rw [hyl, hσz]
      exact hζgt
    have hzl : y < Function.invFun (deriv f) ζ := (hcv.lt_iff_lt).mp hζgt'
    have hζlt' : deriv f (Function.invFun (deriv f) ζ) < deriv f (y + ε') := by
      rw [hσz]
      exact hζlt
    have hzu : Function.invFun (deriv f) ζ < y + ε' := (hcv.lt_iff_lt).mp hζlt'
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · linarith [hzl, hε]
    · linarith [hzu, hε'ε]

/-- Continuity of the rarefaction profile at the right characteristic speed. -/
theorem continuousAt_scalarRarefactionProfile_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {ξ y : ℝ}
    (hyr : y = r) (hPξ : scalarRarefactionProfile f l r ξ = y) (hσy : deriv f y = ξ) :
    ContinuousAt (scalarRarefactionProfile f l r) ξ := by
  rw [Metric.continuousAt_iff, hPξ]
  intro ε hε
  let ε' : ℝ := min (ε / 2) ((r - l) / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by linarith)
  have hε'le : ε' ≤ (r - l) / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε / 2 := min_le_left _ _
  have hyε : l < y - ε' := by
    rw [hyr]
    linarith [hε'le]
  have hδ : 0 < ξ - deriv f (y - ε') := by
    rw [← hσy]
    exact sub_pos.mpr (hcv (by linarith))
  refine ⟨ξ - deriv f (y - ε'), hδ, fun ζ hζ => ?_⟩
  rw [Real.dist_eq] at hζ
  rw [Real.dist_eq]
  by_cases hge : deriv f r ≤ ζ
  · have hnot : ¬ ζ ≤ deriv f l := not_le.mpr ((hcv hlr).trans_le hge)
    rw [scalarRarefactionProfile, if_neg hnot, if_pos hge, hyr, sub_self, abs_zero]
    exact hε
  · have hζlt : ζ < deriv f r := lt_of_not_ge hge
    have hζgt : deriv f (y - ε') < ζ := by linarith [(abs_lt.mp hζ).1]
    have hdown : deriv f l < deriv f (y - ε') := hcv hyε
    have hmem : ζ ∈ Icc (deriv f l) (deriv f r) := ⟨hdown.le.trans hζgt.le, hζlt.le⟩
    obtain ⟨hPζ, -, hσz⟩ := scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr hmem
    rw [hPζ]
    have hζgt' : deriv f (y - ε') < deriv f (Function.invFun (deriv f) ζ) := by
      rw [hσz]
      exact hζgt
    have hzl : y - ε' < Function.invFun (deriv f) ζ := (hcv.lt_iff_lt).mp hζgt'
    have hζlt' : deriv f (Function.invFun (deriv f) ζ) < deriv f y := by
      rw [hyr, hσz]
      exact hζlt
    have hzu : Function.invFun (deriv f) ζ < y := (hcv.lt_iff_lt).mp hζlt'
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · linarith [hzl, hε'ε]
    · linarith [hzu, hε]

/-- Continuity of the rarefaction profile at an interior fan speed. -/
theorem continuousAt_scalarRarefactionProfile_interior {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {ξ y : ℝ}
    (hyl : y ≠ l) (hyr : y ≠ r) (hy : y ∈ Icc l r)
    (hPξ : scalarRarefactionProfile f l r ξ = y) (hσy : deriv f y = ξ) :
    ContinuousAt (scalarRarefactionProfile f l r) ξ := by
  rw [Metric.continuousAt_iff, hPξ]
  intro ε hε
  have hyo : l < y ∧ y < r := ⟨lt_of_le_of_ne hy.1 hyl.symm, lt_of_le_of_ne hy.2 hyr⟩
  let ε' : ℝ := min (ε / 2) (min ((y - l) / 2) ((r - y) / 2))
  have hε' : 0 < ε' :=
    lt_min (half_pos hε) (lt_min (by linarith [hyo.1]) (by linarith [hyo.2]))
  have hε'ε : ε' ≤ ε / 2 := min_le_left _ _
  have hε'mid : ε' ≤ min ((y - l) / 2) ((r - y) / 2) := min_le_right _ _
  have hε'l : ε' ≤ (y - l) / 2 := hε'mid.trans (min_le_left _ _)
  have hε'r : ε' ≤ (r - y) / 2 := hε'mid.trans (min_le_right _ _)
  have hlo : l < y - ε' := by linarith [hε'l, hyo.1]
  have hhi : y + ε' < r := by linarith [hε'r, hyo.2]
  let δ : ℝ := min (deriv f y - deriv f (y - ε')) (deriv f (y + ε') - deriv f y)
  have hδl : δ ≤ deriv f y - deriv f (y - ε') := min_le_left _ _
  have hδr : δ ≤ deriv f (y + ε') - deriv f y := min_le_right _ _
  have hδ : 0 < δ := lt_min (sub_pos.mpr (hcv (by linarith))) (sub_pos.mpr (hcv (by linarith)))
  refine ⟨δ, hδ, fun ζ hζ => ?_⟩
  rw [Real.dist_eq, ← hσy] at hζ
  rw [Real.dist_eq]
  have hζgt : deriv f (y - ε') < ζ := by linarith [hδl, (abs_lt.mp hζ).1]
  have hζlt : ζ < deriv f (y + ε') := by linarith [hδr, (abs_lt.mp hζ).2]
  have hmem : ζ ∈ Icc (deriv f l) (deriv f r) :=
    ⟨(hcv hlo).le.trans hζgt.le, hζlt.le.trans (hcv hhi).le⟩
  obtain ⟨hPζ, -, hσz⟩ := scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr hmem
  rw [hPζ]
  have hζgt' : deriv f (y - ε') < deriv f (Function.invFun (deriv f) ζ) := by
    rw [hσz]
    exact hζgt
  have hzl : y - ε' < Function.invFun (deriv f) ζ := (hcv.lt_iff_lt).mp hζgt'
  have hζlt' : deriv f (Function.invFun (deriv f) ζ) < deriv f (y + ε') := by
    rw [hσz]
    exact hζlt
  have hzu : Function.invFun (deriv f) ζ < y + ε' := (hcv.lt_iff_lt).mp hζlt'
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [hzl, hε'ε]
  · linarith [hzu, hε'ε]

/-- Continuity of the rarefaction profile on the range of `f'`. -/
theorem continuousAt_scalarRarefactionProfile_mem {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {ξ : ℝ}
    (hξ : ξ ∈ Icc (deriv f l) (deriv f r)) :
    ContinuousAt (scalarRarefactionProfile f l r) ξ := by
  obtain ⟨hPξ, hy, hσy⟩ := scalarRarefactionProfile_eq_of_mem_Icc hf hcv hlr hξ
  set y := Function.invFun (deriv f) ξ with hyinv
  simp only [hyinv] at hPξ hy hσy
  by_cases hyl : y = l
  · exact continuousAt_scalarRarefactionProfile_left hf hcv hlr hξ hyl hPξ hσy
  · by_cases hyr : y = r
    · exact continuousAt_scalarRarefactionProfile_right hf hcv hlr hyr hPξ hσy
    · exact continuousAt_scalarRarefactionProfile_interior hf hcv hlr hyl hyr hy hPξ hσy

/-- The rarefaction profile is continuous. -/
theorem continuous_scalarRarefactionProfile {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) :
    Continuous (scalarRarefactionProfile f l r) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases hleft : ξ < deriv f l
  · refine ContinuousAt.congr (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ l) ξ) ?_
    filter_upwards [Iio_mem_nhds hleft] with ζ hζ
    rw [scalarRarefactionProfile, if_pos hζ.le]
  by_cases hright : deriv f r < ξ
  · refine ContinuousAt.congr (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ r) ξ) ?_
    filter_upwards [Ioi_mem_nhds hright] with ζ hζ
    have hζl : ¬ ζ ≤ deriv f l := not_le.mpr ((hcv hlr).trans hζ)
    rw [scalarRarefactionProfile, if_neg hζl, if_pos hζ.le]
  exact continuousAt_scalarRarefactionProfile_mem hf hcv hlr
    ⟨le_of_not_gt hleft, le_of_not_gt hright⟩

/-- The rarefaction, as a function of time and space, is measurable. -/
theorem measurable_scalarRarefaction {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) :
    Measurable (fun p : ℝ × ℝ ↦ scalarRarefaction f l r p.1 p.2) := by
  have hP : Continuous (scalarRarefactionProfile f l r) :=
    continuous_scalarRarefactionProfile hf hcv hlr
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ ?_
  · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const measurable_const
  · exact hP.measurable.comp (measurable_snd.div measurable_fst)

/-- A state between `l` and `r` is bounded by the larger endpoint magnitude. -/
theorem abs_mem_Icc_le {l r z : ℝ} (_hlr : l ≤ r) (hz : z ∈ Icc l r) :
    |z| ≤ max |l| |r| := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left |l| |r|)).trans ((neg_abs_le l).trans hz.1),
    hz.2.trans ((le_abs_self r).trans (le_max_right |l| |r|))⟩

/-- The rarefaction stays between the end states, hence is bounded by their magnitudes. -/
theorem abs_scalarRarefaction_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) (t x : ℝ) :
    |scalarRarefaction f l r t x| ≤ max |l| |r| := by
  apply abs_mem_Icc_le hlr.le
  unfold scalarRarefaction
  split_ifs
  · exact ⟨le_rfl, hlr.le⟩
  · exact ⟨hlr.le, le_rfl⟩
  · exact scalarRarefactionProfile_mem_Icc hf hcv hlr _

/-- The rarefaction takes values between the end states. -/
theorem scalarRarefaction_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) (t x : ℝ) :
    scalarRarefaction f l r t x ∈ Icc l r := by
  by_cases ht : t ≤ 0
  · simp only [scalarRarefaction, ht, ite_true]
    by_cases hx : x < 0
    · simp [hx, hlr.le]
    · simp [hx, hlr.le]
  · simpa [scalarRarefaction, ht] using scalarRarefactionProfile_mem_Icc hf hcv hlr (x / t)

/-- A conservation test is continuously differentiable. -/
theorem IsConservationTest.contDiff {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) :
    ContDiff ℝ 1 φ :=
  ((isConservationTest_iff φ).mp hφ).1

/-- A conservation test has compact support. -/
theorem IsConservationTest.hasCompactSupport {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) :
    HasCompactSupport φ :=
  ((isConservationTest_iff φ).mp hφ).2

/-- Outside a large ball, a conservation test and its derivative vanish. -/
theorem IsConservationTest.eq_zero_of_large {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t x, R ≤ max |t| |x| →
      φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := by
  obtain ⟨R0, hR0, hφ0⟩ := hφ.hasCompactSupport.exists_pos_le_norm
  have hsup : support φ ⊆ ball (0 : ℝ × ℝ) R0 := by
    intro p hp
    rw [mem_ball, dist_zero_right]
    exact lt_of_not_ge fun h ↦ mem_support.mp hp (hφ0 p h)
  have hts : tsupport φ ⊆ closedBall 0 R0 := by
    rw [tsupport]
    exact (closure_mono hsup).trans closure_ball_subset_closedBall
  refine ⟨R0 + 1, by linarith, fun t x hx ↦ ?_⟩
  have hnot : (t, x) ∉ tsupport φ := by
    intro hmem
    have hnorm : R0 + 1 ≤ ‖(t, x)‖ := by
      rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hx
    have hball := mem_closedBall.mp (hts hmem)
    rw [dist_zero_right] at hball
    linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩

/-- Partial derivatives of a conservation test are globally bounded. -/
theorem IsConservationTest.abs_fderiv_le {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ)
    (v : ℝ × ℝ) : ∃ M : ℝ, ∀ t x, |fderiv ℝ φ (t, x) v| ≤ M := by
  obtain ⟨M, hM⟩ := ((hφ.contDiff.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).bounded_above_of_compact_support (hφ.hasCompactSupport.fderiv_apply ℝ v)
  exact ⟨M, fun t x ↦ by simpa [Real.norm_eq_abs] using hM (t, x)⟩

/-- At positive time the rarefaction is the continuous profile of `x / t`. -/
theorem continuousAt_scalarRarefaction_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {t0 x : ℝ} (ht0 : 0 < t0) :
    ContinuousAt (fun t ↦ scalarRarefaction f l r t x) t0 := by
  refine ContinuousAt.congr ((continuous_scalarRarefactionProfile hf hcv hlr).continuousAt.comp
    ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ x) t0).div continuousAt_id ht0.ne')) ?_
  filter_upwards [Ioi_mem_nhds ht0] with t ht
  rw [scalarRarefaction, if_neg (not_le.mpr ht), Function.comp_apply, Pi.div_apply, id_eq]

/-- At time zero, away from the jump, the rarefaction is eventually constant. -/
theorem continuousWithinAt_scalarRarefaction_zero {f : ℝ → ℝ} (_hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {x : ℝ} (hx0 : x ≠ 0) :
    ContinuousWithinAt (fun t ↦ scalarRarefaction f l r t x) (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hxneg : x < 0
  · have hdiv : Tendsto (fun t : ℝ ↦ x / t) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_mul_atBot_of_neg hxneg).mpr tendsto_inv_nhdsGT_zero
    have hev : ∀ᶠ t in 𝓝[>] 0, x / t ≤ deriv f l :=
      hdiv.eventually (Iic_mem_atBot (deriv f l))
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev
    obtain ⟨δ, hδ, hδle⟩ := hev
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
    rw [Real.dist_eq]
    by_cases ht0 : t = 0
    · rw [ht0, scalarRarefaction, if_pos le_rfl, if_pos hxneg, sub_self, abs_zero]
      exact hε
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hle : x / t ≤ deriv f l := hδle ⟨htpos, hdist⟩
      rw [scalarRarefaction, if_neg (not_le.mpr htpos), scalarRarefactionProfile, if_pos hle,
        scalarRarefaction, if_pos le_rfl, if_pos hxneg, sub_self, abs_zero]
      exact hε
  · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) hx0.symm
    have hdiv : Tendsto (fun t : ℝ ↦ x / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_mul_atTop_of_pos hxpos).mpr tendsto_inv_nhdsGT_zero
    have hev : ∀ᶠ t in 𝓝[>] 0, deriv f r ≤ x / t :=
      hdiv.eventually (Ici_mem_atTop (deriv f r))
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev
    obtain ⟨δ, hδ, hδle⟩ := hev
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
    rw [Real.dist_eq]
    by_cases ht0 : t = 0
    · rw [ht0, scalarRarefaction, if_pos le_rfl, if_neg hxneg, sub_self, abs_zero]
      exact hε
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hge : deriv f r ≤ x / t := hδle ⟨htpos, hdist⟩
      have hnot : ¬ x / t ≤ deriv f l := not_le.mpr ((hcv hlr).trans_le hge)
      rw [scalarRarefaction, if_neg (not_le.mpr htpos), scalarRarefactionProfile, if_neg hnot,
        if_pos hge, scalarRarefaction, if_pos le_rfl, if_neg hxneg, sub_self, abs_zero]
      exact hε

/-- At a nonnegative time the rarefaction is continuous from the right in time, off the jump. -/
theorem continuousWithinAt_scalarRarefaction {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {t0 x : ℝ} (ht0 : 0 ≤ t0)
    (hx : t0 = 0 → x ≠ 0) :
    ContinuousWithinAt (fun t ↦ scalarRarefaction f l r t x) (Ici 0) t0 := by
  by_cases hpos : 0 < t0
  · exact (continuousAt_scalarRarefaction_pos hf hcv hlr hpos).continuousWithinAt
  · have ht0' : t0 = 0 := le_antisymm (le_of_not_gt hpos) ht0
    subst ht0'
    exact continuousWithinAt_scalarRarefaction_zero hf hcv hlr (hx rfl)

/-- The local integral distance between rarefaction profiles is continuous in time. -/
theorem continuousOn_scalarRarefaction_localL1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) {s : ℝ} (hs : 0 ≤ s) {R : ℝ}
    (hR : 0 < R) :
    ContinuousOn (fun t ↦ ∫ x in (-R)..R,
      |scalarRarefaction f l r t x - scalarRarefaction f l r s x|) (Ici 0) := by
  intro t0 ht0
  let u := scalarRarefaction f l r
  have hu (t : ℝ) : Measurable (fun x ↦ u t x) := by
    by_cases ht : t ≤ 0
    · have hfun : (fun x ↦ u t x) = fun x ↦ if x < 0 then l else r := by
        funext x
        unfold u
        rw [scalarRarefaction, if_pos ht]
      rw [hfun]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · have hfun : (fun x ↦ u t x) =
          scalarRarefactionProfile f l r ∘ fun x ↦ x / t := by
        funext x
        unfold u
        rw [scalarRarefaction, if_neg ht]
        rfl
      rw [hfun]
      exact (continuous_scalarRarefactionProfile hf hcv hlr).measurable.comp
        (measurable_id.div_const t)
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun x ↦ |u t x - u s x|)
      (volume.restrict (Ι (-R) R)) := by
    refine (((hu t).sub (hu s)).norm.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hspan (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) : |a - b| ≤ r - l := by
    rw [abs_le]
    constructor
    · linarith [ha.1, hb.2]
    · linarith [ha.2, hb.1]
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (s := Ici 0) (μ := volume)
    (bound := fun _ : ℝ ↦ r - l) (Eventually.of_forall hmeas)
    ?_ (intervalIntegrable_const (c := r - l) (μ := volume)) ?_
  · filter_upwards with t
    refine Eventually.of_forall fun x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact hspan _ _ (scalarRarefaction_mem_Icc hf hcv hlr t x)
      (scalarRarefaction_mem_Icc hf hcv hlr s x)
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hne] with x hx0
    intro _
    exact ((continuousWithinAt_scalarRarefaction hf hcv hlr ht0 (fun _ ↦ hx0)).sub
      continuousWithinAt_const).abs

/-- Derivative of the conservation potential `y f'(y) - f(y)`. -/
theorem hasDerivAt_fluxPotential {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y : ℝ) :
    HasDerivAt (fun z ↦ z * deriv f z - f z) (y * deriv (deriv f) y) y := by
  have hσ := (hf.differentiable_deriv_two y).hasDerivAt
  have hf' := ((hf.of_le (by norm_num)).differentiable one_ne_zero y).hasDerivAt
  refine (((hasDerivAt_id y).mul hσ).sub hf').congr_deriv ?_
  rw [id_eq]
  ring

/-- The Kružkov entropy flux at level `c`. -/
@[expose]
def kruzkovFlux (f : ℝ → ℝ) (c y : ℝ) : ℝ :=
  (if c ≤ y then 1 else -1) * (f y - f c)

/-- Defining formula of `kruzkovFlux`. -/
theorem kruzkovFlux_def (f : ℝ → ℝ) (c y : ℝ) :
    kruzkovFlux f c y = (if c ≤ y then 1 else -1) * (f y - f c) :=
  (rfl)

/-- The Kružkov flux is continuous, since both branches meet at the level. -/
theorem continuous_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (kruzkovFlux f c) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  by_cases hy : c < y
  · refine ContinuousAt.congr
      (hf.continuousAt.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ f c) y)) ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [Pi.sub_apply, kruzkovFlux, if_pos hz.le, one_mul]
  by_cases hy' : y < c
  · refine ContinuousAt.congr
      ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ f c) y).sub hf.continuousAt) ?_
    filter_upwards [Iio_mem_nhds hy'] with z hz
    rw [Pi.sub_apply, kruzkovFlux, if_neg (not_le.mpr hz), neg_one_mul, neg_sub]
  · have hy0 : y = c := le_antisymm (not_lt.mp hy) (not_lt.mp hy')
    subst y
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
    refine ⟨δ, hδ, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz
    rw [Real.dist_eq]
    rw [kruzkovFlux, kruzkovFlux, if_pos le_rfl, sub_self, mul_zero, sub_zero, abs_mul]
    have hsign : |(if c ≤ z then (1 : ℝ) else -1)| = 1 := by
      by_cases hzc : c ≤ z
      · simp [hzc]
      · simp [hzc]
    rw [hsign, one_mul]
    exact hδf hz

/-- Off the kink, the Kružkov potential has derivative `|y - c| f''(y)`. -/
theorem hasDerivAt_kruzkovPotential_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {c y : ℝ}
    (hne : y ≠ c) :
    HasDerivAt (fun z ↦ |z - c| * deriv f z - kruzkovFlux f c z)
      (|y - c| * deriv (deriv f) y) y := by
  have hσ := (hf.differentiable_deriv_two y).hasDerivAt
  have hf' := ((hf.of_le (by norm_num)).differentiable one_ne_zero y).hasDerivAt
  rcases hne.lt_or_gt with hlt | hgt
  · have hsub := (hasDerivAt_const y c).sub (hasDerivAt_id y)
    have hright := (hasDerivAt_const y (f c)).sub hf'
    have hrepr := (hsub.mul hσ).sub hright
    refine (hrepr.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have hcy : ((fun x : ℝ ↦ c) - (id : ℝ → ℝ)) y = c - y := by
        rw [Pi.sub_apply, id_eq]
      rw [hcy, abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      ring
    · filter_upwards [Iio_mem_nhds hlt] with z hz
      rw [Pi.sub_apply, Pi.mul_apply, Pi.sub_apply, Pi.sub_apply, id_eq]
      rw [kruzkovFlux, if_neg (not_le.mpr hz), neg_one_mul, neg_sub]
      rw [abs_of_nonpos (sub_nonpos.mpr hz.le), neg_sub]
  · have hsub := (hasDerivAt_id y).sub_const c
    have hright := hf'.sub_const (f c)
    have hrepr := (hsub.mul hσ).sub hright
    refine (hrepr.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [id_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      ring
    · filter_upwards [Ioi_mem_nhds hgt] with z hz
      rw [Pi.sub_apply, Pi.mul_apply, id_eq, kruzkovFlux,
        abs_of_nonneg (sub_nonneg.mpr hz.le), if_pos hz.le, one_mul]

/-- Integration by parts for an entropy potential, allowing one kink. -/
theorem integral_entropyPotential {H ψ H' ψ' : ℝ → ℝ} {a b c0 : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn H (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (hH' : ContinuousOn H' (Icc a b)) (hψ' : ContinuousOn ψ' (Icc a b))
    (hHd : ∀ y ∈ Ioo a b, y ≠ c0 → HasDerivAt H (H' y) y)
    (hψd : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y) :
    ∫ y in a..b, H' y * ψ y + H y * ψ' y = H b * ψ b - H a * ψ a := by
  have piece {p q : ℝ} (hpq : p ≤ q) (hp : a ≤ p) (hq : q ≤ b)
      (hsub : ∀ y ∈ Ioo p q, HasDerivAt H (H' y) y) :
      ∫ y in p..q, H' y * ψ y + H y * ψ' y = H q * ψ q - H p * ψ p := by
    have hHs : ContinuousOn H (Icc p q) := hH.mono (Icc_subset_Icc hp hq)
    have hψs : ContinuousOn ψ (Icc p q) := hψ.mono (Icc_subset_Icc hp hq)
    have hder (y) (hy : y ∈ Ioo p q) : HasDerivAt (fun z ↦ H z * ψ z)
        (H' y * ψ y + H y * ψ' y) y := (hsub y hy).mul
          (hψd y ⟨lt_of_le_of_lt hp hy.1, lt_of_lt_of_le hy.2 hq⟩)
    have hint : IntervalIntegrable (fun y ↦ H' y * ψ y + H y * ψ' y) volume p q :=
      (((hH'.mono (Icc_subset_Icc hp hq)).mul hψs).add
        (hHs.mul (hψ'.mono (Icc_subset_Icc hp hq)))).intervalIntegrable_of_Icc hpq
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hHs.mul hψs) hder hint
  by_cases hc0 : c0 ∈ Ioo a b
  · have h1 := piece hc0.1.le le_rfl hc0.2.le fun y hy ↦
      hHd y ⟨hy.1, hy.2.trans hc0.2⟩ hy.2.ne
    have h2 := piece hc0.2.le hc0.1.le le_rfl fun y hy ↦
      hHd y ⟨hc0.1.trans hy.1, hy.2⟩ hy.1.ne'
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((((hH'.mul hψ).add (hH.mul hψ')).mono
        (Icc_subset_Icc le_rfl hc0.2.le)).intervalIntegrable_of_Icc (μ := volume)
          hc0.1.le)
      ((((hH'.mul hψ).add (hH.mul hψ')).mono
        (Icc_subset_Icc hc0.1.le le_rfl)).intervalIntegrable_of_Icc (μ := volume)
          hc0.2.le)
    simp only [Pi.add_apply, Pi.mul_apply] at hadd
    rw [← hadd, h1, h2]
    ring
  · exact piece hab le_rfl le_rfl fun y hy ↦ hHd y hy fun heq ↦ hc0 (heq ▸ hy)

/-- Change of variables across a rarefaction, in the state coordinate. -/
theorem integral_rarefaction_ray {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {l r : ℝ}
    (hg : Continuous g) {t : ℝ} :
    ∫ x in (t * deriv f l)..(t * deriv f r), g x =
      ∫ y in l..r, g (t * deriv f y) * (t * deriv (deriv f) y) := by
  have hderiv (y : ℝ) (_ : y ∈ uIcc l r) :
      HasDerivAt (fun y ↦ t * deriv f y) (t * deriv (deriv f) y) y :=
    ((hf.differentiable_deriv_two y).hasDerivAt).const_mul t
  have hcont : ContinuousOn (fun y ↦ t * deriv (deriv f) y) (uIcc l r) :=
    (continuous_const.mul ((hf.deriv').continuous_deriv le_rfl)).continuousOn
  exact (intervalIntegral.integral_comp_mul_deriv' (a := l) (b := r) hderiv hcont
    (hg.continuousOn.mono (subset_univ _))).symm

/-- Derivative of a test along the straight ray `x = t * c`. -/
theorem hasDerivAt_test_along_ray {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (c t : ℝ) :
    HasDerivAt (fun t ↦ φ (t, t * c))
      (fderiv ℝ φ (t, t * c) (1, 0) + c * fderiv ℝ φ (t, t * c) (0, 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun t : ℝ ↦ t * c) c t := by
    simpa [mul_one] using (hasDerivAt_id t).mul_const c
  have hpath := HasDerivAt.prodMk h1 h2
  have hcomp := ((hφ.contDiff.differentiable one_ne_zero (t, t * c)).hasFDerivAt).comp_hasDerivAt
    t hpath
  have he : ((1, c) : ℝ × ℝ) = (1, 0) + c • (0, 1) := by
    ext
    · simp
    · simp
  rw [he, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [Function.comp_apply])

/-- Derivative in the state of a test frozen on the ray `x = t f'(y)`. -/
theorem hasDerivAt_test_along_state {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {φ : ℝ × ℝ → ℝ}
    (hφ : IsConservationTest φ) (t y : ℝ) :
    HasDerivAt (fun y ↦ φ (t, t * deriv f y))
      (fderiv ℝ φ (t, t * deriv f y) (0, 1) * (t * deriv (deriv f) y)) y := by
  have hσ := (hf.differentiable_deriv_two y).hasDerivAt
  have hpath := HasDerivAt.prodMk (hasDerivAt_const y t) (hσ.const_mul t)
  have hcomp :=
    ((hφ.contDiff.differentiable one_ne_zero (t, t * deriv f y)).hasFDerivAt).comp_hasDerivAt
      y hpath
  have he : ((0, t * deriv (deriv f) y) : ℝ × ℝ) =
      (t * deriv (deriv f) y) • (0, 1) := by
    ext
    · simp
    · simp
  rw [he, ContinuousLinearMap.map_smul, smul_eq_mul] at hcomp
  exact (hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [Function.comp_apply])).congr_deriv (mul_comm _ _)

/-- Change of variables `x = t ξ` when `g` is supported in `[-R, R]`. -/
theorem integral_comp_mul_of_support {g : ℝ → ℝ} {t A B R : ℝ} (_ht : 0 < t) (hR : 0 ≤ R)
    (hA : t * A ≤ -R) (hB : R ≤ t * B) (hg : ∀ x, R ≤ |x| → g x = 0) :
    ∫ x, g x = ∫ ξ in A..B, g (t * ξ) * t := by
  have hle : t * A ≤ t * B := hA.trans ((neg_le_self hR).trans hB)
  have hfull : ∫ x, g x = ∫ x in (t * A)..(t * B), g x := by
    rw [intervalIntegral.integral_of_le hle]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hg x ?_).symm
    by_cases hxa : x ≤ t * A
    · rw [abs_of_nonpos ((hxa.trans hA).trans (neg_nonpos.mpr hR))]
      linarith
    · have hxb : t * B < x := by
        by_contra hle'
        exact hx ⟨not_le.mp hxa, not_lt.mp hle'⟩
      exact (hB.trans hxb.le).trans (le_abs_self x)
  rw [hfull, ← intervalIntegral.smul_integral_comp_mul_left (f := g) t, smul_eq_mul, mul_comm,
    ← intervalIntegral.integral_mul_const]

/-- On a constant state the entropy defect is an exact ξ-derivative. -/
theorem integral_constRay_entropy {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ)
    (η₀ q₀ t a b : ℝ) :
    ∫ ξ in a..b, η₀ * ((fderiv ℝ φ (t, t * ξ) (1, 0) +
        ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t + φ (t, t * ξ)) -
        (η₀ * fderiv ℝ φ (t, t * ξ) (1, 0) + q₀ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t =
      (η₀ * b - q₀) * φ (t, t * b) - (η₀ * a - q₀) * φ (t, t * a) := by
  have hψ (ξ : ℝ) : HasDerivAt (fun ζ ↦ φ (t, t * ζ))
      (fderiv ℝ φ (t, t * ξ) (0, 1) * t) ξ := by
    have hpath : HasDerivAt (fun ζ : ℝ ↦ (t, t * ζ)) ((0, t) : ℝ × ℝ) ξ :=
      HasDerivAt.prodMk (hasDerivAt_const ξ t)
        (by simpa [mul_one] using (hasDerivAt_id ξ).const_mul t)
    have hcomp := ((hφ.contDiff.differentiable one_ne_zero (t, t * ξ)).hasFDerivAt).comp_hasDerivAt
      ξ hpath
    have he : ((0, t) : ℝ × ℝ) = t • (0, 1) := by
      ext
      · simp
      · simp
    rw [he, ContinuousLinearMap.map_smul, smul_eq_mul] at hcomp
    exact (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [Function.comp_apply])).congr_deriv (mul_comm _ _)
  have hlin (ξ : ℝ) : HasDerivAt (fun ζ ↦ η₀ * ζ - q₀) η₀ ξ := by
    simpa [mul_one] using ((hasDerivAt_id ξ).const_mul η₀).sub_const q₀
  have hG (ξ : ℝ) : HasDerivAt (fun ζ ↦ (η₀ * ζ - q₀) * φ (t, t * ζ))
      (η₀ * φ (t, t * ξ) + (η₀ * ξ - q₀) * (fderiv ℝ φ (t, t * ξ) (0, 1) * t)) ξ :=
    (hlin ξ).mul (hψ ξ)
  have hφc : Continuous (fun ξ ↦ φ (t, t * ξ)) :=
    hφ.contDiff.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hdx : Continuous (fun ξ ↦ fderiv ℝ φ (t, t * ξ) (0, 1)) :=
    ((hφ.contDiff.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).clm_apply continuous_const
  have hGcont : Continuous (fun ξ ↦ η₀ * φ (t, t * ξ) +
      (η₀ * ξ - q₀) * (fderiv ℝ φ (t, t * ξ) (0, 1) * t)) :=
    (continuous_const.mul hφc).add
      (((continuous_const.mul continuous_id).sub continuous_const).mul (hdx.mul continuous_const))
  have heq : ∫ ξ in a..b, η₀ * ((fderiv ℝ φ (t, t * ξ) (1, 0) +
        ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t + φ (t, t * ξ)) -
        (η₀ * fderiv ℝ φ (t, t * ξ) (1, 0) + q₀ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t =
      ∫ ξ in a..b, η₀ * φ (t, t * ξ) +
        (η₀ * ξ - q₀) * (fderiv ℝ φ (t, t * ξ) (0, 1) * t) := by
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    ring
  rw [heq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hG ξ)
    (hGcont.intervalIntegrable (μ := volume) a b)

/-- Integration by parts along the fan, allowing one kink of the entropy. -/
theorem integral_entropy_along_ray {f η q : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {l r c0 : ℝ}
    (hlr : l ≤ r) (hη : Continuous η) (hq : Continuous q)
    (hH : ∀ y ∈ Ioo l r, y ≠ c0 →
      HasDerivAt (fun z ↦ η z * deriv f z - q z) (η y * deriv (deriv f) y) y)
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (t : ℝ) :
    ∫ y in l..r, (η y * deriv (deriv f) y) *
        ((fderiv ℝ φ (t, t * deriv f y) (1, 0) +
            deriv f y * fderiv ℝ φ (t, t * deriv f y) (0, 1)) * t +
          φ (t, t * deriv f y)) -
        (η y * fderiv ℝ φ (t, t * deriv f y) (1, 0) +
          q y * fderiv ℝ φ (t, t * deriv f y) (0, 1)) * (t * deriv (deriv f) y) =
      (η r * deriv f r - q r) * φ (t, t * deriv f r) -
        (η l * deriv f l - q l) * φ (t, t * deriv f l) := by
  have hσ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hσ' : Continuous (deriv (deriv f)) := (hf.deriv').continuous_deriv le_rfl
  have hray : Continuous (fun y : ℝ ↦ (t, t * deriv f y)) :=
    continuous_const.prodMk (continuous_const.mul hσ)
  exact (intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    ring).trans
    (integral_entropyPotential hlr ((hη.mul hσ).sub hq).continuousOn
      (hφ.contDiff.continuous.comp hray).continuousOn (hη.mul hσ').continuousOn
      ((((hφ.contDiff.continuous_fderiv one_ne_zero).comp hray).clm_apply continuous_const).mul
        (continuous_const.mul hσ')).continuousOn
      (fun y hy hne ↦ hH y hy hne) (fun y _ ↦ hasDerivAt_test_along_state hf hφ t y))

/-- The entropy defect of a rarefaction vanishes between rays outside the fan. -/
theorem integral_rarefaction_entropyDefect {f η q : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r c0 : ℝ} (hlr : l < r) (hη : Continuous η)
    (hq : Continuous q) (hH : ∀ y ∈ Ioo l r, y ≠ c0 →
      HasDerivAt (fun z ↦ η z * deriv f z - q z) (η y * deriv (deriv f) y) y)
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) {t A B : ℝ} (hA : A ≤ deriv f l)
    (hB : deriv f r ≤ B) (hφA : φ (t, t * A) = 0) (hφB : φ (t, t * B) = 0) :
    ∫ ξ in A..B, η (scalarRarefactionProfile f l r ξ) *
        ((fderiv ℝ φ (t, t * ξ) (1, 0) + ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t +
          φ (t, t * ξ)) =
      ∫ ξ in A..B, (η (scalarRarefactionProfile f l r ξ) *
          fderiv ℝ φ (t, t * ξ) (1, 0) +
        q (scalarRarefactionProfile f l r ξ) * fderiv ℝ φ (t, t * ξ) (0, 1)) * t := by
  let P := scalarRarefactionProfile f l r
  let time (ξ : ℝ) : ℝ := η (P ξ) *
    ((fderiv ℝ φ (t, t * ξ) (1, 0) + ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t + φ (t, t * ξ))
  let source (ξ : ℝ) : ℝ := (η (P ξ) * fderiv ℝ φ (t, t * ξ) (1, 0) +
    q (P ξ) * fderiv ℝ φ (t, t * ξ) (0, 1)) * t
  let D (ξ : ℝ) : ℝ := time ξ - source ξ
  have hP : Continuous P := continuous_scalarRarefactionProfile hf hcv hlr
  have hray : Continuous (fun ξ : ℝ ↦ (t, t * ξ)) :=
    continuous_const.prodMk (continuous_const.mul continuous_id)
  have hdt : Continuous (fun ξ ↦ fderiv ℝ φ (t, t * ξ) (1, 0)) :=
    ((hφ.contDiff.continuous_fderiv one_ne_zero).comp hray).clm_apply continuous_const
  have hdx : Continuous (fun ξ ↦ fderiv ℝ φ (t, t * ξ) (0, 1)) :=
    ((hφ.contDiff.continuous_fderiv one_ne_zero).comp hray).clm_apply continuous_const
  have hφc : Continuous (fun ξ ↦ φ (t, t * ξ)) := hφ.contDiff.continuous.comp hray
  have htime : Continuous time :=
    (hη.comp hP).mul (((hdt.add (continuous_id.mul hdx)).mul continuous_const).add hφc)
  have hsource : Continuous source :=
    (((hη.comp hP).mul hdt).add ((hq.comp hP).mul hdx)).mul continuous_const
  have hDcont : Continuous D := htime.sub hsource
  have hleft : ∫ ξ in A..(deriv f l), D ξ =
      (η l * deriv f l - q l) * φ (t, t * deriv f l) := by
    have hpt : EqOn D (fun ξ ↦ η l * ((fderiv ℝ φ (t, t * ξ) (1, 0) +
        ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t + φ (t, t * ξ)) -
        (η l * fderiv ℝ φ (t, t * ξ) (1, 0) + q l * fderiv ℝ φ (t, t * ξ) (0, 1)) * t)
        [[A, deriv f l]] := by
      intro ξ hξ
      rw [uIcc_of_le hA] at hξ
      have hPξ : P ξ = l := by
        unfold P
        rw [scalarRarefactionProfile, if_pos hξ.2]
      unfold D
      unfold time
      unfold source
      rw [hPξ]
    rw [intervalIntegral.integral_congr hpt]
    rw [integral_constRay_entropy hφ (η l) (q l) t A (deriv f l)]
    rw [hφA, mul_zero, sub_zero]
  have hright : ∫ ξ in (deriv f r)..B, D ξ =
      -((η r * deriv f r - q r) * φ (t, t * deriv f r)) := by
    have hpt : EqOn D (fun ξ ↦ η r * ((fderiv ℝ φ (t, t * ξ) (1, 0) +
        ξ * fderiv ℝ φ (t, t * ξ) (0, 1)) * t + φ (t, t * ξ)) -
        (η r * fderiv ℝ φ (t, t * ξ) (1, 0) + q r * fderiv ℝ φ (t, t * ξ) (0, 1)) * t)
        [[deriv f r, B]] := by
      intro ξ hξ
      rw [uIcc_of_le hB] at hξ
      have hnot : ¬ ξ ≤ deriv f l := not_le.mpr ((hcv hlr).trans_le hξ.1)
      have hPξ : P ξ = r := by
        unfold P
        rw [scalarRarefactionProfile, if_neg hnot, if_pos hξ.1]
      unfold D
      unfold time
      unfold source
      rw [hPξ]
    rw [intervalIntegral.integral_congr hpt]
    rw [integral_constRay_entropy hφ (η r) (q r) t (deriv f r) B]
    rw [hφB, mul_zero, zero_sub]
  have hmid : ∫ ξ in (deriv f l)..(deriv f r), D ξ =
      (η r * deriv f r - q r) * φ (t, t * deriv f r) -
        (η l * deriv f l - q l) * φ (t, t * deriv f l) := by
    have hchg : ∫ ξ in (deriv f l)..(deriv f r), D ξ =
        ∫ y in l..r, D (deriv f y) * deriv (deriv f) y := by
      simpa [one_mul] using integral_rarefaction_ray (hf := hf) (hg := hDcont) (t := 1)
    have hpt : EqOn (fun y ↦ D (deriv f y) * deriv (deriv f) y)
        (fun y ↦ (η y * deriv (deriv f) y) *
          ((fderiv ℝ φ (t, t * deriv f y) (1, 0) +
              deriv f y * fderiv ℝ φ (t, t * deriv f y) (0, 1)) * t +
            φ (t, t * deriv f y)) -
          (η y * fderiv ℝ φ (t, t * deriv f y) (1, 0) +
            q y * fderiv ℝ φ (t, t * deriv f y) (0, 1)) * (t * deriv (deriv f) y))
        [[l, r]] := by
      intro y hy
      rw [uIcc_of_le hlr.le] at hy
      have hPy : P (deriv f y) = y := scalarRarefactionProfile_deriv hf hcv hlr hy
      unfold D
      unfold time
      unfold source
      dsimp
      rw [hPy]
      ring
    rw [hchg, intervalIntegral.integral_congr hpt]
    exact integral_entropy_along_ray hf hlr.le hη hq hH hφ t
  have hi1 := hDcont.intervalIntegrable (μ := volume) A (deriv f l)
  have hi2 := hDcont.intervalIntegrable (μ := volume) (deriv f l) (deriv f r)
  have hi3 := hDcont.intervalIntegrable (μ := volume) (deriv f r) B
  have hi12 := hDcont.intervalIntegrable (μ := volume) A (deriv f r)
  have hD0 : ∫ ξ in A..B, D ξ = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [hleft, hmid, hright]
    ring
  have hsub : ∫ ξ in A..B, D ξ = (∫ ξ in A..B, time ξ) - ∫ ξ in A..B, source ξ := by
    simpa [D] using intervalIntegral.integral_sub (htime.intervalIntegrable A B)
      (hsource.intervalIntegrable A B)
  rw [← sub_eq_zero]
  rw [← hsub]
  exact hD0

/-- Derivative under the integral of a self-similar rarefaction entropy. -/
theorem hasDerivAt_selfSimilarEntropy {f η : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) (hη : Continuous η)
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (A B t0 : ℝ) :
    HasDerivAt (fun t ↦ ∫ ξ in A..B, η (scalarRarefactionProfile f l r ξ) * φ (t, t * ξ) * t)
      (∫ ξ in A..B, η (scalarRarefactionProfile f l r ξ) *
        ((fderiv ℝ φ (t0, t0 * ξ) (1, 0) + ξ * fderiv ℝ φ (t0, t0 * ξ) (0, 1)) * t0 +
          φ (t0, t0 * ξ))) t0 := by
  let P := scalarRarefactionProfile f l r
  have hP : Continuous P := continuous_scalarRarefactionProfile hf hcv hlr
  let kern (p : ℝ × ℝ) : ℝ := η (P p.2) *
    ((fderiv ℝ φ (p.1, p.1 * p.2) (1, 0) + p.2 * fderiv ℝ φ (p.1, p.1 * p.2) (0, 1)) * p.1 +
      φ (p.1, p.1 * p.2))
  have hray : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.1 * p.2)) :=
    continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hkern : Continuous kern := by
    have hd := hφ.contDiff.continuous_fderiv one_ne_zero
    have hdt : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ (p.1, p.1 * p.2) (1, 0)) :=
      (hd.comp hray).clm_apply continuous_const
    have hdx : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ (p.1, p.1 * p.2) (0, 1)) :=
      (hd.comp hray).clm_apply continuous_const
    have hbody : Continuous (fun p : ℝ × ℝ ↦
        (fderiv ℝ φ (p.1, p.1 * p.2) (1, 0) +
          p.2 * fderiv ℝ φ (p.1, p.1 * p.2) (0, 1)) * p.1 +
        φ (p.1, p.1 * p.2)) :=
      ((hdt.add (continuous_snd.mul hdx)).mul continuous_fst).add
        (hφ.contDiff.continuous.comp hray)
    exact (hη.comp (hP.comp continuous_snd)).mul hbody
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (hkern.continuousOn : ContinuousOn kern (Icc (t0 - 1) (t0 + 1) ×ˢ uIcc A B))
  have hcont (τ : ℝ) : Continuous (fun ξ ↦ η (P ξ) * φ (τ, τ * ξ) * τ) :=
    ((hη.comp hP).mul (hφ.contDiff.continuous.comp (continuous_const.prodMk
      (continuous_const.mul continuous_id)))).mul continuous_const
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F' := fun τ ξ ↦ kern (τ, ξ)) (s := Ioo (t0 - 1) (t0 + 1)) (bound := fun _ ↦ C)
    (Ioo_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one))
    (Eventually.of_forall fun τ ↦
      (hcont τ).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    ((hcont t0).intervalIntegrable A B)
    ((hkern.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self)
    (Eventually.of_forall fun ξ hξ τ hτ ↦ hC (τ, ξ)
      ⟨⟨hτ.1.le, hτ.2.le⟩, uIoc_subset_uIcc hξ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun ξ _ τ _ ↦ by
      have hmul := ((hasDerivAt_test_along_ray hφ ξ τ).mul (hasDerivAt_id τ)).const_mul (η (P ξ))
      have heq : (fun t ↦ η (P ξ) * φ (t, t * ξ) * t) =ᶠ[𝓝 τ]
          fun t ↦ η (P ξ) * (φ (t, t * ξ) * t) :=
        Eventually.of_forall fun t ↦ mul_assoc (η (P ξ)) (φ (t, t * ξ)) t
      refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
      dsimp [kern]
      ring)).2

/-- At positive time the rarefaction entropy mass has derivative equal to the entropy source. -/
theorem hasDerivAt_rarefactionEntropyMass {f η q : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r c0 : ℝ} (hlr : l < r) (hη : Continuous η)
    (hq : Continuous q) (hH : ∀ y ∈ Ioo l r, y ≠ c0 →
      HasDerivAt (fun z ↦ η z * deriv f z - q z) (η y * deriv (deriv f) y) y)
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) {t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (fun t ↦ ∫ x, η (scalarRarefaction f l r t x) * φ (t, x))
      (∫ x, η (scalarRarefaction f l r t0 x) * fderiv ℝ φ (t0, x) (1, 0) +
        q (scalarRarefaction f l r t0 x) * fderiv ℝ φ (t0, x) (0, 1)) t0 := by
  obtain ⟨R, hRpos, hR⟩ := hφ.eq_zero_of_large
  let A : ℝ := min (deriv f l) (-(2 * R / t0 + 1))
  let B : ℝ := max (deriv f r) (2 * R / t0 + 1)
  have hwid : 0 < 2 * R / t0 + 1 := add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg zero_le_two hRpos.le) ht0.le) zero_lt_one
  have hcalc : (t0 / 2) * (2 * R / t0) = R := by
    rw [div_mul_div_comm]
    have hrw : t0 * (2 * R) = (2 * t0) * R := by ring
    rw [hrw]
    exact mul_div_cancel_left₀ R (mul_ne_zero two_ne_zero ht0.ne')
  have hhalf : R < (t0 / 2) * (2 * R / t0 + 1) := by
    rw [mul_add, mul_one, hcalc]
    linarith
  have hspan (t : ℝ) (ht : t0 / 2 < t) : t * A ≤ -R ∧ R ≤ t * B := by
    have htpos : 0 < t := lt_trans (half_pos ht0) ht
    have hbig : R < t * (2 * R / t0 + 1) :=
      hhalf.trans (mul_lt_mul_of_pos_right ht hwid)
    refine ⟨?_, ?_⟩
    · have : t * A ≤ -(t * (2 * R / t0 + 1)) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) htpos.le
      linarith
    · linarith [mul_le_mul_of_nonneg_left (le_max_right (deriv f r) (2 * R / t0 + 1)) htpos.le]
  let u := scalarRarefaction f l r
  let P := scalarRarefactionProfile f l r
  have hξ := hasDerivAt_selfSimilarEntropy hf hcv hlr hη hφ A B t0
  have hagree : (fun t ↦ ∫ x, η (u t x) * φ (t, x)) =ᶠ[𝓝 t0]
      fun t ↦ ∫ ξ in A..B, η (P ξ) * φ (t, t * ξ) * t := by
    filter_upwards [Ioo_mem_nhds (half_lt_self ht0) (lt_add_of_pos_right t0 zero_lt_one)]
      with t ht
    obtain ⟨hA, hB⟩ := hspan t ht.1
    have htpos : 0 < t := lt_trans (half_pos ht0) ht.1
    have hvanish (x : ℝ) (hx : R ≤ |x|) : η (u t x) * φ (t, x) = 0 := by
      have hmax : R ≤ max |t| |x| := hx.trans (le_max_right _ _)
      rw [(hR t x hmax).1, mul_zero]
    rw [integral_comp_mul_of_support htpos hRpos.le hA hB hvanish]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    unfold u
    rw [scalarRarefaction, if_neg (not_le.mpr htpos), mul_div_cancel_left₀ _ htpos.ne']
  have hsp0 := hspan t0 (half_lt_self ht0)
  have houtside (x : ℝ) (hx : R ≤ |x|) : φ (t0, x) = 0 ∧ fderiv ℝ φ (t0, x) = 0 :=
    hR t0 x (hx.trans (le_max_right |t0| |x|))
  have hφA : φ (t0, t0 * A) = 0 := by
    have habs : R ≤ |t0 * A| := by
      rw [abs_of_nonpos (hsp0.1.trans (neg_nonpos.mpr hRpos.le))]
      linarith
    exact (houtside _ habs).1
  have hφB : φ (t0, t0 * B) = 0 := (houtside _ ((hsp0.2).trans (le_abs_self _))).1
  have hdef := integral_rarefaction_entropyDefect hf hcv hlr hη hq hH hφ (min_le_left _ _)
    (le_max_left _ _) hφA hφB
  have hsrc : (∫ x, η (u t0 x) * fderiv ℝ φ (t0, x) (1, 0) +
      q (u t0 x) * fderiv ℝ φ (t0, x) (0, 1)) =
      ∫ ξ in A..B, (η (P ξ) * fderiv ℝ φ (t0, t0 * ξ) (1, 0) +
        q (P ξ) * fderiv ℝ φ (t0, t0 * ξ) (0, 1)) * t0 := by
    have hvanish (x : ℝ) (hx : R ≤ |x|) :
        η (u t0 x) * fderiv ℝ φ (t0, x) (1, 0) +
          q (u t0 x) * fderiv ℝ φ (t0, x) (0, 1) = 0 := by
      rw [(houtside x hx).2, zero_apply, zero_apply, mul_zero, mul_zero, add_zero]
    rw [integral_comp_mul_of_support ht0 hRpos.le hsp0.1 hsp0.2 hvanish]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    unfold u
    rw [scalarRarefaction, if_neg (not_le.mpr ht0), mul_div_cancel_left₀ _ ht0.ne']
  exact (hξ.congr_of_eventuallyEq hagree).congr_deriv (hdef.trans hsrc.symm)

/-- The entropy balance for a rarefaction: the source integral cancels the initial trace. -/
theorem rarefaction_entropy_balance {f η q : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r c0 : ℝ} (hlr : l < r) (hη : Continuous η)
    (hq : Continuous q) (hH : ∀ y ∈ Ioo l r, y ≠ c0 →
      HasDerivAt (fun z ↦ η z * deriv f z - q z) (η y * deriv (deriv f) y) y)
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) :
    (∫ t in Ioi (0 : ℝ), ∫ x, η (scalarRarefaction f l r t x) * fderiv ℝ φ (t, x) (1, 0) +
        q (scalarRarefaction f l r t x) * fderiv ℝ φ (t, x) (0, 1)) +
      ∫ x, η (if x < 0 then l else r) * φ (0, x) = 0 := by
  obtain ⟨R, hRpos, hR⟩ := hφ.eq_zero_of_large
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη.continuousOn : ContinuousOn η (Icc l r))
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq.continuousOn : ContinuousOn q (Icc l r))
  obtain ⟨Mt, hMt⟩ := hφ.abs_fderiv_le (1, 0)
  obtain ⟨Mx, hMx⟩ := hφ.abs_fderiv_le (0, 1)
  obtain ⟨Mφ, hMφ⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  let u := scalarRarefaction f l r
  let source (t x : ℝ) : ℝ := η (u t x) * fderiv ℝ φ (t, x) (1, 0) +
    q (u t x) * fderiv ℝ φ (t, x) (0, 1)
  let S (t : ℝ) : ℝ := ∫ x, source t x
  let J (t : ℝ) : ℝ := ∫ x, η (u t x) * φ (t, x)
  have hMη0 : 0 ≤ Mη := le_trans (norm_nonneg _) (hMη l ⟨le_rfl, hlr.le⟩)
  have hMq0 : 0 ≤ Mq := le_trans (norm_nonneg _) (hMq l ⟨le_rfl, hlr.le⟩)
  have hsrc (t x : ℝ) : |source t x| ≤ Mη * Mt + Mq * Mx := by
    have hu := scalarRarefaction_mem_Icc hf hcv hlr t x
    have h1 : |η (u t x) * fderiv ℝ φ (t, x) (1, 0)| =
        |η (u t x)| * |fderiv ℝ φ (t, x) (1, 0)| := abs_mul _ _
    have h2 : |q (u t x) * fderiv ℝ φ (t, x) (0, 1)| =
        |q (u t x)| * |fderiv ℝ φ (t, x) (0, 1)| := abs_mul _ _
    calc
      |source t x| ≤ |η (u t x) * fderiv ℝ φ (t, x) (1, 0)| +
          |q (u t x) * fderiv ℝ φ (t, x) (0, 1)| := by
        unfold source
        exact abs_add_le _ _
      _ = |η (u t x)| * |fderiv ℝ φ (t, x) (1, 0)| +
          |q (u t x)| * |fderiv ℝ φ (t, x) (0, 1)| := by rw [h1, h2]
      _ ≤ Mη * Mt + Mq * Mx :=
        add_le_add
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη _ hu) (hMt t x) (abs_nonneg _) hMη0)
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMq _ hu) (hMx t x) (abs_nonneg _) hMq0)
  have hsupp (t x : ℝ) (hx : R ≤ |x|) : φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 :=
    hR t x (hx.trans (le_max_right |t| |x|))
  have habs (x : ℝ) (hx : x ∉ Ioc (-R) R) : R ≤ |x| := by
    by_cases hxa : x ≤ -R
    · rw [abs_of_nonpos (hxa.trans (neg_nonpos.mpr hRpos.le))]
      linarith
    · have hxb : R < x := by
        by_contra hxb
        exact hx ⟨not_le.mp hxa, not_lt.mp hxb⟩
      exact hxb.le.trans (le_abs_self x)
  have hcut (t : ℝ) {g : ℝ → ℝ} (hg : ∀ x, R ≤ |x| → g x = 0) :
      ∫ x, g x = ∫ x in (-R)..R, g x := by
    rw [intervalIntegral.integral_of_le (neg_le_self hRpos.le)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hg x (habs x hx)).symm
  let K : ℝ := (Mη * Mt + Mq * Mx) * (2 * R)
  have hSle (t : ℝ) : |S t| ≤ K := by
    have hcutS : S t = ∫ x in (-R)..R, source t x :=
      hcut t fun x hx ↦ by
        unfold source
        rw [(hsupp t x hx).2, zero_apply, zero_apply, mul_zero, mul_zero, add_zero]
    rw [hcutS]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x ↦ source t x) (C := Mη * Mt + Mq * Mx) (a := -R) (b := R)
      (fun x _ ↦ by
        rw [Real.norm_eq_abs]
        exact hsrc t x)
    have habsR : |R - (-R)| = 2 * R := by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith : 0 ≤ R + R)]
      ring
    rw [Real.norm_eq_abs, habsR] at hnorm
    simpa [K] using hnorm
  have hzero_large (t : ℝ) (ht : R ≤ |t|) (x : ℝ) : source t x = 0 := by
    unfold source
    rw [(hR t x ((le_max_left |t| |x|).trans' ht)).2, zero_apply, zero_apply, mul_zero,
      mul_zero, add_zero]
  have hS0 (t : ℝ) (ht : R ≤ t) : S t = 0 :=
    integral_eq_zero_of_ae <| Eventually.of_forall fun x ↦
      hzero_large t (by rw [abs_of_nonneg (hRpos.le.trans ht)]; exact ht) x
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt J (S t) t :=
    hasDerivAt_rarefactionEntropyMass hf hcv hlr hη hq hH hφ ht
  have hint : IntegrableOn S (Ioi 0) := by
    have h1 : IntegrableOn S (Ioc 0 R) := by
      have hderJ : IntegrableOn (deriv J) (Ioc 0 R) := by
        rw [IntegrableOn, ← memLp_one_iff_integrable]
        refine MemLp.of_bound (aestronglyMeasurable_deriv J _) K ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, (hder t ht.1).deriv]
        exact hSle t
      exact hderJ.congr_fun (fun t ht ↦ (hder t ht.1).deriv) measurableSet_Ioc
    have h2 : IntegrableOn S (Ioi R) := (integrableOn_zero (s := Ioi R)).congr_fun_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hS0 t ht.le).symm)
    rw [← Ioc_union_Ioi_eq_Ioi hRpos.le]
    exact h1.union h2
  have hcutJ (t : ℝ) : J t = ∫ x in (-R)..R, η (u t x) * φ (t, x) :=
    hcut t fun x hx ↦ by rw [(hsupp t x hx).1, mul_zero]
  have hslice (t : ℝ) : Measurable (fun x ↦ u t x) :=
    (measurable_scalarRarefaction hf hcv hlr).comp (measurable_const.prodMk measurable_id)
  have hJcont : ContinuousWithinAt J (Ici 0) 0 := by
    have hI := intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (a := -R) (b := R) (s := Ici (0 : ℝ))
      (F := fun t x ↦ η (u t x) * φ (t, x)) (bound := fun _ ↦ Mη * Mφ)
      (Eventually.of_forall fun t ↦
        (((hη.measurable.comp (hslice t)).mul (hφ.contDiff.continuous.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self))
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by simpa [Real.norm_eq_abs] using hMη _ (scalarRarefaction_mem_Icc hf hcv hlr t _))
          (by simpa [Real.norm_eq_abs] using hMφ (t, _)) (abs_nonneg _) hMη0)
      intervalIntegrable_const
      (by
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
          rw [ae_iff]
          simp [measure_singleton]
        filter_upwards [hne] with x hx0
        intro _
        exact ((hη.continuousWithinAt (s := univ)).comp
            (continuousWithinAt_scalarRarefaction hf hcv hlr le_rfl (fun _ ↦ hx0))
            (mapsTo_univ _ _)).mul
          (hφ.contDiff.continuous.continuousWithinAt.comp
            (continuousWithinAt_id.prodMk continuousWithinAt_const) (mapsTo_univ _ _)))
    exact hI.congr_of_mem (fun t _ ↦ hcutJ t) (mem_Ici.mpr le_rfl)
  have htail : Tendsto J atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop R] with t ht
    have hJt : J t = 0 := by
      unfold J
      refine integral_eq_zero_of_ae (f := fun x ↦ η (u t x) * φ (t, x))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp
      have habst : R ≤ |t| := by
        rw [abs_of_nonneg (hRpos.le.trans ht)]
        exact ht
      rw [(hR t x ((le_max_left |t| |x|).trans' habst)).1, mul_zero]
    exact hJt.symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0) hJcont hder hint htail
  have hJ0 : J 0 = ∫ x, η (if x < 0 then l else r) * φ (0, x) := by
    unfold J
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hstep : u 0 x = if x < 0 then l else r := by
      unfold u
      rw [scalarRarefaction_def]
      exact if_pos (le_refl (0 : ℝ))
    dsimp
    exact congr_arg (fun z ↦ η z * φ (0, x)) hstep
  rw [hftc]
  rw [hJ0]
  ring

/-- **Gap 17.4.** The rarefaction fan for a strictly convex flux uses the
inverse derivative between the two characteristic edge speeds. -/
theorem isScalarEntropySolution_rarefaction {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) :
    let init := fun x : ℝ ↦ if x < 0 then l else r
    let fan := fun t x : ℝ ↦
      if t ≤ 0 then init x else if x / t ≤ deriv f l then l
      else if deriv f r ≤ x / t then r else Function.invFun (deriv f) (x / t)
    IsScalarEntropySolution f init fan := by
  intro init fan
  have hfan : fan = scalarRarefaction f l r := by
    ext t x
    dsimp only [fan, init, scalarRarefaction, scalarRarefactionProfile]
  have hinit : init = fun x : ℝ ↦ if x < 0 then l else r := rfl
  rw [isScalarEntropySolution_iff]
  refine ⟨?_, ⟨max |l| |r|, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hfan]
    exact measurable_scalarRarefaction hf hcv hlr
  · intro t _ x
    rw [hfan]
    exact abs_scalarRarefaction_le hf hcv hlr t x
  · rw [hfan]
    exact Eventually.of_forall fun x ↦ by rw [scalarRarefaction, if_pos le_rfl]
  · intro s hs R hR
    rw [hfan]
    exact continuousOn_scalarRarefaction_localL1 hf hcv hlr hs hR
  · rw [hfan, hinit, isWeakConservationLaw_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((locallyIntegrable_const (max |l| |r|)).mono
        (measurable_scalarRarefaction hf hcv hlr).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg
            (le_trans (abs_nonneg l) (le_max_left _ _))] using
            abs_scalarRarefaction_le hf hcv hlr p.1 p.2)).locallyIntegrableOn
        (Ici (0 : ℝ) ×ˢ univ)
    · obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hf.continuous.continuousOn : ContinuousOn f (Icc l r))
      have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf l ⟨le_rfl, hlr.le⟩)
      exact ((locallyIntegrable_const Mf).mono
        ((hf.continuous.measurable.comp
          (measurable_scalarRarefaction hf hcv hlr)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg hMf0] using
            hMf _ (scalarRarefaction_mem_Icc hf hcv hlr p.1 p.2))).locallyIntegrableOn
        (Ici (0 : ℝ) ×ˢ univ)
    · refine LocallyIntegrable.congr
        (f := fun x : ℝ ↦ if x ∈ Iio (0 : ℝ) then l else r)
        (locallyIntegrable_ite_const (S := Iio (0 : ℝ)) measurableSet_Iio l r) ?_
      filter_upwards with x
      by_cases hx : x < 0
      · rw [if_pos (mem_Iio.mpr hx), if_pos hx]
      · rw [if_neg (fun h ↦ hx (mem_Iio.mp h)), if_neg hx]
    · intro φ hφ
      have hbal := rarefaction_entropy_balance (c0 := 0) hf hcv hlr continuous_id hf.continuous
        (fun _ _ _ ↦ hasDerivAt_fluxPotential hf _) hφ
      simp only [smul_eq_mul] at hbal ⊢
      have hspace (t x : ℝ) :
          fderiv ℝ φ (t, x) (1, 0) * scalarRarefaction f l r t x +
            fderiv ℝ φ (t, x) (0, 1) * f (scalarRarefaction f l r t x) =
          id (scalarRarefaction f l r t x) * fderiv ℝ φ (t, x) (1, 0) +
            f (scalarRarefaction f l r t x) * fderiv ℝ φ (t, x) (0, 1) := by
        rw [id_eq]
        ring
      have htrace (x : ℝ) : φ (0, x) * (if x < 0 then l else r) =
          id (if x < 0 then l else r) * φ (0, x) := by
        rw [id_eq]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ integral_congr_ae
          (Eventually.of_forall fun x ↦ hspace t x))]
      rw [integral_congr_ae (Eventually.of_forall htrace)]
      exact hbal
  · intro c φ hφ _
    rw [hfan, hinit]
    exact le_of_eq (rarefaction_entropy_balance hf hcv hlr
      (continuous_abs.comp (continuous_id.sub continuous_const))
      (continuous_kruzkovFlux hf.continuous c)
      (fun _ _ hne ↦ hasDerivAt_kruzkovPotential_of_ne hf hne) hφ).symm

end NASC

