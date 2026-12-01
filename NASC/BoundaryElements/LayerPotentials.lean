/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.FiniteElements
public import NASC.Support.BestApproximation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import NASC.Galerkin
import NASC.Support.Analysis

/-!
# Layer potentials and boundary elements

Single-layer jumps, the fractional trace estimate and coercivity of the Newton kernel,
and stable Galerkin approximation for compact perturbations of coercive forms.
The stability proof uses Mathlib's Fredholm alternative and coercive isomorphism theorem,
and convergence in operator norm after composition with a compact map.

## Notation

`ℝ³` is local notation for `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, the Euclidean space in
which TauCeti's Lipschitz domains and traces are set up; its boundaries carry
`NASC.frontierMeasure`.

## Main definitions

* `NASC.circleSingleLayer`: the logarithmic single-layer potential of a circle.
* `NASC.newtonSingleLayer`: the Newton single-layer potential of a surface measure.
* `NASC.boundaryHhalfNormSq`, `NASC.boundaryHminusHalfNorm`: the boundary `H^{1/2}` norm and
  its dual norm, both extended-valued.

## Main results

* `NASC.exists_circleSingleLayer_normal_jump`: the jump relation of the normal derivative.
* `NASC.exists_newtonSingleLayer_trace_bound`: mapping property `H^{-1/2} → H^{1/2}`.
* `NASC.exists_newtonSingleLayer_elliptic_bound`: ellipticity of the single-layer form.
* `NASC.eventually_galerkin_wellPosed_compactPerturbation`: Galerkin stability for compact
  perturbations of coercive operators.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Interval

local notation "ℝ³" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

/-- The planar logarithmic single-layer potential on the radius-$R$ circle, with the density
`φ` given as a function of the angle. -/
def circleSingleLayer (R : ℝ) (φ : ℝ → ℝ) (z : ℂ) : ℝ :=
  -(R / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * Complex.exp (t * Complex.I)‖ * φ t

/-- The defining formula of `NASC.circleSingleLayer`. -/
theorem circleSingleLayer_def (R : ℝ) (φ : ℝ → ℝ) (z : ℂ) :
    circleSingleLayer R φ z = -(R / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * Complex.exp (t * Complex.I)‖ * φ t :=
  (rfl)

section CircleJump

open Complex
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

/-- Norm of a nonnegative real multiple of a unit complex exponential. -/
private theorem norm_real_mul_exp {r θ : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]

/-- The angular integral of `log ‖z - R e^{it}‖` is the circle mean of that logarithm. -/
private theorem integral_log_norm_circle {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * exp (t * I)‖ =
      2 * Real.pi * (Real.log R + Real.posLog (‖z‖ / R)) := by
  have havg := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := z) (c := (0 : ℂ)) (R := R) hR.ne'
  rw [Real.circleAverage_def] at havg
  simp only [circleMap, zero_add, smul_eq_mul, zero_sub, norm_neg] at havg
  have hquot : R⁻¹ * ‖z‖ = ‖z‖ / R := inv_mul_eq_div R ‖z‖
  rw [hquot] at havg
  have hcongr :
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * exp (t * I)‖) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖(R : ℝ) * exp (t * I) - z‖ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [norm_sub_rev]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  calc
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * exp (t * I)‖
        = ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖(R : ℝ) * exp (t * I) - z‖ := hcongr
    _ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖(R : ℝ) * exp (t * I) - z‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    _ = (2 * Real.pi) * (Real.log R + Real.posLog (‖z‖ / R)) := by rw [havg]

/-- A constant density has the closed radial profile `-c R (log R + log⁺ (r / R))`. -/
private theorem circleSingleLayer_const {R r θ c : ℝ} (hr : 0 ≤ r) (hR : 0 < R) :
    circleSingleLayer R (fun _ => c) ((r : ℂ) * exp (θ * I)) =
      c * (-R * (Real.log R + Real.posLog (r / R))) := by
  rw [circleSingleLayer, intervalIntegral.integral_mul_const]
  have hnorm : ‖(r : ℂ) * exp (θ * I)‖ = r := norm_real_mul_exp hr
  rw [integral_log_norm_circle hR, hnorm]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  set X := Real.log R + Real.posLog (r / R)
  have hcancel : -(R / (2 * Real.pi)) * (2 * Real.pi) = -R := by
    rw [neg_eq_neg_one_mul, mul_assoc, div_mul_cancel₀ _ hpi, neg_one_mul]
  calc
    -(R / (2 * Real.pi)) * ((2 * Real.pi) * X * c)
        = (-(R / (2 * Real.pi)) * (2 * Real.pi)) * (X * c) := by ring
    _ = (-R) * (X * c) := by rw [hcancel]
    _ = c * (-R * X) := by ring

/-- Inside the circle a constant density is radially constant, so its derivative vanishes. -/
private theorem hasDerivAt_circleSingleLayer_const_of_lt {R r θ c : ℝ}
    (hr0 : 0 < r) (hrR : r < R) :
    HasDerivAt (fun s : ℝ => circleSingleLayer R (fun _ => c) ((s : ℂ) * exp (θ * I))) 0 r := by
  have hR : 0 < R := hr0.trans hrR
  have heq : (fun s : ℝ => circleSingleLayer R (fun _ => c) ((s : ℂ) * exp (θ * I))) =ᶠ[𝓝 r]
      fun _ => c * (-R * Real.log R) := by
    filter_upwards [Ioo_mem_nhds hr0 hrR] with s hs
    have hpos : Real.posLog (s / R) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (div_nonneg hs.1.le hR.le)]
      exact (div_le_one hR).2 hs.2.le
    rw [circleSingleLayer_const hs.1.le hR, hpos, add_zero]
  exact (hasDerivAt_const r (c * (-R * Real.log R))).congr_of_eventuallyEq heq

/-- Outside the circle a constant density has radial derivative `c * (-R / r)`. -/
private theorem hasDerivAt_circleSingleLayer_const_of_gt {R r θ c : ℝ}
    (hR : 0 < R) (hr : R < r) :
    HasDerivAt (fun s : ℝ => circleSingleLayer R (fun _ => c) ((s : ℂ) * exp (θ * I)))
      (c * (-R / r)) r := by
  have heq : (fun s : ℝ => circleSingleLayer R (fun _ => c) ((s : ℂ) * exp (θ * I))) =ᶠ[𝓝 r]
      fun s => c * (-R * Real.log s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : 0 < s := hR.trans hs
    have hpos : Real.posLog (s / R) = Real.log (s / R) :=
      Real.posLog_eq_log <| by
        rw [abs_of_pos (div_pos hs0 hR)]
        exact ((one_lt_div hR).2 hs).le
    rw [circleSingleLayer_const hs0.le hR, hpos, Real.log_div hs0.ne' hR.ne']
    ring
  have hlog : HasDerivAt (fun s => c * (-R * Real.log s)) (c * (-R * r⁻¹)) r := by
    exact ((Real.hasDerivAt_log (hR.trans hr).ne').const_mul (-R)).const_mul c
  exact (hlog.congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- Off the circle, `t ↦ log ‖r e^{iθ} - R e^{it}‖` is continuous. -/
private theorem continuous_log_norm_circle {R r θ : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≠ R) :
    Continuous fun t : ℝ => Real.log ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ := by
  have hexp : Continuous fun t : ℝ => exp (t * I) :=
    continuous_exp.comp ((continuous_mul_const (I : ℂ)).comp continuous_ofReal)
  have hpath : Continuous fun t : ℝ => (r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I) :=
    continuous_const.sub ((continuous_const_mul ((R : ℂ))).comp hexp)
  have hpos : ∀ t : ℝ, (r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I) ≠ 0 := by
    intro t hzero
    have hrn : ‖(r : ℂ) * exp (θ * I)‖ = r := norm_real_mul_exp hr
    have hRn : ‖(R : ℂ) * exp (t * I)‖ = R := norm_real_mul_exp hR.le
    have hsub : |r - R| = 0 := by
      have hle := abs_norm_sub_norm_le ((r : ℂ) * exp (θ * I)) ((R : ℂ) * exp (t * I))
      rw [hzero, norm_zero, hrn, hRn] at hle
      exact le_antisymm hle (abs_nonneg _)
    exact hrR (sub_eq_zero.mp (abs_eq_zero.mp hsub))
  exact Real.continuousOn_log.comp_continuous (continuous_norm.comp hpath) fun t =>
    norm_ne_zero_iff.mpr (hpos t)

/-- The single layer is linear in the density, off the circle where the integrand is continuous. -/
private theorem circleSingleLayer_add {R r θ : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≠ R)
    {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    circleSingleLayer R (fun t => φ t + ψ t) ((r : ℂ) * exp (θ * I)) =
      circleSingleLayer R φ ((r : ℂ) * exp (θ * I)) +
        circleSingleLayer R ψ ((r : ℂ) * exp (θ * I)) := by
  have hlog := continuous_log_norm_circle (θ := θ) hr hR hrR
  have h1 : IntervalIntegrable (fun t => Real.log ‖(r : ℂ) * exp (θ * I) -
      (R : ℂ) * exp (t * I)‖ * φ t) volume 0 (2 * Real.pi) :=
    (hlog.mul hφ).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => Real.log ‖(r : ℂ) * exp (θ * I) -
      (R : ℂ) * exp (t * I)‖ * ψ t) volume 0 (2 * Real.pi) :=
    (hlog.mul hψ).intervalIntegrable _ _
  rw [circleSingleLayer, circleSingleLayer, circleSingleLayer]
  have hfun : (fun t : ℝ => Real.log ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ *
        (φ t + ψ t)) =
      fun t : ℝ => Real.log ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ * φ t +
        Real.log ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ * ψ t := by
    ext t
    ring
  rw [hfun, intervalIntegral.integral_add h1 h2]
  ring

/-- Radial derivative of `log ‖r e^{iθ} - R e^{it}‖`. The value is `0` when the points coincide. -/
private def circleRadialKernel (R θ r t : ℝ) : ℝ :=
  ⟪(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I), exp (θ * I)⟫_ℝ /
    ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ ^ 2

/-- Off the diagonal, the radial derivative of the logarithm is `circleRadialKernel`. -/
private theorem hasDerivAt_log_norm_radial {R θ r t : ℝ}
    (hne : (r : ℂ) * exp (θ * I) ≠ (R : ℂ) * exp (t * I)) :
    HasDerivAt (fun s : ℝ => Real.log ‖(s : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖)
      (circleRadialKernel R θ r t) r := by
  set c : ℂ := exp (θ * I)
  set w : ℂ := (R : ℂ) * exp (t * I)
  have hcast := ofRealCLM.hasDerivAt (x := r)
  simp only [ofRealCLM_apply, ofReal_one] at hcast
  have hpath : HasDerivAt (fun s : ℝ => (s : ℂ) * c - w) c r := by
    have hsub := (hcast.mul_const c).sub (hasDerivAt_const r w)
    simp only [one_mul, sub_zero] at hsub
    exact hsub
  have hsq := hpath.norm_sq
  have hnz : ‖(r : ℂ) * c - w‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact hne
  have hlog := (hsq.log (pow_ne_zero 2 hnz)).const_mul (1 / 2)
  have hfun : (fun s : ℝ => Real.log ‖(s : ℂ) * c - w‖) =
      fun s : ℝ => (1 / 2) * Real.log (‖(s : ℂ) * c - w‖ ^ 2) := by
    ext s
    rw [Real.log_pow, one_div]
    have hcoe : (↑(2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
    rw [hcoe, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  have hder : (1 / 2) * ((2 * ⟪(r : ℂ) * c - w, c⟫_ℝ) / ‖(r : ℂ) * c - w‖ ^ 2) =
      ⟪(r : ℂ) * c - w, c⟫_ℝ / ‖(r : ℂ) * c - w‖ ^ 2 := by
    have htwo : (1 / 2) * (2 : ℝ) = 1 := by norm_num
    rw [mul_div_assoc, ← mul_assoc, htwo, one_mul]
  exact (hlog.congr_deriv hder).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

/-- A positive radius separated from `R` keeps the radial kernel bounded by `2 / |r - R|`. -/
private theorem abs_circleRadialKernel_le {R θ r t x : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hrR : r ≠ R) (hdist : |r - R| / 2 < |x - R|) :
    |circleRadialKernel R θ x t| ≤ 2 / |r - R| := by
  set c : ℂ := exp (θ * I)
  set f : ℂ := (x : ℂ) * c - (R : ℂ) * exp (t * I)
  have hrn : ‖(x : ℂ) * c‖ = x := norm_real_mul_exp hx.le
  have hRn : ‖(R : ℂ) * exp (t * I)‖ = R := norm_real_mul_exp hR.le
  have hlower : |x - R| ≤ ‖f‖ := by
    have hle := abs_norm_sub_norm_le ((x : ℂ) * c) ((R : ℂ) * exp (t * I))
    rw [hrn, hRn] at hle
    simpa [f] using hle
  have hr0 : 0 < |r - R| := abs_pos.mpr (sub_ne_zero.mpr hrR)
  have hgt : |r - R| / 2 < ‖f‖ := hdist.trans_le hlower
  have hpos : 0 < ‖f‖ := (div_pos hr0 two_pos).trans hgt
  have hinner : |⟪f, c⟫_ℝ| ≤ ‖f‖ := by
    have hc1 : ‖c‖ = 1 := by
      unfold c
      rw [norm_exp_ofReal_mul_I]
    have hle := abs_real_inner_le_norm f c
    rwa [hc1, mul_one] at hle
  have hfrac : |⟪f, c⟫_ℝ| / ‖f‖ ^ 2 ≤ 1 / ‖f‖ := by
    calc
      |⟪f, c⟫_ℝ| / ‖f‖ ^ 2 ≤ ‖f‖ / ‖f‖ ^ 2 :=
        div_le_div_of_nonneg_right hinner (sq_nonneg ‖f‖)
      _ = 1 / ‖f‖ := by rw [pow_two, ← div_div, div_self (ne_of_gt hpos)]
  have hinv : 1 / ‖f‖ ≤ 2 / |r - R| := by
    rw [div_le_div_iff₀ hpos hr0]
    linarith
  calc
    |circleRadialKernel R θ x t| = |⟪f, c⟫_ℝ| / ‖f‖ ^ 2 := by
      rw [circleRadialKernel, abs_div, abs_of_nonneg (sq_nonneg ‖f‖)]
    _ ≤ 1 / ‖f‖ := hfrac
    _ ≤ 2 / |r - R| := hinv

/-- The kernel is continuous in the angle whenever the field point is off the circle. -/
private theorem continuous_circleRadialKernel {R θ r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≠ R) : Continuous fun t : ℝ => circleRadialKernel R θ r t := by
  have hexp : Continuous fun t : ℝ => exp (t * I) :=
    continuous_exp.comp ((continuous_mul_const (I : ℂ)).comp continuous_ofReal)
  have hpath : Continuous fun t : ℝ => (r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I) :=
    continuous_const.sub ((continuous_const_mul ((R : ℂ))).comp hexp)
  have hne : ∀ t : ℝ, (r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I) ≠ 0 := by
    intro t hzero
    have hrn : ‖(r : ℂ) * exp (θ * I)‖ = r := norm_real_mul_exp hr.le
    have hRn : ‖(R : ℂ) * exp (t * I)‖ = R := norm_real_mul_exp hR.le
    have hsub : |r - R| = 0 := by
      have hle := abs_norm_sub_norm_le ((r : ℂ) * exp (θ * I)) ((R : ℂ) * exp (t * I))
      rw [hzero, norm_zero, hrn, hRn] at hle
      exact le_antisymm hle (abs_nonneg _)
    exact hrR (sub_eq_zero.mp (abs_eq_zero.mp hsub))
  have hden : Continuous fun t : ℝ =>
      ‖(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ ^ 2 :=
    (continuous_norm.comp hpath).pow 2
  have hnum : Continuous fun t : ℝ =>
      ⟪(r : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I), exp (θ * I)⟫_ℝ :=
    hpath.inner (𝕜 := ℝ) (continuous_const : Continuous fun _ : ℝ => exp (θ * I))
  unfold circleRadialKernel
  exact hnum.div hden fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t))

/-- Differentiate under the integral off the circle. -/
private theorem hasDerivAt_circleSingleLayer_off {R θ r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≠ R) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    HasDerivAt (fun s : ℝ => circleSingleLayer R φ ((s : ℂ) * exp (θ * I)))
      (-(R / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), circleRadialKernel R θ r t * φ t) r := by
  let δ : ℝ := min (r / 2) (|r - R| / 2)
  have hδ : 0 < δ :=
    lt_min_iff.mpr ⟨div_pos hr two_pos, div_pos (abs_pos.mpr (sub_ne_zero.mpr hrR)) two_pos⟩
  let s : Set ℝ := Ioo (r - δ) (r + δ)
  have hs : s ∈ 𝓝 r := Ioo_mem_nhds (sub_lt_self r hδ) (lt_add_of_pos_right r hδ)
  let F : ℝ → ℝ → ℝ := fun x t =>
    Real.log ‖(x : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ * φ t
  let F' : ℝ → ℝ → ℝ := fun x t => circleRadialKernel R θ x t * φ t
  have hsep : ∀ x ∈ s, 0 < x ∧ |r - R| / 2 < |x - R| := by
    intro x hx
    have hclose : |x - r| < |r - R| / 2 := by
      have habs : |x - r| < δ := by
        rw [abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact habs.trans_le (min_le_right _ _)
    have hx0 : 0 < x := by
      have hδle : δ ≤ r / 2 := min_le_left _ _
      linarith [hx.1]
    have htri : |r - R| ≤ |x - R| + |x - r| := by
      have hsum : (x - R) + (r - x) = r - R := by ring
      have hnorm := norm_add_le (x - R) (r - x)
      rw [hsum] at hnorm
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
      rwa [abs_sub_comm r x] at hnorm
    exact ⟨hx0, by linarith⟩
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (a := 0) (b := 2 * Real.pi) (μ := volume)
    (bound := fun t => (2 / |r - R|) * |φ t|) hs
    (hF_meas := by
      filter_upwards [hs] with x hx
      have hxR : x ≠ R := by
        intro h
        have := (hsep x hx).2
        rw [h, sub_self, abs_zero] at this
        linarith [abs_nonneg (r - R)]
      exact ((continuous_log_norm_circle (θ := θ) (hsep x hx).1.le hR hxR).mul
        hφ).aestronglyMeasurable)
    (hF_int := ((continuous_log_norm_circle (θ := θ) hr.le hR hrR).mul hφ).intervalIntegrable
      _ _)
    (hF'_meas := ((continuous_circleRadialKernel hr hR hrR).mul hφ).aestronglyMeasurable)
    (h_bound := Eventually.of_forall fun t _ x hx => by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_circleRadialKernel_le (hsep x hx).1 hR hrR (hsep x hx).2) (abs_nonneg _))
    (bound_integrable := (continuous_const.mul hφ.abs).intervalIntegrable _ _)
    (h_diff := Eventually.of_forall fun t _ x hx => by
      have hxR : (x : ℂ) * exp (θ * I) ≠ (R : ℂ) * exp (t * I) := by
        intro hzero
        have hnorm : ‖(x : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ = 0 := by
          rw [hzero, sub_self, norm_zero]
        have hlower : |x - R| ≤ 0 := by
          have hrn : ‖(x : ℂ) * exp (θ * I)‖ = x := norm_real_mul_exp (hsep x hx).1.le
          have hRn : ‖(R : ℂ) * exp (t * I)‖ = R := norm_real_mul_exp hR.le
          have hle := abs_norm_sub_norm_le ((x : ℂ) * exp (θ * I)) ((R : ℂ) * exp (t * I))
          rw [hnorm, hrn, hRn] at hle
          exact le_trans (le_abs_self _) (by simpa using hle)
        have hlt := (hsep x hx).2
        have hnn : 0 ≤ |r - R| / 2 := div_nonneg (abs_nonneg _) (by norm_num)
        have habs0 : |x - R| = 0 := le_antisymm hlower (abs_nonneg _)
        rw [habs0] at hlt
        exact not_lt_of_ge hnn hlt
      simpa [F, F'] using (hasDerivAt_log_norm_radial hxR).mul_const (φ t))
  have hlayer := hint.2.const_mul (-(R / (2 * Real.pi)))
  simpa [circleSingleLayer, F, F'] using hlayer

/-- Reduce `t - θ` to the interval `(-π, π]`. -/
private theorem exists_circleAngle (θ t : ℝ) : ∃ α : ℝ, |α| ≤ Real.pi ∧
    exp ((t - θ) * I) = exp (α * I) ∧
      ∀ {φ : ℝ → ℝ}, Function.Periodic φ (2 * Real.pi) → φ t = φ (θ + α) := by
  set α : ℝ := toIocMod Real.two_pi_pos (-Real.pi) (t - θ)
  set n : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) (t - θ)
  have habs : |α| ≤ Real.pi := by
    rw [abs_le]
    refine ⟨(left_lt_toIocMod Real.two_pi_pos (-Real.pi) (t - θ)).le, ?_⟩
    have hright := toIocMod_le_right Real.two_pi_pos (-Real.pi) (t - θ)
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [hpi] at hright
  have hsub : (t - θ) - α = n * (2 * Real.pi) := by
    unfold α n
    exact self_sub_toIocMod_eq_mul Real.two_pi_pos (-Real.pi) (t - θ)
  have hexp : exp ((t - θ) * I) = exp (α * I) := by
    have hsum : (t : ℂ) - θ = (α : ℂ) + (n : ℂ) * (2 * Real.pi) := by
      have hlin : t - θ = α + (n : ℝ) * (2 * Real.pi) := by linarith [hsub]
      exact_mod_cast hlin
    rw [hsum, add_mul, exp_add]
    have hexp1 : exp (((n : ℂ) * (2 * Real.pi)) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      ring
    rw [hexp1, mul_one]
  have hper : ∀ {φ : ℝ → ℝ}, Function.Periodic φ (2 * Real.pi) → φ t = φ (θ + α) := by
    intro φ hφ
    have hshift : t - n * (2 * Real.pi) = θ + α := by
      linarith [hsub]
    rw [← hshift]
    exact (hφ.sub_int_mul_eq (x := t) n).symm
  exact ⟨α, habs, hexp, hper⟩

/-- Differentiating a periodic function preserves the period. -/
private theorem periodic_deriv {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi)) :
    Function.Periodic (deriv φ) (2 * Real.pi) := by
  intro x
  rw [← deriv_comp_add_const (f := φ) (a := 2 * Real.pi)]
  have hfun : (fun y => φ (y + 2 * Real.pi)) = φ := funext hper
  rw [hfun]

/-- A `C²` periodic function has bounded derivative. -/
private theorem exists_abs_deriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖deriv φ x‖ ≤ M := by
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hper' : Function.Periodic (deriv φ) (2 * Real.pi) := periodic_deriv hper
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_of_lt Real.two_pi_pos)) hcont.abs.continuousOn
  refine ⟨|deriv φ x|, abs_nonneg _, fun y => ?_⟩
  set z : ℝ := toIcoMod Real.two_pi_pos 0 y
  set n : ℤ := toIcoDiv Real.two_pi_pos 0 y
  have hzmem : z ∈ Icc 0 (2 * Real.pi) := by
    have hz := toIcoMod_mem_Ico Real.two_pi_pos 0 y
    rw [zero_add] at hz
    exact Ico_subset_Icc_self hz
  have hsub : y - z = n * (2 * Real.pi) := by
    unfold z n
    exact self_sub_toIcoMod_eq_mul Real.two_pi_pos 0 y
  have hy : y = z + n * (2 * Real.pi) := (sub_eq_iff_eq_add').mp hsub
  rw [hy, hper'.int_mul n z, Real.norm_eq_abs]
  exact hmax hzmem

/-- The mean value inequality for a function with derivative bounded by `M`. -/
private theorem abs_sub_le_mul_abs {φ : ℝ → ℝ} {M : ℝ} (hdiff : Differentiable ℝ φ)
    (hbound : ∀ x, ‖deriv φ x‖ ≤ M) (x y : ℝ) : |φ x - φ y| ≤ M * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff.differentiableAt) (fun z _ => hbound z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- The radial kernel is the real part of the rotated chord, over its squared length. -/
private theorem circleRadialKernel_rotate (R θ r t α : ℝ)
    (hα : exp ((t - θ) * I) = exp (α * I)) :
    circleRadialKernel R θ r t =
      ⟪(r : ℂ) - (R : ℂ) * exp (α * I), (1 : ℂ)⟫_ℝ /
        ‖(r : ℂ) - (R : ℂ) * exp (α * I)‖ ^ 2 := by
  set c : ℂ := exp (θ * I)
  set g : ℂ := (r : ℂ) - (R : ℂ) * exp (α * I)
  have hc : c * exp (α * I) = exp (t * I) := by
    rw [← hα, ← exp_add]
    congr 1
    ring
  have hf : (r : ℂ) * c - (R : ℂ) * exp (t * I) = c * g := by
    unfold g
    rw [mul_sub, mul_comm c (r : ℂ)]
    congr 1
    rw [← mul_assoc, mul_comm c (R : ℂ), mul_assoc, hc]
  have hinner : ⟪c * g, c⟫_ℝ = ⟪g, (1 : ℂ)⟫_ℝ := by
    simp only [Complex.inner]
    have hcalc : c * conj (c * g) = conj g := by
      calc
        c * conj (c * g) = c * (conj c * conj g) := by rw [map_mul]
        _ = (c * conj c) * conj g := by rw [← mul_assoc]
        _ = (normSq c : ℂ) * conj g := by rw [mul_conj]
        _ = conj g := by
          rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one, one_mul]
    rw [hcalc, one_mul]
  have hnorm : ‖c * g‖ = ‖g‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [circleRadialKernel, hf, hinner, hnorm]

/-- Squared distance from `r` to the point `R e^{iα}`. -/
private theorem normSq_radial (r R α : ℝ) :
    ‖(r : ℂ) - (R : ℂ) * exp (α * I)‖ ^ 2 =
      (r - R) ^ 2 + 2 * r * R * (1 - Real.cos α) := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  have hre : ((r : ℂ) - (R : ℂ) * exp (α * I)).re = r - R * Real.cos α := by
    rw [sub_re, ofReal_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  have him : ((r : ℂ) - (R : ℂ) * exp (α * I)).im = -(R * Real.sin α) := by
    rw [sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  rw [hre, him]
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  calc
    (r - R * Real.cos α) * (r - R * Real.cos α) +
        (-(R * Real.sin α)) * -(R * Real.sin α)
        = (r - R * Real.cos α) ^ 2 + (R * Real.sin α) ^ 2 := by ring
    _ = r ^ 2 - 2 * r * R * Real.cos α +
          R ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = r ^ 2 - 2 * r * R * Real.cos α + R ^ 2 := by rw [htrig, mul_one]
    _ = (r - R) ^ 2 + 2 * r * R * (1 - Real.cos α) := by ring

/-- Real part of the rotated chord. -/
private theorem real_inner_radial (r R α : ℝ) :
    ⟪(r : ℂ) - (R : ℂ) * exp (α * I), (1 : ℂ)⟫_ℝ = r - R * Real.cos α := by
  have hre : ((r : ℂ) - (R : ℂ) * exp (α * I)).re = r - R * Real.cos α := by
    rw [sub_re, ofReal_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  rw [Complex.inner, one_mul, conj_re, hre]

/-- On the circle, away from the observation angle, the radial kernel equals `1 / (2R)`. -/
private theorem circleRadialKernel_at_radius {R θ t : ℝ} (hR : 0 < R)
    (hdiff : exp (t * I) ≠ exp (θ * I)) : circleRadialKernel R θ R t = 1 / (2 * R) := by
  obtain ⟨α, hαabs, hexp, -⟩ := exists_circleAngle θ t
  have hα : α ≠ 0 := by
    intro h0
    apply hdiff
    have h1 : exp ((t - θ) * I) = 1 := by
      rw [hexp, h0, Complex.ofReal_zero, zero_mul, exp_zero]
    calc
      exp (t * I) = exp ((t - θ) * I + θ * I) := by
        congr 1
        ring
      _ = exp ((t - θ) * I) * exp (θ * I) := by rw [exp_add]
      _ = exp (θ * I) := by rw [h1, one_mul]
  have hcos : Real.cos α ≠ 1 := by
    intro hc
    have hlt1 : -(2 * Real.pi) < α := by linarith [(abs_le.mp hαabs).1, Real.pi_pos]
    have hlt2 : α < 2 * Real.pi := by linarith [(abs_le.mp hαabs).2, Real.pi_pos]
    exact hα ((Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hc)
  rw [circleRadialKernel_rotate R θ R t α hexp, real_inner_radial, normSq_radial]
  have hre : R - R * Real.cos α = R * (1 - Real.cos α) := by ring
  have hden : (R - R) ^ 2 + 2 * R * R * (1 - Real.cos α) =
      2 * R ^ 2 * (1 - Real.cos α) := by ring
  rw [hre, hden]
  have hne : 1 - Real.cos α ≠ 0 := sub_ne_zero.mpr (ne_comm.mp hcos)
  rw [mul_div_mul_right _ _ hne]
  have hden' : 2 * R ^ 2 = R * (2 * R) := by ring
  rw [hden', ← div_div, div_self hR.ne']

/-- A density vanishing at `θ` does not see the kernel singularity. -/
private theorem abs_circleRadialKernel_mul_sub_le {R θ t : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    {M : ℝ} (hdiff : Differentiable ℝ φ) (hbound : ∀ x, ‖deriv φ x‖ ≤ M)
    (hper : Function.Periodic φ (2 * Real.pi)) {r : ℝ} (hr : R / 2 ≤ r) (_hrR : r ≠ R) :
    |circleRadialKernel R θ r t * (φ t - φ θ)| ≤ M * Real.pi * Real.sqrt 2 / (2 * R) := by
  have hC : 0 ≤ M * Real.pi * Real.sqrt 2 / (2 * R) := by
    have hM : 0 ≤ M := le_trans (norm_nonneg (deriv φ 0)) (hbound 0)
    positivity
  obtain ⟨α, hαabs, hexp, hφeq⟩ := exists_circleAngle θ t
  have hφt : φ t = φ (θ + α) := hφeq hper
  by_cases hα : α = 0
  · rw [hφt, hα, add_zero, sub_self, mul_zero, abs_zero]
    exact hC
  · have hr0 : 0 < r := lt_of_lt_of_le (half_pos hR) hr
    set g : ℂ := (r : ℂ) - (R : ℂ) * exp (α * I)
    have hker := circleRadialKernel_rotate R θ r t α hexp
    have hsq := normSq_radial r R α
    have hlip : |φ t - φ θ| ≤ M * |α| := by
      rw [hφt]
      have hsub : (θ + α) - θ = α := by ring
      have habs := abs_sub_le_mul_abs hdiff hbound (θ + α) θ
      rwa [hsub] at habs
    have hcos : 2 / Real.pi ^ 2 * α ^ 2 ≤ 1 - Real.cos α := by
      have hle := Real.cos_le_one_sub_mul_cos_sq hαabs
      linarith
    have hlower : 4 * r * R * α ^ 2 / Real.pi ^ 2 ≤ ‖g‖ ^ 2 := by
      unfold g
      rw [hsq]
      have hnn : 0 ≤ (r - R) ^ 2 := sq_nonneg _
      have hcoef : 2 * r * R * (2 / Real.pi ^ 2 * α ^ 2) ≤ 2 * r * R * (1 - Real.cos α) := by
        exact mul_le_mul_of_nonneg_left hcos (by positivity)
      have h4 : 4 * r * R * α ^ 2 / Real.pi ^ 2 = 2 * r * R * (2 / Real.pi ^ 2 * α ^ 2) := by
        ring
      linarith
    have hmul : 4 * r * R * α ^ 2 ≤ ‖g‖ ^ 2 * Real.pi ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at hlower
    have hgpos : 0 < ‖g‖ ^ 2 := by
      have hbase : 0 < 4 * r * R * α ^ 2 / Real.pi ^ 2 := by positivity
      exact hbase.trans_le hlower
    have hsqle : M ^ 2 * α ^ 2 / ‖g‖ ^ 2 ≤ M ^ 2 * Real.pi ^ 2 / (4 * r * R) := by
      have hmul' : M ^ 2 * (4 * r * R * α ^ 2) ≤ M ^ 2 * (‖g‖ ^ 2 * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg M)
      rw [div_le_div_iff₀ hgpos (by positivity)]
      have hleft : M ^ 2 * α ^ 2 * (4 * r * R) = M ^ 2 * (4 * r * R * α ^ 2) := by ring
      have hright : M ^ 2 * Real.pi ^ 2 * ‖g‖ ^ 2 = M ^ 2 * (‖g‖ ^ 2 * Real.pi ^ 2) := by ring
      rw [hleft, hright]
      exact hmul'
    have hden : 2 * R ^ 2 ≤ 4 * r * R := by
      have h4 : 4 * (R / 2) ≤ 4 * r := mul_le_mul_of_nonneg_left hr (by norm_num)
      have h5 : 4 * (R / 2) * R ≤ 4 * r * R := mul_le_mul_of_nonneg_right h4 hR.le
      have h6 : 2 * R ^ 2 = 4 * (R / 2) * R := by ring
      linarith
    have hsmaller : M ^ 2 * Real.pi ^ 2 / (4 * r * R) ≤ M ^ 2 * Real.pi ^ 2 / (2 * R ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg M) (sq_nonneg Real.pi))
        (mul_pos two_pos (sq_pos_of_pos hR)) hden
    have hCsq : (M * Real.pi * Real.sqrt 2 / (2 * R)) ^ 2 =
        M ^ 2 * Real.pi ^ 2 / (2 * R ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), pow_two]
      ring
    have habs : |circleRadialKernel R θ r t * (φ t - φ θ)| ≤ M * |α| / ‖g‖ := by
      have hinter : |⟪g, (1 : ℂ)⟫_ℝ| ≤ ‖g‖ := by
        simpa [mul_one] using abs_real_inner_le_norm g (1 : ℂ)
      have hg0 : 0 < ‖g‖ := by
        rw [norm_pos_iff]
        intro hg
        rw [hg, norm_zero, pow_two, mul_zero] at hgpos
        exact lt_irrefl _ hgpos
      rw [hker, abs_mul, abs_div, abs_of_pos hgpos]
      calc
        |⟪g, (1 : ℂ)⟫_ℝ| / ‖g‖ ^ 2 * |φ t - φ θ|
            ≤ ‖g‖ / ‖g‖ ^ 2 * (M * |α|) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hinter (sq_nonneg _)) hlip
            (abs_nonneg _) ?_
          positivity
        _ = M * |α| / ‖g‖ := by
          rw [pow_two, ← div_div, div_self (ne_of_gt hg0), one_div, mul_comm,
            ← div_eq_mul_inv]
    have hsqabs : |circleRadialKernel R θ r t * (φ t - φ θ)| ^ 2 ≤
        (M * Real.pi * Real.sqrt 2 / (2 * R)) ^ 2 := by
      calc
        |circleRadialKernel R θ r t * (φ t - φ θ)| ^ 2 ≤ (M * |α| / ‖g‖) ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = M ^ 2 * α ^ 2 / ‖g‖ ^ 2 := by rw [div_pow, mul_pow, sq_abs]
        _ ≤ M ^ 2 * Real.pi ^ 2 / (4 * r * R) := hsqle
        _ ≤ M ^ 2 * Real.pi ^ 2 / (2 * R ^ 2) := hsmaller
        _ = (M * Real.pi * Real.sqrt 2 / (2 * R)) ^ 2 := by rw [hCsq]
    exact le_of_sq_le_sq hsqabs hC

/-- Both one-sided limits of the kernel times a density difference agree. -/
private theorem tendsto_circleRadialKernel_mul_sub {R θ t : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) {l : Filter ℝ} (hl : l ≤ 𝓝 R) :
    Tendsto (fun r => circleRadialKernel R θ r t * (φ t - φ θ)) l
      (𝓝 ((1 / (2 * R)) * (φ t - φ θ))) := by
  by_cases hzero : φ t = φ θ
  · simp only [hzero, sub_self, mul_zero]
    exact tendsto_const_nhds
  · have hexp : exp (t * I) ≠ exp (θ * I) := by
      intro h
      obtain ⟨α, hαabs, hαexp, hφeq⟩ := exists_circleAngle θ t
      have h1 : exp (α * I) = 1 := by
        rw [← hαexp]
        have hsum : (t - θ) * I = t * I + (-θ) * I := by ring
        rw [hsum, exp_add, h, ← exp_add]
        have hzeroexp : θ * I + (-θ) * I = 0 := by ring
        rw [hzeroexp, exp_zero]
      have hα : α = 0 := by
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hαk : (α : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
          apply mul_right_cancel₀ I_ne_zero
          calc
            (α : ℂ) * I = ↑k * (2 * (Real.pi : ℂ) * I) := hk
            _ = ((k : ℂ) * (2 * (Real.pi : ℂ))) * I := by ring
        have hαreal : α = k * (2 * Real.pi) := by exact_mod_cast hαk
        have hk0 : k = 0 := by
          by_contra hk1
          have h1le : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk1
          have hbig : 2 * Real.pi ≤ |α| := by
            rw [hαreal, abs_mul, abs_of_pos Real.two_pi_pos]
            calc
              2 * Real.pi = 1 * (2 * Real.pi) := by ring
              _ ≤ |(k : ℝ)| * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right h1le Real.two_pi_pos.le
          linarith [hαabs, Real.two_pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hαreal
        exact hαreal
      exact hzero (by simpa [hα] using hφeq hper)
    have hval := circleRadialKernel_at_radius hR hexp
    have hpath : Continuous fun s : ℝ => (s : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I) :=
      ((continuous_mul_const (exp (θ * I))).comp continuous_ofReal).sub continuous_const
    have hden0 : ‖(R : ℂ) * exp (θ * I) - (R : ℂ) * exp (t * I)‖ ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 ?_
      rw [norm_ne_zero_iff, ← mul_sub]
      exact mul_ne_zero (ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hexp.symm)
    have hcont : ContinuousAt (fun s => circleRadialKernel R θ s t) R := by
      unfold circleRadialKernel
      exact (hpath.inner (𝕜 := ℝ) continuous_const).continuousAt.div
        ((continuous_norm.comp hpath).pow 2).continuousAt hden0
    have hmul := (hcont.tendsto.mono_left hl).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => φ t - φ θ) l (𝓝 (φ t - φ θ)))
    rw [hval] at hmul
    exact hmul

/-- The differentiated single layer of a density vanishing at `θ` has equal one-sided limits. -/
private theorem tendsto_integral_kernel_sub {R θ : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hper : Function.Periodic φ (2 * Real.pi)) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : l ≤ 𝓝 R) (hmem : ∀ᶠ r in l, R / 2 ≤ r ∧ r ≠ R) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..(2 * Real.pi),
        circleRadialKernel R θ r t * (φ t - φ θ)) l
      (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), (1 / (2 * R)) * (φ t - φ θ))) := by
  obtain ⟨M, -, hM⟩ := exists_abs_deriv_le hφ hper
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let C : ℝ := M * Real.pi * Real.sqrt 2 / (2 * R)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
    (μ := volume) ?_ ?_ ?_ ?_
  · filter_upwards [hmem] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le (half_pos hR) hr.1
    exact ((continuous_circleRadialKernel hr0 hR hr.2).mul
      (hφ.continuous.sub continuous_const)).aestronglyMeasurable
  · filter_upwards [hmem] with r hr
    refine Eventually.of_forall fun t _ => ?_
    rw [Real.norm_eq_abs]
    exact abs_circleRadialKernel_mul_sub_le hR hdiff hM hper hr.1 hr.2
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    exact tendsto_circleRadialKernel_mul_sub hR hper hl

/-- **Gap 21.12.** The exterior minus interior radial derivative of the circle
single layer is minus its density. -/
theorem exists_circleSingleLayer_normal_jump {R : ℝ} (hR : 0 < R) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hper : Function.Periodic φ (2 * Real.pi)) (θ : ℝ) :
    let u := fun r : ℝ ↦ circleSingleLayer R φ ((r : ℂ) * Complex.exp (θ * Complex.I))
    ∃ a b : ℝ, Tendsto (deriv u) (𝓝[<] R) (𝓝 a) ∧
      Tendsto (deriv u) (𝓝[>] R) (𝓝 b) ∧ b - a = -φ θ := by
  extract_lets u
  have hcont : Continuous φ := hφ.continuous
  let ψ : ℝ → ℝ := fun t => φ t - φ θ
  have hcontψ : Continuous ψ := hcont.sub continuous_const
  let uψ : ℝ → ℝ := fun r => circleSingleLayer R ψ ((r : ℂ) * exp (θ * I))
  let uc : ℝ → ℝ := fun r => circleSingleLayer R (fun _ => φ θ) ((r : ℂ) * exp (θ * I))
  have hψφ : (fun t => ψ t + φ θ) = φ := by
    ext t
    unfold ψ
    ring
  let L : ℝ := -(R / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / (2 * R)) * (φ t - φ θ)
  have hderivψ : ∀ {r : ℝ}, R / 2 < r → r ≠ R → deriv uψ r =
      -(R / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        circleRadialKernel R θ r t * (φ t - φ θ) := by
    intro r hr hrR
    have hr0 : 0 < r := (half_pos hR).trans hr
    simpa [uψ, ψ] using (hasDerivAt_circleSingleLayer_off hr0 hR hrR hcontψ).deriv
  have hleftψ : Tendsto (deriv uψ) (𝓝[<] R) (𝓝 L) := by
    have hnear : ∀ᶠ r in 𝓝[<] R, R / 2 ≤ r ∧ r ≠ R := by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hR)] with r hr
      exact ⟨hr.1.le, hr.2.ne⟩
    have hint := tendsto_integral_kernel_sub (θ := θ) hR hφ hper (l := 𝓝[<] R)
      nhdsWithin_le_nhds hnear
    refine Tendsto.congr' ?_ (hint.const_mul (-(R / (2 * Real.pi))))
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hR)] with r hr
    exact (hderivψ hr.1 hr.2.ne).symm
  have htwo : R < 2 * R := lt_mul_of_one_lt_left hR one_lt_two
  have hrightψ : Tendsto (deriv uψ) (𝓝[>] R) (𝓝 L) := by
    have hnear : ∀ᶠ r in 𝓝[>] R, R / 2 ≤ r ∧ r ≠ R := by
      filter_upwards [Ioo_mem_nhdsGT htwo] with r hr
      exact ⟨((half_lt_self hR).trans hr.1).le, hr.1.ne'⟩
    have hint := tendsto_integral_kernel_sub (θ := θ) hR hφ hper (l := 𝓝[>] R)
      nhdsWithin_le_nhds hnear
    refine Tendsto.congr' ?_ (hint.const_mul (-(R / (2 * Real.pi))))
    filter_upwards [Ioo_mem_nhdsGT htwo] with r hr
    exact (hderivψ ((half_lt_self hR).trans hr.1) hr.1.ne').symm
  have hsplit_left : EqOn u (fun s => uψ s + uc s) (Ioo 0 R) := by
    intro s hs
    unfold u uψ uc
    nth_rw 1 [hψφ.symm]
    exact circleSingleLayer_add (θ := θ) hs.1.le hR hs.2.ne hcontψ
      (continuous_const : Continuous fun _ : ℝ => φ θ)
  have hsplit_right : EqOn u (fun s => uψ s + uc s) (Ioo R (2 * R)) := by
    intro s hs
    unfold u uψ uc
    nth_rw 1 [hψφ.symm]
    exact circleSingleLayer_add (θ := θ) (hR.trans hs.1).le hR hs.1.ne' hcontψ
      (continuous_const : Continuous fun _ : ℝ => φ θ)
  have hplus : (fun s => uψ s + uc s) = uψ + uc :=
    funext fun s => (Pi.add_apply uψ uc s).symm
  have hleft : Tendsto (deriv u) (𝓝[<] R) (𝓝 L) := by
    have hder : EqOn (deriv u) (deriv fun s => uψ s + uc s) (Ioo 0 R) :=
      hsplit_left.deriv isOpen_Ioo
    refine Tendsto.congr' ?_ hleftψ
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hR)] with r hr
    have hrI : r ∈ Ioo 0 R := ⟨(half_pos hR).trans hr.1, hr.2⟩
    have huψ := hasDerivAt_circleSingleLayer_off (θ := θ) ((half_pos hR).trans hr.1) hR
      hr.2.ne hcontψ
    have huc := hasDerivAt_circleSingleLayer_const_of_lt (θ := θ) (c := φ θ)
      ((half_pos hR).trans hr.1) hr.2
    rw [hder hrI, hplus, deriv_add huψ.differentiableAt huc.differentiableAt, huc.deriv,
      add_zero]
  have hconst : Tendsto (fun r => (φ θ) * (-R / r)) (𝓝[>] R) (𝓝 (-φ θ)) := by
    have hcd : ContinuousAt (fun r => (φ θ) * (-R / r)) R :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id hR.ne'))
    have hval : (φ θ) * (-R / R) = -φ θ := by
      rw [div_eq_mul_inv, neg_mul, mul_inv_cancel₀ hR.ne', mul_neg_one]
    simpa [hval] using hcd.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (deriv u) (𝓝[>] R) (𝓝 (L - φ θ)) := by
    have hder : EqOn (deriv u) (deriv fun s => uψ s + uc s) (Ioo R (2 * R)) :=
      hsplit_right.deriv isOpen_Ioo
    refine Tendsto.congr' ?_ (hrightψ.add hconst)
    filter_upwards [Ioo_mem_nhdsGT htwo] with r hr
    have huψ := hasDerivAt_circleSingleLayer_off (θ := θ) (hR.trans hr.1) hR hr.1.ne'
      hcontψ
    have huc := hasDerivAt_circleSingleLayer_const_of_gt (θ := θ) (c := φ θ) hR hr.1
    rw [hder ⟨hr.1, hr.2⟩, hplus, deriv_add huψ.differentiableAt huc.differentiableAt,
      huc.deriv]
  refine ⟨L, L - φ θ, hleft, hright, ?_⟩
  ring

end CircleJump

section NewtonKernel

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The single-layer potential `x ↦ ∫ φ y / (4π dist x y) dσ(y)` with the Newton kernel of
three-dimensional space, defined for any measure `σ` on a pseudometric space. It is used with
surface measure on a boundary in `ℝ³`. At `y = x` the kernel takes the junk value `0`, which
does not matter when `σ` has no atoms. -/
def newtonSingleLayer (σ : Measure X) (φ : X → ℝ) (x : X) : ℝ :=
  ∫ y, φ y / (4 * Real.pi * dist x y) ∂σ

/-- The defining formula of `NASC.newtonSingleLayer`. -/
theorem newtonSingleLayer_def (σ : Measure X) (φ : X → ℝ) (x : X) :
    newtonSingleLayer σ φ x = ∫ y, φ y / (4 * Real.pi * dist x y) ∂σ :=
  (rfl)

/-- The full squared norm of a trace of order one-half on a two-dimensional surface. -/
def boundaryHhalfNormSq (σ : Measure X) (u : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂σ) + fractionalBoundaryEnergy σ 2 u

/-- The defining formula of `NASC.boundaryHhalfNormSq`. -/
theorem boundaryHhalfNormSq_def (σ : Measure X) (u : X → ℝ) :
    boundaryHhalfNormSq σ u =
      (∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂σ) + fractionalBoundaryEnergy σ 2 u :=
  (rfl)

/-- The dual norm determined by unit fractional boundary tests. The extended-valued
version also applies before boundedness of the functional has been checked; it is `⊤` when the
pairing is unbounded on the unit ball. -/
def boundaryHminusHalfNorm (σ : Measure X) (φ : X → ℝ) : ℝ≥0∞ :=
  ⨆ u : X → ℝ, ⨆ (_ : Continuous u ∧ boundaryHhalfNormSq σ u ≤ 1),
    ENNReal.ofReal |∫ x, φ x * u x ∂σ|

/-- The defining formula of `NASC.boundaryHminusHalfNorm`. -/
theorem boundaryHminusHalfNorm_def (σ : Measure X) (φ : X → ℝ) :
    boundaryHminusHalfNorm σ φ = ⨆ u : X → ℝ, ⨆ (_ : Continuous u ∧ boundaryHhalfNormSq σ u ≤ 1),
      ENNReal.ofReal |∫ x, φ x * u x ∂σ| :=
  (rfl)

end NewtonKernel

/-- **Gap 21.13.** The Laplace single-layer mapping at trace order one-half on
a bounded Lipschitz boundary, estimated on continuous densities. -/
theorem exists_newtonSingleLayer_trace_bound {L : ℝ≥0} {Ω : Opens ℝ³}
    (hΩ : (Ω : Set ℝ³).IsLipschitzDomainWith L) (hb : Bornology.IsBounded (Ω : Set ℝ³)) :
    ∃ C ≥ (0 : ℝ), ∀ φ : ℝ³ → ℝ, Continuous φ →
      boundaryHhalfNormSq (frontierMeasure (Ω : Set ℝ³))
          (newtonSingleLayer (frontierMeasure (Ω : Set ℝ³)) φ) ≤
        ENNReal.ofReal C * boundaryHminusHalfNorm (frontierMeasure (Ω : Set ℝ³)) φ ^ 2 := by
  sorry

/-- **Gap 21.14.** The three-dimensional Newton single-layer form is elliptic
in the dual fractional trace norm, on continuous densities. The bound is stated in `ℝ≥0∞`, so
it also gives finiteness of the dual norm. -/
theorem exists_newtonSingleLayer_elliptic_bound {L : ℝ≥0} {Ω : Opens ℝ³}
    (hΩ : (Ω : Set ℝ³).IsLipschitzDomainWith L) (hb : Bornology.IsBounded (Ω : Set ℝ³)) :
    ∃ c > (0 : ℝ), ∀ φ : ℝ³ → ℝ, Continuous φ →
      ENNReal.ofReal c * boundaryHminusHalfNorm (frontierMeasure (Ω : Set ℝ³)) φ ^ 2 ≤
        ENNReal.ofReal (∫ x, φ x * newtonSingleLayer (frontierMeasure (Ω : Set ℝ³)) φ x
          ∂frontierMeasure (Ω : Set ℝ³)) := by
  sorry

/-- Factor an injective compact perturbation of a coercive operator into the coercive
operator and an invertible second-kind operator. -/
private theorem exists_secondKind_factor_of_compact_perturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D : H →L[ℂ] H) (hD : IsCompactOperator D) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 ≤ ‖inner ℂ v (A v)‖)
    (hinj : Function.Injective (A + D)) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
      (∀ x, A ((1 - K : H →L[ℂ] H) x) = (A + D) x) ∧ IsUnit (1 - K) := by
  let c : ℝ≥0 := ⟨α, hα.le⟩
  have hunitA := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A
    (show 0 < c from hα) (fun v ↦ by rw [norm_inner_symm, mul_comm]; exact hA v)
  obtain ⟨a, ha⟩ := hunitA
  let U := ContinuousLinearEquiv.unitsEquiv ℂ H a
  have hU : (U : H →L[ℂ] H) = A := ha
  let K := -(U.symm : H →L[ℂ] H).comp D
  let T := 1 - K
  have hAT (x : H) : A (T x) = (A + D) x := by
    rw [← hU]
    simp only [T, K, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, sub_neg_eq_add, map_add, U.apply_symm_apply, add_apply]
  have hK : IsCompactOperator K := (hD.clm_comp (U.symm : H →L[ℂ] H)).neg
  refine ⟨K, hK, hAT, isUnit_one_sub_of_isCompactOperator_of_injective K hK ?_⟩
  intro x y he
  exact hinj (by rw [← hAT, ← hAT, he])

/-- Solve the projected second-kind equation and transport its error estimate to the
Galerkin residual of a coercive operator plus its perturbation. -/
private theorem existsUnique_galerkin_of_bijective_projection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D K P : H →L[ℂ] H) (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (hmem : ∀ x, P x ∈ V) (hfixed : ∀ x ∈ V, P x = x)
    (hzero : ∀ x, P x = 0 ↔ V.orthogonalProjectionOnto (A x) = 0) {C M : ℝ}
    (hC : 0 ≤ C) (hnorm : ‖P‖ ≤ M)
    (hAT : ∀ x, A ((1 - K : H →L[ℂ] H) x) = (A + D) x)
    (hbij : Function.Bijective (1 - P.comp K : H →L[ℂ] H))
    (hbound : ∀ v, ‖v‖ ≤ C * ‖(1 - P.comp K : H →L[ℂ] H) v‖) :
    ∀ u : H, ∃! uh : V, (∀ v : V, inner ℂ v.val ((A + D) (u - uh.val)) = 0) ∧
      ‖u - uh.val‖ ≤ C * (1 + M) * bestApproximationError (V : Set H) u := by
  let T : H →L[ℂ] H := 1 - K
  let Tn : H →L[ℂ] H := 1 - P.comp K
  intro u
  obtain ⟨y, hy⟩ := hbij.surjective (P (T u))
  have hTy : y - P (K y) = P (T u) := hy
  have hym : y ∈ V := by
    rw [← sub_add_cancel y (P (K y)), hTy]
    exact V.add_mem (hmem _) (hmem _)
  have htest (w : H) :
      P (T w) = 0 ↔ ∀ v : V, inner ℂ v.val ((A + D) w) = 0 := by
    rw [hzero, hAT]
    constructor
    · intro hz v
      simpa only [hz, inner_zero_right] using
        (V.inner_orthogonalProjectionOnto_eq_of_mem_left v ((A + D) w)).symm
    · intro hz
      let q := V.orthogonalProjectionOnto ((A + D) w)
      have hq : inner ℂ q q = 0 :=
        (V.inner_orthogonalProjectionOnto_eq_of_mem_left q ((A + D) w)).trans (hz q)
      exact inner_self_eq_zero.mp hq
  have hproj_y : P (T y) = Tn y := by
    simp only [T, Tn, sub_apply, one_apply_eq_self, map_sub, ContinuousLinearMap.comp_apply,
      hfixed y hym]
  have herror : Tn (u - y) = u - P u := by
    rw [map_sub, hy]
    simp only [T, Tn, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    abel
  refine ⟨⟨y, hym⟩, ⟨(htest (u - y)).mp ?_, ?_⟩, ?_⟩
  · rw [map_sub T, map_sub P, hproj_y, hy, sub_self]
  · have h := hbound (u - y)
    rw [herror] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_projection_le_bestApproximationError V P (hfixed) (hnorm) u)
      hC
  · rintro ⟨v, hv⟩ ⟨hvtest, _⟩
    apply Subtype.ext
    apply hbij.injective
    have h := (htest (u - v)).mpr hvtest
    rw [map_sub T, map_sub P, sub_eq_zero] at h
    have hvproj : P (T v) = Tn v := by
      simp only [T, Tn, sub_apply, one_apply_eq_self, map_sub, ContinuousLinearMap.comp_apply,
        hfixed v hv]
    rw [← hvproj, hy, ← h]

/-- **Gap 21.15.** A compact perturbation of a coercive form gives eventually
well-posed Galerkin equations and a uniform quasi-optimal error bound. -/
theorem eventually_galerkin_wellPosed_compactPerturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D : H →L[ℂ] H) (hD : IsCompactOperator D)
    {α : ℝ} (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ ‖inner ℂ v (A v)‖)
    (hinj : Function.Injective (A + D))
    (V : ℕ → Submodule ℂ H) (hV : ∀ n, FiniteDimensional ℂ (V n))
    (hdense : ∀ u, Tendsto (fun n ↦ bestApproximationError (V n : Set H) u) atTop (𝓝 0)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u : H,
      ∃! uh : V n, (∀ v : V n, inner ℂ v.val ((A + D) (u - uh.val)) = 0) ∧
        ‖u - uh.val‖ ≤ C * bestApproximationError (V n : Set H) u := by
  obtain ⟨K, hK, hAT, hunitT⟩ :=
    exists_secondKind_factor_of_compact_perturbation A D hD hα hA hinj
  let T : H →L[ℂ] H := 1 - K
  obtain ⟨t, ht⟩ := hunitT
  let E := ContinuousLinearEquiv.unitsEquiv ℂ H t
  have hE : (E : H →L[ℂ] H) = T := ht
  let _ (n : ℕ) : FiniteDimensional ℂ (V n) := hV n
  choose P hmem hfixed hzero hnorm using fun n ↦ exists_coercive_galerkinProjection A (V n) hα hA
  let M : ℝ≥0 := ⟨‖A‖ / α, div_nonneg (norm_nonneg _) hα.le⟩
  have hPstrong (x : H) : Tendsto (fun n ↦ P n x) atTop (𝓝 ((1 : H →L[ℂ] H) x)) := by
    rw [one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (1 + (M : ℝ)) * bestApproximationError (V n : Set H) x)
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact norm_sub_projection_le_bestApproximationError (V n) (P n) (hfixed n) (hnorm n) x
    · simpa only [mul_zero] using (hdense x).const_mul ((1 : ℝ) + M)
  -- Compactness upgrades convergence of the Galerkin projections composed with K.
  have hcomp := tendsto_comp_of_tendsto_apply_of_norm_le K hK (M := M) hnorm hPstrong
  let Tn (n : ℕ) := 1 - (P n).comp K
  have hTn : Tendsto Tn atTop (𝓝 T) := by
    have he : (1 : H →L[ℂ] H).comp K = K := one_mul K
    simpa only [Tn, T, he] using tendsto_const_nhds.sub hcomp
  let C := ‖(E.symm : H →L[ℂ] H)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hEn : ‖(E.symm : H →L[ℂ] H)‖ ≤ C := by dsimp only [C]; linarith
  have hsmall : ∀ᶠ n in atTop, C * ‖Tn n - (E : H →L[ℂ] H)‖ ≤ 1 / 2 := by
    have hc := (tendsto_iff_norm_sub_tendsto_zero.mp hTn).const_mul C
    rw [mul_zero] at hc
    rw [hE]
    exact hc.eventually_le_const (by norm_num)
  refine ⟨(C / (1 - 1 / 2)) * (1 + M), by positivity, ?_⟩
  filter_upwards [hsmall] with n hn
  obtain ⟨hbij, hbound⟩ := bijective_and_norm_le_of_inverse_perturbation E (Tn n)
    hEn (q := 1 / 2) (by norm_num) hn
  exact existsUnique_galerkin_of_bijective_projection A D K (P n) (V n)
    (hmem n) (hfixed n) (hzero n) (by positivity) (hnorm n) hAT hbij hbound

end NASC
