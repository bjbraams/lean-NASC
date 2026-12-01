/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NASC.NonlinearEquations.Scalar

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import NASC.Support.Analysis

/-!
# Gauss–Newton and continuation

Local Gauss–Newton error bounds and a tangent predictor for continuation.
-/

public section

noncomputable section

namespace NASC

open Filter Set

/-- **Gap 8.11.** The local Gauss--Newton error follows from the scaled Jacobian
variation bound and the small stationary-residual term. -/
theorem norm_gaussNewtonStep_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x z : E} (P : F →L[ℝ] E) {ω κ : ℝ}
    (hf : Differentiable ℝ f) (hP : ∀ v, P (fderiv ℝ f x v) = v)
    (hres : ‖P (f z)‖ ≤ κ * ‖x - z‖)
    (hvar : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖P ((fderiv ℝ f (x + s • (z - x)) - fderiv ℝ f x) (z - x))‖ ≤
        s * ω * ‖z - x‖ ^ 2) :
    ‖x - P (f x) - z‖ ≤ (ω / 2) * ‖x - z‖ ^ 2 + κ * ‖x - z‖ := by
  let d := z - x
  let e := fun t : ℝ ↦ P (f (x + t • d) - f x - t • fderiv ℝ f x d)
  have hde (t : ℝ) : HasDerivAt e
      (P ((fderiv ℝ f (x + t • d) - fderiv ℝ f x) d)) t := by
    have h := HasFDerivAt.hasDerivAt_comp_add_smul (hf (x + t • d)).hasFDerivAt
    simpa only [e, sub_apply, one_smul, Function.comp_def, Pi.sub_apply, id_eq] using
      P.hasFDerivAt.comp_hasDerivAt t
        ((h.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (fderiv ℝ f x d)))
  have hnorm : ‖e 1 - e 0‖ ≤ (ω * ‖d‖ ^ 2) / 2 :=
    norm_sub_endpoints_le_half (fun t _ ↦ hde t) (fun t ht ↦ by
      simpa only [mul_assoc, mul_comm t] using hvar t ht)
  have heq : e 1 - e 0 = (x - P (f x) - z) + P (f z) := by
    simp only [e, d, one_smul, zero_smul, add_sub_cancel, add_zero, sub_self, sub_zero,
      map_zero, map_sub, hP]
    abel
  rw [heq] at hnorm
  have hsplit : x - P (f x) - z =
      ((x - P (f x) - z) + P (f z)) + (-P (f z)) := by abel
  calc
    _ ≤ ‖(x - P (f x) - z) + P (f z)‖ + ‖P (f z)‖ := by
      conv_lhs => rw [hsplit]
      simpa only [norm_neg] using norm_add_le ((x - P (f x) - z) + P (f z)) (-P (f z))
    _ ≤ (ω * ‖d‖ ^ 2) / 2 + κ * ‖x - z‖ := add_le_add hnorm hres
    _ = _ := by rw [norm_sub_rev z x]; ring

/-- **Gap 8.13.** The tangent predictor has a quadratic error with the half-curvature
constant. -/
theorem norm_sub_tangentPredictor_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {r C t : ℝ} (hf : ContDiff ℝ 2 f) (ht : |t| ≤ r)
    (hC : ∀ s ∈ Icc (-r) r, ‖iteratedDeriv 2 f s‖ ≤ C) :
    ‖f t - (f 0 + t • deriv f 0)‖ ≤ C / 2 * |t| ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
  have hdd (y : ℝ) : deriv (deriv f) y = iteratedDeriv 2 f y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0 : (0 : ℝ) ∈ Icc (-r) r := by
    have hr := (abs_nonneg t).trans ht
    exact ⟨neg_nonpos_of_nonneg hr, hr⟩
  let e := fun s : ℝ ↦ f (s * t) - f 0 - (s * t) • deriv f 0
  have hde (s : ℝ) : HasDerivAt e (t • (deriv f (s * t) - deriv f 0)) s := by
    have hp : HasDerivAt (fun u : ℝ ↦ u * t) t s := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const t
    simpa only [e, smul_sub, Function.comp_def] using
      (((hfd (s * t)).hasDerivAt.scomp s hp).sub_const (f 0)).fun_sub
        (hp.smul_const (deriv f 0))
  have hn : ‖e 1 - e 0‖ ≤ (C * |t| ^ 2) / 2 := by
    apply norm_sub_endpoints_le_half (fun s _ ↦ hde s)
    intro s hs
    have hsabs : |s| = s := abs_of_nonneg hs.1
    have htmem : s * t ∈ Icc (-r) r := abs_le.mp <| calc
      |s * t| = s * |t| := by rw [abs_mul, hsabs]
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
      _ ≤ r := by simpa only [one_mul] using ht
    have hsub := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hg y) (fun y hy ↦ by rw [hdd]; exact hC y hy) h0 htmem
    rw [sub_zero, Real.norm_eq_abs, abs_mul, hsabs] at hsub
    calc
      _ = |t| * ‖deriv f (s * t) - deriv f 0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * (C * (s * |t|)) := mul_le_mul_of_nonneg_left hsub (abs_nonneg t)
      _ = _ := by ring
  simp only [e, one_mul, zero_mul, sub_self, zero_smul, sub_zero] at hn
  rw [sub_sub] at hn
  linarith only [hn]

end NASC
