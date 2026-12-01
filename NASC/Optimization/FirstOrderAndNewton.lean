/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NASC.Support.Analysis
import TauCeti.Analysis.Convex.Differentiability
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# First-order and Newton optimization methods

Proximal points, gradient descent, quasi-Newton convergence and primal–dual splitting.
The ergodic bound `primalDualHybridGradient_gap_le` follows Chambolle and Pock,
*An Introduction to Continuous Optimization for Imaging*, Theorem 5.1 (pp. 213–214)
and its proof in §C.1 (pp. 297–298).
-/

public section

noncomputable section

namespace NASC

open Filter Set
open scoped InnerProductSpace Matrix NNReal ContDiff

open InnerProductSpace

section Proximal

variable {H : Type*} [NormedAddCommGroup H]

/-- An extended-valued objective has a convex epigraph over real heights. -/
def HasConvexEpigraph [Module ℝ H] (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The defining property of `HasConvexEpigraph`. -/
theorem hasConvexEpigraph_iff [Module ℝ H] {f : H → EReal} :
    HasConvexEpigraph f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  unfold HasConvexEpigraph
  exact Iff.rfl

/-- Proximity step of an extended-valued objective. The input step size is positive. -/
def IsProximalPoint (f : H → EReal) (t : ℝ) (x z : H) : Prop :=
  0 < t ∧
    ∀ y, f z + (‖z - x‖ ^ 2 / (2 * t) : ℝ) ≤ f y + (‖y - x‖ ^ 2 / (2 * t) : ℝ)

/-- The defining property of `IsProximalPoint`. -/
theorem isProximalPoint_iff {f : H → EReal} {t : ℝ} {x z : H} :
    IsProximalPoint f t x z ↔ 0 < t ∧
      ∀ y, f z + (‖z - x‖ ^ 2 / (2 * t) : ℝ) ≤ f y + (‖y - x‖ ^ 2 / (2 * t) : ℝ) := by
  unfold IsProximalPoint
  exact Iff.rfl

end Proximal

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Wolfe conditions along a descent direction. -/
def IsWolfeStep (f : H → ℝ) (x p : H) (c₁ c₂ a : ℝ) : Prop :=
  0 < a ∧ f (x + a • p) ≤ f x + c₁ * a * inner ℝ (gradient f x) p ∧
    c₂ * inner ℝ (gradient f x) p ≤ inner ℝ (gradient f (x + a • p)) p

/-- The defining property of `IsWolfeStep`. -/
theorem isWolfeStep_iff {f : H → ℝ} {x p : H} {c₁ c₂ a : ℝ} :
    IsWolfeStep f x p c₁ c₂ a ↔ 0 < a ∧
      f (x + a • p) ≤ f x + c₁ * a * inner ℝ (gradient f x) p ∧
      c₂ * inner ℝ (gradient f x) p ≤ inner ℝ (gradient f (x + a • p)) p := by
  unfold IsWolfeStep
  exact Iff.rfl

/-- **Gap 9.3.** Zoutendijk's summability bound for a sequence of Wolfe steps. -/
theorem summable_wolfe_gradient_sq {f : H → ℝ} (x p : ℕ → H) (a : ℕ → ℝ)
    {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (_h₁₂ : c₁ < c₂) (h₂ : c₂ < 1)
    (_hf : Differentiable ℝ f) (hbd : BddBelow (range f))
    (hLip : ∃ L, LipschitzWith L (gradient f))
    (hdescent : ∀ k, inner ℝ (gradient f (x k)) (p k) < 0)
    (hstep : ∀ k, x (k + 1) = x k + a k • p k ∧ IsWolfeStep f (x k) (p k) c₁ c₂ (a k)) :
    Summable (fun k ↦ (inner ℝ (gradient f (x k)) (p k) / ‖p k‖) ^ 2) := by
  -- Gap 9.3 gives differentiability and the usual ordering of Wolfe parameters.
  -- Once the steps and gradients are given, the estimates use only the two Wolfe inequalities.
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨m, hm⟩ := hbd
  let g := fun k ↦ inner ℝ (gradient f (x k)) (p k)
  let C := (L : ℝ) / (c₁ * (1 - c₂))
  have hc : 0 < c₁ * (1 - c₂) := mul_pos h₁ (sub_pos.mpr h₂)
  have hC : 0 ≤ C := div_nonneg L.coe_nonneg hc.le
  have hbound (k : ℕ) : (g k / ‖p k‖) ^ 2 ≤ C * (f (x k) - f (x (k + 1))) := by
    obtain ⟨hx, ha, hdec, hcurv⟩ := hstep k
    rw [← hx] at hdec hcurv
    have hdist := hL.dist_le_mul (x (k + 1)) (x k)
    rw [dist_eq_norm, dist_eq_norm, hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha] at hdist
    rw [← hx] at hdist
    have hfdr : (1 - c₂) * (-g k) ≤ (L : ℝ) * a k * ‖p k‖ ^ 2 := calc
      _ ≤ inner ℝ (gradient f (x (k + 1)) - gradient f (x k)) (p k) := by
        rw [inner_sub_left]
        dsimp only [g]
        linarith only [hcurv]
      _ ≤ ‖gradient f (x (k + 1)) - gradient f (x k)‖ * ‖p k‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * (a k * ‖p k‖)) * ‖p k‖ :=
        mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = _ := by ring
    have hfp : c₁ * a k * (-g k) ≤ f (x k) - f (x (k + 1)) := by
      dsimp only [g]
      linarith only [hdec]
    have hp : 0 < ‖p k‖ := norm_pos_iff.mpr fun hp ↦ by
      have h := hdescent k
      rw [hp, inner_zero_right] at h
      exact lt_irrefl _ h
    dsimp only [C]
    rw [div_pow, div_le_iff₀ (pow_pos hp 2), mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]
    have hleft := mul_le_mul_of_nonneg_left hfdr
      (mul_nonneg h₁.le (neg_nonneg.mpr (hdescent k).le))
    have hright := mul_le_mul_of_nonneg_left hfp (mul_nonneg L.coe_nonneg (sq_nonneg ‖p k‖))
    nlinarith only [hleft, hright]
  refine summable_of_sum_range_le (c := C * (f (x 0) - m)) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, C * (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hbound k
    _ = C * (f (x 0) - f (x n)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ f (x k))]
    _ ≤ C * (f (x 0) - m) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hm (mem_range_self (x n))) _) hC

/-- The two Dennis–Moré ratios have equivalent limits once the tangent-model error is
negligible and the step length is compared to the two successive errors. -/
private theorem tendsto_dennisMore_ratios_iff
    (u v w r m : ℕ → ℝ) {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hu : ∀ k, 0 < u k) (hw : ∀ k, 0 < w k)
    (hv : ∀ k, 0 ≤ v k) (hr : ∀ k, 0 ≤ r k) (hm : ∀ k, 0 ≤ m k)
    (hprev : ∀ k, u k ≤ v k + w k) (hstep : ∀ k, w k ≤ u k + v k)
    (hforward : ∀ k, r k ≤ A * v k + m k) (hreverse : ∀ k, v k ≤ C * (r k + m k))
    (hM : Tendsto (fun k ↦ m k / u k) atTop (nhds 0)) :
    Tendsto (fun k ↦ v k / u k) atTop (nhds 0) ↔
      Tendsto (fun k ↦ r k / w k) atTop (nhds 0) := by
  constructor
  · intro h
    have hlim : Tendsto (fun k ↦ 2 * (A * (v k / u k) + m k / u k)) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using ((h.const_mul A).add hM).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (hr k) (hw k).le) ?_ hlim
    filter_upwards [(tendsto_order.1 h).2 _ (by norm_num : 0 < (1 / 2 : ℝ))] with k hk
    have hhalf := (div_lt_iff₀ (hu k)).mp hk
    have hden : u k ≤ 2 * w k := by linarith only [hprev k, hhalf]
    have hscale := mul_le_mul_of_nonneg_right hden
      (add_nonneg (mul_nonneg hA (div_nonneg (hv k) (hu k).le)) (div_nonneg (hm k) (hu k).le))
    rw [mul_add, ← mul_assoc, mul_comm (u k) A, mul_assoc A, mul_div_cancel₀ _ (hu k).ne',
      mul_div_cancel₀ _ (hu k).ne'] at hscale
    apply (div_le_iff₀ (hw k)).mpr
    exact (hforward k).trans (hscale.trans_eq (by ring))
  · intro h
    have hlim : Tendsto (fun k ↦ 2 * C * (r k / w k + m k / u k)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (h.add hM).const_mul (2 * C)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (hv k) (hu k).le) ?_ hlim
    have hδ : (0 : ℝ) < (1 / 2) / C := div_pos (by norm_num) hC
    filter_upwards [(tendsto_order.1 h).2 _ hδ] with k hk
    have hhalf := (lt_div_iff₀ hC).mp hk
    have hscaled := mul_le_mul_of_nonneg_left (hstep k) (div_nonneg (hr k) (hw k).le)
    rw [div_mul_cancel₀ _ (hw k).ne'] at hscaled
    have hb := mul_le_mul_of_nonneg_left (add_le_add hscaled (le_refl (m k))) hC.le
    have hvbound := (hreverse k).trans hb
    have hm' : m k / u k * u k = m k := div_mul_cancel₀ _ (hu k).ne'
    have hd := mul_le_mul_of_nonneg_right hhalf.le (hv k)
    apply (div_le_iff₀ (hu k)).mpr
    nlinarith only [hvbound, congrArg (C * ·) hm', hd]

/-- **Gap 9.5.** Dennis--Moré characterization of superlinear convergence for a
quasi-Newton recurrence near a zero of the gradient. The model operators `B k` need not be
invertible. -/
theorem tendsto_error_ratio_iff_dennisMore {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (x p : ℕ → H) (B : ℕ → H →L[ℝ] H) (z : H) (hz : gradient f z = 0)
    (hH : Function.Bijective (fderiv ℝ (gradient f) z))
    (hlim : Tendsto x atTop (nhds z)) (hne : ∀ k, x k ≠ z ∧ p k ≠ 0)
    (hstep : ∀ k, x (k + 1) = x k + p k ∧ B k (p k) = -gradient f (x k)) :
    Tendsto (fun k ↦ ‖x (k + 1) - z‖ / ‖x k - z‖) atTop (nhds 0) ↔
      Tendsto (fun k ↦ ‖B k (p k) - fderiv ℝ (gradient f) z (p k)‖ / ‖p k‖)
        atTop (nhds 0) := by
  let A := fderiv ℝ (gradient f) z
  let D := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hH.1) (LinearMap.range_eq_top.mpr hH.2)
  have hD : (D : H →L[ℝ] H) = A := ContinuousLinearEquiv.coe_ofBijective ..
  let C := ‖(D.symm : H →L[ℝ] H)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let d := fun k ↦ x k - z
  let e := fun k ↦ x (k + 1) - z
  let m := fun k ↦ gradient f (x k) - A (d k)
  let R := fun k ↦ B k (p k) - A (p k)
  have hgrad : ContDiff ℝ 1 (gradient f) := by
    have heq : gradient f = (InnerProductSpace.toDual ℝ H).symm ∘ fderiv ℝ f := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hderiv := (hgrad.differentiable (by norm_num) z).hasFDerivAt
  have hm : Tendsto (fun k ↦ ‖m k‖ / ‖d k‖) atTop (nhds 0) := by
    have h := (hderiv.isLittleO.comp_tendsto hlim).norm_norm
    have h' := (Asymptotics.isLittleO_iff_tendsto (fun k hk ↦
      (hne k).1 (sub_eq_zero.mp (norm_eq_zero.mp hk)) |>.elim)).mp h
    simpa only [m, d, A, Function.comp_apply, hz, sub_zero] using h'
  have hstep' (k : ℕ) : p k = e k - d k := by
    dsimp only [e, d]
    rw [(hstep k).1]
    abel
  have herror (k : ℕ) : R k = -(A (e k) + m k) := by
    simp only [R, m, d, e, (hstep k).1, (hstep k).2, map_sub, map_add]
    abel
  have hforward (k : ℕ) : ‖R k‖ ≤ ‖A‖ * ‖e k‖ + ‖m k‖ := by
    rw [herror, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) le_rfl)
  have hreverse (k : ℕ) : ‖e k‖ ≤ C * (‖R k‖ + ‖m k‖) := by
    have hsum : A (e k) = -(R k + m k) := by rw [herror]; abel
    have h := (D.symm : H →L[ℝ] H).le_opNorm (A (e k))
    have he : (D.symm : H →L[ℝ] H) (A (e k)) = e k := by
      rw [← hD, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, D.symm_apply_apply]
    rw [he, hsum, norm_neg] at h
    exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_add_le _ _)
      (norm_nonneg _) (by positivity))
  refine tendsto_dennisMore_ratios_iff (fun k ↦ ‖d k‖) (fun k ↦ ‖e k‖) (fun k ↦ ‖p k‖)
    (fun k ↦ ‖R k‖) (fun k ↦ ‖m k‖) hC (norm_nonneg A)
    (fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hne k).1))
    (fun k ↦ norm_pos_iff.mpr (hne k).2) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ?_ ?_ hforward hreverse hm
  · intro k
    have heq : d k = e k - p k := by rw [hstep']; abel
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  · exact fun k ↦ by rw [hstep', add_comm]; exact norm_sub_le _ _

/-- A Lipschitz gradient gives a quadratic bound on the affine model error. -/
theorem abs_gradientModel_error_le {f : H → ℝ} (hf : Differentiable ℝ f)
    {L : ℝ≥0} (hLip : LipschitzWith L (gradient f)) (x y : H) :
    |f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let e := fun s : ℝ ↦ f (x + s • d) - f x - s * inner ℝ (gradient f x) d
  have hd (s : ℝ) :
      HasDerivAt e (inner ℝ (gradient f (x + s • d) - gradient f x) d) s := by
    have hp := HasFDerivAt.hasDerivAt_comp_add_smul (hf (x + s • d)).hasFDerivAt
    simp only [← inner_gradient_left] at hp
    simpa only [e, inner_sub_left, one_mul, id_eq] using
      (hp.sub_const (f x)).fun_sub ((hasDerivAt_id s).mul_const (inner ℝ (gradient f x) d))
  have hnorm : ‖e 1 - e 0‖ ≤ ((L : ℝ) * ‖d‖ ^ 2) / 2 := by
    apply norm_sub_endpoints_le_half (fun s _ ↦ hd s)
    intro s hs
    have h := hLip.dist_le_mul (x + s • d) x
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1] at h
    calc
      _ ≤ ‖gradient f (x + s • d) - gradient f x‖ * ‖d‖ := norm_inner_le_norm _ _
      _ ≤ (L : ℝ) * (s * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring
  simp only [Real.norm_eq_abs, e, d, one_smul, one_mul, add_sub_cancel, zero_smul,
    add_zero, sub_self, zero_mul, sub_zero] at hnorm
  linarith only [hnorm]

/-- A gradient step with reciprocal smoothness trades objective error for squared distance. -/
theorem gradient_step_sub_le {f : H → ℝ} (hf : Differentiable ℝ f)
    (hcv : ConvexOn ℝ univ f) {L : ℝ≥0} (hL : 0 < L)
    (hLip : LipschitzWith L (gradient f)) (x y : H) :
    let p := x - ((L : ℝ)⁻¹) • gradient f x
    f p - f y ≤ (L : ℝ) / 2 * (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) := by
  let g := gradient f x
  let p := x - ((L : ℝ)⁻¹) • g
  have hl : (L : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hL.ne'
  have hmod := le_of_abs_le (abs_gradientModel_error_le hf hLip x p)
  have hcv' := hcv.inner_gradient_sub_le (hf x) y
  have hs : inner ℝ g (p - y) = inner ℝ g (p - x) - inner ℝ g (y - x) := by
    simp only [inner_sub_right]
    ring
  have hp₁ : x - y = (p - y) + (L : ℝ)⁻¹ • g := by
    dsimp only [p]
    abel
  have hp₂ : p - x = -((L : ℝ)⁻¹ • g) := by
    dsimp only [p]
    abel
  have he : (L : ℝ) / 2 * (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) =
      inner ℝ g (p - y) + (L : ℝ) / 2 * ‖p - x‖ ^ 2 := by
    rw [hp₁, hp₂, norm_add_sq_real, norm_neg, real_inner_smul_right,
      real_inner_comm g (p - y)]
    field_simp [hl]
    ring
  exact le_trans (by linarith only [hmod, hcv', hs]) he.ge

/-- **Gap 9.7.** The objective error of gradient descent at step $1/L$ is bounded
by the initial squared distance divided by the number of steps. -/
theorem gradientDescent_objective_error_le {f : H → ℝ} (hf : Differentiable ℝ f)
    (hcv : ConvexOn ℝ univ f) {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzWith L (gradient f))
    {x₀ z : H} (hz : ∀ y, f z ≤ f y) {k : ℕ} (hk : 0 < k) :
    let step := fun y ↦ y - ((L : ℝ)⁻¹) • gradient f y
    f (step^[k] x₀) - f z ≤ (L : ℝ) * ‖x₀ - z‖ ^ 2 / (2 * k) := by
  let step := fun y : H ↦ y - ((L : ℝ)⁻¹) • gradient f y
  let u := fun j : ℕ ↦ step^[j] x₀
  let q := fun j : ℕ ↦ f (u j) - f z
  let E := fun j : ℕ ↦ (L : ℝ) / 2 * ‖u j - z‖ ^ 2
  have hu (j : ℕ) : u (j + 1) = step (u j) := Function.iterate_succ_apply' ..
  have hw (j : ℕ) : q (j + 1) ≤ E j - E (j + 1) := by
    dsimp only [q, E]
    rw [hu j]
    have h := gradient_step_sub_le hf hcv hL hLip (u j) z
    linarith only [h]
  have hmono (j : ℕ) : q (j + 1) ≤ q j := by
    dsimp only [q]
    rw [hu j]
    have h := gradient_step_sub_le hf hcv hL hLip (u j) (u j)
    simp only [sub_self, norm_zero, zero_pow (n := 2) (by decide), zero_sub] at h
    have hnon := mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
      (sq_nonneg ‖step (u j) - u j‖)
    linarith only [h, hnon]
  have hq (j : ℕ) : |q j| = q j := abs_of_nonneg (sub_nonneg.mpr (hz _))
  have htel (j : ℕ) : (j : ℝ) * |q j| ≤ E 0 - E j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hq j] at ih
      rw [Nat.cast_succ, hq (j + 1)]
      have hm := mul_le_mul_of_nonneg_left (hmono j) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))
      linarith only [hm, ih, hw j]
  have hE : 0 ≤ E k := by
    dsimp only [E]
    positivity
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := htel k
  rw [hq k] at h
  apply (le_div_iff₀ (mul_pos two_pos hk')).mpr
  have h0 : E 0 = (L : ℝ) / 2 * ‖x₀ - z‖ ^ 2 := rfl
  rw [h0] at h
  linarith only [h, hE]

/-- Membership in the affine span model for first-order methods. -/
def IsSpanFirstOrder (f : H → ℝ) (x : ℕ → H) : Prop :=
  ∀ k, x k - x 0 ∈ Submodule.span ℝ (range (fun j : Fin k ↦ gradient f (x j.val)))

/-- The defining property of `IsSpanFirstOrder`. -/
theorem isSpanFirstOrder_iff {f : H → ℝ} {x : ℕ → H} :
    IsSpanFirstOrder f x ↔
      ∀ k, x k - x 0 ∈ Submodule.span ℝ (range (fun j : Fin k ↦ gradient f (x j.val))) := by
  unfold IsSpanFirstOrder
  exact Iff.rfl

private theorem norm_sq_affine (a b : H) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  have hsq (c : ℝ) (v : H) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_add_sq_real, hsq (1 - t) a, hsq t b, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real]; ring
/-- A convex step toward a nonexpansive image is Fejér monotone about a fixed point. -/
private theorem norm_sq_kmStep_le {T : H → H} {D : Set H} (hLip : LipschitzOnWith 1 T D)
    {x p : H} (hx : x ∈ D) (hp : p ∈ D) (hTp : T p = p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • (T x - x) - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - t * (1 - t) * ‖T x - x‖ ^ 2 := by
  have hcomb : (1 - t) • (x - p) + t • (T x - p) = x + t • (T x - x) - p := by module
  have hdist : ‖T x - p‖ ≤ ‖x - p‖ := by
    simpa only [hTp, NNReal.coe_one, one_mul, dist_eq_norm] using hLip.dist_le_mul x hx p hp
  rw [← hcomb, norm_sq_affine, sub_sub_sub_cancel_right, norm_sub_rev x (T x)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2, ht.1, ht.2]
/-- The residual of a nonexpansive map does not increase along a convex step. -/
private theorem norm_kmResidual_le {T : H → H} {D : Set H} (hcv : Convex ℝ D)
    (hT : MapsTo T D D) (hLip : LipschitzOnWith 1 T D) {x : H} (hx : x ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • (T x - x) - T (x + t • (T x - x))‖ ≤ ‖x - T x‖ := by
  set x' := x + t • (T x - x)
  have hx' : x' ∈ D := hcv.add_smul_sub_mem hx (hT hx) ht
  have hdecomp : x' - T x' = (1 - t) • (x - T x) + (T x - T x') := by dsimp only [x']; module
  have hsub : x - x' = t • (x - T x) := by dsimp only [x']; module
  have hn : ‖(1 - t) • (x - T x)‖ = (1 - t) * ‖x - T x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hTle : ‖T x - T x'‖ ≤ ‖x - x'‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hLip.dist_le_mul x hx x' hx'
  have hstep : ‖x - x'‖ = t * ‖x - T x‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by rw [hn]; linarith [hTle.trans_eq hstep])
/-- Antitone nonnegative sequences with summable weighted squares vanish if the weights diverge. -/
private theorem tendsto_zero_of_antitone_of_not_summable {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hb : Antitone b) (hb0 : ∀ k, 0 ≤ b k) (hsum : Summable fun k ↦ a k * b k ^ 2)
    (hdiv : ¬ Summable a) : Tendsto b atTop (nhds 0) := by
  have hL := tendsto_atTop_ciInf hb ⟨0, by rintro _ ⟨k, rfl⟩; exact hb0 k⟩
  set L := ⨅ k, b k
  by_contra hne
  have hsq (k) : L ^ 2 * a k ≤ a k * b k ^ 2 :=
    (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ge_of_tendsto' hL hb0) (hb.le_of_tendsto hL k) 2) (ha k)).trans_eq
      (mul_comm _ _)
  exact hdiv ((summable_mul_left_iff (pow_ne_zero 2 (fun h ↦ hne (h ▸ hL)))).mp
    (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (ha k)) hsq hsum))
private theorem tendsto_inner_sub_of_toWeakSpace {u : ℕ → H} {a v : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (nhds (toWeakSpace ℝ H a))) :
    Tendsto (fun n ↦ inner ℝ (u n - a) v) atTop (nhds 0) := by
  exact (by simpa only [InnerProductSpace.toDual_apply_apply, sub_self, ← inner_sub_right] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
        (InnerProductSpace.toDual ℝ H v)).sub (tendsto_const_nhds (x := inner ℝ v a)) :
    Tendsto (fun n ↦ inner ℝ v (u n - a)) atTop (nhds 0)).congr
    fun n ↦ real_inner_comm (u n - a) v
/-- A weak limit of a nonexpansive orbit with vanishing residual is a fixed point. -/
private theorem fixedPoint_of_tendsto_toWeakSpace_of_residual {T : H → H} {D : Set H}
    (hD : IsClosed D) (hcv : Convex ℝ D) (hLip : LipschitzOnWith 1 T D) {u : ℕ → H}
    (hu : ∀ n, u n ∈ D) (hres : Tendsto (fun n ↦ T (u n) - u n) atTop (nhds 0)) {z : H}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (nhds (toWeakSpace ℝ H z))) :
    z ∈ D ∧ T z = z := by
  have hclosed : IsClosed (toWeakSpace ℝ H '' D) := by
    rw [← hD.closure_eq, hcv.toWeakSpace_closure ℝ]; exact isClosed_closure
  obtain ⟨_, hz', heq⟩ := hclosed.mem_of_tendsto hweak
    (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hu n))
  have hzD : z ∈ D := (toWeakSpace ℝ H).injective heq ▸ hz'
  set d := z - T z; set r := fun n ↦ T (u n) - u n
  have hr : Tendsto r atTop (nhds 0) := by simpa only [r] using hres
  have hpt (n : ℕ) : (u n - z) + (r n + d) = T (u n) - T z := by dsimp only [d, r]; abel
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hbd (n : ℕ) : ‖u n - z‖ ≤ C + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add (hC _ (mem_range_self n)) le_rfl)
  have hr0 : Tendsto (fun n ↦ inner ℝ (u n - z) (r n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa only [Real.norm_eq_abs] using (abs_real_inner_le_norm (u n - z) (r n)).trans
        (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))) (by
      simpa only [norm_zero, mul_zero] using (hr.norm.const_mul (C + ‖z‖))))
  have hcross0 : Tendsto (fun n ↦ 2 * inner ℝ (u n - z) (r n + d)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using ((hr0.const_mul 2).add
      ((tendsto_inner_sub_of_toWeakSpace hweak).const_mul 2)).congr fun n ↦ by
        rw [← mul_add, ← inner_add_right]
  have hsq (n : ℕ) : ‖r n + d‖ ^ 2 + 2 * inner ℝ (u n - z) (r n + d) ≤ 0 := by
    have hle : ‖(u n - z) + (r n + d)‖ ≤ ‖u n - z‖ := by
      simpa only [hpt n, NNReal.coe_one, one_mul, dist_eq_norm] using
        hLip.dist_le_mul (u n) (hu n) z hzD
    linarith [norm_add_sq_real (u n - z) (r n + d), pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have hlim := ((hr.add (tendsto_const_nhds (x := d))).norm.pow 2).add hcross0
  exact ⟨hzD, (sub_eq_zero.mp (by simpa only [d] using norm_eq_zero.mp ((sq_eq_zero_iff).mp
    (le_antisymm (le_of_tendsto' (by simpa only [zero_add, add_zero] using hlim) hsq)
      (sq_nonneg ‖d‖))))).symm⟩
/-- Weak cluster points of an orbit with convergent squared distances coincide. -/
private theorem eq_of_weakCluster_of_tendsto_norm_sq {u : ℕ → H} {a b : H} {La Lb : ℝ}
    (ha : Tendsto (fun n ↦ ‖u n - a‖ ^ 2) atTop (nhds La))
    (hb : Tendsto (fun n ↦ ‖u n - b‖ ^ 2) atTop (nhds Lb)) {φ ψ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (hwa : Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (nhds (toWeakSpace ℝ H a)))
    (hwb : Tendsto (fun n ↦ toWeakSpace ℝ H (u (ψ n))) atTop (nhds (toWeakSpace ℝ H b))) :
    a = b := by
  have aux {c d : H} {Lc Ld : ℝ} {ρ : ℕ → ℕ}
      (hc : Tendsto (fun n ↦ ‖u n - c‖ ^ 2) atTop (nhds Lc))
      (hd : Tendsto (fun n ↦ ‖u n - d‖ ^ 2) atTop (nhds Ld)) (hρ : Tendsto ρ atTop atTop)
      (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u (ρ n))) atTop (nhds (toWeakSpace ℝ H c))) :
      Ld = Lc + ‖c - d‖ ^ 2 := tendsto_nhds_unique (hd.comp hρ) <| by
    simpa only [add_zero, mul_zero] using
      (((hc.comp hρ).add (tendsto_const_nhds (x := ‖c - d‖ ^ 2))).add
        ((tendsto_inner_sub_of_toWeakSpace (v := c - d) hw).const_mul 2)).congr fun n ↦ by
          simp only [Function.comp_apply]
          have hx : u (ρ n) - d = (u (ρ n) - c) + (c - d) := by abel
          rw [hx, norm_add_sq_real, add_right_comm]
  have hLb := aux ha hb hφ hwa
  have hLa := aux hb ha hψ hwb
  rw [norm_sub_rev] at hLa
  exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp (by linarith)))
/-- Orbit membership, residual vanishing, and convergence of squared distances to fixed points. -/
private theorem km_iterate_control (T : H → H) (D : Set H) (s : ℕ → ℝ) (x : ℕ → H)
    (hcv : Convex ℝ D) (hT : MapsTo T D D) (hLip : LipschitzOnWith 1 T D) (hx : x 0 ∈ D)
    (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (hsum : ¬ Summable fun k ↦ s k * (1 - s k))
    (hstep : ∀ k, x (k + 1) = x k + s k • (T (x k) - x k)) (p : H) (hp : p ∈ D)
    (hpT : T p = p) : (∀ k, x k ∈ D) ∧ Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) ∧
      (∀ k, ‖x k - p‖ ≤ ‖x 0 - p‖) ∧ ∀ q, q ∈ D → T q = q →
        Tendsto (fun k ↦ ‖x k - q‖ ^ 2) atTop (nhds (⨅ k, ‖x k - q‖ ^ 2)) := by
  have hmem : ∀ k, x k ∈ D := by
    intro k; induction k with
    | zero => exact hx
    | succ k ih => simpa only [hstep k] using hcv.add_smul_sub_mem ih (hT ih) (hs k)
  have hfejer {q : H} (hq : q ∈ D) (hqT : T q = q) (k : ℕ) : ‖x (k + 1) - q‖ ^ 2 ≤
      ‖x k - q‖ ^ 2 - s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2 := by
    simpa only [← hstep k] using norm_sq_kmStep_le hLip (hmem k) hq hqT (hs k)
  have ha (k : ℕ) : 0 ≤ s k * (1 - s k) := mul_nonneg (hs k).1 (sub_nonneg.mpr (hs k).2)
  have hdrop {q : H} (hq : q ∈ D) (hqT : T q = q) (k : ℕ) :
      ‖x (k + 1) - q‖ ^ 2 ≤ ‖x k - q‖ ^ 2 := by
    linarith [hfejer hq hqT k, mul_nonneg (ha k) (sq_nonneg ‖T (x k) - x k‖)]
  have hresLe (k : ℕ) : ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ := by
    have h := by simpa only [← hstep k] using norm_kmResidual_le hcv hT hLip (hmem k) (hs k)
    rwa [norm_sub_rev (x (k + 1)) (T (x (k + 1))), norm_sub_rev (x k) (T (x k))] at h
  have hsumsq : Summable fun k ↦ s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2 :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (ha k) (sq_nonneg _)) fun n ↦ by
      calc ∑ k ∈ Finset.range n, s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2
          ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hfejer hp hpT k]
        _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
        _ ≤ ‖x 0 - p‖ ^ 2 := by linarith [sq_nonneg ‖x n - p‖]
  have hres : Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_antitone_of_not_summable ha
      (antitone_nat_of_succ_le hresLe) (fun _ ↦ norm_nonneg _) hsumsq hsum)
  have hball (k : ℕ) : ‖x k - p‖ ≤ ‖x 0 - p‖ :=
    (antitone_nat_of_succ_le fun j ↦ le_of_sq_le_sq (hdrop hp hpT j) (norm_nonneg (x j - p)))
      (Nat.zero_le k)
  exact ⟨hmem, hres, hball, fun q hq hqT ↦ tendsto_atTop_ciInf
    (antitone_nat_of_succ_le (hdrop hq hqT)) ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩⟩
/-- **Gap 9.12.** Krasnosel'skiĭ--Mann convergence for a closed convex invariant
set and a divergent relaxation budget. The limit is characterized by scalar products. -/
theorem exists_weakLimit_krasnoselskiiMann (T : H → H) (D : Set H) (s : ℕ → ℝ) (x : ℕ → H)
    (hD : IsClosed D) (hcv : Convex ℝ D) (hT : MapsTo T D D)
    (hLip : LipschitzOnWith 1 T D) (hfix : ∃ z ∈ D, T z = z) (hx : x 0 ∈ D)
    (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (hsum : ¬ Summable fun k ↦ s k * (1 - s k))
    (hstep : ∀ k, x (k + 1) = x k + s k • (T (x k) - x k)) :
    ∃ z ∈ D, T z = z ∧
      Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) ∧
      ∀ y, Tendsto (fun k ↦ inner ℝ y (x k)) atTop (nhds (inner ℝ y z)) := by
  obtain ⟨p, hp, hpT⟩ := hfix
  obtain ⟨hmem, hres, hball, hsq⟩ :=
    km_iterate_control T D s x hcv hT hLip hx hs hsum hstep p hp hpT
  have hK := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)) p ‖x 0 - p‖
  obtain ⟨-, ⟨z, -, rfl⟩, φ, hφ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    (x := fun n ↦ toWeakSpace ℝ H (x n)) fun n ↦ mem_image_of_mem _
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hball n))
  have hz := fixedPoint_of_tendsto_toWeakSpace_of_residual hD hcv hLip (fun n ↦ hmem (φ n))
    (hres.comp hφ.tendsto_atTop) hlim
  refine ⟨z, hz.1, hz.2, hres, fun y ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨-, ⟨z', -, rfl⟩, ψ, hψ, hlim'⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    (x := fun n ↦ toWeakSpace ℝ H (x (ns n))) fun n ↦ mem_image_of_mem _
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hball (ns n)))
  have hidx := hns.comp hψ.tendsto_atTop
  have hz' := fixedPoint_of_tendsto_toWeakSpace_of_residual hD hcv hLip (fun n ↦ hmem (ns (ψ n)))
    (hres.comp hidx) hlim'
  have heq : z' = z := (eq_of_weakCluster_of_tendsto_norm_sq (hsq z hz.1 hz.2)
    (hsq z' hz'.1 hz'.2) hφ.tendsto_atTop hidx hlim hlim').symm
  have hy := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim')
    (InnerProductSpace.toDual ℝ H y)
  exact ⟨ψ, by simpa only [InnerProductSpace.toDual_apply_apply, heq] using hy⟩

/-- **Gap 9.9.** Accelerated proximal gradient converges at the inverse-square
objective rate. The proximal objective retains its extended-valued domain. -/
theorem fista_objective_le {f : H → ℝ} {g : H → EReal}
    (hf : Differentiable ℝ f) (hcv : ConvexOn ℝ univ f) (hg : HasConvexEpigraph g)
    (hclosed : IsClosed {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hproper : ∀ y, g y ≠ ⊥)
    {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzWith L (gradient f))
    (x y : ℕ → H) (t : ℕ → ℝ) (z : H) (hfinite : g z ≠ ⊤)
    (hz : ∀ v, (f z : EReal) + g z ≤ (f v : EReal) + g v)
    (hy : y 0 = x 0) (ht : t 0 = 1)
    (h : ∀ k,
      IsProximalPoint g (L : ℝ)⁻¹ (y k - (L : ℝ)⁻¹ • gradient f (y k)) (x (k + 1)) ∧
      t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) :
    ∀ k : ℕ, 0 < k → (f (x k) : EReal) + g (x k) ≤
      ((f z : EReal) + g z) + (2 * (L : ℝ) * ‖x 0 - z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 : ℝ) := by
  sorry

/-- **Gap 9.14.** A full Newton step lies in the domain of a closed self-concordant
function when its decrement is less than the reciprocal self-concordance constant. -/
theorem newton_mem_and_decrement_le_of_selfConcordance
    {f : H → ℝ} {U : Set H} (hU : IsOpen U) (hcv : ConvexOn ℝ U f)
    (hclosed : IsClosed {p : H × ℝ | p.1 ∈ U ∧ f p.1 ≤ p.2})
    (hf : ContDiffOn ℝ 3 f U) {M : ℝ} (hM : 0 < M)
    (Hess : H → H ≃L[ℝ] H)
    (hHess : ∀ x ∈ U, HasFDerivAt (gradient f) (Hess x : H →L[ℝ] H) x)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < inner ℝ v (Hess x v))
    (hsc : ∀ x ∈ U, ∀ v,
      |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)| ≤ 2 * M * (inner ℝ v (Hess x v)) ^ (3 / 2 : ℝ))
    {x : H} (hx : x ∈ U) :
    let dec := fun x ↦ Real.sqrt (inner ℝ (gradient f x) ((Hess x).symm (gradient f x)))
    let next := x - (Hess x).symm (gradient f x)
    M * dec x < 1 → next ∈ U ∧ dec next ≤ M * dec x ^ 2 / (1 - M * dec x) ^ 2 := by
  sorry

end Hilbert

/-- **Gap 9.8.** A smooth convex quadratic witness for the first-order span lower
bound in dimension at least $2k+1$. -/
theorem exists_firstOrder_lowerBound {n k : ℕ} (hk : 0 < k) (hn : 2 * k + 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : ℝ≥0} (hL : 0 < L) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)),
      z ≠ x₀ ∧ ConvexOn ℝ univ f ∧ ContDiff ℝ ∞ f ∧ LipschitzWith L (gradient f) ∧
      (∀ y, f z ≤ f y) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x₀ → IsSpanFirstOrder f x →
        3 * (L : ℝ) * ‖x₀ - z‖ ^ 2 / (32 * ((k : ℝ) + 1) ^ 2) ≤ f (x k) - f z ∧
        ‖x₀ - z‖ ^ 2 / 8 ≤ ‖x k - z‖ ^ 2 := by
  sorry

/-- The subgradient inequality at a proximal minimizer of a real convex function. -/
private theorem proximalPoint_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ univ g) {τ : ℝ} {a z : H}
    (hp : IsProximalPoint (fun u ↦ (g u : EReal)) τ a z) (v : H) :
    g z - g v ≤ inner ℝ (a - z) (z - v) / τ := by
  have ⟨hτ, hmin⟩ := isProximalPoint_iff.mp hp
  let d := v - z
  have hi : inner ℝ (z - a) d = inner ℝ (a - z) (z - v) := by
    dsimp only [d]
    rw [← neg_sub a z, ← neg_sub z v, inner_neg_left, inner_neg_right, neg_neg]
  have hline (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      g z - g v ≤ inner ℝ (z - a) d / τ + s * (‖d‖ ^ 2 / (2 * τ)) := by
    have hseg : z + s • d = (1 - s) • z + s • v := by
      simp only [d, smul_sub, sub_smul, one_smul]
      abel
    have hcv := hg.2 (mem_univ z) (mem_univ v) (sub_nonneg.mpr hs.2.le) hs.1.le
      (by ring : (1 - s) + s = 1)
    rw [← hseg] at hcv
    have hmin' := hmin (z + s • d)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin'
    have he : z + s • d - a = (z - a) + s • d := by abel
    rw [he, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1,
      real_inner_smul_right] at hmin'
    simp only [smul_eq_mul] at hcv
    have hmul : s * (g z - g v) ≤ (2 * (s * inner ℝ (z - a) d) + (s * ‖d‖) ^ 2) / (2 * τ) := by
      rw [add_div, add_div] at hmin'
      rw [add_div]
      linarith only [hmin', hcv]
    have hcancel : s * (g z - g v) ≤ s * (inner ℝ (z - a) d / τ + s * (‖d‖ ^ 2 / (2 * τ))) :=
      hmul.trans_eq (by field_simp [hτ.ne'])
    exact le_of_mul_le_mul_left hcancel hs.1
  have hlimit : Tendsto (fun s : ℝ ↦ inner ℝ (z - a) d / τ + s * (‖d‖ ^ 2 / (2 * τ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (inner ℝ (z - a) d / τ)) := by
    have hcont : Continuous fun s : ℝ ↦ inner ℝ (z - a) d / τ + s * (‖d‖ ^ 2 / (2 * τ)) := by
      fun_prop
    simpa only [zero_mul, add_zero] using
      (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  rw [← hi]
  have hnear : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit (hnear.mono fun s hs ↦ hline s hs)

/-- The squared-distance part of the proximal three-point inequality. -/
private theorem inner_sub_sub_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a z v : H) :
    inner ℝ (a - z) (z - v) = (‖v - a‖ ^ 2 - ‖v - z‖ ^ 2 - ‖z - a‖ ^ 2) / 2 := by
  have he : a - v = (a - z) + (z - v) := by abel
  have h := norm_add_sq_real (a - z) (z - v)
  rw [← he, norm_sub_rev a v, norm_sub_rev a z, norm_sub_rev z v] at h
  linarith only [h]

/-- The quadratic expression telescoped by an extrapolated primal–dual update. -/
private def primalDualEnergy {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (K : H →L[ℝ] J) (τ σ : ℝ) (u : H) (w : J) : ℝ :=
  ‖u‖ ^ 2 / (2 * τ) + ‖w‖ ^ 2 / (2 * σ) - inner ℝ w (K u)

/-- Under the step-size condition, the coupling term is bounded by the quadratic penalties. -/
private theorem abs_inner_apply_le_primalDual_penalty {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (K : H →L[ℝ] J) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hbound : τ * σ * ‖K‖ ^ 2 ≤ 1) (u : H) (w : J) :
    |inner ℝ w (K u)| ≤ ‖u‖ ^ 2 / (2 * τ) + ‖w‖ ^ 2 / (2 * σ) := by
  have hcross : |inner ℝ w (K u)| ≤ ‖K‖ * ‖u‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs, mul_comm _ ‖w‖]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm u) (norm_nonneg w))
  have hq : τ ^ 2 * ‖K‖ ^ 2 * ‖w‖ ^ 2 ≤ τ * (‖w‖ ^ 2 / σ) := by
    apply (mul_le_mul_iff_right₀ hσ).mp
    have he : σ * (τ * (‖w‖ ^ 2 / σ)) = τ * ‖w‖ ^ 2 := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hbound (mul_nonneg hτ.le (sq_nonneg ‖w‖))]
  refine hcross.trans ((mul_le_mul_iff_right₀ (mul_pos two_pos hτ)).mp ?_)
  have he : (2 * τ) * (‖u‖ ^ 2 / (2 * τ) + ‖w‖ ^ 2 / (2 * σ)) =
      ‖u‖ ^ 2 + τ * (‖w‖ ^ 2 / σ) := by
    field_simp [hτ.ne', hσ.ne']
  rw [he]
  nlinarith only [hq, sq_nonneg (‖u‖ - τ * ‖K‖ * ‖w‖)]

/-- One step trades the saddle gap and the energy of the increment for a decrease in
energy relative to the comparison point. -/
private theorem primalDual_gap_step_le {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (K : H →L[ℝ] J) {g : H → ℝ} {fstar : J → ℝ}
    (hg : ConvexOn ℝ univ g) (hf : ConvexOn ℝ univ fstar) {τ σ : ℝ}
    {x x' : H} {y y' : J} (v : H) (w : J)
    (hx : IsProximalPoint (fun u ↦ (g u : EReal)) τ (x - τ • K.adjoint y) x')
    (hy : IsProximalPoint (fun u ↦ (fstar u : EReal)) σ (y + σ • K ((2 : ℝ) • x' - x)) y') :
    (inner ℝ w (K x') - fstar w + g x') - (inner ℝ y' (K v) - fstar y' + g v) +
      primalDualEnergy K τ σ (v - x') (w - y') + primalDualEnergy K τ σ (x' - x) (y' - y) ≤
      primalDualEnergy K τ σ (v - x) (w - y) := by
  have hτ : 0 < τ := (isProximalPoint_iff.mp hx).1
  have hσ : 0 < σ := (isProximalPoint_iff.mp hy).1
  have hp := proximalPoint_sub_le hg hx v
  have hd := proximalPoint_sub_le hf hy w
  have hep : x - τ • K.adjoint y - x' = (x - x') - τ • K.adjoint y := by abel
  have hed : y + σ • K ((2 : ℝ) • x' - x) - y' = (y - y') + σ • K ((2 : ℝ) • x' - x) := by abel
  rw [hep, inner_sub_left, real_inner_smul_left, K.adjoint_inner_left, sub_div,
    mul_div_cancel_left₀ _ hτ.ne', inner_sub_sub_eq_norm_sq] at hp
  rw [hed, inner_add_left, real_inner_smul_left, add_div, mul_div_cancel_left₀ _ hσ.ne',
    inner_sub_sub_eq_norm_sq, real_inner_comm (y' - w) (K ((2 : ℝ) • x' - x))] at hd
  simp only [primalDualEnergy, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_right] at hp hd ⊢
  have htp : (‖v - x‖ ^ 2 - ‖v - x'‖ ^ 2 - ‖x' - x‖ ^ 2) / 2 / τ =
      ‖v - x‖ ^ 2 / (2 * τ) - ‖v - x'‖ ^ 2 / (2 * τ) - ‖x' - x‖ ^ 2 / (2 * τ) := by
    simp only [div_div, sub_div]
  have htd : (‖w - y‖ ^ 2 - ‖w - y'‖ ^ 2 - ‖y' - y‖ ^ 2) / 2 / σ =
      ‖w - y‖ ^ 2 / (2 * σ) - ‖w - y'‖ ^ 2 / (2 * σ) - ‖y' - y‖ ^ 2 / (2 * σ) := by
    simp only [div_div, sub_div]
  rw [htp] at hp
  rw [htd] at hd
  linarith only [hp, hd]

/-- Jensen's inequality for the uniform average of the first `k` updated iterates. -/
private theorem convexOn_iterateAverage_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ univ g) (x : ℕ → H) {k : ℕ} (hk : 0 < k) :
    g ((k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, x (j + 1)) ≤
      ((∑ j ∈ Finset.range k, g (x (j + 1))) / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsum : ∑ _j ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk']
  have h := hg.map_sum_le (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun j ↦ x (j + 1))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hsum (fun _ _ ↦ mem_univ _)
  rw [← Finset.smul_sum, ← Finset.smul_sum] at h
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- **Gap 9.13.** Ergodic primal-dual gap for the extrapolated primal-dual
hybrid gradient scheme with finite-valued objectives. See Chambolle and Pock,
Theorem 5.1 (pp. 213–214) and §C.1 (pp. 297–298). -/
theorem primalDualHybridGradient_gap_le {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (K : H →L[ℝ] J) (g : H → ℝ) (fstar : J → ℝ)
    (hg : ConvexOn ℝ univ g) (hf : ConvexOn ℝ univ fstar)
    (x : ℕ → H) (y : ℕ → J) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hbound : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (hstep : ∀ k,
      IsProximalPoint (fun v ↦ (g v : EReal)) τ (x k - τ • K.adjoint (y k)) (x (k + 1)) ∧
      IsProximalPoint (fun v ↦ (fstar v : EReal)) σ
        (y k + σ • K ((2 : ℝ) • x (k + 1) - x k)) (y (k + 1)))
    {k : ℕ} (hk : 0 < k) (v : H) (w : J) :
    let X := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, x (j + 1)
    let Y := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, y (j + 1)
    let L := fun x y ↦ inner ℝ y (K x) - fstar y + g x
    L X w - L v Y ≤ (‖v - x 0‖ ^ 2 / τ + ‖w - y 0‖ ^ 2 / σ) / k := by
  let X := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, x (j + 1)
  let Y := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, y (j + 1)
  let L := fun u q ↦ inner ℝ q (K u) - fstar q + g u
  let E := fun j ↦ primalDualEnergy K τ σ (v - x j) (w - y j)
  have hnonneg (u : H) (q : J) : 0 ≤ primalDualEnergy K τ σ u q := by
    dsimp only [primalDualEnergy]
    exact sub_nonneg.mpr ((le_abs_self _).trans
      (abs_inner_apply_le_primalDual_penalty K hτ hσ hbound u q))
  have hgap (j : ℕ) : L (x (j + 1)) w - L v (y (j + 1)) ≤ E j - E (j + 1) := by
    have hj := primalDual_gap_step_le K hg hf v w (hstep j).1 (hstep j).2
    have hj' := hnonneg (x (j + 1) - x j) (y (j + 1) - y j)
    dsimp only [E, L]
    linarith only [hj, hj']
  have htel : ∑ j ∈ Finset.range k, (E j - E (j + 1)) = E 0 - E k := by
    calc
      _ = ∑ j ∈ Finset.range k, (-E (j + 1) - -E j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = _ := by rw [Finset.sum_range_sub (fun j ↦ -E j)]; ring
  have hsum : ∑ j ∈ Finset.range k, (L (x (j + 1)) w - L v (y (j + 1))) ≤ E 0 - E k := by
    rw [← htel]
    exact Finset.sum_le_sum fun j _ ↦ hgap j
  have hinit : E 0 - E k ≤ ‖v - x 0‖ ^ 2 / τ + ‖w - y 0‖ ^ 2 / σ := by
    have hcross := neg_le_of_abs_le (abs_inner_apply_le_primalDual_penalty K hτ hσ hbound
      (v - x 0) (w - y 0))
    have he := hnonneg (v - x k) (w - y k)
    dsimp only [E, primalDualEnergy] at ⊢
    dsimp only [primalDualEnergy] at he
    simp only [div_eq_mul_inv] at hcross he ⊢
    norm_num at hcross he ⊢
    linarith only [hcross, he]
  have hprimal := convexOn_iterateAverage_le hg x hk
  have hdual := convexOn_iterateAverage_le hf y hk
  have hlinearX : inner ℝ w (K X) = (∑ j ∈ Finset.range k, inner ℝ w (K (x (j + 1)))) / k := by
    simp only [X, map_smul, map_sum, real_inner_smul_right, inner_sum, div_eq_mul_inv]
    ring
  have hlinearY : inner ℝ Y (K v) = (∑ j ∈ Finset.range k, inner ℝ (y (j + 1)) (K v)) / k := by
    simp only [Y, real_inner_smul_left, sum_inner, div_eq_mul_inv]
    ring
  calc
    L X w - L v Y ≤ (∑ j ∈ Finset.range k, (L (x (j + 1)) w - L v (y (j + 1)))) / k := by
      dsimp only [L]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, add_div, sub_div, hlinearX, hlinearY]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [mul_div_cancel_left₀ _ hk', mul_div_cancel_left₀ _ hk']
      linarith only [hprimal, hdual]
    _ ≤ _ := div_le_div_of_nonneg_right (hsum.trans hinit) (Nat.cast_nonneg k)

end NASC
