/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Prod
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Viscosity solutions and monotone schemes

Viscosity sub- and supersolutions of a second-order equation `F(x, u, Du, D²u) = 0` on a set
`K`, tested with smooth (`C^∞`) functions, and the Barles–Souganidis convergence theorem for
monotone, stable and consistent approximation schemes. See section 16 of `GAPS.md`.

## Notation

* `F x r p X`: the operator at the point `x`, value `r`, gradient `p` and Hessian `X`.
* `S h x r v`: a scheme with mesh parameter `h`, evaluated at `x` with the value `r` at `x`
  and the grid function `v` elsewhere.

## Main definitions

* `NASC.IsDegenerateElliptic F`: `F` is nonincreasing in the Hessian.
* `NASC.IsViscositySubsolution K F u`, `NASC.IsViscositySupersolution K F u`.

## Main results

* `NASC.exists_uniformLimit_of_monotoneScheme` (Barles–Souganidis): under comparison, a
  monotone, stable and consistent scheme converges uniformly on `K` to a continuous viscosity
  solution.
-/

public section

noncomputable section

namespace NASC

open Set Filter
open scoped Topology ContDiff

/-- Degenerate ellipticity of a second-order operator `F x r p X` (point, value, gradient,
Hessian): `F` is nonincreasing in the Hessian for the order `X ≤ Y ↔ ∀ v, X v v ≤ Y v v`. -/
def IsDegenerateElliptic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ x r p (X Y : E →L[ℝ] E →L[ℝ] ℝ), (∀ v, X v v ≤ Y v v) → F x r p Y ≤ F x r p X

/-- The defining property of `IsDegenerateElliptic`. -/
theorem isDegenerateElliptic_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) :
    IsDegenerateElliptic F ↔
      ∀ x r p (X Y : E →L[ℝ] E →L[ℝ] ℝ), (∀ v, X v v ≤ Y v v) → F x r p Y ≤ F x r p X :=
  Iff.rfl

/-- Viscosity subsolution of `F(x, u, Du, D²u) = 0` on `K`: `u` is upper semicontinuous on
`K`, and at every point of `K` where `u - φ` has a local maximum relative to `K`, for a smooth
test function `φ`, `F(x, u x, Dφ x, D²φ x) ≤ 0`. The operator sees `φ` only through its
first two derivatives at `x`, so the notion is local. -/
def IsViscositySubsolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) (u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u K ∧
    ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → IsLocalMaxOn (fun y ↦ u y - φ y) K x →
      F x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0

/-- The defining property of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) (u : E → ℝ) :
    IsViscositySubsolution K F u ↔ UpperSemicontinuousOn u K ∧
      ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → IsLocalMaxOn (fun y ↦ u y - φ y) K x →
        F x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0 :=
  Iff.rfl

/-- Viscosity supersolution of `F(x, u, Du, D²u) = 0` on `K`: `u` is lower semicontinuous on
`K`, and at every point of `K` where `u - φ` has a local minimum relative to `K`, for a smooth
test function `φ`, `0 ≤ F(x, u x, Dφ x, D²φ x)`. -/
def IsViscositySupersolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) (u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u K ∧
    ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → IsLocalMinOn (fun y ↦ u y - φ y) K x →
      0 ≤ F x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)

/-- The defining property of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) (u : E → ℝ) :
    IsViscositySupersolution K F u ↔ LowerSemicontinuousOn u K ∧
      ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → IsLocalMinOn (fun y ↦ u y - φ y) K x →
        0 ≤ F x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) :=
  Iff.rfl

section HalfRelaxed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric

/-- Pairs of a mesh `h > 0` and a base point approaching `x` inside `K`. -/
private abbrev halfRelaxedFilter (K : Set E) (x : E) : Filter (ℝ × E) :=
  𝓝[>] (0 : ℝ) ×ˢ 𝓝[K] x

/-- Half-relaxed limsup of `w` on `K` at `x`. -/
private abbrev halfRelaxedLimsup (K : Set E) (w : ℝ → E → ℝ) (x : E) : ℝ :=
  limsup (fun q : ℝ × E ↦ w q.1 q.2) (halfRelaxedFilter K x)

/-- Half-relaxed liminf of `w` on `K` at `x`. -/
private abbrev halfRelaxedLiminf (K : Set E) (w : ℝ → E → ℝ) (x : E) : ℝ :=
  liminf (fun q : ℝ × E ↦ w q.1 q.2) (halfRelaxedFilter K x)

/-- The half-relaxed filter is nontrivial at a point of `K`. -/
private theorem halfRelaxedFilter_neBot {K : Set E} {x : E} (hx : x ∈ K) :
    (halfRelaxedFilter K x).NeBot :=
  prod_neBot.mpr ⟨inferInstance, nhdsWithin_neBot_of_mem hx⟩

/-- Equiboundedness passes to the half-relaxed filter. -/
private theorem eventually_abs_halfRelaxed {K : Set E} {x : E} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    ∀ᶠ q in halfRelaxedFilter K x, |w q.1 q.2| ≤ C := by
  filter_upwards [hbound.prod_inl (𝓝[K] x),
    (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hy).prod_inr (𝓝[>] (0 : ℝ))]
    with q hq hy
  exact hq q.2 hy

/-- The half-relaxed trace is bounded above. -/
private theorem halfRelaxed_isBoundedUnder_le {K : Set E} {x : E} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    IsBoundedUnder (· ≤ ·) (halfRelaxedFilter K x) (fun q ↦ w q.1 q.2) :=
  isBoundedUnder_of_eventually_le
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).2)

/-- The half-relaxed trace is bounded below. -/
private theorem halfRelaxed_isBoundedUnder_ge {K : Set E} {x : E} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    IsBoundedUnder (· ≥ ·) (halfRelaxedFilter K x) (fun q ↦ w q.1 q.2) :=
  isBoundedUnder_of_eventually_ge
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).1)

/-- The half-relaxed trace is cobounded above. -/
private theorem halfRelaxed_isCoboundedUnder_le {K : Set E} {x : E} {w : ℝ → E → ℝ} {C : ℝ}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    IsCoboundedUnder (· ≤ ·) (halfRelaxedFilter K x) (fun q ↦ w q.1 q.2) :=
  @isCoboundedUnder_le_of_eventually_le ℝ (ℝ × E) _ (halfRelaxedFilter K x)
    (halfRelaxedFilter_neBot hx) (fun q ↦ w q.1 q.2) (-C)
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).1)

/-- The half-relaxed trace is cobounded below. -/
private theorem halfRelaxed_isCoboundedUnder_ge {K : Set E} {x : E} {w : ℝ → E → ℝ} {C : ℝ}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    IsCoboundedUnder (· ≥ ·) (halfRelaxedFilter K x) (fun q ↦ w q.1 q.2) :=
  @isCoboundedUnder_ge_of_eventually_le ℝ (ℝ × E) _ (halfRelaxedFilter K x)
    (halfRelaxedFilter_neBot hx) (fun q ↦ w q.1 q.2) C
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).2)

/-- The half-relaxed limsup is at most the equibound. -/
private theorem halfRelaxedLimsup_le {K : Set E} {w : ℝ → E → ℝ} {C : ℝ} {x : E}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    halfRelaxedLimsup K w x ≤ C :=
  limsup_le_of_le (halfRelaxed_isCoboundedUnder_le hx hbound)
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).2)

/-- The half-relaxed liminf is at least the negative equibound. -/
private theorem halfRelaxedLiminf_ge {K : Set E} {w : ℝ → E → ℝ} {C : ℝ} {x : E}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    -C ≤ halfRelaxedLiminf K w x :=
  le_liminf_of_le (halfRelaxed_isCoboundedUnder_ge hx hbound)
    ((eventually_abs_halfRelaxed hbound).mono fun _ hq ↦ (abs_le.mp hq).1)

/-- On `K`, the half-relaxed liminf does not exceed the limsup. -/
private theorem halfRelaxed_liminf_le_limsup {K : Set E} {w : ℝ → E → ℝ} {C : ℝ} {x : E}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    halfRelaxedLiminf K w x ≤ halfRelaxedLimsup K w x :=
  @liminf_le_limsup ℝ (ℝ × E) _ (halfRelaxedFilter K x) (halfRelaxedFilter_neBot hx)
    (fun q ↦ w q.1 q.2) (halfRelaxed_isBoundedUnder_le hbound)
    (halfRelaxed_isBoundedUnder_ge hbound)

/-- Negating the grid function swaps the half-relaxed limsup and liminf. -/
private theorem halfRelaxedLimsup_neg {K : Set E} {w : ℝ → E → ℝ} {C : ℝ} {x : E}
    (hx : x ∈ K) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    halfRelaxedLimsup K (fun h ↦ -w h) x = -halfRelaxedLiminf K w x := by
  unfold halfRelaxedLimsup halfRelaxedLiminf
  have hsub := limsup_const_sub (halfRelaxedFilter K x) (fun q : ℝ × E ↦ w q.1 q.2) (0 : ℝ)
    (halfRelaxed_isCoboundedUnder_ge hx hbound) (halfRelaxed_isBoundedUnder_ge hbound)
  refine Eq.trans (limsup_congr ?_) (hsub.trans (zero_sub _))
  filter_upwards with q
  simp [Pi.neg_apply, zero_sub]

/-- The half-relaxed limsup is upper semicontinuous on `K`. -/
private theorem halfRelaxedLimsup_upperSemicontinuousOn {K : Set E} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    UpperSemicontinuousOn (halfRelaxedLimsup K w) K := by
  intro x hx β hβ
  obtain ⟨t, hxt, htβ⟩ := exists_between hβ
  have hlt := eventually_lt_of_limsup_lt hxt (halfRelaxed_isBoundedUnder_le hbound)
  rw [eventually_prod_iff] at hlt
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := hlt
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff_ball] at hpb
  obtain ⟨δ, hδ, hball⟩ := hpb
  have hnear : ∀ᶠ y in 𝓝[K] x, y ∈ K ∧ dist y x < δ := by
    rw [eventually_nhdsWithin_iff]
    refine (eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun y hy ↦ hy⟩).mono ?_
    intro y hy hyK
    exact ⟨hyK, hy⟩
  filter_upwards [hnear] with y hy
  have hle : halfRelaxedLimsup K w y ≤ t := by
    refine limsup_le_of_le (halfRelaxed_isCoboundedUnder_le hy.1 hbound) ?_
    have hρ : 0 < δ - dist y x := sub_pos.mpr hy.2
    have hpb' : ∀ᶠ z in 𝓝[K] y, pb z := by
      rw [eventually_nhdsWithin_iff]
      refine eventually_of_mem (ball_mem_nhds y hρ) ?_
      intro z hz hzK
      refine hball z ?_ hzK
      rw [mem_ball]
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < (δ - dist y x) + dist y x := add_lt_add_left (mem_ball.mp hz) (dist y x)
        _ = δ := by rw [sub_add_cancel]
    filter_upwards [hpa.prod_inl (𝓝[K] y), hpb'.prod_inr (𝓝[>] (0 : ℝ))] with q hqa hqb
    exact le_of_lt (hall hqa hqb)
  exact hle.trans_lt htβ

/-- The half-relaxed liminf is lower semicontinuous on `K`. -/
private theorem halfRelaxedLiminf_lowerSemicontinuousOn {K : Set E} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) :
    LowerSemicontinuousOn (halfRelaxedLiminf K w) K := by
  have hneg : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |(-w h) y| ≤ C := by
    filter_upwards [hbound] with h hh y hy
    simpa [abs_neg] using hh y hy
  have husc := halfRelaxedLimsup_upperSemicontinuousOn hneg
  intro x hx γ hγ
  have hlt : halfRelaxedLimsup K (fun h ↦ -w h) x < -γ := by
    rw [halfRelaxedLimsup_neg hx hbound]
    exact neg_lt_neg hγ
  filter_upwards [husc x hx (-γ) hlt,
    eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z hz hzK
  rw [halfRelaxedLimsup_neg hzK hbound] at hz
  exact neg_lt_neg_iff.mp hz

/-- Squared distance to a fixed point. -/
private def normSqShift (x₀ y : E) : ℝ := ‖y - x₀‖ ^ 2

/-- Fourth power of the distance, written as a product of squares. -/
private def normPowFour (x₀ y : E) : ℝ := normSqShift x₀ y * normSqShift x₀ y

/-- The squared distance to a fixed point is smooth. -/
private theorem contDiff_normSqShift (x₀ : E) : ContDiff ℝ ∞ (normSqShift x₀) := by
  unfold normSqShift
  exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

/-- The fourth-power bump is smooth. -/
private theorem contDiff_normPowFour (x₀ : E) : ContDiff ℝ ∞ (normPowFour x₀) := by
  unfold normPowFour
  exact (contDiff_normSqShift x₀).mul (contDiff_normSqShift x₀)

/-- The squared distance vanishes at its center. -/
private theorem normSqShift_self (x₀ : E) : normSqShift x₀ x₀ = 0 := by
  simp [normSqShift]

/-- The fourth-power bump vanishes at its center. -/
private theorem normPowFour_self (x₀ : E) : normPowFour x₀ x₀ = 0 := by
  simp [normPowFour, normSqShift_self]

/-- Derivative of the squared distance. -/
private theorem fderiv_normSqShift_apply (x₀ y : E) :
    fderiv ℝ (normSqShift x₀) y = 2 • innerSL ℝ (y - x₀) := by
  unfold normSqShift
  rw [fderiv_comp_sub (f := fun z : E ↦ ‖z‖ ^ 2) (x := y) x₀]
  exact fderiv_norm_sq_apply (y - x₀)

/-- The squared distance has vanishing derivative at its center. -/
private theorem fderiv_normSqShift_self (x₀ : E) : fderiv ℝ (normSqShift x₀) x₀ = 0 := by
  rw [fderiv_normSqShift_apply, sub_self]
  simp [map_zero]

/-- Derivatives of the squared distance remain smooth. -/
private theorem contDiff_fderiv_normSqShift (x₀ : E) :
    ContDiff ℝ ∞ (fderiv ℝ (normSqShift x₀)) :=
  (contDiff_normSqShift x₀).fderiv_right le_rfl

/-- The fourth-power bump has vanishing derivative at its center. -/
private theorem fderiv_normPowFour_self (x₀ : E) : fderiv ℝ (normPowFour x₀) x₀ = 0 := by
  have hs : DifferentiableAt ℝ (normSqShift x₀) x₀ :=
    (contDiff_normSqShift x₀).differentiable (by decide) x₀
  unfold normPowFour
  rw [fderiv_fun_mul hs hs, fderiv_normSqShift_self]
  simp [smul_zero]

/-- The fourth-power bump has vanishing second derivative at its center. -/
private theorem fderiv_fderiv_normPowFour_self (x₀ : E) :
    fderiv ℝ (fderiv ℝ (normPowFour x₀)) x₀ = 0 := by
  have hd : Differentiable ℝ (normSqShift x₀) :=
    (contDiff_normSqShift x₀).differentiable (by decide)
  have hD : Differentiable ℝ (fderiv ℝ (normSqShift x₀)) :=
    (contDiff_fderiv_normSqShift x₀).differentiable (by decide)
  have hpoint : fderiv ℝ (normPowFour x₀) = fun y ↦
      normSqShift x₀ y • fderiv ℝ (normSqShift x₀) y +
        normSqShift x₀ y • fderiv ℝ (normSqShift x₀) y := by
    funext y
    unfold normPowFour
    exact fderiv_fun_mul (hd y) (hd y)
  rw [hpoint]
  have hφ : DifferentiableAt ℝ
      (fun y ↦ normSqShift x₀ y • fderiv ℝ (normSqShift x₀) y) x₀ :=
    (hd x₀).smul (hD x₀)
  rw [fderiv_fun_add hφ hφ]
  have hzero : fderiv ℝ (fun y ↦ normSqShift x₀ y • fderiv ℝ (normSqShift x₀) y) x₀ = 0 := by
    rw [fderiv_fun_smul (hd x₀) (hD x₀), normSqShift_self, fderiv_normSqShift_self]
    simp [zero_smul, add_zero]
  rw [hzero, add_zero]

/-- Negating a scalar function negates both jets. -/
private theorem fderiv_fderiv_neg {φ : E → ℝ} (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ -φ y)) x = -fderiv ℝ (fderiv ℝ φ) x := by
  have hfun : fderiv ℝ (fun y ↦ -φ y) = fun y ↦ -fderiv ℝ φ y := by
    funext y
    exact fderiv_fun_neg
  rw [hfun]
  exact fderiv_fun_neg

/-- A smooth strict bump with the same 2-jet as `φ` at a local maximum on `K`. -/
private theorem exists_strictGlobalMax_test {K : Set E} (hK : IsCompact K) {v φ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ K) (hv : UpperSemicontinuousOn v K) (hφ : ContDiff ℝ ∞ φ)
    (hloc : IsLocalMaxOn (fun y ↦ v y - φ y) K x₀) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ψ x₀ = v x₀ ∧
      fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ ∧
      fderiv ℝ (fderiv ℝ ψ) x₀ = fderiv ℝ (fderiv ℝ φ) x₀ ∧
      (∀ y ∈ K, v y ≤ ψ y) ∧ (∀ y ∈ K, v y = ψ y → y = x₀) := by
  unfold IsLocalMaxOn IsMaxFilter at hloc
  rw [eventually_nhdsWithin_iff] at hloc
  obtain ⟨r, hr, hrball⟩ := eventually_nhds_iff_ball.mp hloc
  let c0 : ℝ := v x₀ - φ x₀
  let S : Set E := K ∩ (ball x₀ r)ᶜ
  have hS : IsCompact S := hK.inter_right (isOpen_ball (x := x₀) (ε := r)).isClosed_compl
  obtain ⟨M, hM⟩ := (hv.mono (inter_subset_left (s := K))).bddAbove_of_isCompact hS
  obtain ⟨m, hm⟩ := hS.bddBelow_image hφ.continuous.continuousOn
  let B : ℝ := M - m - c0
  let den : ℝ := (r ^ 2) * (r ^ 2)
  have hden : 0 < den := mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hr)
  let A : ℝ := max 1 ((B + 1) / den)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let g : E → ℝ := normPowFour x₀
  let ψ : E → ℝ := fun y ↦ φ y + c0 + A * g y
  have hψc : ContDiff ℝ ∞ ψ :=
    ((hφ.add contDiff_const).add (contDiff_const.mul (contDiff_normPowFour x₀)))
  have hnonneg : ∀ y, 0 ≤ A * g y := fun y ↦ mul_nonneg hA.le (mul_self_nonneg (normSqShift x₀ y))
  have hball_le : ∀ y ∈ K ∩ ball x₀ r, v y ≤ ψ y := by
    intro y hy
    have hsub : v y - φ y ≤ c0 := hrball y hy.2 hy.1
    rw [sub_le_iff_le_add, add_comm] at hsub
    exact hsub.trans (le_add_of_nonneg_right (hnonneg y))
  have hS_lt : ∀ y ∈ S, v y < ψ y := by
    intro y hy
    have hdist : r ≤ ‖y - x₀‖ := by
      have hnot : ¬ dist y x₀ < r := by simpa [mem_compl, mem_ball] using hy.2
      rw [dist_eq_norm] at hnot
      exact le_of_not_gt hnot
    have hsq : r ^ 2 ≤ normSqShift x₀ y := by
      simpa [normSqShift] using pow_le_pow_left₀ hr.le hdist 2
    have hg : den ≤ g y := by
      simpa [g, normPowFour, den] using
        mul_le_mul hsq hsq (sq_nonneg r) (sq_nonneg ‖y - x₀‖)
    have hAden : B + 1 ≤ A * den := by
      have hdiv : (B + 1) / den ≤ A := le_max_right _ _
      rwa [div_le_iff₀ hden] at hdiv
    have hAg : A * den ≤ A * g y := mul_le_mul_of_nonneg_left hg hA.le
    have hvM : v y ≤ M := hM (mem_image_of_mem v hy)
    have hmφ : m ≤ φ y := hm (mem_image_of_mem φ hy)
    have hBnd : v y - φ y - c0 ≤ B := by
      simpa [B] using sub_le_sub_right (sub_le_sub hvM hmφ) c0
    have hstep : v y - φ y - c0 < A * g y :=
      lt_of_le_of_lt hBnd (lt_of_lt_of_le (lt_add_of_pos_right B one_pos) (hAden.trans hAg))
    calc v y = v y - φ y - c0 + (φ y + c0) := by rw [sub_sub, sub_add_cancel]
      _ < A * g y + (φ y + c0) := add_lt_add_left hstep (φ y + c0)
      _ = φ y + c0 + A * g y := by rw [add_comm]
      _ = ψ y := by simp only [ψ]
  have hle : ∀ y ∈ K, v y ≤ ψ y := by
    intro y hy
    by_cases hyb : y ∈ ball x₀ r
    · exact hball_le y ⟨hy, hyb⟩
    · exact (hS_lt y ⟨hy, by simpa [mem_compl, mem_ball] using hyb⟩).le
  have hstrict : ∀ y ∈ K, v y = ψ y → y = x₀ := by
    intro y hy heq
    by_cases hyb : y ∈ ball x₀ r
    · have hmid : φ y + c0 = ψ y := by
        apply le_antisymm (le_add_of_nonneg_right (hnonneg y))
        have hsub : v y - φ y ≤ c0 := hrball y hyb hy
        rw [sub_le_iff_le_add, add_comm] at hsub
        exact le_of_eq_of_le heq.symm hsub
      have hzero : A * g y = 0 := by
        apply add_left_cancel (a := φ y + c0)
        simp only [add_zero]
        exact hmid.symm
      have hg0 : g y = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hA)
      have hsq0 : normSqShift x₀ y = 0 := mul_self_eq_zero.mp (by simpa [g, normPowFour] using hg0)
      have hnorm : ‖y - x₀‖ = 0 := sq_eq_zero_iff.mp (by simpa [normSqShift] using hsq0)
      exact eq_of_sub_eq_zero (norm_eq_zero.mp hnorm)
    · exact absurd heq (ne_of_lt (hS_lt y ⟨hy, by simpa [mem_compl, mem_ball] using hyb⟩))
  have hψx : ψ x₀ = v x₀ := by
    simp only [ψ, g, normPowFour_self, mul_zero, add_zero, c0]
    rw [add_comm, sub_add_cancel]
  have hD : ∀ y, fderiv ℝ ψ y = fderiv ℝ φ y + A • fderiv ℝ g y := by
    intro y
    have hφd : DifferentiableAt ℝ φ y := hφ.differentiable (by decide) y
    have hgd : DifferentiableAt ℝ g y := (contDiff_normPowFour x₀).differentiable (by decide) y
    unfold ψ g
    rw [fderiv_fun_add (hφd.add_const c0) (hgd.const_mul A), fderiv_add_const,
      fderiv_const_mul hgd A]
  have hD1 : fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ := by
    rw [hD, fderiv_normPowFour_self, smul_zero, add_zero]
  have hφ2c : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right le_rfl
  have hg2c : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_normPowFour x₀).fderiv_right le_rfl
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) x₀ := hφ2c.differentiable (by decide) x₀
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x₀ := hg2c.differentiable (by decide) x₀
  have hD2 : fderiv ℝ (fderiv ℝ ψ) x₀ = fderiv ℝ (fderiv ℝ φ) x₀ := by
    have hEq : fderiv ℝ ψ = fun y ↦ fderiv ℝ φ y + A • fderiv ℝ g y := by
      funext y
      exact hD y
    have hgs : DifferentiableAt ℝ (fun y ↦ A • fderiv ℝ g y) x₀ :=
      (hg2.const_smul A).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Pi.smul_apply A (fderiv ℝ g) y).symm)
    rw [hEq, fderiv_fun_add hφ2 hgs, fderiv_fun_const_smul hg2 A,
      fderiv_fderiv_normPowFour_self, smul_zero, add_zero]
  exact ⟨ψ, hψc, hψx, hD1, hD2, hle, hstrict⟩

/-- A sequence in the half-relaxed filter realizing the limsup, eventually in a given set. -/
private theorem exists_halfRelaxed_realizer {K : Set E} {x : E} (hx : x ∈ K) {w : ℝ → E → ℝ}
    {C : ℝ} (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) {P : ℝ → Prop}
    (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) :
    ∃ s : ℕ → ℝ × E, (∀ n, 0 < (s n).1 ∧ (s n).2 ∈ K ∧ |w (s n).1 (s n).2| ≤ C ∧ P (s n).1) ∧
      Tendsto (fun n ↦ (s n).1) atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun n ↦ (s n).2) atTop (𝓝[K] x) ∧
      Tendsto (fun n ↦ w (s n).1 (s n).2) atTop (𝓝 (halfRelaxedLimsup K w x)) := by
  have hcob := halfRelaxed_isCoboundedUnder_le hx hbound
  have hbd := halfRelaxed_isBoundedUnder_le (x := x) hbound
  obtain ⟨s0, hsval, hsfilt⟩ :=
    @exists_seq_tendsto_limsup ℝ (ℝ × E) _ _ _ _ (halfRelaxedFilter K x)
      (halfRelaxedFilter_neBot hx) inferInstance (fun q ↦ w q.1 q.2) hcob hbd
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h :=
    eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ mem_Ioi.mp hh
  have hmem : ∀ᶠ y in 𝓝[K] x, y ∈ K :=
    eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hy
  have hgood : ∀ᶠ q in halfRelaxedFilter K x,
      0 < q.1 ∧ q.2 ∈ K ∧ |w q.1 q.2| ≤ C ∧ P q.1 := by
    filter_upwards [hpos.prod_inl (𝓝[K] x), hmem.prod_inr (𝓝[>] (0 : ℝ)),
      (eventually_abs_halfRelaxed hbound), hP.prod_inl (𝓝[K] x)] with q hq0 hqK hqC hqP
    exact ⟨hq0, hqK, hqC, hqP⟩
  have hev := hsfilt.eventually hgood
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨fun n ↦ s0 (n + N), fun n ↦ hN _ (Nat.le_add_left N n), ?_, ?_, ?_⟩
  · exact (tendsto_add_atTop_iff_nat N).2 (tendsto_fst.comp hsfilt)
  · exact (tendsto_add_atTop_iff_nat N).2 (tendsto_snd.comp hsfilt)
  · exact (tendsto_add_atTop_iff_nat N).2 hsval

/-- Monotonicity makes the scheme quotient nonpositive on a grid function under a test shift. -/
private theorem scheme_quotient_nonpos {S : ℝ → E → ℝ → (E → ℝ) → ℝ} {h : ℝ} {x : E}
    {K : Set E} {u ψ : E → ℝ} {ξ : ℝ}
    (hmono : ∀ (r : ℝ) (v wv : E → ℝ), (∀ y ∈ K, v y ≤ wv y) → S h x r wv ≤ S h x r v)
    (hh : 0 < h) (hdom : ∀ y ∈ K, u y ≤ ψ y + ξ) (heq : u x = ψ x + ξ)
    (hS : S h x (u x) u = 0) :
    S h x (ψ x + ξ) (fun y ↦ ψ y + ξ) / h ≤ 0 := by
  have hle := hmono (u x) u (fun y ↦ ψ y + ξ) hdom
  rw [hS, heq] at hle
  exact div_nonpos_of_nonpos_of_nonneg hle hh.le

/-- Monotonicity makes the scheme quotient nonnegative on a grid function over a test shift. -/
private theorem scheme_quotient_nonneg {S : ℝ → E → ℝ → (E → ℝ) → ℝ} {h : ℝ} {x : E}
    {K : Set E} {u ψ : E → ℝ} {ξ : ℝ}
    (hmono : ∀ (r : ℝ) (v wv : E → ℝ), (∀ y ∈ K, v y ≤ wv y) → S h x r wv ≤ S h x r v)
    (hh : 0 < h) (hdom : ∀ y ∈ K, ψ y + ξ ≤ u y) (heq : u x = ψ x + ξ)
    (hS : S h x (u x) u = 0) :
    0 ≤ S h x (ψ x + ξ) (fun y ↦ ψ y + ξ) / h := by
  have hle := hmono (u x) (fun y ↦ ψ y + ξ) u hdom
  rw [hS, heq] at hle
  exact div_nonneg hle hh.le

/-- Contact points of the scheme solutions with a strict majorant of the half-relaxed limsup. -/
private theorem exists_touching_sequence {K : Set E} (hK : IsCompact K) {x₀ : E} (hx₀ : x₀ ∈ K)
    {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hdom0 : ∀ y ∈ K, halfRelaxedLimsup K w y ≤ ψ y)
    (hstrict : ∀ y ∈ K, halfRelaxedLimsup K w y = ψ y → y = x₀)
    (heq0 : halfRelaxedLimsup K w x₀ = ψ x₀)
    (hcont : ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (w h) K) {P : ℝ → Prop}
    (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) :
    ∃ hseq : ℕ → ℝ, ∃ z : ℕ → E, ∃ ξ : ℕ → ℝ,
      (∀ n, 0 < hseq n ∧ z n ∈ K ∧ P (hseq n)) ∧
      Tendsto hseq atTop (𝓝[>] (0 : ℝ)) ∧ Tendsto z atTop (𝓝[K] x₀) ∧
      Tendsto ξ atTop (𝓝 0) ∧ (∀ n, ∀ y ∈ K, w (hseq n) y ≤ ψ y + ξ n) ∧
      (∀ n, w (hseq n) (z n) = ψ (z n) + ξ n) := by
  have hQ : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h ∧ ContinuousOn (w h) K ∧ ∀ y ∈ K, |w h y| ≤ C :=
    hP.and (hcont.and hbound)
  obtain ⟨s, hs, hh, hy, hval⟩ := exists_halfRelaxed_realizer hx₀ hbound hQ
  rw [heq0] at hval
  have hPcont : ∀ n, P (s n).1 ∧ ContinuousOn (w (s n).1) K ∧ ∀ y ∈ K, |w (s n).1 y| ≤ C :=
    fun n ↦ (hs n).2.2.2
  have hmax_ex : ∀ n, ∃ p ∈ K, IsMaxOn (fun y ↦ w (s n).1 y - ψ y) K p :=
    fun n ↦ hK.exists_isMaxOn ⟨x₀, hx₀⟩ (((hPcont n).2.1).sub hψ.continuousOn)
  let z : ℕ → E := fun n ↦ Classical.choose (hmax_ex n)
  have hz : ∀ n, z n ∈ K ∧ IsMaxOn (fun y ↦ w (s n).1 y - ψ y) K (z n) :=
    fun n ↦ Classical.choose_spec (hmax_ex n)
  let ξ : ℕ → ℝ := fun n ↦ w (s n).1 (z n) - ψ (z n)
  have heqz : ∀ n, w (s n).1 (z n) = ψ (z n) + ξ n := by
    intro n
    rw [add_comm, ← sub_add_cancel (w (s n).1 (z n)) (ψ (z n))]
  have hdom : ∀ n, ∀ y ∈ K, w (s n).1 y ≤ ψ y + ξ n := by
    intro n y hyK
    have hineq := (isMaxOn_iff.mp (hz n).2) y hyK
    rw [sub_le_iff_le_add, add_comm] at hineq
    exact hineq
  have hδle : ∀ n, w (s n).1 (s n).2 - ψ (s n).2 ≤ ξ n :=
    fun n ↦ (isMaxOn_iff.mp (hz n).2) (s n).2 (hs n).2.1
  have hδ0 : Tendsto (fun n ↦ w (s n).1 (s n).2 - ψ (s n).2) atTop (𝓝 0) := by
    have hψy : Tendsto (fun n ↦ ψ (s n).2) atTop (𝓝 (ψ x₀)) :=
      (hψ.tendsto x₀).comp (tendsto_nhds_of_tendsto_nhdsWithin hy)
    simpa [sub_self] using hval.sub hψy
  obtain ⟨M, hM⟩ := hK.bddAbove_image hψ.continuousOn
  obtain ⟨m, hm⟩ := hK.bddBelow_image hψ.continuousOn
  have hξ_hi : ∀ n, ξ n ≤ C - m := by
    intro n
    exact sub_le_sub (abs_le.mp ((hPcont n).2.2 (z n) (hz n).1)).2
      (hm (mem_image_of_mem ψ (hz n).1))
  have hξ_lo : ∀ n, -C - M ≤ ξ n := by
    intro n
    calc -C - M = -C + -M := by rw [sub_eq_add_neg]
      _ ≤ w (s n).1 (z n) + -ψ (z n) :=
          add_le_add (abs_le.mp ((hPcont n).2.2 (z n) (hz n).1)).1
            (neg_le_neg (hM (mem_image_of_mem ψ (hz n).1)))
      _ = ξ n := by rw [← sub_eq_add_neg]
  obtain ⟨zstar, hzstar, σ, hσ, hzlim⟩ := hK.tendsto_subseq fun n ↦ (hz n).1
  have hξle : IsBoundedUnder (· ≤ ·) atTop (ξ ∘ σ) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ hξ_hi (σ n))
  have hξge : IsBoundedUnder (· ≥ ·) atTop (ξ ∘ σ) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ hξ_lo (σ n))
  have hξcob : IsCoboundedUnder (· ≤ ·) atTop (ξ ∘ σ) := hξge.isCoboundedUnder_le
  have hξcobge : IsCoboundedUnder (· ≥ ·) atTop (ξ ∘ σ) := hξle.isCoboundedUnder_ge
  have hinfξ : 0 ≤ liminf (ξ ∘ σ) atTop := by
    refine le_of_forall_sub_le fun ε hε ↦ ?_
    rw [zero_sub]
    have hclose : ∀ᶠ n in atTop, -ε < w (s n).1 (s n).2 - ψ (s n).2 := by
      have hball := (Metric.tendsto_nhds.mp hδ0) ε hε
      filter_upwards [hball] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact (abs_lt.mp hn).1
    rw [eventually_atTop] at hclose
    obtain ⟨N0, hN0⟩ := hclose
    have hσtop := hσ.tendsto_atTop
    rw [Filter.tendsto_atTop] at hσtop
    refine le_liminf_of_le hξcobge ?_
    filter_upwards [hσtop N0] with n hn
    exact (hN0 (σ n) hn).le.trans (hδle (σ n))
  have hz_within : Tendsto (z ∘ σ) atTop (𝓝[K] zstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hzlim (Eventually.of_forall fun n ↦ (hz (σ n)).1)
  have hpair : Tendsto (fun n ↦ ((s (σ n)).1, z (σ n))) atTop (halfRelaxedFilter K zstar) :=
    (hh.comp hσ.tendsto_atTop).prodMk hz_within
  have hcobw : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ w (s (σ n)).1 (z (σ n))) :=
    isCoboundedUnder_le_of_le atTop fun n ↦
      (abs_le.mp ((hPcont (σ n)).2.2 (z (σ n)) (hz (σ n)).1)).1
  have hlimsup_w : limsup (fun n ↦ w (s (σ n)).1 (z (σ n))) atTop ≤
      halfRelaxedLimsup K w zstar :=
    hpair.limsup_comp_le_limsup hcobw (halfRelaxed_isBoundedUnder_le (x := zstar) hbound)
  have hsum_le : limsup (fun n ↦ (ξ ∘ σ) n + ψ (z (σ n))) atTop ≤ ψ zstar := by
    rw [limsup_congr (Eventually.of_forall fun n ↦ by
      simp only [Function.comp_apply]
      rw [add_comm, ← heqz (σ n)])]
    exact hlimsup_w.trans (hdom0 zstar hzstar)
  have hψle : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ψ (z (σ n))) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n ↦ hM (mem_image_of_mem ψ (hz (σ n)).1))
  have hψge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ψ (z (σ n))) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n ↦ hm (mem_image_of_mem ψ (hz (σ n)).1))
  have hψlim : Tendsto (fun n ↦ ψ (z (σ n))) atTop (𝓝 (ψ zstar)) :=
    (hψ.tendsto zstar).comp hzlim
  have hadd := le_limsup_add (u := ξ ∘ σ) (v := fun n ↦ ψ (z (σ n))) hξle hξcob hψle hψge
  have hsupξ : limsup (ξ ∘ σ) atTop ≤ 0 := by
    have hcalc : limsup (ξ ∘ σ) atTop + ψ zstar ≤ ψ zstar :=
      calc limsup (ξ ∘ σ) atTop + ψ zstar
          = limsup (ξ ∘ σ) atTop + liminf (fun n ↦ ψ (z (σ n))) atTop :=
            congrArg (fun t ↦ limsup (ξ ∘ σ) atTop + t) hψlim.liminf_eq.symm
        _ ≤ limsup ((ξ ∘ σ) + fun n ↦ ψ (z (σ n))) atTop := hadd
        _ ≤ ψ zstar := hsum_le
    have hmain : limsup (ξ ∘ σ) atTop + ψ zstar ≤ 0 + ψ zstar := by
      simpa [zero_add] using hcalc
    exact (add_le_add_iff_right (ψ zstar)).mp hmain
  have hξlim : Tendsto (ξ ∘ σ) atTop (𝓝 0) := by
    have hcmp := liminf_le_limsup (f := atTop) (u := ξ ∘ σ) hξle hξge
    exact tendsto_of_liminf_eq_limsup (le_antisymm (hcmp.trans hsupξ) hinfξ)
      (le_antisymm hsupξ (hinfξ.trans hcmp)) hξle hξge
  have hzstar_eq : zstar = x₀ := by
    have hwlim : Tendsto (fun n ↦ w (s (σ n)).1 (z (σ n))) atTop (𝓝 (ψ zstar)) := by
      have hsum' : Tendsto (fun n ↦ (ξ ∘ σ) n + ψ (z (σ n))) atTop (𝓝 (ψ zstar)) := by
        simpa [zero_add] using hξlim.add hψlim
      exact (tendsto_congr' (Eventually.of_forall fun n ↦ by
        simp only [Function.comp_apply]
        rw [add_comm, ← heqz (σ n)])).mp hsum'
    have hhalf_ge : ψ zstar ≤ halfRelaxedLimsup K w zstar := by
      rw [← hwlim.limsup_eq]
      exact hlimsup_w
    exact hstrict zstar hzstar (le_antisymm (hdom0 zstar hzstar) hhalf_ge)
  have hzT : Tendsto (z ∘ σ) atTop (𝓝[K] x₀) := by
    rw [hzstar_eq] at hz_within
    exact hz_within
  refine ⟨fun n ↦ (s (σ n)).1, z ∘ σ, ξ ∘ σ, ?_, hh.comp hσ.tendsto_atTop, hzT, hξlim, ?_, ?_⟩
  · intro n
    exact ⟨(hs (σ n)).1, (hz (σ n)).1, (hPcont (σ n)).1⟩
  · intro n y hyK
    exact hdom (σ n) y hyK
  · intro n
    exact heqz (σ n)

/-- The half-relaxed limsup of a monotone consistent scheme is a viscosity subsolution. -/
private theorem halfRelaxedLimsup_isViscositySubsolution {K : Set E} (hK : IsCompact K)
    {F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    {S : ℝ → E → ℝ → (E → ℝ) → ℝ} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C)
    (hcont : ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (w h) K)
    (hmono : ∀ h > (0 : ℝ), ∀ x ∈ K, ∀ r (v wv : E → ℝ),
      (∀ y ∈ K, v y ≤ wv y) → S h x r wv ≤ S h x r v)
    (hSeq : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ K, S h x (w h x) (w h) = 0)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      Tendsto (fun p : ℝ × E × ℝ ↦
        S p.1 p.2.1 (φ p.2.1 + p.2.2) (fun y ↦ φ y + p.2.2) / p.1)
        ((𝓝[>] (0 : ℝ)) ×ˢ ((𝓝[K] x) ×ˢ (𝓝 0)))
        (𝓝 (F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)))) :
    IsViscositySubsolution K F (halfRelaxedLimsup K w) := by
  refine ⟨halfRelaxedLimsup_upperSemicontinuousOn hbound, ?_⟩
  intro x hx φ hφ hloc
  obtain ⟨ψ, hψc, hψx, hD1, hD2, hle, hstrict⟩ :=
    exists_strictGlobalMax_test hK hx (halfRelaxedLimsup_upperSemicontinuousOn hbound) hφ hloc
  obtain ⟨hseq, z, ξ, hgood, hh, hzT, hξ, hdom, heqz⟩ :=
    exists_touching_sequence hK hx hbound hψc.continuous hle hstrict hψx.symm hcont hSeq
  have hpos : ∀ n, 0 < hseq n := fun n ↦ (hgood n).1
  have hz : ∀ n, z n ∈ K := fun n ↦ (hgood n).2.1
  have hPn : ∀ n, ∀ y ∈ K, S (hseq n) y (w (hseq n) y) (w (hseq n)) = 0 :=
    fun n ↦ (hgood n).2.2
  have hquot : Tendsto (fun n ↦ S (hseq n) (z n) (ψ (z n) + ξ n) (fun y ↦ ψ y + ξ n) /
      hseq n) atTop (𝓝 (F x (ψ x) (fderiv ℝ ψ x) (fderiv ℝ (fderiv ℝ ψ) x))) :=
    (hcons x hx ψ hψc).comp (hh.prodMk (hzT.prodMk hξ))
  have hnonpos : ∀ n, S (hseq n) (z n) (ψ (z n) + ξ n) (fun y ↦ ψ y + ξ n) / hseq n ≤ 0 :=
    fun n ↦ scheme_quotient_nonpos
      (fun r v wv hvw ↦ hmono (hseq n) (hpos n) (z n) (hz n) r v wv hvw) (hpos n) (hdom n)
      (heqz n) (hPn n (z n) (hz n))
  have hF : F x (ψ x) (fderiv ℝ ψ x) (fderiv ℝ (fderiv ℝ ψ) x) ≤ 0 :=
    le_of_tendsto' hquot hnonpos
  rw [hψx, hD1, hD2] at hF
  exact hF

/-- The half-relaxed liminf of a monotone consistent scheme is a viscosity supersolution. -/
private theorem halfRelaxedLiminf_isViscositySupersolution {K : Set E} (hK : IsCompact K)
    {F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    {S : ℝ → E → ℝ → (E → ℝ) → ℝ} {w : ℝ → E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C)
    (hcont : ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (w h) K)
    (hmono : ∀ h > (0 : ℝ), ∀ x ∈ K, ∀ r (v wv : E → ℝ),
      (∀ y ∈ K, v y ≤ wv y) → S h x r wv ≤ S h x r v)
    (hSeq : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ K, S h x (w h x) (w h) = 0)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      Tendsto (fun p : ℝ × E × ℝ ↦
        S p.1 p.2.1 (φ p.2.1 + p.2.2) (fun y ↦ φ y + p.2.2) / p.1)
        ((𝓝[>] (0 : ℝ)) ×ˢ ((𝓝[K] x) ×ˢ (𝓝 0)))
        (𝓝 (F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)))) :
    IsViscositySupersolution K F (halfRelaxedLiminf K w) := by
  have hbound_neg : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |(-w h) y| ≤ C := by
    filter_upwards [hbound] with h hh y hy
    simpa [abs_neg] using hh y hy
  have hcont_neg : ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (-w h) K := by
    filter_upwards [hcont] with h hh
    exact hh.neg
  refine ⟨halfRelaxedLiminf_lowerSemicontinuousOn hbound, ?_⟩
  intro x hx φ hφ hmin
  let vNeg : E → ℝ := halfRelaxedLimsup K fun h ↦ -w h
  have hmax : IsLocalMaxOn (fun y ↦ vNeg y - -φ y) K x := by
    refine hmin.neg.congr ?_ hx
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with y hy
    calc -(halfRelaxedLiminf K w y - φ y)
        = -(halfRelaxedLiminf K w y + -φ y) := by rw [sub_eq_add_neg]
      _ = -halfRelaxedLiminf K w y + φ y := by rw [neg_add, neg_neg]
      _ = -halfRelaxedLiminf K w y - -φ y := by rw [sub_eq_add_neg, neg_neg]
      _ = vNeg y - -φ y := by rw [← halfRelaxedLimsup_neg hy hbound]
  obtain ⟨ψ, hψc, hψx, hD1, hD2, hle, hstrict⟩ :=
    exists_strictGlobalMax_test hK hx (halfRelaxedLimsup_upperSemicontinuousOn hbound_neg)
      hφ.neg hmax
  obtain ⟨hseq, z, ξ, hgood, hh, hzT, hξ, hdom, heqz⟩ :=
    exists_touching_sequence hK hx hbound_neg hψc.continuous hle hstrict hψx.symm hcont_neg hSeq
  have hpos : ∀ n, 0 < hseq n := fun n ↦ (hgood n).1
  have hz : ∀ n, z n ∈ K := fun n ↦ (hgood n).2.1
  have hPn : ∀ n, ∀ y ∈ K, S (hseq n) y (w (hseq n) y) (w (hseq n)) = 0 :=
    fun n ↦ (hgood n).2.2
  have hη : Tendsto (fun n ↦ -ξ n) atTop (𝓝 0) := by simpa [neg_zero] using hξ.neg
  let ρ : E → ℝ := fun y ↦ -ψ y
  have hρc : ContDiff ℝ ∞ ρ := hψc.neg
  have hdomρ : ∀ n, ∀ y ∈ K, ρ y + -ξ n ≤ w (hseq n) y := by
    intro n y hy
    have h2 : -(ψ y + ξ n) ≤ w (hseq n) y := by simpa [neg_neg] using neg_le_neg (hdom n y hy)
    rw [neg_add] at h2
    exact h2
  have heqρ : ∀ n, w (hseq n) (z n) = ρ (z n) + -ξ n := by
    intro n
    have h2 : w (hseq n) (z n) = -(ψ (z n) + ξ n) := by
      simpa [neg_neg] using congrArg Neg.neg (heqz n)
    rw [neg_add] at h2
    exact h2
  have hnonneg : ∀ n, 0 ≤ S (hseq n) (z n) (ρ (z n) + -ξ n) (fun y ↦ ρ y + -ξ n) /
      hseq n := fun n ↦ scheme_quotient_nonneg
    (fun r v wv hvw ↦ hmono (hseq n) (hpos n) (z n) (hz n) r v wv hvw) (hpos n) (hdomρ n)
    (heqρ n) (hPn n (z n) (hz n))
  have hquot : Tendsto (fun n ↦ S (hseq n) (z n) (ρ (z n) + -ξ n) (fun y ↦ ρ y + -ξ n) /
      hseq n) atTop (𝓝 (F x (ρ x) (fderiv ℝ ρ x) (fderiv ℝ (fderiv ℝ ρ) x))) :=
    (hcons x hx ρ hρc).comp (hh.prodMk (hzT.prodMk hη))
  have hF : 0 ≤ F x (ρ x) (fderiv ℝ ρ x) (fderiv ℝ (fderiv ℝ ρ) x) :=
    ge_of_tendsto' hquot hnonneg
  have hρx : ρ x = halfRelaxedLiminf K w x := by
    rw [halfRelaxedLimsup_neg hx hbound] at hψx
    unfold ρ
    rw [hψx, neg_neg]
  have hρD1 : fderiv ℝ ρ x = fderiv ℝ φ x := by
    rw [fderiv_fun_neg, hD1, fderiv_fun_neg, neg_neg]
  have hρD2 : fderiv ℝ (fderiv ℝ ρ) x = fderiv ℝ (fderiv ℝ φ) x := by
    rw [fderiv_fderiv_neg, hD2, fderiv_fderiv_neg, neg_neg]
  rw [hρx, hρD1, hρD2] at hF
  exact hF

/-- On a compact set, equibounded families with equal continuous half-relaxed limits converge
uniformly. -/
private theorem tendstoUniformlyOn_of_halfRelaxed_limits {K : Set E} (hK : IsCompact K)
    {w : ℝ → E → ℝ} {v : E → ℝ} {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |w h y| ≤ C) (hv : ContinuousOn v K)
    (hsup : ∀ x ∈ K, halfRelaxedLimsup K w x = v x)
    (hinf : ∀ x ∈ K, halfRelaxedLiminf K w x = v x) :
    TendstoUniformlyOn w v (𝓝[>] (0 : ℝ)) K := by
  rw [tendstoUniformlyOn_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hpack : ∀ x : {x // x ∈ K}, ∃ p : ℝ × Set ℝ, 0 < p.1 ∧ p.2 ∈ 𝓝[>] (0 : ℝ) ∧
      ∀ h ∈ p.2, ∀ y ∈ K, dist y (x : E) < p.1 → dist (v y) (w h y) < ε := by
    rintro ⟨x, hx⟩
    obtain ⟨δv, hδv, hvclose⟩ := (continuousWithinAt_iff.mp (hv x hx)) (ε / 2) hε2
    have hup : halfRelaxedLimsup K w x < v x + ε / 2 := by
      rw [hsup x hx]
      exact lt_add_of_pos_right _ hε2
    have hlow : v x - ε / 2 < halfRelaxedLiminf K w x := by
      rw [hinf x hx]
      exact sub_lt_self _ hε2
    have hboth := (eventually_lt_of_limsup_lt hup (halfRelaxed_isBoundedUnder_le hbound)).and
      (eventually_lt_of_lt_liminf hlow (halfRelaxed_isBoundedUnder_ge hbound))
    rw [eventually_prod_iff] at hboth
    obtain ⟨pa, hpa, pb, hpb, hall⟩ := hboth
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff_ball] at hpb
    obtain ⟨δw, hδw, hball⟩ := hpb
    refine ⟨(min δv δw, {h | pa h}), lt_min hδv hδw, hpa, ?_⟩
    intro h hh y hy hydist
    have hw := hall hh (hball y (mem_ball.mpr
      (lt_of_lt_of_le hydist (min_le_right δv δw))) hy)
    have hvy := hvclose hy (lt_of_lt_of_le hydist (min_le_left _ _))
    have hwdist : dist (v x) (w h y) < ε / 2 := by
      rw [Real.dist_eq, abs_sub_comm, abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, add_comm, ← sub_eq_add_neg]
        exact hw.2
      · rw [sub_lt_iff_lt_add, add_comm]
        exact hw.1
    calc dist (v y) (w h y) ≤ dist (v y) (v x) + dist (v x) (w h y) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hvy hwdist
      _ = ε := add_halves ε
  let δ : {x // x ∈ K} → ℝ := fun x ↦ (Classical.choose (hpack x)).1
  let H : {x // x ∈ K} → Set ℝ := fun x ↦ (Classical.choose (hpack x)).2
  have hspec : ∀ x, 0 < δ x ∧ H x ∈ 𝓝[>] (0 : ℝ) ∧ ∀ h ∈ H x, ∀ y ∈ K,
      dist y (x : E) < δ x → dist (v y) (w h y) < ε :=
    fun x ↦ Classical.choose_spec (hpack x)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ ball x (δ ⟨x, hx⟩))
    (fun x hx ↦ ball_mem_nhds x (hspec ⟨x, hx⟩).1)
  have hmem : (⋂ x ∈ t, H x) ∈ 𝓝[>] (0 : ℝ) :=
    (biInter_finset_mem t).2 fun x _ ↦ (hspec x).2.1
  filter_upwards [hmem] with h hh y hy
  obtain ⟨x, hxt, hyball⟩ := mem_iUnion₂.mp (ht hy)
  exact (hspec x).2.2 h ((mem_iInter₂.mp hh) x hxt) y hy (mem_ball.mp hyball)

/-- A viscosity supersolution is unchanged when its values on `K` are rewritten. -/
private theorem isViscositySupersolution_of_eqOn {K : Set E}
    {F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ} {v w : E → ℝ}
    (heq : ∀ x ∈ K, v x = w x) (hw : IsViscositySupersolution K F w) :
    IsViscositySupersolution K F v := by
  refine ⟨?_, ?_⟩
  · rw [lowerSemicontinuousOn_iff]
    intro x hx
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hw.1 x hx) hx
      (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (heq y hy).symm)
  · intro x hx φ hφ hmin
    have hminw : IsLocalMinOn (fun y ↦ w y - φ y) K x := by
      refine hmin.congr ?_ hx
      filter_upwards [eventuallyEq_nhdsWithin_of_eqOn heq] with y hy
      exact congrArg (fun t ↦ t - φ y) hy
    have hF := hw.2 x hx φ hφ hminw
    rw [← heq x hx] at hF
    exact hF

end HalfRelaxed

/-- **Gap 16.15.** Barles–Souganidis: for a continuous, degenerate elliptic equation
`F(x, u, Du, D²u) = 0` on a compact set `K` of a finite-dimensional inner product space, with
comparison between bounded viscosity sub- and supersolutions, a monotone scheme with bounded
continuous solutions `u h` and consistency at moving points `S(h, y, φ y + ξ, φ + ξ) / h →
F(x, φ x, Dφ x, D²φ x)` converges uniformly on `K` to a continuous viscosity solution. -/
theorem exists_uniformLimit_of_monotoneScheme {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsCompact K)
    (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (hFc : ContinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) (K ×ˢ univ))
    (hFe : IsDegenerateElliptic F)
    (S : ℝ → E → ℝ → (E → ℝ) → ℝ) (u : ℝ → E → ℝ)
    (hcomp : ∀ v w : E → ℝ, (∃ C, ∀ x ∈ K, |v x| ≤ C ∧ |w x| ≤ C) →
      IsViscositySubsolution K F v → IsViscositySupersolution K F w → ∀ x ∈ K, v x ≤ w x)
    (hmono : ∀ h > (0 : ℝ), ∀ x ∈ K, ∀ r v w, (∀ y ∈ K, v y ≤ w y) →
      S h x r w ≤ S h x r v)
    (hsolve : ∃ C, ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (u h) K ∧
      ∀ x ∈ K, |u h x| ≤ C ∧ S h x (u h x) (u h) = 0)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      Tendsto (fun p : ℝ × E × ℝ ↦
        S p.1 p.2.1 (φ p.2.1 + p.2.2) (fun y ↦ φ y + p.2.2) / p.1)
        ((𝓝[>] (0 : ℝ)) ×ˢ ((𝓝[K] x) ×ˢ (𝓝 0)))
        (𝓝 (F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)))) :
    ∃ v : E → ℝ, ContinuousOn v K ∧ IsViscositySubsolution K F v ∧
      IsViscositySupersolution K F v ∧ TendstoUniformlyOn u v (𝓝[>] (0 : ℝ)) K := by
  obtain ⟨C, hC⟩ := hsolve
  have hcont : ∀ᶠ h in 𝓝[>] (0 : ℝ), ContinuousOn (u h) K := by
    filter_upwards [hC] with h hh
    exact hh.1
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |u h x| ≤ C := by
    filter_upwards [hC] with h hh x hx
    exact (hh.2 x hx).1
  have hSeq : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ K, S h x (u h x) (u h) = 0 := by
    filter_upwards [hC] with h hh x hx
    exact (hh.2 x hx).2
  have hsub := halfRelaxedLimsup_isViscositySubsolution hK hbound hcont hmono hSeq hcons
  have hsuper := halfRelaxedLiminf_isViscositySupersolution hK hbound hcont hmono hSeq hcons
  have habs_sup : ∀ x ∈ K, |halfRelaxedLimsup K u x| ≤ C := by
    intro x hx
    refine abs_le.mpr ⟨?_, halfRelaxedLimsup_le hx hbound⟩
    exact (halfRelaxedLiminf_ge hx hbound).trans (halfRelaxed_liminf_le_limsup hx hbound)
  have habs_inf : ∀ x ∈ K, |halfRelaxedLiminf K u x| ≤ C := by
    intro x hx
    refine abs_le.mpr ⟨halfRelaxedLiminf_ge hx hbound, ?_⟩
    exact (halfRelaxed_liminf_le_limsup hx hbound).trans (halfRelaxedLimsup_le hx hbound)
  have hcompare : ∀ x ∈ K, halfRelaxedLimsup K u x ≤ halfRelaxedLiminf K u x :=
    hcomp _ _ ⟨C, fun x hx ↦ ⟨habs_sup x hx, habs_inf x hx⟩⟩ hsub hsuper
  have heq : ∀ x ∈ K, halfRelaxedLimsup K u x = halfRelaxedLiminf K u x := by
    intro x hx
    exact le_antisymm (hcompare x hx) (halfRelaxed_liminf_le_limsup hx hbound)
  have hv : ContinuousOn (halfRelaxedLimsup K u) K := by
    rw [continuousOn_iff_lower_upperSemicontinuousOn]
    refine ⟨?_, hsub.1⟩
    rw [lowerSemicontinuousOn_iff]
    intro x hx
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hsuper.1 x hx) hx
      (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (heq y hy).symm)
  refine ⟨halfRelaxedLimsup K u, hv, hsub, isViscositySupersolution_of_eqOn heq hsuper,
    tendstoUniformlyOn_of_halfRelaxed_limits hK hbound hv (fun _ _ ↦ rfl)
      fun x hx ↦ (heq x hx).symm⟩

end NASC
