/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Parabolic Galerkin methods

Ritz projection errors, the theta method and smoothing estimates.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory Polynomial
open scoped Topology Interval Matrix

section Parabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `g` is nonnegative and `⟪θ', θ⟫ ≤ g ‖θ‖` on `[0, T]`, then
`‖θ T‖ ≤ ‖θ 0‖ + ∫₀ᵀ g`. -/
theorem norm_le_add_integral_of_inner_le {T : ℝ} (hT : 0 ≤ T) (θ θ' : ℝ → H) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 T)) (hg₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ g t)
    (hθ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt θ (θ' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc (0 : ℝ) T, inner ℝ (θ' t) (θ t) ≤ g t * ‖θ t‖) :
    ‖θ T‖ ≤ ‖θ 0‖ + ∫ t in (0 : ℝ)..T, g t := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let N (t : ℝ) := √(‖θ t‖ ^ 2 + ε ^ 2)
  have hn (t : ℝ) : ‖θ t‖ ≤ N t := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)) :
        √(‖θ t‖ ^ 2) ≤ N t)
  have hN (t : ℝ) : 0 < N t :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  let G (t : ℝ) := ∫ u in (0 : ℝ)..t, g u
  have hint : IntervalIntegrable g volume 0 T :=
    hg.intervalIntegrable_of_Icc hT.le
  have hGc : ContinuousOn G (Icc 0 T) :=
    uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hθc : ContinuousOn θ (Icc 0 T) := fun t ht ↦ (hθ t ht).continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn ((hθc.norm.pow 2).add continuousOn_const)
  let D (t : ℝ) := 2 * inner ℝ (θ' t) (θ t) / (2 * N t) - g t
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (N - G) (D t) t := by
    have hmem := Icc_mem_nhds ht.1 ht.2
    have hI := Ioo_subset_Icc_self ht
    have hn' := ((hθ t hI).hasDerivAt hmem).norm_sq.add_const (ε ^ 2)
    have hn'' := hn'.sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)))
    have hg' := intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      ((hg t hI).continuousAt hmem)
    dsimp only [D]
    rw [real_inner_comm (θ t) (θ' t)]
    exact hn''.sub hg'
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope _ D hT (hNc.sub hGc) hdiff
  have hgN := mul_le_mul_of_nonneg_left (hn t) (hg₀ t (Ioo_subset_Icc_self ht))
  have hDt : D t ≤ 0 := sub_nonpos.mpr <| (div_le_iff₀ (by positivity)).2 (by
    linarith only [hle t (Ioo_subset_Icc_self ht), hgN])
  have hcomp : N T - G T ≤ N 0 - G 0 := by
    rw [hslope, sub_zero, Pi.sub_apply, Pi.sub_apply] at hDt
    exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ hT).mp hDt)
  have hN₀ : N 0 ≤ ‖θ 0‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [mul_nonneg (norm_nonneg (θ 0)) hε.le]
  have hG₀ : G 0 = 0 := intervalIntegral.integral_same
  linarith only [hn T, hcomp, hN₀, hG₀]

/-- The energy estimate for `θ' = f - A θ` with a positive operator `A`. -/
theorem norm_le_add_integral_norm_of_hasDerivWithinAt (A : H →L[ℝ] H)
    (hpos : ∀ v, 0 ≤ inner ℝ (A v) v) {T : ℝ} (hT : 0 ≤ T) (θ f : ℝ → H)
    (hf : ContinuousOn f (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt θ (f t - A (θ t)) (Icc 0 T) t) :
    ‖θ T‖ ≤ ‖θ 0‖ + ∫ t in (0 : ℝ)..T, ‖f t‖ :=
  norm_le_add_integral_of_inner_le hT θ _ _ hf.norm (fun _ _ ↦ norm_nonneg _) heq fun t _ ↦ by
    rw [inner_sub_left]
    linarith only [hpos (θ t), real_inner_le_norm (f t) (θ t)]

/-- **Gap 19.2.** Semidiscrete Galerkin error from the Ritz defect `ρ = Ru - u`, its time
derivative, and the initial data error. Here `u` solves `u' + A u = F`, the Galerkin solution
`uh` takes values in the trial space `X` and satisfies the equation tested on `X`, and `Ru` is
the Ritz projection of `u`, defined by `⟪A (Ru - u), v⟫ = 0` for `v ∈ X`. In applications
`u'` is the time derivative of `u`; the proof uses only the equation `u' + A u = F`. -/
theorem ritz_parabolic_error_le (A : H →L[ℝ] H) (hpos : ∀ v, 0 ≤ inner ℝ (A v) v)
    (X : Submodule ℝ H) {T : ℝ} (hT : 0 ≤ T) (u u' uh uh' Ru Ru' F : ℝ → H)
    (huh : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt uh (uh' t) (Icc 0 T) t)
    (hRu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Ru (Ru' t) (Icc 0 T) t)
    (hρ : ContinuousOn (fun t ↦ Ru' t - u' t) (Icc 0 T))
    (hsol : ∀ t ∈ Icc (0 : ℝ) T, u' t + A (u t) = F t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) T, uh t ∈ X ∧ Ru t ∈ X)
    (hgal : ∀ t ∈ Icc (0 : ℝ) T, ∀ v ∈ X, inner ℝ (uh' t + A (uh t)) v = inner ℝ (F t) v)
    (hritz : ∀ t ∈ Icc (0 : ℝ) T, ∀ v ∈ X, inner ℝ (A (Ru t - u t)) v = 0) :
    ‖uh T - u T‖ ≤ ‖uh 0 - u 0‖ + ‖Ru 0 - u 0‖ + ‖Ru T - u T‖ +
      ∫ t in (0 : ℝ)..T, ‖Ru' t - u' t‖ := by
  have hθ := norm_le_add_integral_of_inner_le hT (fun t ↦ uh t - Ru t)
    (fun t ↦ uh' t - Ru' t) _ hρ.norm (fun _ _ ↦ norm_nonneg _)
    (fun t ht ↦ HasDerivWithinAt.sub (huh t ht) (hRu t ht))
    fun t ht ↦ by
      have hv : uh t - Ru t ∈ X := X.sub_mem (hmem t ht).1 (hmem t ht).2
      have hg := hgal t ht _ hv
      have hr := hritz t ht _ hv
      have hs : F t = u' t + A (u t) := (hsol t ht).symm
      have hA := hpos (uh t - Ru t)
      have hcs := real_inner_le_norm (u' t - Ru' t) (uh t - Ru t)
      rw [norm_sub_rev] at hcs
      simp only [hs, inner_add_left, inner_sub_left, map_sub] at hg hr hA hcs ⊢
      linarith only [hg, hr, hA, hcs]
  have h0 : ‖uh 0 - Ru 0‖ ≤ ‖uh 0 - u 0‖ + ‖Ru 0 - u 0‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (uh 0 - u 0) (Ru 0 - u 0)
  have hT' : ‖uh T - u T‖ ≤ ‖uh T - Ru T‖ + ‖Ru T - u T‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (uh T - Ru T) (Ru T - u T)
  linarith only [hθ, h0, hT']

/-- For a positive quadratic form, the residual of a theta step with
`1/2 ≤ θ ≤ 1` bounds the increase of the Hilbert norm in that step. -/
theorem norm_sub_norm_le_theta_residual (A : H →L[ℝ] H)
    (hpos : ∀ z, 0 ≤ inner ℝ (A z) z) {τ θ : ℝ} (hτ : 0 ≤ τ)
    (hθ : θ ∈ Icc (1 / 2 : ℝ) 1) (x y : H) :
    ‖x‖ - ‖y‖ ≤ ‖x - y + τ • A (θ • x + (1 - θ) • y)‖ := by
  by_cases hxy : ‖x‖ ≤ ‖y‖
  · exact (sub_nonpos.mpr hxy).trans (norm_nonneg _)
  let w := θ • x + (1 - θ) • y
  let r := x - y + τ • A w
  let c := θ * ‖x‖ + (1 - θ) * ‖y‖
  have hθ₀ : 0 < θ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hθ.1
  have hc : 0 < c := add_pos_of_pos_of_nonneg
    (mul_pos hθ₀ ((norm_nonneg y).trans_lt (lt_of_not_ge hxy)))
    (mul_nonneg (sub_nonneg.mpr hθ.2) (norm_nonneg _))
  have hw : ‖w‖ ≤ c := by
    calc
      _ ≤ ‖θ • x‖ + ‖(1 - θ) • y‖ := norm_add_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hθ₀,
        abs_of_nonneg (sub_nonneg.mpr hθ.2), c]
  have hcross := mul_le_mul_of_nonneg_left (real_inner_le_norm x y)
    (by linarith only [hθ.1] : 0 ≤ 2 * θ - 1)
  have hl : (‖x‖ - ‖y‖) * c ≤ inner ℝ (x - y) w := by
    dsimp only [c, w]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    nlinarith only [hcross]
  have hle : inner ℝ (x - y) w ≤ inner ℝ r w := by
    dsimp only [r]
    rw [inner_add_left, real_inner_smul_left]
    exact le_add_of_nonneg_right (mul_nonneg hτ (hpos w))
  exact le_of_mul_le_mul_right (hl.trans (hle.trans ((real_inner_le_norm r w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg r))))) hc

/-- **Gap 19.3.** The theta method with `θ ∈ [1/2, 1]` (backward Euler at `θ = 1`,
Crank--Nicolson at `θ = 1/2`) accumulates at most the summed local defect when the stiffness
operator is positive. The hypotheses force `0 ≤ δ`. -/
theorem parabolic_timeStepping_error_le [CompleteSpace H]
    (A : H →L[ℝ] H) (hpos : ∀ v, 0 ≤ inner ℝ (A v) v)
    {τ θ δ : ℝ} (hτ : 0 ≤ τ) (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (u U g : ℕ → H)
    (hU : ∀ n, U (n + 1) - U n + τ • A (θ • U (n + 1) + (1 - θ) • U n) = τ • g n)
    (hu : ∀ n, ‖u (n + 1) - u n + τ • A (θ • u (n + 1) + (1 - θ) • u n) - τ • g n‖ ≤ δ)
    (n : ℕ) :
    ‖U n - u n‖ ≤ ‖U 0 - u 0‖ + n * δ := by
  let e (n : ℕ) := U n - u n
  have hstep (k : ℕ) : ‖e (k + 1)‖ - ‖e k‖ ≤ δ := by
    refine (norm_sub_norm_le_theta_residual A hpos hτ hθ (e (k + 1)) (e k)).trans ?_
    have he :
        e (k + 1) - e k + τ • A (θ • e (k + 1) + (1 - θ) • e k) =
          -(u (k + 1) - u k + τ • A (θ • u (k + 1) + (1 - θ) • u k) - τ • g k) := by
      rw [← hU k]
      simp only [e, map_add, map_sub, smul_add, smul_sub]
      abel
    rw [he, norm_neg]
    exact hu k
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have hs := hstep n
    dsimp only [e] at hs
    linarith only [ih, hs]

end Parabolic

/-- **Gap 19.4.** For positive heat semigroups on finite-dimensional inner-product spaces,
the inverse operator error gives a positive-time smoothing bound, even for arbitrary pivot
data. The constant is uniform over all spaces, operators and isometric embeddings. -/
theorem exists_parabolic_smoothing_constant :
    ∃ C ≥ (0 : ℝ), ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (A : E ≃L[ℝ] E) (Ah : F ≃L[ℝ] F) (J : F →ₗᵢ[ℝ] E),
      (A : E →L[ℝ] E).IsPositive → (Ah : F →L[ℝ] F).IsPositive →
      ∀ t > (0 : ℝ),
        ‖J.toContinuousLinearMap ∘L NormedSpace.exp ((-t) • (Ah : F →L[ℝ] F)) ∘L
            J.toContinuousLinearMap.adjoint - NormedSpace.exp ((-t) • (A : E →L[ℝ] E))‖ ≤
          C / t * ‖(A.symm : E →L[ℝ] E) -
            J.toContinuousLinearMap ∘L (Ah.symm : F →L[ℝ] F) ∘L
              J.toContinuousLinearMap.adjoint‖ := by
  sorry

end NASC
