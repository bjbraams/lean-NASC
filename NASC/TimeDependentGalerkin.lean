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
# Parabolic and spectral Galerkin methods

Energy estimates and Ritz projection defects, time discretization, smoothing for nonsmooth
initial data, discontinuous Galerkin time stepping, and Fourier and polynomial projection.
Abstract parabolic problems are written in a pivot Hilbert space `H` with a bounded positive
operator `A`, so that `⟪A v, w⟫` is the energy form.

The polynomial Dirichlet solve uses Mathlib's finite-dimensional equivalence between a
nondegenerate bilinear form and the dual space.

## Main definitions

* `NASC.IsDGHeatStep`: one discontinuous-Galerkin step for the scalar test equation.
* `NASC.legendre`: the Legendre polynomial on `[-1, 1]`, from Mathlib's
  `Polynomial.shiftedLegendre`.

## Main results

* `NASC.norm_le_add_integral_of_inner_le`: the energy estimate behind the parabolic bounds,
  and `NASC.norm_le_add_integral_norm_of_hasDerivWithinAt` its form for `θ' = f - A θ`.
* `NASC.ritz_parabolic_error_le`: the semidiscrete error bound from the Ritz defect.
* `NASC.parabolic_timeStepping_error_le`: stability of the theta method for `θ ∈ [1/2, 1]`.
* `NASC.exists_parabolic_smoothing_constant`: the nonsmooth-data smoothing estimate.
* `NASC.exists_dgHeatStep_error_le_pow`: superconvergence of the dG step.
* `NASC.fourier_tail_sobolev_sq_le`: the Fourier projection tail estimate.
* `NASC.existsUnique_legendreGalerkin`, `NASC.exists_legendreGalerkin_sobolev_error_bound`:
  the Legendre--Galerkin method.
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

/-- One discontinuous-Galerkin time step of degree less than $q$ for the scalar
test equation, scaled to the unit interval. The initial right limit can jump. -/
def IsDGHeatStep (q : ℕ) (z : ℝ) (U : ℝ[X]) : Prop :=
  U.natDegree < q ∧
    ∀ p : ℝ[X], p.natDegree < q →
      (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
        (U.eval 0 - 1) * p.eval 0 = 0

/-- The defining conditions of `NASC.IsDGHeatStep`. -/
theorem isDGHeatStep_iff {q : ℕ} {z : ℝ} {U : ℝ[X]} :
    IsDGHeatStep q z U ↔ U.natDegree < q ∧
      ∀ p : ℝ[X], p.natDegree < q →
        (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
          (U.eval 0 - 1) * p.eval 0 = 0 :=
  Iff.rfl

/-- `∫₀ᵇ sⁿ`, by differentiating `s ↦ sⁿ⁺¹ / (n + 1)`. -/
theorem integral_pow_from_zero (n : ℕ) (b : ℝ) :
    ∫ s in (0 : ℝ)..b, s ^ n = b ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hnz : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun s ↦ s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := by
    intro x _
    have hpow := hasDerivAt_pow (n + 1) x
    rw [Nat.add_sub_cancel] at hpow
    exact (hpow.div_const ((n + 1 : ℕ) : ℝ)).congr_deriv
      (mul_div_cancel_left₀ (x ^ n) hnz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.pow n).intervalIntegrable (0 : ℝ) b)]
  simp only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
/-- The upwind discontinuous-Galerkin form of one scalar heat step on `[0, 1]`. -/
def dgHeatForm (z : ℝ) (U p : ℝ[X]) : ℝ :=
  (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
    U.eval 0 * p.eval 0
/-- The discontinuous-Galerkin integrand is interval-integrable. -/
theorem dgHeat_intervalIntegrable (z : ℝ) (U p : ℝ[X]) :
    IntervalIntegrable
      (fun t ↦ (U.derivative.eval t + z * U.eval t) * p.eval t) volume 0 1 :=
  ((U.derivative.continuous.add (continuous_const.mul U.continuous)).mul
    p.continuous).intervalIntegrable 0 1
/-- `IsDGHeatStep` is degree less than `q` together with `dgHeatForm z U p = p(0)`. -/
theorem dgHeatForm_eq_of_isDGHeatStep {q : ℕ} {z : ℝ} {U p : ℝ[X]}
    (hU : IsDGHeatStep q z U) (hp : p.natDegree < q) : dgHeatForm z U p = p.eval 0 := by
  have h := hU.2 p hp
  unfold dgHeatForm
  have hsub : (U.eval 0 - 1) * p.eval 0 = U.eval 0 * p.eval 0 - p.eval 0 := by ring
  rw [hsub] at h
  linarith
/-- A polynomial of degree less than `q` with the right form values is a dG step. -/
theorem isDGHeatStep_of_dgHeatForm {q : ℕ} {z : ℝ} {U : ℝ[X]} (hU : U.natDegree < q)
    (hform : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z U p = p.eval 0) :
    IsDGHeatStep q z U := by
  refine ⟨hU, fun p hp ↦ ?_⟩
  have h := hform p hp
  unfold dgHeatForm at h
  have hsub : (U.eval 0 - 1) * p.eval 0 = U.eval 0 * p.eval 0 - p.eval 0 := by ring
  rw [hsub]
  linarith
/-- The discontinuous-Galerkin form is additive in the trial polynomial. -/
theorem dgHeatForm_add_left (z : ℝ) (U V p : ℝ[X]) :
    dgHeatForm z (U + V) p = dgHeatForm z U p + dgHeatForm z V p := by
  unfold dgHeatForm
  have hpt : ∀ t : ℝ,
      ((U + V).derivative.eval t + z * (U + V).eval t) * p.eval t =
        (U.derivative.eval t + z * U.eval t) * p.eval t +
          (V.derivative.eval t + z * V.eval t) * p.eval t := by
    intro t
    rw [derivative_add, eval_add, eval_add]
    ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add (dgHeat_intervalIntegrable z U p)
      (dgHeat_intervalIntegrable z V p), eval_add]
  ring
/-- The discontinuous-Galerkin form is homogeneous in the trial polynomial. -/
theorem dgHeatForm_C_mul_left (z c : ℝ) (U p : ℝ[X]) :
    dgHeatForm z (C c * U) p = c * dgHeatForm z U p := by
  unfold dgHeatForm
  have hpt : ∀ t : ℝ,
      ((C c * U).derivative.eval t + z * (C c * U).eval t) * p.eval t =
        c * ((U.derivative.eval t + z * U.eval t) * p.eval t) := by
    intro t
    rw [derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C]
    ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_const_mul,
    eval_mul, eval_C]
  ring
/-- The discontinuous-Galerkin form passes inside a finite trial sum. -/
theorem dgHeatForm_sum_left {ι : Type*} [DecidableEq ι] (z : ℝ) (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ[X]) (p : ℝ[X]) :
    dgHeatForm z (∑ i ∈ s, C (c i) * f i) p = ∑ i ∈ s, c i * dgHeatForm z (f i) p := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, dgHeatForm, derivative_zero, eval_zero, zero_mul, mul_zero,
        add_zero, intervalIntegral.integral_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dgHeatForm_add_left,
        dgHeatForm_C_mul_left, ih]
/-- The discontinuous-Galerkin form is additive in the test polynomial. -/
theorem dgHeatForm_add_right (z : ℝ) (U p q : ℝ[X]) :
    dgHeatForm z U (p + q) = dgHeatForm z U p + dgHeatForm z U q := by
  unfold dgHeatForm
  have hpt : ∀ t : ℝ,
      (U.derivative.eval t + z * U.eval t) * (p + q).eval t =
        (U.derivative.eval t + z * U.eval t) * p.eval t +
          (U.derivative.eval t + z * U.eval t) * q.eval t := by
    intro t
    rw [eval_add, mul_add]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add (dgHeat_intervalIntegrable z U p)
      (dgHeat_intervalIntegrable z U q), eval_add]
  ring
/-- The discontinuous-Galerkin form is homogeneous in the test polynomial. -/
theorem dgHeatForm_C_mul_right (z c : ℝ) (U p : ℝ[X]) :
    dgHeatForm z U (C c * p) = c * dgHeatForm z U p := by
  unfold dgHeatForm
  have hpt : ∀ t : ℝ,
      (U.derivative.eval t + z * U.eval t) * (C c * p).eval t =
        c * ((U.derivative.eval t + z * U.eval t) * p.eval t) := by
    intro t
    rw [eval_mul, eval_C]
    ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_const_mul,
    eval_mul, eval_C]
  ring
/-- The discontinuous-Galerkin form passes inside a finite test sum. -/
theorem dgHeatForm_sum_right {ι : Type*} [DecidableEq ι] (z : ℝ) (U : ℝ[X]) (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ[X]) :
    dgHeatForm z U (∑ i ∈ s, C (c i) * f i) = ∑ i ∈ s, c i * dgHeatForm z U (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, dgHeatForm, eval_zero, mul_zero, add_zero,
        intervalIntegral.integral_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dgHeatForm_add_right,
        dgHeatForm_C_mul_right, ih]
/-- The discontinuous-Galerkin form is additive under subtraction of trials. -/
theorem dgHeatForm_sub_left (z : ℝ) (U V p : ℝ[X]) :
    dgHeatForm z (U - V) p = dgHeatForm z U p - dgHeatForm z V p := by
  have hneg : -V = C (-1 : ℝ) * V := by
    rw [← neg_one_smul (R := ℝ) V, ← C_mul']
  rw [sub_eq_add_neg, hneg, dgHeatForm_add_left, dgHeatForm_C_mul_left]
  ring
/-- Integrating `p p'` on `[0, 1]` recovers half the difference of the squared endpoints. -/
theorem integral_eval_mul_derivative (p : ℝ[X]) :
    ∫ t in (0 : ℝ)..1, p.eval t * p.derivative.eval t =
      (p.eval 1 ^ 2 - p.eval 0 ^ 2) / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt ((fun y : ℝ ↦ y ^ 2) ∘ p.eval)
        (2 * (p.eval x * p.derivative.eval x)) x := by
    intro x _
    simpa [pow_one, mul_assoc] using
      (hasDerivAt_pow 2 (p.eval x)).comp x (p.hasDerivAt x)
  have hint : IntervalIntegrable
      (fun t ↦ 2 * (p.eval t * p.derivative.eval t)) volume 0 1 :=
    (continuous_const.mul (p.continuous.mul p.derivative.continuous)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hhalf : ∫ t in (0 : ℝ)..1, p.eval t * p.derivative.eval t =
      (1 / 2) * ∫ t in (0 : ℝ)..1, 2 * (p.eval t * p.derivative.eval t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    ring
  rw [hhalf, hftc, Function.comp_apply, Function.comp_apply]
  ring
/-- On the diagonal, the discontinuous-Galerkin form is the upwind energy. -/
theorem dgHeatForm_self (z : ℝ) (W : ℝ[X]) :
    dgHeatForm z W W = (W.eval 1 ^ 2 + W.eval 0 ^ 2) / 2 +
      z * ∫ t in (0 : ℝ)..1, W.eval t ^ 2 := by
  unfold dgHeatForm
  have hpt : ∀ t : ℝ, (W.derivative.eval t + z * W.eval t) * W.eval t =
      W.eval t * W.derivative.eval t + z * W.eval t ^ 2 := by
    intro t
    ring
  have h1 : IntervalIntegrable (fun t ↦ W.eval t * W.derivative.eval t) volume 0 1 :=
    (W.continuous.mul W.derivative.continuous).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t ↦ z * W.eval t ^ 2) volume 0 1 :=
    (continuous_const.mul (W.continuous.pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_add h1 h2,
    integral_eval_mul_derivative, intervalIntegral.integral_const_mul]
  ring
/-- For `z ≥ 0`, the only polynomial of degree less than `q` in the kernel is zero. -/
theorem eq_zero_of_dgHeatForm_eq_zero {q : ℕ} (_hq : 0 < q) {z : ℝ} (hz : 0 ≤ z) {W : ℝ[X]}
    (hW : W.natDegree < q) (hform : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z W p = 0) :
    W = 0 := by
  have hself : dgHeatForm z W W = 0 := hform W hW
  rw [dgHeatForm_self] at hself
  have ha : 0 ≤ W.eval 1 ^ 2 + W.eval 0 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ ∫ t in (0 : ℝ)..1, W.eval t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hsplit :=
    (add_eq_zero_iff_of_nonneg (div_nonneg ha (by norm_num)) (mul_nonneg hz hb)).mp hself
  have hsum : W.eval 1 ^ 2 + W.eval 0 ^ 2 = 0 :=
    (div_eq_zero_iff.mp hsplit.1).resolve_right two_ne_zero
  have hends := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
  have h0 : W.eval 0 = 0 := sq_eq_zero_iff.mp hends.2
  have h1 : W.eval 1 = 0 := sq_eq_zero_iff.mp hends.1
  have hder : W.derivative.natDegree < q :=
    ((natDegree_derivative_le W).trans (Nat.sub_le _ _)).trans_lt hW
  have hD0 : dgHeatForm z W W.derivative = 0 := hform _ hder
  have hcross : ∫ t in (0 : ℝ)..1, W.eval t * W.derivative.eval t = 0 := by
    rw [integral_eval_mul_derivative, h0, h1]
    ring
  unfold dgHeatForm at hD0
  rw [h0, zero_mul, add_zero] at hD0
  have hpt : ∀ t : ℝ,
      (W.derivative.eval t + z * W.eval t) * W.derivative.eval t =
        W.derivative.eval t ^ 2 + z * (W.eval t * W.derivative.eval t) := by
    intro t
    ring
  have hsqI : IntervalIntegrable (fun t ↦ W.derivative.eval t ^ 2) volume 0 1 :=
    (W.derivative.continuous.pow 2).intervalIntegrable 0 1
  have hcrossI : IntervalIntegrable
      (fun t ↦ z * (W.eval t * W.derivative.eval t)) volume 0 1 :=
    (continuous_const.mul (W.continuous.mul W.derivative.continuous)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_add hsqI hcrossI,
    intervalIntegral.integral_const_mul, hcross, mul_zero, add_zero] at hD0
  have hder0 : W.derivative = 0 := by
    by_contra hne
    have hpos : 0 < ∫ t in (0 : ℝ)..1,
        W.derivative.eval t * W.derivative.eval t := by
      apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
        (W.derivative.continuous.mul W.derivative.continuous).continuousOn
        (fun _ _ ↦ mul_self_nonneg _)
      by_contra! hnon
      apply hne
      refine (W.derivative).eq_zero_of_infinite_isRoot
        ((Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono fun t ht ↦ ?_)
      exact mul_self_eq_zero.mp
        (le_antisymm (hnon t (Ioo_subset_Icc_self ht)) (mul_self_nonneg _))
    have hid : ∫ t in (0 : ℝ)..1, W.derivative.eval t * W.derivative.eval t =
        ∫ t in (0 : ℝ)..1, W.derivative.eval t ^ 2 := by
      refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      ring
    rw [hid, hD0] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hC := eq_C_of_derivative_eq_zero hder0
  have hcoeff : W.coeff 0 = 0 := by
    have heval := congrArg (fun q : ℝ[X] ↦ q.eval 0) hC
    rw [eval_C, h0] at heval
    exact heval.symm
  rw [hC, hcoeff, C_0]
/-- The discontinuous-Galerkin form on the monomial basis. -/
theorem dgHeatForm_X_pow (z : ℝ) (m n : ℕ) :
    dgHeatForm z (X ^ n) (X ^ m) =
      (n : ℝ) * ((m + n : ℕ) : ℝ)⁻¹ + z * ((m + n + 1 : ℕ) : ℝ)⁻¹ +
        if n = 0 ∧ m = 0 then 1 else 0 := by
  unfold dgHeatForm
  by_cases hn : n = 0
  · subst hn
    by_cases hm : m = 0
    · subst hm
      rw [pow_zero, derivative_one]
      simp only [Polynomial.eval_zero, eval_one, zero_add, mul_one,
        intervalIntegral.integral_const, sub_zero, one_smul, Nat.cast_zero, Nat.cast_one,
        zero_mul, zero_add, inv_one, mul_one]
      rw [ite_eq_left ⟨trivial, trivial⟩]
    · rw [pow_zero, derivative_one]
      simp only [Polynomial.eval_zero, eval_one, zero_add, eval_X_pow, zero_pow hm, mul_zero,
        add_zero, mul_one, intervalIntegral.integral_const_mul, integral_pow_from_zero, one_pow]
      rw [ite_eq_right (fun h ↦ hm h.2), Nat.cast_zero, zero_mul, zero_add, div_eq_mul_inv,
        one_mul, add_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpt : ∀ t : ℝ,
        ((X ^ n).derivative.eval t + z * (X ^ n).eval t) * (X ^ m).eval t =
          (n : ℝ) * t ^ (n - 1 + m) + z * t ^ (n + m) := by
      intro t
      rw [derivative_X_pow, eval_mul, eval_C, eval_X_pow, eval_X_pow, eval_X_pow, add_mul,
        mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    have ha : IntervalIntegrable (fun t ↦ (n : ℝ) * t ^ (n - 1 + m)) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable 0 1
    have hb : IntervalIntegrable (fun t ↦ z * t ^ (n + m)) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow_from_zero, integral_pow_from_zero, one_pow, one_pow]
    have hden : n - 1 + m + 1 = n + m := by
      rw [Nat.add_right_comm, Nat.sub_add_cancel hn1]
    rw [hden, eval_X_pow, eval_X_pow, zero_pow hn, zero_mul, add_zero, div_eq_mul_inv,
      div_eq_mul_inv, one_mul, Nat.add_comm n m, Nat.add_assoc, ite_eq_right (fun h ↦ hn h.1),
      add_zero, one_mul]
/-- The polynomial of degree less than `q` with coefficient vector `v`. -/
def polyOfCoeff {q : ℕ} (v : Fin q → ℝ) : ℝ[X] :=
  ∑ j : Fin q, C (v j) * X ^ j.val
/-- A coefficient combination of `X⁰, …, Xᵠ⁻¹` has degree less than `q`. -/
theorem natDegree_polyOfCoeff {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) :
    (polyOfCoeff v).natDegree < q := by
  have hle : (polyOfCoeff v).natDegree ≤ q - 1 := by
    unfold polyOfCoeff
    exact natDegree_sum_le_of_forall_le Finset.univ (fun j ↦ C (v j) * X ^ j.val) fun j _ ↦ by
      calc
        (C (v j) * X ^ j.val).natDegree ≤ (X ^ j.val).natDegree := natDegree_C_mul_le _ _
        _ ≤ j.val := natDegree_X_pow_le _
        _ ≤ q - 1 := Nat.le_sub_one_of_lt j.isLt
  exact hle.trans_lt (Nat.sub_lt hq Nat.one_pos)
/-- Coefficients of `polyOfCoeff` are the supplied vector, and vanish past degree `q`. -/
theorem coeff_polyOfCoeff {q : ℕ} (v : Fin q → ℝ) (k : ℕ) :
    (polyOfCoeff v).coeff k = if h : k < q then v ⟨k, h⟩ else 0 := by
  unfold polyOfCoeff
  rw [finsetSum_coeff]
  by_cases hk : k < q
  · rw [dite_eq_left hk]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin q) ?_ ?_]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hne
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro (h : k = j.val)
      exact hne (Fin.ext h.symm)
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro (h : k = j.val)
    exact hk (h.symm ▸ j.isLt)
/-- Evaluation of a coefficient polynomial is the corresponding power sum. -/
theorem polyOfCoeff_eval {q : ℕ} (v : Fin q → ℝ) (t : ℝ) :
    (polyOfCoeff v).eval t = ∑ j : Fin q, v j * t ^ j.val := by
  unfold polyOfCoeff
  rw [← coe_evalRingHom t, map_sum (evalRingHom t)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RingHom.map_mul, RingHom.map_pow, coe_evalRingHom, eval_C, eval_X]
/-- Every polynomial of degree less than `q` is the polynomial of its coefficients. -/
theorem eq_polyOfCoeff {q : ℕ} {p : ℝ[X]} (hp : p.natDegree < q) :
    p = polyOfCoeff (fun i : Fin q ↦ p.coeff i.val) := by
  refine Eq.trans (p.as_sum_range_C_mul_X_pow' hp) ?_
  unfold polyOfCoeff
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i) q).symm
/-- Monomial matrix of the discontinuous-Galerkin form in degree less than `q`. -/
def dgMatrix (q : ℕ) (z : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j =>
    (j.val : ℝ) * ((i.val + j.val : ℕ) : ℝ)⁻¹ +
      z * ((i.val + j.val + 1 : ℕ) : ℝ)⁻¹ +
        if j.val = 0 ∧ i.val = 0 then 1 else 0
/-- Matrix-vector multiplication reproduces the form on the monomial basis. -/
theorem dgMatrix_mulVec_apply (q : ℕ) (z : ℝ) (v : Fin q → ℝ) (i : Fin q) :
    (dgMatrix q z *ᵥ v) i = dgHeatForm z (polyOfCoeff v) (X ^ i.val) := by
  rw [Matrix.mulVec_apply_eq_sum, polyOfCoeff, dgHeatForm_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dgHeatForm_X_pow, dgMatrix]
  exact mul_comm _ _
/-- For `z ≥ 0` the monomial discontinuous-Galerkin matrix is invertible. -/
theorem dgMatrix_det_ne_zero {q : ℕ} (hq : 0 < q) {z : ℝ} (hz : 0 ≤ z) :
    (dgMatrix q z).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  have hform : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z (polyOfCoeff v) p = 0 := by
    intro p hp
    have hp' : p = ∑ i : Fin q, C (p.coeff i.val) * X ^ i.val := by
      refine Eq.trans (eq_polyOfCoeff hp) ?_
      unfold polyOfCoeff
      rfl
    rw [hp', dgHeatForm_sum_right]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← dgMatrix_mulVec_apply, hmul, Pi.zero_apply, mul_zero]
  have h0 := eq_zero_of_dgHeatForm_eq_zero hq hz (natDegree_polyOfCoeff hq v) hform
  ext i
  rw [Pi.zero_apply]
  have hcoef := coeff_polyOfCoeff v i.val
  rw [dite_eq_left i.isLt, Fin.eta] at hcoef
  rw [← hcoef, h0, coeff_zero]
/-- A monomial vanishes at `0`, except the constant monomial. -/
theorem monomial_eval_zero (k : ℕ) : ((X : ℝ[X]) ^ k).eval 0 = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, eval_one, ite_eq_left rfl]
  · rw [eval_X_pow, zero_pow hk, ite_eq_right hk]
/-- `0ᵏ` agrees with the value of the monomial `Xᵏ` at `0`. -/
theorem zero_pow_ite (k : ℕ) : (0 : ℝ) ^ k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, ite_eq_left rfl]
  · rw [zero_pow hk, ite_eq_right hk]
/-- For every `z ≥ 0` the scalar dG step of degree less than `q` exists and is unique. -/
theorem existsUnique_isDGHeatStep {q : ℕ} (hq : 0 < q) {z : ℝ} (hz : 0 ≤ z) :
    ∃! U : ℝ[X], IsDGHeatStep q z U := by
  let rhs : Fin q → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  have hdet : IsUnit (dgMatrix q z).det :=
    isUnit_iff_ne_zero.mpr (dgMatrix_det_ne_zero hq hz)
  let v : Fin q → ℝ := (dgMatrix q z)⁻¹ *ᵥ rhs
  let U : ℝ[X] := polyOfCoeff v
  have hAv : dgMatrix q z *ᵥ v = rhs := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (dgMatrix q z) hdet, Matrix.one_mulVec]
  have hform : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z U p = p.eval 0 := by
    intro p hp
    have hp' : p = ∑ i : Fin q, C (p.coeff i.val) * X ^ i.val := by
      refine Eq.trans (eq_polyOfCoeff hp) ?_
      unfold polyOfCoeff
      rfl
    conv_lhs => rw [hp']
    rw [dgHeatForm_sum_right]
    have hsum : ∑ i : Fin q, p.coeff i.val * dgHeatForm z U (X ^ i.val) =
        ∑ i : Fin q, p.coeff i.val * (X ^ i.val).eval 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U]
      rw [← dgMatrix_mulVec_apply, hAv, monomial_eval_zero]
    rw [hsum, eval_eq_sum_range' hp (0 : ℝ),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * (0 : ℝ) ^ i) q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [monomial_eval_zero, zero_pow_ite]
  refine ⟨U, isDGHeatStep_of_dgHeatForm (natDegree_polyOfCoeff hq v) hform, ?_⟩
  intro V hV
  have hsub : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z (V - U) p = 0 := by
    intro p hp
    rw [dgHeatForm_sub_left, dgHeatForm_eq_of_isDGHeatStep hV hp,
      dgHeatForm_eq_of_isDGHeatStep
        (isDGHeatStep_of_dgHeatForm (natDegree_polyOfCoeff hq v) hform) hp, sub_self]
  have hdeg : (V - U).natDegree < q :=
    (natDegree_sub_le V U).trans_lt (max_lt hV.1 (natDegree_polyOfCoeff hq v))
  exact sub_eq_zero.mp (eq_zero_of_dgHeatForm_eq_zero hq hz hdeg hsub)
/-- `aⁿ⁺¹ / (n + 1)! * (n + 1) = a * (aⁿ / n!)`. -/
theorem mul_div_factorial_succ (a : ℝ) (i : ℕ) :
    (a ^ (i + 1) / ((i + 1).factorial : ℝ)) * (i + 1 : ℝ) =
      a * (a ^ i / (i.factorial : ℝ)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_mul_div₀, pow_succ',
    mul_comm (a * a ^ i) ((i : ℝ) + 1),
    mul_div_mul_left _ _ (Nat.cast_add_one_pos i).ne', mul_div_assoc]
/-- The Taylor polynomial of degree less than `n` for `t ↦ exp (-z t)` at `0`. -/
def expTaylor (n : ℕ) (z : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, C ((-z) ^ k / (k.factorial : ℝ)) * X ^ k
/-- The Taylor polynomial gains one monomial when the degree bound increases. -/
theorem expTaylor_succ (n : ℕ) (z : ℝ) :
    expTaylor (n + 1) z = expTaylor n z + C ((-z) ^ n / (n.factorial : ℝ)) * X ^ n := by
  unfold expTaylor
  rw [Finset.sum_range_succ]
/-- The exponential Taylor polynomial of order `n > 0` has degree less than `n`. -/
theorem natDegree_expTaylor {n : ℕ} (hn : 0 < n) (z : ℝ) : (expTaylor n z).natDegree < n := by
  have hle : (expTaylor n z).natDegree ≤ n - 1 := by
    unfold expTaylor
    exact natDegree_sum_le_of_forall_le (Finset.range n)
      (fun k ↦ C ((-z) ^ k / (k.factorial : ℝ)) * X ^ k) fun k hk ↦ by
      calc
        (C ((-z) ^ k / (k.factorial : ℝ)) * X ^ k).natDegree ≤ (X ^ k).natDegree :=
          natDegree_C_mul_le _ _
        _ = k := natDegree_X_pow _
        _ ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  exact hle.trans_lt (Nat.sub_lt hn Nat.one_pos)
/-- Differentiation lowers the exponential Taylor polynomial and multiplies by `-z`. -/
theorem derivative_expTaylor (n : ℕ) (z : ℝ) :
    derivative (expTaylor (n + 1) z) = C (-z) * expTaylor n z := by
  unfold expTaylor
  rw [derivative_sum, Finset.sum_range_succ']
  have h0 : derivative (C ((-z) ^ 0 / ((0 : ℕ).factorial : ℝ)) * X ^ 0) = 0 := by
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, derivative_C]
  rw [h0, add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.mul_sum _ _ _).symm
  · rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_succ,
      mul_div_factorial_succ (-z) i, C_mul, mul_assoc]
/-- Differentiating the Taylor polynomial of `exp (-z t)` leaves the degree `q - 1` term. -/
theorem expTaylor_residual {q : ℕ} (hq : 0 < q) (z : ℝ) :
    derivative (expTaylor q z) + C z * expTaylor q z =
      C ((-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)) * X ^ (q - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_eq_add_one]
  have hsign : z * (-z) ^ n = (-1 : ℝ) ^ n * z ^ (n + 1) := by
    rw [neg_pow, mul_left_comm, ← pow_succ']
  rw [Nat.add_sub_cancel]
  calc
    derivative (expTaylor (n + 1) z) + C z * expTaylor (n + 1) z
      = C (-z) * expTaylor n z + C z * (expTaylor n z +
          C ((-z) ^ n / (n.factorial : ℝ)) * X ^ n) := by
        rw [derivative_expTaylor, expTaylor_succ]
    _ = C (-z) * expTaylor n z + C z * expTaylor n z +
          C z * (C ((-z) ^ n / (n.factorial : ℝ)) * X ^ n) := by
        rw [mul_add, ← add_assoc]
    _ = (C (-z) + C z) * expTaylor n z +
          C (z * ((-z) ^ n / (n.factorial : ℝ))) * X ^ n := by
        rw [← add_mul, ← mul_assoc, ← C_mul]
    _ = C ((-1 : ℝ) ^ n * z ^ (n + 1) / (n.factorial : ℝ)) * X ^ n := by
        rw [← C_add, neg_add_cancel, C_0, zero_mul, zero_add, mul_div_assoc', hsign,
          mul_div_assoc]
/-- The exponential Taylor polynomial of positive order equals `1` at `0`. -/
theorem expTaylor_eval_zero {n : ℕ} (hn : 0 < n) (z : ℝ) : (expTaylor n z).eval 0 = 1 := by
  unfold expTaylor
  rw [← coe_evalRingHom (0 : ℝ), map_sum (evalRingHom (0 : ℝ)), Finset.sum_eq_single 0
    (fun k _ hk ↦ by
      rw [RingHom.map_mul, RingHom.map_pow, coe_evalRingHom, eval_C, eval_X, zero_pow hk, mul_zero])
    (fun hk ↦ (hk (Finset.mem_range.mpr hn)).elim)]
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, RingHom.map_mul, RingHom.map_pow,
    coe_evalRingHom, eval_C, eval_X, pow_zero, mul_one]
/-- On `t ≥ 0` and `z ≥ 0`, the Taylor remainder of `exp (-z t)` is at most the next term. -/
theorem abs_exp_sub_expTaylor {n : ℕ} {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    |Real.exp (-z * t) - (expTaylor n z).eval t| ≤ z ^ n * t ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
      rw [expTaylor, Finset.range_zero, Finset.sum_empty, eval_zero, sub_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact (Real.exp_le_one_iff).2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht)
  | succ n ih =>
      let f : ℝ → ℝ := fun s ↦ Real.exp (-z * s) - (expTaylor (n + 1) z).eval s
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f
          (-z * (Real.exp (-z * s) - (expTaylor n z).eval s)) s := by
        intro s _
        have hlin : HasDerivAt (fun u : ℝ ↦ -z * u) (-z) s := by
          simpa [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-z)
        have hexp := (Real.hasDerivAt_exp (-z * s)).comp s hlin
        have hpol : HasDerivAt (fun u ↦ (expTaylor (n + 1) z).eval u)
            ((C (-z) * expTaylor n z).eval s) s := by
          rw [← derivative_expTaylor]
          exact (expTaylor (n + 1) z).hasDerivAt s
        have hpol' := hpol.congr_deriv (by rw [eval_mul, eval_C])
        exact (hexp.sub hpol').congr_deriv (by ring)
      have hint : IntervalIntegrable
          (fun s ↦ -z * (Real.exp (-z * s) - (expTaylor n z).eval s)) volume 0 t :=
        (continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).sub
            (expTaylor n z).continuous)).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have h0 : f 0 = 0 := by
        dsimp only [f]
        rw [mul_zero, Real.exp_zero, expTaylor_eval_zero (Nat.succ_pos n), sub_self]
      rw [h0, sub_zero] at hftc
      dsimp only [f] at hftc ⊢
      rw [← hftc]
      calc
        |∫ s in (0 : ℝ)..t, -z * (Real.exp (-z * s) - (expTaylor n z).eval s)|
          ≤ ∫ s in (0 : ℝ)..t, |-z * (Real.exp (-z * s) - (expTaylor n z).eval s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ = ∫ s in (0 : ℝ)..t, z * |Real.exp (-z * s) - (expTaylor n z).eval s| := by
            refine intervalIntegral.integral_congr fun _ _ ↦ ?_
            rw [abs_mul, abs_neg, abs_of_nonneg hz]
        _ ≤ ∫ s in (0 : ℝ)..t, z * (z ^ n * s ^ n / (n.factorial : ℝ)) := by
            refine intervalIntegral.integral_mono_on ht
              ((continuous_const.mul ((Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).sub
                  (expTaylor n z).continuous).abs).intervalIntegrable 0 t)
              ((continuous_const.mul ((continuous_const.mul (continuous_id.pow n)).div_const
                _)).intervalIntegrable 0 t)
              fun s hs ↦ mul_le_mul_of_nonneg_left (ih hs.1) hz
        _ = z ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            have hfun : ∀ s : ℝ, z * (z ^ n * s ^ n / (n.factorial : ℝ)) =
                (z ^ (n + 1) / (n.factorial : ℝ)) * s ^ n := by
              intro s
              rw [pow_succ']
              ring
            rw [intervalIntegral.integral_congr fun _ _ ↦ hfun _,
              intervalIntegral.integral_const_mul, integral_pow_from_zero, Nat.factorial_succ,
              Nat.cast_mul]
            ring
/-- The derivative of a scalar multiple of a power of `X - 1`. -/
theorem derivative_C_mul_X_sub_one_pow (a : ℝ) (k : ℕ) :
    derivative (C a * (X - 1) ^ k) = C (a * (k : ℝ)) * (X - 1) ^ (k - 1) := by
  rw [← C_1, derivative_C_mul, derivative_pow, derivative_X_sub_C, mul_one, ← mul_assoc, ← C_mul]
/-- The Taylor polynomial of degree less than `q` for `t ↦ exp (z (t - 1))` at `t = 1`. -/
def adjointTaylor (q : ℕ) (z : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range q, C (z ^ k / (k.factorial : ℝ)) * (X - 1) ^ k
/-- The adjoint Taylor polynomial gains one monomial when the degree bound increases. -/
theorem adjointTaylor_succ (n : ℕ) (z : ℝ) :
    adjointTaylor (n + 1) z =
      adjointTaylor n z + C (z ^ n / (n.factorial : ℝ)) * (X - 1) ^ n := by
  unfold adjointTaylor
  rw [Finset.sum_range_succ]
/-- The adjoint Taylor polynomial of positive order has degree less than that order. -/
theorem natDegree_adjointTaylor {q : ℕ} (hq : 0 < q) (z : ℝ) :
    (adjointTaylor q z).natDegree < q := by
  have hle : (adjointTaylor q z).natDegree ≤ q - 1 := by
    unfold adjointTaylor
    exact natDegree_sum_le_of_forall_le (Finset.range q)
      (fun k ↦ C (z ^ k / (k.factorial : ℝ)) * (X - 1) ^ k) fun k hk ↦ by
      calc
        (C (z ^ k / (k.factorial : ℝ)) * (X - (1 : ℝ[X])) ^ k).natDegree ≤
            ((X - (1 : ℝ[X])) ^ k).natDegree := natDegree_C_mul_le _ _
        _ ≤ k * (X - (1 : ℝ[X])).natDegree := natDegree_pow_le
        _ = k := by rw [← C_1, natDegree_X_sub_C, mul_one]
        _ ≤ q - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  exact hle.trans_lt (Nat.sub_lt hq Nat.one_pos)
/-- Differentiation of the adjoint Taylor polynomial multiplies the lower one by `z`. -/
theorem derivative_adjointTaylor {q : ℕ} (hq : 0 < q) (z : ℝ) :
    derivative (adjointTaylor q z) = C z * adjointTaylor (q - 1) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_eq_add_one]
  unfold adjointTaylor
  rw [Nat.add_sub_cancel, derivative_sum, Finset.sum_range_succ']
  have h0 : derivative (C (z ^ 0 / ((0 : ℕ).factorial : ℝ)) * (X - 1) ^ 0) = 0 := by
    rw [derivative_C_mul_X_sub_one_pow]
    simp only [Nat.factorial_zero, pow_zero, Nat.cast_zero, mul_zero, C_0, zero_mul]
  rw [h0, add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.mul_sum _ _ _).symm
  · rw [derivative_C_mul_X_sub_one_pow, Nat.add_sub_cancel, Nat.cast_succ,
      mul_div_factorial_succ z i, C_mul, mul_assoc]
/-- `z p - p'` for the adjoint Taylor polynomial is a multiple of `(X - 1)ᵠ⁻¹`. -/
theorem adjointTaylor_sub_derivative {q : ℕ} (hq : 0 < q) (z : ℝ) :
    C z * adjointTaylor q z - derivative (adjointTaylor q z) =
      C (z ^ q / ((q - 1).factorial : ℝ)) * (X - 1) ^ (q - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_eq_add_one]
  rw [derivative_adjointTaylor (Nat.succ_pos n), Nat.add_sub_cancel, adjointTaylor_succ, mul_add,
    Nat.succ_sub_one, add_sub_cancel_left, ← mul_assoc, ← C_mul, mul_div_assoc', ← pow_succ']
/-- The adjoint Taylor polynomial of positive order equals `1` at `1`. -/
theorem adjointTaylor_eval_one {q : ℕ} (hq : 0 < q) (z : ℝ) :
    (adjointTaylor q z).eval 1 = 1 := by
  unfold adjointTaylor
  rw [← coe_evalRingHom (1 : ℝ), map_sum (evalRingHom (1 : ℝ)), Finset.sum_eq_single 0
    (fun k _ hk ↦ by
      rw [RingHom.map_mul, RingHom.map_pow, coe_evalRingHom, eval_C, eval_sub, eval_X, eval_one,
        sub_self, zero_pow hk, mul_zero])
    (fun hk ↦ (hk (Finset.mem_range.mpr hq)).elim)]
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, RingHom.map_mul, RingHom.map_pow,
    coe_evalRingHom, eval_C, eval_sub, eval_X, eval_one, sub_self, pow_zero, mul_one]
/-- Testing the dG step against the adjoint Taylor polynomial fixes the nodal error. -/
theorem dgHeatStep_adjoint_balance {q : ℕ} (hq : 0 < q) {z : ℝ} {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) :
    Real.exp (-z) - U.eval 1 +
      ∫ t in (0 : ℝ)..1, (Real.exp (-z * t) - U.eval t) *
        (z * (adjointTaylor q z).eval t - (adjointTaylor q z).derivative.eval t) = 0 := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (-z * t)
  let p : ℝ[X] := adjointTaylor q z
  let r : ℝ → ℝ := fun t ↦ u t - U.eval t
  have hu (t : ℝ) : HasDerivAt u (-z * u t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -z * s) (-z) t := by
      simpa [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-z)
    exact ((Real.hasDerivAt_exp (-z * t)).comp t hlin).congr_deriv (by ring)
  have hr (t : ℝ) : HasDerivAt r (-z * u t - U.derivative.eval t) t :=
    (hu t).sub (U.hasDerivAt t)
  have hint_r : IntervalIntegrable (fun t ↦ -z * u t - U.derivative.eval t) volume 0 1 :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      U.derivative.continuous).intervalIntegrable 0 1
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ [[(0 : ℝ), 1]]) ↦ p.hasDerivAt t)
    (fun t (_ : t ∈ [[(0 : ℝ), 1]]) ↦ hr t)
    (p.derivative.continuous.intervalIntegrable 0 1) hint_r
  have hr0 : r 0 = 1 - U.eval 0 := by
    dsimp only [r, u]
    rw [mul_zero, Real.exp_zero]
  have hp1 : p.eval 1 = 1 := adjointTaylor_eval_one hq z
  let A : ℝ := ∫ t in (0 : ℝ)..1, p.eval t * (-z * u t - U.derivative.eval t)
  let B : ℝ := ∫ t in (0 : ℝ)..1, p.derivative.eval t * r t
  let Z : ℝ := ∫ t in (0 : ℝ)..1, z * r t * p.eval t
  let Cint : ℝ := ∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t
  let D : ℝ := ∫ t in (0 : ℝ)..1, r t * (z * p.eval t - p.derivative.eval t)
  have hA : A = r 1 - p.eval 0 * r 0 - B := by
    dsimp only [A, B]
    rw [hip, hp1, one_mul]
  have hAI : IntervalIntegrable (fun t ↦ p.eval t * (-z * u t - U.derivative.eval t))
      volume 0 1 :=
    (p.continuous.mul ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).sub
      U.derivative.continuous)).intervalIntegrable 0 1
  have hZI : IntervalIntegrable (fun t ↦ z * r t * p.eval t) volume 0 1 :=
    ((continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).sub U.continuous)).mul
      p.continuous).intervalIntegrable 0 1
  have hBI : IntervalIntegrable (fun t ↦ p.derivative.eval t * r t) volume 0 1 :=
    (p.derivative.continuous.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).sub
      U.continuous)).intervalIntegrable 0 1
  have hAZ : A + Z = -Cint := by
    have hpt : ∀ t : ℝ, p.eval t * (-z * u t - U.derivative.eval t) + z * r t * p.eval t =
        -((U.derivative.eval t + z * U.eval t) * p.eval t) := by
      intro t
      dsimp only [r, u]
      ring
    dsimp only [A, Z, Cint]
    rw [← intervalIntegral.integral_add hAI hZI,
      intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_neg]
  have hD : Z - B = D := by
    have hpt : ∀ t : ℝ, z * r t * p.eval t - p.derivative.eval t * r t =
        r t * (z * p.eval t - p.derivative.eval t) := by
      intro t
      ring
    dsimp only [Z, B, D]
    rw [← intervalIntegral.integral_sub hZI hBI,
      intervalIntegral.integral_congr fun t _ ↦ hpt t]
  have hC : Cint = r 0 * p.eval 0 := by
    have hgal := dgHeatForm_eq_of_isDGHeatStep hU (natDegree_adjointTaylor hq z)
    unfold dgHeatForm at hgal
    rw [hr0, sub_mul, one_mul]
    dsimp only [Cint, p] at hgal ⊢
    linarith
  have hsum : r 1 + D = 0 := by
    linarith [hA, hAZ, hD, hC]
  have hr1 : r 1 = Real.exp (-z) - U.eval 1 := by
    dsimp only [r, u]
    rw [mul_one]
  rw [← hr1]
  dsimp only [D, r, u, p] at hsum
  exact hsum
/-- The nodal error equals the adjoint weight times the pointwise error. -/
theorem dgHeatStep_endpoint_eq {q : ℕ} (hq : 0 < q) {z : ℝ} {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) :
    U.eval 1 - Real.exp (-z) =
      (z ^ q / ((q - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..1, (Real.exp (-z * t) - U.eval t) * (t - 1) ^ (q - 1) := by
  let p : ℝ[X] := adjointTaylor q z
  let r : ℝ → ℝ := fun t ↦ Real.exp (-z * t) - U.eval t
  have hbal := dgHeatStep_adjoint_balance hq hU
  have hweight : ∀ t : ℝ, z * p.eval t - p.derivative.eval t =
      (z ^ q / ((q - 1).factorial : ℝ)) * (t - 1) ^ (q - 1) := by
    intro t
    have he := congrArg (fun s : ℝ[X] ↦ s.eval t) (adjointTaylor_sub_derivative hq z)
    rw [eval_sub, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
    exact he
  have hfac : ∫ t in (0 : ℝ)..1, r t * (z * p.eval t - p.derivative.eval t) =
      (z ^ q / ((q - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..1, r t * (t - 1) ^ (q - 1) := by
    have hpt : ∀ t : ℝ, r t * (z * p.eval t - p.derivative.eval t) =
        (z ^ q / ((q - 1).factorial : ℝ)) * (r t * (t - 1) ^ (q - 1)) := by
      intro t
      rw [hweight t]
      ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_const_mul]
  have hsign : U.eval 1 - Real.exp (-z) =
      ∫ t in (0 : ℝ)..1, r t * (z * p.eval t - p.derivative.eval t) := by
    dsimp only [r, p] at hbal ⊢
    linarith
  rw [hsign, hfac]
/-- `(z, v) ↦ ‖dgMatrix z *ᵥ v‖` is continuous. -/
theorem continuous_dgMatrix_norm (q : ℕ) :
    Continuous fun p : ℝ × (Fin q → ℝ) ↦ ‖dgMatrix q p.1 *ᵥ p.2‖ := by
  refine continuous_norm.comp (continuous_pi fun i ↦ ?_)
  have hsum : (fun p : ℝ × (Fin q → ℝ) ↦ (dgMatrix q p.1 *ᵥ p.2) i) =
      fun p ↦ ∑ j : Fin q, dgMatrix q p.1 i j * p.2 j := by
    ext p
    rw [Matrix.mulVec_apply_eq_sum]
  rw [hsum]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  unfold dgMatrix
  exact (((continuous_const.add (continuous_fst.mul continuous_const)).add
    continuous_const).mul ((continuous_apply j).comp continuous_snd))
/-- The monomial dG matrix is uniformly invertible for `z ∈ [0, 1]`. -/
theorem exists_dgMatrix_norm_le (q : ℕ) (hq : 0 < q) :
    ∃ c > (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ∀ v : Fin q → ℝ,
      c * ‖v‖ ≤ ‖dgMatrix q z *ᵥ v‖ := by
  let S : Set (ℝ × (Fin q → ℝ)) := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin q → ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere (0 : Fin q → ℝ) 1)
  have hne : S.Nonempty := by
    refine ⟨(0, Pi.single (⟨0, hq⟩ : Fin q) (1 : ℝ)), ?_, ?_⟩
    · rw [mem_Icc]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [Metric.mem_sphere, dist_eq_norm, sub_zero, Pi.norm_single, Real.norm_eq_abs, abs_one]
  let f : ℝ × (Fin q → ℝ) → ℝ := fun p ↦ ‖dgMatrix q p.1 *ᵥ p.2‖
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne (continuous_dgMatrix_norm q).continuousOn
  rw [isMinOn_iff] at hmin
  have hc : 0 < f p := by
    by_contra hlt
    have hzero : f p = 0 := le_antisymm (not_lt.mp hlt) (norm_nonneg _)
    have hker : dgMatrix q p.1 *ᵥ p.2 = 0 := norm_eq_zero.mp hzero
    have hv : p.2 ≠ 0 := by
      intro hv0
      have hsp : ‖p.2‖ = 1 := by
        have h2 : p.2 ∈ Metric.sphere (0 : Fin q → ℝ) 1 := (mem_prod.mp hp).2
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at h2
        exact h2
      rw [hv0, norm_zero] at hsp
      exact zero_ne_one hsp
    have hdet := dgMatrix_det_ne_zero hq (mem_Icc.mp hp.1).1
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨p.2, hv, hker⟩)
  refine ⟨f p, hc, fun z hz v ↦ ?_⟩
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero, mul_zero, Matrix.mulVec_zero, norm_zero]
  · let w : Fin q → ℝ := (‖v‖⁻¹ : ℝ) • v
    have hwdef : w = (‖v‖⁻¹ : ℝ) • v := rfl
    have hw : ‖w‖ = 1 := by
      rw [hwdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hmem : (z, w) ∈ S := by
      refine ⟨hz, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero, hw]
    have hscale : dgMatrix q z *ᵥ v = ‖v‖ • (dgMatrix q z *ᵥ w) := by
      rw [hwdef, ← Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0),
        one_smul]
    calc
      f p * ‖v‖ ≤ ‖dgMatrix q z *ᵥ w‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hmin (z, w) hmem) (norm_nonneg _)
      _ = ‖‖v‖ • (dgMatrix q z *ᵥ w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]
      _ = ‖dgMatrix q z *ᵥ v‖ := by rw [← hscale]
/-- On `[0, 1]`, `|(t - 1)ⁿ| ≤ 1`, so it drops out of an integral bound. -/
theorem abs_integral_shift_pow_le {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    |∫ t in (0 : ℝ)..1, f t * (t - 1) ^ n| ≤ ∫ t in (0 : ℝ)..1, |f t| := by
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  calc
    |∫ t in (0 : ℝ)..1, f t * (t - 1) ^ n|
      ≤ ∫ t in (0 : ℝ)..1, |f t * (t - 1) ^ n| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ t in (0 : ℝ)..1, |f t| * |(t - 1) ^ n| := by
        refine intervalIntegral.integral_congr fun _ _ ↦ ?_
        rw [abs_mul]
    _ ≤ ∫ t in (0 : ℝ)..1, |f t| := by
        refine intervalIntegral.integral_mono_on hab
          ((hf.abs.mul ((continuous_id.sub continuous_const).pow n).abs).intervalIntegrable 0 1)
          (hf.abs.intervalIntegrable 0 1) fun t ht ↦ ?_
        rw [abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg _)
            (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1, ht.2]))
/-- The coefficient norm controls a polynomial of degree less than `q` on `[0, 1]`. -/
theorem abs_polyOfCoeff_le {q : ℕ} (v : Fin q → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(polyOfCoeff v).eval t| ≤ (q : ℝ) * ‖v‖ := by
  rw [polyOfCoeff_eval]
  calc
    |∑ j : Fin q, v j * t ^ j.val| ≤ ∑ j : Fin q, |v j * t ^ j.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin q, |v j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg _) (by rwa [abs_of_nonneg ht0]))
    _ ≤ (q : ℝ) * ‖v‖ := by
        have hs : ∑ j : Fin q, ‖v j‖ ≤ Fintype.card (Fin q) • ‖v‖ :=
          Pi.sum_norm_apply_le_norm (f := v)
        simpa [Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul] using hs
/-- The Taylor defect, tested on monomials, is at most the leading coefficient. -/
theorem abs_dgMatrix_taylor_le {q : ℕ} (hq : 0 < q) {z : ℝ} (hz : 0 ≤ z) {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) (i : Fin q) :
    |(dgMatrix q z *ᵥ fun j : Fin q ↦ ((expTaylor q z) - U).coeff j.val) i| ≤
      z ^ q / ((q - 1).factorial : ℝ) := by
  let τ : ℝ[X] := expTaylor q z
  let ξ : ℝ[X] := τ - U
  let w : Fin q → ℝ := fun j ↦ ξ.coeff j.val
  have hdeg : ξ.natDegree < q :=
    (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_expTaylor hq z) hU.1)
  have hξ : ξ = polyOfCoeff w := eq_polyOfCoeff hdeg
  have hdegX : ((X : ℝ[X]) ^ i.val).natDegree < q := by
    rw [natDegree_X_pow]
    exact i.isLt
  have hAw : (dgMatrix q z *ᵥ w) i = dgHeatForm z ξ (X ^ i.val) := by
    rw [dgMatrix_mulVec_apply, ← hξ]
  have hdiff : dgHeatForm z ξ (X ^ i.val) =
      dgHeatForm z τ (X ^ i.val) - (X ^ i.val).eval 0 := by
    rw [dgHeatForm_sub_left, dgHeatForm_eq_of_isDGHeatStep hU hdegX]
  have hτ : dgHeatForm z τ (X ^ i.val) - (X ^ i.val).eval 0 =
      ∫ t in (0 : ℝ)..1, (derivative τ + C z * τ).eval t * t ^ i.val := by
    unfold dgHeatForm
    rw [expTaylor_eval_zero hq z, one_mul, add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [eval_add, eval_mul, eval_C, eval_X_pow]
  have hcoef : ∀ t : ℝ,
      (C ((-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)) * X ^ (q - 1)).eval t *
        t ^ i.val =
        ((-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)) * t ^ (q - 1 + i.val) := by
    intro t
    rw [eval_mul, eval_C, eval_X_pow, mul_assoc, ← pow_add]
  have hden : q - 1 + i.val + 1 = q + i.val := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.succ_le_of_lt hq)]
  have hint : (dgMatrix q z *ᵥ w) i =
      ((-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)) / ((q + i.val : ℕ) : ℝ) := by
    rw [hAw, hdiff, hτ, expTaylor_residual hq z, intervalIntegral.integral_congr fun t _ ↦ hcoef t,
      intervalIntegral.integral_const_mul, integral_pow_from_zero, one_pow, hden, mul_div_assoc,
      ← div_eq_mul_one_div]
  have habs : |(-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)| =
      z ^ q / ((q - 1).factorial : ℝ) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (pow_nonneg hz _)]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hge : (1 : ℝ) ≤ ((q + i.val : ℕ) : ℝ) := by
    simpa using Nat.cast_le.mpr ((Nat.succ_le_of_lt hq).trans (Nat.le_add_right q i.val))
  calc
    |(dgMatrix q z *ᵥ w) i| = |(-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)| /
        ((q + i.val : ℕ) : ℝ) := by
        have hdenabs : |((q + i.val : ℕ) : ℝ)| = ((q + i.val : ℕ) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [hint, abs_div, hdenabs]
    _ ≤ |(-1 : ℝ) ^ (q - 1) * z ^ q / ((q - 1).factorial : ℝ)| :=
      div_le_self (abs_nonneg _) hge
    _ = z ^ q / ((q - 1).factorial : ℝ) := habs
/-- The scalar factor in the nodal superconvergence bound. -/
theorem dgError_factor (q : ℕ) (c z : ℝ) :
    (z ^ q / ((q - 1).factorial : ℝ)) *
        (z ^ q / (q.factorial : ℝ) +
          (q : ℝ) * ((z ^ q / ((q - 1).factorial : ℝ)) / c)) =
      (1 / (((q - 1).factorial : ℝ) * (q.factorial : ℝ)) +
          (q : ℝ) / (((q - 1).factorial : ℝ) ^ 2 * c)) * z ^ (2 * q) := by
  set a : ℝ := z ^ q
  set f : ℝ := ((q - 1).factorial : ℝ)
  set g : ℝ := (q.factorial : ℝ)
  set n : ℝ := (q : ℝ)
  have hpow : a * a = z ^ (2 * q) := by
    dsimp only [a]
    rw [← pow_add, two_mul]
  have h1 : (a / f) * (a / g) = (a * a) / (f * g) := div_mul_div_comm a f a g
  have h2 : (a / f) * (n * ((a / f) / c)) = n * ((a / f) * ((a / f) / c)) := by
    rw [mul_left_comm]
  have h3 : (a / f) / c = a / (f * c) := div_div a f c
  have h4 : (a / f) * (a / (f * c)) = (a * a) / (f * (f * c)) :=
    div_mul_div_comm a f a (f * c)
  have h5 : f * (f * c) = f ^ 2 * c := by
    rw [← mul_assoc, ← pow_two]
  have h6 : n * ((a * a) / (f * (f * c))) = n * (a * a) / (f ^ 2 * c) := by
    calc
      n * ((a * a) / (f * (f * c))) = (n * (a * a)) / (f * (f * c)) := by
        rw [mul_div_assoc']
      _ = (n * (a * a)) / (f ^ 2 * c) := by rw [h5]
  have h7 : (a * a) / (f * g) = (a * a) * (1 / (f * g)) := div_eq_mul_one_div _ _
  have h8 : n * (a * a) / (f ^ 2 * c) = (a * a) * (n / (f ^ 2 * c)) := by
    rw [mul_comm n (a * a), mul_div_assoc]
  calc
    (a / f) * (a / g + n * ((a / f) / c))
      = (a / f) * (a / g) + (a / f) * (n * ((a / f) / c)) := by rw [mul_add]
    _ = (a * a) / (f * g) + n * ((a / f) * (a / (f * c))) := by rw [h1, h2, h3]
    _ = (a * a) / (f * g) + n * (a * a) / (f ^ 2 * c) := by rw [h4, h6]
    _ = (a * a) * (1 / (f * g)) + (a * a) * (n / (f ^ 2 * c)) := by rw [h7, h8]
    _ = (a * a) * (1 / (f * g) + n / (f ^ 2 * c)) := by rw [← mul_add]
    _ = (1 / (f * g) + n / (f ^ 2 * c)) * (a * a) := by rw [mul_comm]
    _ = (1 / (f * g) + n / (f ^ 2 * c)) * z ^ (2 * q) := by rw [hpow]
/-- The nodal error of the scalar dG step is `O(z ^ (2q))`, uniformly for `z ∈ [0, 1]`. -/
theorem dgHeatStep_eval_error_le {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (hstab : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v : Fin q → ℝ, c * ‖v‖ ≤ ‖dgMatrix q z *ᵥ v‖)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {U : ℝ[X]} (hU : IsDGHeatStep q z U) :
    |U.eval 1 - Real.exp (-z)| ≤
      (1 / (((q - 1).factorial : ℝ) * (q.factorial : ℝ)) +
        (q : ℝ) / (((q - 1).factorial : ℝ) ^ 2 * c)) * z ^ (2 * q) := by
  have hz0 : 0 ≤ z := (mem_Icc.mp hz).1
  let τ : ℝ[X] := expTaylor q z
  let ξ : ℝ[X] := τ - U
  let w : Fin q → ℝ := fun j ↦ ξ.coeff j.val
  let r : ℝ → ℝ := fun t ↦ Real.exp (-z * t) - U.eval t
  have hM : 0 ≤ z ^ q / ((q - 1).factorial : ℝ) :=
    div_nonneg (pow_nonneg hz0 _) (Nat.cast_nonneg _)
  have hAw : ‖dgMatrix q z *ᵥ w‖ ≤ z ^ q / ((q - 1).factorial : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    rw [Real.norm_eq_abs]
    simpa [w, ξ, τ] using abs_dgMatrix_taylor_le hq hz0 hU i
  have hstabw : ‖w‖ * c ≤ ‖dgMatrix q z *ᵥ w‖ := by
    rw [mul_comm]
    exact hstab z hz w
  have hw : ‖w‖ ≤ (z ^ q / ((q - 1).factorial : ℝ)) / c :=
    (le_div_iff₀ hc).2 (le_trans hstabw hAw)
  have hRint : ∫ t in (0 : ℝ)..1, |Real.exp (-z * t) - τ.eval t| ≤
      z ^ q / (q.factorial : ℝ) := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |Real.exp (-z * t) - τ.eval t| ≤
        z ^ q / (q.factorial : ℝ) := by
      intro t ht
      refine (abs_exp_sub_expTaylor hz0 ht.1).trans ?_
      have hpow : t ^ q ≤ 1 := pow_le_one₀ ht.1 ht.2
      have hnum : z ^ q * t ^ q ≤ z ^ q := mul_le_of_le_one_right (pow_nonneg hz0 _) hpow
      exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        τ.continuous).abs.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) hpt).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hξint : ∫ t in (0 : ℝ)..1, |ξ.eval t| ≤ (q : ℝ) * ‖w‖ := by
    have hdeg : ξ.natDegree < q :=
      (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_expTaylor hq z) hU.1)
    have hξ : ξ = polyOfCoeff w := eq_polyOfCoeff hdeg
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |ξ.eval t| ≤ (q : ℝ) * ‖w‖ := by
      intro t ht
      rw [hξ]
      exact abs_polyOfCoeff_le w ht.1 ht.2
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (ξ.continuous.abs.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      hpt).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hsplit : ∫ t in (0 : ℝ)..1, |r t| ≤
      (∫ t in (0 : ℝ)..1, |Real.exp (-z * t) - τ.eval t|) +
        (∫ t in (0 : ℝ)..1, |ξ.eval t|) := by
    have hpt : ∀ t : ℝ, |r t| ≤ |Real.exp (-z * t) - τ.eval t| + |ξ.eval t| := by
      intro t
      have hsum : r t = (Real.exp (-z * t) - τ.eval t) + ξ.eval t := by
        dsimp only [r, ξ, τ]
        rw [eval_sub]
        ring
      rw [hsum]
      exact abs_add_le _ _
    have hrI : IntervalIntegrable (fun t ↦ |Real.exp (-z * t) - U.eval t|) volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        U.continuous).abs.intervalIntegrable 0 1
    have hRI : IntervalIntegrable (fun t ↦ |Real.exp (-z * t) - τ.eval t|) volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        τ.continuous).abs.intervalIntegrable 0 1
    have hξI : IntervalIntegrable (fun t ↦ |ξ.eval t|) volume 0 1 :=
      ξ.continuous.abs.intervalIntegrable 0 1
    have hupper := intervalIntegral.integral_mono_on (by norm_num) hrI (hRI.add hξI)
      fun t _ ↦ hpt t
    rwa [intervalIntegral.integral_add hRI hξI] at hupper
  calc
    |U.eval 1 - Real.exp (-z)|
      = (z ^ q / ((q - 1).factorial : ℝ)) *
          |∫ t in (0 : ℝ)..1, r t * (t - 1) ^ (q - 1)| := by
        rw [dgHeatStep_endpoint_eq hq hU, abs_mul, abs_of_nonneg hM]
    _ ≤ (z ^ q / ((q - 1).factorial : ℝ)) * ∫ t in (0 : ℝ)..1, |r t| :=
      mul_le_mul_of_nonneg_left (abs_integral_shift_pow_le
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub U.continuous)) hM
    _ ≤ (z ^ q / ((q - 1).factorial : ℝ)) *
          ((∫ t in (0 : ℝ)..1, |Real.exp (-z * t) - τ.eval t|) +
            (∫ t in (0 : ℝ)..1, |ξ.eval t|)) :=
      mul_le_mul_of_nonneg_left hsplit hM
    _ ≤ (z ^ q / ((q - 1).factorial : ℝ)) *
          (z ^ q / (q.factorial : ℝ) + (q : ℝ) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hRint hξint) hM
    _ ≤ (z ^ q / ((q - 1).factorial : ℝ)) *
          (z ^ q / (q.factorial : ℝ) +
            (q : ℝ) * ((z ^ q / ((q - 1).factorial : ℝ)) / c)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))) hM
    _ = (1 / (((q - 1).factorial : ℝ) * (q.factorial : ℝ)) +
          (q : ℝ) / (((q - 1).factorial : ℝ) ^ 2 * c)) * z ^ (2 * q) :=
      dgError_factor q c z
/-- **Gap 19.5.** The scalar discontinuous-Galerkin step exists, is unique,
and has endpoint superconvergence. -/
theorem exists_dgHeatStep_error_le_pow (q : ℕ) (hq : 0 < q) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1,
      ∃ U : ℝ[X], IsDGHeatStep q z U ∧
        (∀ V : ℝ[X], IsDGHeatStep q z V → V = U) ∧
        |U.eval 1 - Real.exp (-z)| ≤ C * z ^ (2 * q) := by
  obtain ⟨c, hc, hstab⟩ := exists_dgMatrix_norm_le q hq
  refine ⟨1 / (((q - 1).factorial : ℝ) * (q.factorial : ℝ)) +
      (q : ℝ) / (((q - 1).factorial : ℝ) ^ 2 * c), ?_, fun z hz ↦ ?_⟩
  · have hfac : (0 : ℝ) < ((q - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact add_nonneg
      (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (div_nonneg (Nat.cast_nonneg _) ((mul_pos (pow_pos hfac 2) hc).le))
  · obtain ⟨hz0, _⟩ := mem_Icc.mp hz
    obtain ⟨U, hU, huniq⟩ := existsUnique_isDGHeatStep hq hz0
    exact ⟨U, hU, fun V hV ↦ huniq V hV,
      dgHeatStep_eval_error_le hq hc hstab hz hU⟩

/-- **Gap 19.6.** Weighted Fourier projection tail estimate in periodic
Sobolev coefficient norms. -/
theorem fourier_tail_sobolev_sq_le (c : ℤ → ℂ) {m μ : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ m)
    (h : Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖c k‖ ^ 2)
    {N : ℕ} (hN : 0 < N) :
    (∑' k : ℤ, if N < k.natAbs then (1 + (k : ℝ) ^ 2) ^ μ * ‖c k‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)) *
        ∑' k : ℤ, if N < k.natAbs then |(k : ℝ)| ^ (2 * m) * ‖c k‖ ^ 2 else 0 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- the termwise bound on the tail `N < |k|`
  have hterm (k : ℤ) (hk : N < k.natAbs) :
      (1 + (k : ℝ) ^ 2) ^ μ ≤ (2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m) := by
    have hNk : (N : ℝ) < |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hk
    have hk1 : 1 ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
    have hk0 : 0 < |(k : ℝ)| := by linarith only [hk1]
    have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]
    calc
      (1 + (k : ℝ) ^ 2) ^ μ ≤ (2 * |(k : ℝ)| ^ (2 : ℝ)) ^ μ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hμ
        rw [← hsq]
        nlinarith only [hk1, sq_abs (k : ℝ)]
      _ = (2 : ℝ) ^ μ * (|(k : ℝ)| ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk0.le,
          ← Real.rpow_add hk0]
        ring_nf
      _ ≤ (2 : ℝ) ^ μ * ((N : ℝ) ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m)) := by
        have hz : 2 * (μ - m) ≤ 0 := by linarith only [hm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hN' hNk.le hz) (by positivity)) (by positivity)
      _ = _ := by ring
  -- the right-hand tail is summable by comparison with the Sobolev sum
  have hsum : Summable fun k : ℤ ↦
      if N < k.natAbs then |(k : ℝ)| ^ (2 * m) * ‖c k‖ ^ 2 else 0 := by
    refine h.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs
    · gcongr
      rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith only) (hμ.trans hm)
    · positivity
  have hsum' := hsum.mul_left ((2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)))
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (hsum'.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_) hsum'
  all_goals
    split_ifs with hk
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hterm k hk) (sq_nonneg _)
    · simp

/-- Integration of the product of two real polynomials on an interval, as a bilinear form. -/
def polynomialIntervalPair (a b : ℝ) : LinearMap.BilinForm ℝ ℝ[X] :=
  let pair (p q : ℝ[X]) := ∫ t in a..b, p.eval t * q.eval t
  let hint (p q : ℝ[X]) := (p.continuous.mul q.continuous).intervalIntegrable a b
  LinearMap.mk₂ ℝ pair
    (fun p r q ↦ by
      simp only [pair, eval_add, add_mul]
      exact intervalIntegral.integral_add (hint p q) (hint r q))
    (fun c p q ↦ by simp only [pair, eval_smul, smul_eq_mul, mul_assoc,
      intervalIntegral.integral_const_mul])
    (fun p q r ↦ by
      simp only [pair, eval_add, mul_add]
      exact intervalIntegral.integral_add (hint p q) (hint p r))
    (fun c p q ↦ by
      have he (t : ℝ) : p.eval t * (c * q.eval t) = c * (p.eval t * q.eval t) := by ring
      simp only [pair, eval_smul, smul_eq_mul, he, intervalIntegral.integral_const_mul])

/-- The polynomial interval pairing evaluates to the integral of the product. -/
theorem polynomialIntervalPair_apply (a b : ℝ) (p q : ℝ[X]) :
    polynomialIntervalPair a b p q = ∫ t in a..b, p.eval t * q.eval t := by
  unfold polynomialIntervalPair
  rfl

/-- On an interval of positive length, the square of a nonzero real polynomial
has strictly positive integral. -/
theorem polynomialIntervalPair_self_pos {a b : ℝ} (hab : a < b) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < polynomialIntervalPair a b p p := by
  apply intervalIntegral.integral_pos hab (p.continuous.mul p.continuous).continuousOn
    (fun t _ ↦ mul_self_nonneg (p.eval t))
  by_contra! h
  apply hp
  refine p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hab).mono fun t ht ↦ ?_)
  exact mul_self_eq_zero.mp (le_antisymm (h t (Ioo_subset_Icc_self ht)) (mul_self_nonneg _))

/-- The derivative energy plus a nonnegative multiple of the squared norm is positive
for a nonzero polynomial vanishing at the left endpoint. -/
theorem polynomialIntervalPair_derivative_add_pos {a b α : ℝ} (hab : a < b) (hα : 0 ≤ α)
    {p : ℝ[X]} (ha : p.eval a = 0) (hp : p ≠ 0) :
    0 < polynomialIntervalPair a b p.derivative p.derivative +
      α * polynomialIntervalPair a b p p := by
  have hd : p.derivative ≠ 0 := by
    intro h
    have hconst := eq_C_of_derivative_eq_zero h
    have hcoeff : p.coeff 0 = 0 := by simpa only [eval_C] using
      (congrArg (fun q : ℝ[X] ↦ q.eval a) hconst).symm.trans ha
    exact hp (hconst.trans (by simp only [hcoeff, C_0]))
  exact add_pos_of_pos_of_nonneg (polynomialIntervalPair_self_pos hab hd)
    (mul_nonneg hα (polynomialIntervalPair_self_pos hab hp).le)

/-- **Gap 19.10.** Uniqueness and existence of the Legendre--Galerkin linear solve
with Dirichlet polynomial trial and test spaces. The load uses nodal interpolation at
arbitrary nodes. For `N ≤ 1` the trial space is `{0}`. -/
theorem existsUnique_legendreGalerkin {N : ℕ}
    (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃! U : ℝ[X], U.natDegree ≤ N ∧ U.eval (-1) = 0 ∧ U.eval 1 = 0 ∧
      ∀ v : ℝ[X], v.natDegree ≤ N → v.eval (-1) = 0 → v.eval 1 = 0 →
        (∫ t in (-1 : ℝ)..1, U.derivative.eval t * v.derivative.eval t +
          α * U.eval t * v.eval t) =
          ∫ t in (-1 : ℝ)..1, (Lagrange.interpolate Finset.univ x (f ∘ x)).eval t * v.eval t := by
  let V := (degreeLE ℝ (N : ℕ) ⊓ (leval (-1 : ℝ)).ker) ⊓ (leval (1 : ℝ)).ker
  let _ : FiniteDimensional ℝ (degreeLE ℝ (N : ℕ)) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact (degreeLT.basis ℝ _).finiteDimensional_of_finite
  have hV (p : ℝ[X]) : p ∈ V ↔ p.natDegree ≤ N ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 := by
    simp only [V, Submodule.mem_inf, mem_degreeLE, ← natDegree_le_iff_degree_le,
      LinearMap.mem_ker, leval_apply, and_assoc]
  let M := polynomialIntervalPair (-1) 1
  let B := M.comp (derivative.comp V.subtype) (derivative.comp V.subtype) +
    α • M.comp V.subtype V.subtype
  have hB (p q : V) : B p q =
      ∫ t in (-1 : ℝ)..1, p.val.derivative.eval t * q.val.derivative.eval t +
        α * p.val.eval t * q.val.eval t := by
    have hd := (p.val.derivative.continuous.mul q.val.derivative.continuous).intervalIntegrable
      (μ := volume) (-1 : ℝ) 1
    have hm := ((p.val.continuous.mul q.val.continuous).const_mul α).intervalIntegrable
      (μ := volume) (-1 : ℝ) 1
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, M, polynomialIntervalPair_apply,
      smul_eq_mul, mul_assoc]
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add hd hm).symm
  have hpos (p : V) (hp : p ≠ 0) : 0 < B p p :=
    polynomialIntervalPair_derivative_add_pos (by norm_num) hα ((hV p.val).1 p.property).2.1
      (fun h ↦ hp (Subtype.ext h))
  have hND : B.Nondegenerate := by
    constructor <;> intro p hp <;> by_contra h <;> exact (hpos p h).ne' (hp p)
  let L : Module.Dual ℝ V := (M (Lagrange.interpolate Finset.univ x (f ∘ x))).comp V.subtype
  -- The nondegenerate form identifies the trial space with its algebraic dual.
  let U := (B.toDual hND).symm L
  have hUL : B U = L := (B.toDual hND).apply_symm_apply L
  refine ⟨U.val, ?_, ?_⟩
  · obtain ⟨hu, hl, hr⟩ := (hV U.val).mp U.property
    refine ⟨hu, hl, hr, fun v hv hvl hvr ↦ ?_⟩
    let w : V := ⟨v, (hV v).mpr ⟨hv, hvl, hvr⟩⟩
    exact (hB U w).symm.trans (congrFun (congrArg DFunLike.coe hUL) w)
  · rintro p ⟨hp, hpl, hpr, hpeq⟩
    let q : V := ⟨p, (hV p).mpr ⟨hp, hpl, hpr⟩⟩
    have hqL : B q = L := by
      ext w
      rw [hB]
      obtain ⟨hw, hwl, hwr⟩ := (hV w.val).1 w.property
      exact hpeq w.val hw hwl hwr
    have he : q = U := (B.toDual hND).injective (hqL.trans hUL.symm)
    exact congrArg Subtype.val he

/-- The Legendre polynomial `P_n` on `[-1, 1]`, normalized by `P_n(1) = 1`. It is Mathlib's
shifted Legendre polynomial after the affine change of variable: `P_n(x) = P̃_n((1 - x) / 2)`. -/
def legendre (n : ℕ) : ℝ[X] :=
  ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X))

/-- The defining formula of `NASC.legendre`. -/
theorem legendre_def (n : ℕ) :
    legendre n = ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) :=
  (rfl)

/-- **Gap 19.10.** The Legendre--Galerkin error in the `H¹` norm for twice smooth solution
and forcing, using the weighted second derivative norms and interpolation at the
Gauss--Lobatto nodes (the endpoints and the critical points of `legendre N`). -/
theorem exists_legendreGalerkin_sobolev_error_bound {α : ℝ} (hα : 0 ≤ α) :
    ∃ C₀ ≥ (0 : ℝ), ∀ (N : ℕ), 2 ≤ N →
      ∀ (x : Fin (N + 1) → ℝ), StrictMono x → x 0 = -1 → x (Fin.last N) = 1 →
      (∀ i : Fin (N + 1), i ≠ 0 → i ≠ Fin.last N →
        (legendre N).derivative.eval (x i) = 0) →
      ∀ (u f : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 f → u (-1) = 0 → u 1 = 0 →
      (∀ t ∈ Icc (-1 : ℝ) 1, -iteratedDeriv 2 u t + α * u t = f t) →
      ∀ U : ℝ[X], U.natDegree ≤ N → U.eval (-1) = 0 → U.eval 1 = 0 →
      (∀ v : ℝ[X], v.natDegree ≤ N → v.eval (-1) = 0 → v.eval 1 = 0 →
        (∫ t in (-1 : ℝ)..1, U.derivative.eval t * v.derivative.eval t +
          α * U.eval t * v.eval t) =
          ∫ t in (-1 : ℝ)..1, (Lagrange.interpolate Finset.univ x (f ∘ x)).eval t * v.eval t) →
      let w := fun g : ℝ → ℝ ↦ Real.sqrt (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * iteratedDeriv 2 g t ^ 2)
      Real.sqrt (∫ t in (-1 : ℝ)..1, (u t - U.eval t) ^ 2 +
        (deriv u t - U.derivative.eval t) ^ 2) ≤
        C₀ / Real.sqrt N * (w u / Real.sqrt (N + 2) + w f / ((N + 2) * Real.sqrt (N + 2))) := by
  sorry

end NASC
