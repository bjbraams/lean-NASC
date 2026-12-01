/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Wiener

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic equations and time stepping

Scalar strong solutions, the local Itô--Taylor expansion, Euler--Maruyama and Milstein
errors, mean-square theta stability, and a spectral approximation of stochastic convolution.
Itô and deterministic Wiener integrals use TauCeti's Brownian motion APIs
(`TauCeti.Probability.IsItoIntegral`, `TauCeti.Probability.IsPreBrownianReal.wienerIntegral`
and the horizon measure `TauCeti.Probability.timeMeasure`). The theta stability proof uses
TauCeti's filtered Brownian increment laws and Mathlib's expectation factorization.

## Main definitions

* `NASC.IsScalarStrongSDESolution`: a strong solution of a scalar Itô equation.

## Main results

* `NASC.exists_scalarStrongSDESolution`: strong existence and pathwise uniqueness.
* `NASC.exists_itoTaylor_local_remainder_bound`: the local Itô--Taylor expansion.
* `NASC.exists_eulerMaruyama_strong_error_bound`: strong order one half of Euler--Maruyama.
* `NASC.exists_milstein_strong_error_bound`: strong order one of the Milstein scheme.
* `NASC.theta_mean_square_stability`: mean-square stability of the stochastic theta method.
* `NASC.memLp_exp_mul_sub`: the exponential convolution kernel is square integrable.
* `NASC.stochastic_convolution_spectral_error_le`: spectral approximation of a stochastic
  convolution.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

section ScalarSDE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Scalar strong solution of `dX = a(t, X) dt + b(t, X) dW` with initial value `X₀`, using
the bundled filtration and Itô integral predicate: `X` is adapted, has almost surely
continuous paths and square-integrable values, its drift is almost surely pathwise integrable
on every horizon `(0, t]`, and it satisfies the integral equation almost surely. The
integrability condition makes the Bochner drift integral meaningful rather than a junk `0`. -/
def IsScalarStrongSDESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0 → ℝ → ℝ) (X₀ : Ω → ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ∧
    (∀ t, Integrable (fun ω ↦ X t ω ^ 2) P) ∧
    (∀ᵐ ω ∂P, ∀ t, Integrable (fun s ↦ a s (X s ω)) (timeMeasure t)) ∧
    ∃ I, IsItoIntegral ℱ P W (fun t ω ↦ b t (X t ω)) I ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ ω +
        (∫ s, a s (X s ω) ∂timeMeasure t) + I t ω

/-- The defining conditions of `NASC.IsScalarStrongSDESolution`. -/
theorem isScalarStrongSDESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0 → ℝ → ℝ} {X₀ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} :
    IsScalarStrongSDESolution ℱ P W a b X₀ X ↔
      Adapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ∧
        (∀ t, Integrable (fun ω ↦ X t ω ^ 2) P) ∧
        (∀ᵐ ω ∂P, ∀ t, Integrable (fun s ↦ a s (X s ω)) (timeMeasure t)) ∧
        ∃ I, IsItoIntegral ℱ P W (fun t ω ↦ b t (X t ω)) I ∧
          ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ ω +
            (∫ s, a s (X s ω) ∂timeMeasure t) + I t ω :=
  Iff.rfl

/-- **Gap 23.9.** Scalar strong existence and pathwise uniqueness for globally
Lipschitz drift and diffusion with square-integrable initial data. -/
theorem exists_scalarStrongSDESolution {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWcont : ∀ᵐ x ∂P, Continuous (fun t ↦ W t x))
    (hcomplete : ∀ t (s : Set Ω), P s = 0 → MeasurableSet[ℱ t] s)
    (a b : ℝ≥0 → ℝ → ℝ) (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b)) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t x y, |a t x - a t y| + |b t x - b t y| ≤ L * |x - y|)
    (hgr : ∀ t x, |a t x| + |b t x| ≤ L * (1 + |x|))
    (X₀ : Ω → ℝ) (hX₀ : Measurable[ℱ 0] X₀) (hI : Integrable (fun ω ↦ (X₀ ω) ^ 2) P) :
    ∃ X, IsScalarStrongSDESolution ℱ P W a b X₀ X ∧
      (∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, (∫ ω, X t ω ^ 2 ∂P) ≤ C) ∧
      ∀ Y, IsScalarStrongSDESolution ℱ P W a b X₀ Y →
        ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  sorry

/-- **Gap 23.10.** The scalar Itô--Taylor expansion through the second stochastic
order. Its retained terms are the drift, the Brownian increment and the
centered-square Milstein correction. The derivatives of orders one to three are bounded,
so the coefficients grow at most linearly. -/
theorem exists_itoTaylor_local_remainder_bound {ℱ : Filtration ℝ≥0 mΩ}
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (hbd : ∃ L, ∀ (k : ℕ), 1 ≤ k → k ≤ 3 → ∀ x,
      |iteratedDeriv k a x| + |iteratedDeriv k b x| ≤ L)
    (x : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hX : IsScalarStrongSDESolution ℱ P W (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ x) X) :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ≥0) 1,
      let e := fun ω ↦ X h ω - x - (h : ℝ) * a x - b x * (W h ω - W 0 ω) -
        deriv b x * b x / 2 * ((W h ω - W 0 ω) ^ 2 - h)
      (∫ ω, e ω ^ 2 ∂P) ≤ C * (h : ℝ) ^ 3 := by
  sorry

/-- **Gap 23.11.** Strong terminal error of scalar Euler--Maruyama with
time-Hölder coefficients and the specified initial mean-square error. -/
theorem exists_eulerMaruyama_strong_error_bound {ℱ : Filtration ℝ≥0 mΩ}
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (a b : ℝ≥0 → ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t x y, |a t x - a t y| + |b t x - b t y| ≤ L * |x - y|)
    (hgr : ∀ t x, |a t x| + |b t x| ≤ L * (1 + |x|))
    (htime : ∀ s t x,
      |a t x - a s x| + |b t x - b s x| ≤ L * (1 + |x|) * Real.sqrt |(t : ℝ) - s|)
    (X₀ : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) (hX : IsScalarStrongSDESolution ℱ P W a b X₀ X)
    (T : ℝ≥0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ Y : ℕ → Ω → ℝ,
      let h : ℝ≥0 := T / n
      let t := fun j : ℕ ↦ j * h
      (∀ j, Measurable[ℱ (t j)] (Y j)) →
      (∀ j, Integrable (fun ω ↦ Y j ω ^ 2) P) →
      (∫ ω, (X₀ ω - Y 0 ω) ^ 2 ∂P) ≤ K * h →
      (∀ j ω, Y (j + 1) ω = Y j ω + (h : ℝ) * a (t j) (Y j ω) +
        b (t j) (Y j ω) * (W (t (j + 1)) ω - W (t j) ω)) →
      (∫ ω, (X T ω - Y n ω) ^ 2 ∂P) ≤ C * h := by
  sorry

/-- **Gap 23.12.** The scalar Milstein scheme has uniform first-order
strong error on a finite time interval. -/
theorem exists_milstein_strong_error_bound {ℱ : Filtration ℝ≥0 mΩ}
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hLip : ∃ L, LipschitzWith L a ∧ LipschitzWith L b ∧ LipschitzWith L (fun x ↦ deriv b x * b x))
    (hbd : ∃ M, ∀ x, |iteratedDeriv 2 a x| + |iteratedDeriv 2 b x| ≤ M)
    (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hX : IsScalarStrongSDESolution ℱ P W (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ x₀) X) (T : ℝ≥0) :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ≥0) 1, ∀ Y : ℕ → Ω → ℝ,
      (∀ ω, Y 0 ω = x₀) →
      (∀ n ω,
        let dW := W ((n + 1 : ℕ) * h) ω - W (n * h) ω
        Y (n + 1) ω = Y n ω + (h : ℝ) * a (Y n ω) + b (Y n ω) * dW +
          deriv b (Y n ω) * b (Y n ω) / 2 * (dW ^ 2 - h)) →
      ∀ n : ℕ, n * h ≤ T → (∫ ω, (X (n * h) ω - Y n ω) ^ 2 ∂P) ≤ C * (h : ℝ) ^ 2 := by
  sorry

/-- The second moment of an affine function of a Brownian increment uses the zero mean
and elapsed-time variance of that increment. -/
private theorem integrable_sq_affine_brownian_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t)
    (a σ : ℝ) :
    let F := fun ω ↦ (a + σ * (W t ω - W s ω)) ^ 2
    Integrable F P ∧ (∫ ω, F ω ∂P) = a ^ 2 + σ ^ 2 * ((t : ℝ) - s) := by
  intro F
  let X := fun ω ↦ W t ω - W s ω
  have hX : Integrable X P := by simpa only [X, pow_one] using hW.integrable_pow_sub s t 1
  have hX₂ : Integrable (fun ω ↦ X ω ^ 2) P := hW.integrable_pow_sub s t 2
  have hμ : (∫ ω, X ω ∂P) = 0 := by
    have hm := (hW.hasLaw_sub_of_le hst).integral_eq
    rw [integral_id_gaussianReal] at hm
    exact hm
  have hμ₂ : (∫ ω, X ω ^ 2 ∂P) = (t : ℝ) - s := hW.integral_sq_sub_of_le hst
  have he (ω : Ω) : F ω = (a ^ 2 + (2 * a * σ) * X ω) + σ ^ 2 * X ω ^ 2 := by
    dsimp only [F, X]
    ring
  rw [funext he]
  have hconst : Integrable (fun _ : Ω ↦ a ^ 2) P := integrable_const _
  have hlin := hX.const_mul (2 * a * σ)
  have hquad := hX₂.const_mul (σ ^ 2)
  have hsum : Integrable (fun ω ↦ a ^ 2 + (2 * a * σ) * X ω) P :=
    hconst.add hlin
  refine ⟨hsum.add hquad, ?_⟩
  rw [integral_add hsum hquad, integral_add hconst hlin, integral_const_mul,
    integral_const_mul, hμ, hμ₂, integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- On a uniform Brownian time grid, the moment of each squared theta multiplier is
constant and independent of every square-integrable value measurable at the start of the step. -/
private theorem theta_square_moment_step {ℱ : Filtration ℝ≥0 mΩ}
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    (a σ d : ℝ) (hd : d ≠ 0) (U V : Ω → ℝ) (hU : Measurable[ℱ s] U)
    (hI : Integrable (fun ω ↦ U ω ^ 2) P)
    (hstep : ∀ ω, d * V ω = (a + σ * (W t ω - W s ω)) * U ω) :
    Integrable (fun ω ↦ V ω ^ 2) P ∧
      (∫ ω, V ω ^ 2 ∂P) =
        ((a ^ 2 + σ ^ 2 * ((t : ℝ) - s)) / d ^ 2) * (∫ ω, U ω ^ 2 ∂P) := by
  let F := fun ω ↦ (a + σ * (W t ω - W s ω)) ^ 2
  obtain ⟨hF, hmean⟩ := integrable_sq_affine_brownian_sub hW.toIsPreBrownianReal hst a σ
  have hi : IndepFun (fun ω ↦ U ω ^ 2) F P :=
    (hW.indepFun_sub hst hU).comp (φ := fun x : ℝ ↦ x ^ 2)
      (ψ := fun x : ℝ ↦ (a + σ * x) ^ 2) (by fun_prop) (by fun_prop)
  have he (ω : Ω) : V ω ^ 2 = (U ω ^ 2 * F ω) / d ^ 2 := by
    have h : V ω = ((a + σ * (W t ω - W s ω)) * U ω) / d :=
      (eq_div_iff hd).mpr (by rw [mul_comm (V ω) d]; exact hstep ω)
    rw [h, div_pow, mul_pow]
    exact congrArg (· / d ^ 2) (mul_comm _ _)
  simp_rw [he, div_eq_mul_inv]
  refine ⟨(hi.integrable_mul hI hF).mul_const _, ?_⟩
  rw [integral_mul_const, hi.integral_fun_mul_eq_mul_integral
    hI.aestronglyMeasurable hF.aestronglyMeasurable, hmean]
  ring

/-- **Gap 23.13.** The stochastic theta method has the exact mean-square
amplification factor and the corresponding stability test. -/
theorem theta_mean_square_stability {ℱ : Filtration ℝ≥0 mΩ}
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) {h : ℝ≥0} (hh : 0 < h)
    (r σ θ x : ℝ) (_hθ : θ ∈ Icc (0 : ℝ) 1) (hx : x ≠ 0)
    (hden : 1 - θ * r * h ≠ 0)
    (U : ℕ → Ω → ℝ) (hU : ∀ n : ℕ, Measurable[ℱ ((n : ℝ≥0) * h)] (U n))
    (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)) * U n ω) :
    let R := ((1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h) / (1 - θ * r * h) ^ 2
    (∀ n, (∫ ω, U n ω ^ 2 ∂P) = R ^ n * x ^ 2) ∧
    (Tendsto (fun n ↦ ∫ ω, U n ω ^ 2 ∂P) atTop (𝓝 0) ↔
      r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0) := by
  -- Gap 23.13 states the method for the conventional theta interval.
  -- The moment computation and the stability criterion hold for any theta.
  intro R
  let t := fun n : ℕ ↦ (n : ℝ≥0) * h
  let a := 1 + (1 - θ) * r * h
  let d := 1 - θ * r * h
  have ht (n : ℕ) : t (n + 1) = t n + h := by
    simp only [t, Nat.cast_succ, add_mul, one_mul]
  have hstepI (n : ℕ) (hI : Integrable (fun ω ↦ U n ω ^ 2) P) :
      Integrable (fun ω ↦ U (n + 1) ω ^ 2) P ∧
        (∫ ω, U (n + 1) ω ^ 2 ∂P) = R * ∫ ω, U n ω ^ 2 ∂P := by
    have hst : t n ≤ t (n + 1) := by rw [ht]; exact le_add_right le_rfl
    have H := theta_square_moment_step P W hW hst a σ d hden (U n) (U (n + 1))
      (hU n) hI (hstep n)
    have hΔ : (t (n + 1) : ℝ) - t n = h := by rw [ht, NNReal.coe_add, add_sub_cancel_left]
    simpa only [hΔ, R, a, d] using H
  have hmoment (n : ℕ) : Integrable (fun ω ↦ U n ω ^ 2) P ∧
      (∫ ω, U n ω ^ 2 ∂P) = R ^ n * x ^ 2 := by
    induction n with
    | zero => simpa only [hinit, pow_zero, integral_const, probReal_univ, one_smul, one_mul] using
        (And.intro (integrable_const (μ := P) (x ^ 2)) (rfl : x ^ 2 = x ^ 2))
    | succ n ih =>
        obtain ⟨hI, H⟩ := hstepI n ih.1
        refine ⟨hI, ?_⟩
        rw [H, ih.2, pow_succ' R n, mul_assoc]
  refine ⟨fun n ↦ (hmoment n).2, ?_⟩
  simp_rw [(hmoment _).2]
  have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
  have hx₂ : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hpow : Tendsto (fun n : ℕ ↦ R ^ n * x ^ 2) atTop (𝓝 0) ↔ R < 1 := by
    constructor
    · intro H
      have hlim : Tendsto (fun n : ℕ ↦ R ^ n) atTop (𝓝 0) := by
        have hdiv := H.div_const (x ^ 2)
        rw [zero_div] at hdiv
        exact hdiv.congr (fun n ↦ mul_div_cancel_right₀ _ hx₂)
      simpa only [abs_of_nonneg hR₀] using tendsto_pow_atTop_nhds_zero_iff.mp hlim
    · intro H
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hR₀ H).mul_const (x ^ 2)
  rw [hpow]
  have hR : R = (a ^ 2 + σ ^ 2 * h) / d ^ 2 := rfl
  have hh' : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
  rw [hR, div_lt_one (sq_pos_of_ne_zero hden), ← sub_neg]
  have he : a ^ 2 + σ ^ 2 * h - d ^ 2 =
      (2 * (h : ℝ)) * (r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2) := by
    dsimp only [a, d]
    ring
  rw [he, mul_neg_iff]
  have hmul : 0 < 2 * (h : ℝ) := mul_pos two_pos hh'
  simp only [not_lt_of_gt hmul, hmul, false_and, true_and, or_false]

end ScalarSDE

/-- The exponential convolution kernel `s ↦ exp (-c (t - s))` is square integrable for the
horizon measure on `(0, t]`, where it is bounded by `exp (|c| t)`. -/
theorem memLp_exp_mul_sub (c : ℝ) (t : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ Real.exp (-c * ((t : ℝ) - s))) 2 (timeMeasure t) := by
  refine MemLp.of_bound (by fun_prop : Continuous fun s : ℝ≥0 ↦
    Real.exp (-c * ((t : ℝ) - s))).aestronglyMeasurable (Real.exp (|c| * t)) ?_
  rw [timeMeasure_def, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hs.2)
  have h₁ : (t : ℝ) - s ≤ t := sub_le_self _ s.2
  calc
    -c * ((t : ℝ) - s) ≤ |c| * ((t : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (neg_le_abs c) h₀
    _ ≤ |c| * t := mul_le_mul_of_nonneg_left h₁ (abs_nonneg c)

/-- **Gap 23.16.** Semi-implicit spectral stepping for diagonal additive
stochastic convolution, with the mean-square error summed over all modes.
The continuous and discrete modes use the same Brownian motions. The mode errors are
summed in `ℝ≥0∞`, so the bound also asserts their summability. -/
theorem stochastic_convolution_spectral_error_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → ℝ≥0 → Ω → ℝ)
    (hW : ∀ j, IsPreBrownianReal (W j) P)
    (e q : ℕ → ℝ) (he : ∀ j, 0 < e j) (hmono : Monotone e) (hq : ∀ j, 0 ≤ q j)
    {ζ : ℝ} (hζ : ζ ∈ Ioc (0 : ℝ) 2)
    (htrace : Summable fun j ↦ e j ^ (ζ - 1) * q j) :
    ∃ C ≥ (0 : ℝ), ∀ (N n : ℕ) (h : ℝ≥0), 0 < h → 1 ≤ (h : ℝ) * e N →
      let t := (n : ℝ≥0) * h
      let X := fun (j : ℕ) (ω : Ω) ↦
        Real.sqrt (q j) * (hW j).wienerIntegral t ((memLp_exp_mul_sub (e j) t).toLp _) ω
      let U := fun (j : ℕ) (ω : Ω) ↦ if j < N then
        Real.sqrt (q j) * ∑ i ∈ Finset.range n,
          (1 + h * e j)⁻¹ ^ (n - i) * (W j ((i + 1 : ℕ) * h) ω - W j (i * h) ω)
        else 0
      (∑' j, ∫⁻ ω, ENNReal.ofReal ((X j ω - U j ω) ^ 2) ∂P) ≤
        ENNReal.ofReal (C * (h : ℝ) ^ ζ * ∑' j, e j ^ (ζ - 1) * q j) := by
  sorry

end NASC
