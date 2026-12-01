/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import NASC.DiscreteFourier
import NASC.Quadrature
import NASC.Support.Analysis

/-!
# Approximation on Bernstein ellipses

Analytic continuation, Chebyshev coefficient decay and interpolation on Chebyshev–Lobatto nodes.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial MeasureTheory
open scoped Interval Topology

/-- Bernstein ellipse with foci at $-1$ and $1$, parameterized by the sum of semiaxes. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ := {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

/-- Membership in the open Bernstein ellipse. -/
theorem mem_bernsteinEllipse {ρ : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ := by
  unfold bernsteinEllipse
  exact Iff.rfl

/-- The sum of distances to the two foci of a complex cosine is twice the
hyperbolic cosine of its imaginary argument. -/
theorem complex_cos_focal_distance (z : ℂ) :
    ‖Complex.cos z - 1‖ + ‖Complex.cos z + 1‖ = 2 * Real.cosh z.im := by
  let w := Complex.exp (z * Complex.I)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hc : Complex.cos z = (w + w⁻¹) / 2 := by
    rw [Complex.cos, neg_mul, Complex.exp_neg]
  have hsub : Complex.cos z - 1 = (w - 1) ^ 2 / (2 * w) := by
    rw [hc]
    field_simp [hw]
    ring
  have hadd : Complex.cos z + 1 = (w + 1) ^ 2 / (2 * w) := by
    rw [hc]
    field_simp [hw]
    ring
  have hn : ‖w‖ = Real.exp (-z.im) := by
    simp only [w, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_sub]
  calc
    _ = (‖w + 1‖ ^ 2 + ‖w - 1‖ ^ 2) / (2 * ‖w‖) := by
      rw [hadd, hsub, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat,
        ← add_div, add_comm (‖w - 1‖ ^ 2)]
    _ = ‖w‖ + ‖w‖⁻¹ := by
      rw [parallelogram_law_with_norm ℂ, norm_one, one_pow]
      field_simp
    _ = _ := by rw [hn, Real.cosh_eq, Real.exp_neg, inv_inv]; ring

/-- An open horizontal strip of half-width `log ρ` maps into the Bernstein ellipse under cosine. -/
theorem complex_cos_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : |z.im| < Real.log ρ) : Complex.cos z ∈ bernsteinEllipse ρ := by
  rw [mem_bernsteinEllipse, complex_cos_focal_distance]
  have hlog := Real.log_pos hρ
  calc
    _ < 2 * Real.cosh (Real.log ρ) := mul_lt_mul_of_pos_left
      (Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos hlog])) (by norm_num)
    _ = _ := by rw [Real.cosh_log (by positivity)]; ring

/-- **Gap 10.9.** Geometrically decaying uniform polynomial errors give an analytic
extension to the open Bernstein ellipse. -/
theorem exists_analyticOnNhd_of_geometric_polyApprox (f : ℝ → ℂ) {ρ M : ℝ}
    (hρ : 1 < ρ) (hM : 0 ≤ M) (p : ℕ → ℂ[X]) (hdeg : ∀ n, (p n).natDegree ≤ n)
    (happrox : ∀ n x, x ∈ Icc (-1 : ℝ) 1 → ‖f x - (p n).eval (x : ℂ)‖ ≤ M / ρ ^ n) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (bernsteinEllipse ρ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, g x = f x := by
  sorry

/-- The Fourier coefficient of the cosine pullback is the normalized cosine
moment over half the period. -/
private theorem fourierCoeffOn_cos_eq_half_period {f : ℂ → ℂ}
    (hf : Continuous (fun t : ℝ ↦ f (Real.cos t))) (k : ℕ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f (Real.cos t)) k =
      (1 / Real.pi : ℝ) •
        ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t) := by
  let T := 2 * Real.pi
  let E (t : ℝ) : ℂ := Complex.exp (-(k : ℂ) * t * Complex.I) * f (Real.cos t)
  have hE : Continuous E := ((Complex.continuous_exp.comp (by fun_prop)).mul hf)
  have hT (t : ℝ) : fourier (-(k : ℤ)) (t : AddCircle T) • f (Real.cos t) = E t := by
    rw [fourier_coe_apply]
    simp only [E, smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    congr 2
    dsimp only [T]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have href (t : ℝ) : E (T - t) + E t =
      (2 : ℝ) • (Real.cos ((k : ℝ) * t) • f (Real.cos t)) := by
    have harg : -(k : ℂ) * ((T - t : ℝ) : ℂ) * Complex.I =
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (k : ℂ) * t * Complex.I := by
      dsimp only [T]
      push_cast
      ring
    have hcos : Real.cos (T - t) = Real.cos t := by
      dsimp only [T]
      rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
    dsimp only [E]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, hcos,
      ← add_mul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_mul,
      Complex.ofReal_natCast, neg_mul]
    simpa only [neg_mul] using
      congrArg (· * f (Complex.cos t)) (Complex.two_cos ((k : ℂ) * t)).symm
  have hEc : Continuous (fun t ↦ E (T - t)) :=
    hE.comp (continuous_const.sub continuous_id)
  have hI : (∫ t in Real.pi..T, E t) = ∫ t in (0 : ℝ)..Real.pi, E (T - t) := by
    have hhalf : T - Real.pi = Real.pi := by dsimp only [T]; ring
    simpa only [hhalf, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (f := E) (a := 0) (b := Real.pi) T).symm
  rw [fourierCoeffOn_eq_integral, sub_zero]
  -- Identify the full-period integrand, then reflect its second half.
  change (1 / T : ℝ) • (∫ t in (0 : ℝ)..T, fourier (-(k : ℤ)) (t : AddCircle T) •
    f (Real.cos t)) = _
  simp_rw [hT]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable 0 Real.pi)
    (hE.intervalIntegrable Real.pi T), hI, add_comm,
    ← intervalIntegral.integral_add (hEc.intervalIntegrable 0 Real.pi)
      (hE.intervalIntegrable 0 Real.pi)]
  simp_rw [href, intervalIntegral.integral_smul, smul_smul]
  congr 1
  dsimp only [T]
  field_simp [Real.pi_ne_zero]

/-- **Gap 10.11.** Chebyshev coefficients decay geometrically for holomorphic
functions bounded on the open Bernstein ellipse. -/
theorem norm_chebyshevCoeff_le_of_analyticOnEllipse (f : ℂ → ℂ) {ρ M : ℝ}
    (hρ : 1 < ρ) (hf : AnalyticOnNhd ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) :
    let c := ((if k = 0 then 1 else 2) / Real.pi : ℝ) •
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t)
    ‖c‖ ≤ (if k = 0 then 1 else 2) * M / ρ ^ k := by
  let a := Real.log ρ
  have ha : 0 < a := Real.log_pos hρ
  let g (z : ℂ) := f (Complex.cos z)
  have hmaps : MapsTo Complex.cos {z : ℂ | |z.im| < a} (bernsteinEllipse ρ) :=
    fun _ hz ↦ complex_cos_mem_bernsteinEllipse hρ hz
  have hg : AnalyticOnNhd ℂ g {z | |z.im| < a} :=
    hf.comp Complex.analyticOnNhd_cos hmaps
  have hper : Function.Periodic (fun t : ℝ ↦ g t) (2 * Real.pi) := by
    intro t
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.cos_add_two_pi]
  have hcont : Continuous (fun t : ℝ ↦ f (Real.cos t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hgt : AnalyticAt ℂ g t := hg _ (by simpa only [mem_ofPred_eq, Complex.ofReal_im, abs_zero])
    simpa only [Function.comp_def, g, ← Complex.ofReal_cos] using hgt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  -- The strip Fourier bound uses the full open-strip width.
  have hb := norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip ha hg
    (fun z hz ↦ hM _ (hmaps hz)) hper (k : ℤ)
  have he : Real.exp (-(a * |((k : ℤ) : ℝ)|)) = (ρ ^ k)⁻¹ := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), mul_comm, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hc : ‖(1 / Real.pi : ℝ) •
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t)‖ ≤ M / ρ ^ k := by
    rw [← fourierCoeffOn_cos_eq_half_period hcont k]
    simpa only [g, ← Complex.ofReal_cos, he, ← div_eq_mul_inv] using hb
  let d : ℝ := if k = 0 then 1 else 2
  have hd : 0 ≤ d := by dsimp only [d]; split_ifs <;> norm_num
  -- Extract the nonnegative normalization factor from the norm.
  change ‖(d / Real.pi : ℝ) • _‖ ≤ d * M / ρ ^ k
  rw [div_eq_mul_one_div, ← smul_smul, norm_smul, Real.norm_of_nonneg hd]
  calc
    _ ≤ d * (M / ρ ^ k) := mul_le_mul_of_nonneg_left hc hd
    _ = _ := by ring

/-- Chebyshev--Lobatto nodes of degree $n$. Interpolation uses positive degree; for `n = 0`
the single node is `Real.cos 0 = 1`, by the junk value of division by zero. -/
def chebyshevNodes (n : ℕ) (j : Fin (n + 1)) : ℝ := Real.cos (j.val * Real.pi / n)

/-- The defining formula for the Chebyshev--Lobatto nodes. -/
theorem chebyshevNodes_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodes n j = Real.cos (j.val * Real.pi / n) := by
  unfold chebyshevNodes
  rfl

/-- The parameter interval for the cosine mesh. -/
private theorem chebyshevNodeAngle_mem_Icc {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    (j.val : ℝ) * Real.pi / n ∈ Icc 0 Real.pi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨by positivity, (div_le_iff₀ hn').mpr (by
    rw [mul_comm Real.pi]
    gcongr)⟩

/-- Distinct indices in the Chebyshev–Lobatto mesh give distinct nodes. -/
private theorem injective_chebyshevNodes {n : ℕ} (hn : 0 < n) :
    Function.Injective (chebyshevNodes n) := by
  intro i j hij
  have h := Real.strictAntiOn_cos.injOn (chebyshevNodeAngle_mem_Icc hn i)
    (chebyshevNodeAngle_mem_Icc hn j) hij
  apply Fin.ext
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' := mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hn').mp h)
  exact_mod_cast h'

/-- The Chebyshev polynomial product with the two interval endpoints adjoined as roots. -/
private def chebyshevLobattoPolynomial (n : ℕ) : ℝ[X] :=
  (X ^ 2 - 1) * Chebyshev.U ℝ ((n : ℤ) - 1)

private theorem chebyshevNodes_eq_one_of_val_eq_zero {n : ℕ} {j : Fin (n + 1)}
    (hj : j.val = 0) : chebyshevNodes n j = 1 := by
  simp only [chebyshevNodes, hj, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]

private theorem chebyshevNodes_eq_neg_one_of_val_eq_degree {n : ℕ} (hn : 0 < n)
    {j : Fin (n + 1)} (hj : j.val = n) : chebyshevNodes n j = -1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [chebyshevNodes, hj, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn', Real.cos_pi]

private theorem chebyshevU_eval_chebyshevNodes_eq_zero {n : ℕ} (hn : 0 < n)
    (j : Fin (n + 1)) (hj₀ : j.val ≠ 0) (hj₁ : j.val ≠ n) :
    (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (chebyshevNodes n j) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let θ := (j.val : ℝ) * Real.pi / n
  have hθ₀ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ < Real.pi := by
    apply (div_lt_iff₀ hn').mpr
    have hj : (j.val : ℝ) < n := by exact_mod_cast lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj₁
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right hj Real.pi_pos
  have h := Chebyshev.U_real_cos θ ((n : ℤ) - 1)
  have harg : (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = n := by push_cast; ring
  have hθ : (n : ℝ) * θ = (j.val : ℝ) * Real.pi := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn'.ne'
  rw [harg, hθ, Real.sin_nat_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₁).ne'

/-- The Lobatto product vanishes at each mesh node. -/
private theorem eval_chebyshevLobattoPolynomial (n : ℕ) (hn : 0 < n) (j : Fin (n + 1)) :
    (chebyshevLobattoPolynomial n).eval (chebyshevNodes n j) = 0 := by
  simp only [chebyshevLobattoPolynomial, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  by_cases h₀ : j.val = 0
  · simp only [chebyshevNodes_eq_one_of_val_eq_zero h₀, one_pow, sub_self, zero_mul]
  by_cases h₁ : j.val = n
  · simp only [chebyshevNodes_eq_neg_one_of_val_eq_degree hn h₁, neg_one_sq, sub_self, zero_mul]
  rw [chebyshevU_eval_chebyshevNodes_eq_zero hn j h₀ h₁, mul_zero]

/-- The derivative at a Lobatto node has the usual endpoint factor of two. -/
private theorem eval_derivative_chebyshevLobattoPolynomial {n : ℕ} (hn : 0 < n)
    (j : Fin (n + 1)) :
    (derivative (chebyshevLobattoPolynomial n)).eval (chebyshevNodes n j) =
      n * (-1 : ℝ) ^ j.val * (if j.val = 0 ∨ j.val = n then 2 else 1) := by
  have h := Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) ((n : ℤ) - 1)
  have hi : (n : ℤ) - 1 + 1 = n := by omega
  have hcoef : (((n : ℤ) - 1 : ℤ) : ℝ[X]) + 1 = C (n : ℝ) := by
    push_cast
    simp only [C_eq_natCast]
    ring
  rw [hi, hcoef] at h
  have hD : derivative (chebyshevLobattoPolynomial n) =
      X * Chebyshev.U ℝ ((n : ℤ) - 1) + C (n : ℝ) * Chebyshev.T ℝ n := by
    simp only [chebyshevLobattoPolynomial, derivative_mul, derivative_sub, derivative_X_pow,
      derivative_one, sub_zero, Nat.cast_ofNat, C_ofNat]
    linear_combination -h
  rw [hD, eval_add, eval_mul, eval_mul, eval_X, eval_C]
  have ht : (Chebyshev.T ℝ n).eval (chebyshevNodes n j) = (-1 : ℝ) ^ j.val := by
    rw [chebyshevNodes, Chebyshev.eval_T_real_cos_int_mul_pi_div hn.ne', Int.cast_negOnePow_natCast]
  rw [ht]
  have hindex : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  by_cases h₀ : j.val = 0
  · rw [chebyshevNodes_eq_one_of_val_eq_zero h₀, Chebyshev.U_eval_one,
      ite_eq_left (Or.inl h₀), h₀, pow_zero, mul_one, one_mul]
    push_cast
    ring
  by_cases h₁ : j.val = n
  · rw [chebyshevNodes_eq_neg_one_of_val_eq_degree hn h₁, hindex,
      Chebyshev.U_eval_neg_one, Int.cast_negOnePow_natCast, ite_eq_left (Or.inr h₁), h₁]
    have hN : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    have hp : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := calc
      _ = (-1 : ℝ) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := pow_succ _ _
    rw [Int.cast_natCast, hN, hp]
    ring
  rw [chebyshevU_eval_chebyshevNodes_eq_zero hn j h₀ h₁, mul_zero, zero_add,
    ite_eq_right (not_or.mpr ⟨h₀, h₁⟩), mul_one]

/-- Chebyshev–Lobatto nodal weights agree with the explicit alternating weights up to a
common nonzero factor. -/
private theorem exists_nodalWeight_chebyshevNodes_eq_mul {n : ℕ} (hn : 0 < n) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ j : Fin (n + 1),
      Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j =
        a * ((-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)) := by
  let P := chebyshevLobattoPolynomial n
  let Q := Lagrange.nodal Finset.univ (chebyshevNodes n)
  have hi : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hdeg : P.degree = (n + 1 : ℕ) := by
    dsimp only [P, chebyshevLobattoPolynomial]
    rw [degree_mul, hi, Chebyshev.degree_U_natCast, ← C_1, degree_X_pow_sub_C two_pos]
    norm_cast
    omega
  have hP : P ≠ 0 := degree_ne_bot.mp (hdeg ▸ WithBot.coe_ne_bot)
  let d := P.leadingCoeff
  have hd : d ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hQdeg : Q.degree = (n + 1 : ℕ) := by
    simp only [Q, Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
  have hscaled : P = C d * Q := by
    apply eq_of_degree_le_of_eval_index_eq (v := chebyshevNodes n) Finset.univ
      (injective_chebyshevNodes hn).injOn
    · rw [hdeg, Finset.card_univ, Fintype.card_fin]
    · rw [degree_C_mul hd, hdeg, hQdeg]
    · rw [leadingCoeff_mul_monic (show Q.Monic from Lagrange.nodal_monic), leadingCoeff_C]
    · intro j hj
      rw [eval_mul, eval_C, Lagrange.eval_nodal_at_node hj, mul_zero]
      exact eval_chebyshevLobattoPolynomial n hn j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨d / n, div_ne_zero hd hn', fun j ↦ ?_⟩
  let e : ℝ := if j.val = 0 ∨ j.val = n then 2 else 1
  have he : e ≠ 0 := by dsimp only [e]; split_ifs <;> norm_num
  have hv : (derivative P).eval (chebyshevNodes n j) = n * (-1 : ℝ) ^ j.val * e :=
    eval_derivative_chebyshevLobattoPolynomial hn j
  have hder : d * (derivative Q).eval (chebyshevNodes n j) = n * (-1 : ℝ) ^ j.val * e := by
    simpa only [hscaled, derivative_C_mul, eval_mul, eval_C] using hv
  have hsign : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hden : (derivative Q).eval (chebyshevNodes n j) ≠ 0 := by
    rw [← mul_ne_zero_iff_left hd, hder]
    exact mul_ne_zero (mul_ne_zero hn' (pow_ne_zero _ (by norm_num))) he
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]
  change ((derivative Q).eval (chebyshevNodes n j))⁻¹ = d / n * ((-1 : ℝ) ^ j.val / e)
  field_simp
  linear_combination -((-1 : ℝ) ^ j.val) * hder - (n : ℝ) * e * hsign

/-- **Synopsis 10.12.** Explicit Chebyshev barycentric weights evaluate the interpolant
away from the nodes. -/
theorem eval_lagrange_chebyshevNodes_eq_barycentric {n : ℕ} (hn : 0 < n)
    (y : Fin (n + 1) → ℝ) (x : ℝ) (hx : ∀ j, x ≠ chebyshevNodes n j) :
    let w := fun j : Fin (n + 1) ↦
      (-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)
    (Lagrange.interpolate Finset.univ (chebyshevNodes n) y).eval x =
      (∑ j, w j * y j / (x - chebyshevNodes n j)) /
        ∑ j, w j / (x - chebyshevNodes n j) := by
  dsimp only
  let w (j : Fin (n + 1)) :=
    (-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)
  obtain ⟨a, ha, hw⟩ := exists_nodalWeight_chebyshevNodes_eq_mul hn
  rw [Lagrange.eval_interpolate_not_at_node' y (injective_chebyshevNodes hn).injOn (fun i _ ↦ hx i)]
  have hnum :
      (∑ j, Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j *
        (x - chebyshevNodes n j)⁻¹ * y j) =
        a * ∑ j, w j * y j / (x - chebyshevNodes n j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw j]
    simp only [w, div_eq_mul_inv]
    ring
  have hden :
      (∑ j, Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j *
        (x - chebyshevNodes n j)⁻¹) =
        a * ∑ j, w j / (x - chebyshevNodes n j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [hw j, w, div_eq_mul_inv, mul_assoc]
  rw [hnum, hden, mul_div_mul_left _ _ ha]

end NASC
