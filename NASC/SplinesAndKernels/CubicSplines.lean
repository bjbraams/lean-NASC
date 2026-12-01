/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import NASC.Support.Analysis

/-!
# Cubic splines

Cubic spline curvature identities and derivative errors for complete spline interpolation.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix InnerProductSpace Interval ContDiff

/-- A cubic spline is twice continuously differentiable and has cubic pieces on the mesh. -/
def IsCubicSpline {n : ℕ} (t : Fin (n + 1) → ℝ) (s : ℝ → ℝ) : Prop := ContDiff ℝ 2 s ∧
    ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ x ∈ Icc (t i.castSucc) (t i.succ), s x = p.eval x

/-- The defining property of `IsCubicSpline`. -/
theorem isCubicSpline_iff {n : ℕ} (t : Fin (n + 1) → ℝ) (s : ℝ → ℝ) :
    IsCubicSpline t s ↔ ContDiff ℝ 2 s ∧ ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), s x = p.eval x :=
  Iff.rfl

/-- Where a twice continuously differentiable function agrees with a polynomial
on a nondegenerate closed interval, their second derivatives agree at the endpoints as well. -/
private theorem cubicPiece_iteratedDeriv_two_eq {a b : ℝ} (hab : a < b)
    {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s) (p : ℝ[X])
    (heq : EqOn s (fun x ↦ p.eval x) (Icc a b)) :
    EqOn (iteratedDeriv 2 s) (fun x ↦ p.derivative.derivative.eval x) (Icc a b) := by
  intro x hx
  have hdiff := uniqueDiffOn_Icc hab
  have he := iteratedDerivWithin_congr (n := 2) heq hx
  have hp : ContDiff ℝ 2 (fun y ↦ p.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 2
  rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hs.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv hdiff hp.contDiffAt hx] at he
  rw [he, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [funext (fun y ↦ p.deriv (x := y)), Polynomial.deriv]

/-- Twice integrating by parts on one cubic cell leaves its endpoint
contribution when the interpolation defect vanishes at both ends. -/
private theorem integral_cubicPiece_curvature_mul_defect {a b : ℝ} (hab : a < b)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : ContDiff ℝ 2 s) (p : ℝ[X])
    (hp : p.natDegree ≤ 3) (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    (ha : s a = f a) (hb : s b = f b) :
    (∫ x in a..b, (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x) =
      (deriv f b - deriv s b) * iteratedDeriv 2 s b -
        (deriv f a - deriv s a) * iteratedDeriv 2 s a := by
  let q := p.derivative.derivative
  let c := q.derivative.coeff 0
  have hq : q.derivative.natDegree ≤ 0 := (natDegree_derivative_le _).trans (by
      have h₀ := natDegree_derivative_le p
      have h₁ := natDegree_derivative_le p.derivative
      dsimp only [q]
      omega)
  have hc : q.derivative = C c := eq_C_of_natDegree_le_zero hq
  have hpiece (x : ℝ) (hx : x ∈ Icc a b) : iteratedDeriv 2 s x = q.eval x :=
    cubicPiece_iteratedDeriv_two_eq hab hs p heq hx
  have hq' (x : ℝ) : HasDerivAt (fun y ↦ q.eval y) c x := by
    simpa only [hc, eval_C] using q.hasDerivAt x
  have hf₀ := hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hs₀ := hs.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hf₁ : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hs₁ : Differentiable ℝ (deriv s) := by
    simpa only [iteratedDeriv_one] using hs.differentiable_iteratedDeriv 1 (by norm_num)
  have hg₁ (x : ℝ) : HasDerivAt (fun y ↦ f y - s y) (deriv f x - deriv s x) x :=
    (hf₀ x).hasDerivAt.sub (hs₀ x).hasDerivAt
  have hg₂ (x : ℝ) : HasDerivAt (fun y ↦ deriv f y - deriv s y)
      (iteratedDeriv 2 f x - iteratedDeriv 2 s x) x := by
    simpa only [Pi.sub_def, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
      (hf₁ x).hasDerivAt.sub (hs₁ x).hasDerivAt
  have hqc : Continuous (fun x ↦ q.eval x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hq' x).continuousAt
  have h₁ : IntervalIntegrable (fun x ↦ deriv f x - deriv s x) volume a b :=
    (hf₁.continuous.sub hs₁.continuous).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun x ↦ iteratedDeriv 2 f x - iteratedDeriv 2 s x) volume a b :=
    ((hf.continuous_iteratedDeriv 2 le_rfl).sub
      (hs.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable a b
  -- Apply Mathlib's integration-by-parts identity to the derivative defect.
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ ↦ hg₂ x) (fun x _ ↦ hq' x) h₂ (continuous_const.intervalIntegrable a b)
  have hzero : (∫ x in a..b, (deriv f x - deriv s x) * c) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg₁ x) h₁, ha, hb]
    simp only [sub_self, zero_mul]
  rw [intervalIntegral.integral_add (h₂.mul_continuousOn hqc.continuousOn)
    (h₁.mul_continuousOn continuous_const.continuousOn), hzero, add_zero] at hparts
  rw [← hpiece a (left_mem_Icc.mpr hab.le), ← hpiece b (right_mem_Icc.mpr hab.le)] at hparts
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans hparts
  rw [hpiece x (uIcc_of_le hab.le ▸ hx)]

/-- The curvature of a natural spline is orthogonal to the curvature of every
interpolation defect. -/
private theorem integral_cubicSpline_curvature_mul_defect_eq_zero {n : ℕ}
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : IsCubicSpline t s)
    (hvals : ∀ i, s (t i) = f (t i)) (ha : iteratedDeriv 2 s (t 0) = 0)
    (hb : iteratedDeriv 2 s (t (Fin.last n)) = 0) :
    (∫ x in t 0..t (Fin.last n),
      (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x) = 0 := by
  let A (i : ℕ) := t ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let G (x : ℝ) := (deriv f x - deriv s x) * iteratedDeriv 2 s x
  let F (x : ℝ) := (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x
  have hcont : Continuous F := ((hf.continuous_iteratedDeriv 2 le_rfl).sub
    (hs.1.continuous_iteratedDeriv 2 le_rfl)).mul (hs.1.continuous_iteratedDeriv 2 le_rfl)
  have hcell (i : ℕ) (hi : i < n) : (∫ x in A i..A (i + 1), F x) = G (A (i + 1)) - G (A i) := by
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨p, hp, he⟩ := hs.2 j
    have hcell := integral_cubicPiece_curvature_mul_defect (ht j.castSucc_lt_succ)
      hf hs.1 p hp he (hvals j.castSucc) (hvals j.succ)
    -- Both adjacent natural indices lie within the mesh index range.
    have hA : A i = t j.castSucc := by simp only [A, min_eq_left hi.le, j]; rfl
    have hA' : A (i + 1) = t j.succ := by
      simp only [A, min_eq_left (Nat.succ_le_of_lt hi), j]
      rfl
    simpa only [F, G, hA, hA'] using hcell
  have hA₀ : A 0 = t 0 := by simp only [A, zero_min]; rfl
  have hAₙ : A n = t (Fin.last n) := by simp only [A, min_self]; rfl
  calc
    _ = ∑ i ∈ Finset.range n, ∫ x in A i..A (i + 1), F x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦
        hcont.intervalIntegrable (A i) (A (i + 1))), hA₀, hAₙ]
    _ = G (A n) - G (A 0) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ hcell i (Finset.mem_range.mp hi)),
        Finset.sum_range_sub (fun i ↦ G (A i))]
    _ = 0 := by simp only [hA₀, hAₙ, G, ha, hb, mul_zero, sub_zero]

/-- **Gap 11.6.** The natural interpolating cubic spline minimizes `∫ (s'')²`.
The energy identity quantifies the difference from any `C²` interpolant `f`. -/
theorem cubicSpline_curvature_identity {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : IsCubicSpline t s) (hvals : ∀ i, s (t i) = f (t i))
    (ha : iteratedDeriv 2 s (t 0) = 0) (hb : iteratedDeriv 2 s (t (Fin.last n)) = 0) :
    let a := t 0
    let b := t (Fin.last n)
    (∫ x in a..b, (iteratedDeriv 2 f x - iteratedDeriv 2 s x) ^ 2) =
      (∫ x in a..b, iteratedDeriv 2 f x ^ 2) - (∫ x in a..b, iteratedDeriv 2 s x ^ 2) := by
  dsimp only
  let a := t 0
  let b := t (Fin.last n)
  let u := iteratedDeriv 2 f
  let v := iteratedDeriv 2 s
  have hu : Continuous u := hf.continuous_iteratedDeriv 2 le_rfl
  have hv : Continuous v := hs.1.continuous_iteratedDeriv 2 le_rfl
  have hzero : (∫ x in a..b, (u x - v x) * v x) = 0 :=
    integral_cubicSpline_curvature_mul_defect_eq_zero t ht hf hs hvals ha hb
  have he (x : ℝ) : (u x - v x) ^ 2 = (u x ^ 2 - v x ^ 2) - 2 * ((u x - v x) * v x) := by ring
  -- Expand the square and use the curvature orthogonality.
  change (∫ x in a..b, (u x - v x) ^ 2) = _
  simp_rw [he]
  have hu₂ : Continuous (fun x ↦ u x ^ 2) := by fun_prop
  have hv₂ : Continuous (fun x ↦ v x ^ 2) := by fun_prop
  have hA : IntervalIntegrable (fun x ↦ u x ^ 2 - v x ^ 2) volume a b :=
    (hu₂.sub hv₂).intervalIntegrable a b
  have hB : IntervalIntegrable (fun x ↦ 2 * ((u x - v x) * v x)) volume a b :=
    ((hu.sub hv).mul hv).intervalIntegrable a b |>.const_mul 2
  rw [intervalIntegral.integral_sub hA hB,
    intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero,
    intervalIntegral.integral_sub (hu₂.intervalIntegrable a b)
      (hv₂.intervalIntegrable a b)]
private theorem factorial_mul_taylor_coeff (p : ℝ[X]) (k : ℕ) (a : ℝ) :
    (k.factorial : ℝ) * (p.taylor a).coeff k = (derivative^[k] p).eval a := by
  rw [taylor_coeff]
  have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) p
  rw [LinearMap.smul_apply] at h
  have he := congrArg (eval a) h
  rwa [eval_smul, nsmul_eq_mul] at he
private theorem eval_add_of_natDegree_le_one (p : ℝ[X]) (hp : p.natDegree ≤ 1) (a δ : ℝ) :
    p.eval (a + δ) = p.eval a + p.derivative.eval a * δ := by
  have hdeg : (p.taylor a).natDegree < 2 := by
    rw [natDegree_taylor]
    exact lt_of_le_of_lt hp (by norm_num)
  have h := eval_eq_sum_range' hdeg δ
  rw [taylor_eval, add_comm δ a] at h
  simpa [Finset.sum_range_succ, taylor_coeff_zero, taylor_coeff_one, pow_one, pow_zero,
    mul_one] using h
private theorem natDegree_second_derivative_le_one (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    p.derivative.derivative.natDegree ≤ 1 := by
  have h₁ : p.derivative.natDegree ≤ p.natDegree - 1 := natDegree_derivative_le _
  have h₂ : p.derivative.derivative.natDegree ≤ p.derivative.natDegree - 1 :=
    natDegree_derivative_le _
  omega
private theorem eval_eq_line (p : ℝ[X]) (hp : p.natDegree ≤ 1) {a b y : ℝ} (hab : a ≠ b) :
    p.eval y = ((b - y) * p.eval a + (y - a) * p.eval b) / (b - a) := by
  have hy := eval_add_of_natDegree_le_one p hp a (y - a)
  have hb := eval_add_of_natDegree_le_one p hp a (b - a)
  have hy' : p.eval y = p.eval a + p.derivative.eval a * (y - a) := by
    simpa [add_sub_cancel] using hy
  have hb' : p.eval b = p.eval a + p.derivative.eval a * (b - a) := by
    simpa [add_sub_cancel] using hb
  rw [hy']
  have hder : p.derivative.eval a = (p.eval b - p.eval a) / (b - a) := by
    apply (eq_div_iff (sub_ne_zero.mpr hab.symm)).mpr
    linarith only [hb']
  rw [hder]
  field_simp
  ring
private theorem cubic_deriv_left (p : ℝ[X]) (hp : p.natDegree ≤ 3) {a b : ℝ} (hab : a < b) :
    p.derivative.eval a = (p.eval b - p.eval a) / (b - a) -
        (b - a) / 3 * p.derivative.derivative.eval a -
        (b - a) / 6 * p.derivative.derivative.eval b := by
  set δ : ℝ := b - a
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hab.ne'
  let q := p.taylor a
  have hdeg : q.natDegree < 4 := by
    dsimp only [q]
    rw [natDegree_taylor]
    exact lt_of_le_of_lt hp (by norm_num)
  have hbδ : δ + a = b := by dsimp only [δ]; ring
  have hsum : p.eval b = q.coeff 0 + q.coeff 1 * δ + q.coeff 2 * δ ^ 2 + q.coeff 3 * δ ^ 3 := by
    have h := eval_eq_sum_range' hdeg δ
    rw [← hbδ, ← taylor_eval]
    simpa [q, Finset.sum_range_succ, pow_zero, pow_one] using h
  have hc0 : q.coeff 0 = p.eval a := by simp [q]
  have hc1 : q.coeff 1 = p.derivative.eval a := by simp [q]
  have hc2 : q.coeff 2 = p.derivative.derivative.eval a / 2 := by
    have h := factorial_mul_taylor_coeff p 2 a
    have hfac : (2 : ℕ).factorial = 2 := by decide
    have h2 : (2 : ℝ) * q.coeff 2 = p.derivative.derivative.eval a := by
      simpa [q, hfac, Function.iterate_succ, Function.comp_apply] using h
    exact (eq_div_iff (by norm_num)).mpr (by linarith only [h2])
  have hc3 : q.coeff 3 = (derivative^[3] p).eval a / 6 := by
    have h := factorial_mul_taylor_coeff p 3 a
    have hfac : (3 : ℕ).factorial = 6 := by decide
    have h3 : (6 : ℝ) * q.coeff 3 = (derivative^[3] p).eval a := by simpa [q, hfac] using h
    exact (eq_div_iff (by norm_num)).mpr (by linarith only [h3])
  have hrb : p.derivative.derivative.eval b =
      p.derivative.derivative.eval a + (derivative^[3] p).eval a * δ := by
    have hiter : derivative^[3] p = p.derivative.derivative.derivative := by
      simp [Function.iterate_succ]
    rw [hiter]
    have hr := eval_add_of_natDegree_le_one p.derivative.derivative
      (natDegree_second_derivative_le_one p hp) a δ
    simpa [δ, add_comm] using hr
  rw [hsum, hc0, hc1, hc2, hc3, hrb]
  field_simp
  ring
private theorem cubic_deriv_right (p : ℝ[X]) (hp : p.natDegree ≤ 3) {a b : ℝ} (hab : a < b) :
    p.derivative.eval b = (p.eval b - p.eval a) / (b - a) +
        (b - a) / 6 * p.derivative.derivative.eval a +
        (b - a) / 3 * p.derivative.derivative.eval b := by
  let r : ℝ[X] := C (a + b) - X
  have hr_eq : r = -(X - C (a + b)) := by simp [r]
  have hr1 : r.natDegree = 1 := by rw [hr_eq, natDegree_neg, natDegree_X_sub_C]
  let q := p.comp r
  have hq : q.natDegree ≤ 3 := by
    calc
      q.natDegree ≤ p.natDegree * r.natDegree := natDegree_comp_le
      _ = p.natDegree := by rw [hr1, mul_one]
      _ ≤ 3 := hp
  have hr_eval (y : ℝ) : r.eval y = a + b - y := by simp [r]
  have hq_eval (y : ℝ) : q.eval y = p.eval (a + b - y) := by simp [q, eval_comp, hr_eval]
  have hrder : r.derivative = -1 := by simp [r]
  have hqder (y : ℝ) : q.derivative.eval y = -p.derivative.eval (a + b - y) := by
    unfold q
    rw [derivative_comp, eval_mul, hrder, eval_comp, hr_eval]
    simp
  have hqder2 : q.derivative.derivative = p.derivative.derivative.comp r := by
    have hqd : q.derivative = (-1 : ℝ[X]) * p.derivative.comp r := by
      unfold q
      rw [derivative_comp, hrder]
    rw [hqd, derivative_mul, derivative_comp, hrder]
    simp
  have hqdd (y : ℝ) : q.derivative.derivative.eval y =
      p.derivative.derivative.eval (a + b - y) := by
    rw [hqder2, eval_comp, hr_eval]
  have hleft := cubic_deriv_left q hq hab
  rw [hqder, hq_eval, hq_eval, hqdd, hqdd] at hleft
  have hab1 : a + b - a = b := by ring
  have hab2 : a + b - b = a := by ring
  simp only [hab1, hab2] at hleft
  linear_combination -hleft
private theorem cubicPiece_iteratedDeriv_eq {a b : ℝ} (hab : a < b) {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (p : ℝ[X]) (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    {k : ℕ} (hk : k ≤ 2) :
    EqOn (iteratedDeriv k s) (fun x ↦ (derivative^[k] p).eval x) (Icc a b) := by
  intro x hx
  have hdiff := uniqueDiffOn_Icc hab
  have he := iteratedDerivWithin_congr (n := k) heq hx
  have hp : ContDiff ℝ k (fun y ↦ p.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) k
  have hs' : ContDiff ℝ k s := hs.of_le (by exact_mod_cast hk)
  rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hs'.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv hdiff hp.contDiffAt hx] at he
  rw [he, iteratedDeriv_polynomial_eval]
private theorem contDiff_iteratedDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (iteratedDeriv 2 f) := by
  have h3 : ContDiff ℝ 3 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : ContDiff ℝ 2 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp h3).2.2
  simpa [iteratedDeriv_succ', iteratedDeriv_one] using h2
private theorem taylorWithinEval_order1 (f : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) :
    taylorWithinEval f 1 s a b = f a + iteratedDerivWithin 1 f s a * (b - a) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval]
  simp [smul_eq_mul, Nat.factorial_zero]
  ring
private theorem taylorWithinEval_order3 (f : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) :
    taylorWithinEval f 3 s a b = f a + iteratedDerivWithin 1 f s a * (b - a) +
        iteratedDerivWithin 2 f s a * (b - a) ^ 2 / 2 +
        iteratedDerivWithin 3 f s a * (b - a) ^ 3 / 6 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_order1]
  simp [smul_eq_mul, Nat.factorial_one, Nat.factorial_two]
  ring
private theorem abs_taylor_order3 {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≠ b) (hf : ContDiff ℝ 4 f)
    (hM : ∀ x ∈ uIcc a b, |iteratedDeriv 4 f x| ≤ M) :
    |f b - (f a + deriv f a * (b - a) + iteratedDeriv 2 f a * (b - a) ^ 2 / 2 +
        iteratedDeriv 3 f a * (b - a) ^ 3 / 6)| ≤ M * |b - a| ^ 4 / 24 := by
  obtain ⟨ξ, hξ, hξe⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hab hf.contDiffOn
  rw [taylorWithinEval_order3] at hξe
  have hwithin {k : ℕ} (hk : k ≤ 4) : iteratedDerivWithin k f (uIcc a b) a = iteratedDeriv k f a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab)
      (hf.of_le (by exact_mod_cast hk)).contDiffAt left_mem_uIcc
  rw [hwithin (by norm_num), hwithin (by norm_num), hwithin (by norm_num), iteratedDeriv_one] at hξe
  have hn : (3 + 1) = 4 := by norm_num
  rw [hn] at hξe
  have hfac : (4 : ℕ).factorial = 24 := by decide
  rw [hfac] at hξe
  have hξmem : ξ ∈ uIcc a b := ⟨hξ.1.le, hξ.2.le⟩
  calc
    _ = |iteratedDeriv 4 f ξ| * |b - a| ^ 4 / 24 := by
      have h24 : |((24 : ℕ) : ℝ)| = ((24 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have h24' : ((24 : ℕ) : ℝ) = 24 := by norm_num
      rw [hξe, abs_div, abs_mul, abs_pow, h24, h24']
    _ ≤ M * |b - a| ^ 4 / 24 := by gcongr; exact hM ξ hξmem
private theorem abs_secondDeriv_taylor {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≠ b)
    (hf : ContDiff ℝ 4 f) (hM : ∀ x ∈ uIcc a b, |iteratedDeriv 4 f x| ≤ M) :
    |iteratedDeriv 2 f b - (iteratedDeriv 2 f a + iteratedDeriv 3 f a * (b - a))| ≤
      M * |b - a| ^ 2 / 2 := by
  let g := iteratedDeriv 2 f
  have hg : ContDiff ℝ 2 g := contDiff_iteratedDeriv_two hf
  obtain ⟨ξ, hξ, hξe⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hg.contDiffOn
  rw [taylorWithinEval_order1] at hξe
  have hwithin : iteratedDerivWithin 1 g (uIcc a b) a = iteratedDeriv 3 f a := by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab) hg1.contDiffAt
      left_mem_uIcc]
    rw [iteratedDeriv_one]
    unfold g
    rw [← iteratedDeriv_succ]
  rw [hwithin] at hξe
  have h4 : iteratedDeriv 2 g ξ = iteratedDeriv 4 f ξ := by
    simp only [g, iteratedDeriv_eq_iterate]
    exact congrFun (Function.iterate_add_apply deriv 2 2 f).symm ξ
  rw [h4] at hξe
  have hn : (1 + 1) = 2 := by norm_num
  rw [hn] at hξe
  have hfac : (2 : ℕ).factorial = 2 := by decide
  rw [hfac] at hξe
  have hξmem : ξ ∈ uIcc a b := ⟨hξ.1.le, hξ.2.le⟩
  calc
    _ = |iteratedDeriv 4 f ξ| * |b - a| ^ 2 / 2 := by
      have h2 : |((2 : ℕ) : ℝ)| = ((2 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hξe, abs_div, abs_mul, abs_pow, h2, h2']
    _ ≤ M * |b - a| ^ 2 / 2 := by gcongr; exact hM ξ hξmem
private theorem abs_leftMomentDefect_le {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hM : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ M) :
    |((b - a) / 3) * iteratedDeriv 2 f a + ((b - a) / 6) * iteratedDeriv 2 f b -
        ((f b - f a) / (b - a) - deriv f a)| ≤ M * (b - a) ^ 3 / 8 := by
  set δ : ℝ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hMu : ∀ x ∈ uIcc a b, |iteratedDeriv 4 f x| ≤ M := by
    intro x hx
    exact hM x (by rwa [uIcc_of_le hab.le] at hx)
  let R := f b - (f a + deriv f a * δ + iteratedDeriv 2 f a * δ ^ 2 / 2 +
    iteratedDeriv 3 f a * δ ^ 3 / 6)
  let R2 := iteratedDeriv 2 f b - (iteratedDeriv 2 f a + iteratedDeriv 3 f a * δ)
  have hR : |R| ≤ M * δ ^ 4 / 24 := by
    simpa [R, δ, abs_of_pos hδ] using abs_taylor_order3 hab.ne hf hMu
  have hR2 : |R2| ≤ M * δ ^ 2 / 2 := by
    simpa [R2, δ, abs_of_pos hδ] using abs_secondDeriv_taylor hab.ne hf hMu
  have hE : (δ / 3) * iteratedDeriv 2 f a + (δ / 6) * iteratedDeriv 2 f b -
      ((f b - f a) / δ - deriv f a) = δ / 6 * R2 - R / δ := by
    have hfb : f b = f a + deriv f a * δ + iteratedDeriv 2 f a * δ ^ 2 / 2 +
        iteratedDeriv 3 f a * δ ^ 3 / 6 + R := by
      simp only [R]; ring
    have hf2 : iteratedDeriv 2 f b = iteratedDeriv 2 f a + iteratedDeriv 3 f a * δ + R2 := by
      simp only [R2]; ring
    rw [hfb, hf2]
    field_simp
    ring
  rw [hE]
  calc
    |δ / 6 * R2 - R / δ| ≤ |δ / 6 * R2| + |R / δ| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (δ / 6 * R2) (-(R / δ))
    _ = δ / 6 * |R2| + |R| / δ := by
      have h6 : |(6 : ℝ)| = 6 := by norm_num
      rw [abs_mul, abs_div, abs_div, abs_of_pos hδ, h6]
    _ ≤ δ / 6 * (M * δ ^ 2 / 2) + (M * δ ^ 4 / 24) / δ := by gcongr
    _ = M * δ ^ 3 / 8 := by field_simp; ring
private theorem abs_rightMomentDefect_le {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hM : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ M) :
    |((b - a) / 6) * iteratedDeriv 2 f a + ((b - a) / 3) * iteratedDeriv 2 f b -
        (deriv f b - (f b - f a) / (b - a))| ≤ M * (b - a) ^ 3 / 8 := by
  set δ : ℝ := b - a
  let inner : ℝ → ℝ := fun y ↦ a + b - y
  have hinner : ContDiff ℝ 4 inner := by fun_prop
  let g := f ∘ inner
  have hg : ContDiff ℝ 4 g := hf.comp hinner
  have hiter {k : ℕ} (hk : k ≤ 4) (y : ℝ) :
      iteratedDeriv k g y = (-1 : ℝ) ^ k * iteratedDeriv k f (inner y) := by
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast hk)
    have h := iteratedDeriv_comp_add_mul hfk (a + b) (-1) y
    have hfun : (fun s ↦ f ((a + b) + (-1) * s)) = g := by
      ext s
      simp only [g, inner, Function.comp_apply]
      ring
    have hy : (a + b) + (-1) * y = inner y := by simp only [inner]; ring
    rw [hfun, hy] at h
    exact h
  have hMg : ∀ y ∈ Icc a b, |iteratedDeriv 4 g y| ≤ M := by
    intro y hy
    rw [hiter (k := 4) (by norm_num) y]
    have hone : (-1 : ℝ) ^ 4 = 1 := by norm_num
    rw [hone, one_mul]
    exact hM (inner y) ⟨by simp only [inner]; linarith [hy.2],
      by simp only [inner]; linarith [hy.1]⟩
  have hleft := abs_leftMomentDefect_le hab hg hMg
  have h2a := hiter (k := 2) (by norm_num) a
  have h2b := hiter (k := 2) (by norm_num) b
  have h1 := hiter (k := 1) (by norm_num) a
  rw [iteratedDeriv_one] at h1
  rw [h2a, h2b, h1] at hleft
  have hab1 : a + b - a = b := by ring
  have hab2 : a + b - b = a := by ring
  simp only [g, Function.comp_apply, inner, hab1, hab2, pow_two, pow_one] at hleft
  have hbody : (b - a) / 3 * (-1 * -1 * iteratedDeriv 2 f b) +
          (b - a) / 6 * (-1 * -1 * iteratedDeriv 2 f a) -
          ((f a - f b) / (b - a) - -1 * iteratedDeriv 1 f b) =
        δ / 6 * iteratedDeriv 2 f a + δ / 3 * iteratedDeriv 2 f b -
          (deriv f b - (f b - f a) / δ) := by
    rw [iteratedDeriv_one]
    unfold δ
    ring
  rw [hbody] at hleft
  exact hleft
private theorem abs_interiorMomentDefect_le {c α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ x ∈ Icc (c - α) (c + β), |iteratedDeriv 4 f x| ≤ M) :
    |(α / 6) * iteratedDeriv 2 f (c - α) + ((α + β) / 3) * iteratedDeriv 2 f c +
        (β / 6) * iteratedDeriv 2 f (c + β) -
        ((f (c + β) - f c) / β - (f c - f (c - α)) / α)| ≤ M / 8 * (α ^ 3 + β ^ 3) := by
  have hsubL : Icc (c - α) c ⊆ Icc (c - α) (c + β) := Icc_subset_Icc le_rfl (by linarith)
  have hsubR : Icc c (c + β) ⊆ Icc (c - α) (c + β) := Icc_subset_Icc (by linarith) le_rfl
  have hL := abs_rightMomentDefect_le (by linarith : c - α < c) hf
    (fun x hx ↦ hM x (hsubL hx))
  have hR := abs_leftMomentDefect_le (by linarith : c < c + β) hf
    (fun x hx ↦ hM x (hsubR hx))
  have hα' : c - (c - α) = α := by ring
  have hβ' : (c + β) - c = β := by ring
  rw [hα'] at hL
  rw [hβ'] at hR
  have hsum : (α / 6) * iteratedDeriv 2 f (c - α) + ((α + β) / 3) * iteratedDeriv 2 f c +
        (β / 6) * iteratedDeriv 2 f (c + β) -
        ((f (c + β) - f c) / β - (f c - f (c - α)) / α) =
      ((α / 6) * iteratedDeriv 2 f (c - α) + (α / 3) * iteratedDeriv 2 f c -
        (deriv f c - (f c - f (c - α)) / α)) +
      ((β / 3) * iteratedDeriv 2 f c + (β / 6) * iteratedDeriv 2 f (c + β) -
        ((f (c + β) - f c) / β - deriv f c)) := by ring
  rw [hsum]
  calc
    _ ≤ |(α / 6) * iteratedDeriv 2 f (c - α) + (α / 3) * iteratedDeriv 2 f c -
          (deriv f c - (f c - f (c - α)) / α)| +
        |(β / 3) * iteratedDeriv 2 f c + (β / 6) * iteratedDeriv 2 f (c + β) -
          ((f (c + β) - f c) / β - deriv f c)| := abs_add_le _ _
    _ ≤ M * α ^ 3 / 8 + M * β ^ 3 / 8 := by gcongr
    _ = M / 8 * (α ^ 3 + β ^ 3) := by ring
private theorem iteratedDeriv_two_affine (c d : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ c + d * y) = 0 := by
  ext y
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hder : deriv (fun y : ℝ ↦ c + d * y) = fun _ ↦ d := by
    ext t
    rw [deriv_const_add, deriv_const_mul_id]
  rw [hder]
  exact congrFun (deriv_const' d) y
private theorem abs_deriv_sub_le {a b K : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hK : ∀ y ∈ Icc a b, |iteratedDeriv 2 f y| ≤ K) {x t : ℝ} (hx : x ∈ Icc a b)
    (ht : t ∈ Icc a b) : |deriv f x - deriv f t| ≤ K * |x - t| := by
  by_cases hxt : x = t
  · simp [hxt]
  have hdiff : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_secantSlope
    (fun y _ ↦ hdiff.differentiableAt (x := y)) hx ht hxt
  have h2 : deriv (deriv f) ξ = iteratedDeriv 2 f ξ := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdiv : deriv f x - deriv f t = deriv (deriv f) ξ * (x - t) := by
    have hne : t ≠ x := fun h ↦ hxt h.symm
    have hmul := (eq_div_iff (sub_ne_zero.mpr hne)).mp hξe
    linarith only [hmul]
  rw [hdiv, h2, abs_mul]
  exact mul_le_mul_of_nonneg_right (hK ξ hξ) (abs_nonneg _)
private theorem integral_abs_sub {a b z : ℝ} (hz : z ∈ Icc a b) :
    (∫ t in a..b, |z - t|) = (z - a) ^ 2 / 2 + (b - z) ^ 2 / 2 := by
  have haz : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  have hint : Continuous fun t ↦ |z - t| := continuous_abs.comp (continuous_const.sub continuous_id)
  have hsplit : (∫ t in a..b, |z - t|) = (∫ t in a..z, |z - t|) + ∫ t in z..b, |z - t| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable a z) (hint.intervalIntegrable z b)]
  have hleft : (∫ t in a..z, |z - t|) = ∫ t in a..z, z - t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc a z := by rwa [uIcc_of_le haz] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht'.2)
  have hright : (∫ t in z..b, |z - t|) = ∫ t in z..b, t - z := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc z b := by rwa [uIcc_of_le hzb] at ht
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
  have hL : (∫ t in a..z, z - t) = (z - a) ^ 2 / 2 := by
    have hcongr : (∫ t in a..z, z - t) = ∫ t in a..z, id (z - t) := by
      refine intervalIntegral.integral_congr fun _ _ ↦ rfl
    rw [hcongr, intervalIntegral.integral_comp_sub_left]
    simp only [id_eq, sub_self, integral_id]
    ring
  have hR : (∫ t in z..b, t - z) = (b - z) ^ 2 / 2 := by
    have hcongr : (∫ t in z..b, t - z) = ∫ t in z..b, id (t - z) := by
      refine intervalIntegral.integral_congr fun _ _ ↦ rfl
    rw [hcongr, intervalIntegral.integral_comp_sub_right]
    simp only [id_eq, sub_self, integral_id]
    ring
  rw [hsplit, hleft, hright, hL, hR]
private theorem abs_deriv_le_of_endpoint_zero {a b K : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hK : ∀ y ∈ Icc a b, |iteratedDeriv 2 f y| ≤ K) (ha : f a = 0)
    (hb : f b = 0) {x : ℝ} (hx : x ∈ Icc a b) : |deriv f x| ≤ K * (b - a) / 2 := by
  have hint : (∫ t in a..b, deriv f x - deriv f t) = deriv f x * (b - a) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
        ((hf.continuous_deriv (by norm_num)).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hf.differentiable (by norm_num) t).hasDerivAt)
        ((hf.continuous_deriv (by norm_num)).intervalIntegrable a b), ha, hb]
    simp [smul_eq_mul]
    ring
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a (left_mem_Icc.mpr hab.le))
  have hint1 : IntervalIntegrable (fun t ↦ |deriv f x - deriv f t|) volume a b :=
    (continuous_abs.comp (continuous_const.sub
      (hf.continuous_deriv (by norm_num)))).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t ↦ K * |x - t|) volume a b :=
    (continuous_const.mul (continuous_abs.comp
      (continuous_const.sub continuous_id))).intervalIntegrable a b
  have hbound : |deriv f x| * (b - a) ≤ K * ((x - a) ^ 2 / 2 + (b - x) ^ 2 / 2) := by
    calc
      |deriv f x| * (b - a) = |deriv f x * (b - a)| := by rw [abs_mul, abs_of_pos hδ]
      _ = |∫ t in a..b, deriv f x - deriv f t| := by rw [hint]
      _ ≤ ∫ t in a..b, |deriv f x - deriv f t| :=
        intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ t in a..b, K * |x - t| := intervalIntegral.integral_mono_on hab.le hint1 hint2
          fun t ht ↦ abs_deriv_sub_le hf hK hx ht
      _ = K * ((x - a) ^ 2 / 2 + (b - x) ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_abs_sub hx]
  have hhalf : (x - a) ^ 2 / 2 + (b - x) ^ 2 / 2 ≤ (b - a) ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have hmul : |deriv f x| * (b - a) ≤ K * ((b - a) ^ 2 / 2) :=
    hbound.trans (mul_le_mul_of_nonneg_left hhalf hK0)
  nlinarith [hmul, hδ]
private theorem abs_le_of_endpoint_zero {a b K : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hK : ∀ y ∈ Icc a b, |iteratedDeriv 2 f y| ≤ K) (ha : f a = 0)
    (hb : f b = 0) {x : ℝ} (hx : x ∈ Icc a b) : |f x| ≤ K * (b - a) ^ 2 / 2 := by
  have hder : ∀ y ∈ Icc a b, |deriv f y| ≤ K * (b - a) / 2 :=
    fun y hy ↦ abs_deriv_le_of_endpoint_zero hab hf hK ha hb hy
  have hinv : f x = ∫ t in a..x, deriv f t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hf.differentiable (by norm_num) t).hasDerivAt)
      ((hf.continuous_deriv (by norm_num)).intervalIntegrable a x), ha, sub_zero]
  rw [hinv]
  calc
    |∫ t in a..x, deriv f t| ≤ ∫ t in a..x, |deriv f t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ t in a..x, K * (b - a) / 2 := by
      refine intervalIntegral.integral_mono_on hx.1
        ((continuous_abs.comp (hf.continuous_deriv (by norm_num))).intervalIntegrable a x)
        (continuous_const.intervalIntegrable a x) fun t ht ↦ ?_
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
      simpa using hder t ht'
    _ = K * (b - a) / 2 * (x - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ K * (b - a) / 2 * (b - a) := by
      have hK0 : 0 ≤ K * (b - a) / 2 := by
        have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a (left_mem_Icc.mpr hab.le))
        positivity
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hK0
    _ = K * (b - a) ^ 2 / 2 := by ring
private theorem abs_le_of_diagRow {a b c μ lam B : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hsum : μ + lam = 1) (ha : |a| ≤ |b|) (hc : |c| ≤ |b|)
    (hrow : |μ * a + 2 * b + lam * c| ≤ B) : |b| ≤ B := by
  have hrepr : 2 * b = (μ * a + 2 * b + lam * c) - (μ * a + lam * c) := by ring
  have htri : |2 * b| ≤ |μ * a + 2 * b + lam * c| + |μ * a| + |lam * c| := by
    have hsub : |2 * b| = |μ * a + 2 * b + lam * c + -(μ * a + lam * c)| := by
      rw [hrepr]
      congr 1
      ring
    rw [hsub]
    calc
      _ ≤ |μ * a + 2 * b + lam * c| + |-(μ * a + lam * c)| := abs_add_le _ _
      _ = |μ * a + 2 * b + lam * c| + |μ * a + lam * c| := by rw [abs_neg]
      _ ≤ |μ * a + 2 * b + lam * c| + (|μ * a| + |lam * c|) := by gcongr; exact abs_add_le _ _
      _ = |μ * a + 2 * b + lam * c| + |μ * a| + |lam * c| := by ring
  have hcoeff : |μ * a| + |lam * c| ≤ |b| := by
    calc
      |μ * a| + |lam * c| = μ * |a| + lam * |c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hμ, abs_of_nonneg hlam]
      _ ≤ μ * |b| + lam * |b| := by gcongr
      _ = |b| := by rw [← add_mul, hsum, one_mul]
  have h2 : 2 * |b| ≤ B + |b| := by
    calc
      2 * |b| = |2 * b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |μ * a + 2 * b + lam * c| + |μ * a| + |lam * c| := htri
      _ ≤ B + |b| := by linarith [hrow, hcoeff]
  linarith
private theorem sq_sub_mul_add_sq_le {α β h : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαh : α ≤ h)
    (hβh : β ≤ h) : α ^ 2 - α * β + β ^ 2 ≤ h ^ 2 := by
  have h1 : α ^ 2 ≤ α * h := by simpa [pow_two] using mul_le_mul_of_nonneg_left hαh hα
  have h2 : β ^ 2 ≤ β * h := by simpa [pow_two] using mul_le_mul_of_nonneg_left hβh hβ
  have hrest : α * h + β * h - α * β = h ^ 2 - (h - α) * (h - β) := by ring
  have hnn : 0 ≤ (h - α) * (h - β) := mul_nonneg (sub_nonneg.mpr hαh) (sub_nonneg.mpr hβh)
  linarith
private theorem cubicPiece_deriv_eq {a b : ℝ} (hab : a < b) {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (p : ℝ[X]) (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : deriv s x = p.derivative.eval x := by
  simpa [iteratedDeriv_one, Function.iterate_one] using
    cubicPiece_iteratedDeriv_eq hab hs p heq (by norm_num : (1 : ℕ) ≤ 2) hx
private theorem cubicPiece_second_eq {a b : ℝ} (hab : a < b) {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (p : ℝ[X]) (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : iteratedDeriv 2 s x = p.derivative.derivative.eval x := by
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply] using
    cubicPiece_iteratedDeriv_eq hab hs p heq (le_rfl : 2 ≤ 2) hx
private theorem abs_momentScale_le {δ E M q : ℝ} (hδ : 0 < δ) (hE : |E| ≤ M * δ * q / 8) :
    |6 / δ * (-E)| ≤ (3 / 4) * M * q := by
  have h6 : |(6 : ℝ)| = 6 := by norm_num
  calc
    |6 / δ * (-E)| = 6 / δ * |E| := by rw [abs_mul, abs_neg, abs_div, abs_of_pos hδ, h6]
    _ ≤ 6 / δ * (M * δ * q / 8) := by gcongr
    _ = (3 / 4) * M * q := by field_simp; ring
private theorem abs_leftMomentRow_le {a b M : ℝ} (hab : a < b) {f s : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hs : ContDiff ℝ 2 s) (p : ℝ[X]) (hp : p.natDegree ≤ 3)
    (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ M) (hsa : s a = f a) (hsb : s b = f b)
    (hder : deriv s a = deriv f a) :
    |2 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
        (iteratedDeriv 2 s b - iteratedDeriv 2 f b)| ≤ (3 / 4) * M * (b - a) ^ 2 := by
  set δ : ℝ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hderp : deriv s a = p.derivative.eval a :=
    cubicPiece_deriv_eq hab hs p heq (left_mem_Icc.mpr hab.le)
  have hsa2 : iteratedDeriv 2 s a = p.derivative.derivative.eval a :=
    cubicPiece_second_eq hab hs p heq (left_mem_Icc.mpr hab.le)
  have hsb2 : iteratedDeriv 2 s b = p.derivative.derivative.eval b :=
    cubicPiece_second_eq hab hs p heq (right_mem_Icc.mpr hab.le)
  have hpa : p.eval a = f a := (heq (left_mem_Icc.mpr hab.le)).symm.trans hsa
  have hpb : p.eval b = f b := (heq (right_mem_Icc.mpr hab.le)).symm.trans hsb
  have hcub := cubic_deriv_left p hp hab
  rw [← hderp, ← hsa2, ← hsb2, hpa, hpb, hder] at hcub
  have hmom : δ / 3 * iteratedDeriv 2 s a + δ / 6 * iteratedDeriv 2 s b =
      (f b - f a) / δ - deriv f a := by linarith
  set E : ℝ := (δ / 3) * iteratedDeriv 2 f a + (δ / 6) * iteratedDeriv 2 f b -
    ((f b - f a) / δ - deriv f a)
  have hE : |E| ≤ M * δ ^ 3 / 8 := abs_leftMomentDefect_le hab hf hM
  have hdiff : δ / 3 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      δ / 6 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = -E := by
    simp only [E]; linear_combination hmom
  have hscale : 2 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = 6 / δ * (-E) := by
    calc
      _ = 6 / δ * (δ / 3 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
          δ / 6 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b)) := by field_simp; ring
      _ = 6 / δ * (-E) := by rw [hdiff]
  rw [hscale]
  exact abs_momentScale_le hδ (q := δ ^ 2) (by simpa [pow_succ', mul_assoc] using hE)
private theorem abs_rightMomentRow_le {a b M : ℝ} (hab : a < b) {f s : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hs : ContDiff ℝ 2 s) (p : ℝ[X]) (hp : p.natDegree ≤ 3)
    (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ M) (hsa : s a = f a) (hsb : s b = f b)
    (hder : deriv s b = deriv f b) :
    |(iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
        2 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b)| ≤ (3 / 4) * M * (b - a) ^ 2 := by
  set δ : ℝ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hderp : deriv s b = p.derivative.eval b :=
    cubicPiece_deriv_eq hab hs p heq (right_mem_Icc.mpr hab.le)
  have hsa2 : iteratedDeriv 2 s a = p.derivative.derivative.eval a :=
    cubicPiece_second_eq hab hs p heq (left_mem_Icc.mpr hab.le)
  have hsb2 : iteratedDeriv 2 s b = p.derivative.derivative.eval b :=
    cubicPiece_second_eq hab hs p heq (right_mem_Icc.mpr hab.le)
  have hpa : p.eval a = f a := (heq (left_mem_Icc.mpr hab.le)).symm.trans hsa
  have hpb : p.eval b = f b := (heq (right_mem_Icc.mpr hab.le)).symm.trans hsb
  have hcub := cubic_deriv_right p hp hab
  rw [← hderp, ← hsa2, ← hsb2, hpa, hpb, hder] at hcub
  have hmom : δ / 6 * iteratedDeriv 2 s a + δ / 3 * iteratedDeriv 2 s b =
      deriv f b - (f b - f a) / δ := by linarith
  set E : ℝ := (δ / 6) * iteratedDeriv 2 f a + (δ / 3) * iteratedDeriv 2 f b -
    (deriv f b - (f b - f a) / δ)
  have hE : |E| ≤ M * δ ^ 3 / 8 := abs_rightMomentDefect_le hab hf hM
  have hdiff : δ / 6 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      δ / 3 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = -E := by
    simp only [E]; linear_combination hmom
  have hscale : (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      2 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = 6 / δ * (-E) := by
    calc
      _ = 6 / δ * (δ / 6 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
          δ / 3 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b)) := by field_simp; ring
      _ = 6 / δ * (-E) := by rw [hdiff]
  rw [hscale]
  exact abs_momentScale_le hδ (q := δ ^ 2) (by simpa [pow_succ', mul_assoc] using hE)
private theorem abs_interiorMomentRow_le {a c b M : ℝ} (hac : a < c) (hcb : c < b)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hs : ContDiff ℝ 2 s)
    (p q : ℝ[X]) (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3)
    (hep : EqOn s (fun x ↦ p.eval x) (Icc a c)) (heq : EqOn s (fun x ↦ q.eval x) (Icc c b))
    (hM : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ M)
    (hsa : s a = f a) (hsc : s c = f c) (hsb : s b = f b) :
    let α := c - a
    let β := b - c
    |α / (α + β) * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
        2 * (iteratedDeriv 2 s c - iteratedDeriv 2 f c) +
        β / (α + β) * (iteratedDeriv 2 s b - iteratedDeriv 2 f b)| ≤
      (3 / 4) * M * (α ^ 2 - α * β + β ^ 2) := by
  intro α β
  have hα : 0 < α := sub_pos.mpr hac
  have hβ : 0 < β := sub_pos.mpr hcb
  have hab : a < b := hac.trans hcb
  have hderL : deriv s c = p.derivative.eval c :=
    cubicPiece_deriv_eq hac hs p hep (right_mem_Icc.mpr hac.le)
  have hderR : deriv s c = q.derivative.eval c :=
    cubicPiece_deriv_eq hcb hs q heq (left_mem_Icc.mpr hcb.le)
  have hsa2 : iteratedDeriv 2 s a = p.derivative.derivative.eval a :=
    cubicPiece_second_eq hac hs p hep (left_mem_Icc.mpr hac.le)
  have hsc2 : iteratedDeriv 2 s c = p.derivative.derivative.eval c :=
    cubicPiece_second_eq hac hs p hep (right_mem_Icc.mpr hac.le)
  have hsc2' : iteratedDeriv 2 s c = q.derivative.derivative.eval c :=
    cubicPiece_second_eq hcb hs q heq (left_mem_Icc.mpr hcb.le)
  have hsb2 : iteratedDeriv 2 s b = q.derivative.derivative.eval b :=
    cubicPiece_second_eq hcb hs q heq (right_mem_Icc.mpr hcb.le)
  have hpa : p.eval a = f a := (hep (left_mem_Icc.mpr hac.le)).symm.trans hsa
  have hpc : p.eval c = f c := (hep (right_mem_Icc.mpr hac.le)).symm.trans hsc
  have hqc : q.eval c = f c := (heq (left_mem_Icc.mpr hcb.le)).symm.trans hsc
  have hqb : q.eval b = f b := (heq (right_mem_Icc.mpr hcb.le)).symm.trans hsb
  have hleft := cubic_deriv_right p hp hac
  have hright := cubic_deriv_left q hq hcb
  rw [← hderL, ← hsa2, ← hsc2, hpa, hpc] at hleft
  rw [← hderR, ← hsc2', ← hsb2, hqc, hqb] at hright
  have hmom : α / 6 * iteratedDeriv 2 s a + (α + β) / 3 * iteratedDeriv 2 s c +
      β / 6 * iteratedDeriv 2 s b = (f b - f c) / β - (f c - f a) / α := by linarith
  have hdef := abs_interiorMomentDefect_le (c := c) hα hβ hf
    (fun x hx ↦ hM x (by simpa [α, β] using hx))
  set τ : ℝ := (α / 6) * iteratedDeriv 2 f a + ((α + β) / 3) * iteratedDeriv 2 f c +
    (β / 6) * iteratedDeriv 2 f b - ((f b - f c) / β - (f c - f a) / α)
  have hτ : |τ| ≤ M / 8 * (α ^ 3 + β ^ 3) := by simpa [τ, α, β] using hdef
  have hdiff : α / 6 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      (α + β) / 3 * (iteratedDeriv 2 s c - iteratedDeriv 2 f c) +
      β / 6 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = -τ := by
    simp only [τ]; linear_combination hmom
  have hscale : α / (α + β) * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
      2 * (iteratedDeriv 2 s c - iteratedDeriv 2 f c) +
      β / (α + β) * (iteratedDeriv 2 s b - iteratedDeriv 2 f b) = 6 / (α + β) * (-τ) := by
    calc
      _ = 6 / (α + β) * (α / 6 * (iteratedDeriv 2 s a - iteratedDeriv 2 f a) +
          (α + β) / 3 * (iteratedDeriv 2 s c - iteratedDeriv 2 f c) +
          β / 6 * (iteratedDeriv 2 s b - iteratedDeriv 2 f b)) := by field_simp; ring
      _ = 6 / (α + β) * (-τ) := by rw [hdiff]
  have hsum : 0 < α + β := by positivity
  have hq : α ^ 3 + β ^ 3 = (α + β) * (α ^ 2 - α * β + β ^ 2) := by ring
  rw [hscale]
  exact abs_momentScale_le hsum (q := α ^ 2 - α * β + β ^ 2) <| by
    simpa [hq, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hτ
private theorem abs_completeSpline_moment_le {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hs : IsCubicSpline t s)
    (hvals : ∀ i, s (t i) = f (t i)) (ha : deriv s (t 0) = deriv f (t 0))
    (hb : deriv s (t (Fin.last n)) = deriv f (t (Fin.last n))) (hn : 0 < n) {h M : ℝ}
    (hmesh : ∀ i : Fin n, t i.succ - t i.castSucc ≤ h)
    (hM : ∀ x ∈ Icc (t 0) (t (Fin.last n)), |iteratedDeriv 4 f x| ≤ M) (hM0 : 0 ≤ M)
    (hh : 0 ≤ h) (i : Fin (n + 1)) :
    |iteratedDeriv 2 s (t i) - iteratedDeriv 2 f (t i)| ≤ (3 / 4) * M * h ^ 2 := by
  let d (j : Fin (n + 1)) := iteratedDeriv 2 s (t j) - iteratedDeriv 2 f (t j)
  classical
  obtain ⟨i₀, -, himax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) ↦ |d j|)
    Finset.univ_nonempty
  have hB (j : Fin (n + 1)) : |d j| ≤ |d i₀| := himax j (Finset.mem_univ _)
  suffices |d i₀| ≤ (3 / 4) * M * h ^ 2 from (hB i).trans this
  have hsub (j : Fin n) : Icc (t j.castSucc) (t j.succ) ⊆ Icc (t 0) (t (Fin.last n)) :=
    Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  by_cases h0 : i₀.val = 0
  · have hi₀ : i₀ = 0 := by ext; exact h0
    let j : Fin n := ⟨0, hn⟩
    obtain ⟨p, hp, heq⟩ := hs.2 j
    have hrow := abs_leftMomentRow_le (ht j.castSucc_lt_succ) hf hs.1 p hp heq
      (fun x hx ↦ hM x (hsub j hx)) (hvals j.castSucc) (hvals j.succ)
      (by simpa [j, hi₀] using ha)
    have hpow : (t j.succ - t j.castSucc) ^ 2 ≤ h ^ 2 := by
      nlinarith [hmesh j, (ht j.castSucc_lt_succ).le]
    have hrow' : |2 * d 0 + d ⟨1, Nat.succ_lt_succ hn⟩| ≤
        (3 / 4) * M * (t j.succ - t j.castSucc) ^ 2 := by
      simpa [d, j] using hrow
    have hle : |2 * d 0 + d ⟨1, Nat.succ_lt_succ hn⟩| ≤ (3 / 4) * M * h ^ 2 := by
      refine hrow'.trans ?_
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hM0)
    rw [hi₀] at hB
    have hother : |d ⟨1, Nat.succ_lt_succ hn⟩| ≤ |d 0| := hB _
    rw [hi₀]
    exact abs_le_of_diagRow (μ := 0) (lam := 1) (a := 0) (b := d 0)
      (c := d ⟨1, Nat.succ_lt_succ hn⟩) (by norm_num) (by norm_num) (by norm_num)
      (by simp) hother (by simpa using hle)
  · by_cases hlast : i₀.val = n
    · have hi₀ : i₀ = Fin.last n := by ext; simp [Fin.val_last, hlast]
      let j : Fin n := ⟨n - 1, by omega⟩
      obtain ⟨p, hp, heq⟩ := hs.2 j
      have hsucc : j.succ = Fin.last n := by ext; simp [j, Fin.val_last]; omega
      have hcast : j.castSucc = ⟨n - 1, by omega⟩ := by ext; simp [j]
      have hrow := abs_rightMomentRow_le (ht j.castSucc_lt_succ) hf hs.1 p hp heq
        (fun x hx ↦ hM x (hsub j hx)) (hvals j.castSucc) (hvals j.succ)
        (by simpa [hsucc] using hb)
      have hpow : (t j.succ - t j.castSucc) ^ 2 ≤ h ^ 2 := by
        nlinarith [hmesh j, (ht j.castSucc_lt_succ).le]
      have hrow0 : |d ⟨n - 1, by omega⟩ + 2 * d (Fin.last n)| ≤
          (3 / 4) * M * (t j.succ - t j.castSucc) ^ 2 := by
        simpa [d, hsucc, hcast] using hrow
      have hrow' : |d ⟨n - 1, by omega⟩ + 2 * d (Fin.last n)| ≤ (3 / 4) * M * h ^ 2 :=
        hrow0.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hM0))
      have hother : |d ⟨n - 1, by omega⟩| ≤ |d (Fin.last n)| := by
        simpa [hi₀] using hB ⟨n - 1, by omega⟩
      rw [hi₀]
      exact abs_le_of_diagRow (μ := 1) (lam := 0) (a := d ⟨n - 1, by omega⟩)
        (b := d (Fin.last n)) (c := 0) (by norm_num) (by norm_num) (by norm_num) hother
        (by simp) (by simpa [add_comm] using hrow')
    · have hi_pos : 0 < i₀.val := by omega
      have hi_lt : i₀.val < n := by omega
      let jL : Fin n := ⟨i₀.val - 1, by omega⟩
      let jR : Fin n := ⟨i₀.val, hi_lt⟩
      have hsuccL : jL.succ = i₀ := by ext; simp [jL]; omega
      have hcastR : jR.castSucc = i₀ := by ext; simp [jR]
      obtain ⟨p, hp, hep⟩ := hs.2 jL
      obtain ⟨q, hq, heq⟩ := hs.2 jR
      have hac : t jL.castSucc < t i₀ := by simpa [hsuccL] using ht jL.castSucc_lt_succ
      have hcb : t i₀ < t jR.succ := by simpa [hcastR] using ht jR.castSucc_lt_succ
      have hep' : EqOn s (fun x ↦ p.eval x) (Icc (t jL.castSucc) (t i₀)) := by
        rw [← hsuccL]
        exact hep
      have heq' : EqOn s (fun x ↦ q.eval x) (Icc (t i₀) (t jR.succ)) := by rw [← hcastR]; exact heq
      have hrow := abs_interiorMomentRow_le hac hcb hf hs.1 p q hp hq hep' heq'
        (fun x hx ↦ hM x
          ((Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))) hx))
        (hvals jL.castSucc) (hvals i₀) (hvals jR.succ)
      set α : ℝ := t i₀ - t jL.castSucc
      set β : ℝ := t jR.succ - t i₀
      have hαle : α ≤ h := by simpa [α, hsuccL] using hmesh jL
      have hβle : β ≤ h := by simpa [β, hcastR] using hmesh jR
      have hα0 : 0 ≤ α := sub_nonneg.mpr hac.le
      have hβ0 : 0 ≤ β := sub_nonneg.mpr hcb.le
      have hquad := sq_sub_mul_add_sq_le hα0 hβ0 hαle hβle
      have hrow' : |α / (α + β) * d jL.castSucc + 2 * d i₀ + β / (α + β) * d jR.succ| ≤
          (3 / 4) * M * (α ^ 2 - α * β + β ^ 2) := by
        simpa [d, α, β, hsuccL, hcastR] using hrow
      have hle : |α / (α + β) * d jL.castSucc + 2 * d i₀ + β / (α + β) * d jR.succ| ≤
          (3 / 4) * M * h ^ 2 := by
        refine hrow'.trans ?_
        exact mul_le_mul_of_nonneg_left hquad (mul_nonneg (by norm_num) hM0)
      have hμ : 0 ≤ α / (α + β) := by positivity
      have hlam : 0 ≤ β / (α + β) := by positivity
      have hsum : α / (α + β) + β / (α + β) = 1 := by
        rw [← add_div]
        exact div_self (ne_of_gt (by positivity))
      exact abs_le_of_diagRow hμ hlam hsum (hB _) (hB _) hle
private theorem exists_meshInterval {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last n))) :
    ∃ i : Fin n, x ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let s := Finset.univ.filter fun i : Fin (n + 1) ↦ t i ≤ x
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  obtain ⟨i, hi, himax⟩ := s.exists_max_image (fun i : Fin (n + 1) ↦ i.val) hs
  have hi' : t i ≤ x := (Finset.mem_filter.mp hi).2
  by_cases hlast : i.val = n
  · have hilast : i = Fin.last n := by ext; simp [Fin.val_last, hlast]
    have hxeq : x = t (Fin.last n) := le_antisymm (by simpa [hilast] using hx.2) (by
      simpa [hilast] using hi')
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · have hmono : t ⟨n - 1, by omega⟩ ≤ t (Fin.last n) := ht.monotone (by simp [Fin.le_last])
      have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := by ext; simp
      simpa [hcast, hxeq] using hmono
    · have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
        ext; simp [Fin.val_last]; omega
      simp [hsucc, hxeq]
  · have hi_lt : i.val < n := by
      have hlt : i.val < n + 1 := i.isLt
      omega
    refine ⟨⟨i.val, hi_lt⟩, ?_, ?_⟩
    · have hcast : (⟨i.val, hi_lt⟩ : Fin n).castSucc = i := by
        ext; simp
      simpa [hcast] using hi'
    · have hsucc : (⟨i.val, hi_lt⟩ : Fin n).succ = ⟨i.val + 1, by omega⟩ := by ext; simp
      have hnot : ¬ t ⟨i.val + 1, by omega⟩ ≤ x := by
        intro hle
        have hmem : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hval := himax _ hmem
        simp only at hval
        omega
      rw [hsucc]
      exact (lt_of_not_ge hnot).le

/-- **Gap 11.7.** For complete cubic spline interpolation on at least two nodes the orders
for the function, first and second derivative are respectively four, three and two. With a
single node the end conditions fix only `s (t 0)` and `s' (t 0)`, and the bound fails. -/
theorem completeSpline_derivative_error_le {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hs : IsCubicSpline t s)
    (hvals : ∀ i, s (t i) = f (t i))
    (ha : deriv s (t 0) = deriv f (t 0)) (hb : deriv s (t (Fin.last n)) = deriv f (t (Fin.last n)))
    (hn : 0 < n) {h M : ℝ} (hmesh : ∀ i : Fin n, t i.succ - t i.castSucc ≤ h)
    (hM : ∀ x ∈ Icc (t 0) (t (Fin.last n)), |iteratedDeriv 4 f x| ≤ M)
    (k : Fin 3) {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last n))) :
    |iteratedDeriv k.val f x - iteratedDeriv k.val s x| ≤ 2 * M * h ^ (4 - k.val) := by
  have hlast : t 0 ≤ t (Fin.last n) := ht.monotone (Fin.zero_le _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (t 0) ⟨le_rfl, hlast⟩)
  have hh : 0 < h := by
    let j : Fin n := ⟨0, hn⟩
    exact lt_of_lt_of_le (sub_pos.mpr (ht j.castSucc_lt_succ)) (hmesh j)
  have hmom := abs_completeSpline_moment_le t ht hf hs hvals ha hb hn hmesh hM hM0 hh.le
  obtain ⟨i, hi⟩ := exists_meshInterval t ht hn hx
  set a : ℝ := t i.castSucc
  set b : ℝ := t i.succ
  have hab : a < b := ht i.castSucc_lt_succ
  have hδh : b - a ≤ h := hmesh i
  obtain ⟨p, hp, heq⟩ := hs.2 i
  have hsub : Icc a b ⊆ Icc (t 0) (t (Fin.last n)) :=
    Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  have hK (y : ℝ) (hy : y ∈ Icc a b) :
      |iteratedDeriv 2 f y - iteratedDeriv 2 s y| ≤ (5 / 4) * M * h ^ 2 := by
    have hpiece := cubicPiece_iteratedDeriv_eq hab hs.1 p heq (k := 2) le_rfl
    have hline : iteratedDeriv 2 s y =
        ((b - y) * iteratedDeriv 2 s a + (y - a) * iteratedDeriv 2 s b) / (b - a) := by
      have hs2 := hpiece hy
      have hsa := hpiece (left_mem_Icc.mpr hab.le)
      have hsb := hpiece (right_mem_Icc.mpr hab.le)
      rw [hs2]
      dsimp
      have hsa' : iteratedDeriv 2 s a = p.derivative.derivative.eval a := by simpa using hsa
      have hsb' : iteratedDeriv 2 s b = p.derivative.derivative.eval b := by simpa using hsb
      rw [eval_eq_line p.derivative.derivative (natDegree_second_derivative_le_one p hp) hab.ne,
        hsa', hsb']
    let A := iteratedDeriv 2 f a
    let Bv := iteratedDeriv 2 f b
    let lin : ℝ → ℝ := fun y ↦ ((b - y) * A + (y - a) * Bv) / (b - a)
    have haff : lin = fun y ↦ (b * A - a * Bv) / (b - a) + ((Bv - A) / (b - a)) * y := by
      ext y
      simp only [lin, div_eq_mul_inv]
      ring
    let ζ := iteratedDeriv 2 f - lin
    have hζ : ContDiff ℝ 2 ζ := by
      have hlin : ContDiff ℝ 2 lin := by
        rw [haff]
        fun_prop
      exact (contDiff_iteratedDeriv_two hf).sub hlin
    have hζ2 : ∀ z ∈ Icc a b, |iteratedDeriv 2 ζ z| ≤ M := by
      intro z hz
      have hzero : iteratedDeriv 2 lin = 0 := by
        rw [haff]
        simpa using iteratedDeriv_two_affine ((b * A - a * Bv) / (b - a)) ((Bv - A) / (b - a))
      have h4 : iteratedDeriv 2 (iteratedDeriv 2 f) z = iteratedDeriv 4 f z := by
        simp only [iteratedDeriv_eq_iterate]
        exact congrFun (Function.iterate_add_apply deriv 2 2 f).symm z
      have hlin : ContDiff ℝ 2 lin := by rw [haff]; fun_prop
      have hsubζ := iteratedDeriv_sub (f := iteratedDeriv 2 f) (g := lin) (n := 2)
        (contDiff_iteratedDeriv_two hf).contDiffAt hlin.contDiffAt (x := z)
      rw [hsubζ, hzero, Pi.zero_apply, sub_zero, h4]
      exact hM z (hsub hz)
    have hζa : ζ a = 0 := by simp [ζ, lin]; field_simp; ring
    have hζb : ζ b = 0 := by simp [ζ, lin]; field_simp; ring
    have hζle : |ζ y| ≤ M * (b - a) ^ 2 / 2 :=
      abs_le_of_endpoint_zero hab hζ (fun z hz ↦ hζ2 z hz) hζa hζb hy
    have hmom_a : |iteratedDeriv 2 s a - A| ≤ (3 / 4) * M * h ^ 2 := by
      simpa [A, a] using hmom i.castSucc
    have hmom_b : |iteratedDeriv 2 s b - Bv| ≤ (3 / 4) * M * h ^ 2 := by
      simpa [Bv, b] using hmom i.succ
    have hlin_sub : |((b - y) * iteratedDeriv 2 s a + (y - a) * iteratedDeriv 2 s b) / (b - a) -
        lin y| ≤ (3 / 4) * M * h ^ 2 := by
      have hrepr : ((b - y) * iteratedDeriv 2 s a + (y - a) * iteratedDeriv 2 s b) / (b - a) -
          lin y = ((b - y) * (iteratedDeriv 2 s a - A) +
            (y - a) * (iteratedDeriv 2 s b - Bv)) / (b - a) := by
        simp only [lin]
        field_simp
        ring
      rw [hrepr, abs_div, abs_of_pos (sub_pos.mpr hab)]
      refine (div_le_iff₀ (sub_pos.mpr hab)).mpr ?_
      calc
        |(b - y) * (iteratedDeriv 2 s a - A) + (y - a) * (iteratedDeriv 2 s b - Bv)| ≤
            |b - y| * |iteratedDeriv 2 s a - A| + |y - a| * |iteratedDeriv 2 s b - Bv| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (b - y) * ((3 / 4) * M * h ^ 2) + (y - a) * ((3 / 4) * M * h ^ 2) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonneg (sub_nonneg.mpr hy.1)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hmom_a (sub_nonneg.mpr hy.2))
            (mul_le_mul_of_nonneg_left hmom_b (sub_nonneg.mpr hy.1))
        _ = (3 / 4) * M * h ^ 2 * (b - a) := by ring
    have hs_sub : |iteratedDeriv 2 s y - lin y| ≤ (3 / 4) * M * h ^ 2 := by
      rw [hline]
      simpa [lin] using hlin_sub
    have hζy : |iteratedDeriv 2 f y - lin y| ≤ M * (b - a) ^ 2 / 2 := hζle
    have hδ2 : (b - a) ^ 2 ≤ h ^ 2 := by nlinarith [hab.le, hδh]
    calc
      |iteratedDeriv 2 f y - iteratedDeriv 2 s y| ≤
          |iteratedDeriv 2 f y - lin y| + |lin y - iteratedDeriv 2 s y| := by
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (iteratedDeriv 2 f y - lin y) (lin y - iteratedDeriv 2 s y)
      _ ≤ M * (b - a) ^ 2 / 2 + (3 / 4) * M * h ^ 2 := by gcongr; simpa [abs_sub_comm] using hs_sub
      _ ≤ M * h ^ 2 / 2 + (3 / 4) * M * h ^ 2 := by gcongr
      _ = (5 / 4) * M * h ^ 2 := by ring
  have he2 (y : ℝ) (hy : y ∈ Icc a b) : |iteratedDeriv 2 (f - s) y| ≤ (5 / 4) * M * h ^ 2 := by
    have hs2 : ContDiffAt ℝ 2 s y := hs.1.contDiffAt
    have hf2 : ContDiffAt ℝ 2 f y := (hf.of_le (by norm_num)).contDiffAt
    simpa [iteratedDeriv_sub hf2 hs2] using hK y hy
  have hfs : ContDiff ℝ 2 (f - s) := (hf.of_le (by norm_num)).sub hs.1
  have ha0 : (f - s) a = 0 := by simp [a, hvals i.castSucc]
  have hb0 : (f - s) b = 0 := by simp [b, hvals i.succ]
  have hxab : x ∈ Icc a b := hi
  have hfive : (5 / 4) * M * h ^ 2 * h ^ 2 / 2 ≤ 2 * M * h ^ 4 := by
    nlinarith [mul_nonneg hM0 (pow_nonneg hh.le 4)]
  have hfive1 : (5 / 4) * M * h ^ 2 * h / 2 ≤ 2 * M * h ^ 3 := by
    nlinarith [mul_nonneg hM0 (pow_nonneg hh.le 3)]
  match k with
  | 0 =>
    have h0 : |f x - s x| ≤ (5 / 4) * M * h ^ 2 * (b - a) ^ 2 / 2 := by
      have h := abs_le_of_endpoint_zero hab hfs he2 ha0 hb0 hxab
      simpa [Pi.sub_apply] using h
    calc
      |iteratedDeriv 0 f x - iteratedDeriv 0 s x| = |f x - s x| := by
        simp [iteratedDeriv_zero]
      _ ≤ (5 / 4) * M * h ^ 2 * (b - a) ^ 2 / 2 := h0
      _ ≤ (5 / 4) * M * h ^ 2 * h ^ 2 / 2 := by gcongr
      _ ≤ 2 * M * h ^ 4 := hfive
      _ = 2 * M * h ^ (4 - (0 : Fin 3).val) := by simp
  | 1 =>
    have h1 : |deriv f x - deriv s x| ≤ (5 / 4) * M * h ^ 2 * (b - a) / 2 := by
      have h := abs_deriv_le_of_endpoint_zero hab hfs he2 ha0 hb0 hxab
      have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (by decide : (2 : ℕ) ≤ 4))
      have hf1 : DifferentiableAt ℝ f x := (hf2.differentiable (by norm_num)).differentiableAt
      have hs1 : DifferentiableAt ℝ s x := (hs.1.differentiable (by norm_num)).differentiableAt
      rwa [deriv_sub hf1 hs1] at h
    calc
      |iteratedDeriv 1 f x - iteratedDeriv 1 s x| = |deriv f x - deriv s x| := by
        simp [iteratedDeriv_one]
      _ ≤ (5 / 4) * M * h ^ 2 * (b - a) / 2 := h1
      _ ≤ (5 / 4) * M * h ^ 2 * h / 2 := by gcongr
      _ ≤ 2 * M * h ^ 3 := hfive1
      _ = 2 * M * h ^ (4 - (1 : Fin 3).val) := by norm_num
  | 2 =>
    calc
      |iteratedDeriv 2 f x - iteratedDeriv 2 s x| ≤ (5 / 4) * M * h ^ 2 := hK x hxab
      _ ≤ 2 * M * h ^ 2 := by nlinarith [mul_nonneg hM0 (pow_nonneg hh.le 2)]
      _ = 2 * M * h ^ (4 - (2 : Fin 3).val) := by norm_num

end NASC
