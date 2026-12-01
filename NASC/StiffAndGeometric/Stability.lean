/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.InitialValueProblems
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Sequences
import NASC.Support.LinearAlgebra

/-!
# Stability of time stepping

Runge–Kutta stability functions, Padé approximants and the Dahlquist A-stability barrier.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix Asymptotics Polynomial Complex Metric
open scoped Matrix Topology Interval

/-- The stability function `R(z) = 1 + z bᵀ (I - zA)⁻¹ 𝟙` of a Runge--Kutta tableau: the
update of the linear test equation `y' = λ y` with `z = hλ`. (Where `det (I - zA) = 0`, Lean's
inverse is `0` and `R z = 1`.) -/
def RungeKuttaTableau.stabilityFunction {s : ℕ} (T : RungeKuttaTableau s) (z : ℂ) : ℂ :=
  1 + z * dotProduct (fun i ↦ (T.b i : ℂ)) ((1 - z • T.A.map Complex.ofReal)⁻¹ *ᵥ fun _ ↦ 1)

/-- The defining formula of `RungeKuttaTableau.stabilityFunction`. -/
theorem RungeKuttaTableau.stabilityFunction_def {s : ℕ} (T : RungeKuttaTableau s) (z : ℂ) :
    T.stabilityFunction z =
      1 + z * dotProduct (fun i ↦ (T.b i : ℂ))
        ((1 - z • T.A.map Complex.ofReal)⁻¹ *ᵥ fun _ ↦ 1) := by
  rfl

/-- **Gap 15.1.** The stability function of a Runge--Kutta tableau equals
the determinant quotient `det (I - zA + z 𝟙 bᵀ) / det (I - zA)` whenever
`det (I - zA) ≠ 0`. -/
theorem RungeKuttaTableau.stabilityFunction_eq_detRatio {s : ℕ}
    (T : RungeKuttaTableau s) (z : ℂ) :
    let M : Matrix (Fin s) (Fin s) ℂ := 1 - z • T.A.map Complex.ofReal
    let b : Fin s → ℂ := fun i ↦ T.b i
    let e : Fin s → ℂ := fun _ ↦ 1
    M.det ≠ 0 →
      T.stabilityFunction z = (M + z • vecMulVec e b).det / M.det := by
  intro M b e hM
  have hrank : M + z • vecMulVec e b =
      M + replicateCol Unit (z • e) * replicateRow Unit b := by
    rw [← vecMulVec_eq, smul_vecMulVec]
  rw [hrank, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hM),
    mul_div_cancel_left₀ _ hM, Matrix.mul_assoc, ← replicateCol_mulVec, det_unique (n := Unit),
    RungeKuttaTableau.stabilityFunction_def]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, replicateRow_mul_replicateCol_apply,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, M, b, e]

/-- Numerator polynomial for the type $(k,j)$ Padé approximant to the exponential. -/
def expPadeNumerator (k j : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (k + 1),
    Polynomial.monomial m (((k.factorial : ℂ) * (j + k - m).factorial) /
      ((j + k).factorial * m.factorial * (k - m).factorial))

/-- The defining formula of `expPadeNumerator`. -/
theorem expPadeNumerator_def (k j : ℕ) :
    expPadeNumerator k j = ∑ m ∈ Finset.range (k + 1),
      Polynomial.monomial m (((k.factorial : ℂ) * (j + k - m).factorial) /
        ((j + k).factorial * m.factorial * (k - m).factorial)) := by
  rfl

/-- A-stability of the rational function `P / Q`: on the closed left half-plane the
denominator does not vanish and the quotient has modulus at most one. -/
def IsAStable (P Q : ℂ[X]) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0 ∧ ‖P.eval z / Q.eval z‖ ≤ 1

/-- The defining property of `IsAStable`. -/
theorem isAStable_iff (P Q : ℂ[X]) :
    IsAStable P Q ↔ ∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0 ∧ ‖P.eval z / Q.eval z‖ ≤ 1 :=
  Iff.rfl

/-- A-stability of the linear multistep method `(ρ, σ)` with coefficient vectors `a, b`:
the polynomial `ρ - z σ` satisfies the root condition for every `z` with `re z ≤ 0`. -/
def IsMultistepAStable {k : ℕ} (a b : Fin (k + 1) → ℝ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 →
    IsZeroStable (multistepPolynomial a - Polynomial.C z * multistepPolynomial b)

/-- The defining property of `IsMultistepAStable`. -/
theorem isMultistepAStable_iff {k : ℕ} (a b : Fin (k + 1) → ℝ) :
    IsMultistepAStable a b ↔ ∀ z : ℂ, z.re ≤ 0 →
      IsZeroStable (multistepPolynomial a - Polynomial.C z * multistepPolynomial b) :=
  Iff.rfl

/-- **Gap 15.3.** The `(k, j)` Padé approximant `N_{k,j}(z) / N_{j,k}(-z)` of the
exponential is A-stable exactly in the three diagonals `k ≤ j ≤ k + 2` (Ehle). -/
theorem expPade_isAStable_iff (k j : ℕ) :
    IsAStable (expPadeNumerator k j) ((expPadeNumerator j k).comp (-X)) ↔
      k ≤ j ∧ j ≤ k + 2 := by
  sorry

/-- Falling-factorial moment of a multistep coefficient vector at `1`. -/
theorem eval_iterate_derivative_multistepPolynomial_one {k m : ℕ}
    (a : Fin (k + 1) → ℝ) :
    (derivative^[m] (multistepPolynomial a)).eval (1 : ℂ) =
      ∑ j : Fin (k + 1), (a j : ℂ) * (j.val.descFactorial m : ℂ) := by
  have hmono (c : ℂ) (n t : ℕ) :
      derivative^[t] (monomial n c) =
        monomial (n - t) (c * (n.descFactorial t : ℂ)) := by
    induction t with
    | zero => simp [Nat.descFactorial_zero]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, derivative_monomial, Nat.descFactorial_succ,
        Nat.sub_sub]
      congr 1
      push_cast
      ring
  simp_rw [multistepPolynomial_def, iterate_derivative_sum, eval_finsetSum, hmono,
    eval_monomial, one_pow, mul_one]

/-- A lower order is inherited from the moment conditions. -/
theorem MultistepHasOrder.mono {k p q : ℕ} {a b : Fin (k + 1) → ℝ}
    (h : MultistepHasOrder a b p) (hq : q ≤ p) : MultistepHasOrder a b q := by
  rw [multistepHasOrder_iff] at h ⊢
  exact ⟨h.1, fun r hr => h.2 r (hr.trans_le hq)⟩

/-- Degree of a multistep characteristic polynomial is at most its step count. -/
theorem natDegree_multistepPolynomial_le {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (multistepPolynomial a).natDegree ≤ k := by
  rw [multistepPolynomial_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

/-- Outside the closed unit disk, `σ / ρ` has nonnegative real part. -/
theorem re_div_multistep_nonneg {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (hstab : IsMultistepAStable a b) {z : ℂ} (hz : 1 < ‖z‖) :
    0 ≤ ((multistepPolynomial b).eval z / (multistepPolynomial a).eval z).re := by
  let ρ := multistepPolynomial a
  let σ := multistepPolynomial b
  have hρ0 : IsZeroStable ρ := by
    simpa [ρ, C_0, zero_mul, sub_zero] using hstab 0 (by simp)
  rw [isZeroStable_iff] at hρ0
  have hρz : ρ.eval z ≠ 0 := by
    intro hroot
    exact (not_lt_of_ge (hρ0.2 z hroot).1) hz
  by_contra hlt
  have hre : (σ.eval z / ρ.eval z).re < 0 := lt_of_not_ge hlt
  have hσz : σ.eval z ≠ 0 := by
    intro hσ
    apply hre.ne
    simp [hσ]
  let μ : ℂ := ρ.eval z / σ.eval z
  have hμ : μ.re < 0 := by
    have hinv : μ = (σ.eval z / ρ.eval z)⁻¹ := by
      simp [μ, inv_div]
    rw [hinv, inv_re]
    refine div_neg_of_neg_of_pos hre ?_
    exact normSq_pos.mpr (div_ne_zero hσz hρz)
  have hroot : (ρ - C μ * σ).eval z = 0 := by
    simp only [eval_sub, eval_mul, eval_C, μ]
    field_simp [hσz]
    ring
  have hball := (isZeroStable_iff _).mp (hstab μ hμ.le)
  exact (not_lt_of_ge (hball.2 z hroot).1) hz

/-- The trapezoidal symbol is purely imaginary on the unit circle, away from `1`. -/
theorem trapezoidalSymbol_re_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ((z + 1) / (2 * (z - 1))).re = 0 := by
  have hden : 2 * (z - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  rw [div_eq_mul_inv, mul_re, inv_re, inv_im]
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have hnum : (z.re + 1) * (z.re - 1) + z.im * z.im = 0 := by
    nlinarith [hnorm]
  simp only [add_re, add_im, one_re, one_im, sub_re, sub_im, mul_re, mul_im,
    re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero]
  have hsq : normSq (2 * (z - 1)) ≠ 0 := normSq_eq_zero.not.mpr hden
  field_simp [hsq]
  nlinarith [hnum]

/-- Reversal on the circle of inversion: `p(1/z) = z^{-N} (reflect N p)(z)`. -/
theorem eval_inv_eq_reflect_mul_pow {p : ℂ[X]} {N : ℕ} {z : ℂ}
    (hN : p.natDegree ≤ N) (hz : z ≠ 0) :
    p.eval z⁻¹ = (p.reflect N).eval z * (z⁻¹) ^ N := by
  have hinv : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h :=
    @eval₂_reflect_mul_pow ℂ _ ℂ _ (RingHom.id ℂ) z⁻¹ hinv N p hN
  simpa [eval₂_id, invOf_eq_inv, inv_inv] using h.symm

/-- Square of a natural number, written with falling factorials. -/
theorem natCast_sq_eq_descFactorial (n : ℕ) :
    (n : ℂ) ^ 2 = (n.descFactorial 2 : ℂ) + n := by
  cases n with
  | zero => simp [Nat.descFactorial]
  | succ n =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

/-- Cube of a natural number, written with falling factorials. -/
theorem natCast_cu_eq_descFactorial (n : ℕ) :
    (n : ℂ) ^ 3 = (n.descFactorial 3 : ℂ) + 3 * (n.descFactorial 2 : ℂ) + n := by
  cases n with
  | zero => simp [Nat.descFactorial]
  | succ n =>
    cases n with
    | zero => simp [Nat.descFactorial]
    | succ n =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero]
      push_cast
      ring

/-- Derivatives at `1` through order two, for a multistep method of order at least two. -/
theorem multistep_low_jet {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (hord : MultistepHasOrder a b 2) :
    (multistepPolynomial a).eval 1 = 0 ∧
      (multistepPolynomial a).derivative.eval 1 = (multistepPolynomial b).eval 1 ∧
      (derivative^[2] (multistepPolynomial a)).eval 1 =
        2 * (multistepPolynomial b).derivative.eval 1 -
          (multistepPolynomial a).derivative.eval 1 := by
  rw [multistepHasOrder_iff] at hord
  let ρ := multistepPolynomial a
  let σ := multistepPolynomial b
  have hmom (q : ℕ) (hq : q < 2) :
      ∑ j : Fin (k + 1), (a j : ℂ) * (j.val : ℂ) ^ (q + 1) =
        ((q + 1 : ℕ) : ℂ) * ∑ j : Fin (k + 1), (b j : ℂ) * (j.val : ℂ) ^ q := by
    have hr := congrArg (algebraMap ℝ ℂ) (hord.2 q hq)
    simpa [map_sum, map_mul, map_pow, map_natCast] using hr
  have hρ1 : ρ.eval 1 = 0 := by
    simp only [ρ, multistepPolynomial_def, eval_finsetSum, eval_monomial, one_pow]
    simpa using congrArg (algebraMap ℝ ℂ) hord.1
  have hρd1 : ρ.derivative.eval 1 = σ.eval 1 := by
    have hL := eval_iterate_derivative_multistepPolynomial_one (m := 1) a
    simp only [Function.iterate_one, Nat.descFactorial_one] at hL
    have hσeval : σ.eval 1 = ∑ j, (b j : ℂ) := by
      simp only [σ, multistepPolynomial_def, eval_finsetSum, eval_monomial, one_pow, mul_one]
    have h0 := hmom 0 (by omega)
    simp only [pow_zero, mul_one] at h0
    rw [hL, hσeval]
    simpa using h0
  have hρd2 : (derivative^[2] ρ).eval 1 =
      2 * σ.derivative.eval 1 - ρ.derivative.eval 1 := by
    have hL2 := eval_iterate_derivative_multistepPolynomial_one (m := 2) a
    have hL1 := eval_iterate_derivative_multistepPolynomial_one (m := 1) a
    have hR1 := eval_iterate_derivative_multistepPolynomial_one (m := 1) b
    simp only [Function.iterate_one, Nat.descFactorial_one] at hL1 hR1
    have h1 := hmom 1 (by omega)
    have hsplit : ∑ j, (a j : ℂ) * (j.val : ℂ) ^ 2 =
        (derivative^[2] ρ).eval 1 + ρ.derivative.eval 1 := by
      simp_rw [natCast_sq_eq_descFactorial, mul_add, Finset.sum_add_distrib]
      rw [← hL2, ← hL1]
    have hright : ∑ j, (b j : ℂ) * (j.val : ℂ) = σ.derivative.eval 1 := hR1.symm
    simp only [pow_one] at h1
    rw [hsplit, hright] at h1
    have hcoe : ((1 + 1 : ℕ) : ℂ) = 2 := by norm_num
    rw [hcoe] at h1
    exact eq_sub_iff_add_eq.mpr h1
  exact ⟨hρ1, hρd1, hρd2⟩

/-- Third derivative at `1` for a multistep method of order at least three. -/
theorem multistep_third_jet {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (hord : MultistepHasOrder a b 3)
    (hρd2 : (derivative^[2] (multistepPolynomial a)).eval 1 =
      2 * (multistepPolynomial b).derivative.eval 1 -
        (multistepPolynomial a).derivative.eval 1) :
    (derivative^[3] (multistepPolynomial a)).eval 1 =
      3 * (derivative^[2] (multistepPolynomial b)).eval 1 -
        3 * (multistepPolynomial b).derivative.eval 1 +
        2 * (multistepPolynomial a).derivative.eval 1 := by
  rw [multistepHasOrder_iff] at hord
  let ρ := multistepPolynomial a
  let σ := multistepPolynomial b
  have hmom (q : ℕ) (hq : q < 3) :
      ∑ j : Fin (k + 1), (a j : ℂ) * (j.val : ℂ) ^ (q + 1) =
        ((q + 1 : ℕ) : ℂ) * ∑ j : Fin (k + 1), (b j : ℂ) * (j.val : ℂ) ^ q := by
    have hr := congrArg (algebraMap ℝ ℂ) (hord.2 q hq)
    simpa [map_sum, map_mul, map_pow, map_natCast] using hr
  have hL3 := eval_iterate_derivative_multistepPolynomial_one (m := 3) a
  have hL2 := eval_iterate_derivative_multistepPolynomial_one (m := 2) a
  have hL1 := eval_iterate_derivative_multistepPolynomial_one (m := 1) a
  have hS2 := eval_iterate_derivative_multistepPolynomial_one (m := 2) b
  have hS1 := eval_iterate_derivative_multistepPolynomial_one (m := 1) b
  simp only [Function.iterate_one, Nat.descFactorial_one] at hL1 hS1
  have h2 := hmom 2 (by omega)
  have hsplit : ∑ j, (a j : ℂ) * (j.val : ℂ) ^ 3 =
      (derivative^[3] ρ).eval 1 + 3 * (derivative^[2] ρ).eval 1 +
        ρ.derivative.eval 1 := by
    simp_rw [natCast_cu_eq_descFactorial, mul_add, Finset.sum_add_distrib]
    have hfac : ∑ j, (a j : ℂ) * (3 * (j.val.descFactorial 2 : ℂ)) =
        3 * ∑ j, (a j : ℂ) * (j.val.descFactorial 2 : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac, ← hL3, ← hL2, ← hL1]
  have hright : ∑ j, (b j : ℂ) * (j.val : ℂ) ^ 2 =
      (derivative^[2] σ).eval 1 + σ.derivative.eval 1 := by
    simp_rw [natCast_sq_eq_descFactorial, mul_add, Finset.sum_add_distrib]
    rw [← hS2, ← hS1]
  simp only [Nat.cast_add, Nat.cast_one] at h2
  rw [hsplit, hright] at h2
  have hcoe : ((2 : ℕ) : ℂ) + 1 = 3 := by norm_num
  rw [hcoe] at h2
  have h3 := (eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr h2))
  rw [h3, hρd2]
  ring

/-- Values at `1` of the Dahlquist comparison polynomial `2(X-1)σ - (X+1)ρ`. -/
theorem dahlquistSymbol_iterate_derivative_one {ρ σ : ℂ[X]}
    (hρ1 : ρ.eval 1 = 0) (hρd1 : ρ.derivative.eval 1 = σ.eval 1)
    (hρd2 : (derivative^[2] ρ).eval 1 =
      2 * σ.derivative.eval 1 - ρ.derivative.eval 1)
    (hρd3 : (derivative^[3] ρ).eval 1 =
      3 * (derivative^[2] σ).eval 1 - 3 * σ.derivative.eval 1 +
        2 * ρ.derivative.eval 1) :
    (C 2 * (X - C 1) * σ - (X + C 1) * ρ).eval 1 = 0 ∧
      (C 2 * (X - C 1) * σ - (X + C 1) * ρ).derivative.eval 1 = 0 ∧
      (derivative^[2] (C 2 * (X - C 1) * σ - (X + C 1) * ρ)).eval 1 = 0 ∧
      (derivative^[3] (C 2 * (X - C 1) * σ - (X + C 1) * ρ)).eval 1 =
        -ρ.derivative.eval 1 := by
  let N : ℂ[X] := C 2 * (X - C 1) * σ - (X + C 1) * ρ
  have hNeval (z : ℂ) : N.eval z = 2 * (z - 1) * σ.eval z - (z + 1) * ρ.eval z := by
    simp [N, eval_sub, eval_mul, eval_add, eval_C, eval_X]
  have hdN : N.derivative =
      C 2 * (σ + (X - C 1) * σ.derivative) - (ρ + (X + C 1) * ρ.derivative) := by
    simp only [N, derivative_sub, derivative_mul, derivative_sub, derivative_add,
      derivative_X, derivative_C, sub_zero, add_zero, one_mul, mul_one]
    ring
  have hN1 : N.eval 1 = 0 := by
    rw [hNeval, hρ1]
    ring
  have hNd1 : N.derivative.eval 1 = 0 := by
    rw [hdN]
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hρ1, hρd1]
    ring
  have hNd2 : (derivative^[2] N).eval 1 = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hdN]
    simp only [derivative_sub, derivative_mul, derivative_add, derivative_sub,
      derivative_X, derivative_C, sub_zero, add_zero, one_mul]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, zero_mul,
      add_zero, zero_add]
    have hiter (p : ℂ[X]) : derivative (derivative p) = derivative^[2] p := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [hiter]
    ring_nf
    rw [hρd2]
    ring
  have hNd3 : (derivative^[3] N).eval 1 = -ρ.derivative.eval 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, hdN]
    simp only [derivative_sub, derivative_mul, derivative_add, derivative_sub,
      derivative_X, derivative_C, sub_zero, add_zero, one_mul]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, zero_mul,
      add_zero, zero_add]
    have hiter2 (p : ℂ[X]) : derivative (derivative p) = derivative^[2] p := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
    have hstep (p : ℂ[X]) : derivative (derivative^[2] p) = derivative^[3] p :=
      (Function.iterate_succ_apply' derivative 2 p).symm
    simp only [hiter2, hstep, derivative_zero, eval_zero, zero_mul]
    ring_nf
    rw [hρd3, hρd2]
    ring
  exact ⟨hN1, hNd1, hNd2, hNd3⟩

/-- Degree of `2(X-1)σ - (X+1)ρ` is at most one more than the step count. -/
theorem dahlquistSymbol_natDegree_le {k : ℕ} {ρ σ : ℂ[X]}
    (hρdeg : ρ.natDegree = k) (hσdeg : σ.natDegree ≤ k) :
    (C (2 : ℂ) * (X - C 1) * σ - (X + C 1) * ρ).natDegree ≤ k + 1 := by
  have h1 : (C (2 : ℂ) * (X - C 1) * σ).natDegree ≤ k + 1 := by
    calc
      (C (2 : ℂ) * (X - C 1) * σ).natDegree
        ≤ (C (2 : ℂ) * (X - C 1)).natDegree + σ.natDegree := natDegree_mul_le
      _ ≤ (X - C (1 : ℂ)).natDegree + k :=
        Nat.add_le_add (natDegree_C_mul_le _ _) hσdeg
      _ ≤ 1 + k := Nat.add_le_add_right (natDegree_X_sub_C_le _) _
      _ = k + 1 := by omega
  have h2 : ((X + C (1 : ℂ)) * ρ).natDegree ≤ k + 1 := by
    calc
      ((X + C (1 : ℂ)) * ρ).natDegree
        ≤ (X + C (1 : ℂ)).natDegree + ρ.natDegree := natDegree_mul_le
      _ = 1 + k := by rw [natDegree_X_add_C, hρdeg]
      _ = k + 1 := by omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

/-- Comparison defect `(z - 1) S(z) / (2 ρ₁(z))`. -/
def dahlquistDefect (S ρ1 : ℂ[X]) (z : ℂ) : ℂ :=
  (z - 1) * S.eval z / (2 * ρ1.eval z)

/-- Reversed defect `(1 - w) S*(w) / (2 ρ₁*(w))` in the coordinate `w = 1 / z`. -/
def dahlquistPhi (S ρ1 : ℂ[X]) (m : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * (S.reflect (m - 1)).eval w / (2 * (ρ1.reflect m).eval w)

theorem one_sub_nat_inv_bounds (n : ℕ) :
    0 ≤ (1 : ℝ) - 1 / (n + 2) ∧ (1 : ℝ) - 1 / (n + 2) < 1 := by
  have hpos : 0 < (1 : ℝ) / (n + 2) := by positivity
  have hle : (1 : ℝ) / (n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact ⟨by linarith, by linarith⟩

theorem dahlquistSymbol_rootMultiplicity_eq_three {N : ℂ[X]} (hN1 : N.eval 1 = 0)
    (hNd1 : N.derivative.eval 1 = 0) (hNd2 : (derivative^[2] N).eval 1 = 0)
    (hNd3 : (derivative^[3] N).eval 1 ≠ 0) : N ≠ 0 ∧ N.rootMultiplicity 1 = 3 := by
  have hNne : N ≠ 0 := by intro hN; exact hNd3 (by simp [hN])
  refine ⟨hNne, ?_⟩
  have hgt : 2 < N.rootMultiplicity 1 := by
    refine (lt_rootMultiplicity_iff_isRoot_iterate_derivative hNne).2 ?_
    intro m hm
    rcases m with _ | _ | _ | m
    · simpa only [IsRoot, Function.iterate_zero_apply] using hN1
    · simpa only [IsRoot, Function.iterate_succ_apply, Function.iterate_zero_apply] using hNd1
    · simpa only [IsRoot] using hNd2
    · omega
  have hle : ¬ 3 < N.rootMultiplicity 1 := by
    intro hlt
    exact hNd3 (by simpa only [IsRoot] using isRoot_iterate_derivative_of_lt_rootMultiplicity hlt)
  omega

theorem two_le_k_of_dahlquistSymbol {k : ℕ} {N : ℂ[X]} (hdeg : N.natDegree ≤ k + 1)
    (hNd3 : (derivative^[3] N).eval 1 ≠ 0) : 2 ≤ k := by
  by_contra hk
  have hdeg3 : N.natDegree < 3 := by omega
  exact hNd3 (by simp [iterate_derivative_eq_zero (p := N) (x := 3) hdeg3])

theorem dahlquist_symbol_quotients {k : ℕ} {ρ N : ℂ[X]} (hρ0 : ρ ≠ 0) (hρ1 : ρ.eval 1 = 0)
    (hρd1' : ρ.derivative.eval 1 ≠ 0) (hρdeg : ρ.natDegree = k) (hNne : N ≠ 0)
    (hmult : N.rootMultiplicity 1 = 3)
    (hNd3 : (derivative^[3] N).eval 1 = -ρ.derivative.eval 1) (hk : 2 ≤ k)
    (hNdeg : N.natDegree ≤ k + 1) :
    (N /ₘ (X - C 1) ^ 3).eval 1 = -ρ.derivative.eval 1 / 6 ∧
      (ρ /ₘ (X - C 1)).eval 1 = ρ.derivative.eval 1 ∧
      (X - C 1) ^ 3 * (N /ₘ (X - C 1) ^ 3) = N ∧
      (X - C 1) * (ρ /ₘ (X - C 1)) = ρ ∧
      (N /ₘ (X - C 1) ^ 3).natDegree ≤ (k - 1) - 1 ∧
      (ρ /ₘ (X - C 1)).natDegree = k - 1 ∧
      ((ρ /ₘ (X - C 1)).reflect (k - 1)).eval 0 ≠ 0 := by
  have hρmult : ρ.rootMultiplicity 1 = 1 := by
    have hpos := (rootMultiplicity_pos hρ0).2 (by simpa [IsRoot] using hρ1)
    have hnot : ¬ 1 < ρ.rootMultiplicity 1 := by
      intro hlt
      exact hρd1' (by simpa [IsRoot] using ((one_lt_rootMultiplicity_iff_isRoot hρ0).1 hlt).2)
    omega
  let S : ℂ[X] := N /ₘ (X - C 1) ^ 3
  let ρ1 : ℂ[X] := ρ /ₘ (X - C 1)
  have hSmul : (X - C 1) ^ 3 * S = N := by
    simpa [S, hmult] using N.pow_mul_divByMonic_rootMultiplicity_eq 1
  have hρmul : (X - C 1) * ρ1 = ρ := by
    simpa [ρ1, hρmult, pow_one] using ρ.pow_mul_divByMonic_rootMultiplicity_eq 1
  have hρ1eval : ρ1.eval 1 = ρ.derivative.eval 1 := by
    have hd := congrArg derivative hρmul
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul] at hd
    simpa [eval_add, eval_mul, eval_sub, eval_X, eval_C] using congrArg (fun p => p.eval 1) hd
  have hSeval : S.eval 1 = -ρ.derivative.eval 1 / 6 := by
    have hfact := eval_iterate_derivative_rootMultiplicity (p := N) (t := (1 : ℂ))
    have hS : N /ₘ (X - C 1) ^ 3 = S := by simp [S]
    rw [hmult, nsmul_eq_mul, hNd3, hS] at hfact
    norm_num at hfact
    refine (eq_div_iff (by norm_num : (6 : ℂ) ≠ 0)).mpr ?_
    rw [mul_comm]; exact hfact.symm
  have hρ1ne : ρ1 ≠ 0 := fun h => hρ0 (by simp [← hρmul, h])
  have hSdeg : S.natDegree ≤ k - 2 := by
    have hSne : S ≠ 0 := fun hS => hNne (by simp [← hSmul, hS])
    have hdeg : N.natDegree = 3 + S.natDegree := by
      rw [← hSmul, natDegree_mul (pow_ne_zero 3 (X_sub_C_ne_zero _)) hSne,
        (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  have hρ1deg : ρ1.natDegree = k - 1 := by
    have hdeg : ((X - C 1) * ρ1).natDegree = 1 + ρ1.natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hρ1ne, natDegree_X_sub_C]
    rw [hρmul, hρdeg] at hdeg
    omega
  have hden0 : (ρ1.reflect (k - 1)).eval 0 ≠ 0 := by
    have hrev : ρ1.reflect (k - 1) = ρ1.reverse := by rw [reverse, hρ1deg]
    rw [hrev, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hρ1ne
  exact ⟨by simpa [S] using hSeval, by simpa [ρ1] using hρ1eval, by simpa [S] using hSmul,
    by simpa [ρ1] using hρmul, by simpa [S] using (by omega : S.natDegree ≤ (k - 1) - 1),
    by simpa [ρ1] using hρ1deg, by simpa [ρ1] using hden0⟩

theorem dahlquist_defect_sub_trapezoid {ρ σ N S ρ1 : ℂ[X]}
    (hN : N = C 2 * (X - C 1) * σ - (X + C 1) * ρ)
    (hSmul : (X - C 1) ^ 3 * S = N) (hρmul : (X - C 1) * ρ1 = ρ)
    (houtside : ∀ z : ℂ, 1 < ‖z‖ → ρ.eval z ≠ 0) {z : ℂ} (hz : 1 < ‖z‖) :
    dahlquistDefect S ρ1 z = σ.eval z / ρ.eval z - (z + 1) / (2 * (z - 1)) := by
  have hz1 : z ≠ 1 := by intro hz1; simp [hz1, norm_one] at hz
  have hρz := houtside z hz
  have hNeval : N.eval z = 2 * (z - 1) * σ.eval z - (z + 1) * ρ.eval z := by
    simp [hN, eval_sub, eval_mul, eval_add, eval_C, eval_X]
  have hSpow : N.eval z = (z - 1) ^ 3 * S.eval z := by
    rw [← hSmul, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hρpow : ρ.eval z = (z - 1) * ρ1.eval z := by
    rw [← hρmul, eval_mul, eval_sub, eval_X, eval_C]
  have hρ1z : ρ1.eval z ≠ 0 := by intro h; exact hρz (by simp [hρpow, h])
  have hdiv : (z - 1) ^ 2 * S.eval z = 2 * σ.eval z - (z + 1) * ρ1.eval z := by
    have hN' : (z - 1) ^ 3 * S.eval z =
        2 * (z - 1) * σ.eval z - (z + 1) * ((z - 1) * ρ1.eval z) := by
      rw [← hSpow, hNeval, hρpow]
    have hfac : (z - 1) ^ 3 * S.eval z = (z - 1) * ((z - 1) ^ 2 * S.eval z) := by ring
    have hrhs : 2 * (z - 1) * σ.eval z - (z + 1) * ((z - 1) * ρ1.eval z) =
        (z - 1) * (2 * σ.eval z - (z + 1) * ρ1.eval z) := by ring
    rw [hfac, hrhs] at hN'
    exact mul_left_cancel₀ (sub_ne_zero.mpr hz1) hN'
  simp only [dahlquistDefect]
  rw [hρpow]
  field_simp [hρ1z, sub_ne_zero.mpr hz1]
  rw [hdiv]
  ring

theorem dahlquist_defect_re_neg {S ρ1 : ℂ[X]} {c : ℂ} (hSeval : S.eval 1 = -c / 6)
    (hρ1eval : ρ1.eval 1 = c) (hc : c ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (dahlquistDefect S ρ1 ((1 : ℂ) + t)).re < 0 := by
  let g : ℝ → ℂ := fun t => S.eval ((1 : ℂ) + t) / (2 * ρ1.eval ((1 : ℂ) + t))
  have hg0 : g 0 = -1 / 12 := by
    simp only [g, ofReal_zero, add_zero, hSeval, hρ1eval]; field_simp [hc]; ring
  have hgcont : ContinuousAt g 0 := ContinuousAt.div
    (S.differentiable.continuous.continuousAt.comp
      (continuous_const.add continuous_ofReal).continuousAt)
    ((continuous_const.mul (ρ1.differentiable.continuous.comp
      (continuous_const.add continuous_ofReal))).continuousAt)
    (by simp only [ofReal_zero, add_zero]
        exact mul_ne_zero two_ne_zero (by simpa [hρ1eval] using hc))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hgcont (1 / 24) (by norm_num)
  refine ⟨δ / 2, by linarith, ?_⟩
  set t : ℝ := δ / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have hdist : dist t (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0, ht]; linarith
  have hclose : ‖g t - g 0‖ < 1 / 24 := by simpa [dist_eq_norm] using hδ hdist
  have hre : (g t).re < -1 / 24 := by
    have hsub : |(g t).re - (g 0).re| ≤ ‖g t - g 0‖ := by
      simpa [sub_re] using abs_re_le_norm (g t - g 0)
    have hg0re : (g 0).re = -1 / 12 := by simp [hg0]
    rw [hg0re] at hsub
    linarith [abs_lt.mp (lt_of_le_of_lt hsub hclose)]
  have hdef : dahlquistDefect S ρ1 ((1 : ℂ) + t) = (t : ℂ) * g t := by
    simp only [dahlquistDefect, g]
    rw [add_sub_cancel_left]
    exact mul_div_assoc (t : ℂ) _ _
  rw [hdef, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [hre, ht0]

theorem exists_unitCircle_tendsto_of_annulus {w : ℕ → ℂ}
    (hw : ∀ n : ℕ, 1 - 1 / (n + 2 : ℝ) < ‖w n‖ ∧ ‖w n‖ < 1) :
    ∃ ω : ℂ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 ω) ∧ ‖ω‖ = 1 ∧
      ω ≠ 0 := by
  have hmem : ∀ n, w n ∈ ball (0 : ℂ) 1 := fun n => by
    rw [mem_ball_iff_norm, sub_zero]; exact (hw n).2
  obtain ⟨ω, -, ψ, hψ, htend⟩ :=
    tendsto_subseq_of_bounded (isBounded_ball (x := (0 : ℂ)) (r := 1)) hmem
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hlow : Tendsto (fun n => 1 - 1 / ((ψ n : ℝ) + 2)) atTop (𝓝 1) := by
    have hcast : Tendsto (fun n => (ψ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hψtop
    have hden : Tendsto (fun n => (ψ n : ℝ) + 2) atTop atTop := hcast.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n => 1 / ((ψ n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using hden.inv_tendsto_atTop.const_mul (1 : ℝ)
    simpa using tendsto_const_nhds.sub hinv
  have hnorm : Tendsto (fun n => ‖w (ψ n)‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => le_of_lt (hw (ψ n)).1) (fun n => le_of_lt (hw (ψ n)).2)
  have hωnorm : ‖ω‖ = 1 := by
    have hlim := (continuous_norm.tendsto ω).comp htend
    simpa using tendsto_nhds_unique hlim hnorm
  have hωne : ω ≠ 0 := by intro h; simp [h, norm_zero] at hωnorm
  exact ⟨ω, ψ, hψ, htend, hωnorm, hωne⟩

theorem dahlquist_re_nonneg_of_annulus {S ρ1 : ℂ[X]} {m : ℕ} {ε ρann : ℝ} {w0 : ℂ}
    (_hε : 0 < ε) (hρ0 : 0 ≤ ρann) (hρlt : ρann < 1) (hw0 : ‖w0‖ < 1)
    (hden : ∀ w : ℂ, ‖w‖ < 1 → (ρ1.reflect m).eval w ≠ 0)
    (hann : ∀ w : ℂ, ρann < ‖w‖ → ‖w‖ < 1 → -ε < (dahlquistPhi S ρ1 m w).re) :
    -ε ≤ (dahlquistPhi S ρ1 m w0).re := by
  set r : ℝ := (max ρann ‖w0‖ + 1) / 2 with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, lt_div_iff₀ (by norm_num)]
    linarith [le_max_left ρann ‖w0‖, hρ0, norm_nonneg w0]
  have hr1 : r < 1 := by rw [hrdef, div_lt_iff₀ (by norm_num)]; linarith [max_lt hρlt hw0]
  have hw0r : ‖w0‖ < r := by
    rw [hrdef, lt_div_iff₀ (by norm_num)]; linarith [le_max_right ρann ‖w0‖, hw0]
  have hrann : ρann < r := by
    rw [hrdef, lt_div_iff₀ (by norm_num)]; linarith [le_max_left ρann ‖w0‖, hρlt]
  have hdiff : DiffContOnCl ℂ (fun w => exp (-dahlquistPhi S ρ1 m w)) (ball 0 r) := by
    unfold dahlquistPhi
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr0.ne']
    refine DifferentiableOn.cexp ?_
    refine DifferentiableOn.neg ?_
    refine DifferentiableOn.div ?_ ?_ ?_
    · exact ((differentiable_id.const_sub 1).differentiableOn).mul
        (S.reflect (m - 1)).differentiable.differentiableOn
    · exact ((differentiable_const (c := (2 : ℂ))).mul
        (ρ1.reflect m).differentiable).differentiableOn
    · intro w hw
      have hwn : ‖w‖ ≤ r := by simpa using (mem_closedBall_iff_norm.mp hw)
      exact mul_ne_zero two_ne_zero (hden w (hwn.trans_lt hr1))
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r),
      ‖exp (-dahlquistPhi S ρ1 m w)‖ ≤ Real.exp ε := by
    rw [frontier_ball 0 hr0.ne']
    intro w hw
    rw [mem_sphere_iff_norm, sub_zero] at hw
    have hre : -ε < (dahlquistPhi S ρ1 m w).re :=
      hann w (by linarith [hw, hrann]) (by linarith [hw, hr1])
    rw [norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (le_of_lt (by linarith [hre]))
  have hwball : w0 ∈ closure (ball (0 : ℂ) r) := by
    rw [closure_ball 0 hr0.ne', mem_closedBall_iff_norm, sub_zero]
    exact hw0r.le
  have hle := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hwball
  rw [norm_exp, neg_re] at hle
  linarith [(Real.exp_le_exp).1 hle]

theorem dahlquist_reflect_eval_ne_zero {ρ ρ1 : ℂ[X]} {m : ℕ} (hmρ : ρ1.natDegree = m)
    (hρmul : (X - C 1) * ρ1 = ρ) (houtside : ∀ z : ℂ, 1 < ‖z‖ → ρ.eval z ≠ 0)
    (hden0 : (ρ1.reflect m).eval 0 ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) :
    (ρ1.reflect m).eval w ≠ 0 := by
  by_cases hw0 : w = 0
  · simpa [hw0] using hden0
  have hz : 1 < ‖w⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hw
  intro hzero
  have hρ1z : ρ1.eval w⁻¹ = 0 := by
    have h := eval_inv_eq_reflect_mul_pow (p := ρ1) (N := m) (by rw [hmρ]) hw0
    rw [hzero, zero_mul] at h
    exact h
  have hroot : ρ.eval w⁻¹ = 0 := by
    rw [← hρmul, eval_mul, eval_sub, eval_X, eval_C, hρ1z, mul_zero]
  exact houtside _ hz hroot

section DahlquistExterior

variable {k : ℕ} {a b : Fin (k + 1) → ℝ} {ρ σ S ρ1 : ℂ[X]} {m : ℕ}
variable (hstab : IsMultistepAStable a b)
variable (hρeq : ρ = multistepPolynomial a) (hσeq : σ = multistepPolynomial b)
variable (hmpos : 1 ≤ m) (hmS : S.natDegree ≤ m - 1) (hmρ : ρ1.natDegree = m)
variable (hρmul : (X - C 1) * ρ1 = ρ)
variable (hρ1eval : ρ1.eval 1 = ρ.derivative.eval 1) (hρd1' : ρ.derivative.eval 1 ≠ 0)
variable (hden0 : (ρ1.reflect m).eval 0 ≠ 0)
variable (houtside : ∀ z : ℂ, 1 < ‖z‖ → ρ.eval z ≠ 0)
variable (hdefect : ∀ z : ℂ, 1 < ‖z‖ → dahlquistDefect S ρ1 z =
  σ.eval z / ρ.eval z - (z + 1) / (2 * (z - 1)))

include hmpos hmS hmρ
theorem dahlquist_reflect_defect {w : ℂ} (hw : w ≠ 0) :
    dahlquistPhi S ρ1 m w = dahlquistDefect S ρ1 w⁻¹ := by
  have hSz := eval_inv_eq_reflect_mul_pow (p := S) (N := m - 1) hmS hw
  have hρz := eval_inv_eq_reflect_mul_pow (p := ρ1) (N := m) (by rw [hmρ]) hw
  simp only [dahlquistPhi, dahlquistDefect, hSz, hρz]
  have hm1 : (m - 1) + 1 = m := by omega
  have hwpow : (w⁻¹) ^ m = (w⁻¹) ^ (m - 1) * w⁻¹ := by
    have hpow := pow_succ (w⁻¹) (m - 1)
    rwa [hm1] at hpow
  rw [hwpow]
  field_simp [hw]

theorem dahlquist_phi_re_eventually_at_one {w : ℕ → ℂ} {ψ : ℕ → ℕ} {ε : ℝ}
    (hρ1ne : ρ1.eval 1 ≠ 0)
    (hzt : Tendsto (fun n => (w (ψ n))⁻¹) atTop (𝓝 1))
    (hlow : ∀ n, 1 - 1 / ((ψ n : ℝ) + 2) < ‖w (ψ n)‖) (hε : 0 < ε) :
    ∀ᶠ n in atTop, -ε < (dahlquistPhi S ρ1 m (w (ψ n))).re := by
  have hcont : ContinuousAt (dahlquistDefect S ρ1) 1 := ContinuousAt.div
    ((continuous_id.sub continuous_const).continuousAt.mul
      S.differentiable.continuous.continuousAt)
    (continuous_const.mul ρ1.differentiable.continuous).continuousAt
    (mul_ne_zero two_ne_zero hρ1ne)
  have htendδ : Tendsto (fun n => dahlquistDefect S ρ1 ((w (ψ n))⁻¹)) atTop
      (𝓝 (dahlquistDefect S ρ1 1)) := hcont.tendsto.comp hzt
  have hδ1 : dahlquistDefect S ρ1 1 = 0 := by simp [dahlquistDefect, sub_self, zero_mul, zero_div]
  have hre0 : Tendsto (re ∘ fun n => dahlquistDefect S ρ1 ((w (ψ n))⁻¹)) atTop (𝓝 0) := by
    simpa [hδ1] using continuous_re.continuousAt.tendsto.comp htendδ
  filter_upwards [hre0.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with n hn
  rw [Function.comp_apply, Real.dist_eq, sub_zero] at hn
  have hφn : dahlquistDefect S ρ1 ((w (ψ n))⁻¹) = dahlquistPhi S ρ1 m (w (ψ n)) := by
    symm
    apply dahlquist_reflect_defect hmpos hmS hmρ
    intro h
    linarith [(one_sub_nat_inv_bounds (ψ n)).1, hlow n, (by simp [h] : ‖w (ψ n)‖ = 0)]
  rw [hφn] at hn
  exact (abs_lt.mp hn).1

omit hmpos hmS hmρ
include hstab hρeq hσeq hmpos hmS hmρ hdefect
theorem dahlquist_phi_re_eventually_off_one {w : ℕ → ℂ} {ψ : ℕ → ℕ} {ζ0 : ℂ} {ε : ℝ}
    (hζ : ‖ζ0‖ = 1) (hζ1 : ζ0 ≠ 1) (hzt : Tendsto (fun n => (w (ψ n))⁻¹) atTop (𝓝 ζ0))
    (hlow : ∀ n, 1 - 1 / ((ψ n : ℝ) + 2) < ‖w (ψ n)‖) (hup : ∀ n, ‖w (ψ n)‖ < 1)
    (hε : 0 < ε) : ∀ᶠ n in atTop, -ε < (dahlquistPhi S ρ1 m (w (ψ n))).re := by
  have htrap : Tendsto ((fun u : ℂ => ((u + 1) / (2 * (u - 1))).re) ∘
      fun n => (w (ψ n))⁻¹) atTop (𝓝 0) := by
    have hne : ζ0 - 1 ≠ 0 := sub_ne_zero.mpr hζ1
    have hfun : ContinuousAt (fun u : ℂ => ((u + 1) / (2 * (u - 1))).re) ζ0 :=
      Complex.continuous_re.continuousAt.comp (ContinuousAt.div
        (continuous_id.add continuous_const).continuousAt
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
        (mul_ne_zero two_ne_zero hne))
    simpa [trapezoidalSymbol_re_eq_zero hζ hζ1] using hfun.tendsto.comp hzt
  filter_upwards [htrap.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with n hn
  rw [Function.comp_apply, Real.dist_eq, sub_zero] at hn
  have hzn : 1 < ‖(w (ψ n))⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (lt_of_le_of_lt (one_sub_nat_inv_bounds (ψ n)).1 (hlow n))).2 (hup n)
  have hreσ : 0 ≤ (σ.eval ((w (ψ n))⁻¹) / ρ.eval ((w (ψ n))⁻¹)).re := by
    simpa [hρeq, hσeq] using re_div_multistep_nonneg hstab hzn
  have hwne : w (ψ n) ≠ 0 := by intro h; simp [h, norm_zero] at hzn; linarith
  rw [dahlquist_reflect_defect hmpos hmS hmρ hwne, hdefect _ hzn, sub_re]
  have hbounds := abs_lt.mp hn
  linarith [hbounds.1, hbounds.2, hreσ]

omit hstab hρeq hσeq hmpos hmS hmρ hdefect
include hstab hρeq hσeq hmpos hmS hmρ hρmul hρ1eval hρd1' hden0 houtside hdefect
theorem dahlquist_defect_re_nonneg {z : ℂ} (hz : 1 < ‖z‖) :
    0 ≤ (dahlquistDefect S ρ1 z).re := by
  let w0 : ℂ := z⁻¹
  have hzne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hz; linarith
  have hw0 : ‖w0‖ < 1 := by
    simp only [w0]; rw [norm_inv, inv_eq_one_div]
    exact (div_lt_one (lt_trans zero_lt_one hz)).mpr hz
  have hw0ne : w0 ≠ 0 := by simpa [w0] using inv_ne_zero hzne
  have hφw0 : dahlquistPhi S ρ1 m w0 = dahlquistDefect S ρ1 z := by
    simpa [w0, inv_inv] using dahlquist_reflect_defect hmpos hmS hmρ hw0ne
  suffices 0 ≤ (dahlquistPhi S ρ1 m w0).re by simpa [hφw0] using this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden (w : ℂ) (hw : ‖w‖ < 1) : (ρ1.reflect m).eval w ≠ 0 :=
    dahlquist_reflect_eval_ne_zero hmρ hρmul houtside hden0 hw
  have hann : ∃ ρann : ℝ, 0 ≤ ρann ∧ ρann < 1 ∧ ∀ u : ℂ, ρann < ‖u‖ → ‖u‖ < 1 →
      -ε < (dahlquistPhi S ρ1 m u).re := by
    by_contra hnot
    push Not at hnot
    choose w hw using fun n : ℕ => hnot (1 - 1 / (n + 2 : ℝ)) (one_sub_nat_inv_bounds n).1
      (one_sub_nat_inv_bounds n).2
    obtain ⟨ω, ψ, -, htend, hωnorm, hωne⟩ := exists_unitCircle_tendsto_of_annulus
      (fun n => ⟨(hw n).1, (hw n).2.1⟩)
    let ζ0 : ℂ := ω⁻¹
    have hζ : ‖ζ0‖ = 1 := by simp [ζ0, norm_inv, hωnorm]
    have hzt : Tendsto (fun n => (w (ψ n))⁻¹) atTop (𝓝 ζ0) :=
      (continuousAt_inv₀ hωne).tendsto.comp htend
    have hbad n : (dahlquistPhi S ρ1 m (w (ψ n))).re ≤ -ε := (hw (ψ n)).2.2
    have hgood : ∀ᶠ n in atTop, -ε < (dahlquistPhi S ρ1 m (w (ψ n))).re := by
      by_cases hζ1 : ζ0 = 1
      · exact dahlquist_phi_re_eventually_at_one hmpos hmS hmρ (hρ1eval.trans_ne hρd1')
          (by simpa [hζ1] using hzt) (fun n => (hw (ψ n)).1) hε
      · exact dahlquist_phi_re_eventually_off_one hstab hρeq hσeq hmpos hmS hmρ hdefect hζ hζ1
          hzt (fun n => (hw (ψ n)).1) (fun n => (hw (ψ n)).2.1) hε
    obtain ⟨n, hn⟩ := hgood.exists
    exact not_lt_of_ge (hbad n) hn
  obtain ⟨ρann, hρ0, hρlt, hρann⟩ := hann
  linarith [dahlquist_re_nonneg_of_annulus hε hρ0 hρlt hw0 hden hρann]
end DahlquistExterior

/-- **Gap 15.5.** The second Dahlquist barrier for an A-stable linear
multistep method with a nonzero leading coefficient. (For `k = 0` the order conditions
contradict `a 0 ≠ 0`.) -/
theorem multistep_order_le_two_of_isMultistepAStable {k p : ℕ}
    (a b : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0) (hstab : IsMultistepAStable a b)
    (hp : MultistepHasOrder a b p) : p ≤ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [multistepHasOrder_iff] at hp
    have hsum : a 0 = 0 := by simpa [Fin.sum_univ_one] using hp.1
    have hlast : a (Fin.last 0) = 0 := by simpa [Fin.last, Fin.ext_iff] using hsum
    exact False.elim (absurd hlast ha)
  by_contra hp2
  have hord : MultistepHasOrder a b 3 := hp.mono (by omega : 3 ≤ p)
  let ρ := multistepPolynomial a
  let σ := multistepPolynomial b
  have hρdeg : ρ.natDegree = k := natDegree_multistepPolynomial_of_last_ne_zero a ha
  obtain ⟨hρ1, hρd1, hρd2⟩ := multistep_low_jet (hord.mono (by omega))
  have hρd3 := multistep_third_jet hord hρd2
  have hstabρ : IsZeroStable ρ := by
    simpa [ρ, C_0, zero_mul, sub_zero] using hstab 0 (by simp)
  rw [isZeroStable_iff] at hstabρ
  have hρd1' : ρ.derivative.eval 1 ≠ 0 := (hstabρ.2 1 hρ1).2 norm_one
  let N : ℂ[X] := C 2 * (X - C 1) * σ - (X + C 1) * ρ
  have hσdeg : σ.natDegree ≤ k := natDegree_multistepPolynomial_le b
  obtain ⟨hN1, hNd1, hNd2, hNd3⟩ :=
    dahlquistSymbol_iterate_derivative_one hρ1 hρd1 hρd2 hρd3
  have hNdeg : N.natDegree ≤ k + 1 := dahlquistSymbol_natDegree_le hρdeg hσdeg
  have hNd3ne : (derivative^[3] N).eval 1 ≠ 0 := hNd3.trans_ne (neg_ne_zero.mpr hρd1')
  obtain ⟨hNne, hmult⟩ := dahlquistSymbol_rootMultiplicity_eq_three hN1 hNd1 hNd2 hNd3ne
  have hk : 2 ≤ k := two_le_k_of_dahlquistSymbol hNdeg hNd3ne
  obtain ⟨hSeval, hρ1eval, hSmul, hρmul, hmS, hmρ, hden0⟩ := dahlquist_symbol_quotients
    hstabρ.1 hρ1 hρd1' hρdeg hNne hmult hNd3 hk hNdeg
  let S : ℂ[X] := N /ₘ (X - C 1) ^ 3
  let ρ1 : ℂ[X] := ρ /ₘ (X - C 1)
  let m : ℕ := k - 1
  have hmpos : 1 ≤ m := by omega
  have houtside (z : ℂ) (hz : 1 < ‖z‖) : ρ.eval z ≠ 0 :=
    fun hzero => not_lt_of_ge (hstabρ.2 z hzero).1 hz
  obtain ⟨t, ht0, ht⟩ := dahlquist_defect_re_neg hSeval hρ1eval hρd1'
  have hnorm : 1 < ‖(1 : ℂ) + t‖ := by
    rw [← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith : 0 < 1 + t)]; linarith
  have hpos := dahlquist_defect_re_nonneg hstab rfl rfl hmpos hmS hmρ hρmul hρ1eval hρd1'
    hden0 houtside (fun z hz => dahlquist_defect_sub_trapezoid rfl hSmul hρmul houtside hz) hnorm
  exact not_lt_of_ge hpos ht

end NASC
