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
# Stiff problems and geometric integration

Runge--Kutta and multistep stability, regular differential-algebraic pencils, exponential
Euler, quadratic invariants, modified equations and splitting. See section 15. The
B-stability proof uses Mathlib's square root of a positive semidefinite matrix. The
Weierstrass decomposition uses Mathlib's Fitting decomposition. The Strang expansion uses
Mathlib's Taylor remainder for analytic functions and the divisibility of polynomials with
vanishing low-order coefficients.

## Main definitions

* `NASC.RungeKuttaTableau.stabilityFunction`: `R(z) = 1 + z bᵀ (I - zA)⁻¹ 𝟙`.
* `NASC.expPadeNumerator`: the numerator of the `(k, j)` Padé approximant to `exp`.
* `NASC.IsAStable`: A-stability of a rational function `P / Q`.
* `NASC.IsMultistepAStable`: A-stability of a linear multistep method.

## Main results

* `NASC.RungeKuttaTableau.stabilityFunction_eq_detRatio`: `R(z) = det(I - zA + z𝟙bᵀ) /
  det(I - zA)`.
* `NASC.expPade_isAStable_iff` (Ehle), `NASC.multistep_order_le_two_of_isMultistepAStable`
  (second Dahlquist barrier).
* `NASC.RungeKuttaTableau.norm_update_sub_le_of_algebraicStability` (B-stability),
  `NASC.RungeKuttaTableau.quadratic_update_eq`.
* `NASC.exists_weierstrassDecomposition`, `NASC.exponentialEuler_error_le`.
* `NASC.modifiedField_firstCorrection_eq`, `NASC.energy_error_le_of_modifiedEnergy`,
  `NASC.strang_exp_sub_corrected_exp_isBigO`.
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

/-- The change in squared separation of two Runge–Kutta updates has a stage contribution and
a quadratic term with the algebraic stability coefficients. -/
private theorem RungeKuttaTableau.sq_norm_step_balance {s : ℕ} (T : RungeKuttaTableau s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : H) (h : ℝ) (hh : 0 ≤ h) (k Z : Fin s → H)
    (hZ : ∀ i, Z i = d + h • ∑ j, T.A i j • k j) :
    let B := ∑ i, T.b i • k i
    let M := Matrix.of (fun i j ↦ T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j)
    ‖d + h • B‖ ^ 2 = ‖d‖ ^ 2 + 2 * h * (∑ i, T.b i * inner ℝ (k i) (Z i)) -
      h ^ 2 * (∑ i, ∑ j, M i j * inner ℝ (k i) (k j)) := by
  intro B M
  let P := fun i j ↦ inner ℝ (k i) (k j)
  have hprod : ∑ i, T.b i * inner ℝ (k i) (Z i) =
      inner ℝ d B + h * ∑ i, ∑ j, T.b i * T.A i j * P i j := by
    simp only [hZ, inner_add_right, real_inner_smul_right, inner_sum, mul_add,
      Finset.sum_add_distrib, B, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (T.b i * ·) (real_inner_comm d (k i))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [P]; ring
  have hBB : inner ℝ B B = ∑ i, ∑ j, T.b i * T.b j * P i j := by
    simp only [B, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [P]
      rw [real_inner_comm (k i) (k j)]
      ring
  have hswap : (∑ i, ∑ j, T.b j * T.A j i * P i j) = ∑ i, ∑ j, T.b i * T.A i j * P i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (T.b i * T.A i j * ·) (real_inner_comm (k i) (k j))
  have hM : (∑ i, ∑ j, M i j * P i j) = (2 * ∑ i, ∑ j, T.b i * T.A i j * P i j) - inner ℝ B B := by
    simp only [M, Matrix.of_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hswap, hBB, two_mul]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, real_inner_smul_right, hprod]
  have hBnorm : ‖B‖ ^ 2 = inner ℝ B B := (real_inner_self_eq_norm_sq B).symm
  rw [mul_pow, hBnorm, hM]
  ring

/-- **Gap 15.7.** Nonnegative weights and the positive semidefinite
algebraic stability matrix imply contractivity for any pair of stages. -/
theorem RungeKuttaTableau.norm_update_sub_le_of_algebraicStability {s : ℕ}
    (T : RungeKuttaTableau s)
    (hb : ∀ i, 0 ≤ T.b i)
    (hM : (Matrix.of fun i j ↦ T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j).PosSemidef)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℝ → H → H) (hdis : ∀ t u v, inner ℝ (f t u - f t v) (u - v) ≤ 0)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (x y : H) (X Y : Fin s → H)
    (hX : T.IsStageSolution f t h x X) (hY : T.IsStageSolution f t h y Y) :
    ‖T.update f t h x X - T.update f t h y Y‖ ≤ ‖x - y‖ := by
  let d := x - y
  let F := fun i ↦ f (t + T.c i * h) (X i)
  let G := fun i ↦ f (t + T.c i * h) (Y i)
  let k := fun i ↦ F i - G i
  let Z := fun i ↦ X i - Y i
  let M := Matrix.of (fun i j ↦ T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j)
  have hdiff (w : Fin s → ℝ) :
      (x + h • ∑ j, w j • F j) - (y + h • ∑ j, w j • G j) = d + h • ∑ j, w j • k j := by
    simp only [d, k, smul_sub, Finset.sum_sub_distrib]
    abel
  have hZ (i : Fin s) : Z i = d + h • ∑ j, T.A i j • k j := by
    have hx := (T.isStageSolution_iff f t h x X).mp hX i
    have hy := (T.isStageSolution_iff f t h y Y).mp hY i
    exact (congrArg₂ (· - ·) hx hy).trans (hdiff (T.A i))
  have hu : T.update f t h x X - T.update f t h y Y = d + h • ∑ i, T.b i • k i := by
    simpa only [RungeKuttaTableau.update_def] using hdiff T.b
  have hD : ∑ i, T.b i * inner ℝ (k i) (Z i) ≤ 0 := Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hb i) (hdis (t + T.c i * h) (X i) (Y i))
  have hS : 0 ≤ ∑ i, ∑ j, M i j * inner ℝ (k i) (k j) :=
    sum_mul_real_inner_nonneg_of_posSemidef hM k
  rw [hu]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [T.sq_norm_step_balance d h hh k Z hZ]
  have hD' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le hh) hD
  have hS' := mul_nonneg (sq_nonneg h) hS
  linarith only [hD', hS']

/-- In Fitting's decomposition, restriction to the range part is invertible and
restriction to the kernel part is nilpotent. -/
private theorem exists_fitting_restrictions {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (F : Module.End K E) :
    ∃ (U V : Submodule K E) (hU : ∀ x ∈ U, F x ∈ U) (hV : ∀ x ∈ V, F x ∈ V),
      IsCompl U V ∧ Function.Bijective (F.restrict hU) ∧ IsNilpotent (F.restrict hV) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp F.eventually_isCompl_ker_pow_range_pow
  let k := m + 1
  let U := LinearMap.range (F ^ k)
  let V := LinearMap.ker (F ^ k)
  have hc : IsCompl U V := (hm k (Nat.le_succ m)).symm
  have hcomm (x : E) : (F ^ k) (F x) = F ((F ^ k) x) := by
    change ((F ^ k) * F) x = (F * (F ^ k)) x
    rw [← pow_succ, pow_succ']
  have hU : ∀ x ∈ U, F x ∈ U := by
    rintro x ⟨y, rfl⟩
    exact ⟨F y, hcomm y⟩
  have hV : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    change (F ^ k) (F x) = 0
    rw [hcomm, LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨U, V, hU, hV, hc, ?_, ?_⟩
  · suffices hi : Function.Injective (F.restrict hU) from
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    have hx₀ : F x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxV : x.val ∈ V := by
      change (F ^ (m + 1)) x.val = 0
      rw [pow_succ, mul_apply_eq_comp, hx₀, map_zero]
    have h : x.val ∈ U ⊓ V := ⟨x.property, hxV⟩
    rw [hc.disjoint.eq_bot] at h
    simpa only [Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero] using h
  · refine ⟨k, LinearMap.ext fun x ↦ ?_⟩
    apply Subtype.ext
    rw [Module.End.pow_restrict]
    exact LinearMap.mem_ker.mp x.property

/-- Fitting's decomposition in a product basis gives one invertible and one nilpotent block. -/
private theorem exists_fitting_matrix {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (F : Module.End K E) :
    ∃ (r s : ℕ) (b : Module.Basis (Fin r ⊕ Fin s) K E)
      (R : Matrix (Fin r) (Fin r) K) (S : Matrix (Fin s) (Fin s) K),
      R.det ≠ 0 ∧ IsNilpotent S ∧ LinearMap.toMatrix b b F = Matrix.fromBlocks R 0 0 S := by
  obtain ⟨U, V, hU, hV, hc, hR, hS⟩ := exists_fitting_restrictions F
  let w := U.prodEquivOfIsCompl V hc
  let bu := Module.finBasis K U
  let bv := Module.finBasis K V
  let b := (bu.prod bv).map w
  let R := LinearMap.toMatrix bu bu (F.restrict hU)
  let S := LinearMap.toMatrix bv bv (F.restrict hV)
  refine ⟨_, _, b, R, S, ?_, ?_, ?_⟩
  · let e := LinearEquiv.ofBijective (F.restrict hU) hR
    exact (LinearEquiv.isUnit_det e bu bu).ne_zero
  · obtain ⟨k, hk⟩ := hS
    exact ⟨k, by rw [LinearMap.toMatrix_pow, hk, map_zero]⟩
  · have hF (p : U × V) : F (w p) = w ((F.restrict hU) p.1, (F.restrict hV) p.2) := by
      simp only [w, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.coe_restrict_apply]
    suffices LinearMap.toMatrix (bu.prod bv) (bu.prod bv)
        ((F.restrict hU).prodMap (F.restrict hV)) = Matrix.fromBlocks R 0 0 S by
      rw [← this]
      ext i j
      simp only [b, LinearMap.toMatrix_apply, Module.Basis.map_apply, hF,
        Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearMap.prodMap_apply]
    ext i j
    cases i <;> cases j <;>
      simp [R, S, LinearMap.toMatrix_apply]

/-- Normalize the two diagonal blocks by invertibility of the first block and by
invertibility of one minus a scalar multiple of a nilpotent matrix. -/
private theorem exists_weierstrass_normalizing_matrix {K : Type*} [Field K] {r s : ℕ}
    (z : K) {R : Matrix (Fin r) (Fin r) K} {S : Matrix (Fin s) (Fin s) K}
    (hR : R.det ≠ 0) (hS : IsNilpotent S) :
    ∃ (W : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K)
      (C : Matrix (Fin r) (Fin r) K) (N : Matrix (Fin s) (Fin s) K),
      W.det ≠ 0 ∧ IsNilpotent N ∧
        W * Matrix.fromBlocks (1 - z • R) 0 0 (1 - z • S) = Matrix.fromBlocks C 0 0 1 ∧
        W * Matrix.fromBlocks R 0 0 S = Matrix.fromBlocks 1 0 0 N := by
  let M := 1 - z • S
  have hunit : IsUnit M := (hS.smul z).isUnit_one_sub
  have hMd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hRd : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  let W := Matrix.fromBlocks R⁻¹ 0 0 M⁻¹
  refine ⟨W, R⁻¹ * (1 - z • R), M⁻¹ * S, ?_, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv R hRd)).ne_zero
      (Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv M hMd)).ne_zero
  · obtain ⟨k, hk⟩ := hS
    have hcomm : Commute M S := (Commute.one_left S).sub_left ((Commute.refl S).smul_left z)
    obtain ⟨inst⟩ := hunit.nonempty_invertible
    let _ := inst
    have hcomm' : Commute M⁻¹ S := (Matrix.invOf_eq_nonsing_inv M) ▸ hcomm.invOf_left
    exact ⟨k, by rw [hcomm'.mul_pow, hk, Matrix.mul_zero]⟩
  · change W * Matrix.fromBlocks (1 - z • R) 0 0 M = _
    simp [W, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hMd]
  · simp [W, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hRd]

/-- **Gap 15.9.** A regular pencil has a Weierstrass decomposition
with an ordinary differential block and a nilpotent algebraic block. -/
theorem exists_weierstrassDecomposition {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hregular : ∃ z : K, (A + z • B).det ≠ 0) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin n)
      (P Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K)
      (C : Matrix (Fin r) (Fin r) K) (N : Matrix (Fin s) (Fin s) K),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ IsNilpotent N ∧
      P * A.submatrix e e * Q = Matrix.fromBlocks C 0 0 1 ∧
      P * B.submatrix e e * Q = Matrix.fromBlocks 1 0 0 N := by
  classical
  obtain ⟨z, hz⟩ := hregular
  let D := A + z • B
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr hz
  let F := Matrix.toLin' (D⁻¹ * B)
  obtain ⟨r, s, b, R, S, hR, hS, hblocks⟩ := exists_fitting_matrix F
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card (Fin n) :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis (Pi.basisFun K _))
  let e := Fintype.equivOfCardEq hcard
  let b₀ := (Pi.basisFun K (Fin n)).reindex e.symm
  let P₀ := LinearMap.toMatrix b₀ b (Matrix.toLin' D⁻¹)
  let Q := LinearMap.toMatrix b b₀ (1 : Module.End K (Fin n → K))
  have hQ : Q.det ≠ 0 := (LinearEquiv.isUnit_det (LinearEquiv.refl K _) b b₀).ne_zero
  have hP₀ : P₀.det ≠ 0 := by
    have hi : IsUnit (D⁻¹).det := by
      exact Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv D hD)
    let ψ := Matrix.toLinearEquiv (Pi.basisFun K (Fin n)) D⁻¹ hi
    have hψ : (ψ : Module.End K (Fin n → K)) = Matrix.toLin' D⁻¹ := by
      change Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) D⁻¹ = _
      rw [Matrix.toLin_eq_toLin']
    exact (hψ ▸ LinearEquiv.isUnit_det ψ b₀ b).ne_zero
  have hP₀Q (M : Matrix (Fin n) (Fin n) K) :
      P₀ * M.submatrix e e * Q = LinearMap.toMatrix b b (Matrix.toLin' (D⁻¹ * M)) := by
    have he : M.submatrix e e = LinearMap.toMatrix b₀ b₀ (Matrix.toLin' M) := by
      ext i j
      simp [b₀, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    rw [he, Matrix.toLin'_mul]
    rw [Matrix.mul_assoc, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    rfl
  have hB : P₀ * B.submatrix e e * Q = Matrix.fromBlocks R 0 0 S := (hP₀Q B).trans hblocks
  have hA : P₀ * A.submatrix e e * Q = Matrix.fromBlocks (1 - z • R) 0 0 (1 - z • S) := by
    have he : D⁻¹ * A = 1 - z • (D⁻¹ * B) := by
      rw [eq_sub_iff_add_eq, ← Matrix.mul_smul, ← Matrix.mul_add]
      exact Matrix.nonsing_inv_mul D hD
    rw [hP₀Q, he, map_sub, map_smul, Matrix.toLin'_one, map_sub, map_smul, LinearMap.toMatrix_id]
    change 1 - z • LinearMap.toMatrix b b F = _
    rw [hblocks, Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one]
    simp only [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      smul_zero, neg_zero, add_zero]
  obtain ⟨W, C, N, hW, hN, hWA, hWB⟩ := exists_weierstrass_normalizing_matrix z hR hS
  refine ⟨r, s, e, W * P₀, Q, C, N, ?_, hQ, hN, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hW hP₀
  · simpa only [Matrix.mul_assoc] using congrArg (W * ·) hA |>.trans hWA
  · simpa only [Matrix.mul_assoc] using congrArg (W * ·) hB |>.trans hWB

/-- Applying a strongly continuous contraction family to a continuous path gives a continuous
integrand for exponential Euler on the step interval. -/
private theorem exponentialEuler_integrand_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → E →L[ℝ] E)
    (hS : ∀ t ≥ 0, ‖S t‖ ≤ 1) (hcont : ∀ x, Continuous fun t ↦ S t x)
    (F : ℝ → E) (hF : Continuous F) (h : ℝ) :
    ContinuousOn (fun t ↦ S (h - t) (F t)) (Icc 0 h) := by
  intro t _
  have hfixed : Tendsto (fun s ↦ S (h - s) (F t)) (𝓝[Icc 0 h] t) (𝓝 (S (h - t) (F t))) :=
    ((hcont (F t)).comp (continuous_const.sub continuous_id)).continuousWithinAt
  have hpath : Tendsto (fun s ↦ ‖F s - F t‖) (𝓝[Icc 0 h] t) (𝓝 0) := by
    have hf := hF.continuousWithinAt (x := t) (s := Icc 0 h)
    have hc : Tendsto (fun _ : ℝ ↦ F t) (𝓝[Icc 0 h] t) (𝓝 (F t)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hf.tendsto.sub hc).norm
  have hdiff : Tendsto (fun s ↦ S (h - s) (F s) - S (h - s) (F t))
      (𝓝[Icc 0 h] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hpath
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← map_sub]
    exact ((S _).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hS _ (sub_nonneg.mpr hs.2)))
  rw [ContinuousWithinAt]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hfixed

/-- The integral part of an exponential Euler defect preserves the integral of the pointwise
forcing bound under a contraction. -/
private theorem norm_exponentialEuler_integral_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → E →L[ℝ] E)
    (hS : ∀ t ≥ 0, ‖S t‖ ≤ 1) (F : ℝ → E) (G : E) {h M C : ℝ} (hh : 0 ≤ h)
    (hFG : ∀ t ∈ Ioc 0 h, ‖F t - G‖ ≤ M * t + C) :
    ‖∫ t in (0 : ℝ)..h, S (h - t) (F t) - S (h - t) G‖ ≤ M * (h ^ 2 / 2) + h * C := by
  have hlin : IntervalIntegrable (fun t : ℝ ↦ M * t) MeasureTheory.volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ ↦ C) MeasureTheory.volume 0 h :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le hh
    (f := fun t ↦ S (h - t) (F t) - S (h - t) G) ?_ (hlin.add hc)
  · rw [intervalIntegral.integral_add hlin hc,
      intervalIntegral.integral_const_mul M (fun x : ℝ ↦ x), integral_id,
      intervalIntegral.integral_const, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero,
      smul_eq_mul] at h
    exact h
  · exact Eventually.of_forall fun t ht ↦ calc
      ‖S (h - t) (F t) - S (h - t) G‖ = ‖S (h - t) (F t - G)‖ := by rw [map_sub]
      _ ≤ ‖F t - G‖ := ((S _).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hS _ (sub_nonneg.mpr ht.2)))
      _ ≤ _ := hFG t ht

/-- **Gap 15.11.** The exponential Euler method has first-order global error
for a contraction semigroup and time-Lipschitz forcing along the exact solution. -/
theorem exponentialEuler_error_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : ℝ → E →L[ℝ] E) (g : ℝ → E → E)
    (u : ℝ → E) (v : ℕ → E) {h L M : ℝ}
    (hh : 0 < h) (hL : 0 < L) (hM : 0 ≤ M)
    (hS : ∀ t ≥ 0, ‖S t‖ ≤ 1) (hcont : ∀ x, Continuous fun t ↦ S t x)
    (hg : ∀ t x y, ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    (hF : ∀ s t : ℝ, ‖g s (u s) - g t (u t)‖ ≤ M * |s - t|)
    (hstart : v 0 = u 0)
    (hex : ∀ n : ℕ, u ((n + 1 : ℕ) * h) = S h (u (n * h)) +
      ∫ t in (0 : ℝ)..h, S (h - t) (g (n * h + t) (u (n * h + t))))
    (hnum : ∀ n : ℕ, v (n + 1) = S h (v n) + ∫ t in (0 : ℝ)..h, S (h - t) (g (n * h) (v n)))
    (n : ℕ) :
    ‖u (n * h) - v n‖ ≤ M * h / (2 * L) * (Real.exp (L * n * h) - 1) := by
  let e (n : ℕ) := ‖u (n * h) - v n‖
  let B := M * h / (2 * L)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hM hh.le) (by positivity)
  have hrec (n : ℕ) : e (n + 1) ≤ (1 + L * h) * e n + L * h * B := by
    let F := fun t ↦ g (n * h + t) (u (n * h + t))
    let G := g (n * h) (v n)
    let A := fun t ↦ S (h - t) (F t)
    let D := fun t ↦ S (h - t) G
    have hFcont : Continuous F := by
      apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) ?_).continuous
      intro s t
      rw [Real.coe_toNNReal _ hM, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      simpa only [F, add_sub_add_left_eq_sub] using hF (n * h + s) (n * h + t)
    have hAi : IntervalIntegrable A MeasureTheory.volume 0 h := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hh.le]
      exact exponentialEuler_integrand_continuousOn S hS hcont F hFcont h
    have hDi : IntervalIntegrable D MeasureTheory.volume 0 h :=
      ((hcont G).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hnorm : ‖∫ t in (0 : ℝ)..h, A t - D t‖ ≤ M * (h ^ 2 / 2) + h * (L * e n) := by
      apply norm_exponentialEuler_integral_sub_le S hS F G hh.le
      intro t ht
      have hft := hF (n * h + t) (n * h)
      rw [add_sub_cancel_left, abs_of_nonneg ht.1.le] at hft
      have htriangle := dist_triangle (F t) (g (n * h) (u (n * h))) G
      simp only [dist_eq_norm] at htriangle
      exact htriangle.trans (add_le_add hft (hg _ _ _))
    have heq : u ((n + 1 : ℕ) * h) - v (n + 1) =
        S h (u (n * h) - v n) + ∫ t in (0 : ℝ)..h, A t - D t := by
      rw [hex n, hnum n, intervalIntegral.integral_sub hAi hDi, map_sub]
      dsimp only [A, D, F, G]
      abel
    calc
      e (n + 1) ≤ ‖S h (u (n * h) - v n)‖ + ‖∫ t in (0 : ℝ)..h, A t - D t‖ := by
        dsimp only [e]
        rw [heq]
        exact norm_add_le _ _
      _ ≤ e n + (M * (h ^ 2 / 2) + h * (L * e n)) :=
        add_le_add (((S h).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hS h hh.le))) hnorm
      _ = _ := by dsimp only [B]; field_simp; ring
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, hstart, sub_self, norm_zero, mul_zero,
      Real.exp_zero, le_refl]
  | succ n ih =>
      exact step_error_le_exponential hB (mul_nonneg hL.le hh.le) ih (hrec n)
        (by push_cast; ring)

/-- **Gap 15.13.** The symplectic coefficient identities preserve every
quadratic first integral. -/
theorem RungeKuttaTableau.quadratic_update_eq {s : ℕ} (T : RungeKuttaTableau s)
    (h : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (f : E → E) (hf : ∀ x, B x (f x) = 0)
    (t d : ℝ) (x : E) (Y : Fin s → E) (hY : T.IsStageSolution (fun _ ↦ f) t d x Y) :
    let y := T.update (fun _ ↦ f) t d x Y
    B y y = B x x := by
  intro y
  let k : Fin s → E := fun i ↦ f (Y i)
  let P : Fin s → Fin s → ℝ := fun i j ↦ B (k i) (k j)
  have hy : y = x + d • ∑ i, T.b i • k i := T.update_def _ _ _ _ _
  have hx (i : Fin s) : B x (k i) = -(d * ∑ j, T.A i j * P i j) := by
    have h0 : B (x + d • ∑ j, T.A i j • k j) (k i) = 0 :=
      ((T.isStageSolution_iff _ _ _ _ _).mp hY i).symm ▸ hf (Y i)
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul] at h0
    simp only [P, hB (k i)]
    linarith only [h0]
  have hyy : B y y = B x x + 2 * d * ∑ i, T.b i * B x (k i) +
      d ^ 2 * ∑ i, ∑ j, T.b i * T.b j * P i j := by
    let S := ∑ i, T.b i • k i
    have hxS : B x S = ∑ i, T.b i * B x (k i) := by
      simp only [S, map_sum, map_smul, smul_eq_mul]
    have hSS : B S S = ∑ i, ∑ j, T.b i * T.b j * P i j := by
      simp only [S, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).trans ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hB (k j) (k i)]; ring
    rw [hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB S x, hxS, hSS]
    ring
  have hsum : ∑ i, ∑ j, T.b i * T.b j * P i j = 2 * ∑ i, ∑ j, T.b i * T.A i j * P i j := by
    have hswap : ∑ i, ∑ j, T.b j * T.A j i * P i j = ∑ i, ∑ j, T.b i * T.A i j * P i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (T.b i * T.A i j * ·) (hB (k j) (k i))
    simp only [← h, add_mul, Finset.sum_add_distrib, hswap]
    ring
  have hbx : ∑ i, T.b i * B x (k i) = -(d * ∑ i, ∑ j, T.b i * T.A i j * P i j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx, mul_neg, neg_inj]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hyy, hsum, hbx]
  ring

/-- **Gap 15.15.** Matching the one-step series through second order
uniquely determines the first correction in the modified vector field. -/
theorem modifiedField_firstCorrection_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (f : E → E) (d g : E)
    (Φ : ℝ → E)
    (hstep : (fun h : ℝ ↦ Φ h - (x + h • f x + h ^ 2 • d)) =O[𝓝 0] (fun h ↦ h ^ 3))
    (hflow : (fun h : ℝ ↦ Φ h -
      (x + h • f x + h ^ 2 • (g + (1 / 2 : ℝ) • fderiv ℝ f x (f x))))
        =O[𝓝 0] (fun h ↦ h ^ 3)) :
    g = d - (1 / 2 : ℝ) • fderiv ℝ f x (f x) := by
  set w := d - (g + (1 / 2 : ℝ) • fderiv ℝ f x (f x))
  have key : (fun h : ℝ ↦ h ^ 2 • w) =O[𝓝 0] (fun h ↦ h ^ 3) :=
    (hflow.sub hstep).congr_left fun h ↦ by simp only [w, smul_sub]; abel
  have hw : (fun h : ℝ ↦ (h ^ 2)⁻¹ • (h ^ 2 • w)) =O[𝓝[≠] 0] (fun h ↦ (h ^ 2)⁻¹ * h ^ 3) :=
    (isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) _).smul (key.mono nhdsWithin_le_nhds)
  have hw' : (fun _ : ℝ ↦ w) =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
    refine hw.congr' ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with h hh
    · rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hh), one_smul]
    · field_simp
  have hlim : Tendsto (fun _ : ℝ ↦ w) (𝓝[≠] 0) (𝓝 0) :=
    hw'.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hw0 : w = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hneg : g - (d - (1 / 2 : ℝ) • fderiv ℝ f x (f x)) = -w := by
    simp only [w]
    abel
  rw [← sub_eq_zero, hneg, hw0, neg_zero]

/-- **Gap 15.16.** Exponentially small defects of the modified energy imply
long-time control of the original energy on the exponentially long step window. -/
theorem energy_error_le_of_modifiedEnergy {E : Type*} (H Hmod : E → ℝ) (x : ℕ → E)
    {h c C : ℝ} (hh : 0 < h) (p : ℕ)
    (hnear : ∀ j, |Hmod (x j) - H (x j)| ≤ C * h ^ p)
    (hdefect : ∀ j, |Hmod (x (j + 1)) - Hmod (x j)| ≤ h * Real.exp (-c / h))
    (n : ℕ) (hn : (n : ℝ) * h ≤ Real.exp (c / (2 * h))) :
    |H (x n) - H (x 0)| ≤ 2 * C * h ^ p + Real.exp (-c / (2 * h)) := by
  have htel (m : ℕ) : |Hmod (x m) - Hmod (x 0)| ≤ m * (h * Real.exp (-c / h)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc |Hmod (x (m + 1)) - Hmod (x 0)|
          ≤ |Hmod (x (m + 1)) - Hmod (x m)| + |Hmod (x m) - Hmod (x 0)| := abs_sub_le _ _ _
        _ ≤ h * Real.exp (-c / h) + m * (h * Real.exp (-c / h)) := add_le_add (hdefect m) ih
        _ = ((m + 1 : ℕ) : ℝ) * (h * Real.exp (-c / h)) := by push_cast; ring
  have hsplit : Real.exp (-c / (2 * h)) = Real.exp (c / (2 * h)) * Real.exp (-c / h) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp : (n : ℝ) * (h * Real.exp (-c / h)) ≤ Real.exp (-c / (2 * h)) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
  obtain ⟨a₁, a₂⟩ := abs_le.mp (hnear n)
  obtain ⟨b₁, b₂⟩ := abs_le.mp (hnear 0)
  obtain ⟨c₁, c₂⟩ := abs_le.mp (htel n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Strang

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Taylor polynomial at zero for the exponential, formalized by substituting a
polynomial argument into the first `n` series terms. -/
private def polynomialExpPartialSum (n : ℕ) (P : 𝔸[X]) : 𝔸[X] :=
  ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹) • P ^ j

/-- Evaluate a polynomial with algebra-valued coefficients on the central real line. -/
private def evalOnReal (t : ℝ) : 𝔸[X] →+* 𝔸 :=
  eval₂RingHom' (RingHom.id 𝔸) (algebraMap ℝ 𝔸 t)
    fun x ↦ (Algebra.commute_algebraMap_left t x).symm

/-- Evaluate a monomial on the central real line. -/
private theorem evalOnReal_monomial (t : ℝ) (n : ℕ) (a : 𝔸) :
    evalOnReal t (monomial n a) = t ^ n • a := by
  simp only [evalOnReal, eval₂RingHom'_apply, eval₂_monomial, RingHom.id_apply, ← map_pow,
    Algebra.smul_def]
  exact (Algebra.commutes _ _).symm

/-- Evaluation on the central real line commutes with real scalar multiplication. -/
private theorem evalOnReal_smul (t c : ℝ) (P : 𝔸[X]) :
    evalOnReal t (c • P) = c • evalOnReal t P := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  rw [Polynomial.algebraMap_apply]
  simp [evalOnReal]

/-- A polynomial with algebra-valued coefficients is continuous on the real line. -/
private theorem continuous_evalOnReal (P : 𝔸[X]) :
    Continuous (fun t : ℝ ↦ evalOnReal t P) :=
  P.continuous.comp (continuous_algebraMap ℝ 𝔸)

/-- Mathlib's power-series remainder for the exponential after substituting an argument of
order one. -/
private theorem exp_sub_polynomialExpPartialSum_isBigO [CompleteSpace 𝔸]
    (n : ℕ) (P : 𝔸[X]) (hP : (fun t : ℝ ↦ evalOnReal t P) =O[𝓝 0] (fun t : ℝ ↦ t)) :
    (fun t : ℝ ↦ NormedSpace.exp (evalOnReal t P) -
      evalOnReal t (polynomialExpPartialSum n P)) =O[𝓝 0] (fun t ↦ t ^ n) := by
  have h :=
    (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow n
  simp only [zero_add, FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq] at h
  have h₁ := h.comp_tendsto (hP.trans_tendsto tendsto_id)
  have h₂ := hP.norm_left.pow n
  apply (h₁.trans h₂).congr_left
  intro t
  simp only [Function.comp_apply, polynomialExpPartialSum, map_sum, evalOnReal_smul, map_pow]

/-- If a polynomial is divisible by `X ^ n`, its evaluation is of order at least `n`. -/
private theorem evalOnReal_isBigO_of_X_pow_dvd {n : ℕ} {P : 𝔸[X]}
    (h : X ^ n ∣ P) : (fun t : ℝ ↦ evalOnReal t P) =O[𝓝 0] (fun t ↦ t ^ n) := by
  obtain ⟨Q, rfl⟩ := h
  have hQc : ContinuousAt (fun t : ℝ ↦ evalOnReal t Q) 0 :=
    (continuous_evalOnReal Q).continuousAt
  have hQ := isBigO_const_of_tendsto hQc.tendsto (one_ne_zero (α := ℝ))
  have ht : (fun t : ℝ ↦ t ^ n) =O[𝓝 0] (fun t ↦ t ^ n) := isBigO_refl _ _
  have hb := ht.smul hQ
  apply hb.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ mul_one _)
  have hX : evalOnReal t (X : 𝔸[X]) = algebraMap ℝ 𝔸 t := by simp [evalOnReal]
  rw [map_mul, map_pow, hX, ← map_pow, ← Algebra.smul_def]

omit [NormedAlgebra ℝ 𝔸] in
/-- Retain the same order of error when multiplying two pairs of locally bounded
approximations in a normed ring. -/
private theorem strang_mul_sub_mul_isBigO {F G F₀ G₀ : ℝ → 𝔸} {w : ℝ → ℝ}
    (hF : (fun t ↦ F t - F₀ t) =O[𝓝 0] w)
    (hG : (fun t ↦ G t - G₀ t) =O[𝓝 0] w)
    (hF₀ : ContinuousAt F₀ 0) (hG₁ : ContinuousAt G 0) :
    (fun t ↦ F t * G t - F₀ t * G₀ t) =O[𝓝 0] w := by
  have h₁ := hF.mul (isBigO_const_of_tendsto hG₁.tendsto (one_ne_zero (α := ℝ)))
  have h₂ := (isBigO_const_of_tendsto hF₀.tendsto (one_ne_zero (α := ℝ))).mul hG
  simp only [mul_one] at h₁
  simp only [one_mul] at h₂
  have h := h₁.add h₂
  have heq (t : ℝ) : (F t - F₀ t) * G t + F₀ t * (G t - G₀ t) =
      F t * G t - F₀ t * G₀ t := by noncomm_ring
  exact h.congr_left heq

/-- Cubic commutator correction for the symmetric product. -/
private def strangCubicCorrection (A B : 𝔸) : 𝔸 :=
  let comm := fun X Y : 𝔸 ↦ X * Y - Y * X
  (-1 / 24 : ℝ) • comm A (comm A B) + (1 / 12 : ℝ) • comm B (comm B A)

/-- The product of the truncated exponential polynomials agrees with the corrected exponential
in degrees zero through four. -/
private theorem X_pow_five_dvd_strang_expPolynomial_sub (A B : 𝔸) :
    X ^ 5 ∣
      polynomialExpPartialSum 5 (monomial 1 ((1 / 2 : ℝ) • A)) *
        polynomialExpPartialSum 5 (monomial 1 B) *
        polynomialExpPartialSum 5 (monomial 1 ((1 / 2 : ℝ) • A)) -
      polynomialExpPartialSum 5 (monomial 1 (A + B) + monomial 3 (strangCubicCorrection A B)) := by
  refine X_pow_dvd_iff.mpr fun d hd ↦ ?_
  interval_cases d <;>
    simp only [polynomialExpPartialSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      strangCubicCorrection, coeff_sub, coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      pow_succ, pow_zero, one_mul, coeff_one, coeff_monomial, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [Nat.factorial] <;>
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, smul_add, smul_neg,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc] <;>
    module

/-- Exponential approximation by polynomials whose argument has zero constant coefficient. -/
private theorem exp_sub_polynomialExpPartialSum_isBigO_of_coeff_zero [CompleteSpace 𝔸]
    (n : ℕ) (P : 𝔸[X]) (hP : P.coeff 0 = 0) :
    (fun t : ℝ ↦ NormedSpace.exp (evalOnReal t P) -
      evalOnReal t (polynomialExpPartialSum n P)) =O[𝓝 0] (fun t ↦ t ^ n) := by
  apply exp_sub_polynomialExpPartialSum_isBigO
  have hd : X ^ 1 ∣ P := by simpa only [pow_one, X_dvd_iff] using hP
  simpa only [pow_one] using evalOnReal_isBigO_of_X_pow_dvd hd

/-- The Strang product with its cubic exponential correction, in terms of polynomials
evaluated on the central real line. -/
private theorem strang_evalOnReal_sub_corrected_exp_isBigO [CompleteSpace 𝔸]
    (A B : 𝔸) :
    let P : 𝔸[X] := monomial 1 ((1 / 2 : ℝ) • A)
    let Q : 𝔸[X] := monomial 1 B
    let S : 𝔸[X] := monomial 1 (A + B) + monomial 3 (strangCubicCorrection A B)
    (fun t : ℝ ↦ NormedSpace.exp (evalOnReal t P) * NormedSpace.exp (evalOnReal t Q) *
      NormedSpace.exp (evalOnReal t P) - NormedSpace.exp (evalOnReal t S))
      =O[𝓝 0] (fun t ↦ t ^ 5) := by
  intro P Q S
  let F := fun t : ℝ ↦ NormedSpace.exp (evalOnReal t P)
  let G := fun t : ℝ ↦ NormedSpace.exp (evalOnReal t Q)
  let E := fun t : ℝ ↦ NormedSpace.exp (evalOnReal t S)
  let p := polynomialExpPartialSum 5 P
  let q := polynomialExpPartialSum 5 Q
  let s := polynomialExpPartialSum 5 S
  have hp : (fun t ↦ F t - evalOnReal t p) =O[𝓝 0] (fun t ↦ t ^ 5) :=
    exp_sub_polynomialExpPartialSum_isBigO_of_coeff_zero 5 P (by simp [P, coeff_monomial])
  have hq : (fun t ↦ G t - evalOnReal t q) =O[𝓝 0] (fun t ↦ t ^ 5) :=
    exp_sub_polynomialExpPartialSum_isBigO_of_coeff_zero 5 Q (by simp [Q, coeff_monomial])
  have hs : (fun t ↦ E t - evalOnReal t s) =O[𝓝 0] (fun t ↦ t ^ 5) :=
    exp_sub_polynomialExpPartialSum_isBigO_of_coeff_zero 5 S (by simp [S, coeff_monomial])
  have hF : ContinuousAt F 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (evalOnReal 0 P)).continuousAt.comp
      (f := fun t : ℝ ↦ evalOnReal t P) (continuous_evalOnReal P).continuousAt
  have hG : ContinuousAt G 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (evalOnReal 0 Q)).continuousAt.comp
      (f := fun t : ℝ ↦ evalOnReal t Q) (continuous_evalOnReal Q).continuousAt
  have h₁ := strang_mul_sub_mul_isBigO hp hq (continuous_evalOnReal p).continuousAt hG
  have h₂ := strang_mul_sub_mul_isBigO h₁ hp ((continuous_evalOnReal p).mul
    (continuous_evalOnReal q)).continuousAt hF
  have h₃ := evalOnReal_isBigO_of_X_pow_dvd (X_pow_five_dvd_strang_expPolynomial_sub A B)
  have h₄ : (fun t : ℝ ↦ evalOnReal t p * evalOnReal t q * evalOnReal t p -
      evalOnReal t s) =O[𝓝 0] (fun t ↦ t ^ 5) := by
    simpa only [map_sub, map_mul, p, q, s, P, Q, S] using h₃
  have h := (h₂.add h₄).sub hs
  apply h.congr_left
  intro t
  abel

end Strang

/-- **Gap 15.17.** The symmetric Strang product in a complete normed real algebra (for
example square matrices with an operator norm) has the cubic commutator correction in the
exponential, up to a fifth-order defect. -/
theorem strang_exp_sub_corrected_exp_isBigO {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) :
    let comm := fun X Y : 𝔸 ↦ X * Y - Y * X
    let D := (-1 / 24 : ℝ) • comm A (comm A B) + (1 / 12 : ℝ) • comm B (comm B A)
    (fun t : ℝ ↦ NormedSpace.exp ((t / 2) • A) * NormedSpace.exp (t • B) *
      NormedSpace.exp ((t / 2) • A) - NormedSpace.exp (t • (A + B) + t ^ 3 • D))
      =O[𝓝 0] (fun t ↦ t ^ 5) := by
  have hA (t : ℝ) : evalOnReal t (monomial 1 ((1 / 2 : ℝ) • A)) = (t / 2) • A := by
    rw [evalOnReal_monomial, pow_one, smul_smul, mul_one_div]
  have hB (t : ℝ) : evalOnReal t (monomial 1 B) = t • B := by
    rw [evalOnReal_monomial, pow_one]
  have hS (t : ℝ) :
      evalOnReal t (monomial 1 (A + B) + monomial 3 (strangCubicCorrection A B)) =
        t • (A + B) + t ^ 3 • strangCubicCorrection A B := by
    rw [map_add, evalOnReal_monomial, evalOnReal_monomial, pow_one]
  have h := strang_evalOnReal_sub_corrected_exp_isBigO A B
  simp only [hA, hB, hS] at h
  simpa only [strangCubicCorrection] using h

end NASC
