module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.PowerSeries.Inverse
import NASC.Support.Analysis

/-!
# Linear multistep methods for initial value problems

The moment conditions, characteristic polynomial, and root condition for linear multistep
schemes in section 14 of the gap catalogue. The order characterization uses Mathlib’s Taylor
little-o estimate. The recurrence proof uses Mathlib’s complex polynomial factorization
and the action of the sequence shift on geometric sequences.

## Main definitions

* `NASC.multistepPolynomial`, `NASC.IsZeroStable`, `NASC.MultistepHasOrder`,
  `NASC.bdfPolynomial`.

## Main results

* `NASC.multistepHasOrder_iff_defect_isBigO`, `NASC.isZeroStable_iff_bounded_recurrence`,
  `NASC.multistep_order_le_dahlquist` (first Dahlquist barrier),
  `NASC.isZeroStable_bdfPolynomial_iff`.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial Asymptotics
open scoped Topology

/-- Characteristic polynomial of a real multistep coefficient vector. -/
def multistepPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) : ℂ[X] :=
  ∑ j, monomial j.val (a j : ℂ)

/-- The defining formula of `multistepPolynomial`. -/
theorem multistepPolynomial_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    multistepPolynomial a = ∑ j, monomial j.val (a j : ℂ) := by
  rfl

/-- Classical algebraic root condition for zero stability. -/
def IsZeroStable (ρ : ℂ[X]) : Prop :=
  ρ ≠ 0 ∧ ∀ z : ℂ, ρ.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.derivative.eval z ≠ 0)

/-- The defining property of `IsZeroStable`. -/
theorem isZeroStable_iff (ρ : ℂ[X]) :
    IsZeroStable ρ ↔
      ρ ≠ 0 ∧ ∀ z : ℂ, ρ.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.derivative.eval z ≠ 0) :=
  Iff.rfl

/-- Moment conditions for a linear multistep method of order at least $p$. -/
def MultistepHasOrder {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) : Prop :=
  (∑ j, a j) = 0 ∧ ∀ q < p, (∑ j, a j * (j.val : ℝ) ^ (q + 1)) =
    (q + 1) * ∑ j, b j * (j.val : ℝ) ^ q

/-- The defining property of `MultistepHasOrder`. -/
theorem multistepHasOrder_iff {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) :
    MultistepHasOrder a b p ↔ (∑ j, a j) = 0 ∧ ∀ q < p, (∑ j, a j * (j.val : ℝ) ^ (q + 1)) =
      (q + 1) * ∑ j, b j * (j.val : ℝ) ^ q :=
  Iff.rfl

/-- Moment cancellation in the two Taylor polynomials forming a multistep defect. -/
theorem multistepTaylorDefect_eq_top_monomial {k p : ℕ} {a b : Fin (k + 1) → ℝ}
    (h : MultistepHasOrder a b p) (f : ℝ → ℝ) (t : ℝ) :
    (∑ j, (a j * taylorWithinEval f p univ 0 ((j.val : ℝ) * t) -
      t * b j * taylorWithinEval (deriv f) p univ 0 ((j.val : ℝ) * t))) =
      -((∑ j, b j * (j.val : ℝ) ^ p) * (p.factorial : ℝ)⁻¹ *
        iteratedDeriv (p + 1) f 0) * t ^ (p + 1) := by
  let A (q : ℕ) := ((q + 1).factorial : ℝ)⁻¹ * t ^ (q + 1) * iteratedDeriv (q + 1) f 0
  let B := (p.factorial : ℝ)⁻¹ * t ^ (p + 1) * iteratedDeriv (p + 1) f 0
  have hsplit (j : Fin (k + 1)) :
      a j * taylorWithinEval f p univ 0 ((j.val : ℝ) * t) -
        t * b j * taylorWithinEval (deriv f) p univ 0 ((j.val : ℝ) * t) =
        f 0 * a j + (∑ q ∈ Finset.range p,
          A q * (a j * (j.val : ℝ) ^ (q + 1) - (q + 1) * (b j * (j.val : ℝ) ^ q))) -
        B * (b j * (j.val : ℝ) ^ p) := by
    have hF : a j * taylorWithinEval f p univ 0 ((j.val : ℝ) * t) =
        f 0 * a j + ∑ q ∈ Finset.range p, A q * (a j * (j.val : ℝ) ^ (q + 1)) := by
      rw [taylor_within_apply, Finset.sum_range_succ', mul_add]
      simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul, smul_eq_mul, sub_zero, Finset.mul_sum, mul_comm (a j) (f 0)]
      rw [add_comm (f 0 * a j)]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [A, mul_pow]
      ring
    have hG : t * b j * taylorWithinEval (deriv f) p univ 0 ((j.val : ℝ) * t) =
        (∑ q ∈ Finset.range p, A q * ((q + 1) * (b j * (j.val : ℝ) ^ q))) +
          B * (b j * (j.val : ℝ) ^ p) := by
      rw [taylor_within_apply, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [iteratedDerivWithin_univ, ← iteratedDeriv_succ', smul_eq_mul, sub_zero, mul_pow]
      unfold B
      congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [A, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        have hq : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hq]
      · ring
    rw [hF, hG, sub_add_eq_sub_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, h.1, mul_zero, zero_add]
  have hzero (q : ℕ) (hq : q ∈ Finset.range p) :
      A q * ((∑ j, a j * (j.val : ℝ) ^ (q + 1)) -
        ((q : ℝ) + 1) * ∑ j, b j * (j.val : ℝ) ^ q) = 0 := by
    rw [h.2 q (Finset.mem_range.mp hq), sub_self, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_sub]
  dsimp only [B]
  ring

/-- Evaluate the defect of a monomial of positive degree. -/
theorem multistepDefect_natPow_succ {k : ℕ} (a b : Fin (k + 1) → ℝ) (q : ℕ) (t : ℝ) :
    (∑ j, (a j * ((j.val : ℝ) * t) ^ (q + 1) -
      t * b j * deriv (fun x : ℝ ↦ x ^ (q + 1)) ((j.val : ℝ) * t))) =
      ((∑ j, a j * (j.val : ℝ) ^ (q + 1)) -
        (q + 1) * ∑ j, b j * (j.val : ℝ) ^ q) * t ^ (q + 1) := by
  simp only [deriv_pow_field, Nat.cast_succ, Nat.add_sub_cancel]
  calc
    _ = ∑ j, (a j * (j.val : ℝ) ^ (q + 1) -
        ((q : ℝ) + 1) * (b j * (j.val : ℝ) ^ q)) * t ^ (q + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_pow, pow_succ t q]
      ring
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Gap 14.10.** The multistep order conditions characterize vanishing
Taylor defect through the specified order for every smooth scalar trajectory. -/
theorem multistepHasOrder_iff_defect_isBigO {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) :
    MultistepHasOrder a b p ↔ ∀ f : ℝ → ℝ, ContDiff ℝ (p + 1 : ℕ) f →
      (fun h ↦ ∑ j, (a j * f (j.val * h) - h * b j * deriv f (j.val * h)))
        =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  constructor
  · intro h f hf
    have hf' : ContDiff ℝ p (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hF := isBigO_sub_taylorWithinEval_zero hf
    have hG : (fun t ↦ deriv f t - taylorWithinEval (deriv f) p univ 0 t)
        =O[𝓝 0] (fun t : ℝ ↦ t ^ p) := by
      simpa only [sub_zero] using (taylor_isLittleO_univ hf' (x₀ := 0)).isBigO
    let R (j : Fin (k + 1)) (t : ℝ) :=
      a j * (f ((j.val : ℝ) * t) - taylorWithinEval f p univ 0 ((j.val : ℝ) * t)) -
      t * (b j * (deriv f ((j.val : ℝ) * t) -
        taylorWithinEval (deriv f) p univ 0 ((j.val : ℝ) * t)))
    have hO (j : Fin (k + 1)) : R j =O[𝓝 0] (fun t : ℝ ↦ t ^ (p + 1)) := by
      have h₁ := (isBigO_comp_mul_const_zero hF (j.val : ℝ)).const_mul_left (a j)
      have h₂ := (isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).mul
        ((isBigO_comp_mul_const_zero hG (j.val : ℝ)).const_mul_left (b j))
      exact h₁.sub (h₂.congr_right fun t ↦ (pow_succ' t p).symm)
    have hP :
        (fun t ↦ ∑ j, (a j * taylorWithinEval f p univ 0 ((j.val : ℝ) * t) -
          t * b j * taylorWithinEval (deriv f) p univ 0 ((j.val : ℝ) * t)))
          =O[𝓝 0] (fun t : ℝ ↦ t ^ (p + 1)) :=
      ((isBigO_refl _ _).const_mul_left _).congr_left fun t ↦
        (multistepTaylorDefect_eq_top_monomial h f t).symm
    refine ((IsBigO.fun_sum (s := Finset.univ) (fun j _ ↦ hO j)).add hP).congr_left fun t ↦ ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [R]
    ring
  · intro h
    have h₀ := h (fun _ ↦ 1) contDiff_const
    have h₀' : (fun t : ℝ ↦ (∑ j, a j) * t ^ 0) =O[𝓝 0] (fun t ↦ t ^ (p + 1)) := by
      simpa only [deriv_const, mul_zero, mul_one, sub_zero, pow_zero] using h₀
    refine ⟨eq_zero_of_mul_pow_isBigO p.succ_pos h₀', fun q hq ↦ ?_⟩
    have hq' := h (fun x ↦ x ^ (q + 1)) (contDiff_id.pow _)
    have hq'' := hq'.congr_left (multistepDefect_natPow_succ a b q)
    exact sub_eq_zero.mp (eq_zero_of_mul_pow_isBigO (Nat.succ_lt_succ hq) hq'')

/-- The forward shift of a scalar sequence as a linear endomorphism. -/
def sequenceShift (𝕜 : Type*) [Semiring 𝕜] : Module.End 𝕜 (ℕ → 𝕜) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forward shift at index `n` returns the value at `n+1`. -/
@[simp] theorem sequenceShift_apply {𝕜 : Type*} [Semiring 𝕜] (u : ℕ → 𝕜) (n : ℕ) :
    sequenceShift 𝕜 u n = u (n + 1) := by
  unfold sequenceShift
  rfl

/-- A power of the sequence shift advances the index by its exponent. -/
theorem sequenceShift_pow_apply {𝕜 : Type*} [Semiring 𝕜] (u : ℕ → 𝕜) (n j : ℕ) :
    (sequenceShift 𝕜 ^ j) u n = u (n + j) := by
  induction j generalizing n u with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, sequenceShift_apply, ← Nat.add_assoc]

/-- A polynomial in the sequence shift acts by the corresponding finite recurrence. -/
theorem aeval_sequenceShift_apply {𝕜 : Type*} [CommSemiring 𝕜] (P : 𝕜[X])
    (u : ℕ → 𝕜) (n : ℕ) :
    aeval (sequenceShift 𝕜) P u n =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u (n + j) := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    sequenceShift_pow_apply, smul_eq_mul]

/-- On geometric sequences, evaluating a polynomial of the shift evaluates the polynomial
at the common ratio. -/
theorem aeval_sequenceShift_geometric {𝕜 : Type*} [CommSemiring 𝕜]
    (P : 𝕜[X]) (z : 𝕜) :
    aeval (sequenceShift 𝕜) P (fun n ↦ z ^ n) = fun n ↦ P.eval z * z ^ n := by
  funext n
  rw [aeval_sequenceShift_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, mul_comm (z ^ n), mul_assoc]

/-- For a root `z`, Mathlib’s fundamental theorem of algebra and factor theorem
give a factor `X - C z`. The quotient retains the root condition and cannot vanish at `z`
when `z` has unit modulus. -/
theorem IsZeroStable.exists_factor_of_pos_natDegree {P : ℂ[X]} (hP : IsZeroStable P)
    (hdeg : 0 < P.natDegree) :
    ∃ (z : ℂ) (Q : ℂ[X]), P = (X - C z) * Q ∧ IsZeroStable Q ∧
      Q.natDegree + 1 = P.natDegree ∧ ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → Q.eval z ≠ 0) := by
  have hd : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP.1]
    exact_mod_cast hdeg.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hd
  obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr hz
  have hQ : Q ≠ 0 := fun h ↦ hP.1 (by rw [he, h, mul_zero])
  have hd' : Q.natDegree + 1 = P.natDegree := by
    rw [he, natDegree_mul (X_sub_C_ne_zero z) hQ, natDegree_X_sub_C, add_comm]
  have hder (y : ℂ) :
      P.derivative.eval y = Q.eval y + (y - z) * Q.derivative.eval y := by
    rw [he, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  refine ⟨z, Q, he, ⟨hQ, fun y hy ↦ ?_⟩, hd', (hP.2 z hz).1, fun h ↦ ?_⟩
  · have hyp : P.eval y = 0 := by rw [he, eval_mul, hy, mul_zero]
    refine ⟨(hP.2 y hyp).1, fun hny hy' ↦ (hP.2 y hyp).2 hny ?_⟩
    simp only [hder, hy, hy', mul_zero, add_zero]
  · intro hq
    apply (hP.2 z hz).2 h
    simp only [hder, hq, sub_self, zero_mul, add_zero]

/-- The last coefficient of a multistep characteristic polynomial is the last weight. -/
theorem coeff_multistepPolynomial_last {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (multistepPolynomial a).coeff k = (a (Fin.last k) : ℂ) := by
  rw [multistepPolynomial_def, ← Polynomial.lcoeff_apply k, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun he ↦ hj (Fin.ext he))
  · simp

/-- The degree of the multistep characteristic polynomial is its last nonzero coefficient. -/
theorem natDegree_multistepPolynomial_of_last_ne_zero {k : ℕ} (a : Fin (k + 1) → ℝ)
    (ha : a (Fin.last k) ≠ 0) : (multistepPolynomial a).natDegree = k := by
  apply le_antisymm
  · rw [multistepPolynomial_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_multistepPolynomial_last]
    exact_mod_cast ha

/-- The multistep characteristic polynomial acts on sequences by the given coefficient vector. -/
theorem aeval_sequenceShift_multistepPolynomial_apply {k : ℕ} (a : Fin (k + 1) → ℝ)
    (u : ℕ → ℂ) (n : ℕ) :
    aeval (sequenceShift ℂ) (multistepPolynomial a) u n =
      ∑ j : Fin (k + 1), (a j : ℂ) * u (n + j.val) := by
  simp only [multistepPolynomial_def, map_sum, Polynomial.aeval_monomial, LinearMap.sum_apply,
    Finset.sum_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self, Pi.smul_apply, sequenceShift_pow_apply, smul_eq_mul]

/-- First-order recurrence residual obtained by removing an exponential mode. -/
theorem aeval_sequenceShift_X_sub_C_apply {𝕜 : Type*} [CommRing 𝕜] (z : 𝕜)
    (u : ℕ → 𝕜) (n : ℕ) :
    aeval (sequenceShift 𝕜) (X - C z) u n = u (n + 1) - z * u n := by
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, sequenceShift_apply, LinearMap.smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Uniform boundedness of all solutions of the linear recurrence normalized by the
largest initial norm. -/
def HasRecurrenceBound (P : ℂ[X]) (C : ℝ) : Prop :=
  ∀ (u : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ j < P.natDegree, ‖u j‖ ≤ M) →
    aeval (sequenceShift ℂ) P u = 0 → ∀ n, ‖u n‖ ≤ C * M

/-- Unfold the uniform recurrence bound at its initial history. -/
theorem hasRecurrenceBound_iff (P : ℂ[X]) (C : ℝ) :
    HasRecurrenceBound P C ↔
      ∀ (u : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ j < P.natDegree, ‖u j‖ ≤ M) →
        aeval (sequenceShift ℂ) P u = 0 → ∀ n, ‖u n‖ ≤ C * M := by
  unfold HasRecurrenceBound
  rfl

/-- Adding a first-order factor with ratio inside the unit disk preserves
bounded propagation. -/
theorem HasRecurrenceBound.mul_X_sub_C_of_norm_lt_one {Q : ℂ[X]} {C : ℝ}
    (hQ : HasRecurrenceBound Q C) (hQ₀ : Q ≠ 0) (hC : 0 ≤ C) {z : ℂ} (hz : ‖z‖ < 1) :
    HasRecurrenceBound ((X - Polynomial.C z) * Q) (1 + C * (1 + ‖z‖) / (1 - ‖z‖)) := by
  intro u M hM hu hur
  let v := aeval (sequenceShift ℂ) (X - Polynomial.C z) u
  have hd : ((X - Polynomial.C z) * Q).natDegree = Q.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero z) hQ₀, natDegree_X_sub_C, add_comm]
  have hvr : aeval (sequenceShift ℂ) Q v = 0 := by
    rw [← mul_comm Q] at hur
    simpa only [map_mul, mul_apply_eq_comp, v] using hur
  have hb (j : ℕ) (hj : j < Q.natDegree) : ‖v j‖ ≤ (1 + ‖z‖) * M := by
    dsimp only [v]
    rw [aeval_sequenceShift_X_sub_C_apply]
    calc
      _ ≤ ‖u (j + 1)‖ + ‖z * u j‖ := norm_sub_le _ _
      _ ≤ M + ‖z‖ * M := by
        rw [norm_mul]
        exact add_le_add (hu _ (by omega)) (mul_le_mul_of_nonneg_left (hu _ (by omega))
          (norm_nonneg _))
      _ = _ := by ring
  have hV n := hQ v ((1 + ‖z‖) * M) (by positivity) hb hvr n
  let D := 1 + C * (1 + ‖z‖) / (1 - ‖z‖)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by
    exact div_nonneg (by positivity) (sub_nonneg.mpr hz.le))
  have hsum : ‖z‖ * D + C * (1 + ‖z‖) ≤ D := by
    have hm : (C * (1 + ‖z‖) / (1 - ‖z‖)) * (1 - ‖z‖) = C * (1 + ‖z‖) :=
      div_mul_cancel₀ _ (sub_pos.mpr hz).ne'
    dsimp only [D]
    nlinarith only [hm, hz]
  have he (n : ℕ) : u (n + 1) = z * u n + v n := by
    dsimp only [v]
    rw [aeval_sequenceShift_X_sub_C_apply]
    ring
  intro n
  induction n with
  | zero => exact (hu 0 (by omega)).trans (le_mul_of_one_le_left hM hD)
  | succ n ih =>
    rw [he]
    calc
      _ ≤ ‖z * u n‖ + ‖v n‖ := norm_add_le _ _
      _ ≤ ‖z‖ * (D * M) + C * ((1 + ‖z‖) * M) := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) (hV n)
      _ = (‖z‖ * D + C * (1 + ‖z‖)) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hM

/-- The initial value of a polynomial recurrence residual is bounded by the sum of the
coefficient norms times the bound on the initial history. -/
theorem norm_aeval_sequenceShift_zero_le {Q : ℂ[X]} {u : ℕ → ℂ} {M : ℝ}
    (hu : ∀ j ≤ Q.natDegree, ‖u j‖ ≤ M) :
    ‖aeval (sequenceShift ℂ) Q u 0‖ ≤
      (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) * M := by
  rw [aeval_sequenceShift_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [norm_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (norm_nonneg _)

/-- A first-order factor at a unit-modulus ratio also preserves boundedness when
the ratio is absent from the other factor. -/
theorem HasRecurrenceBound.mul_X_sub_C_of_norm_eq_one {Q : ℂ[X]} {C : ℝ}
    (hQ : HasRecurrenceBound Q C) (hQ₀ : Q ≠ 0) (hC : 0 ≤ C) {z : ℂ}
    (hz : ‖z‖ = 1) (hQz : Q.eval z ≠ 0) :
    ∃ D ≥ (0 : ℝ), HasRecurrenceBound ((X - Polynomial.C z) * Q) D := by
  let D₀ := (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) / ‖Q.eval z‖
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  refine ⟨C * (1 + D₀) + D₀, by positivity, ?_⟩
  intro u M hM hu hur
  let v := aeval (sequenceShift ℂ) Q u
  have hd : ((X - Polynomial.C z) * Q).natDegree = Q.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero z) hQ₀, natDegree_X_sub_C, add_comm]
  have hv : aeval (sequenceShift ℂ) (X - Polynomial.C z) v = 0 := by
    simpa only [map_mul, mul_apply_eq_comp, v] using hur
  have hm (n : ℕ) : v (n + 1) = z * v n := by
    have h := congrFun hv n
    simpa only [aeval_sequenceShift_X_sub_C_apply, Pi.zero_apply, sub_eq_zero] using h
  have hpow (n : ℕ) : v n = v 0 * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [hm, ih, pow_succ]; ring
  let α := v 0 / Q.eval z
  have hα : ‖α‖ ≤ D₀ * M := by
    dsimp only [α, D₀, v]
    rw [norm_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (norm_aeval_sequenceShift_zero_le ?_) (norm_nonneg _)
    exact fun j hj ↦ hu j (by omega)
  let w (n : ℕ) := u n - α * z ^ n
  have hw : aeval (sequenceShift ℂ) Q w = 0 := by
    have hw' : w = u - α • (fun n : ℕ ↦ z ^ n) := rfl
    rw [hw', map_sub, map_smul, aeval_sequenceShift_geometric]
    funext n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    -- Refold the recurrence residual to use its geometric formula.
    change v n - α * (Q.eval z * z ^ n) = 0
    rw [hpow, ← mul_assoc]
    dsimp only [α]
    rw [div_mul_cancel₀ _ hQz, sub_self]
  have hgn (n : ℕ) : ‖α * z ^ n‖ ≤ D₀ * M := by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    exact hα
  have hwb (n : ℕ) (hn : n < Q.natDegree) : ‖w n‖ ≤ (1 + D₀) * M := calc
    _ ≤ ‖u n‖ + ‖α * z ^ n‖ := norm_sub_le _ _
    _ ≤ M + D₀ * M := add_le_add (hu n (by omega)) (hgn n)
    _ = _ := by ring
  intro n
  have hw₀ : ‖w n‖ ≤ C * ((1 + D₀) * M) := hQ w _ (by positivity) hwb hw n
  calc
    ‖u n‖ = ‖w n + α * z ^ n‖ := by
      rw [show w n + α * z ^ n = u n by exact sub_add_cancel _ _]
    _ ≤ ‖w n‖ + ‖α * z ^ n‖ := norm_add_le _ _
    _ ≤ C * ((1 + D₀) * M) + D₀ * M := add_le_add hw₀ (hgn n)
    _ = _ := by ring

/-- Polynomials satisfying the root condition have uniformly bounded recurrence solutions. -/
theorem IsZeroStable.exists_recurrence_bound (P : ℂ[X]) (hP : IsZeroStable P) :
    ∃ C ≥ (0 : ℝ), HasRecurrenceBound P C := by
  by_cases hdeg : P.natDegree = 0
  · refine ⟨0, le_rfl, fun u M _ _ hu n ↦ ?_⟩
    have hp := eq_C_of_natDegree_eq_zero hdeg
    have hn : P.coeff 0 ≠ 0 := fun h ↦ hP.1 (by rw [hp, h, C_0])
    rw [hp, aeval_C, Algebra.algebraMap_eq_smul_one] at hu
    have h := congrFun hu n
    simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [(mul_eq_zero.mp h).resolve_left hn, norm_zero, zero_mul]
  obtain ⟨z, Q, hPQ, hQ, hd, hzn, hQz⟩ :=
    hP.exists_factor_of_pos_natDegree (Nat.pos_of_ne_zero hdeg)
  obtain ⟨C, hC, hCQ⟩ := hQ.exists_recurrence_bound Q
  rw [hPQ]
  rcases hzn.lt_or_eq with hlt | he
  · refine ⟨_, ?_, hCQ.mul_X_sub_C_of_norm_lt_one hQ.1 hC hlt⟩
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (sub_nonneg.mpr hzn))
  · exact hCQ.mul_X_sub_C_of_norm_eq_one hQ.1 hC he (hQz he)
termination_by P.natDegree
decreasing_by omega

/-- A recurrence can be tested on arithmetic multiples of geometric sequences.
The second term is governed by the derivative of its characteristic polynomial. -/
theorem aeval_sequenceShift_natMul_geometric (P : ℂ[X]) (z : ℂ) (n : ℕ) :
    aeval (sequenceShift ℂ) P (fun k ↦ (k : ℂ) * z ^ k) n =
      ((n : ℂ) * P.eval z + z * P.derivative.eval z) * z ^ n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, eval_add, hp, hq]
    ring
  | monomial j c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, sequenceShift_pow_apply,
      Polynomial.eval_monomial, derivative_monomial]
    cases j with
    | zero => simp; ring
    | succ j =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_add, pow_succ]
      ring

/-- Bounded propagation from unit initial histories implies boundedness of every
solution, by rescaling its finite initial history. -/
theorem exists_bounded_of_rescaled_recurrence {P : ℂ[X]} {C : ℝ}
    (h : ∀ u : ℕ → ℂ, (∀ j < P.natDegree, ‖u j‖ ≤ 1) →
      aeval (sequenceShift ℂ) P u = 0 → ∀ n, ‖u n‖ ≤ C)
    {u : ℕ → ℂ} (hu : aeval (sequenceShift ℂ) P u = 0) :
    ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B := by
  let A : ℝ := 1 + ∑ j ∈ Finset.range P.natDegree, ‖u j‖
  have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let v : ℕ → ℂ := ((A : ℂ)⁻¹) • u
  have hv : aeval (sequenceShift ℂ) P v = 0 := by
    simp only [v, map_smul, hu, smul_zero]
  have hvb (j : ℕ) (hj : j < P.natDegree) : ‖v j‖ ≤ 1 := by
    simp only [v, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hA]
    rw [inv_mul_le_iff₀ hA, mul_one]
    exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (u i)) (Finset.mem_range.mpr hj)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hbound := h v hvb hv
  refine ⟨A * C, fun n ↦ ?_⟩
  have hrel : u n = (A : ℂ) * v n := by
    simp only [v, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hA.ne'), one_mul]
  rw [hrel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  exact mul_le_mul_of_nonneg_left (hbound n) hA.le

/-- Bounded propagation from unit histories excludes growing exponential and repeated unit modes. -/
theorem isZeroStable_of_recurrence_bound {P : ℂ[X]} (hP : P ≠ 0) {C : ℝ}
    (h : ∀ u : ℕ → ℂ, (∀ j < P.natDegree, ‖u j‖ ≤ 1) →
      aeval (sequenceShift ℂ) P u = 0 → ∀ n, ‖u n‖ ≤ C) : IsZeroStable P := by
  refine ⟨hP, fun z hz ↦ ⟨?_, ?_⟩⟩
  · by_contra! hzg
    have hrec : aeval (sequenceShift ℂ) P (fun n ↦ z ^ n) = 0 := by
      rw [aeval_sequenceShift_geometric]
      simp only [hz, zero_mul, Pi.zero_def]
    obtain ⟨B, hB⟩ := exists_bounded_of_rescaled_recurrence h hrec
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hzg
    exact hn.not_ge (by simpa only [norm_pow] using hB n)
  · intro hunit hder
    have hrec : aeval (sequenceShift ℂ) P (fun n ↦ (n : ℂ) * z ^ n) = 0 := by
      funext n
      simp only [aeval_sequenceShift_natMul_geometric, hz, hder, mul_zero, add_zero, zero_mul,
        Pi.zero_apply]
    obtain ⟨B, hB⟩ := exists_bounded_of_rescaled_recurrence h hrec
    obtain ⟨n, hn⟩ := exists_nat_gt B
    exact hn.not_ge (by simpa only [norm_mul, norm_pow, hunit, one_pow, mul_one,
      Complex.norm_natCast] using hB n)

/-- **Gap 14.11.** The root condition is equivalent to bounded propagation
for every initial history in the unforced multistep recurrence. -/
theorem isZeroStable_iff_bounded_recurrence {k : ℕ}
    (a : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0) :
    IsZeroStable (multistepPolynomial a) ↔
      ∃ C ≥ (0 : ℝ), ∀ u : ℕ → ℂ,
        (∀ j < k, ‖u j‖ ≤ 1) →
        (∀ n, (∑ j : Fin (k + 1), (a j : ℂ) * u (n + j.val)) = 0) →
        ∀ n, ‖u n‖ ≤ C := by
  let P := multistepPolynomial a
  have hd : P.natDegree = k := natDegree_multistepPolynomial_of_last_ne_zero a ha
  have hne : P ≠ 0 := by
    intro hp
    have h : P.coeff k = (a (Fin.last k) : ℂ) := coeff_multistepPolynomial_last a
    rw [hp, Polynomial.coeff_zero] at h
    exact ha (Complex.ofReal_eq_zero.mp h.symm)
  have hrec (u : ℕ → ℂ) :
      aeval (sequenceShift ℂ) P u = 0 ↔
        ∀ n, ∑ j : Fin (k + 1), (a j : ℂ) * u (n + j.val) = 0 := by
    simp only [funext_iff, P, aeval_sequenceShift_multistepPolynomial_apply, Pi.zero_apply]
  constructor
  · intro H
    obtain ⟨C, hC, hb⟩ := H.exists_recurrence_bound P
    refine ⟨C, hC, fun u hu hur n ↦ ?_⟩
    have hnorm := hb u 1 zero_le_one (hd.symm ▸ hu) ((hrec u).mpr hur) n
    simpa only [mul_one] using hnorm
  · rintro ⟨C, _, hb⟩
    exact isZeroStable_of_recurrence_bound hne (fun u hu hur ↦
      hb u (hd ▸ hu) ((hrec u).mp hur))

/-- Evaluation commutes with a sum indexed by `Fin`. -/
theorem eval_sum_fin {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → R[X]) (x : R) :
    (∑ j, f j).eval x = ∑ j, (f j).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, eval_add, ih, Fin.sum_univ_castSucc]

/-- `aeval` commutes with a sum indexed by `Fin`. -/
theorem aeval_sum_fin {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {n : ℕ}
    (f : Fin n → R[X]) (x : A) : aeval x (∑ j, f j) = ∑ j, aeval x (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, map_add (aeval x), ih, Fin.sum_univ_castSucc]

/-- Cayley image of a multistep coefficient vector, scaled by `2⁻¹ ^ k`. -/
def multistepCayley {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  C ((2 : ℝ)⁻¹ ^ k) * ∑ j, C (c j) * (1 - X) ^ (k - j.val) * (1 + X) ^ j.val

/-- The defining formula of `multistepCayley`. -/
theorem multistepCayley_def {k : ℕ} (c : Fin (k + 1) → ℝ) :
    multistepCayley c =
      C ((2 : ℝ)⁻¹ ^ k) * ∑ j, C (c j) * (1 - X) ^ (k - j.val) * (1 + X) ^ j.val := by
  rfl

/-- Evaluation of one binomial factor of the Cayley image at the origin. -/
theorem eval_derivative_cayleyFactor_zero (m n : ℕ) :
    (derivative ((1 - X) ^ m * (1 + X) ^ n : ℝ[X])).eval 0 = (n : ℝ) - m := by
  have hsub : derivative (1 - X : ℝ[X]) = -1 := by
    rw [derivative_sub, derivative_one, derivative_X, zero_sub]
  have hadd : derivative (1 + X : ℝ[X]) = 1 := by
    rw [derivative_add, derivative_one, derivative_X, zero_add]
  rw [derivative_mul, derivative_pow, derivative_pow, hsub, hadd]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_neg, eval_one, eval_sub, eval_X,
    sub_zero, add_zero, one_pow, one_mul, mul_one]
  ring

/-- The derivative of the Cayley image at the origin. -/
theorem eval_derivative_multistepCayley_zero {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (multistepCayley c).derivative.eval 0 =
      (2 : ℝ)⁻¹ ^ k * ∑ j, c j * (2 * (j.val : ℝ) - k) := by
  rw [multistepCayley, derivative_C_mul, derivative_sum, eval_mul, eval_C, eval_sum_fin]
  refine congrArg (fun t => (2 : ℝ)⁻¹ ^ k * t) (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc, derivative_C_mul, eval_mul, eval_C, eval_derivative_cayleyFactor_zero]
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  rw [Nat.cast_sub hj]
  ring

/-- The Cayley image at `0` is the normalized sum of the coefficients. -/
theorem eval_multistepCayley_zero {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (multistepCayley c).eval 0 = (2 : ℝ)⁻¹ ^ k * ∑ j, c j := by
  rw [multistepCayley, eval_mul, eval_C, eval_sum_fin]
  refine congrArg (fun t => (2 : ℝ)⁻¹ ^ k * t) (Finset.sum_congr rfl fun j _ => ?_)
  simp [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X]

/-- The Cayley image at `1` is the leading coefficient. -/
theorem eval_multistepCayley_one {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (multistepCayley c).eval 1 = c (Fin.last k) := by
  rw [multistepCayley, eval_mul, eval_C, eval_sum_fin]
  have hlast : Fin.last k ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
  rw [Finset.sum_eq_single_of_mem (Fin.last k) hlast]
  · simp [Fin.val_last, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X,
      Nat.sub_self, pow_zero]
    have htwo : (1 + 1 : ℝ) = 2 := by norm_num
    rw [htwo, ← mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  · intro j _ hj
    have hjv : j.val < k := by
      have hle : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hne : j.val ≠ k := fun hv => hj (Fin.ext (hv.trans (Fin.val_last k).symm))
      omega
    simp [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt hjv)]

/-- Value of the characteristic polynomial. -/
theorem aeval_multistepPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) (ζ : ℂ) :
    aeval ζ (multistepPolynomial a) = ∑ j, (a j : ℂ) * ζ ^ j.val := by
  rw [multistepPolynomial, aeval_sum_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_monomial, Algebra.algebraMap_self_apply]

/-- Value of the derivative of the characteristic polynomial at `1`. -/
theorem eval_derivative_multistepPolynomial_one {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (derivative (multistepPolynomial a)).eval 1 = ∑ j, (j.val : ℂ) * (a j : ℂ) := by
  rw [multistepPolynomial, derivative_sum, eval_sum_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_monomial, eval_monomial, one_pow, mul_one]
  ring

/-- Quotient of the Cayley image by its root at the origin. -/
def multistepOrderQuotient {k : ℕ} (a : Fin (k + 1) → ℝ) : ℝ[X] :=
  (multistepCayley a).divX

/-- The defining formula of `multistepOrderQuotient`. -/
theorem multistepOrderQuotient_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    multistepOrderQuotient a = (multistepCayley a).divX := by
  rfl

/-- Vanishing of the coefficient sum makes the Cayley image divisible by `X`. -/
theorem X_mul_multistepOrderQuotient {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) : X * multistepOrderQuotient a = multistepCayley a := by
  have h0 : (multistepCayley a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_multistepCayley_zero, hsum, mul_zero]
  have h := X_mul_divX_add (multistepCayley a)
  rw [h0, C_0, add_zero] at h
  simpa [multistepOrderQuotient] using h

/-- Constant term of the order quotient. -/
theorem eval_multistepOrderQuotient_zero {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) :
    (multistepOrderQuotient a).eval 0 = (multistepCayley a).derivative.eval 0 := by
  have hd := congrArg derivative (X_mul_multistepOrderQuotient hsum)
  rw [derivative_mul, derivative_X] at hd
  have he := congrArg (fun p : ℝ[X] => p.eval 0) hd
  simpa [eval_add, eval_mul, eval_one, eval_X] using he

/-- Value of the order quotient at `1`. -/
theorem eval_multistepOrderQuotient_one {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) :
    (multistepOrderQuotient a).eval 1 = a (Fin.last k) := by
  have he := congrArg (fun p : ℝ[X] => p.eval 1) (X_mul_multistepOrderQuotient hsum)
  rw [eval_mul, eval_X, one_mul, eval_multistepCayley_one] at he
  exact he

/-- A zero-stable method of order at least zero has nonzero order quotient at `0`. -/
theorem eval_multistepOrderQuotient_zero_ne_zero {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) (hstab : IsZeroStable (multistepPolynomial a)) :
    (multistepOrderQuotient a).eval 0 ≠ 0 := by
  rw [eval_multistepOrderQuotient_zero hsum, eval_derivative_multistepCayley_zero]
  have hlin : ∑ j, a j * (2 * (j.val : ℝ) - k) = 2 * ∑ j, a j * (j.val : ℝ) := by
    have hterm (j : Fin (k + 1)) :
        a j * (2 * (j.val : ℝ) - k) = 2 * (a j * (j.val : ℝ)) - (k : ℝ) * a j := by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, mul_zero, sub_zero]
  rw [hlin]
  have heval : (multistepPolynomial a).eval 1 = 0 := by
    rw [multistepPolynomial, eval_sum_fin]
    simp only [eval_monomial, one_pow, mul_one]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_zero]
  have hder := (hstab.2 1 heval).2 (by simp)
  rw [eval_derivative_multistepPolynomial_one] at hder
  simp_rw [mul_comm] at hder
  have hsumj : ∑ j, a j * (j.val : ℝ) ≠ 0 := by
    intro h
    apply hder
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum, Complex.zero_re]
      have hre : ∑ j, ((a j : ℂ) * (j.val : ℂ)).re = ∑ j, a j * (j.val : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hnat : ((j.val : ℝ) : ℂ) = (j.val : ℂ) := Complex.ofReal_natCast j.val
        rw [← hnat, Complex.ofReal_re]
      rw [hre, h]
    · rw [Complex.im_sum, Complex.zero_im]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have hnat : ((j.val : ℝ) : ℂ) = (j.val : ℂ) := Complex.ofReal_natCast j.val
      rw [← hnat, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) (mul_ne_zero two_ne_zero hsumj)

/-- Real part of the inverse Cayley transform of a point in the closed unit disk. -/
theorem re_cayleyPreimage_le_zero {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hne : ζ ≠ -1) :
    ((ζ - 1) / (ζ + 1)).re ≤ 0 := by
  have hden : ζ + 1 ≠ 0 := fun h => hne (eq_neg_iff_add_eq_zero.mpr h)
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
  have hnum : ‖ζ‖ ^ 2 - 1 ≤ 0 := by linarith
  have hpos : 0 < ‖ζ + 1‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    exact hden
  have hre : ((ζ - 1) / (ζ + 1)).re = (‖ζ‖ ^ 2 - 1) / ‖ζ + 1‖ ^ 2 := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    rw [← add_div, Complex.normSq_eq_norm_sq]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hre]
  exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hpos)

/-- The sign pattern `leadingCoeff * coeff` is multiplicative. -/
theorem mul_leadingCoeff_coeff_nonneg {p q : ℝ[X]}
    (hp : ∀ n, 0 ≤ p.leadingCoeff * p.coeff n) (hq : ∀ n, 0 ≤ q.leadingCoeff * q.coeff n)
    (n : ℕ) : 0 ≤ (p * q).leadingCoeff * (p * q).coeff n := by
  by_cases h : p.leadingCoeff * q.leadingCoeff = 0
  · rcases mul_eq_zero.mp h with hp0 | hq0
    · simp [leadingCoeff_eq_zero.mp hp0]
    · simp [leadingCoeff_eq_zero.mp hq0]
  · rw [leadingCoeff_mul' h, coeff_mul, Finset.mul_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    have hterm :
        (p.leadingCoeff * q.leadingCoeff) * (p.coeff x.1 * q.coeff x.2) =
          (p.leadingCoeff * p.coeff x.1) * (q.leadingCoeff * q.coeff x.2) := by
      ring
    rw [hterm]
    exact mul_nonneg (hp x.1) (hq x.2)

/-- A quadratic with nonpositive linear coefficient has nonnegative coefficients. -/
theorem coeff_nonneg_quadratic_re (a b : ℝ) (ha : 0 ≤ -a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (X ^ 2 - C a * X + C b : ℝ[X]).coeff n := by
  let m : ℝ[X] := X ^ 2 - C a * X + C b
  have hle : m.natDegree ≤ 2 := by
    have hm : m = X ^ 2 + (C b - C a * X) := by ring
    rw [hm]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; omega
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X]; omega
  have h0 : m.coeff 0 = b := by
    simp [m, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
  have h1 : m.coeff 1 = -a := by
    simp [m, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
  have h2 : m.coeff 2 = 1 := by
    simp [m, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
  rcases n with _ | _ | _ | n
  · simpa [h0] using hb
  · simpa [h1] using ha
  · rw [h2]; exact zero_le_one
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle (by omega))]

/-- Complex value of the Cayley image. -/
theorem aeval_multistepCayley {k : ℕ} (a : Fin (k + 1) → ℝ) (z : ℂ) :
    aeval z (multistepCayley a) =
      (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) *
        ∑ j, (a j : ℂ) * (1 - z) ^ (k - j.val) * (1 + z) ^ j.val := by
  rw [multistepCayley, map_mul (aeval z), aeval_C, aeval_sum_fin]
  refine congrArg (fun t => (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * t)
    (Finset.sum_congr rfl fun j _ => ?_)
  let φ : ℝ[X] →ₐ[ℝ] ℂ := aeval z
  rw [map_mul φ, map_mul φ, aeval_C, map_pow φ, map_pow φ, map_sub φ, map_add φ, aeval_one,
    aeval_X, RCLike.algebraMap_eq_ofReal]
  rfl

/-- The Cayley image is the characteristic polynomial pulled back by `(1+z)/(1-z)`. -/
theorem aeval_multistepCayley_eq_scaled {k : ℕ} (a : Fin (k + 1) → ℝ) {z : ℂ}
    (hz : z ≠ 1) :
    aeval z (multistepCayley a) =
      (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * (1 - z) ^ k *
        aeval ((1 + z) / (1 - z)) (multistepPolynomial a) := by
  rw [aeval_multistepCayley, aeval_multistepPolynomial, mul_assoc]
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  refine congrArg (fun t => (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * t) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hdenj : (1 - z) ^ j.val ≠ 0 := pow_ne_zero _ hden
  have hinner : (1 + z) ^ j.val =
      (1 - z) ^ j.val * ((1 + z) ^ j.val / (1 - z) ^ j.val) := by
    rw [← mul_div_assoc]
    exact (mul_div_cancel_left₀ ((1 + z) ^ j.val) hdenj).symm
  have hstep1 : (a j : ℂ) * (1 - z) ^ (k - j.val) * (1 + z) ^ j.val =
      (a j : ℂ) * (1 - z) ^ (k - j.val) *
        ((1 - z) ^ j.val * ((1 + z) ^ j.val / (1 - z) ^ j.val)) :=
    congrArg (fun t => (a j : ℂ) * (1 - z) ^ (k - j.val) * t) hinner
  have hstep2 : (a j : ℂ) * (1 - z) ^ (k - j.val) *
        ((1 - z) ^ j.val * ((1 + z) ^ j.val / (1 - z) ^ j.val)) =
      (1 - z) ^ (k - j.val) * (1 - z) ^ j.val *
        ((a j : ℂ) * ((1 + z) ^ j.val / (1 - z) ^ j.val)) := by ring
  have hstep3 : (1 - z) ^ (k - j.val) * (1 - z) ^ j.val *
        ((a j : ℂ) * ((1 + z) ^ j.val / (1 - z) ^ j.val)) =
      (1 - z) ^ k * ((a j : ℂ) * ((1 + z) ^ j.val / (1 - z) ^ j.val)) := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hstep4 : (1 - z) ^ k * ((a j : ℂ) * ((1 + z) ^ j.val / (1 - z) ^ j.val)) =
      (1 - z) ^ k * ((a j : ℂ) * ((1 + z) / (1 - z)) ^ j.val) := by
    rw [div_pow]
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Every complex root of the order quotient has nonpositive real part. -/
theorem re_aeval_multistepOrderQuotient_le_zero {k : ℕ} {a : Fin (k + 1) → ℝ}
    (ha : a (Fin.last k) ≠ 0) (hsum : ∑ j, a j = 0)
    (hstab : IsZeroStable (multistepPolynomial a)) {z : ℂ}
    (hz : aeval z (multistepOrderQuotient a) = 0) : z.re ≤ 0 := by
  have hcay : aeval z (multistepCayley a) = 0 := by
    rw [← X_mul_multistepOrderQuotient hsum, map_mul (aeval z), aeval_X, hz, mul_zero]
  have hone : aeval (1 : ℂ) (multistepCayley a) ≠ 0 := by
    have hreal := aeval_ofReal (K := ℂ) (multistepCayley a) 1
    rw [RCLike.ofReal_one] at hreal
    rw [hreal, eval_multistepCayley_one]
    exact Complex.ofReal_eq_zero.not.mpr ha
  have hz1 : z ≠ 1 := fun h => hone (h ▸ hcay)
  have hscaled := aeval_multistepCayley_eq_scaled a hz1
  rw [hcay, eq_comm] at hscaled
  have hpow : (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_eq_zero.not.mpr (pow_ne_zero _ (inv_ne_zero two_ne_zero))
  have hfac : (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * (1 - z) ^ k ≠ 0 :=
    mul_ne_zero hpow (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz1)))
  have hρ : aeval ((1 + z) / (1 - z)) (multistepPolynomial a) = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left hfac
  let ζ : ℂ := (1 + z) / (1 - z)
  have heval : (multistepPolynomial a).eval ζ = 0 := by
    have hcoe := congrFun (coe_aeval_eq_eval ζ) (multistepPolynomial a)
    exact hcoe.symm.trans hρ
  have hdisk : ‖ζ‖ ≤ 1 := (hstab.2 ζ heval).1
  have hζ : ζ ≠ -1 := by
    intro h
    have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    rw [div_eq_iff hden] at h
    have h1 : (1 : ℂ) + z = -1 + z := by
      rw [h]
      ring
    exact absurd (add_right_cancel h1) (by norm_num)
  have hzeq : z = (ζ - 1) / (ζ + 1) := by
    have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hζdef : ζ = (1 + z) / (1 - z) := rfl
    have hzζ : ζ * (1 - z) = 1 + z := by
      rw [hζdef, div_mul_cancel₀ _ hden]
    have hden' : ζ + 1 ≠ 0 := fun h0 => hζ (eq_neg_iff_add_eq_zero.mpr h0)
    rw [eq_div_iff_mul_eq hden']
    have hsub : ζ - ζ * z = 1 + z := by
      rw [← hzζ]
      ring
    have haux : z * (ζ + 1) - (ζ - 1) = (1 + z) - (ζ - ζ * z) := by ring
    rw [← sub_eq_zero, haux, hsub, sub_self]
  rw [hzeq]
  exact re_cayleyPreimage_le_zero hdisk hζ

/-- A sum over `Fin` inherits a degree bound. -/
theorem natDegree_sum_fin_le {n d : ℕ} (f : Fin n → ℝ[X]) :
    (∀ j, (f j).natDegree ≤ d) → (∑ j, f j).natDegree ≤ d := by
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro h
    rw [Fin.sum_univ_castSucc]
    exact (natDegree_add_le _ _).trans
      (max_le (ih (fun j => f j.castSucc) fun j => h j.castSucc) (h (Fin.last n)))

/-- Degree of one binomial factor of the Cayley image. -/
theorem natDegree_cayleyFactor_le (m n : ℕ) :
    ((1 - X) ^ m * (1 + X) ^ n : ℝ[X]).natDegree ≤ m + n := by
  have hsub : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Eq.le natDegree_one).trans (Nat.zero_le 1)
    · exact Eq.le natDegree_X
  have hadd : (1 + X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Eq.le natDegree_one).trans (Nat.zero_le 1)
    · exact Eq.le natDegree_X
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · have hp : ((1 - X : ℝ[X]) ^ m).natDegree ≤ m * (1 - X : ℝ[X]).natDegree :=
      natDegree_pow_le
    have hmul := Nat.mul_le_mul_left m hsub
    rw [mul_one] at hmul
    exact hp.trans hmul
  · have hp : ((1 + X : ℝ[X]) ^ n).natDegree ≤ n * (1 + X : ℝ[X]).natDegree :=
      natDegree_pow_le
    have hmul := Nat.mul_le_mul_left n hadd
    rw [mul_one] at hmul
    exact hp.trans hmul

/-- The Cayley image has degree at most the step count. -/
theorem natDegree_multistepCayley_le {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (multistepCayley c).natDegree ≤ k := by
  rw [multistepCayley]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_fin_le _ fun j => ?_
  rw [mul_assoc]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  exact (natDegree_cayleyFactor_le (k - j.val) j.val).trans (by omega)

/-- The order quotient has degree at most `k - 1`. -/
theorem natDegree_multistepOrderQuotient_le {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (multistepOrderQuotient a).natDegree ≤ k - 1 := by
  rw [multistepOrderQuotient, natDegree_divX_eq_natDegree_tsub_one]
  exact Nat.sub_le_sub_right (natDegree_multistepCayley_le a) 1

/-- A real linear factor with nonpositive root has the Dahlquist sign pattern. -/
theorem leadingCoeff_coeff_nonneg_X_sub_C (r : ℝ) (hr : r ≤ 0) (n : ℕ) :
    0 ≤ (X - C r : ℝ[X]).leadingCoeff * (X - C r).coeff n := by
  rw [leadingCoeff_X_sub_C, one_mul]
  rcases n with _ | _ | n
  · rw [coeff_sub, coeff_X, coeff_C]
    simpa using neg_nonneg.mpr hr
  · rw [coeff_sub, coeff_X, coeff_C]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega)]

/-- The real quadratic attached to a complex number is monic of degree two. -/
theorem monic_quadratic_re (a b : ℝ) :
    (X ^ 2 - C a * X + C b : ℝ[X]).Monic := by
  have hform : X ^ 2 - C a * X + C b = X ^ 2 - (C a * X - C b) := by ring
  rw [hform]
  refine monic_X_pow_sub ?_
  by_cases h0 : (C a * X - C b : ℝ[X]) = 0
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe 2
  · rw [← natDegree_lt_iff_degree_lt h0]
    have hle : (C a * X - C b).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (Eq.le natDegree_X)
      · exact (Eq.le (natDegree_C _)).trans (Nat.zero_le 1)
    exact Nat.lt_succ_of_le hle

/-- Degree of the real quadratic attached to a complex number. -/
theorem natDegree_quadratic_re (a b : ℝ) :
    (X ^ 2 - C a * X + C b : ℝ[X]).natDegree = 2 := by
  have hform : X ^ 2 - C a * X + C b = X ^ 2 + (C b - C a * X) := by ring
  have hle : (C b - C a * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Eq.le (natDegree_C _)).trans (Nat.zero_le 1)
    · exact (natDegree_C_mul_le _ _).trans (Eq.le natDegree_X)
  have hX : natDegree (X ^ 2 : ℝ[X]) = 2 := natDegree_X_pow 2
  have hlt : (C b - C a * X).natDegree < natDegree (X ^ 2 : ℝ[X]) := by
    rw [hX]
    exact Nat.lt_succ_of_le hle
  rw [hform, natDegree_add_eq_left_of_natDegree_lt hlt, hX]

/-- Quotient by a monic divisor. -/
theorem mul_divByMonic_of_dvd {p m : ℝ[X]} (hm : m.Monic) (hdvd : m ∣ p) :
    m * (p /ₘ m) = p := by
  have hmod : p %ₘ m = 0 := (modByMonic_eq_zero_iff_dvd hm).2 hdvd
  have h := modByMonic_add_div p m
  rwa [hmod, zero_add] at h

/-- Degree of the quotient by a positive-degree monic divisor. -/
theorem natDegree_divByMonic_lt {q m : ℝ[X]} (hm : m.Monic) (hdvd : m ∣ q) (hq : q ≠ 0)
    (hmpos : 0 < m.natDegree) : (q /ₘ m).natDegree < q.natDegree := by
  have hmul := mul_divByMonic_of_dvd hm hdvd
  have hdiv : q /ₘ m ≠ 0 := by
    intro h
    apply hq
    rw [← hmul, h, mul_zero]
  have hprod : (m * (q /ₘ m)).natDegree = m.natDegree + (q /ₘ m).natDegree := by
    refine natDegree_mul' ?_
    rw [Monic.leadingCoeff hm, one_mul]
    exact mt (leadingCoeff_eq_zero).mp hdiv
  rw [hmul] at hprod
  omega

/-- Roots of a monic quotient are roots of the original polynomial. -/
theorem re_aeval_divByMonic_le {q m : ℝ[X]} (hm : m.Monic) (hdvd : m ∣ q)
    (hroot : ∀ z : ℂ, aeval z q = 0 → z.re ≤ 0) {w : ℂ}
    (hw : aeval w (q /ₘ m) = 0) : w.re ≤ 0 := by
  apply hroot
  rw [← mul_divByMonic_of_dvd hm hdvd, map_mul (aeval w), hw, mul_zero]

/-- Splitting off one complex root preserves the Dahlquist sign pattern. -/
theorem leadingCoeff_coeff_nonneg_of_root {q : ℝ[X]} (hq : q ≠ 0)
    (hroot : ∀ z : ℂ, aeval z q = 0 → z.re ≤ 0) {z : ℂ} (hz : aeval z q = 0)
    (hsign : ∀ r : ℝ[X], r.natDegree < q.natDegree → (∀ w : ℂ, aeval w r = 0 → w.re ≤ 0) →
      ∀ n, 0 ≤ r.leadingCoeff * r.coeff n) (n : ℕ) :
    0 ≤ q.leadingCoeff * q.coeff n := by
  by_cases him : z.im = 0
  · have hzre : z = (z.re : ℂ) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]
      · rw [him, Complex.ofReal_im]
    have heval : q.eval z.re = 0 := by
      have hreal := aeval_ofReal (K := ℂ) q z.re
      have hcast : (RCLike.ofReal z.re : ℂ) = z := hzre.symm
      rw [hcast] at hreal
      exact Complex.ofReal_eq_zero.mp (hreal.symm.trans hz)
    let m : ℝ[X] := X - C z.re
    have hm : m.Monic := monic_X_sub_C z.re
    have hdvd : m ∣ q := (dvd_iff_isRoot).2 (IsRoot.def.mpr heval)
    have hlt := natDegree_divByMonic_lt hm hdvd hq (by rw [natDegree_X_sub_C]; omega)
    have hdiv := hsign (q /ₘ m) hlt fun w hw => re_aeval_divByMonic_le hm hdvd hroot hw
    rw [← mul_divByMonic_of_dvd hm hdvd]
    exact mul_leadingCoeff_coeff_nonneg
      (leadingCoeff_coeff_nonneg_X_sub_C z.re (hroot z hz)) hdiv n
  · let m : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    have hm : m.Monic := monic_quadratic_re _ _
    have hdvd : m ∣ q := quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hz him
    have hlt := natDegree_divByMonic_lt hm hdvd hq (by rw [natDegree_quadratic_re]; omega)
    have hdiv := hsign (q /ₘ m) hlt fun w hw => re_aeval_divByMonic_le hm hdvd hroot hw
    have hmsign : ∀ i, 0 ≤ m.leadingCoeff * m.coeff i := by
      intro i
      rw [Monic.leadingCoeff hm, one_mul]
      refine coeff_nonneg_quadratic_re _ _ ?_ ?_ i
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos zero_le_two (hroot z hz))
      · exact pow_nonneg (norm_nonneg z) 2
    rw [← mul_divByMonic_of_dvd hm hdvd]
    exact mul_leadingCoeff_coeff_nonneg hmsign hdiv n

/-- Polynomials whose complex roots have nonpositive real part have coefficients of one sign. -/
theorem leadingCoeff_coeff_nonneg_of_aeval_re_le_zero (p : ℝ[X])
    (hroot : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) (n : ℕ) :
    0 ≤ p.leadingCoeff * p.coeff n := by
  suffices ∀ d, ∀ q : ℝ[X], q.natDegree = d → (∀ z : ℂ, aeval z q = 0 → z.re ≤ 0) →
      ∀ n, 0 ≤ q.leadingCoeff * q.coeff n from this p.natDegree p rfl hroot n
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hd hroot n
    by_cases hq : q = 0
    · simp [hq]
    · cases d with
      | zero =>
        rw [eq_C_of_natDegree_eq_zero hd, leadingCoeff_C, coeff_C]
        rcases n with _ | n
        · exact mul_self_nonneg _
        · simp
      | succ d =>
        have hdeg : q.degree ≠ 0 := by
          rw [degree_eq_natDegree hq, hd]
          exact_mod_cast Nat.succ_ne_zero d
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hdeg
        exact leadingCoeff_coeff_nonneg_of_root hq hroot hz
          (fun r hr hrootr => ih r.natDegree (hd ▸ hr) r rfl hrootr) n

/-- Parameter `(exp h - 1) / (exp h + 1)` along the Cayley contour. -/
def multistepCayleyArg (h : ℝ) : ℝ :=
  (Real.exp h - 1) / (Real.exp h + 1)

theorem exp_add_one_ne_zero (h : ℝ) : Real.exp h + 1 ≠ 0 := by
  linarith [Real.exp_pos h]

theorem abs_multistepCayleyArg_lt_one (h : ℝ) : |multistepCayleyArg h| < 1 := by
  have hden : 0 < Real.exp h + 1 := by linarith [Real.exp_pos h]
  rw [multistepCayleyArg, abs_div, abs_of_pos hden, div_lt_one hden, ← abs_of_pos hden,
    ← sq_lt_sq]
  nlinarith [Real.exp_pos h]

theorem one_sub_multistepCayleyArg (h : ℝ) :
    1 - multistepCayleyArg h = 2 / (Real.exp h + 1) := by
  unfold multistepCayleyArg
  field_simp [exp_add_one_ne_zero h]
  ring

theorem one_add_multistepCayleyArg (h : ℝ) :
    1 + multistepCayleyArg h = 2 * Real.exp h / (Real.exp h + 1) := by
  unfold multistepCayleyArg
  field_simp [exp_add_one_ne_zero h]
  ring

theorem div_cayleyArg (h : ℝ) :
    (1 + multistepCayleyArg h) / (1 - multistepCayleyArg h) = Real.exp h := by
  rw [one_add_multistepCayleyArg, one_sub_multistepCayleyArg]
  field_simp [exp_add_one_ne_zero h]

/-- Odd part of the logarithm, extended by zero outside the unit interval. -/
def multistepLogRatio (x : ℝ) : ℝ :=
  if |x| < 1 then Real.log (1 + x) - Real.log (1 - x) else 0

theorem multistepLogRatio_eq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    multistepLogRatio x = Real.log (1 + x) - Real.log (1 - x) := by
  simp [multistepLogRatio, hx]

theorem multistepLogRatio_zero : multistepLogRatio 0 = 0 := by
  simp [multistepLogRatio, abs_zero, Real.log_one]

theorem hasDerivAt_multistepLogRatio_zero : HasDerivAt multistepLogRatio 2 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have hL1 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hL2 := h2.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hlog : HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) 2 0 :=
    (hL1.sub hL2).congr_deriv (by norm_num)
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with x hx
  exact multistepLogRatio_eq_of_abs_lt_one (by simpa [Real.dist_eq, sub_zero] using hx)

theorem multistepLogRatio_cayleyArg (h : ℝ) :
    multistepLogRatio (multistepCayleyArg h) = h := by
  have habs := abs_multistepCayleyArg_lt_one h
  rw [multistepLogRatio_eq_of_abs_lt_one habs]
  have hpos1 : 0 < 1 + multistepCayleyArg h := by
    rw [one_add_multistepCayleyArg]
    positivity
  have hpos2 : 0 < 1 - multistepCayleyArg h := by
    rw [one_sub_multistepCayleyArg]
    positivity
  rw [← Real.log_div hpos1.ne' hpos2.ne', div_cayleyArg, Real.log_exp]

theorem multistepCayleyArg_logRatio {x : ℝ} (hx : |x| < 1) :
    multistepCayleyArg (multistepLogRatio x) = x := by
  have h1 : 0 < 1 + x := by linarith [abs_lt.mp hx]
  have h2 : 0 < 1 - x := by linarith [abs_lt.mp hx]
  rw [multistepLogRatio_eq_of_abs_lt_one hx, multistepCayleyArg]
  have hexp : Real.exp (Real.log (1 + x) - Real.log (1 - x)) = (1 + x) / (1 - x) := by
    rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  rw [hexp]
  have hden : (1 + x) / (1 - x) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  ring

theorem eval_multistepCayley_sum {k : ℕ} (c : Fin (k + 1) → ℝ) (z : ℝ) :
    (multistepCayley c).eval z =
      (2 : ℝ)⁻¹ ^ k * ∑ j, c j * (1 - z) ^ (k - j.val) * (1 + z) ^ j.val := by
  rw [multistepCayley, eval_mul, eval_C, eval_sum_fin]
  refine congrArg (fun t => (2 : ℝ)⁻¹ ^ k * t) (Finset.sum_congr rfl fun j _ => ?_)
  simp [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X]

theorem eval_multistepCayley_arg {k : ℕ} (c : Fin (k + 1) → ℝ) (h : ℝ) :
    (multistepCayley c).eval (multistepCayleyArg h) =
      (∑ j, c j * Real.exp (j.val * h)) / (Real.exp h + 1) ^ k := by
  rw [eval_multistepCayley_sum]
  let z : ℝ := multistepCayleyArg h
  have hone := one_sub_multistepCayleyArg h
  have hdiv := div_cayleyArg h
  have hz : 1 - z ≠ 0 := by
    rw [hone]
    positivity
  have hterm (j : Fin (k + 1)) : (1 - z) ^ (k - j.val) * (1 + z) ^ j.val =
      (1 - z) ^ k * Real.exp (j.val * h) := by
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hpow : (1 - z) ^ j.val ≠ 0 := pow_ne_zero _ hz
    have hstep : (1 + z) ^ j.val =
        (1 - z) ^ j.val * ((1 + z) / (1 - z)) ^ j.val := by
      rw [div_pow, ← mul_div_assoc]
      exact (mul_div_cancel_left₀ _ hpow).symm
    calc
      (1 - z) ^ (k - j.val) * (1 + z) ^ j.val =
          (1 - z) ^ (k - j.val) *
            ((1 - z) ^ j.val * ((1 + z) / (1 - z)) ^ j.val) := by rw [hstep]
      _ = (1 - z) ^ k * ((1 + z) / (1 - z)) ^ j.val := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ = (1 - z) ^ k * Real.exp (j.val * h) := by rw [hdiv, ← Real.exp_nat_mul]
  have hscale : (2 : ℝ)⁻¹ ^ k * (1 - z) ^ k = 1 / (Real.exp h + 1) ^ k := by
    rw [hone, div_pow, ← mul_div_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← div_eq_mul_inv]
  calc
    (2 : ℝ)⁻¹ ^ k * (c j * (1 - z) ^ (k - j.val) * (1 + z) ^ j.val) =
        (2 : ℝ)⁻¹ ^ k * (c j * ((1 - z) ^ (k - j.val) * (1 + z) ^ j.val)) := by
      rw [mul_assoc]
    _ = (2 : ℝ)⁻¹ ^ k * (c j * ((1 - z) ^ k * Real.exp (j.val * h))) := by
      rw [hterm]
    _ = c j * ((2 : ℝ)⁻¹ ^ k * ((1 - z) ^ k * Real.exp (j.val * h))) := by
      rw [mul_left_comm]
    _ = c j * (((2 : ℝ)⁻¹ ^ k * (1 - z) ^ k) * Real.exp (j.val * h)) := by
      rw [mul_assoc]
    _ = c j * ((1 / (Real.exp h + 1) ^ k) * Real.exp (j.val * h)) := by
      rw [hscale]
    _ = c j * Real.exp (j.val * h) / (Real.exp h + 1) ^ k := by
      rw [div_mul_eq_mul_div, one_mul, mul_div_assoc]

/-- Value of the Cayley image along the exponential contour. -/
theorem multistepCayley_sub_isBigO {k p : ℕ} {a b : Fin (k + 1) → ℝ}
    (hp : MultistepHasOrder a b p) :
    (fun h => (multistepCayley a).eval (multistepCayleyArg h) -
        h * (multistepCayley b).eval (multistepCayleyArg h)) =O[𝓝 0]
      (fun h => h ^ (p + 1)) := by
  have hD := (multistepHasOrder_iff_defect_isBigO a b p).1 hp Real.exp Real.contDiff_exp
  have hD' : (fun h => ∑ j, (a j * Real.exp (j.val * h) -
      h * b j * Real.exp (j.val * h))) =O[𝓝 0] (fun h => h ^ (p + 1)) := by
    refine hD.congr_left fun h => ?_
    simp only [Real.deriv_exp]
  have hrepr (h : ℝ) : (multistepCayley a).eval (multistepCayleyArg h) -
      h * (multistepCayley b).eval (multistepCayleyArg h) =
      (∑ j, (a j * Real.exp (j.val * h) - h * b j * Real.exp (j.val * h))) /
        (Real.exp h + 1) ^ k := by
    rw [eval_multistepCayley_arg, eval_multistepCayley_arg]
    have hmul : h * ((∑ j, b j * Real.exp (j.val * h)) / (Real.exp h + 1) ^ k) =
        (h * ∑ j, b j * Real.exp (j.val * h)) / (Real.exp h + 1) ^ k :=
      (mul_div_assoc _ _ _).symm
    rw [hmul, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg (fun t => t / (Real.exp h + 1) ^ k) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  have hinv : (fun h : ℝ => 1 / (Real.exp h + 1) ^ k) =O[𝓝 0] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => ?_)
    have hpos : (0 : ℝ) < Real.exp h + 1 := by linarith [Real.exp_pos h]
    have hone : (1 : ℝ) ≤ Real.exp h + 1 := by linarith [Real.exp_pos h]
    have hpow : 1 ≤ (Real.exp h + 1) ^ k := one_le_pow₀ hone
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div, abs_one,
      abs_of_pos (pow_pos hpos k)]
    exact (div_le_one (pow_pos hpos k)).2 hpow
  refine ((hD'.mul hinv).congr_left fun h =>
    (div_eq_mul_one_div _ _).symm.trans (hrepr h).symm).congr_right fun _ => mul_one _

/-- Defect of the two Cayley images against the logarithmic slope. -/
def multistepCayleyDefect {k : ℕ} (a b : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  (multistepCayley a).eval x - multistepLogRatio x * (multistepCayley b).eval x

theorem multistepCayleyDefect_isBigO {k p : ℕ} {a b : Fin (k + 1) → ℝ}
    (hp : MultistepHasOrder a b p) :
    multistepCayleyDefect a b =O[𝓝 0] (fun x => x ^ (p + 1)) := by
  have hsub := multistepCayley_sub_isBigO hp
  have htend := hasDerivAt_multistepLogRatio_zero.continuousAt.tendsto
  rw [multistepLogRatio_zero] at htend
  have hcomp := hsub.comp_tendsto htend
  have hlog : multistepLogRatio =O[𝓝 0] fun x => x := by
    have hsub' := hasDerivAt_multistepLogRatio_zero.isBigO_sub
    refine (hsub'.congr_left fun x => ?_).congr_right fun x => ?_
    · rw [multistepLogRatio_zero, sub_zero]
    · rw [sub_zero]
  have hpow := hlog.pow (p + 1)
  have htrans := hcomp.trans hpow
  refine htrans.congr' ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with x hx
    have habs : |x| < 1 := by simpa [Real.dist_eq, sub_zero] using hx
    rw [Function.comp_apply, multistepCayleyArg_logRatio habs, multistepCayleyDefect]
  · filter_upwards with x
    rfl

/-- Quotient `log((1+x)/(1-x)) / (2x)`, with value `1` at the origin. -/
def multistepPsi (x : ℝ) : ℝ :=
  if x = 0 then 1 else multistepLogRatio x / (2 * x)

theorem multistepPsi_zero : multistepPsi 0 = 1 := by
  simp [multistepPsi]

theorem multistepLogRatio_eq_mul_psi (x : ℝ) : multistepLogRatio x = 2 * x * multistepPsi x := by
  by_cases hx : x = 0
  · simp [hx, multistepPsi_zero, multistepLogRatio_zero]
  · rw [multistepPsi, ite_eq_right hx, ← mul_div_assoc]
    exact (mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hx)).symm

theorem eval_multistepCayley_eq_mul_order {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) (x : ℝ) :
    (multistepCayley a).eval x = x * (multistepOrderQuotient a).eval x := by
  rw [← X_mul_multistepOrderQuotient hsum, eval_mul, eval_X]

/-- Difference between the order quotient and the logarithmic multiple of `σ`. -/
def multistepOrderGap {k : ℕ} (a b : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  (multistepOrderQuotient a).eval x -
    2 * multistepPsi x * (multistepCayley b).eval x

theorem multistepCayleyDefect_eq_mul_gap {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (hsum : ∑ j, a j = 0) (x : ℝ) :
    multistepCayleyDefect a b x = x * multistepOrderGap a b x := by
  rw [multistepCayleyDefect, multistepOrderGap, eval_multistepCayley_eq_mul_order hsum,
    multistepLogRatio_eq_mul_psi]
  ring

theorem multistepOrderGap_zero {k p : ℕ} {a b : Fin (k + 1) → ℝ}
    (hp : MultistepHasOrder a b p) (hp0 : 0 < p) : multistepOrderGap a b 0 = 0 := by
  rw [multistepOrderGap, multistepPsi_zero, eval_multistepOrderQuotient_zero hp.1,
    eval_derivative_multistepCayley_zero, eval_multistepCayley_zero]
  have hq := hp.2 0 hp0
  have hlin : ∑ j, a j * (2 * (j.val : ℝ) - k) = 2 * ∑ j, a j * (j.val : ℝ) := by
    have hterm (j : Fin (k + 1)) :
        a j * (2 * (j.val : ℝ) - k) = 2 * (a j * (j.val : ℝ)) - (k : ℝ) * a j := by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp.1, mul_zero, sub_zero]
  rw [hlin]
  have hmom : ∑ j, a j * (j.val : ℝ) = ∑ j, b j := by
    simpa [pow_one, pow_zero, mul_one] using hq
  rw [hmom]
  ring

theorem isBigO_mul_id_left {G : ℝ → ℝ} {p : ℕ} (hG : G 0 = 0)
    (h : (fun x => x * G x) =O[𝓝 0] (fun x => x ^ (p + 1))) :
    G =O[𝓝 0] (fun x => x ^ p) := by
  obtain ⟨c, hc0, hb⟩ := h.exists_pos
  rw [isBigOWith_iff] at hb
  refine IsBigO.of_bound c (hb.mono fun x hx => ?_)
  rw [norm_pow, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs] at hx
  by_cases hx0 : x = 0
  · rw [hx0, hG, norm_zero]
    exact mul_nonneg hc0.le (norm_nonneg _)
  · rw [pow_succ, mul_comm (|x| ^ p), mul_left_comm] at hx
    rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hx (abs_pos.mpr hx0)

theorem multistepOrderGap_isBigO {k p : ℕ} {a b : Fin (k + 1) → ℝ}
    (hp : MultistepHasOrder a b p) (hp0 : 0 < p) :
    multistepOrderGap a b =O[𝓝 0] (fun x => x ^ p) := by
  have hdef := (multistepCayleyDefect_isBigO hp).congr_left
    (multistepCayleyDefect_eq_mul_gap hp.1)
  exact isBigO_mul_id_left (multistepOrderGap_zero hp hp0) hdef

/-- A continuous factor of a higher-order monomial vanishes at the origin. -/
theorem continuous_zero_of_mul_pow_isBigO {G : ℝ → ℝ} {m n : ℕ} (hmn : m < n)
    (hG : ContinuousAt G 0)
    (h : (fun x => x ^ m * G x) =O[𝓝 0] (fun x => x ^ n)) : G 0 = 0 := by
  obtain ⟨c, hc0, hb⟩ := h.exists_pos
  rw [isBigOWith_iff] at hb
  have hO : G =O[𝓝[≠] 0] fun x => x ^ (n - m) := by
    refine IsBigO.of_bound c ?_
    rw [eventually_nhdsWithin_iff]
    refine hb.mono fun x hx hx0 => ?_
    rw [norm_pow, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs] at hx
    have hpow : |x| ^ n = |x| ^ m * |x| ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn.le]
    rw [hpow, mul_left_comm] at hx
    rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hx (pow_pos (abs_pos.mpr hx0) m)
  have hpow0 : Tendsto (fun x : ℝ => x ^ (n - m)) (𝓝 0) (𝓝 0) := by
    have hne : n - m ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hmn)
    simpa [zero_pow hne] using ((continuous_pow (n - m)).tendsto (0 : ℝ))
  exact tendsto_nhds_unique (hG.tendsto.mono_left nhdsWithin_le_nhds)
    (hO.trans_tendsto (hpow0.mono_left nhdsWithin_le_nhds))

theorem coeff_eq_zero_of_eval_isBigO (q : ℝ[X]) {n : ℕ}
    (h : (fun x => q.eval x) =O[𝓝 0] (fun x => x ^ n)) {m : ℕ} (hm : m < n) :
    q.coeff m = 0 := by
  revert hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    obtain ⟨g, hg⟩ := (X_pow_dvd_iff (n := m)).2 fun d hd => ih d hd (hd.trans hm)
    have hcoeff : q.coeff m = g.eval 0 := by
      rw [hg, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    rw [hcoeff]
    have heval : (fun x => x ^ m * g.eval x) =O[𝓝 0] (fun x => x ^ n) := by
      refine h.congr_left fun x => ?_
      rw [hg, eval_mul, eval_pow, eval_X]
    exact continuous_zero_of_mul_pow_isBigO hm g.continuousAt heval

/-- **Gap 14.12.** The first Dahlquist barrier, including the stronger bound
for explicit multistep methods. -/
theorem multistep_order_le_dahlquist {k p : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0)
    (hstab : IsZeroStable (multistepPolynomial a)) (hp : MultistepHasOrder a b p) :
    p ≤ k + (if Even k then 2 else 1) ∧ (b (Fin.last k) / a (Fin.last k) ≤ 0 → p ≤ k) := by
  sorry

/-- Characteristic polynomial of the backward differentiation formula of degree $k$. -/
def bdfPolynomial (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.Icc 1 k, C ((j : ℂ)⁻¹) * X ^ (k - j) * (X - 1) ^ j

/-- The defining formula of `bdfPolynomial`. -/
theorem bdfPolynomial_def (k : ℕ) :
    bdfPolynomial k = ∑ j ∈ Finset.Icc 1 k, C ((j : ℂ)⁻¹) * X ^ (k - j) * (X - 1) ^ j := by
  rfl

/-- **Gap 14.13.** Backward differentiation satisfies the root condition exactly
up to order six. -/
theorem isZeroStable_bdfPolynomial_iff {k : ℕ} (hk : 0 < k) :
    IsZeroStable (bdfPolynomial k) ↔ k ≤ 6 := by
  sorry

end NASC
