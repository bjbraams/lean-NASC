module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Complex.Polynomial.Basic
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
