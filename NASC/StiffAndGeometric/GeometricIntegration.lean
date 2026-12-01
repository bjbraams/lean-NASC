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
# Geometric integration

Preservation of quadratic invariants, modified fields and the Strang splitting expansion.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix Asymptotics Polynomial Complex Metric
open scoped Matrix Topology Interval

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
