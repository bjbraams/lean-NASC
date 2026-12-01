/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# Matrix functions and matrix equations

Hermite interpolation on Jordan blocks, contour and power-series calculus, and Sylvester
and Lyapunov equations. See gaps 6.1–6.7.
The Jordan block proofs use Mathlib's polynomial Taylor and Hasse derivative identities.
The Hermite interpolant uses TauCeti's ordinary-derivative jet bijection. The Sylvester
spectrum proof uses Mathlib's eigenvalue existence theorem over algebraically closed fields.
For the integral solutions, TauCeti supplies exponential decay from a stable annihilating
polynomial and Mathlib supplies the fundamental theorem of calculus on the half-line.

## Main definitions

* `NASC.jordanBlock n z`: the `n × n` Jordan block with eigenvalue `z`.
* `NASC.matrixFunctionOnCircle f c r A`: the Cauchy integral of `f` against the resolvent of
  `A` over the circle of center `c` and radius `r`.
* `NASC.sylvesterLinearMap A B`: the operator `X ↦ A * X - X * B`.

## Main results

* `NASC.aeval_jordanBlock_apply_hasseDeriv`, `NASC.aeval_jordanBlock_apply`: polynomials of a
  Jordan block are upper triangular Toeplitz matrices of (Hasse) derivatives.
* `NASC.pow_jordanBlock_apply`: the binomial formula for the powers of a Jordan block.
* `NASC.existsUnique_polynomial_iteratedDerivative`: Hermite interpolation.
* `NASC.summable_smul_pow_jordanBlock_iff`, `NASC.matrixFunctionOnCircle_jordanBlock_apply`:
  power-series and contour calculus on a Jordan block.
* `NASC.exists_hasFDerivAt_matrixFunctionOnCircle_fromBlocks`: the Fréchet derivative as an
  off-diagonal block.
* `NASC.spectrum_sylvesterLinearMap`, `NASC.sylvester_integral_spec`,
  `NASC.lyapunov_integral_spec`: Sylvester and Lyapunov equations.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator
open Filter MeasureTheory Matrix Polynomial

/-- The size-$n$ Jordan block with eigenvalue $z$. -/
def jordanBlock {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (z : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun i j ↦ if i = j then z else if j.val = i.val + 1 then 1 else 0

/-- The entries of a Jordan block. -/
theorem jordanBlock_apply {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (z : 𝕜) (i j : Fin n) :
    jordanBlock n z i j = if i = j then z else if j.val = i.val + 1 then 1 else 0 := by
  unfold jordanBlock
  rfl

/-- The nilpotent Jordan block has ones on its first superdiagonal. -/
theorem jordanBlock_zero_apply {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (i j : Fin n) :
    jordanBlock n (0 : 𝕜) i j = if j.val = i.val + 1 then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [jordanBlock]
  · simp only [jordanBlock, ite_eq_right h]

/-- The powers of the nilpotent Jordan block shift along successive superdiagonals. -/
theorem pow_jordanBlock_zero_apply {𝕜 : Type*} [Ring 𝕜] {n : ℕ}
    (k : ℕ) (i j : Fin n) :
    (jordanBlock n (0 : 𝕜) ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    have h : j.val = i.val ↔ i = j := by rw [eq_comm, Fin.val_inj]
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [jordanBlock_zero_apply]
    by_cases hi : i.val + 1 < n
    · let a : Fin n := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single a]
      · have h : j.val = a.val + k ↔ j.val = i.val + k.succ := by
          dsimp only [a]
          omega
        rw [ite_eq_left rfl, one_mul, ih]
        simp only [h]
      · intro b _ hb
        have h : b.val ≠ i.val + 1 := fun he ↦ hb (Fin.ext he)
        simp only [ite_eq_right h, zero_mul]
      · simp
    · have h (b : Fin n) : b.val ≠ i.val + 1 := by omega
      have hj : j.val ≠ i.val + k.succ := by omega
      simp only [h, ite_eq_right hj, ite_false, zero_mul, Finset.sum_const_zero]

/-- On the nilpotent block a polynomial has its coefficients on the superdiagonals. -/
theorem aeval_jordanBlock_zero_apply {R : Type*} [CommRing R] {n : ℕ} (p : R[X])
    (i j : Fin n) :
    (Polynomial.aeval (jordanBlock n (0 : R)) p) i j =
      if i ≤ j then p.coeff (j.val - i.val) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    by_cases h : i ≤ j
    · simp only [map_add, Matrix.add_apply, hp, hq, ite_eq_left h, Polynomial.coeff_add]
    · simp only [map_add, Matrix.add_apply, hp, hq, ite_eq_right h, add_zero]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_apply,
      pow_jordanBlock_zero_apply]
    by_cases h : i ≤ j
    · have he : j.val = i.val + k ↔ j.val - i.val = k := by
        omega
      simp only [ite_eq_left h, he, Polynomial.coeff_monomial]
      by_cases hd : j.val - i.val = k
      · simp [hd]
      · simp [hd]
    · have he : j.val ≠ i.val + k := by
        omega
      simp only [ite_eq_right h, ite_eq_right he, smul_zero]

/-- Polynomial evaluation on a Jordan block over a commutative ring is the upper triangular
Toeplitz matrix of Hasse derivatives. -/
theorem aeval_jordanBlock_apply_hasseDeriv {R : Type*} [CommRing R] {n : ℕ} (p : R[X]) (z : R)
    (i j : Fin n) :
    (Polynomial.aeval (jordanBlock n z) p) i j =
      if i ≤ j then (Polynomial.hasseDeriv (j.val - i.val) p).eval z else 0 := by
  let S := jordanBlock n (0 : R)
  have hsplit : S + algebraMap R (Matrix (Fin n) (Fin n) R) z = jordanBlock n z := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext a b
    by_cases h : a = b
    · subst b
      simp [S, jordanBlock, Matrix.smul_apply]
    · simp [S, jordanBlock, Matrix.smul_apply, h]
  have ht : Polynomial.aeval S (Polynomial.taylor z p) =
      Polynomial.aeval (jordanBlock n z) p := by
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, hsplit]
  rw [← ht, aeval_jordanBlock_zero_apply]
  by_cases h : i ≤ j
  · simp only [ite_eq_left h, Polynomial.taylor_coeff]
  · simp only [ite_eq_right h]

/-- **Gap 6.1.** Polynomial evaluation on a Jordan block is the upper triangular
Toeplitz matrix of normalized derivatives. -/
theorem aeval_jordanBlock_apply {K : Type*} [Field K] [CharZero K] {n : ℕ} (p : K[X]) (z : K)
    (i j : Fin n) :
    (Polynomial.aeval (jordanBlock n z) p) i j =
      if i ≤ j then (Polynomial.derivative^[j.val - i.val] p).eval z / (j.val - i.val).factorial
      else 0 := by
  rw [aeval_jordanBlock_apply_hasseDeriv]
  by_cases h : i ≤ j
  · simp only [ite_eq_left h]
    let k := j.val - i.val
    have hfact : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hd : Polynomial.derivative^[k] p = k.factorial • Polynomial.hasseDeriv k p :=
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (k := k)) p).symm
    rw [hd, Polynomial.eval_smul, nsmul_eq_mul]
    exact (eq_div_iff hfact).mpr (mul_comm _ _)
  · simp only [ite_eq_right h]

/-- **Gap 6.1.** Given jet data at distinct eigenvalues, the Hermite interpolant is
uniquely determined in degrees smaller than the sum of the requested multiplicities. When all
multiplicities vanish the interpolant is the zero polynomial. -/
theorem existsUnique_polynomial_iteratedDerivative {K : Type*} [Field K] [CharZero K] {s : ℕ}
    (z : Fin s → K) (hz : Function.Injective z) (m : Fin s → ℕ)
    (jet : ∀ i, Fin (m i) → K) :
    ∃! p : K[X], p.degree < (∑ i, m i : ℕ) ∧
      ∀ i j, (Polynomial.derivative^[j.val] p).eval (z i) = jet i j := by
  -- TauCeti's bijectivity theorem includes zero multiplicities.
  have hb := Polynomial.eval_iterate_derivative_bijective_iff_of_charZero
    (a := z) (m := m) |>.mpr (fun i j hij _ _ ↦ fun h ↦ hij (hz h))
  obtain ⟨p, hp⟩ := hb.surjective jet
  refine ⟨p, ⟨?_, fun i j ↦ congrFun (congrFun hp i) j⟩, ?_⟩
  · exact Polynomial.mem_degreeLT.mp p.property
  · intro q ⟨hq, hqjet⟩
    have heq : (⟨q, Polynomial.mem_degreeLT.mpr hq⟩ :
        Polynomial.degreeLT K (∑ i, m i)) = p :=
      hb.injective ((funext fun i ↦ funext (hqjet i)).trans hp.symm)
    exact congrArg Subtype.val heq

/-- Holomorphic functional calculus by the positively oriented circle that encloses the
spectrum. The use theorems require the radius and spectral containment explicitly. -/
def matrixFunctionOnCircle {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    circleIntegral (fun z ↦ f z • (z • (1 : Matrix n n ℂ) - A)⁻¹) c r

/-- The defining formula for `matrixFunctionOnCircle`. -/
theorem matrixFunctionOnCircle_def {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (A : Matrix n n ℂ) :
    matrixFunctionOnCircle f c r A = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z ↦ f z • (z • (1 : Matrix n n ℂ) - A)⁻¹) c r := by
  unfold matrixFunctionOnCircle
  rfl

/-- Entries of a Jordan-block power are the corresponding binomial coefficients times
powers of its eigenvalue. -/
theorem pow_jordanBlock_apply {R : Type*} [CommRing R] {n : ℕ} (z : R) (k : ℕ) (i j : Fin n) :
    (jordanBlock n z ^ k) i j =
      if i ≤ j then (k.choose (j.val - i.val) : R) * z ^ (k - (j.val - i.val)) else 0 := by
  have h := aeval_jordanBlock_apply_hasseDeriv (Polynomial.X ^ k) z i j
  rw [map_pow, Polynomial.aeval_X] at h
  rw [h, ← Polynomial.monomial_one_right_eq_X_pow, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_monomial, mul_one]

/-- **Gap 6.2.** The Jordan-block power series converges precisely when its scalar
entry series, indexed by the derivatives up to the size of the block, converge. -/
theorem summable_smul_pow_jordanBlock_iff {n : ℕ} (a : ℕ → ℂ) (z : ℂ) :
    Summable (fun k ↦ a k • jordanBlock n z ^ k) ↔
      ∀ j : Fin n, Summable (fun k ↦ if j.val ≤ k then
        a k * (k.choose j.val : ℂ) * z ^ (k - j.val) else 0) := by
  have hterm (i j : Fin n) (hij : i ≤ j) (k : ℕ) :
      (a k • jordanBlock n z ^ k) i j =
        if j.val - i.val ≤ k then
          a k * (k.choose (j.val - i.val) : ℂ) * z ^ (k - (j.val - i.val)) else 0 := by
    rw [Matrix.smul_apply, smul_eq_mul, pow_jordanBlock_apply, ite_eq_left hij]
    by_cases hk : j.val - i.val ≤ k
    · rw [ite_eq_left hk, mul_assoc]
    · rw [ite_eq_right hk, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk), Nat.cast_zero,
        zero_mul, mul_zero]
  have hmatrix : Summable (fun k ↦ a k • jordanBlock n z ^ k) ↔
      ∀ i j, Summable (fun k ↦ (a k • jordanBlock n z ^ k) i j) := by
    constructor
    · intro h i j
      exact Pi.summable.mp (Pi.summable.mp h i) j
    · intro h
      exact Pi.summable.mpr fun i ↦ Pi.summable.mpr (h i)
  rw [hmatrix]
  constructor
  · intro h j
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    let i : Fin n := ⟨0, hn⟩
    have hij : i ≤ j := Nat.zero_le _
    have hh := h i j
    simp only [hterm i j hij, i, Nat.sub_zero] at hh
    exact hh
  · intro h i j
    by_cases hij : i ≤ j
    · let d : Fin n := ⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩
      simpa only [d, hterm i j hij] using h d
    · simp only [Matrix.smul_apply, pow_jordanBlock_apply, ite_eq_right hij, smul_zero]
      exact summable_zero

/-- The resolvent of a Jordan block is a finite geometric series in its nilpotent part. -/
private theorem inv_smul_one_sub_jordanBlock {n : ℕ} {w z : ℂ} (hw : w ≠ z) :
    (w • (1 : Matrix (Fin n) (Fin n) ℂ) - jordanBlock n z)⁻¹ =
      (w - z)⁻¹ • ∑ k ∈ Finset.range n, ((w - z)⁻¹ • jordanBlock n (0 : ℂ)) ^ k := by
  let N := jordanBlock n (0 : ℂ)
  let T := (w - z)⁻¹ • N
  have hp : N ^ n = 0 := by
    ext i j
    have h : j.val ≠ i.val + n := by omega
    simp only [N, pow_jordanBlock_zero_apply, h, ite_false, Matrix.zero_apply]
  have ht : T ^ n = 0 := by simp only [T, smul_pow, hp, smul_zero]
  have hJ : jordanBlock n z = z • (1 : Matrix (Fin n) (Fin n) ℂ) + N := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [N, jordanBlock_apply]
    · simp [N, jordanBlock_apply, hij]
  have hS : w • (1 : Matrix (Fin n) (Fin n) ℂ) - jordanBlock n z =
      (w - z) • (1 - T) := by
    have hT : T = (w - z)⁻¹ • N := rfl
    rw [hJ, sub_add_eq_sub_sub, ← sub_smul, smul_sub, hT, smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_smul]
  apply Matrix.inv_eq_right_inv
  rw [hS, smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_smul,
    mul_neg_geom_sum, ht, sub_zero]

/-- Each Jordan resolvent entry is either zero or a reciprocal power of the distance
from the eigenvalue. -/
private theorem inv_smul_one_sub_jordanBlock_apply {n : ℕ} {w z : ℂ} (hw : w ≠ z)
    (i j : Fin n) :
    ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - jordanBlock n z)⁻¹) i j =
      if i ≤ j then 1 / (w - z) ^ (j.val - i.val + 1) else 0 := by
  rw [inv_smul_one_sub_jordanBlock hw]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_pow, pow_jordanBlock_zero_apply]
  by_cases hij : i ≤ j
  · have hd : j.val - i.val ∈ Finset.range n :=
      Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt)
    have hk (k : ℕ) : j.val = i.val + k ↔ k = j.val - i.val := by omega
    simp only [hk, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hd,
      ite_true, ite_eq_left hij, one_div, inv_pow, pow_succ']
    field_simp
  · have hk (k : ℕ) : j.val ≠ i.val + k := by omega
    simp only [hk, ite_false, smul_zero, Finset.sum_const_zero, ite_eq_right hij]

/-- **Gap 6.2.** The contour functional calculus on a Jordan block uses the scalar
derivatives of the holomorphic function. -/
theorem matrixFunctionOnCircle_jordanBlock_apply {n : ℕ}
    (f : ℂ → ℂ) (c z : ℂ) {r : ℝ} (hz : z ∈ Metric.ball c r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r)) (i j : Fin n) :
    matrixFunctionOnCircle f c r (jordanBlock n z) i j =
      if i ≤ j then iteratedDeriv (j.val - i.val) f z / (j.val - i.val).factorial
      else 0 := by
  have hr : 0 ≤ r := (Metric.nonempty_ball.mp ⟨z, hz⟩).le
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ f w • (w • (1 : Matrix (Fin n) (Fin n) ℂ) - jordanBlock n z)⁻¹
  let Eₗ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E := Eₗ.toContinuousLinearMap
  have hne (w : ℂ) (hw : w ∈ Metric.sphere c r) : w ≠ z := by
    intro h
    subst w
    exact (Metric.mem_ball.mp hz).ne (Metric.mem_sphere.mp hw)
  have hc : ContinuousOn G (Metric.sphere c r) := by
    have hf' := hf.continuousOn.mono Metric.sphere_subset_closedBall
    have hg : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (Metric.sphere c r) :=
      (continuous_id.sub continuous_const).continuousOn.inv₀ fun w hw ↦ sub_ne_zero.mpr (hne w hw)
    have hT : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹ • jordanBlock n (0 : ℂ)) (Metric.sphere c r) :=
      hg.smul continuousOn_const
    have hsum := continuousOn_finsetSum (Finset.range n) fun k _ ↦ hT.pow k
    refine (hf'.smul (hg.smul hsum)).congr ?_
    intro w hw
    dsimp only [G]
    rw [inv_smul_one_sub_jordanBlock (hne w hw)]
    rfl
  have hcomm : E (circleIntegral G c r) = circleIntegral (fun w ↦ E (G w)) c r := by
    unfold circleIntegral
    rw [← E.intervalIntegral_comp_comm (hc.circleIntegrable hr).out]
    simp_rw [map_smul]
  rw [matrixFunctionOnCircle_def, Matrix.smul_apply]
  have hentry : (circleIntegral G c r) i j = circleIntegral (fun w ↦ E (G w)) c r := hcomm
  rw [hentry]
  have hEval (w : ℂ) (hw : w ∈ Metric.sphere c r) :
      E (G w) = f w * (if i ≤ j then 1 / (w - z) ^ (j.val - i.val + 1) else 0) :=
    congrArg (fun t ↦ f w * t) (inv_smul_one_sub_jordanBlock_apply (hne w hw) i j)
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij]
    have hC := hf.differentiableOn.circleIntegral_one_div_sub_pow_smul (j.val - i.val) hz
    have hval : circleIntegral (fun w ↦ E (G w)) c r =
        circleIntegral (fun w ↦ (1 / (w - z) ^ (j.val - i.val + 1)) • f w) c r := by
      apply circleIntegral.integral_congr hr
      intro w hw
      simpa only [ite_eq_left hij, smul_eq_mul, mul_comm] using hEval w hw
    rw [hval, hC]
    simp only [smul_eq_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero, hpi]
  · rw [ite_eq_right hij]
    have hzero : circleIntegral (fun w ↦ E (G w)) c r = 0 := calc
      _ = circleIntegral (fun _ ↦ (0 : ℂ)) c r :=
        circleIntegral.integral_congr hr fun w hw ↦ by
          simpa only [ite_eq_right hij, mul_zero] using hEval w hw
      _ = 0 := by simp [circleIntegral]
    rw [hzero, smul_zero]

/-- A point of the circle `|z - c| = r` lies outside every spectrum contained in the open disc. -/
private theorem notMem_spectrum_of_mem_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {c z : ℂ} {r : ℝ} (hA : spectrum ℂ A ⊆ Metric.ball c r)
    (hz : z ∈ Metric.sphere c r) : z ∉ spectrum ℂ A := by
  intro hzA
  exact (Metric.mem_ball.mp (hA hzA)).ne (Metric.mem_sphere.mp hz)

/-- Inversion is continuous on the invertible matrices. -/
private theorem continuousOn_matrix_inv {n : ℕ} :
    ContinuousOn (fun B : Matrix (Fin n) (Fin n) ℂ => B⁻¹) {B | IsUnit B} := by
  refine ContinuousOn.congr (differentiableOn_inverse (𝕜 := ℂ)).continuousOn ?_
  intro B _
  simp [nonsing_inv_eq_ringInverse]

/-- The resolvent of an upper-triangular block matrix with equal diagonal blocks. -/
private theorem inv_smul_one_sub_fromBlocks {n : ℕ} (z : ℂ)
    (A E : Matrix (Fin n) (Fin n) ℂ) :
    (z • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - Matrix.fromBlocks A E 0 A)⁻¹ =
      Matrix.fromBlocks ((z • 1 - A)⁻¹) ((z • 1 - A)⁻¹ * E * (z • 1 - A)⁻¹) 0
        ((z • 1 - A)⁻¹) := by
  have hshift : z • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
      Matrix.fromBlocks A E 0 A =
      Matrix.fromBlocks (z • 1 - A) (-E) 0 (z • 1 - A) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [hshift, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ Iff.rfl]
  simp [mul_neg, neg_mul, neg_neg, mul_assoc]

/-- On the circle the resolvent is continuous, because the spectrum stays in the open disc. -/
private theorem continuousOn_resolvent_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} {r : ℝ} (hA : spectrum ℂ A ⊆ Metric.ball c r) :
    ContinuousOn (fun z : ℂ => (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹)
      (Metric.sphere c r) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  have hAff : Continuous fun z : ℂ => z • (1 : M) - A :=
    (continuous_id.smul continuous_const).sub continuous_const
  refine (continuousOn_matrix_inv (n := n)).comp hAff.continuousOn ?_
  intro z hz
  have hzA : z ∉ spectrum ℂ A := notMem_spectrum_of_mem_sphere hA hz
  simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hzA)

/-- A matrix entry passes through a circle integral. -/
private theorem circleIntegral_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ℂ → Matrix ι κ ℂ) (c : ℂ) (r : ℝ) (hg : CircleIntegrable g c r) (i : ι) (j : κ) :
    (circleIntegral g c r) i j = circleIntegral (fun z => g z i j) c r := by
  let Eₗ : Matrix ι κ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E := Eₗ.toContinuousLinearMap
  have hcomm : E (circleIntegral g c r) = circleIntegral (fun z => E (g z)) c r := by
    unfold circleIntegral
    rw [← E.intervalIntegral_comp_comm hg.out]
    simp_rw [map_smul]
  exact hcomm

/-- Scalar multiplication by a holomorphic function preserves analyticity of the resolvent. -/
private theorem analyticAt_smul_resolvent {n : ℕ} (f : ℂ → ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : z ∉ spectrum ℂ A) :
    AnalyticAt ℂ (fun p : Matrix (Fin n) (Fin n) ℂ × ℂ =>
      f p.2 • (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - p.1)⁻¹) (A, z) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  have hunit : IsUnit (z • (1 : M) - A) := by
    simpa [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hz
  have hAff : AnalyticAt ℂ (fun p : M × ℂ => p.2 • (1 : M) - p.1) (A, z) :=
    ((analyticAt_snd.smul (analyticAt_const (v := (1 : M)))).sub analyticAt_fst)
  have hInvRing : AnalyticAt ℂ (Ring.inverse ∘ fun p : M × ℂ => p.2 • (1 : M) - p.1) (A, z) :=
    (analyticAt_inverse (𝕜 := ℂ) hunit.unit).comp_of_eq hAff hunit.unit_spec.symm
  have hInv : AnalyticAt ℂ (fun p : M × ℂ => (p.2 • (1 : M) - p.1)⁻¹) (A, z) :=
    hInvRing.congr <| Filter.Eventually.of_forall fun p => by
      dsimp only [Function.comp_def]
      rw [← nonsing_inv_eq_ringInverse]
  exact (hf.comp analyticAt_snd).smul hInv

/-- The contour calculus sends a block-triangular matrix to a block-triangular matrix. -/
private theorem matrixFunctionOnCircle_fromBlocks_eq {n : ℕ} (f : ℂ → ℂ) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (A E : Matrix (Fin n) (Fin n) ℂ)
    (hf : ContinuousOn f (Metric.sphere c r)) (hA : spectrum ℂ A ⊆ Metric.ball c r) :
    matrixFunctionOnCircle f c r (Matrix.fromBlocks A E 0 A) =
      Matrix.fromBlocks (matrixFunctionOnCircle f c r A)
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          circleIntegral (fun z => f z • ((z • 1 - A)⁻¹ * E * (z • 1 - A)⁻¹)) c r)
        0 (matrixFunctionOnCircle f c r A) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let N := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
  let c₀ : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let R : ℂ → M := fun z => (z • (1 : M) - A)⁻¹
  let diag : ℂ → M := fun z => f z • R z
  let off : ℂ → M := fun z => f z • (R z * E * R z)
  let big : ℂ → N := fun z =>
    f z • (z • (1 : N) - Matrix.fromBlocks A E 0 A)⁻¹
  have hR : ContinuousOn R (Metric.sphere c r) := continuousOn_resolvent_sphere hA
  have hdiag : ContinuousOn diag (Metric.sphere c r) := hf.smul hR
  have hRE : ContinuousOn (fun z => R z * E) (Metric.sphere c r) :=
    ((ContinuousLinearMap.mul ℂ M).continuous.comp_continuousOn hR).clm_apply continuousOn_const
  have hmul : ContinuousOn (fun z => R z * E * R z) (Metric.sphere c r) :=
    ((ContinuousLinearMap.mul ℂ M).continuous.comp_continuousOn hRE).clm_apply hR
  have hoff : ContinuousOn off (Metric.sphere c r) := hf.smul hmul
  have hbig_eq (z : ℂ) : big z = Matrix.fromBlocks (diag z) (off z) 0 (diag z) := by
    dsimp only [big, diag, off, R]
    rw [inv_smul_one_sub_fromBlocks, Matrix.fromBlocks_smul, smul_zero]
  let blocks : ℂ → M × M × M × M := fun z => (diag z, off z, 0, diag z)
  have hblocks : ContinuousOn blocks (Metric.sphere c r) :=
    hdiag.prodMk (hoff.prodMk (continuousOn_const.prodMk hdiag))
  let lin : (M × M × M × M) →ₗ[ℂ] N :=
    { toFun := fun p => Matrix.fromBlocks p.1 p.2.1 p.2.2.1 p.2.2.2
      map_add' := fun _ _ => by
        ext i j
        cases i <;> cases j <;> rfl
      map_smul' := fun _ _ => by
        ext i j
        cases i <;> cases j <;> rfl }
  have hbig : ContinuousOn big (Metric.sphere c r) := by
    refine ContinuousOn.congr
      ((LinearMap.toContinuousLinearMap lin).continuous.comp_continuousOn hblocks) fun z _ => ?_
    rw [LinearMap.coe_toContinuousLinearMap', Function.comp_apply]
    have happly : lin (blocks z) = Matrix.fromBlocks (diag z) (off z) 0 (diag z) := by
      dsimp [lin, blocks]
    rw [happly]
    exact hbig_eq z
  have hint : CircleIntegrable big c r := hbig.circleIntegrable hr.le
  have hdiagI : CircleIntegrable diag c r := hdiag.circleIntegrable hr.le
  have hoffI : CircleIntegrable off c r := hoff.circleIntegrable hr.le
  rw [matrixFunctionOnCircle_def, matrixFunctionOnCircle_def]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply]
    rw [circleIntegral_entry big c r hint, circleIntegral_entry diag c r hdiagI]
    refine congrArg (fun t : ℂ => c₀ • t) ?_
    exact circleIntegral.integral_congr hr.le fun z _ => by rw [hbig_eq]; rfl
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply]
    rw [circleIntegral_entry big c r hint, circleIntegral_entry off c r hoffI]
    refine congrArg (fun t : ℂ => c₀ • t) ?_
    exact circleIntegral.integral_congr hr.le fun z _ => by rw [hbig_eq]; rfl
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.zero_apply]
    rw [circleIntegral_entry big c r hint]
    rw [circleIntegral.integral_congr hr.le (g := fun _ => (0 : ℂ)) (h := fun z _ => ?_)]
    · simp [circleIntegral]
    · rw [hbig_eq]
      rfl
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply]
    rw [circleIntegral_entry big c r hint, circleIntegral_entry diag c r hdiagI]
    refine congrArg (fun t : ℂ => c₀ • t) ?_
    exact circleIntegral.integral_congr hr.le fun z _ => by rw [hbig_eq]; rfl

/-- **Gap 6.4.** The Fréchet derivative of the contour functional calculus appears as the
upper-right block of the same function evaluated on the block triangular input. -/
theorem exists_hasFDerivAt_matrixFunctionOnCircle_fromBlocks {n : ℕ}
    (f : ℂ → ℂ) (c : ℂ) {r : ℝ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r))
    (hA : spectrum ℂ A ⊆ Metric.ball c r) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ,
      HasFDerivAt (matrixFunctionOnCircle f c r) L A ∧
        ∀ E, matrixFunctionOnCircle f c r (Matrix.fromBlocks A E 0 A) =
          Matrix.fromBlocks (matrixFunctionOnCircle f c r A) (L E) 0
            (matrixFunctionOnCircle f c r A) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun B C => Matrix.ext fun i _ => Fin.elim0 i⟩
    refine ⟨0, hasFDerivAt_of_subsingleton _ A, ?_⟩
    intro E
    exact Matrix.ext fun i _ =>
      match i with
      | Sum.inl k => Fin.elim0 k
      | Sum.inr k => Fin.elim0 k
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
    have hr : 0 < r := by
      by_contra hnr
      have hempty : Metric.ball c r = (∅ : Set ℂ) := Metric.ball_eq_empty.mpr (le_of_not_gt hnr)
      exact (spectrum.nonempty A).ne_empty (Set.subset_empty_iff.mp (hA.trans hempty.subset))
    let M := Matrix (Fin n) (Fin n) ℂ
    let c₀ : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    let R : ℂ → M := fun z => (z • (1 : M) - A)⁻¹
    let G : ℂ → M →L[ℂ] M := fun z =>
      (f z) • (ContinuousLinearMap.mulLeftRight ℂ M) (R z) (R z)
    let L : M →L[ℂ] M := c₀ • circleIntegral G c r
    let F : M × ℂ → M := fun p => f p.2 • (p.2 • (1 : M) - p.1)⁻¹
    have hRcont : ContinuousOn R (Metric.sphere c r) := continuousOn_resolvent_sphere hA
    have hmul : ContinuousOn (fun z => (ContinuousLinearMap.mulLeftRight ℂ M) (R z))
        (Metric.sphere c r) :=
      (ContinuousLinearMap.mulLeftRight ℂ M).continuous.comp_continuousOn hRcont
    have hG : ContinuousOn G (Metric.sphere c r) :=
      (hf.continuousOn.mono Metric.sphere_subset_closedBall).smul (hmul.clm_apply hRcont)
    have hGint : CircleIntegrable G c r := hG.circleIntegrable hr.le
    have hslice (z : ℂ) (hz : z ∈ Metric.sphere c r) :
        (fderiv ℂ F (A, z)).comp (ContinuousLinearMap.inl ℂ M ℂ) = G z := by
      have hzA : z ∉ spectrum ℂ A := notMem_spectrum_of_mem_sphere hA hz
      have hresSet : z ∈ resolventSet ℂ A := by simpa [spectrum] using hzA
      have hF : AnalyticAt ℂ F (A, z) :=
        analyticAt_smul_resolvent f (hf z (Metric.sphere_subset_closedBall hz)) hzA
      have hres0 := spectrum.hasFDerivAt_resolvent (𝕜 := ℂ) (a := A) (k := z) hresSet
      have hinv (X : M) : resolvent X z = (z • (1 : M) - X)⁻¹ := by
        unfold resolvent
        rw [Algebra.algebraMap_eq_smul_one, ← nonsing_inv_eq_ringInverse]
      have hres :=
        (hres0.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun X => (hinv X).symm)).congr_fderiv (by rw [hinv A])
      have hcomp := (hF.differentiableAt.hasFDerivAt).comp (f := fun X : M => (X, z)) A
        (hasFDerivAt_prodMk_left A z)
      have hsmul := hres.const_smul (f z)
      have hfun : (F ∘ fun X : M => (X, z)) = fun X => F (X, z) := funext fun _ => rfl
      have hbody : (fun X : M => f z • (z • (1 : M) - X)⁻¹) = fun X => F (X, z) :=
        funext fun _ => rfl
      exact (hfun ▸ hcomp).unique (hbody ▸ hsmul)
    have hAn : ∀ ζ ∈ Metric.sphere c |r|, AnalyticAt ℂ F (A, ζ) := by
      intro ζ hζ
      rw [abs_of_pos hr] at hζ
      exact analyticAt_smul_resolvent f (hf ζ (Metric.sphere_subset_closedBall hζ))
        (notMem_spectrum_of_mem_sphere hA hζ)
    have hderivInt :=
      (TauCeti.hasFDerivAt_circleIntegral (f := F) (c := c) (R := r) (p := A) hAn).congr_fderiv
        (circleIntegral.integral_congr hr.le fun z hz => hslice z hz)
    refine ⟨L, ?_, ?_⟩
    · unfold matrixFunctionOnCircle
      exact hderivInt.const_smul c₀
    · intro E
      have hblock := matrixFunctionOnCircle_fromBlocks_eq f c hr A E
        (hf.continuousOn.mono Metric.sphere_subset_closedBall) hA
      have happ : (circleIntegral G c r) E =
          circleIntegral (fun z => f z • (R z * E * R z)) c r := by
        let applyE := ContinuousLinearMap.apply ℂ M E
        have hcomm : applyE (circleIntegral G c r) =
            circleIntegral (fun z => applyE (G z)) c r := by
          unfold circleIntegral
          rw [← applyE.intervalIntegral_comp_comm hGint.out]
          simp_rw [map_smul]
        have happly (φ : M →L[ℂ] M) : applyE φ = φ E := by
          simp [applyE, ContinuousLinearMap.apply_apply]
        have hGE (z : ℂ) : G z E = f z • (R z * E * R z) := by
          simp [G, R, ContinuousLinearMap.mulLeftRight_apply]
        rw [← happly]
        refine hcomm.trans ?_
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun _ _ => ?_
        simp [happly, hGE]
      have hmid : L E = c₀ • circleIntegral (fun z => f z • (R z * E * R z)) c r := by
        dsimp only [L]
        rw [IsSMulApply.smul_apply, happ]
      rw [hblock, ← hmid]

/-- The Sylvester linear operator $X \mapsto AX-XB$. -/
def sylvesterLinearMap {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R A - mulRightLinearMap m R B

/-- The Sylvester operator maps `X` to `A * X - X * B`. -/
theorem sylvesterLinearMap_apply {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterLinearMap A B X = A * X - X * B := by
  unfold sylvesterLinearMap
  rfl

/-- A nonzero map intertwining an endomorphism with a scalar shift of another
exhibits a common eigenvalue on its image and on the shifted domain. -/
theorem exists_sub_mem_spectrum_of_intertwining {K E F : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (A : Module.End K F) (B : Module.End K E) (X : E →ₗ[K] F) {z : K}
    (hX : X ≠ 0) (h : ∀ w, A (X w) = X (B w) + z • X w) :
    ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, z = a - b := by
  let U := X.range
  have hU : U ≠ ⊥ := fun he ↦ hX (LinearMap.range_eq_bot.mp he)
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  have hAU : ∀ v ∈ U, A v ∈ U := by
    rintro _ ⟨w, rfl⟩
    exact ⟨B w + z • w, by rw [map_add, map_smul, h]⟩
  let A' : Module.End K U := A.restrict hAU
  -- Mathlib supplies an eigenvalue on the nonzero invariant image.
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A'
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hvA : A' v = a • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hvA' : A (v : F) = a • (v : F) := congrArg Subtype.val hvA
  have hne : (v : F) ≠ 0 := fun he ↦ hv.2 (Subtype.ext he)
  have ha' : A.HasEigenvector a (v : F) :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hvA', hne⟩
  have ha_mem : a ∈ spectrum K A := Module.End.HasEigenvalue.mem_spectrum
    (Module.End.HasUnifEigenvector.hasUnifEigenvalue ha')
  refine ⟨a, ha_mem, a - z, ?_, by ring⟩
  by_contra hz
  let C : Module.End K E := algebraMap K (Module.End K E) (a - z) - B
  let D : Module.End K U := algebraMap K (Module.End K U) a - A'
  have hC : Function.Surjective C := ((Module.End.isUnit_iff C).mp (spectrum.notMem_iff.mp hz)).2
  have hD : Function.Surjective D := by
    intro p
    obtain ⟨w, hw⟩ := p.property
    obtain ⟨t, ht⟩ := hC w
    refine ⟨⟨X t, LinearMap.mem_range_self X t⟩, Subtype.ext ?_⟩
    have he : a • X t - A (X t) = X (C t) := by
      dsimp only [C, LinearMap.sub_apply, Module.algebraMap_end_apply]
      rw [map_sub, map_smul, h, sub_smul]
      abel
    exact he.trans ((congrArg X ht).trans hw)
  have hj : Function.Injective D := LinearMap.injective_iff_surjective.mpr hD
  have hzero : D v = D 0 := by
    dsimp only [D, LinearMap.sub_apply, Module.algebraMap_end_apply]
    rw [hvA, sub_self, smul_zero, map_zero, sub_zero]
  exact hv.2 (hj hzero)

/-- **Gap 6.6.** The Sylvester spectrum consists of differences of eigenvalues. -/
theorem spectrum_sylvesterLinearMap {K m n : Type*} [Field K] [IsAlgClosed K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) :
    spectrum K (sylvesterLinearMap A B) =
      {z | ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, z = a - b} := by
  ext z
  constructor
  · intro hz
    obtain ⟨X, hX⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
    have hx := Module.End.mem_eigenspace_iff.mp hX.1
    rw [sylvesterLinearMap_apply, sub_eq_iff_eq_add] at hx
    have hne : X.toLin' ≠ 0 := fun h ↦ hX.2
      (Matrix.toLin'.injective (h.trans Matrix.toLin'.map_zero.symm))
    have hintertwine (w : n → K) :
        A.toLin' (X.toLin' w) = X.toLin' (B.toLin' w) + z • X.toLin' w := by
      rw [← Matrix.toLin'_mul_apply, hx, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.toLin'_mul_apply, add_comm]
    simpa only [Set.mem_ofPred_eq, Matrix.spectrum_toLin'] using
      exists_sub_mem_spectrum_of_intertwining A.toLin' B.toLin' X.toLin' hne hintertwine
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [← Matrix.spectrum_toLin'] at ha
    rw [← Matrix.spectrum_transpose B, ← Matrix.spectrum_toLin'] at hb
    obtain ⟨u, hu⟩ := (Module.End.HasEigenvalue.of_mem_spectrum ha).exists_hasEigenvector
    obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hb).exists_hasEigenvector
    have hu' : A *ᵥ u = a • u := Module.End.mem_eigenspace_iff.mp hu.1
    have hv' : v ᵥ* B = b • v := by
      rw [← Matrix.transpose_transpose B, Matrix.vecMul_transpose]
      exact Module.End.mem_eigenspace_iff.mp hv.1
    have hX : Module.End.HasEigenvector (sylvesterLinearMap A B) (a - b)
        (Matrix.vecMulVec u v) := by
      refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [sylvesterLinearMap_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
          hu', hv', Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, sub_smul]
      · simp [hu.2, hv.2]
    exact Module.End.HasEigenvalue.mem_spectrum (Module.End.HasUnifEigenvector.hasUnifEigenvalue hX)

/-- A complex matrix with spectrum in the open left half-plane has exponentially decaying
real-time matrix exponentials. -/
theorem exists_norm_exp_smul_le_of_spectrum_re_neg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t) := by
  -- Transfer Cayley–Hamilton to a Euclidean operator and apply TauCeti's decay theorem.
  let F := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  have hzero : aeval (F A) A.charpoly = 0 := by
    calc
      aeval (F A) A.charpoly = F (aeval A A.charpoly) :=
        (Polynomial.aeval_algHom_apply F.toAlgEquiv.toAlgHom A A.charpoly)
      _ = 0 := by rw [Matrix.aeval_self_charpoly, map_zero]
  have hroot (z : ℂ) (hz : A.charpoly.eval z = 0) : z.re < 0 :=
    hA z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
  obtain ⟨K, α, hK, hα, h⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' (F A) hzero hroot
  have hcont : Continuous F :=
    F.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    .restrictScalars ℚ ℂ _
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  change ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖F (NormedSpace.exp ((t : ℂ) • A))‖ ≤ _
  rw [NormedSpace.map_exp F hcont, map_smul]
  exact h t ht

/-- Rectangular matrix multiplication as a continuous real-bilinear map for the Euclidean
operator norm. -/
private def mulContinuousLinearMap {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix l m ℂ →L[ℝ] Matrix m n ℂ →L[ℝ] Matrix l n ℂ := by
  let M : Matrix l m ℂ →ₗ[ℝ] Matrix m n ℂ →ₗ[ℝ] Matrix l n ℂ := mulLinearMap ℝ
  have hb (A : Matrix l m ℂ) (B : Matrix m n ℂ) : ‖M A B‖ ≤ 1 * ‖A‖ * ‖B‖ := by
    simpa only [M, mulLinearMap_apply_apply, one_mul] using
      Matrix.l2_opNorm_mul (m := l) (n := m) (l := n) A B
  exact M.mkContinuous₂ 1 hb

/-- Applying the Euclidean matrix multiplication map gives the ordinary product. -/
private theorem mulContinuousLinearMap_apply {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    mulContinuousLinearMap A B = A * B := rfl

/-- Product rule for differentiable paths of rectangular matrices. -/
private theorem hasDerivAt_matrix_mul {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : ℝ → Matrix l m ℂ} {g : ℝ → Matrix m n ℂ}
    {f' : Matrix l m ℂ} {g' : Matrix m n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  let L : Matrix l m ℂ →L[ℝ] (Matrix m n ℂ →L[ℝ] Matrix l n ℂ) := mulContinuousLinearMap
  have hLf : HasFDerivAt L L (f t) := ContinuousLinearMap.hasFDerivAt L
  have hL := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := Matrix l m ℂ)
    (E := Matrix m n ℂ →L[ℝ] Matrix l n ℂ) (f := f) (f' := f') (l := L) (l' := L) t hLf hf
  simp_rw [← mulContinuousLinearMap_apply]
  exact hL.clm_apply hg

/-- An exponentially decaying product of matrix exponentials is integrable on the positive
half-line. Its limit at positive infinity is zero. -/
theorem integrableOn_exp_mul_exp_and_tendsto_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin n) ℂ)
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) (hB : ∀ z ∈ spectrum ℂ B, z.re < 0) :
    let E := fun t : ℝ ↦ NormedSpace.exp (t • A) * C * NormedSpace.exp (t • B)
    IntegrableOn E (Set.Ioi 0) ∧ Tendsto E atTop (nhds 0) := by
  let E := fun t : ℝ ↦ NormedSpace.exp (t • A) * C * NormedSpace.exp (t • B)
  obtain ⟨K, α, hK, hα, hA'⟩ := exists_norm_exp_smul_le_of_spectrum_re_neg A hA
  obtain ⟨L, β, hL, hβ, hB'⟩ := exists_norm_exp_smul_le_of_spectrum_re_neg B hB
  let D := K * ‖C‖ * L
  let γ := -α - β
  have hγ : γ < 0 := by dsimp only [γ]; linarith only [hα, hβ]
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖E t‖ ≤ D * Real.exp (γ * t) := calc
    _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖C‖ * ‖NormedSpace.exp (t • B)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (K * Real.exp (-α * t)) * ‖C‖ * (L * Real.exp (-β * t)) := by
      gcongr; exacts [hA' t ht, hB' t ht]
    _ = D * Real.exp (γ * t) := by
      have he : γ * t = -α * t + -β * t := by dsimp only [γ]; ring
      rw [he, Real.exp_add]
      dsimp only [D]
      ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous E := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_matrix_mul
        (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const A t) (hasDerivAt_const t C))
        (hasDerivAt_exp_smul_const B t)).continuousAt
    exact ((integrableOn_exp_mul_Ioi hγ 0).const_mul D).mono'
      hcont.aestronglyMeasurable <| (ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ hbound t (Set.mem_Ioi.mp ht).le
  · have hlim : Tendsto (fun t : ℝ ↦ D * Real.exp (γ * t)) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hγ)).const_mul D
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 0).mono hbound)

/-- Differentiating the two-sided exponential product gives its Sylvester operator. -/
private theorem hasDerivAt_exp_mul_exp {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    let E (s : ℝ) := NormedSpace.exp (s • A) * C * NormedSpace.exp (s • B)
    HasDerivAt E (A * E t + E t * B) t := by
  dsimp only
  have h := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const' A t) (hasDerivAt_const t C))
    (hasDerivAt_exp_smul_const B t)
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using h

/-- The integral of a two-sided exponentially decaying product solves its Sylvester equation. -/
private theorem mul_integral_exp_mul_exp_add_integral_mul_eq_neg {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin n) ℂ)
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) (hB : ∀ z ∈ spectrum ℂ B, z.re < 0) :
    let X := ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (t • A) * C * NormedSpace.exp (t • B)
    A * X + X * B = -C := by
  let E := fun t : ℝ ↦ NormedSpace.exp (t • A) * C * NormedSpace.exp (t • B)
  obtain ⟨hI, hlim⟩ := integrableOn_exp_mul_exp_and_tendsto_zero A B C hA hB
  let L := mulContinuousLinearMap (n := Fin n) A
  let R := (mulContinuousLinearMap (l := Fin m)).flip B
  have hL (X : Matrix (Fin m) (Fin n) ℂ) : L X = A * X :=
    mulContinuousLinearMap_apply A X
  have hR (X : Matrix (Fin m) (Fin n) ℂ) : R X = X * B :=
    mulContinuousLinearMap_apply X B
  have hLI : IntegrableOn (fun t ↦ A * E t) (Set.Ioi 0) := by
    simpa only [IntegrableOn, E, Function.comp_apply, hL] using L.integrable_comp hI
  have hRI : IntegrableOn (fun t ↦ E t * B) (Set.Ioi 0) := by
    simpa only [IntegrableOn, E, Function.comp_apply, hR] using R.integrable_comp hI
  have hder : (∫ t in Set.Ioi (0 : ℝ), A * E t + E t * B) = 0 - E 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_exp_mul_exp A B C t)
      (hLI.add hRI) hlim
  have hleft := L.integral_comp_comm hI
  have hright := R.integral_comp_comm hI
  calc
    A * (∫ t in Set.Ioi (0 : ℝ), E t) + (∫ t in Set.Ioi (0 : ℝ), E t) * B =
        (∫ t in Set.Ioi (0 : ℝ), A * E t) + ∫ t in Set.Ioi (0 : ℝ), E t * B := by
      simpa only [hL, hR] using congrArg₂ (· + ·) hleft.symm hright.symm
    _ = ∫ t in Set.Ioi (0 : ℝ), A * E t + E t * B := (integral_add hLI hRI).symm
    _ = -C := by rw [hder]; simp [E]

/-- Disjoint spectra make the Sylvester map injective. -/
private theorem sylvesterLinearMap_injective_of_disjoint {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (h : Disjoint (spectrum ℂ A) (spectrum ℂ B)) :
    Function.Injective (sylvesterLinearMap A B) := by
  intro X Y hxy
  by_contra hne
  have he : Module.End.HasEigenvector (sylvesterLinearMap A B) 0 (X - Y) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr hne⟩
    rw [map_sub, hxy, sub_self, zero_smul]
  have hmem := (Module.End.HasUnifEigenvector.hasUnifEigenvalue he).mem_spectrum
  rw [spectrum_sylvesterLinearMap] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have hEq : a = b := sub_eq_zero.mp hab.symm
  exact Set.disjoint_left.mp h ha (hEq.symm ▸ hb)

/-- **Gap 6.6.** The half-line integral solves the Sylvester equation for operators
with spectra in opposite open half-planes. -/
theorem sylvester_integral_spec {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin m) (Fin n) ℂ)
    (hA : ∀ z ∈ spectrum ℂ A, 0 < z.re) (hB : ∀ z ∈ spectrum ℂ B, z.re < 0) :
    let X := ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-(t : ℂ) • A) * C *
      NormedSpace.exp ((t : ℂ) • B)
    A * X - X * B = C ∧ ∀ Y, A * Y - Y * B = C → Y = X := by
  let X := ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-(t : ℂ) • A) * C *
    NormedSpace.exp ((t : ℂ) • B)
  have hA' (z : ℂ) (hz : z ∈ spectrum ℂ (-A)) : z.re < 0 := by
    rw [← spectrum.neg_eq, Set.mem_neg] at hz
    have hp := hA _ hz
    rwa [Complex.neg_re, neg_pos] at hp
  have he := mul_integral_exp_mul_exp_add_integral_mul_eq_neg (-A) B C hA' hB
  have harg (t : ℝ) : t • (-A) = -(t : ℂ) • A := by
    change (t : ℂ) • (-A) = -(t : ℂ) • A
    rw [smul_neg, neg_smul]
  have harg' (t : ℝ) : t • B = (t : ℂ) • B := RCLike.real_smul_eq_coe_smul _ _
  dsimp only at he
  simp_rw [harg, harg', Matrix.neg_mul] at he
  have he' : -(A * X) + X * B = -C := he
  have hX : A * X - X * B = C := by
    rw [← neg_inj, neg_sub, sub_eq_add_neg, add_comm]
    exact he'
  have hdisj : Disjoint (spectrum ℂ A) (spectrum ℂ B) := Set.disjoint_left.mpr
    fun z ha hb ↦ not_lt_of_ge (hA z ha).le (hB z hb)
  refine ⟨hX, fun Y hY ↦ sylvesterLinearMap_injective_of_disjoint A B hdisj ?_⟩
  rw [sylvesterLinearMap_apply, sylvesterLinearMap_apply, hX, hY]

/-- A stable matrix has a stable conjugate transpose. -/
private theorem spectrum_conjTranspose_re_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    ∀ z ∈ spectrum ℂ Aᴴ, z.re < 0 := by
  intro z hz
  have hs : star z ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hz ⊢
    intro h
    apply hz
    have hstar (w : ℂ) :
        star (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w) = algebraMap ℂ _ (star w) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    simpa only [star_sub, hstar, star_star, Matrix.star_eq_conjTranspose] using h.star
  simpa only [Complex.star_def, Complex.conj_re] using hA _ hs

/-- Real-time exponentiation commutes with conjugate transposition. -/
private theorem exp_real_smul_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • Aᴴ) = (NormedSpace.exp (t • A))ᴴ := by
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, NormedSpace.star_exp,
    star_smul, star_trivial t]

open scoped ComplexOrder MatrixOrder in
/-- Integration preserves positivity of a matrix-valued function on the half-line. -/
theorem posSemidef_integral_Ioi {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ t > 0, (F t).PosSemidef) : (∫ t in Set.Ioi (0 : ℝ), F t).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact integral_nonneg_of_ae <| (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
    Matrix.nonneg_iff_posSemidef.mpr (hF t ht)

open scoped ComplexOrder in
/-- The integral of a pointwise positive definite matrix on the positive half-line is
positive definite, provided its entries are integrable. -/
theorem posDef_integral_Ioi {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ t > 0, (F t).PosDef) (hI : IntegrableOn F (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), F t).PosDef := by
  have hPSD := posSemidef_integral_Ioi (fun t ht ↦ (hF t ht).posSemidef)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun x hx ↦ ?_⟩
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (star x ⬝ᵥ (M *ᵥ x)).re
      map_add' := by intro A B; simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := by
        intro t A
        simp only [Matrix.smul_mulVec, dotProduct_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ), RingHom.id_apply, smul_eq_mul]
        change ((t : ℂ) * (star x ⬝ᵥ (A *ᵥ x))).re = _
        simp [Complex.mul_re] }
  let Q := L.toContinuousLinearMap
  have hpos (t : ℝ) (ht : 0 < t) : 0 < Q (F t) :=
    (Complex.lt_def.mp ((hF t ht).dotProduct_mulVec_pos hx)).1
  have hI' : IntegrableOn (fun t ↦ Q (F t)) (Set.Ioi 0) := Q.integrable_comp hI
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun t ↦ Q (F t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hpos t ht).le
  have hsupport : Function.support (fun t ↦ Q (F t)) ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 :=
    Set.inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
  have hp : 0 < ∫ t in Set.Ioi (0 : ℝ), Q (F t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hI', hsupport, Real.volume_Ioi]
    simp
  have hval := Q.integral_comp_comm hI
  rw [hval] at hp
  refine Complex.lt_def.mpr ⟨hp, ?_⟩
  exact (Complex.le_def.mp (hPSD.dotProduct_mulVec_nonneg x)).2

open scoped ComplexOrder in
/-- **Gap 6.7.** A stable matrix admits a unique Lyapunov solution given by the
half-line Gramian integral. Positive semidefiniteness and definiteness are preserved. -/
theorem lyapunov_integral_spec {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    let X := ∫ t in Set.Ioi (0 : ℝ),
      NormedSpace.exp ((t : ℂ) • A) * C * NormedSpace.exp ((t : ℂ) • Aᴴ)
    A * X + X * Aᴴ + C = 0 ∧ (∀ Y, A * Y + Y * Aᴴ + C = 0 → Y = X) ∧
      (C.PosSemidef → X.PosSemidef) ∧ (C.PosDef → X.PosDef) := by
  let E (t : ℝ) := NormedSpace.exp (t • A)
  let F (t : ℝ) := E t * C * (E t)ᴴ
  let X := ∫ t in Set.Ioi (0 : ℝ), F t
  have hA' := spectrum_conjTranspose_re_neg hA
  have he := mul_integral_exp_mul_exp_add_integral_mul_eq_neg A Aᴴ C hA hA'
  have hF (t : ℝ) :
      NormedSpace.exp (t • A) * C * NormedSpace.exp (t • Aᴴ) = F t := by
    rw [exp_real_smul_conjTranspose]
  have heq : A * X + X * Aᴴ + C = 0 := by
    dsimp only at he
    simp only [hF] at he
    change A * X + X * Aᴴ = -C at he
    rw [he, neg_add_cancel]
  have hdisj : Disjoint (spectrum ℂ A) (spectrum ℂ (-Aᴴ)) := by
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    rw [← spectrum.neg_eq, Set.mem_neg] at hz'
    have h := hA' (-z) hz'
    rw [Complex.neg_re, neg_lt_zero] at h
    exact (not_lt_of_ge h.le) (hA z hz)
  have hI : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    simpa only [hF] using (integrableOn_exp_mul_exp_and_tendsto_zero A Aᴴ C hA hA').1
  have hneg : ∀ Y, A * Y + Y * Aᴴ + C = 0 → Y = X := by
    intro Y hY
    apply sylvesterLinearMap_injective_of_disjoint A (-Aᴴ) hdisj
    simpa only [sylvesterLinearMap_apply, Matrix.mul_neg, sub_neg_eq_add] using
      add_right_cancel (hY.trans heq.symm)
  have hFC (t : ℝ) : NormedSpace.exp ((t : ℂ) • A) * C *
      NormedSpace.exp ((t : ℂ) • Aᴴ) = F t := hF t
  dsimp only
  simp_rw [hFC]
  change A * X + X * Aᴴ + C = 0 ∧ _ ∧ (C.PosSemidef → X.PosSemidef) ∧
    (C.PosDef → X.PosDef)
  refine ⟨heq, hneg, fun h ↦ posSemidef_integral_Ioi (fun t _ ↦
    h.mul_mul_conjTranspose_same (E t)), fun h ↦ posDef_integral_Ioi (fun t _ ↦ ?_) hI⟩
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  exact h.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr (NormedSpace.isUnit_exp (t • A)))

end NASC
