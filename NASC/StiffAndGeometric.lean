module

public import NASC.InitialValueProblems
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import NASC.Support.LinearAlgebra

/-!
# Stiff problems and geometric integration

Runge--Kutta and multistep stability, regular differential-algebraic pencils, exponential
Euler, quadratic invariants, modified equations and splitting. See section 15. The
B-stability proof uses Mathlib's square root of a positive semidefinite matrix.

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

open Set Filter Matrix Asymptotics Polynomial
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

/-- **Gap 15.5.** The second Dahlquist barrier for an A-stable linear
multistep method with a nonzero leading coefficient. (For `k = 0` the order conditions
contradict `a 0 ≠ 0`.) -/
theorem multistep_order_le_two_of_isMultistepAStable {k p : ℕ}
    (a b : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0) (hstab : IsMultistepAStable a b)
    (hp : MultistepHasOrder a b p) : p ≤ 2 := by
  sorry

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
  sorry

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
  sorry

end NASC
