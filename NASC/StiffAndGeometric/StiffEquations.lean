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
# Time stepping for stiff equations

Algebraic stability, regular matrix pencils and exponential Euler approximation.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix Asymptotics Polynomial Complex Metric
open scoped Matrix Topology Interval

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

end NASC
