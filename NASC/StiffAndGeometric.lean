module

public import NASC.InitialValueProblems
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial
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
