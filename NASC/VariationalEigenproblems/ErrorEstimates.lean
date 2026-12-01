/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Order.Fin.Basic

import NASC.Support.LinearAlgebra

/-!
# Variational eigenproblems and a posteriori estimates

Min--max eigenvalues, compact spectral approximation, residual estimators, equilibrated
fluxes, adaptive contraction, and the obstacle comparison estimate. The Prager--Synge
proof uses TauCeti's identity between the Poisson energy form and the gradient inner product
(`TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner`).

## Main results

* `NASC.exists_variationalEigenvalue_minmax`: the min--max characterization of eigenvalues.
* `NASC.exists_eigenvector_of_isCompactOperator_of_tendsto`: nonzero limits of eigenvalues of
  norm-convergent approximations are eigenvalues of a compact limit.
* `NASC.rayleigh_error_eq_quadratic`: the Rayleigh quotient error is quadratic.
* `NASC.norm_error_le_of_weighted_residuals`: reliability of residual estimators.
* `NASC.norm_sub_sq_add_norm_add_sq_eq_of_equilibrated`: the Prager--Synge identity.
* `NASC.exists_adaptive_error_contraction`: contraction of adaptive finite element methods.
* `NASC.falk_obstacle_error_le`: Falk's estimate for obstacle problems.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set Filter TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

/-- A nonzero compact symmetric operator with nonnegative quadratic form has a unit
eigenvector for the eigenvalue equal to its operator norm. -/
theorem exists_unit_eigenvector_opNorm_of_isCompactOperator_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hcomp : IsCompactOperator T) (hsym : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hT : T ≠ 0) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = ‖T‖ • v := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hT
  have _ : Nontrivial H := nontrivial_of_ne (T x) 0 hx
  have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hnorm_or_neg : ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
    simp_rw [spectrum, Set.mem_compl_iff]
    by_contra! h
    obtain ⟨d, hd, hle⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet h.1 h.2
    have hsup := ciSup_le hle
    have heq := ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hsym
    linarith
  have hnn_re : ∀ x, 0 ≤ RCLike.re ⟪x, T x⟫_ℝ := fun x ↦ by
    simpa [RCLike.re_to_real] using hnn x
  have hnorm_mem : ‖T‖ ∈ spectrum ℝ T := hnorm_or_neg.resolve_right fun hneg ↦ by
    have hneg_eigen : Module.End.HasEigenvalue (T : H →ₗ[ℝ] H) (-‖T‖) :=
      (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hcomp
        (neg_ne_zero.mpr hnorm_pos.ne')).mpr hneg
    have hnonneg : 0 ≤ -‖T‖ := eigenvalue_nonneg_of_nonneg hneg_eigen hnn_re
    linarith
  have hnorm_eigen : Module.End.HasEigenvalue (T : H →ₗ[ℝ] H) ‖T‖ :=
    (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hcomp hnorm_pos.ne').mpr hnorm_mem
  obtain ⟨w, hw⟩ := hnorm_eigen.exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hw0)]
  · have hTw : T w = ‖T‖ • w := by simpa using hw.apply_eq_smul
    rw [map_smul, hTw, smul_comm]

/-- The operator obtained by removing the rank-one components `mu i • rankOne (e i) (e i)`. -/
def eigenDeflation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (T : H →L[ℝ] H) (e : Fin n → H) (mu : Fin n → ℝ) : H →L[ℝ] H :=
  T - ∑ i, mu i • rankOne ℝ (e i) (e i)

/-- The comparison constant for an eigenfamily: the operator norm before any eigenvalue is
removed, and the last eigenvalue afterwards. -/
def eigenfamilyBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (T : H →L[ℝ] H) (mu : Fin n → ℝ) : ℝ :=
  if h : n = 0 then ‖T‖ else mu ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

theorem eigenfamilyBound_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (mu : Fin 0 → ℝ) : eigenfamilyBound T mu = ‖T‖ := by
  simp [eigenfamilyBound]

theorem eigenfamilyBound_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (T : H →L[ℝ] H) (mu : Fin (n + 1) → ℝ) :
    eigenfamilyBound T mu = mu ⟨n, n.lt_succ_self⟩ := by
  have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [eigenfamilyBound, hn, dite_false]
  exact congrArg mu (Fin.ext (Nat.succ_sub_one n))

/-- A rank-one operator on a real Hilbert space is compact. -/
theorem isCompactOperator_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : IsCompactOperator (rankOne ℝ x y) := by
  rw [rankOne_def']
  simpa only [ContinuousLinearMap.coe_comp] using
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ y)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ x)

/-- Removing finitely many rank-one components preserves compactness. -/
theorem isCompactOperator_eigenDeflation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {T : H →L[ℝ] H} (hT : IsCompactOperator T)
    (e : Fin n → H) (mu : Fin n → ℝ) : IsCompactOperator (eigenDeflation T e mu) := by
  have hcoe : (eigenDeflation T e mu : H → H) =
      (T : H → H) - ∑ i, mu i • (rankOne ℝ (e i) (e i) : H → H) := by
    ext x
    simp [eigenDeflation, sub_apply, sum_apply, smul_apply]
  rw [hcoe]
  refine hT.sub ?_
  refine Finset.sum_induction (fun i ↦ mu i • (rankOne ℝ (e i) (e i) : H → H))
    IsCompactOperator (fun g₁ g₂ hg₁ hg₂ ↦ hg₁.add hg₂) isCompactOperator_zero ?_
  intro i _
  exact (isCompactOperator_rankOne (e i) (e i)).smul (mu i)

/-- Rank-one removal preserves symmetry. -/
theorem isSymmetric_eigenDeflation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {T : H →L[ℝ] H} (hsym : (T : H →ₗ[ℝ] H).IsSymmetric) (e : Fin n → H)
    (mu : Fin n → ℝ) : ((eigenDeflation T e mu) : H →ₗ[ℝ] H).IsSymmetric := by
  intro x y
  have hrank (i : Fin n) :
      ⟪(mu i • rankOne ℝ (e i) (e i)) x, y⟫_ℝ =
        ⟪x, (mu i • rankOne ℝ (e i) (e i)) y⟫_ℝ := by
    simp only [smul_apply, rankOne_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (e i) x, mul_comm]
  calc
    ⟪eigenDeflation T e mu x, y⟫_ℝ
        = ⟪T x - (∑ i, mu i • rankOne ℝ (e i) (e i)) x, y⟫_ℝ := by
      rw [eigenDeflation, sub_apply]
    _ = ⟪T x, y⟫_ℝ - ∑ i, ⟪(mu i • rankOne ℝ (e i) (e i)) x, y⟫_ℝ := by
      rw [inner_sub_left, sum_apply, sum_inner]
    _ = ⟪x, T y⟫_ℝ - ∑ i, ⟪x, (mu i • rankOne ℝ (e i) (e i)) y⟫_ℝ := by
      rw [LinearMap.IsSymmetric.apply_clm hsym x y]
      exact congrArg (⟪x, T y⟫_ℝ - ·) (Finset.sum_congr rfl fun i _ ↦ hrank i)
    _ = ⟪x, T y - (∑ i, mu i • rankOne ℝ (e i) (e i)) y⟫_ℝ := by
      rw [inner_sub_right, sum_apply, inner_sum]
    _ = ⟪x, eigenDeflation T e mu y⟫_ℝ := by rw [eigenDeflation, sub_apply]

theorem eigenDeflation_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (T : H →L[ℝ] H) (e : Fin n → H) (mu : Fin n → ℝ) (x : H) :
    eigenDeflation T e mu x = T x - ∑ i, (mu i * ⟪e i, x⟫_ℝ) • e i := by
  simp only [eigenDeflation, sub_apply, sum_apply, smul_apply, rankOne_apply, smul_smul]

/-- A vector orthogonal to every `e i` is fixed by the deflation. -/
theorem eigenDeflation_apply_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (T : H →L[ℝ] H) (e : Fin n → H) (mu : Fin n → ℝ) {x : H}
    (hx : ∀ i, ⟪e i, x⟫_ℝ = 0) : eigenDeflation T e mu x = T x := by
  rw [eigenDeflation_apply]
  refine sub_eq_self.mpr ?_
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i]

/-- On an orthonormal eigenfamily, deflation kills every selected eigenvector. -/
theorem eigenDeflation_apply_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {T : H →L[ℝ] H} {e : Fin n → H} {mu : Fin n → ℝ}
    (he : Orthonormal ℝ e) (hTe : ∀ i, T (e i) = mu i • e i) (j : Fin n) :
    eigenDeflation T e mu (e j) = 0 := by
  rw [eigenDeflation_apply, hTe j]
  have hsum : ∑ i, (mu i * ⟪e i, e j⟫_ℝ) • e i = mu j • e j := by
    classical
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, he.norm_eq_one j, one_pow, mul_one]
    · intro i _ hij
      rw [he.inner_eq_zero hij, mul_zero, zero_smul]
    · simp
  rw [hsum, sub_self]

/-- The quadratic form of a deflation along an orthonormal eigenfamily is the quadratic form
of `T` on the component orthogonal to that family. -/
theorem inner_eigenDeflation_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {T : H →L[ℝ] H} {e : Fin n → H} {mu : Fin n → ℝ}
    (hsym : (T : H →ₗ[ℝ] H).IsSymmetric) (he : Orthonormal ℝ e)
    (hTe : ∀ i, T (e i) = mu i • e i) (x : H) :
    ⟪x, eigenDeflation T e mu x⟫_ℝ =
      ⟪x - ∑ i, ⟪e i, x⟫_ℝ • e i, T (x - ∑ i, ⟪e i, x⟫_ℝ • e i)⟫_ℝ := by
  set c : Fin n → ℝ := fun i ↦ ⟪e i, x⟫_ℝ
  set z : H := x - ∑ i, c i • e i
  have hTz : T z = T x - ∑ i, (c i * mu i) • e i := by
    simp only [z, map_sub, map_sum, map_smul, hTe, smul_smul, mul_comm]
  have hT' : eigenDeflation T e mu x = T z := by
    rw [eigenDeflation_apply, hTz]
    refine congrArg (T x - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [c, mul_comm]
  have horth (i : Fin n) : ⟪z, e i⟫_ℝ = 0 := by
    classical
    simp only [z, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single i]
    · simp only [c]
      rw [real_inner_comm x (e i), real_inner_self_eq_norm_sq, he.norm_eq_one i, one_pow]
      ring
    · intro j _ hij
      rw [he.inner_eq_zero hij, mul_zero]
    · simp
  have hcross : ⟪z, T x⟫_ℝ = ⟪z, T z⟫_ℝ := by
    rw [hTz]
    have hsum0 : ⟪z, ∑ i, (c i * mu i) • e i⟫_ℝ = 0 := by
      simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [horth i, mul_zero]
    rw [inner_sub_right, hsum0, sub_zero]
  calc
    ⟪x, eigenDeflation T e mu x⟫_ℝ = ⟪x, T z⟫_ℝ := by rw [hT']
    _ = ⟪T z, x⟫_ℝ := real_inner_comm _ _
    _ = ⟪z, T x⟫_ℝ := hsym z x
    _ = ⟪z, T z⟫_ℝ := hcross

/-- Appending a unit vector orthogonal to an orthonormal family keeps the family orthonormal. -/
theorem Orthonormal.snoc_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {e : Fin n → H} (he : Orthonormal ℝ e) {f : H}
    (hf : ‖f‖ = 1) (horth : ∀ i, ⟪e i, f⟫_ℝ = 0) : Orthonormal ℝ (Fin.snoc e f) := by
  rw [orthonormal_iff_ite]
  intro a b
  obtain ⟨i, rfl⟩ | rfl := a.eq_castSucc_or_eq_last
  · obtain ⟨j, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      simpa [Fin.castSucc_inj] using orthonormal_iff_ite.mp he i j
    · rw [Fin.snoc_castSucc, Fin.snoc_last, ite_eq_right (Fin.castSucc_ne_last i), horth i]
  · obtain ⟨j, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
    · rw [Fin.snoc_last, Fin.snoc_castSucc, ite_eq_right (Fin.castSucc_ne_last j).symm,
        real_inner_comm (e j) f, horth j]
    · rw [Fin.snoc_last, ite_eq_left rfl, real_inner_self_eq_norm_sq, hf, one_pow]

/-- Appending a value no larger than every previous value preserves antitonicity on `Fin`. -/
theorem Antitone.snoc_le {n : ℕ} {mu : Fin n → ℝ} {ν : ℝ} (hmu : Antitone mu)
    (hν : ∀ i, ν ≤ mu i) : Antitone (Fin.snoc mu ν) := by
  intro a b hab
  obtain ⟨i, rfl⟩ | rfl := a.eq_castSucc_or_eq_last
  · obtain ⟨j, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
    · simpa only [Fin.snoc_castSucc] using hmu (Fin.castSucc_le_castSucc_iff.mp hab)
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hν i
  · obtain ⟨j, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
    · exact absurd hab (not_le_of_gt j.castSucc_lt_last)
    · simp [Fin.snoc_last]

/-- A `k`-dimensional subspace still meets the orthogonal of `n < k` pivot vectors, so the
deflated solution operator does not vanish. -/
theorem eigenDeflation_ne_zero_of_finrank_lt {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J) (A : V →L[ℝ] StrongDual ℝ V)
    (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ) {n : ℕ} (e : Fin n → H)
    (mu : Fin n → ℝ) (hX : ∃ X : Submodule ℝ V, n < Module.finrank ℝ X) :
    eigenDeflation (J.comp S) e mu ≠ 0 := by
  obtain ⟨X, hX⟩ := hX
  have _ : Module.Finite ℝ X := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hX)
  let φ : X →ₗ[ℝ] Fin n → ℝ := LinearMap.pi fun i ↦
    ((innerSL ℝ (e i)).toLinearMap).comp ((J : V →ₗ[ℝ] H).comp X.subtype)
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hX
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have horth : ∀ i, ⟪e i, J v.1⟫_ℝ = 0 := fun i ↦ by
    have hi := congrFun (LinearMap.mem_ker.mp hv) i
    simpa [φ, LinearMap.pi_apply, LinearMap.comp_apply, innerSL_apply_apply,
      Submodule.subtype_apply] using hi
  have hJv : J v.1 ≠ 0 := fun h ↦ hv0 (Subtype.ext (hJ (h.trans (map_zero J).symm)))
  intro hzero
  have hT : (J.comp S) (J v.1) = 0 := by
    rw [← eigenDeflation_apply_of_inner_eq_zero (J.comp S) e mu horth, hzero, zero_apply]
  have hkerT : J v.1 ∈ LinearMap.ker ((J.comp S) : H →ₗ[ℝ] H) := by
    simpa [LinearMap.mem_ker] using hT
  have horthT : J v.1 ∈ (LinearMap.ker ((J.comp S) : H →ₗ[ℝ] H))ᗮ := by
    intro y hy
    have hSy : S y = 0 := hJ <| by
      rw [map_zero]
      simpa [LinearMap.mem_ker, ContinuousLinearMap.comp_apply] using hy
    have hAy : ⟪y, J v.1⟫_ℝ = A (S y) v.1 := (hsol y v.1).symm
    rw [hSy, map_zero, zero_apply] at hAy
    simpa [real_inner_comm] using hAy
  exact hJv <| by
    simpa using (Submodule.inf_orthogonal_eq_bot
      (LinearMap.ker ((J.comp S) : H →ₗ[ℝ] H))).le ⟨hkerT, horthT⟩

/-- Cauchy--Schwarz for the energy form: a pivot vector whose solution-operator Rayleigh
quotient is at most `μ` has energy at least `μ⁻¹` times its squared pivot norm. -/
theorem inv_mul_norm_sq_le_apply_self_of_inner_le {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (hA : ∀ u v, A u v = A v u) {α : ℝ} (hα : 0 < α)
    (hpos : ∀ u, α * ‖u‖ ^ 2 ≤ A u u) (S : H →L[ℝ] V)
    (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ) {μ : ℝ} (hμ : 0 < μ) {v : V}
    (hv : ⟪J v, (J.comp S) (J v)⟫_ℝ ≤ μ * ‖J v‖ ^ 2) : μ⁻¹ * ‖J v‖ ^ 2 ≤ A v v := by
  have hnn : ∀ u, 0 ≤ A.toBilinForm u u := fun u ↦ by
    simpa [ContinuousLinearMap.toBilinForm_apply] using
      (mul_nonneg hα.le (sq_nonneg _)).trans (hpos u)
  have hsymm : LinearMap.IsSymm A.toBilinForm := ⟨fun x y ↦ by
    simpa [ContinuousLinearMap.toBilinForm_apply, RingHom.id_apply] using hA x y⟩
  set w := S (J v)
  have hcs := LinearMap.BilinForm.apply_sq_le_of_symm A.toBilinForm hnn hsymm w v
  simp only [ContinuousLinearMap.toBilinForm_apply] at hcs
  have hAwv : A w v = ‖J v‖ ^ 2 := by
    simp only [w]
    rw [hsol, real_inner_self_eq_norm_sq]
  have hAww : A w w = ⟪J v, (J.comp S) (J v)⟫_ℝ := by
    simp only [w]
    rw [hsol, ContinuousLinearMap.comp_apply]
  rw [hAwv, hAww] at hcs
  by_cases hzero : J v = 0
  · simpa [hzero] using (mul_nonneg hα.le (sq_nonneg _)).trans (hpos v)
  · have hsq : 0 < ‖J v‖ ^ 2 := by positivity
    have hAv : 0 ≤ A v v := (mul_nonneg hα.le (sq_nonneg _)).trans (hpos v)
    have hle : ‖J v‖ ^ 2 * ‖J v‖ ^ 2 ≤ ‖J v‖ ^ 2 * (μ * A v v) := by
      calc
        ‖J v‖ ^ 2 * ‖J v‖ ^ 2 = (‖J v‖ ^ 2) ^ 2 := by ring
        _ ≤ ⟪J v, (J.comp S) (J v)⟫_ℝ * A v v := hcs
        _ ≤ (μ * ‖J v‖ ^ 2) * A v v := mul_le_mul_of_nonneg_right hv hAv
        _ = ‖J v‖ ^ 2 * (μ * A v v) := by ring
    have hstep : ‖J v‖ ^ 2 ≤ μ * A v v := (mul_le_mul_iff_right₀ hsq).mp hle
    calc
      μ⁻¹ * ‖J v‖ ^ 2 ≤ μ⁻¹ * (μ * A v v) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hμ.le)
      _ = A v v := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]

/-- On a finite-dimensional subspace the Rayleigh quotient is bounded: `J` is injective, hence
bounded below, and `A` is continuous. -/
theorem bddAbove_rayleighQuotient_of_finrank {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H] (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (A : V →L[ℝ] StrongDual ℝ V) {k : ℕ} (hk : 0 < k)
    {X : Submodule ℝ V} (hX : Module.finrank ℝ X = k) :
    BddAbove {r : ℝ | ∃ u : X, u ≠ 0 ∧ r = A u.1 u.1 / ‖J u.1‖ ^ 2} := by
  have _ : Module.Finite ℝ X := Module.finite_of_finrank_pos (hX ▸ hk)
  let f : X →ₗ[ℝ] H := (J : V →ₗ[ℝ] H).comp X.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    ext
    exact hJ (by simpa [f, LinearMap.comp_apply, Submodule.subtype_apply] using huv)
  obtain ⟨K, -, hanti⟩ := f.exists_antilipschitzWith hf
  refine ⟨‖A‖ * (K : ℝ) ^ 2, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have hJu : 0 < ‖J u.1‖ :=
    norm_pos_iff.mpr fun h ↦ hu (Subtype.ext (hJ (h.trans (map_zero J).symm)))
  have hnorm : ‖u.1‖ ≤ (K : ℝ) * ‖J u.1‖ := by
    simpa [f, LinearMap.comp_apply, Submodule.subtype_apply] using
      ZeroHomClass.bound_of_antilipschitz f hanti u
  have hsq : ‖u.1‖ ^ 2 ≤ ((K : ℝ) * ‖J u.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [div_le_iff₀ (pow_pos hJu 2)]
  calc
    A u.1 u.1 ≤ ‖A u.1 u.1‖ := le_abs_self _
    _ ≤ ‖A u.1‖ * ‖u.1‖ := (A u.1).le_opNorm _
    _ ≤ ‖A‖ * ‖u.1‖ * ‖u.1‖ := by
      gcongr
      exact A.le_opNorm u.1
    _ = ‖A‖ * ‖u.1‖ ^ 2 := by ring
    _ ≤ ‖A‖ * ((K : ℝ) * ‖J u.1‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖A‖ * (K : ℝ) ^ 2 * ‖J u.1‖ ^ 2 := by ring

/-- Deflation by an orthonormal eigenfamily still has a positive unit eigenvalue no larger than
the previous comparison constant, with eigenvector orthogonal to that family. -/
theorem exists_unit_eigenvector_eigenDeflation {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    (hcomp : IsCompactOperator (J.comp S)) (hnn : ∀ x, 0 ≤ ⟪x, (J.comp S) x⟫_ℝ)
    (hsym : ((J.comp S) : H →ₗ[ℝ] H).IsSymmetric) {n : ℕ} (e : Fin n → H) (mu : Fin n → ℝ)
    (he : Orthonormal ℝ e) (hTe : ∀ i, (J.comp S) (e i) = mu i • e i)
    (hinv : ∀ x, (∀ i, i.val + 1 < n → ⟪e i, x⟫_ℝ = 0) →
      ⟪x, (J.comp S) x⟫_ℝ ≤ eigenfamilyBound (J.comp S) mu * ‖x‖ ^ 2)
    (hn : ∃ X : Submodule ℝ V, n + 1 ≤ Module.finrank ℝ X) :
    ∃ f : H, ‖f‖ = 1 ∧ (∀ i, ⟪e i, f⟫_ℝ = 0) ∧
      (J.comp S) f = ‖eigenDeflation (J.comp S) e mu‖ • f ∧
      0 < ‖eigenDeflation (J.comp S) e mu‖ ∧
      ‖eigenDeflation (J.comp S) e mu‖ ≤ eigenfamilyBound (J.comp S) mu := by
  set T := J.comp S
  set T' := eigenDeflation T e mu
  have hT'ne : T' ≠ 0 := eigenDeflation_ne_zero_of_finrank_lt J hJ A S hsol e mu <| by
    obtain ⟨X, hX⟩ := hn
    exact ⟨X, Nat.lt_of_succ_le hX⟩
  have hcomp' : IsCompactOperator T' := isCompactOperator_eigenDeflation hcomp e mu
  have hsym' : (T' : H →ₗ[ℝ] H).IsSymmetric := isSymmetric_eigenDeflation hsym e mu
  have hnn' : ∀ x, 0 ≤ ⟪x, T' x⟫_ℝ := fun x ↦ by
    rw [inner_eigenDeflation_self hsym he hTe]; exact hnn _
  obtain ⟨f, hf, hTf'⟩ :=
    exists_unit_eigenvector_opNorm_of_isCompactOperator_nonneg hcomp' hsym' hnn' hT'ne
  have horth (i) : ⟪e i, f⟫_ℝ = 0 := by
    have hzero : T' (e i) = 0 := eigenDeflation_apply_eigenvector he hTe i
    have hmul : ‖T'‖ * ⟪f, e i⟫_ℝ = 0 := by
      calc
        ‖T'‖ * ⟪f, e i⟫_ℝ = ⟪‖T'‖ • f, e i⟫_ℝ := by rw [← real_inner_smul_left]
        _ = ⟪T' f, e i⟫_ℝ := by rw [hTf']
        _ = ⟪f, T' (e i)⟫_ℝ := hsym' f (e i)
        _ = 0 := by simp [hzero]
    rw [← real_inner_comm (e i) f]
    exact (mul_eq_zero.mp hmul).resolve_left (norm_ne_zero_iff.mpr hT'ne)
  have hTf : T f = ‖T'‖ • f := by
    rw [← eigenDeflation_apply_of_inner_eq_zero T e mu horth, hTf']
  have hle : ‖T'‖ ≤ eigenfamilyBound T mu := by
    have hself : ⟪f, T f⟫_ℝ = ‖T'‖ := by
      rw [hTf, inner_smul_right, real_inner_self_eq_norm_sq, hf, one_pow, mul_one]
    simpa only [hself, hf, one_pow, mul_one] using hinv f fun i _ ↦ horth i
  exact ⟨f, hf, horth, hTf, norm_pos_iff.mpr hT'ne, hle⟩

/-- One more eigenpair of the solution operator, orthogonal to a given orthonormal eigenfamily,
with operator norm no larger than the previous comparison constant. -/
theorem exists_variationalEigenfamily_succ {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    (hcomp : IsCompactOperator (J.comp S)) (hnn : ∀ x, 0 ≤ ⟪x, (J.comp S) x⟫_ℝ)
    (hsym : ((J.comp S) : H →ₗ[ℝ] H).IsSymmetric) {n : ℕ} (e : Fin n → H) (mu : Fin n → ℝ)
    (he : Orthonormal ℝ e) (hmu : ∀ i, 0 < mu i) (hanti : Antitone mu)
    (hTe : ∀ i, (J.comp S) (e i) = mu i • e i)
    (hinv : ∀ x, (∀ i, i.val + 1 < n → ⟪e i, x⟫_ℝ = 0) →
      ⟪x, (J.comp S) x⟫_ℝ ≤ eigenfamilyBound (J.comp S) mu * ‖x‖ ^ 2)
    (hn : ∃ X : Submodule ℝ V, n + 1 ≤ Module.finrank ℝ X) :
    ∃ e' : Fin (n + 1) → H, ∃ mu' : Fin (n + 1) → ℝ, Orthonormal ℝ e' ∧ (∀ i, 0 < mu' i) ∧
      Antitone mu' ∧ (∀ i, (J.comp S) (e' i) = mu' i • e' i) ∧
      ∀ x, (∀ i, i.val + 1 < n + 1 → ⟪e' i, x⟫_ℝ = 0) →
        ⟪x, (J.comp S) x⟫_ℝ ≤ eigenfamilyBound (J.comp S) mu' * ‖x‖ ^ 2 := by
  obtain ⟨f, hf, horth, hTf, hT'pos, hle⟩ := exists_unit_eigenvector_eigenDeflation J hJ A S
    hsol hcomp hnn hsym e mu he hTe hinv hn
  set T := J.comp S
  set T' := eigenDeflation T e mu
  set e' : Fin (n + 1) → H := Fin.snoc (α := fun _ ↦ H) e f
  set mu' : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) mu ‖T'‖
  refine ⟨e', mu', Orthonormal.snoc_of_inner_eq_zero he hf horth, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa [mu', Fin.snoc_castSucc] using hmu j
    · simpa [mu', T', Fin.snoc_last] using hT'pos
  · exact Antitone.snoc_le hanti fun i ↦ by
      have hn0 : 0 < n := Fin.pos i
      have hlast : ‖T'‖ ≤ mu ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
        simpa [T, eigenfamilyBound, Nat.ne_of_gt hn0] using hle
      exact hlast.trans <| hanti <| Fin.le_iff_val_le_val.mpr <| Nat.le_sub_one_of_lt i.isLt
  · intro i
    obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa [e', mu', Fin.snoc_castSucc] using hTe j
    · simpa [e', mu', T, T', Fin.snoc_last] using hTf
  · intro x hx
    have horthx : ∀ i, ⟪e i, x⟫_ℝ = 0 := fun i ↦ by
      simpa [e', Fin.snoc_castSucc, Fin.val_castSucc] using
        hx i.castSucc (Nat.succ_lt_succ i.isLt)
    have hTx : T' x = T x := eigenDeflation_apply_of_inner_eq_zero T e mu horthx
    have hquad : ⟪x, T x⟫_ℝ ≤ ‖T'‖ * ‖x‖ ^ 2 := by
      rw [← hTx]
      calc
        ⟪x, T' x⟫_ℝ ≤ ‖x‖ * ‖T' x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T'‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (T'.le_opNorm x) (norm_nonneg _)
        _ = ‖T'‖ * ‖x‖ ^ 2 := by ring
    rw [eigenfamilyBound_succ]
    have hidx : (⟨n, n.lt_succ_self⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    have hmuLast : mu' ⟨n, n.lt_succ_self⟩ = ‖T'‖ := by
      simp [mu', hidx, Fin.snoc_last]
    simpa [hmuLast] using hquad

/-- An orthonormal family of positive solution-operator eigenvalues, long enough for every
subspace dimension that `V` attains, with the quadratic form controlled by the last eigenvalue. -/
theorem exists_variationalEigenfamily {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    (hcomp : IsCompactOperator (J.comp S)) (hnn : ∀ x, 0 ≤ ⟪x, (J.comp S) x⟫_ℝ)
    (hsym : ((J.comp S) : H →ₗ[ℝ] H).IsSymmetric) {n : ℕ}
    (hn : ∃ X : Submodule ℝ V, n ≤ Module.finrank ℝ X) :
    ∃ e : Fin n → H, ∃ mu : Fin n → ℝ, Orthonormal ℝ e ∧ (∀ i, 0 < mu i) ∧ Antitone mu ∧
      (∀ i, (J.comp S) (e i) = mu i • e i) ∧
      ∀ x, (∀ i, i.val + 1 < n → ⟪e i, x⟫_ℝ = 0) →
        ⟪x, (J.comp S) x⟫_ℝ ≤ eigenfamilyBound (J.comp S) mu * ‖x‖ ^ 2 := by
  induction n with
  | zero =>
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, Orthonormal.of_isEmpty _, fun i ↦ i.elim0, ?_,
      fun i ↦ i.elim0, ?_⟩
    · intro a
      exact a.elim0
    · intro x _
      rw [eigenfamilyBound_zero]
      calc
        ⟪x, (J.comp S) x⟫_ℝ ≤ ‖x‖ * ‖(J.comp S) x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖J.comp S‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((J.comp S).le_opNorm x) (norm_nonneg _)
        _ = ‖J.comp S‖ * ‖x‖ ^ 2 := by ring
  | succ n ih =>
    obtain ⟨X, hX⟩ := hn
    obtain ⟨e, mu, he, hmu, hanti, hTe, hinv⟩ := ih ⟨X, Nat.le_of_succ_le hX⟩
    exact exists_variationalEigenfamily_succ J hJ A S hsol hcomp hnn hsym e mu he hmu hanti
      hTe hinv ⟨X, hX⟩

/-- The solution of an eigenvector, scaled by the reciprocal eigenvalue, is a variational
eigenfunction. -/
theorem apply_eigenfunction {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    (μ : ℝ) (f : H) (v : V) : A (μ • S f) v = μ * ⟪f, J v⟫_ℝ := by
  rw [map_smul, smul_apply, hsol, smul_eq_mul]

theorem image_eigenfunction {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (J : V →L[ℝ] H) (S : H →L[ℝ] V) {μ : ℝ}
    (hμ : μ ≠ 0) {f : H} (hf : (J.comp S) f = μ • f) : J (μ⁻¹ • S f) = f := by
  rw [map_smul, ← ContinuousLinearMap.comp_apply, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- In the span of the variational eigenfunctions the squared pivot norm is the sum of squares
of the coefficients. -/
theorem norm_sq_sum_eigenfunction {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H) (S : H →L[ℝ] V)
    {k : ℕ} {e : Fin k → H} {mu : Fin k → ℝ} (he : Orthonormal ℝ e) (hmu : ∀ i, mu i ≠ 0)
    (hTe : ∀ i, (J.comp S) (e i) = mu i • e i) (c : Fin k → ℝ) :
    ‖J (∑ i, c i • ((mu i)⁻¹ • S (e i)))‖ ^ 2 = ∑ i, c i ^ 2 := by
  have himage : J (∑ i, c i • ((mu i)⁻¹ • S (e i))) = ∑ i, c i • e i := by
    simp only [map_sum, map_smul, image_eigenfunction J S (hmu _) (hTe _)]
  rw [himage, ← real_inner_self_eq_norm_sq, he.inner_sum c c Finset.univ]
  simp [sq]

/-- The energy of a linear combination of variational eigenfunctions is the corresponding
combination of the eigenvalues. -/
theorem apply_self_sum_eigenfunction {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    {k : ℕ} {e : Fin k → H} {mu : Fin k → ℝ} (he : Orthonormal ℝ e) (hmu : ∀ i, mu i ≠ 0)
    (hTe : ∀ i, (J.comp S) (e i) = mu i • e i) (c : Fin k → ℝ) :
    A (∑ i, c i • ((mu i)⁻¹ • S (e i))) (∑ i, c i • ((mu i)⁻¹ • S (e i))) =
      ∑ i, (mu i)⁻¹ * c i ^ 2 := by
  set u : Fin k → V := fun i ↦ (mu i)⁻¹ • S (e i) with hu
  have hdiag (i j) : A (u i) (u j) = if i = j then (mu i)⁻¹ else 0 := by
    rw [hu, apply_eigenfunction J A S hsol ((mu i)⁻¹) (e i),
      image_eigenfunction J S (hmu j) (hTe j), orthonormal_iff_ite.mp he]
    split_ifs with hij
    · simp [hij]
    · simp
  have hA1 (v : V) : A (∑ i, c i • u i) v = ∑ i, c i * A (u i) v := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hA2 (w : V) : A w (∑ j, c j • u j) = ∑ j, c j * A w (u j) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  classical
  calc
    A (∑ i, c i • u i) (∑ j, c j • u j) = ∑ i, c i * A (u i) (∑ j, c j • u j) := hA1 _
    _ = ∑ i, c i * ∑ j, c j * A (u i) (u j) := by simp only [hA2]
    _ = ∑ i, ∑ j, c i * c j * A (u i) (u j) := by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, c i * c j * (if i = j then (mu i)⁻¹ else 0) := by simp only [hdiag]
    _ = ∑ i, (mu i)⁻¹ * c i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
        ring
      · intro j _ hij
        rw [ite_eq_right hij.symm, mul_zero]
      · simp

/-- A linear combination of the variational eigenfunctions has Rayleigh quotient at most the
largest reciprocal eigenvalue. -/
theorem rayleigh_sum_eigenfunction_le {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    {k : ℕ} {e : Fin k → H} {mu : Fin k → ℝ} (he : Orthonormal ℝ e) (hmu : ∀ i, mu i ≠ 0)
    (hTe : ∀ i, (J.comp S) (e i) = mu i • e i) {lam : ℝ} (hle : ∀ i, (mu i)⁻¹ ≤ lam)
    (c : Fin k → ℝ) (hsum : 0 < ∑ i, c i ^ 2) :
    A (∑ i, c i • ((mu i)⁻¹ • S (e i))) (∑ i, c i • ((mu i)⁻¹ • S (e i))) /
        ‖J (∑ i, c i • ((mu i)⁻¹ • S (e i)))‖ ^ 2 ≤ lam := by
  have hAeq := apply_self_sum_eigenfunction J A S hsol he hmu hTe c
  have hNeq := norm_sq_sum_eigenfunction J S he hmu hTe c
  rw [hAeq, hNeq, div_le_iff₀ hsum]
  calc
    ∑ i, (mu i)⁻¹ * c i ^ 2 ≤ ∑ i, lam * c i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
    _ = lam * ∑ i, c i ^ 2 := by rw [← Finset.mul_sum]

/-- On the span of the first `k` variational eigenfunctions, the greatest Rayleigh quotient is
the largest eigenvalue `mu ⟨k - 1⟩⁻¹`. -/
theorem isGreatest_rayleigh_eigenSpan {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ)
    {k : ℕ} (hk : 0 < k) {e : Fin k → H} {mu : Fin k → ℝ} (he : Orthonormal ℝ e)
    (hmu : ∀ i, 0 < mu i) (hanti : Antitone mu) (hTe : ∀ i, (J.comp S) (e i) = mu i • e i) :
    ∃ X : Submodule ℝ V, Module.finrank ℝ X = k ∧
      IsGreatest {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = A v.1 v.1 / ‖J v.1‖ ^ 2}
        (mu ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)⁻¹ := by
  set u : Fin k → V := fun i ↦ (mu i)⁻¹ • S (e i) with hu
  set X : Submodule ℝ V := Submodule.span ℝ (Set.range u)
  set lam : ℝ := (mu ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)⁻¹ with hlam
  have hmu0 : ∀ i, mu i ≠ 0 := fun i ↦ (hmu i).ne'
  have hindep : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp (J : V →ₗ[ℝ] H)
    have hcomp : (⇑(J : V →ₗ[ℝ] H)) ∘ u = e := by
      ext i
      simp only [Function.comp_apply, hu]
      exact image_eigenfunction J S (hmu0 i) (hTe i)
    exact hcomp.symm ▸ he.linearIndependent
  have hfin : Module.finrank ℝ X = k := by
    simpa [X, Fintype.card_fin] using finrank_span_eq_card hindep
  set ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ with hilast
  have hle (i) : (mu i)⁻¹ ≤ lam := by
    rw [hlam]
    exact inv_anti₀ (hmu ilast) (hanti (Fin.le_iff_val_le_val.mpr
      (Nat.le_sub_one_of_lt i.isLt)))
  have hmem : u ilast ∈ X := Submodule.subset_span ⟨ilast, rfl⟩
  have hAch : A (u ilast) (u ilast) = lam := by
    simp only [hu]
    rw [apply_eigenfunction J A S hsol ((mu ilast)⁻¹) (e ilast),
      image_eigenfunction J S (hmu0 ilast) (hTe ilast), real_inner_self_eq_norm_sq,
      he.norm_eq_one, one_pow, mul_one, hlam, hilast]
  have hNch : ‖J (u ilast)‖ ^ 2 = 1 := by
    rw [hu, image_eigenfunction J S (hmu0 ilast) (hTe ilast), he.norm_eq_one, one_pow]
  have hne : (⟨u ilast, hmem⟩ : X) ≠ 0 := by
    intro h0
    have hu0 : u ilast = 0 := congrArg Subtype.val h0
    have he0 : e ilast = 0 := by
      have hJu : J (u ilast) = 0 := by simp [hu0]
      simpa [hu, image_eigenfunction J S (hmu0 ilast) (hTe ilast)] using hJu
    exact one_ne_zero ((he.norm_eq_one ilast).symm.trans (by simp [he0]))
  refine ⟨X, hfin, ⟨⟨⟨u ilast, hmem⟩, hne, ?_⟩, ?_⟩⟩
  · simp [hAch, hNch, div_one]
  · rintro r ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 v.2
    have hsum_pos : 0 < ∑ i, c i ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
      intro hzero
      apply hv
      ext
      rw [← hc, ZeroMemClass.coe_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hc0 : c i = 0 := sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero.symm i hi
      simp [hc0]
    rw [← hc]
    exact rayleigh_sum_eigenfunction_le J A S hsol he hmu0 hTe hle c hsum_pos

/-- Every exact `k`-dimensional subspace has Rayleigh supremum at least the last eigenvalue of
an orthonormal eigenfamily of length `k`. -/
theorem eigenfamilyBound_le_csSup_rayleigh {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (A : V →L[ℝ] StrongDual ℝ V) (hA : ∀ u v, A u v = A v u)
    {α : ℝ} (hα : 0 < α) (hpos : ∀ u, α * ‖u‖ ^ 2 ≤ A u u) (S : H →L[ℝ] V)
    (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ) {k : ℕ} (hk : 0 < k) {e : Fin k → H}
    {mu : Fin k → ℝ} (hinv : ∀ x, (∀ i, i.val + 1 < k → ⟪e i, x⟫_ℝ = 0) →
      ⟪x, (J.comp S) x⟫_ℝ ≤ eigenfamilyBound (J.comp S) mu * ‖x‖ ^ 2)
    (hbound : 0 < eigenfamilyBound (J.comp S) mu) {X : Submodule ℝ V}
    (hX : Module.finrank ℝ X = k) :
    (eigenfamilyBound (J.comp S) mu)⁻¹ ≤
      sSup {r : ℝ | ∃ u : X, u ≠ 0 ∧ r = A u.1 u.1 / ‖J u.1‖ ^ 2} := by
  have _ : Module.Finite ℝ X := Module.finite_of_finrank_pos (hX ▸ hk)
  let m : ℕ := k - 1
  have hm : m < k := Nat.sub_lt hk Nat.one_pos
  have hk1 : m + 1 = k := Nat.succ_pred_eq_of_pos hk
  let φ : X →ₗ[ℝ] Fin m → ℝ := LinearMap.pi fun i ↦
    ((innerSL ℝ (e ⟨i.1, Nat.lt_trans i.isLt hm⟩)).toLinearMap).comp
      ((J : V →ₗ[ℝ] H).comp X.subtype)
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hX]
    exact hm
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have horth : ∀ i, i.val + 1 < k → ⟪e i, J v.1⟫_ℝ = 0 := fun i hi ↦ by
    have hi' : i.val < m := Nat.lt_of_succ_lt_succ <| by
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hk1]
      exact hi
    have hφ := congrFun (LinearMap.mem_ker.mp hv) ⟨i.val, hi'⟩
    have hidx : (⟨i.val, Nat.lt_trans hi' hm⟩ : Fin k) = i := Fin.ext rfl
    simpa [hidx, φ, LinearMap.pi_apply, LinearMap.comp_apply, innerSL_apply_apply,
      Submodule.subtype_apply] using hφ
  have hinner := hinv (J v.1) horth
  have hray := inv_mul_norm_sq_le_apply_self_of_inner_le J A hA hα hpos S hsol hbound hinner
  have hJv : 0 < ‖J v.1‖ :=
    norm_pos_iff.mpr fun h ↦ hv0 (Subtype.ext (hJ (h.trans (map_zero J).symm)))
  have hquot : (eigenfamilyBound (J.comp S) mu)⁻¹ ≤ A v.1 v.1 / ‖J v.1‖ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hJv 2)]
    simpa [mul_comm] using hray
  have hbdd := bddAbove_rayleighQuotient_of_finrank J hJ A hk hX
  exact hquot.trans (le_csSup hbdd ⟨v, hv0, rfl⟩)

/-- The solution operator `J ∘ S` is symmetric on the pivot space. -/
theorem isSymmetric_solutionOperator {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (A : V →L[ℝ] StrongDual ℝ V) (hA : ∀ u v, A u v = A v u) (S : H →L[ℝ] V)
    (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ) : ((J.comp S) : H →ₗ[ℝ] H).IsSymmetric := by
  intro x y
  calc
    ⟪(J.comp S) x, y⟫_ℝ = ⟪y, (J.comp S) x⟫_ℝ := real_inner_comm _ _
    _ = A (S y) (S x) := by rw [ContinuousLinearMap.comp_apply, ← hsol y (S x)]
    _ = A (S x) (S y) := hA _ _
    _ = ⟪x, (J.comp S) y⟫_ℝ := by rw [hsol x (S y), ← ContinuousLinearMap.comp_apply]

/-- Coercivity of `A` makes the quadratic form of `J ∘ S` nonnegative. -/
theorem inner_solutionOperator_nonneg {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V)
    {α : ℝ} (hα : 0 < α) (hpos : ∀ u, α * ‖u‖ ^ 2 ≤ A u u) (S : H →L[ℝ] V)
    (hsol : ∀ f v, A (S f) v = ⟪f, J v⟫_ℝ) (x : H) : 0 ≤ ⟪x, (J.comp S) x⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, ← hsol x (S x)]
  exact (mul_nonneg hα.le (sq_nonneg _)).trans (hpos (S x))

/-- **Gap 19.13.** The energy eigenproblem has the min--max values of the
Rayleigh quotient when the solution operator in the pivot space is compact. -/
theorem exists_variationalEigenvalue_minmax {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (A : V →L[ℝ] StrongDual ℝ V) (hA : ∀ u v, A u v = A v u)
    {α : ℝ} (hα : 0 < α) (hpos : ∀ u, α * ‖u‖ ^ 2 ≤ A u u)
    (S : H →L[ℝ] V) (hsol : ∀ f v, A (S f) v = inner ℝ f (J v))
    (hcomp : IsCompactOperator (J.comp S)) {k : ℕ} (hk : 0 < k)
    (hV : ∃ X : Submodule ℝ V, Module.finrank ℝ X = k) :
    ∃ eig : ℝ, 0 < eig ∧
      (∃ u : V, u ≠ 0 ∧ ∀ v, A u v = eig * inner ℝ (J u) (J v)) ∧
      IsLeast {m : ℝ | ∃ X : Submodule ℝ V, Module.finrank ℝ X = k ∧
        m = sSup {r : ℝ | ∃ u : X, u ≠ 0 ∧ r = A u.val u.val / ‖J u.val‖ ^ 2}} eig := by
  set T := J.comp S
  have hsym : (T : H →ₗ[ℝ] H).IsSymmetric := isSymmetric_solutionOperator J A hA S hsol
  have hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ := inner_solutionOperator_nonneg J A hα hpos S hsol
  obtain ⟨X0, hX0⟩ := hV
  obtain ⟨e, mu, he, hmu, hanti, hTe, hinv⟩ :=
    exists_variationalEigenfamily J hJ A S hsol hcomp hnn hsym ⟨X0, hX0.ge⟩
  have hbound : eigenfamilyBound T mu = mu ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    have hk0 : k ≠ 0 := hk.ne'
    simp only [eigenfamilyBound, hk0, dite_false]
  set lam : ℝ := (eigenfamilyBound T mu)⁻¹ with hlam_def
  have hlam : 0 < lam := by rw [hlam_def, hbound]; exact inv_pos.mpr (hmu _)
  set ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ with hilast
  set u : V := (mu ilast)⁻¹ • S (e ilast) with hu_def
  have hu : J u = e ilast := by
    rw [hu_def]
    exact image_eigenfunction J S (hmu ilast).ne' (hTe ilast)
  have hu0 : u ≠ 0 := by
    intro h0
    have he0 : e ilast = 0 := by rw [← hu, h0, map_zero]
    exact one_ne_zero ((he.norm_eq_one ilast).symm.trans (by simp [he0]))
  have huA : ∀ v, A u v = lam * ⟪J u, J v⟫_ℝ := fun v ↦ by
    have hcoef : (mu ilast)⁻¹ = lam := by rw [hlam_def, hbound]
    calc
      A u v = (mu ilast)⁻¹ * ⟪e ilast, J v⟫_ℝ := by
        simp only [hu_def]
        exact apply_eigenfunction J A S hsol ((mu ilast)⁻¹) (e ilast) v
      _ = (mu ilast)⁻¹ * ⟪J u, J v⟫_ℝ := congrArg (fun z ↦ (mu ilast)⁻¹ * ⟪z, J v⟫_ℝ) hu.symm
      _ = lam * ⟪J u, J v⟫_ℝ := by rw [hcoef]
  obtain ⟨X, hfin, hgreat⟩ :=
    isGreatest_rayleigh_eigenSpan J A S hsol hk he hmu hanti hTe
  have hlam_mu : lam = (mu ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)⁻¹ := by rw [hlam_def, hbound]
  refine ⟨lam, hlam, ⟨u, hu0, huA⟩, ⟨⟨X, hfin, by rw [hlam_mu]; exact hgreat.csSup_eq.symm⟩, ?_⟩⟩
  intro m hm
  obtain ⟨Y, hY, rfl⟩ := hm
  have hpos_bound : 0 < eigenfamilyBound T mu := by
    rw [hlam_def] at hlam
    exact inv_pos.mp hlam
  rw [hlam_def]
  exact eigenfamilyBound_le_csSup_rayleigh J hJ A hA hα hpos S hsol hk hinv hpos_bound hY

/-- **Gap 19.14.** Nonzero limits of eigenvalues of norm-convergent approximations of a
compact operator belong to its point spectrum. The approximations need not be compact, and
the space need not be complete or carry an inner product. -/
theorem exists_eigenvector_of_isCompactOperator_of_tendsto {𝕜 H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (Tₕ : ℕ → H →L[𝕜] H) (hconv : Tendsto Tₕ atTop (𝓝 T))
    (e : ℕ → 𝕜) {r : 𝕜} (hr : r ≠ 0) (he : Tendsto e atTop (𝓝 r))
    (x : ℕ → H) (hx : ∀ n, ‖x n‖ = 1 ∧ Tₕ n (x n) = e n • x n) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = r • v := by
  have hmem (n : ℕ) : T (x n) ∈ closure (T '' Metric.closedBall 0 1) :=
    subset_closure ⟨x n, by simp only [Metric.mem_closedBall, dist_zero_right, (hx n).1, le_refl],
      rfl⟩
  obtain ⟨y, _, φ, hφ, hTφ⟩ := (hT.isCompact_closure_image_closedBall 1).isSeqCompact hmem
  have hzero : Tendsto (fun n ↦ (Tₕ n - T) (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ ‖Tₕ n - T‖) (fun n ↦ ?_) ?_
    · simpa only [(hx n).1, mul_one] using (Tₕ n - T).le_opNorm (x n)
    · have hconst : Tendsto (fun _ : ℕ ↦ T) atTop (𝓝 T) := tendsto_const_nhds
      simpa only [sub_self, norm_zero] using (hconv.sub hconst).norm
  have hTₕφ : Tendsto (fun n ↦ Tₕ (φ n) (x (φ n))) atTop (𝓝 y) := by
    simpa only [Function.comp_apply, sub_apply, sub_add_cancel, zero_add] using
      (hzero.comp hφ.tendsto_atTop).add hTφ
  have heφ := he.comp hφ.tendsto_atTop
  have hnonzero : ∀ᶠ n in atTop, e (φ n) ≠ 0 :=
    heφ.eventually (isOpen_ne.mem_nhds hr)
  have hxφ : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 (r⁻¹ • y)) := by
    refine ((heφ.inv₀ hr).smul hTₕφ).congr' ?_
    filter_upwards [hnonzero] with n hn
    simp only [Function.comp_apply, (hx (φ n)).2, inv_smul_smul₀ hn]
  have hv : ‖r⁻¹ • y‖ = 1 := tendsto_nhds_unique hxφ.norm
    (by
      have heq : (fun n ↦ ‖x (φ n)‖) = fun _ : ℕ ↦ (1 : ℝ) := funext fun n ↦ (hx (φ n)).1
      rw [heq]
      exact tendsto_const_nhds)
  have hTy : T (r⁻¹ • y) = y := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hxφ) hTφ
  exact ⟨r⁻¹ • y, hv, hTy.trans (smul_inv_smul₀ hr _).symm⟩

/-- **Gap 19.15.** The Rayleigh quotient perturbation at an eigenvector is
exactly quadratic in the eigenvector error, in both energy and pivot norms. -/
theorem rayleigh_error_eq_quadratic {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) (hA : ∀ u v, A u v = A v u)
    (u v : V) (e : ℝ) (hu : ∀ w, A u w = e * inner ℝ (J u) (J w))
    (hv : ‖J v‖ = 1) :
    A v v - e = A (v - u) (v - u) - e * ‖J (v - u)‖ ^ 2 := by
  have h₁ := hu v
  have h₂ := hu u
  rw [real_inner_self_eq_norm_sq] at h₂
  have hnorm := norm_sub_sq_real (J v) (J u)
  rw [hv, real_inner_comm (J u) (J v)] at hnorm
  simp only [map_sub, sub_apply, hnorm]
  linarith only [h₁, h₂, hA v u]

/-- **Gap 19.17.** Residual reliability from cell and face interpolation
bounds, expressed by a single weighted collection of residual terms. -/
theorem norm_error_le_of_weighted_residuals {ι V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : V →L[ℝ] StrongDual ℝ V) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hcoerce : ∀ e, α * ‖e‖ ^ 2 ≤ A e e)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (r : ι → H)
    (z : V → ι → H) (e : V)
    (hrep : ∀ v, A e v = ∑ i ∈ s, inner ℝ (r i) (z v i))
    (hinterp : ∀ v, (∑ i ∈ s, ‖z v i‖ ^ 2 / w i) ≤ C ^ 2 * ‖v‖ ^ 2) :
    ‖e‖ ≤ (C / α) * Real.sqrt (∑ i ∈ s, w i * ‖r i‖ ^ 2) := by
  set R := ∑ i ∈ s, w i * ‖r i‖ ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi).le (sq_nonneg _)
  have hEpos : 0 ≤ α * ‖e‖ ^ 2 := by positivity
  have hE : α * ‖e‖ ^ 2 ≤ ∑ i ∈ s, inner ℝ (r i) (z e i) := (hcoerce e).trans (hrep e).le
  have hprod : α * ‖e‖ ^ 2 ≤ C * Real.sqrt R * ‖e‖ := by
    apply (sq_le_sq₀ hEpos (by positivity)).mp
    calc
      _ ≤ (∑ i ∈ s, inner ℝ (r i) (z e i)) ^ 2 := (sq_le_sq₀ hEpos (hEpos.trans hE)).mpr hE
      _ ≤ R * ∑ i ∈ s, ‖z e i‖ ^ 2 / w i := sq_sum_inner_le_sum_mul_sum_div s hw r (z e)
      _ ≤ R * (C ^ 2 * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left (hinterp e) hR
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hR]; ring
  by_cases he : ‖e‖ = 0
  · rw [he]
    exact mul_nonneg (div_nonneg hC hα.le) (Real.sqrt_nonneg _)
  have hnorm : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have he' : α * ‖e‖ ≤ C * Real.sqrt R := by
    apply (mul_le_mul_iff_right₀ hnorm).mp
    nlinarith only [hprod]
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  simpa only [mul_comm ‖e‖ α] using he'

/-- **Gap 19.18.** The Prager--Synge identity for a weak Poisson solution and
an equilibrated flux. The divergence equation is written in integrated weak form. -/
theorem norm_sub_sq_add_norm_add_sq_eq_of_equilibrated {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (μ.restrict Ω)) (u uh : W1p0 μ Ω 2)
    (σ : Lp (EuclideanSpace ℝ (Fin d)) 2 (μ.restrict Ω))
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (hdiv : ∀ v : W1p0 μ Ω 2,
      inner ℝ σ (W1p.gradient (v : W1p μ Ω 2)) = -inner ℝ f (W1p0.valueL v)) :
    let G := fun v : W1p0 μ Ω 2 ↦ W1p.gradient (v : W1p μ Ω 2)
    ‖G u - G uh‖ ^ 2 + ‖G u + σ‖ ^ 2 = ‖G uh + σ‖ ^ 2 := by
  dsimp only
  have hu' := (TauCeti.PDE.isWeakSolutionDirichlet_iff_inner f u).mp hu (uh - u)
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hu'
  have hdiv' := hdiv (uh - u)
  have hg : W1p.gradient ((uh - u : W1p0 μ Ω 2) : W1p μ Ω 2) =
      W1p.gradient (uh : W1p μ Ω 2) - W1p.gradient (u : W1p μ Ω 2) :=
    W1p.gradient_sub _ _
  rw [hg] at hu' hdiv'
  set gu := W1p.gradient (u : W1p μ Ω 2)
  set guh := W1p.gradient (uh : W1p μ Ω 2)
  have horth : inner ℝ (gu + σ) (guh - gu) = 0 := by
    rw [inner_add_left, hu', hdiv', W1p0.valueL_apply, add_neg_cancel]
  have hsum : guh + σ = (gu + σ) + (guh - gu) := by abel
  rw [hsum, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, norm_sub_rev, add_comm]

/-- **Gap 19.19.** Estimator reduction, reliability, and energy quasi-orthogonality
yield a uniform geometric contraction of a combined error. -/
theorem exists_adaptive_error_contraction
    (energy estimator jump : ℕ → ℝ) {q C R : ℝ}
    (hpos : ∀ j, 0 ≤ estimator j ∧ 0 ≤ jump j)
    (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hrel : ∀ j, energy j ≤ R * estimator j)
    (horth : ∀ j, energy (j + 1) + jump j ≤ energy j)
    (hred : ∀ j, estimator (j + 1) ≤ q * estimator j + C * jump j) :
    ∃ γ > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ j, energy (j + 1) + γ * estimator (j + 1) ≤ ρ * (energy j + γ * estimator j) := by
  let γ : ℝ := 1 / (1 + C)
  let δ : ℝ := γ * (1 - q) / (2 * (R + γ))
  have hγ : 0 < γ := one_div_pos.mpr (by linarith)
  have hγC : γ * C ≤ 1 := by
    have heq : γ * (1 + C) = 1 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [heq, hγ]
  have hden : 0 < R + γ := add_pos_of_nonneg_of_pos hR hγ
  have hδ : 0 < δ := div_pos (mul_pos hγ (sub_pos.mpr hq')) (mul_pos two_pos hden)
  have hδeq : δ * (R + γ) = γ * (1 - q) / 2 := by
    dsimp only [δ]
    field_simp
  have hδone : δ < 1 := by
    apply (mul_lt_mul_iff_right₀ hden).mp
    rw [mul_comm (R + γ) δ, hδeq, mul_one]
    nlinarith only [hγ, hR, mul_nonneg hγ.le hq]
  refine ⟨γ, hγ, 1 - δ, ⟨sub_pos.mpr hδone, sub_lt_self _ hδ⟩, fun j ↦ ?_⟩
  have hstep : energy (j + 1) + γ * estimator (j + 1) ≤ energy j + γ * q * estimator j := by
    have hred' := mul_le_mul_of_nonneg_left (hred j) hγ.le
    have hjump := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγC) (hpos j).2
    linarith only [horth j, hred', hjump]
  have hbudget : δ * (energy j + γ * estimator j) ≤ γ * (1 - q) * estimator j :=
    calc
      _ ≤ δ * ((R + γ) * estimator j) :=
        mul_le_mul_of_nonneg_left (by linarith only [hrel j]) hδ.le
      _ = (γ * (1 - q) / 2) * estimator j := by rw [← mul_assoc, hδeq]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [mul_nonneg hγ.le (sub_nonneg.mpr hq'.le)]) (hpos j).1
  linarith only [hstep, hbudget]

/-- **Gap 19.20.** Falk's comparison estimate for obstacle discretizations with
possibly nonconforming constraint sets (`Kh ⊄ K` is allowed). The sets `K` and `Kh` are
arbitrary: convexity is what makes the variational inequalities `hsol` and `hdisc` solvable,
but the estimate itself does not use it. -/
theorem falk_obstacle_error_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α : ℝ} (hα : 0 < α)
    (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v)
    (K Kh : Set V) {u uh : V}
    (hsol : ∀ v ∈ K, f (v - u) ≤ A u (v - u))
    (hdisc : ∀ v ∈ Kh, f (v - uh) ≤ A uh (v - uh))
    {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α / 2 * ‖u - uh‖ ^ 2 ≤
      ‖A u - f‖ * (‖uh - v‖ + ‖u - vh‖) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  let e := u - uh
  let d := u - vh
  let r := A u - f
  have hrv : 0 ≤ r (v - u) := sub_nonneg.mpr (hsol v hv)
  have hre : r e ≤ ‖r‖ * ‖uh - v‖ := by
    have he : e = v - uh - (v - u) := by dsimp only [e]; abel
    have h := r.le_opNorm (v - uh)
    rw [Real.norm_eq_abs, norm_sub_rev v uh] at h
    rw [he, map_sub]
    exact (sub_le_self _ hrv).trans ((le_abs_self _).trans h)
  have hrd : -r d ≤ ‖r‖ * ‖d‖ :=
    (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using r.le_opNorm d)
  have hAe : A e d ≤ ‖A‖ * ‖e‖ * ‖d‖ :=
    calc
      _ ≤ ‖(A e) d‖ := le_abs_self _
      _ ≤ ‖A e‖ * ‖d‖ := (A e).le_opNorm d
      _ ≤ _ := mul_le_mul_of_nonneg_right (A.le_opNorm e) (norm_nonneg _)
  have hdis : A uh d - f d ≤ A uh e - f e := by
    have he : e = d + (vh - uh) := by dsimp only [e, d]; abel
    rw [he, map_add, map_add]
    linarith only [hdisc vh hvh]
  have he₁ : A e e = r e - (A uh e - f e) := by
    simp only [e, r, map_sub, sub_apply]
    ring
  have he₂ : -(A uh d - f d) = A e d - r d := by
    simp only [e, r, map_sub, sub_apply]
    ring
  have henergy : A e e ≤ ‖r‖ * (‖uh - v‖ + ‖d‖) + ‖A‖ * ‖e‖ * ‖d‖ := by
    linarith only [hre, hrd, hAe, hdis, he₁, he₂]
  have hyoung : ‖A‖ * ‖e‖ * ‖d‖ ≤ α / 2 * ‖e‖ ^ 2 + ‖A‖ ^ 2 / (2 * α) * ‖d‖ ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right hα).mp
    simp only [add_mul, mul_assoc]
    have hc : ‖A‖ ^ 2 / (2 * α) * α = ‖A‖ ^ 2 / 2 := by field_simp
    rw [mul_comm (‖d‖ ^ 2) α, ← mul_assoc (‖A‖ ^ 2 / (2 * α)) α, hc]
    nlinarith only [sq_nonneg (α * ‖e‖ - ‖A‖ * ‖d‖)]
  linarith only [hcoerce e, henergy, hyoung]

end NASC
