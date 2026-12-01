/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Spectral Galerkin methods

Fourier projection tails and Legendre Galerkin approximation on an interval.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory Polynomial
open scoped Topology Interval Matrix

/-- **Gap 19.6.** Weighted Fourier projection tail estimate in periodic
Sobolev coefficient norms. -/
theorem fourier_tail_sobolev_sq_le (c : ℤ → ℂ) {m μ : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ m)
    (h : Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖c k‖ ^ 2)
    {N : ℕ} (hN : 0 < N) :
    (∑' k : ℤ, if N < k.natAbs then (1 + (k : ℝ) ^ 2) ^ μ * ‖c k‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)) *
        ∑' k : ℤ, if N < k.natAbs then |(k : ℝ)| ^ (2 * m) * ‖c k‖ ^ 2 else 0 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- the termwise bound on the tail `N < |k|`
  have hterm (k : ℤ) (hk : N < k.natAbs) :
      (1 + (k : ℝ) ^ 2) ^ μ ≤ (2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m) := by
    have hNk : (N : ℝ) < |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hk
    have hk1 : 1 ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
    have hk0 : 0 < |(k : ℝ)| := by linarith only [hk1]
    have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]
    calc
      (1 + (k : ℝ) ^ 2) ^ μ ≤ (2 * |(k : ℝ)| ^ (2 : ℝ)) ^ μ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hμ
        rw [← hsq]
        nlinarith only [hk1, sq_abs (k : ℝ)]
      _ = (2 : ℝ) ^ μ * (|(k : ℝ)| ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk0.le,
          ← Real.rpow_add hk0]
        ring_nf
      _ ≤ (2 : ℝ) ^ μ * ((N : ℝ) ^ (2 * (μ - m)) * |(k : ℝ)| ^ (2 * m)) := by
        have hz : 2 * (μ - m) ≤ 0 := by linarith only [hm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hN' hNk.le hz) (by positivity)) (by positivity)
      _ = _ := by ring
  -- the right-hand tail is summable by comparison with the Sobolev sum
  have hsum : Summable fun k : ℤ ↦
      if N < k.natAbs then |(k : ℝ)| ^ (2 * m) * ‖c k‖ ^ 2 else 0 := by
    refine h.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs
    · gcongr
      rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith only) (hμ.trans hm)
    · positivity
  have hsum' := hsum.mul_left ((2 : ℝ) ^ μ * (N : ℝ) ^ (2 * (μ - m)))
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (hsum'.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_) hsum'
  all_goals
    split_ifs with hk
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hterm k hk) (sq_nonneg _)
    · simp

/-- Integration of the product of two real polynomials on an interval, as a bilinear form. -/
def polynomialIntervalPair (a b : ℝ) : LinearMap.BilinForm ℝ ℝ[X] :=
  let pair (p q : ℝ[X]) := ∫ t in a..b, p.eval t * q.eval t
  let hint (p q : ℝ[X]) := (p.continuous.mul q.continuous).intervalIntegrable a b
  LinearMap.mk₂ ℝ pair
    (fun p r q ↦ by
      simp only [pair, eval_add, add_mul]
      exact intervalIntegral.integral_add (hint p q) (hint r q))
    (fun c p q ↦ by simp only [pair, eval_smul, smul_eq_mul, mul_assoc,
      intervalIntegral.integral_const_mul])
    (fun p q r ↦ by
      simp only [pair, eval_add, mul_add]
      exact intervalIntegral.integral_add (hint p q) (hint p r))
    (fun c p q ↦ by
      have he (t : ℝ) : p.eval t * (c * q.eval t) = c * (p.eval t * q.eval t) := by ring
      simp only [pair, eval_smul, smul_eq_mul, he, intervalIntegral.integral_const_mul])

/-- The polynomial interval pairing evaluates to the integral of the product. -/
theorem polynomialIntervalPair_apply (a b : ℝ) (p q : ℝ[X]) :
    polynomialIntervalPair a b p q = ∫ t in a..b, p.eval t * q.eval t := by
  unfold polynomialIntervalPair
  rfl

/-- On an interval of positive length, the square of a nonzero real polynomial
has strictly positive integral. -/
theorem polynomialIntervalPair_self_pos {a b : ℝ} (hab : a < b) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < polynomialIntervalPair a b p p := by
  apply intervalIntegral.integral_pos hab (p.continuous.mul p.continuous).continuousOn
    (fun t _ ↦ mul_self_nonneg (p.eval t))
  by_contra! h
  apply hp
  refine p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hab).mono fun t ht ↦ ?_)
  exact mul_self_eq_zero.mp (le_antisymm (h t (Ioo_subset_Icc_self ht)) (mul_self_nonneg _))

/-- The derivative energy plus a nonnegative multiple of the squared norm is positive
for a nonzero polynomial vanishing at the left endpoint. -/
theorem polynomialIntervalPair_derivative_add_pos {a b α : ℝ} (hab : a < b) (hα : 0 ≤ α)
    {p : ℝ[X]} (ha : p.eval a = 0) (hp : p ≠ 0) :
    0 < polynomialIntervalPair a b p.derivative p.derivative +
      α * polynomialIntervalPair a b p p := by
  have hd : p.derivative ≠ 0 := by
    intro h
    have hconst := eq_C_of_derivative_eq_zero h
    have hcoeff : p.coeff 0 = 0 := by simpa only [eval_C] using
      (congrArg (fun q : ℝ[X] ↦ q.eval a) hconst).symm.trans ha
    exact hp (hconst.trans (by simp only [hcoeff, C_0]))
  exact add_pos_of_pos_of_nonneg (polynomialIntervalPair_self_pos hab hd)
    (mul_nonneg hα (polynomialIntervalPair_self_pos hab hp).le)

/-- **Gap 19.10.** Uniqueness and existence of the Legendre--Galerkin linear solve
with Dirichlet polynomial trial and test spaces. The load uses nodal interpolation at
arbitrary nodes. For `N ≤ 1` the trial space is `{0}`. -/
theorem existsUnique_legendreGalerkin {N : ℕ}
    (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃! U : ℝ[X], U.natDegree ≤ N ∧ U.eval (-1) = 0 ∧ U.eval 1 = 0 ∧
      ∀ v : ℝ[X], v.natDegree ≤ N → v.eval (-1) = 0 → v.eval 1 = 0 →
        (∫ t in (-1 : ℝ)..1, U.derivative.eval t * v.derivative.eval t +
          α * U.eval t * v.eval t) =
          ∫ t in (-1 : ℝ)..1, (Lagrange.interpolate Finset.univ x (f ∘ x)).eval t * v.eval t := by
  let V := (degreeLE ℝ (N : ℕ) ⊓ (leval (-1 : ℝ)).ker) ⊓ (leval (1 : ℝ)).ker
  let _ : FiniteDimensional ℝ (degreeLE ℝ (N : ℕ)) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact (degreeLT.basis ℝ _).finiteDimensional_of_finite
  have hV (p : ℝ[X]) : p ∈ V ↔ p.natDegree ≤ N ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 := by
    simp only [V, Submodule.mem_inf, mem_degreeLE, ← natDegree_le_iff_degree_le,
      LinearMap.mem_ker, leval_apply, and_assoc]
  let M := polynomialIntervalPair (-1) 1
  let B := M.comp (derivative.comp V.subtype) (derivative.comp V.subtype) +
    α • M.comp V.subtype V.subtype
  have hB (p q : V) : B p q =
      ∫ t in (-1 : ℝ)..1, p.val.derivative.eval t * q.val.derivative.eval t +
        α * p.val.eval t * q.val.eval t := by
    have hd := (p.val.derivative.continuous.mul q.val.derivative.continuous).intervalIntegrable
      (μ := volume) (-1 : ℝ) 1
    have hm := ((p.val.continuous.mul q.val.continuous).const_mul α).intervalIntegrable
      (μ := volume) (-1 : ℝ) 1
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, M, polynomialIntervalPair_apply,
      smul_eq_mul, mul_assoc]
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add hd hm).symm
  have hpos (p : V) (hp : p ≠ 0) : 0 < B p p :=
    polynomialIntervalPair_derivative_add_pos (by norm_num) hα ((hV p.val).1 p.property).2.1
      (fun h ↦ hp (Subtype.ext h))
  have hND : B.Nondegenerate := by
    constructor <;> intro p hp <;> by_contra h <;> exact (hpos p h).ne' (hp p)
  let L : Module.Dual ℝ V := (M (Lagrange.interpolate Finset.univ x (f ∘ x))).comp V.subtype
  -- The nondegenerate form identifies the trial space with its algebraic dual.
  let U := (B.toDual hND).symm L
  have hUL : B U = L := (B.toDual hND).apply_symm_apply L
  refine ⟨U.val, ?_, ?_⟩
  · obtain ⟨hu, hl, hr⟩ := (hV U.val).mp U.property
    refine ⟨hu, hl, hr, fun v hv hvl hvr ↦ ?_⟩
    let w : V := ⟨v, (hV v).mpr ⟨hv, hvl, hvr⟩⟩
    exact (hB U w).symm.trans (congrFun (congrArg DFunLike.coe hUL) w)
  · rintro p ⟨hp, hpl, hpr, hpeq⟩
    let q : V := ⟨p, (hV p).mpr ⟨hp, hpl, hpr⟩⟩
    have hqL : B q = L := by
      ext w
      rw [hB]
      obtain ⟨hw, hwl, hwr⟩ := (hV w.val).1 w.property
      exact hpeq w.val hw hwl hwr
    have he : q = U := (B.toDual hND).injective (hqL.trans hUL.symm)
    exact congrArg Subtype.val he

/-- The Legendre polynomial `P_n` on `[-1, 1]`, normalized by `P_n(1) = 1`. It is Mathlib's
shifted Legendre polynomial after the affine change of variable: `P_n(x) = P̃_n((1 - x) / 2)`. -/
def legendre (n : ℕ) : ℝ[X] :=
  ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X))

/-- The defining formula of `NASC.legendre`. -/
theorem legendre_def (n : ℕ) :
    legendre n = ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) :=
  (rfl)

/-- **Gap 19.10.** The Legendre--Galerkin error in the `H¹` norm for twice smooth solution
and forcing, using the weighted second derivative norms and interpolation at the
Gauss--Lobatto nodes (the endpoints and the critical points of `legendre N`). -/
theorem exists_legendreGalerkin_sobolev_error_bound {α : ℝ} (hα : 0 ≤ α) :
    ∃ C₀ ≥ (0 : ℝ), ∀ (N : ℕ), 2 ≤ N →
      ∀ (x : Fin (N + 1) → ℝ), StrictMono x → x 0 = -1 → x (Fin.last N) = 1 →
      (∀ i : Fin (N + 1), i ≠ 0 → i ≠ Fin.last N →
        (legendre N).derivative.eval (x i) = 0) →
      ∀ (u f : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 f → u (-1) = 0 → u 1 = 0 →
      (∀ t ∈ Icc (-1 : ℝ) 1, -iteratedDeriv 2 u t + α * u t = f t) →
      ∀ U : ℝ[X], U.natDegree ≤ N → U.eval (-1) = 0 → U.eval 1 = 0 →
      (∀ v : ℝ[X], v.natDegree ≤ N → v.eval (-1) = 0 → v.eval 1 = 0 →
        (∫ t in (-1 : ℝ)..1, U.derivative.eval t * v.derivative.eval t +
          α * U.eval t * v.eval t) =
          ∫ t in (-1 : ℝ)..1, (Lagrange.interpolate Finset.univ x (f ∘ x)).eval t * v.eval t) →
      let w := fun g : ℝ → ℝ ↦ Real.sqrt (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * iteratedDeriv 2 g t ^ 2)
      Real.sqrt (∫ t in (-1 : ℝ)..1, (u t - U.eval t) ^ 2 +
        (deriv u t - U.derivative.eval t) ^ 2) ≤
        C₀ / Real.sqrt N * (w u / Real.sqrt (N + 2) + w f / ((N + 2) * Real.sqrt (N + 2))) := by
  sorry

end NASC
