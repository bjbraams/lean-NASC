/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators

/-!
# Multilevel Monte Carlo

Sampling costs and variance constraints in the multilevel sample allocation problem.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Multilevel

open Finset

/-- Natural powers of a real power of two. -/
private theorem two_rpow_nat (ρ : ℝ) (k : ℕ) : (2 : ℝ) ^ (ρ * k) = ((2 : ℝ) ^ ρ) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ρ) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) ρ (k : ℝ)]

/-- A geometric sum of ratio less than one is at most the infinite sum. -/
private theorem sum_two_rpow_le_of_neg {ρ : ℝ} (hρ : ρ < 0) (L : ℕ) :
    ∑ k ∈ range (L + 1), (2 : ℝ) ^ (ρ * k) ≤ (1 - (2 : ℝ) ^ ρ)⁻¹ := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  set r : ℝ := (2 : ℝ) ^ ρ
  have hr0 : 0 < r := Real.rpow_pos_of_pos htwo ρ
  have hr1 : r < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hρ
  have hsum : ∑ k ∈ range (L + 1), (2 : ℝ) ^ (ρ * k) = ∑ k ∈ range (L + 1), r ^ k :=
    sum_congr rfl fun k _ => two_rpow_nat ρ k
  rw [hsum, geom_sum_eq (ne_of_lt hr1) (L + 1)]
  have h1 : r ^ (L + 1) - 1 = -(1 - r ^ (L + 1)) := by ring
  have h2 : r - 1 = -(1 - r) := by ring
  rw [h1, h2, neg_div_neg_eq]
  have hden : 0 < 1 - r := by linarith
  have hnum : 1 - r ^ (L + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hr0.le (L + 1))
  simpa [one_div] using div_le_div_of_nonneg_right hnum hden.le

/-- The ratio-one geometric sum is the number of terms. -/
private theorem sum_two_rpow_of_zero (L : ℕ) :
    ∑ k ∈ range (L + 1), (2 : ℝ) ^ ((0 : ℝ) * k) = (L + 1 : ℝ) := by
  have h1 : ∀ k ∈ range (L + 1), (2 : ℝ) ^ ((0 : ℝ) * k) = 1 := by
    intro k _
    simp [zero_mul, Real.rpow_zero]
  rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]

/-- A geometric sum of ratio greater than one is at most its last term over the gap. -/
private theorem sum_two_rpow_le_of_pos {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) :
    ∑ k ∈ range (L + 1), (2 : ℝ) ^ (ρ * k) ≤
      (2 : ℝ) ^ (ρ * (L + 1 : ℕ)) / ((2 : ℝ) ^ ρ - 1) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  set r : ℝ := (2 : ℝ) ^ ρ
  have hr : 1 < r := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hρ
  rw [sum_congr rfl fun k _ => two_rpow_nat ρ k, geom_sum_eq (ne_of_gt hr) (L + 1)]
  have hden : 0 < r - 1 := by linarith
  have hle : (r ^ (L + 1) - 1) / (r - 1) ≤ r ^ (L + 1) / (r - 1) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  rw [← two_rpow_nat ρ (L + 1)] at hle ⊢; exact hle

/-- The ceiling of the bias logarithm stays within one of the positive part. -/
private theorem ceil_div_log_le (t : ℝ) : (Nat.ceil t : ℝ) ≤ max t 0 + 1 := by
  by_cases ht : 0 ≤ t
  · exact (Nat.ceil_lt_add_one ht).le.trans_eq (by simp [max_eq_left ht])
  · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge ht), Nat.cast_zero]
    linarith [le_max_right t (0 : ℝ)]

/-- The cutoff level makes the bias at most half the tolerance. -/
private theorem bias_of_level (bias : ℕ → ℝ) {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hε : 0 < ε) (hbias : ∀ k, |bias k| ≤ K * (2 : ℝ) ^ (-a * k)) (L : ℕ)
    (hL : L = Nat.ceil (Real.log (2 * K / ε) / (a * Real.log 2))) : |bias L| ≤ ε / 2 := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < a * Real.log 2 := mul_pos ha hlog2
  have harg : 0 < 2 * K / ε := by positivity
  set t := Real.log (2 * K / ε) / (a * Real.log 2)
  have htL : t ≤ (L : ℝ) := by rw [hL]; exact Nat.le_ceil t
  by_cases ht : 0 < t
  · have hlog : Real.log (2 * K / ε) ≤ a * (L : ℝ) * Real.log 2 := by
      calc Real.log (2 * K / ε) ≤ (L : ℝ) * (a * Real.log 2) := (div_le_iff₀ hden).mp htL
        _ = a * (L : ℝ) * Real.log 2 := by ring
    have hbase : 2 * K / ε ≤ (2 : ℝ) ^ (a * (L : ℝ)) := by
      rw [← Real.log_le_log_iff harg (Real.rpow_pos_of_pos htwo _), Real.log_rpow htwo]
      exact hlog
    have hpow : (2 : ℝ) ^ (-a * L) ≤ (2 * K / ε)⁻¹ := by
      rw [neg_mul, Real.rpow_neg htwo.le]
      exact inv_anti₀ harg hbase
    calc |bias L| ≤ K * (2 : ℝ) ^ (-a * L) := hbias L
      _ ≤ K * (2 * K / ε)⁻¹ := mul_le_mul_of_nonneg_left hpow hK.le
      _ = ε / 2 := by field_simp
  · have ht0 : t ≤ 0 := le_of_not_gt ht
    have hlog : Real.log (2 * K / ε) ≤ 0 := by simpa using (div_le_iff₀ hden).mp ht0
    have hle : 2 * K / ε ≤ 1 :=
      (Real.log_le_log_iff harg (by norm_num)).mp (hlog.trans_eq Real.log_one.symm)
    have hKε : K ≤ ε / 2 := by linarith [(div_le_one hε).mp hle]
    rw [hL, Nat.ceil_eq_zero.mpr ht0]
    calc |bias 0| ≤ K * (2 : ℝ) ^ (-a * (0 : ℕ)) := hbias 0
      _ = K := by simp [Real.rpow_zero]
      _ ≤ ε / 2 := hKε

/-- A power of two at the bias cutoff is a constant times a power of `ε`. -/
private theorem two_rpow_level_le {a K ε α : ℝ} (ha : 0 < a) (hK : 0 < K) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hα : 0 ≤ α) {L : ℕ}
    (hL : (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1) :
    (2 : ℝ) ^ (α * L) ≤ (2 : ℝ) ^ α * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  set t := Real.log (2 * K / ε) / (a * Real.log 2)
  have hsplit : (2 : ℝ) ^ (α * (max t 0 + 1)) = (2 : ℝ) ^ (α * max t 0) * (2 : ℝ) ^ α := by
    rw [← Real.rpow_add htwo]; congr 1; ring
  have hbase : (2 : ℝ) ^ (α * max t 0) ≤ max ((2 * K / ε) ^ (α / a)) 1 := by
    by_cases ht : t ≤ 0
    · rw [max_eq_right ht, mul_zero, Real.rpow_zero]
      exact le_max_right _ _
    · have htp : 0 < t := lt_of_not_ge ht
      have harg : 0 < 2 * K / ε := by positivity
      have heq : (2 : ℝ) ^ (α * t) = (2 * K / ε) ^ (α / a) := by
        rw [Real.rpow_def_of_pos htwo, Real.rpow_def_of_pos harg]
        congr 1
        dsimp [t]; field_simp [(mul_pos ha (Real.log_pos one_lt_two)).ne']
      rw [max_eq_left htp.le, heq]
      exact le_max_left _ _
  have hlift : max ((2 * K / ε) ^ (α / a)) 1 ≤
      max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by
    have hdiv : (2 * K / ε) ^ (α / a) = (2 * K) ^ (α / a) * ε ^ (-(α / a)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (mul_pos htwo hK).le (inv_nonneg.mpr hε.le),
        Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
    have hE : 1 ≤ ε ^ (-(α / a)) := by
      rw [Real.rpow_neg hε.le, one_le_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hε _, Real.rpow_le_one hε.le hε1 (div_nonneg hα ha.le)⟩
    exact max_le
      (by rw [hdiv]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le _))
      (hE.trans (le_mul_of_one_le_left (Real.rpow_nonneg hε.le _) (le_max_right _ _)))
  calc (2 : ℝ) ^ (α * L) ≤ (2 : ℝ) ^ (α * (max t 0 + 1)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hL hα)
    _ = (2 : ℝ) ^ (α * max t 0) * (2 : ℝ) ^ α := hsplit
    _ ≤ max ((2 * K / ε) ^ (α / a)) 1 * (2 : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg htwo.le _)
    _ ≤ max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) * (2 : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hlift (Real.rpow_nonneg htwo.le _)
    _ = (2 : ℝ) ^ α * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by ring

/-- Partial geometric sums up to the bias cutoff, measured in powers of `ε`. -/
private theorem sum_two_rpow_le_eps {a α K ε : ℝ} (ha : 0 < a) (hα : 0 < α) (hK : 0 < K)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {L : ℕ}
    (hL : (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1) :
    ∑ j ∈ range (L + 1), (2 : ℝ) ^ (α * j) ≤
      (2 : ℝ) ^ (2 * α) * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) /
        ((2 : ℝ) ^ α - 1) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  refine (sum_two_rpow_le_of_pos hα L).trans ?_
  have hlevel := two_rpow_level_le ha hK hε hε1 hα.le hL
  have hpow : (2 : ℝ) ^ (α * (L + 1 : ℕ)) = (2 : ℝ) ^ (α * L) * (2 : ℝ) ^ α := by
    rw [Nat.cast_succ, ← Real.rpow_add htwo]; congr 1; ring
  rw [hpow]
  have hden : 0 < (2 : ℝ) ^ α - 1 := by
    have h1 : 1 < (2 : ℝ) ^ α := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hα
    linarith
  have hnum : (2 : ℝ) ^ (α * L) * (2 : ℝ) ^ α ≤
      (2 : ℝ) ^ (2 * α) * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by
    calc (2 : ℝ) ^ (α * L) * (2 : ℝ) ^ α
        ≤ ((2 : ℝ) ^ α * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a))) * (2 : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hlevel (Real.rpow_nonneg htwo.le _)
      _ = (2 : ℝ) ^ α * (2 : ℝ) ^ α * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by ring
      _ = (2 : ℝ) ^ (2 * α) * max ((2 * K) ^ (α / a)) 1 * ε ^ (-(α / a)) := by
          rw [← Real.rpow_add htwo, ← two_mul]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- The cutoff index is at most a constant times `|log ε|`. -/
private theorem level_le_log_factor {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hε : 0 < ε)
    (hεe : ε < Real.exp (-1)) {L : ℕ}
    (hL : (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1) :
    (L : ℝ) + 1 ≤ ((|Real.log (2 * K)| + 1) / (a * Real.log 2) + 2) * (-Real.log ε) := by
  set t := Real.log (2 * K / ε) / (a * Real.log 2)
  set M := -Real.log ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < a * Real.log 2 := mul_pos ha hlog2
  have hM : 1 ≤ M := by
    have hlt : Real.log ε < -1 := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log hε hεe
    linarith
  have hsplit : Real.log (2 * K / ε) = Real.log (2 * K) + M := by
    rw [Real.log_div (mul_ne_zero (by norm_num) hK.ne') hε.ne']
    dsimp [M]; ring
  have htmax : max t 0 ≤ (|Real.log (2 * K)| + M) / (a * Real.log 2) := by
    have ht : t = (Real.log (2 * K) + M) / (a * Real.log 2) := by dsimp [t]; rw [hsplit]
    have hle : t ≤ (|Real.log (2 * K)| + M) / (a * Real.log 2) := by
      rw [ht]
      exact div_le_div_of_nonneg_right (add_le_add (le_abs_self _) le_rfl) hden.le
    exact max_le hle (div_nonneg (add_nonneg (abs_nonneg _) (by linarith)) hden.le)
  have hstep : (L : ℝ) + 1 ≤ (|Real.log (2 * K)| + M) / (a * Real.log 2) + 2 := by
    linarith [hL, htmax]
  set A := |Real.log (2 * K)|
  set D := a * Real.log 2
  have hdiff : M * ((A + 1) / D + 2) - ((A + M) / D + 2) = (M - 1) * (A / D + 2) := by
    field_simp [hden.ne']
    ring
  have h0 : 0 ≤ (M - 1) * (A / D + 2) := mul_nonneg (sub_nonneg.mpr hM)
    (add_nonneg (div_nonneg (abs_nonneg _) hden.le) (by norm_num))
  calc (L : ℝ) + 1 ≤ (A + M) / D + 2 := hstep
    _ ≤ (A + M) / D + 2 + (M - 1) * (A / D + 2) := le_add_of_nonneg_right h0
    _ = M * ((A + 1) / D + 2) := by rw [← hdiff]; ring
    _ = ((A + 1) / D + 2) * M := by ring

/-- A less negative power of `ε ∈ (0, 1]` is the smaller one. -/
private theorem eps_rpow_le {ε β γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : β ≤ γ) :
    ε ^ (-β) ≤ ε ^ (-γ) := by
  have hsub : -β = -γ + (γ - β) := by ring
  rw [hsub, Real.rpow_add hε]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hε.le _)
    (Real.rpow_le_one hε.le hε1 (sub_nonneg.mpr hγ))

private theorem eps_le_one {ε : ℝ} (hεe : ε < Real.exp (-1)) : ε ≤ 1 := by
  exact (hεe.trans ((Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)).trans_eq
    Real.exp_zero)).le
private theorem inv_sq_rpow {ε : ℝ} (hε : 0 < ε) : ε⁻¹ ^ 2 = ε ^ (-2 : ℝ) := by
  rw [inv_pow, Real.rpow_neg hε.le, Real.rpow_ofNat]
private theorem log_sq_ge_one {ε : ℝ} (hε : 0 < ε) (hεe : ε < Real.exp (-1)) :
    1 ≤ Real.log ε ^ 2 := by
  have hlt : Real.log ε < -1 := by rw [← Real.log_exp (-1)]; exact Real.log_lt_log hε hεe
  have hsq : 1 ≤ (-Real.log ε) ^ 2 := by nlinarith
  simpa [neg_sq] using hsq

/-- The geometric weight on levels `0` through `L` is positive. -/
private theorem mlmcSigma_pos {ρ : ℝ} (L : ℕ) :
    0 < ∑ j ∈ range (L + 1), (2 : ℝ) ^ (ρ * j) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have h0 : (0 : ℕ) ∈ range (L + 1) := mem_range.mpr (Nat.succ_pos _)
  have hone : (2 : ℝ) ^ (ρ * (0 : ℕ)) = 1 := by simp [Real.rpow_zero]
  have hle : (2 : ℝ) ^ (ρ * (0 : ℕ)) ≤ ∑ j ∈ range (L + 1), (2 : ℝ) ^ (ρ * j) :=
    single_le_sum (f := fun j : ℕ => (2 : ℝ) ^ (ρ * j))
      (fun j _ => (Real.rpow_pos_of_pos htwo (ρ * j)).le) h0
  linarith

/-- Real sample size before ceiling: proportional to `√(v / w)` times the sum of `√(v w)`. -/
private def mlmcSample (b c K ε : ℝ) (L k : ℕ) : ℝ :=
  (4 / ε ^ 2) * (2 : ℝ) ^ ((-(b + c) / 2) * k) *
    (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j))

private theorem mlmcSample_ratio {b c K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (L k : ℕ) :
    (K * (2 : ℝ) ^ (-b * k)) / mlmcSample b c K ε L k =
      (ε ^ 2 / 4) * (2 : ℝ) ^ (((c - b) / 2) * k) /
        ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j) := by
  unfold mlmcSample
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hσ := (mlmcSigma_pos (ρ := (c - b) / 2) L).ne'
  field_simp [hK.ne', hε.ne', hσ, (Real.rpow_pos_of_pos htwo _).ne']
  rw [← Real.rpow_add htwo]; congr 1; ring

private theorem mlmcSample_mul_work {b c K ε : ℝ} (L k : ℕ) :
    mlmcSample b c K ε L k * (K * (2 : ℝ) ^ (c * k)) =
      (4 / ε ^ 2) * (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) *
        (K * (2 : ℝ) ^ (((c - b) / 2) * k)) := by
  unfold mlmcSample
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ ((-(b + c) / 2) * k) * (2 : ℝ) ^ (c * k) =
      (2 : ℝ) ^ (((c - b) / 2) * k) := by
    rw [← Real.rpow_add htwo]; congr 1; ring
  calc (4 / ε ^ 2) * (2 : ℝ) ^ ((-(b + c) / 2) * k) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) * (K * (2 : ℝ) ^ (c * k))
      = (4 / ε ^ 2) * (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) * K *
          ((2 : ℝ) ^ ((-(b + c) / 2) * k) * (2 : ℝ) ^ (c * k)) := by ring
    _ = (4 / ε ^ 2) * (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) *
          (K * (2 : ℝ) ^ (((c - b) / 2) * k)) := by rw [hpow]; ring

private theorem variance_le_quarter {b c K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (V : ℕ → ℝ)
    (hV : ∀ k, 0 ≤ V k ∧ V k ≤ K * (2 : ℝ) ^ (-b * k)) (L : ℕ) (N : Fin (L + 1) → ℕ)
    (hN : ∀ i, N i = max 1 ⌈mlmcSample b c K ε L i⌉₊) :
    ∑ i, V i.val / N i ≤ ε ^ 2 / 4 := by
  have hσ : 0 < ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j) := mlmcSigma_pos L
  have hx : ∀ k, 0 < mlmcSample b c K ε L k := by
    intro k
    unfold mlmcSample
    positivity
  simp_rw [hN]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    V k / ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊)) (L + 1)]
  have hpoint : ∀ k ∈ range (L + 1), V k / ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) ≤
      (K * (2 : ℝ) ^ (-b * k)) / mlmcSample b c K ε L k := by
    intro k _
    have hden : (0 : ℝ) < ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hNk : mlmcSample b c K ε L k ≤ ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈mlmcSample b c K ε L k⌉₊)
    calc V k / ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊)
        ≤ (K * (2 : ℝ) ^ (-b * k)) / ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) :=
          div_le_div_of_nonneg_right (hV k).2 hden.le
      _ ≤ (K * (2 : ℝ) ^ (-b * k)) / mlmcSample b c K ε L k :=
          div_le_div_of_nonneg_left (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _))
            (hx k) hNk
  refine (sum_le_sum hpoint).trans ?_
  simp_rw [mlmcSample_ratio hK hε L]
  have hterm : ∀ k, (ε ^ 2 / 4) * (2 : ℝ) ^ (((c - b) / 2) * k) /
      ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j) =
      ((ε ^ 2 / 4) / ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) *
        (2 : ℝ) ^ (((c - b) / 2) * k) := by
    intro k
    ring
  simp_rw [hterm, ← mul_sum]
  rw [div_mul_cancel₀ _ hσ.ne']

private theorem cost_le_samples (W : ℕ → ℝ) {b c K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hW : ∀ k, 0 ≤ W k ∧ W k ≤ K * (2 : ℝ) ^ (c * k)) (L : ℕ) (N : Fin (L + 1) → ℕ)
    (hN : ∀ i, N i = max 1 ⌈mlmcSample b c K ε L i⌉₊) :
    ∑ i, N i * W i.val ≤
      K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) +
        (4 / ε ^ 2) * (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 := by
  have hσ : 0 < ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j) := mlmcSigma_pos L
  set σ : ℝ := ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)
  have hx : ∀ k, 0 ≤ mlmcSample b c K ε L k := by
    intro k
    exact (by unfold mlmcSample; positivity : 0 < mlmcSample b c K ε L k).le
  have hone : ∀ k, ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) ≤ 1 + mlmcSample b c K ε L k := by
    intro k
    by_cases hk : 1 ≤ ⌈mlmcSample b c K ε L k⌉₊
    · rw [max_eq_right hk, add_comm]
      exact (Nat.ceil_lt_add_one (hx k)).le
    · rw [max_eq_left (le_of_not_ge hk)]
      rw [Nat.cast_one]; exact le_add_of_nonneg_right (hx k)
  have hsum : ∑ i, N i * W i.val =
      ∑ k ∈ range (L + 1), ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) * W k := by
    simp_rw [hN]
    exact Fin.sum_univ_eq_sum_range (fun k =>
      ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) * W k) (L + 1)
  have htail : ∑ k ∈ range (L + 1), mlmcSample b c K ε L k * (K * (2 : ℝ) ^ (c * k)) =
      (4 / ε ^ 2) * (K * σ) ^ 2 := by
    simp_rw [mlmcSample_mul_work, ← mul_sum]
    dsimp [σ]; ring
  calc ∑ i, N i * W i.val
      = ∑ k ∈ range (L + 1), ↑(max 1 ⌈mlmcSample b c K ε L k⌉₊) * W k := hsum
    _ ≤ ∑ k ∈ range (L + 1), (1 + mlmcSample b c K ε L k) * W k :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hone k) (hW k).1
    _ ≤ ∑ k ∈ range (L + 1), (1 + mlmcSample b c K ε L k) * (K * (2 : ℝ) ^ (c * k)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hW k).2 (by linarith [hx k])
    _ = ∑ k ∈ range (L + 1), K * (2 : ℝ) ^ (c * k) +
          ∑ k ∈ range (L + 1), mlmcSample b c K ε L k * (K * (2 : ℝ) ^ (c * k)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ = K * ∑ k ∈ range (L + 1), (2 : ℝ) ^ (c * k) + (4 / ε ^ 2) * (K * σ) ^ 2 := by
        rw [← mul_sum, htail]

private theorem mlmc_allocation (bias V W : ℕ → ℝ) {a b c K ε : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hε : 0 < ε)
    (h : ∀ k, |bias k| ≤ K * (2 : ℝ) ^ (-a * k) ∧ 0 ≤ V k ∧ V k ≤ K * (2 : ℝ) ^ (-b * k) ∧
      0 ≤ W k ∧ W k ≤ K * (2 : ℝ) ^ (c * k)) :
    ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ k, 0 < N k) ∧
      bias L ^ 2 + ∑ k, V k.val / N k < ε ^ 2 ∧
      ∑ k, N k * W k.val ≤
        K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) +
          (4 / ε ^ 2) * (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ∧
      (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1 := by
  set t := Real.log (2 * K / ε) / (a * Real.log 2)
  set L := Nat.ceil t
  have hL : (L : ℝ) ≤ max t 0 + 1 := by simpa [t, L] using ceil_div_log_le t
  let N : Fin (L + 1) → ℕ := fun i => max 1 ⌈mlmcSample b c K ε L (i : ℕ)⌉₊
  have hNdef : ∀ i, N i = max 1 ⌈mlmcSample b c K ε L i⌉₊ := fun _ => rfl
  have hhalf := bias_of_level bias ha hK hε (fun k => (h k).1) L (by simp [L, t])
  have hvar := variance_le_quarter hK hε V (fun k => ⟨(h k).2.1, (h k).2.2.1⟩) L N hNdef
  have hcost := cost_le_samples W hK hε
    (fun k => ⟨(h k).2.2.2.1, (h k).2.2.2.2⟩) L N hNdef
  have hsq : bias L ^ 2 ≤ ε ^ 2 / 4 := by
    calc bias L ^ 2 ≤ (ε / 2) ^ 2 :=
          (sq_le_sq).mpr (by simpa [abs_of_pos (half_pos hε)] using hhalf)
      _ = ε ^ 2 / 4 := by ring
  refine ⟨L, N, fun i => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), ?_, hcost,
    by simpa [t] using hL⟩
  calc bias L ^ 2 + ∑ k, V k.val / N k ≤ ε ^ 2 / 4 + ε ^ 2 / 4 := add_le_add hsq hvar
    _ = ε ^ 2 / 2 := by ring
    _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]

private theorem cost_factor_lt {a b c K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (ha' : min b c / 2 ≤ a) (hlt : c < b) :
    ∃ C > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∀ L : ℕ,
      (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1 →
      K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ≤ C * ε⁻¹ ^ 2 := by
  have hρ : (c - b) / 2 < 0 := div_neg_of_neg_of_pos (sub_lt_zero.mpr hlt) (by norm_num)
  set Cw : ℝ := K * (2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 / ((2 : ℝ) ^ c - 1)
  set Cs : ℝ := 4 * K ^ 2 * (1 - (2 : ℝ) ^ ((c - b) / 2))⁻¹ ^ 2
  have h2c : 1 < (2 : ℝ) ^ c := by
    rw [← Real.rpow_zero 2]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hc
  have hr : (2 : ℝ) ^ ((c - b) / 2) < 1 := by
    rw [← Real.rpow_zero 2]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hρ
  have hC : 0 < Cw + Cs := by
    have hCw : 0 < Cw := by
      apply div_pos
      · exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _))
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      · linarith
    have hCs : 0 < Cs := by
      have hden : 0 < 1 - (2 : ℝ) ^ ((c - b) / 2) := by linarith
      positivity
    linarith
  refine ⟨Cw + Cs, hC, fun ε hε hεe L hL => ?_⟩
  have hε1 : ε ≤ 1 := eps_le_one hεe
  have hca : c / a ≤ 2 := by
    have hc2 : c / 2 ≤ a := by simpa [min_eq_right hlt.le] using ha'
    have h2a : c ≤ 2 * a := by
      rw [mul_comm]; exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc2
    rwa [div_le_iff₀ ha]
  set σ : ℝ := ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)
  have hσ : σ ≤ (1 - (2 : ℝ) ^ ((c - b) / 2))⁻¹ := sum_two_rpow_le_of_neg hρ L
  have hnn : 0 ≤ σ := (mlmcSigma_pos L).le
  have hwork : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤ Cw * ε ^ (-2 : ℝ) := by
    have hsum := sum_two_rpow_le_eps ha hc hK hε hε1 hL
    have hle : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤ Cw * ε ^ (-(c / a)) := by
      calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j)
          ≤ K * ((2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 * ε ^ (-(c / a)) /
              ((2 : ℝ) ^ c - 1)) := mul_le_mul_of_nonneg_left hsum hK.le
        _ = Cw * ε ^ (-(c / a)) := by dsimp [Cw]; ring
    exact hle.trans (mul_le_mul_of_nonneg_left
      (eps_rpow_le hε hε1 hca) (by
        have hden : 0 < (2 : ℝ) ^ c - 1 := by linarith
        apply div_nonneg
        · exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _))
            (le_trans zero_le_one (le_max_right _ _))
        · linarith))
  have hsig : (4 / ε ^ 2) * (K * σ) ^ 2 ≤ Cs * ε ^ (-2 : ℝ) := by
    have hsq : σ ^ 2 ≤ ((1 - (2 : ℝ) ^ ((c - b) / 2))⁻¹) ^ 2 := pow_le_pow_left₀ hnn hσ 2
    calc (4 / ε ^ 2) * (K * σ) ^ 2 = (4 / ε ^ 2) * (K ^ 2 * σ ^ 2) := by rw [mul_pow]
      _ ≤ (4 / ε ^ 2) * (K ^ 2 * ((1 - (2 : ℝ) ^ ((c - b) / 2))⁻¹) ^ 2) := by
          gcongr
      _ = Cs * (ε ^ 2)⁻¹ := by rw [← mul_pow]; dsimp [Cs]; ring
      _ = Cs * ε ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hε.le, Real.rpow_ofNat]
  calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) * (K * σ) ^ 2
      ≤ Cw * ε ^ (-2 : ℝ) + Cs * ε ^ (-2 : ℝ) := add_le_add hwork hsig
    _ = (Cw + Cs) * ε⁻¹ ^ 2 := by rw [← add_mul, inv_sq_rpow hε]

private theorem cost_factor_eq {a b c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hK : 0 < K) (ha' : min b c / 2 ≤ a) (heq : c = b) :
    ∃ C > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∀ L : ℕ,
      (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1 →
      K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ≤
        C * (ε⁻¹ ^ 2 * Real.log ε ^ 2) := by
  have h1b : 1 < (2 : ℝ) ^ b := by
    rw [← Real.rpow_zero 2]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hb
  set C1 : ℝ := (|Real.log (2 * K)| + 1) / (a * Real.log 2) + 2
  set Cw : ℝ := K * (2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 / ((2 : ℝ) ^ c - 1)
  have hC : 0 < 4 * K ^ 2 * C1 ^ 2 + Cw := by
    have hC1 : 0 < C1 := by positivity
    have hCw : 0 ≤ Cw := by
      have hden : 0 < (2 : ℝ) ^ c - 1 := by
        have h1 : 1 < (2 : ℝ) ^ c := by rwa [heq]
        linarith
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _))
          (le_trans zero_le_one (le_max_right _ _))
      · linarith
    positivity
  refine ⟨4 * K ^ 2 * C1 ^ 2 + Cw, hC, fun ε hε hεe L hL => ?_⟩
  have hε1 : ε ≤ 1 := eps_le_one hεe
  have hba : b / a ≤ 2 := by
    have hb2 : b / 2 ≤ a := by simpa [heq, min_self] using ha'
    have : b ≤ 2 * a := by
      rw [mul_comm]; exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hb2
    rwa [div_le_iff₀ ha]
  have hca : c / a ≤ 2 := by simpa [heq] using hba
  have hlog := log_sq_ge_one hε hεe
  have hL1 := level_le_log_factor ha hK hε hεe hL
  have hsq : ((L : ℝ) + 1) ^ 2 ≤ C1 ^ 2 * Real.log ε ^ 2 := by
    have hM : 0 ≤ -Real.log ε := by
      linarith [Real.log_exp (-1), Real.log_lt_log hε hεe]
    have hpow : ((L : ℝ) + 1) ^ 2 ≤ (C1 * -Real.log ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL1 2
    simpa [mul_pow, neg_sq] using hpow
  have hσ : ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j) = (L + 1 : ℝ) := by
    have h0 : (c - b) / 2 = 0 := by rw [heq]; ring
    simp_rw [h0]
    exact sum_two_rpow_of_zero L
  have hsig : (4 / ε ^ 2) *
      (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ≤
      4 * K ^ 2 * C1 ^ 2 * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := by
    rw [hσ, mul_pow]
    calc (4 / ε ^ 2) * (K ^ 2 * ((L : ℝ) + 1) ^ 2)
        ≤ (4 / ε ^ 2) * (K ^ 2 * (C1 ^ 2 * Real.log ε ^ 2)) := by gcongr
      _ = 4 * K ^ 2 * C1 ^ 2 * ((ε ^ 2)⁻¹ * Real.log ε ^ 2) := by ring
      _ = 4 * K ^ 2 * C1 ^ 2 * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := by
          rw [Real.rpow_neg hε.le, Real.rpow_ofNat]
  have hwork : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤
      Cw * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := by
    have hsum := sum_two_rpow_le_eps ha hc hK hε hε1 hL
    have hle : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤ Cw * ε ^ (-(c / a)) := by
      calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j)
          ≤ K * ((2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 * ε ^ (-(c / a)) /
              ((2 : ℝ) ^ c - 1)) := mul_le_mul_of_nonneg_left hsum hK.le
        _ = Cw * ε ^ (-(c / a)) := by dsimp [Cw]; ring
    have hpow : ε ^ (-(c / a)) ≤ ε ^ (-2 : ℝ) := eps_rpow_le hε hε1 hca
    have hCw : 0 ≤ Cw := by
      have hden : 0 < (2 : ℝ) ^ c - 1 := by
        have h1 : 1 < (2 : ℝ) ^ c := by rwa [heq]
        linarith
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _))
          (le_trans zero_le_one (le_max_right _ _))
      · linarith
    calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤ Cw * ε ^ (-2 : ℝ) :=
          hle.trans (mul_le_mul_of_nonneg_left hpow hCw)
      _ ≤ Cw * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg hε.le _) hlog) hCw
  calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2
      ≤ Cw * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) +
          4 * K ^ 2 * C1 ^ 2 * (ε ^ (-2 : ℝ) * Real.log ε ^ 2) := add_le_add hwork hsig
    _ = (4 * K ^ 2 * C1 ^ 2 + Cw) * (ε⁻¹ ^ 2 * Real.log ε ^ 2) := by
        rw [← add_mul, inv_sq_rpow hε]
        ring

private theorem cost_factor_gt {a b c K : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hK : 0 < K) (ha' : min b c / 2 ≤ a) (hgt : b < c) :
    ∃ C > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∀ L : ℕ,
      (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1 →
      K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ≤
        C * ε ^ (-2 - (c - b) / a) := by
  set ρ : ℝ := (c - b) / 2
  have hρ : 0 < ρ := by
    have : 0 < c - b := sub_pos.mpr hgt
    exact div_pos this (by norm_num)
  set Mσ : ℝ := (2 : ℝ) ^ (2 * ρ) * max ((2 * K) ^ (ρ / a)) 1 / ((2 : ℝ) ^ ρ - 1)
  set Cw : ℝ := K * (2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 / ((2 : ℝ) ^ c - 1)
  set Cs : ℝ := 4 * K ^ 2 * Mσ ^ 2
  have hC : 0 < Cs + Cw := by
    have hρ1 : 1 < (2 : ℝ) ^ ρ := by
      rw [← Real.rpow_zero 2]
      exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hρ
    have hM : 0 < Mσ := by
      apply div_pos
      · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      · linarith
    have hCw : 0 < Cw := by
      have h1 : 1 < (2 : ℝ) ^ c := by
        rw [← Real.rpow_zero 2]
        exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hc
      apply div_pos
      · exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _))
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      · linarith
    positivity
  refine ⟨Cs + Cw, hC, fun ε hε hεe L hL => ?_⟩
  have hε1 : ε ≤ 1 := eps_le_one hεe
  have hba : b / a ≤ 2 := by
    have hb2 : b / 2 ≤ a := by simpa [min_eq_left hgt.le] using ha'
    have : b ≤ 2 * a := by
      rw [mul_comm]; exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hb2
    rwa [div_le_iff₀ ha]
  have hγ : c / a ≤ 2 + (c - b) / a := by
    have hb2 : b ≤ 2 * a := (div_le_iff₀ ha).mp hba
    field_simp [ha.ne']
    linarith [hb2]
  set σ : ℝ := ∑ j ∈ range (L + 1), (2 : ℝ) ^ (ρ * j)
  have hσ : σ ≤ Mσ * ε ^ (-(ρ / a)) := by
    have hsum := sum_two_rpow_le_eps ha hρ hK hε hε1 hL
    calc σ ≤ (2 : ℝ) ^ (2 * ρ) * max ((2 * K) ^ (ρ / a)) 1 * ε ^ (-(ρ / a)) /
          ((2 : ℝ) ^ ρ - 1) := by simpa [σ, ρ] using hsum
      _ = Mσ * ε ^ (-(ρ / a)) := by dsimp [Mσ]; ring
  have hnn : 0 ≤ σ := (mlmcSigma_pos L).le
  have hpow : 2 * (ρ / a) = (c - b) / a := by dsimp [ρ]; field_simp
  have hsig : (4 / ε ^ 2) * (K * σ) ^ 2 ≤ Cs * ε ^ (-2 - (c - b) / a) := by
    have hsq : σ ^ 2 ≤ (Mσ * ε ^ (-(ρ / a))) ^ 2 := pow_le_pow_left₀ hnn hσ 2
    calc (4 / ε ^ 2) * (K * σ) ^ 2 = (4 / ε ^ 2) * (K ^ 2 * σ ^ 2) := by rw [mul_pow]
      _ ≤ (4 / ε ^ 2) * (K ^ 2 * (Mσ * ε ^ (-(ρ / a))) ^ 2) := by gcongr
      _ = Cs * ((ε ^ 2)⁻¹ * (ε ^ (-(ρ / a))) ^ 2) := by rw [mul_pow]; dsimp [Cs]; ring
      _ = Cs * (ε ^ (-2 : ℝ) * ε ^ (-(2 * (ρ / a)))) := by
          have hsqε : (ε ^ (-(ρ / a))) ^ 2 = ε ^ (-(2 * (ρ / a))) := by
            rw [pow_two, ← Real.rpow_add hε]; congr 1; ring
          rw [hsqε, Real.rpow_neg hε.le, Real.rpow_neg hε.le, Real.rpow_ofNat]
      _ = Cs * ε ^ (-2 - (c - b) / a) := by rw [hpow, ← Real.rpow_add hε]; congr 1
  have hwork : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤
      Cw * ε ^ (-2 - (c - b) / a) := by
    have hsum := sum_two_rpow_le_eps ha hc hK hε hε1 hL
    have hle : K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) ≤ Cw * ε ^ (-(c / a)) := by
      calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j)
          ≤ K * ((2 : ℝ) ^ (2 * c) * max ((2 * K) ^ (c / a)) 1 * ε ^ (-(c / a)) /
              ((2 : ℝ) ^ c - 1)) := mul_le_mul_of_nonneg_left hsum hK.le
        _ = Cw * ε ^ (-(c / a)) := by dsimp [Cw]; ring
    have hCw : 0 ≤ Cw := by
      have hden : 0 < (2 : ℝ) ^ c - 1 := by
        have h1 : 1 < (2 : ℝ) ^ c := by
          rw [← Real.rpow_zero 2]
          exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hc
        linarith
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _))
          (le_trans zero_le_one (le_max_right _ _))
      · linarith
    have hexp : -(2 + (c - b) / a) = -2 - (c - b) / a := by ring
    exact hle.trans (mul_le_mul_of_nonneg_left ((eps_rpow_le hε hε1 hγ).trans
      (le_of_eq (congrArg (fun t => ε ^ t) hexp))) hCw)
  calc K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2
      ≤ Cw * ε ^ (-2 - (c - b) / a) + Cs * ε ^ (-2 - (c - b) / a) := by
        simpa [σ, ρ] using add_le_add hwork hsig
    _ = (Cs + Cw) * ε ^ (-2 - (c - b) / a) := by rw [← add_mul, add_comm Cw Cs]

private theorem mlmc_cost_factor {a b c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hK : 0 < K) (ha' : min b c / 2 ≤ a) :
    ∃ C > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∀ L : ℕ,
      (L : ℝ) ≤ max (Real.log (2 * K / ε) / (a * Real.log 2)) 0 + 1 →
      K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (c * j) + (4 / ε ^ 2) *
        (K * ∑ j ∈ range (L + 1), (2 : ℝ) ^ (((c - b) / 2) * j)) ^ 2 ≤
        C * (if c < b then ε⁻¹ ^ 2 else if c = b then ε⁻¹ ^ 2 * Real.log ε ^ 2
          else ε ^ (-2 - (c - b) / a)) := by
  by_cases hlt : c < b
  · obtain ⟨C, hC, h⟩ := cost_factor_lt ha hc hK ha' hlt
    exact ⟨C, hC, fun ε hε hεe L hL => by rw [ite_eq_left hlt]; exact h ε hε hεe L hL⟩
  · by_cases heq : c = b
    · obtain ⟨C, hC, h⟩ := cost_factor_eq ha hb hc hK ha' heq
      exact ⟨C, hC, fun ε hε hεe L hL => by
        rw [ite_eq_right hlt, ite_eq_left heq]
        exact h ε hε hεe L hL⟩
    · have hgt : b < c := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      obtain ⟨C, hC, h⟩ := cost_factor_gt ha hc hK ha' hgt
      exact ⟨C, hC, fun ε hε hεe L hL => by
        rw [ite_eq_right hlt, ite_eq_right heq]
        exact h ε hε hεe L hL⟩

/-- **Gap 23.8.** Multilevel sample allocation under bias, variance and work
exponents, with the three standard work regimes. The variance terms are those
of independent level estimates. -/
theorem exists_multilevel_sample_budget (bias V W : ℕ → ℝ) {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K)
    (ha' : min b c / 2 ≤ a)
    (h : ∀ k, |bias k| ≤ K * (2 : ℝ) ^ (-a * k) ∧
      0 ≤ V k ∧ V k ≤ K * (2 : ℝ) ^ (-b * k) ∧ 0 ≤ W k ∧ W k ≤ K * (2 : ℝ) ^ (c * k)) :
    ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ k, 0 < N k) ∧
        bias L ^ 2 + (∑ k, V k.val / N k) < ε ^ 2 ∧
        (∑ k, N k * W k.val) ≤
          C * (if c < b then ε⁻¹ ^ 2 else if c = b then ε⁻¹ ^ 2 * Real.log ε ^ 2
            else ε ^ (-2 - (c - b) / a)) := by
  obtain ⟨C, hC, hfac⟩ := mlmc_cost_factor ha hb hc hK ha'
  refine ⟨C, hC, fun ε hεmem => ?_⟩
  have hε : 0 < ε ∧ ε < Real.exp (-1) := mem_Ioo.mp hεmem
  obtain ⟨L, N, hN, hmse, hcost, hL⟩ := mlmc_allocation bias V W ha hK hε.1 h
  exact ⟨L, N, hN, hmse, hcost.trans (hfac ε hε.1 hε.2 L hL)⟩

end Multilevel

end NASC
