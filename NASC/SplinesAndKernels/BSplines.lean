/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import NASC.Support.Analysis

/-!
# B-splines

Support, partition of unity and the Schoenberg–Whitney collocation criterion.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix InnerProductSpace Interval ContDiff

/-- A normalized B-spline with knot sequence $t$, order $m+1$ and starting index $i$. -/
def bSpline (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | m + 1, i, x =>
    (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x +
      (t (i + m + 2) - x) / (t (i + m + 2) - t (i + 1)) * bSpline t m (i + 1) x

/-- The B-spline of order one is the indicator of the half-open knot interval. -/
theorem bSpline_zero (t : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    bSpline t 0 i x = if t i ≤ x ∧ x < t (i + 1) then 1 else 0 := by
  rfl

/-- The Cox–de Boor recursion (with Lean's convention `a / 0 = 0` at repeated knots). -/
theorem bSpline_succ (t : ℕ → ℝ) (m i : ℕ) (x : ℝ) : bSpline t (m + 1) i x =
      (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x +
        (t (i + m + 2) - x) / (t (i + m + 2) - t (i + 1)) * bSpline t m (i + 1) x := by
  rfl

/-- **Gap 11.2.** B-splines for nondecreasing knots vanish outside their half-open knot
support. -/
theorem bSpline_eq_zero_of_notMem (t : ℕ → ℝ) (ht : Monotone t) (m i : ℕ) {x : ℝ}
    (hx : x ∉ Ico (t i) (t (i + m + 1))) : bSpline t m i x = 0 := by
  induction m generalizing i with
  | zero =>
      simp only [Nat.add_zero, mem_Ico] at hx
      rw [bSpline_zero, ite_eq_right hx]
  | succ m ih =>
      have hright : t (i + m + 1) ≤ t (i + (m + 1) + 1) := ht (by omega)
      have hnot₀ : x ∉ Ico (t i) (t (i + m + 1)) := fun hi ↦ hx ⟨hi.1, hi.2.trans_le hright⟩
      have hnot₁ : x ∉ Ico (t (i + 1)) (t (i + 1 + m + 1)) := by
        rw [show i + 1 + m + 1 = i + (m + 1) + 1 by omega]
        exact fun hi ↦ hx ⟨(ht (Nat.le_succ _)).trans hi.1, hi.2⟩
      rw [bSpline_succ, ih i hnot₀, ih (i + 1) hnot₁, mul_zero, mul_zero, add_zero]

/-- **Gap 11.2.** B-splines for nondecreasing knots are nonnegative. -/
theorem bSpline_nonneg (t : ℕ → ℝ) (ht : Monotone t) (m i : ℕ) (x : ℝ) : 0 ≤ bSpline t m i x := by
  induction m generalizing i with
  | zero =>
      rw [bSpline_zero]
      split <;> norm_num
  | succ m ih =>
      rw [bSpline_succ]
      apply add_nonneg
      · by_cases hi : x ∈ Ico (t i) (t (i + m + 1))
        · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hi.1)
            (sub_nonneg.mpr (ht (by omega)))) (ih i)
        · rw [bSpline_eq_zero_of_notMem t ht m i hi, mul_zero]
      · by_cases hi : x ∈ Ico (t (i + 1)) (t (i + 1 + m + 1))
        · rw [show i + 1 + m + 1 = i + m + 2 by omega] at hi
          exact mul_nonneg (div_nonneg (sub_nonneg.mpr hi.2.le)
            (sub_nonneg.mpr (ht (by omega)))) (ih (i + 1))
        · rw [bSpline_eq_zero_of_notMem t ht m (i + 1) hi, mul_zero]

/-- The first `k` order-one B-splines telescope: their sum at `x` is
`[t 0 ≤ x] - [t k ≤ x]`. -/
theorem sum_range_bSpline_zero (t : ℕ → ℝ) (ht : Monotone t) (x : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, bSpline t 0 i x =
      (if t 0 ≤ x then (1 : ℝ) else 0) - if t k ≤ x then 1 else 0 := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, bSpline_zero]
      by_cases h₁ : t k ≤ x
      · by_cases h₂ : t (k + 1) ≤ x
        · simp only [h₁, h₂, true_and, not_lt.mpr h₂, ite_true, ite_false, add_zero]
        · simp only [h₁, h₂, true_and, lt_of_not_ge h₂, ite_true, ite_false, sub_zero]
          ring
      · have h₂ : ¬t (k + 1) ≤ x := fun h ↦ h₁ ((ht (Nat.le_succ k)).trans h)
        simp only [h₁, h₂, false_and, ite_false, add_zero]

/-- **Gap 11.3.** Curry--Schoenberg partition of unity: for `x ∈ [t m, t n)` the first `n`
B-splines of order `m + 1` (indices `0, …, n - 1`) sum to one. -/
theorem sum_bSpline_eq_one (t : ℕ → ℝ) (ht : Monotone t) {m n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t m) (t n)) :
    ∑ i ∈ Finset.range n, bSpline t m i x = 1 := by
  classical
  induction m with
  | zero =>
      simp only [sum_range_bSpline_zero t ht, hx.1, not_le.mpr hx.2, ite_true, ite_false, sub_zero]
  | succ m ih =>
      let F := fun i : ℕ ↦ (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x
      let G := fun i : ℕ ↦ (t (i + m + 1) - x) / (t (i + m + 1) - t i) * bSpline t m i x
      have hFG (i : ℕ) : F i + G i = bSpline t m i x := by
        dsimp only [F, G]
        by_cases hi : x ∈ Ico (t i) (t (i + m + 1))
        · rw [← add_mul, ← add_div]
          have hnum : x - t i + (t (i + m + 1) - x) = t (i + m + 1) - t i := by ring
          rw [hnum, div_self (sub_ne_zero.mpr (hi.1.trans_lt hi.2).ne'), one_mul]
        · rw [bSpline_eq_zero_of_notMem t ht m i hi, mul_zero, mul_zero, add_zero]
      have hG0 : G 0 = 0 := by
        have hnot : x ∉ Ico (t 0) (t (0 + m + 1)) := by
          intro h
          exact (not_lt.mpr hx.1) (by simpa only [Nat.zero_add] using h.2)
        dsimp only [G]
        rw [bSpline_eq_zero_of_notMem t ht m 0 hnot, mul_zero]
      have hGn : G n = 0 := by
        dsimp only [G]
        rw [bSpline_eq_zero_of_notMem t ht m n (fun h ↦ (not_le.mpr hx.2) h.1), mul_zero]
      have hsum := (Finset.sum_range_succ' G n).symm.trans (Finset.sum_range_succ G n)
      rw [hG0, hGn, add_zero, add_zero] at hsum
      calc
        _ = ∑ i ∈ Finset.range n, (F i + G (i + 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i + 1 + m + 1 = i + m + 2 := by omega
          simp only [bSpline, F, G, hi]
        _ = ∑ i ∈ Finset.range n, (F i + G i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
        _ = ∑ i ∈ Finset.range n, bSpline t m i x := Finset.sum_congr rfl fun i _ ↦ hFG i
        _ = 1 := ih ⟨(ht (Nat.le_succ m)).trans hx.1, hx.2⟩

/-- **Gap 11.4.** Schoenberg--Whitney criterion for nonsingular spline collocation. If a
knot interval `[t i, t (i + m + 1))` is empty, both sides fail (a zero column, and a zero
diagonal entry). -/
theorem det_bSpline_collocation_ne_zero_iff {n : ℕ} (m : ℕ)
    (t : ℕ → ℝ) (ht : Monotone t) (x : Fin n → ℝ) (hx : StrictMono x) :
    (Matrix.of (fun i j : Fin n ↦ bSpline t m j.val (x i))).det ≠ 0 ↔
      ∀ i : Fin n, bSpline t m i.val (x i) ≠ 0 := by
  sorry

end NASC
