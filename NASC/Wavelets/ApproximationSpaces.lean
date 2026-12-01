/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Support.BestApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Wavelets and approximation spaces

Refinement filters, Daubechies wavelets, and the Jackson--Bernstein characterization of an
approximation space. See gaps 11.15–11.18.

## Main definitions

* `NASC.scaleTranslate`: `φ ↦ φ (2 x - j)`, dilation by two and shift (not normalized).

## Main results

* `NASC.exists_finite_refinementMask`: the finite refinement mask of an orthonormal compactly
  supported scaling function and the even-shift identities `∑ h_l h_{l+2k} = 2 δ_k`.
* `NASC.exists_daubechies_vanishingMoments`: the Daubechies scaling function and wavelet.
* `NASC.bddAbove_approximation_iff_bddAbove_KFunctional`: the Jackson–Bernstein
  characterization of the approximation space `A^α_∞` by the `K`-functional.

The characterization uses near-best approximants on dyadic scales and applies
the Bernstein inequality to their successive differences.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory
open scoped ENNReal

/-- The dilation by two followed by a shift, before $L^2$ normalization. -/
def scaleTranslate (φ : ℝ → ℝ) (j : ℤ) : ℝ → ℝ := fun x ↦ φ (2 * x - j)

/-- The defining formula of `scaleTranslate`. -/
theorem scaleTranslate_apply (φ : ℝ → ℝ) (j : ℤ) (x : ℝ) :
    scaleTranslate φ j x = φ (2 * x - j) := by
  rfl

/-- Translation preserves membership in `L²(ℝ)`. -/
private theorem memLp_comp_sub {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    MemLp (fun x ↦ f (x - t)) 2 volume := by
  simpa [Function.comp_def] using
    hf.comp_measurePreserving (measurePreserving_sub_right volume t)

/-- Dilation by a nonzero constant preserves membership in `L²(ℝ)`. -/
private theorem memLp_comp_mul_left {f : ℝ → ℝ} {c : ℝ} (hf : MemLp f 2 volume)
    (hc : c ≠ 0) : MemLp (fun x ↦ f (c * x)) 2 volume := by
  have hsm : AEStronglyMeasurable (fun x ↦ f (c * x)) volume := by
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    simpa [Function.comp_def, smul_eq_mul] using
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  rw [memLp_two_iff_integrable_sq hsm]
  exact hf.integrable_sq.comp_mul_left' hc

/-- Each half-scale translate of an `L²` function is square-integrable. -/
private theorem memLp_scaleTranslate {φ : ℝ → ℝ} (hL : MemLp φ 2 volume) (j : ℤ) :
    MemLp (scaleTranslate φ j) 2 volume := by
  have hfun : scaleTranslate φ j = fun x ↦ φ (2 * x - (j : ℝ)) := by
    funext x
    exact scaleTranslate_apply φ j x
  rw [hfun]
  exact memLp_comp_mul_left (memLp_comp_sub hL (j : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)

/-- The product of two `L²` functions is integrable. -/
private theorem integrable_mul_of_memLp_two {f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ f x * g x) volume := by
  rw [← memLp_one_iff_integrable]
  exact hf.fun_mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hg

/-- Half-scale integer translates are orthogonal, and each has squared norm `1 / 2`. -/
private theorem integral_scaleTranslate_mul {φ : ℝ → ℝ}
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (j k : ℤ) :
    ∫ x, scaleTranslate φ j x * scaleTranslate φ k x =
      if j = k then (1 / 2 : ℝ) else 0 := by
  have hcomp :
      ∫ x, scaleTranslate φ j x * scaleTranslate φ k x =
        |(2 : ℝ)⁻¹| * ∫ y, φ (y - (j : ℝ)) * φ (y - (k : ℝ)) := by
    simpa [scaleTranslate_apply, smul_eq_mul] using
      Measure.integral_comp_mul_left
        (fun y : ℝ ↦ φ (y - (j : ℝ)) * φ (y - (k : ℝ))) 2
  have habs : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
  have hshift :
      ∫ y, φ (y - (j : ℝ)) * φ (y - (k : ℝ)) =
        ∫ y, φ y * φ (y - ((k - j : ℤ) : ℝ)) := by
    rw [← integral_sub_right_eq_self
        (fun y ↦ φ y * φ (y - ((k - j : ℤ) : ℝ))) (j : ℝ)]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp
    have harg : (y - (j : ℝ)) - ((k - j : ℤ) : ℝ) = y - (k : ℝ) := by
      rw [Int.cast_sub, sub_sub_sub_cancel_right]
    rw [harg]
  have hzero :
      ∫ y, φ y * φ (y - ((k - j : ℤ) : ℝ)) =
        ∫ y, φ (y - (0 : ℤ)) * φ (y - ((k - j : ℤ) : ℝ)) := by
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp
    have hy : y - ((0 : ℤ) : ℝ) = y := by
      rw [Int.cast_zero]
      exact sub_zero y
    rw [hy]
  rw [hcomp, habs, hshift, hzero, horth 0 (k - j)]
  by_cases hjk : j = k
  · have h0 : (0 : ℤ) = k - j := by rw [hjk, sub_self]
    rw [ite_eq_left h0, ite_eq_left hjk, mul_one]
  · have hne : (0 : ℤ) ≠ k - j := by
      intro h0
      exact hjk (eq_of_sub_eq_zero h0.symm).symm
    rw [ite_eq_right hne, ite_eq_right hjk, mul_zero]

/-- A finite linear combination of the half-scale translates `x ↦ φ (2 x - j)`. -/
private def scaleSpan (φ : ℝ → ℝ) (a : ℤ →₀ ℝ) : ℝ → ℝ :=
  fun x ↦ ∑ j ∈ a.support, a j * scaleTranslate φ j x

/-- Every finite half-scale combination of an `L²` function is square-integrable. -/
private theorem memLp_scaleSpan {φ : ℝ → ℝ} (hL : MemLp φ 2 volume) (a : ℤ →₀ ℝ) :
    MemLp (scaleSpan φ a) 2 volume := by
  have hs : scaleSpan φ a =
      fun x ↦ ∑ j ∈ a.support, a j * scaleTranslate φ j x := rfl
  rw [hs]
  refine memLp_finsetSum a.support fun j _ ↦ ?_
  exact (memLp_scaleTranslate hL j).const_mul (a j)

/-- Only finitely many half-scale translates meet a compactly supported function. -/
private theorem finite_support_refinementCoeff (φ : ℝ → ℝ) (hφ : HasCompactSupport φ) :
    (Function.support fun j : ℤ ↦ 2 * ∫ x, φ x * scaleTranslate φ j x).Finite := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine (Set.finite_Icc (⌈-(3 * R)⌉ : ℤ) ⌊3 * R⌋).subset ?_
  intro j hj
  rw [Function.mem_support] at hj
  have habs : |(j : ℝ)| ≤ 3 * R := by
    by_contra hgt
    apply hj
    have hzero : ∀ x, φ x * scaleTranslate φ j x = 0 := by
      intro x
      by_contra hne
      have hxφ : φ x ≠ 0 := (mul_ne_zero_iff.mp hne).1
      have hψ : scaleTranslate φ j x ≠ 0 := (mul_ne_zero_iff.mp hne).2
      have hxmem : x ∈ tsupport φ :=
        subset_tsupport φ (Function.mem_support.mpr hxφ)
      have hymem : 2 * x - (j : ℝ) ∈ tsupport φ :=
        subset_tsupport φ (Function.mem_support.mpr
          (by simpa [scaleTranslate_apply] using hψ))
      have hxR : |x| ≤ R := by
        have hxB : x ∈ Metric.closedBall (0 : ℝ) R := hR hxmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxB
        exact hxB
      have hyR : |2 * x - (j : ℝ)| ≤ R := by
        have hyB : 2 * x - (j : ℝ) ∈ Metric.closedBall (0 : ℝ) R := hR hymem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hyB
        exact hyB
      have htri : |(j : ℝ)| ≤ |2 * x| + |2 * x - (j : ℝ)| := by
        have hcancel : 2 * x - (2 * x - (j : ℝ)) = (j : ℝ) := sub_sub_cancel _ _
        calc
          |(j : ℝ)| = |2 * x - (2 * x - (j : ℝ))| := by
            conv_lhs => rw [← hcancel]
          _ = |2 * x + -(2 * x - (j : ℝ))| := by rw [sub_eq_add_neg]
          _ ≤ |2 * x| + |-(2 * x - (j : ℝ))| := abs_add_le _ _
          _ = |2 * x| + |2 * x - (j : ℝ)| := by rw [abs_neg]
      have hmul : |2 * x| = 2 * |x| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hle : |(j : ℝ)| ≤ 3 * R := by
        rw [hmul] at htri
        linarith [hxR, hyR]
      exact hgt hle
    rw [funext hzero, integral_zero, mul_zero]
  rw [Set.mem_Icc, Int.ceil_le, Int.le_floor]
  exact abs_le.mp habs

/-- An even shift selects one value of a finitely supported mask. -/
private theorem sum_finsupp_evenShift (h : ℤ →₀ ℝ) (j k : ℤ) :
    ∑ m ∈ h.support, h m * (if j = m - 2 * k then (1 : ℝ) else 0) =
      h (j + 2 * k) := by
  have hsum :
      ∑ m ∈ h.support, h m * (if j = m - 2 * k then (1 : ℝ) else 0) =
        ∑ m ∈ h.support, if m = j + 2 * k then h m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmk : m = j + 2 * k
    · have hj : j = m - 2 * k := by
        rw [hmk, add_sub_cancel_right]
      rw [ite_eq_left hj, ite_eq_left hmk, mul_one]
    · have hj : j ≠ m - 2 * k := by
        intro hje
        apply hmk
        rw [hje, sub_add_cancel]
      rw [ite_eq_right hj, ite_eq_right hmk, mul_zero]
  rw [hsum, Finset.sum_ite_eq' h.support (j + 2 * k) fun m ↦ h m]
  by_cases hmem : j + 2 * k ∈ h.support
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- The even-shift autocorrelation of a finitely supported real mask. -/
private theorem sum_finsupp_evenShift_sq (h : ℤ →₀ ℝ) (k : ℤ) :
    ∑ j ∈ h.support, ∑ m ∈ h.support,
        h j * h m * (if j = m - 2 * k then (1 / 2 : ℝ) else 0) =
      (1 / 2) * ∑ j ∈ h.support, h j * h (j + 2 * k) := by
  have hterm : ∀ j m,
      h j * h m * (if j = m - 2 * k then (1 / 2 : ℝ) else 0) =
        (1 / 2) * (h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0)) := by
    intro j m
    by_cases hjm : j = m - 2 * k
    · rw [ite_eq_left hjm, ite_eq_left hjm, mul_one]
      exact mul_comm (h j * h m) (1 / 2)
    · rw [ite_eq_right hjm, ite_eq_right hjm, mul_zero, mul_zero]
  have hinner : ∀ j,
      ∑ m ∈ h.support, h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0) =
        h j * h (j + 2 * k) := by
    intro j
    have hfactor :
        ∑ m ∈ h.support, h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0) =
          h j * ∑ m ∈ h.support,
            h m * (if j = m - 2 * k then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc]
    rw [hfactor, sum_finsupp_evenShift h j k]
  have hpull :
      ∑ j ∈ h.support, ∑ m ∈ h.support,
          h j * h m * (if j = m - 2 * k then (1 / 2 : ℝ) else 0) =
        ∑ j ∈ h.support, ∑ m ∈ h.support,
          (1 / 2) * (h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun m _ ↦ hterm j m
  have hfactor :
      ∑ j ∈ h.support, ∑ m ∈ h.support,
          (1 / 2) * (h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0)) =
        ∑ j ∈ h.support,
          (1 / 2) * ∑ m ∈ h.support,
            h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hpull, hfactor]
  have hcollapse :
      ∑ j ∈ h.support,
          (1 / 2) * ∑ m ∈ h.support,
            h j * h m * (if j = m - 2 * k then (1 : ℝ) else 0) =
        ∑ j ∈ h.support, (1 / 2) * (h j * h (j + 2 * k)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner j]
  rw [hcollapse, ← Finset.mul_sum]

/-- An integer shift of a half-scale translate changes the index by an even step. -/
private theorem scaleTranslate_add (φ : ℝ → ℝ) (m k : ℤ) (x : ℝ) :
    scaleTranslate φ m (x + (k : ℝ)) = scaleTranslate φ (m - 2 * k) x := by
  rw [scaleTranslate_apply, scaleTranslate_apply]
  refine congrArg φ ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, mul_add, ← sub_sub_eq_add_sub]

/-- A finite half-scale combination times its integer translate expands by even shifts. -/
private theorem scaleSpan_mul_add {φ : ℝ → ℝ} (h : ℤ →₀ ℝ) (k : ℤ) (x : ℝ) :
    scaleSpan φ h x * scaleSpan φ h (x + (k : ℝ)) =
      ∑ j ∈ h.support, ∑ m ∈ h.support,
        h j * h m * (scaleTranslate φ j x * scaleTranslate φ (m - 2 * k) x) := by
  have hs : scaleSpan φ h =
      fun y ↦ ∑ j ∈ h.support, h j * scaleTranslate φ j y := rfl
  rw [hs]
  dsimp
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [scaleTranslate_add φ m k x, mul_mul_mul_comm]

/-- The weighted diagonal of a finitely supported mask. -/
private theorem sum_finsupp_diag (h : ℤ →₀ ℝ) (k : ℤ) :
    ∑ j ∈ h.support, h j * (if j = k then (1 / 2 : ℝ) else 0) = h k / 2 := by
  have hsum :
      ∑ j ∈ h.support, h j * (if j = k then (1 / 2 : ℝ) else 0) =
        ∑ j ∈ h.support, if j = k then h j * (1 / 2) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · rw [ite_eq_left hjk, ite_eq_left hjk]
    · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]
  rw [hsum, Finset.sum_ite_eq' h.support k fun j ↦ h j * (1 / 2)]
  by_cases hmem : k ∈ h.support
  · rw [ite_eq_left hmem]
    exact mul_one_div (h k) 2
  · rw [ite_eq_right hmem, Finsupp.notMem_support_iff.mp hmem, zero_div]

/-- The inner product of a finite half-scale combination against one half-scale translate. -/
private theorem integral_scaleSpan_mul_scaleTranslate {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h : ℤ →₀ ℝ) (k : ℤ) :
    ∫ x, scaleSpan φ h x * scaleTranslate φ k x = h k / 2 := by
  have hs : scaleSpan φ h =
      fun x ↦ ∑ j ∈ h.support, h j * scaleTranslate φ j x := rfl
  have hint : ∀ j ∈ h.support, Integrable
      (fun x ↦ h j * (scaleTranslate φ j x * scaleTranslate φ k x)) volume := by
    intro j _
    exact (integrable_mul_of_memLp_two (memLp_scaleTranslate hL j)
      (memLp_scaleTranslate hL k)).const_mul (h j)
  calc
    ∫ x, scaleSpan φ h x * scaleTranslate φ k x
        = ∫ x, ∑ j ∈ h.support, h j * (scaleTranslate φ j x * scaleTranslate φ k x) := by
          rw [hs]
          refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
          dsimp
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact mul_assoc (h j) (scaleTranslate φ j x) (scaleTranslate φ k x)
    _ = ∑ j ∈ h.support, ∫ x, h j * (scaleTranslate φ j x * scaleTranslate φ k x) :=
          integral_finsetSum h.support hint
    _ = ∑ j ∈ h.support, h j * ∫ x, scaleTranslate φ j x * scaleTranslate φ k x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact integral_const_mul (h j)
            (fun x ↦ scaleTranslate φ j x * scaleTranslate φ k x)
    _ = ∑ j ∈ h.support, h j * (if j = k then (1 / 2 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_scaleTranslate_mul horth j k]
    _ = h k / 2 := sum_finsupp_diag h k

/-- The half-scale translates are orthogonal to the error of the orthogonal projection. -/
private theorem integral_sub_scaleSpan_mul_scaleTranslate {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h : ℤ →₀ ℝ) (hh : ∀ j, h j = 2 * ∫ x, φ x * scaleTranslate φ j x) (k : ℤ) :
    ∫ x, (φ x - scaleSpan φ h x) * scaleTranslate φ k x = 0 := by
  have hintφ : Integrable (fun x ↦ φ x * scaleTranslate φ k x) volume :=
    integrable_mul_of_memLp_two hL (memLp_scaleTranslate hL k)
  have hintS : Integrable (fun x ↦ scaleSpan φ h x * scaleTranslate φ k x) volume :=
    integrable_mul_of_memLp_two (memLp_scaleSpan hL h) (memLp_scaleTranslate hL k)
  have hI : ∫ x, φ x * scaleTranslate φ k x = h k / 2 := by
    rw [eq_div_iff_mul_eq (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    exact (hh k).symm
  calc
    ∫ x, (φ x - scaleSpan φ h x) * scaleTranslate φ k x
        = ∫ x, φ x * scaleTranslate φ k x -
            scaleSpan φ h x * scaleTranslate φ k x := by
          refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
          dsimp
          rw [sub_mul]
    _ = (∫ x, φ x * scaleTranslate φ k x) -
          ∫ x, scaleSpan φ h x * scaleTranslate φ k x :=
          integral_sub hintφ hintS
    _ = h k / 2 - h k / 2 :=
          congrArg₂ (fun u v ↦ u - v) hI
            (integral_scaleSpan_mul_scaleTranslate hL horth h k)
    _ = 0 := sub_self _

/-- The projection error is orthogonal to every finite half-scale combination. -/
private theorem integral_sub_scaleSpan_mul_scaleSpan {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h a : ℤ →₀ ℝ) (hh : ∀ j, h j = 2 * ∫ x, φ x * scaleTranslate φ j x) :
    ∫ x, (φ x - scaleSpan φ h x) * scaleSpan φ a x = 0 := by
  have hs : scaleSpan φ a =
      fun x ↦ ∑ j ∈ a.support, a j * scaleTranslate φ j x := rfl
  have hdiff : MemLp (fun x ↦ φ x - scaleSpan φ h x) 2 volume :=
    hL.sub (memLp_scaleSpan hL h)
  have hint : ∀ j ∈ a.support, Integrable (fun x ↦
      a j * ((φ x - scaleSpan φ h x) * scaleTranslate φ j x)) volume := by
    intro j _
    exact (integrable_mul_of_memLp_two hdiff (memLp_scaleTranslate hL j)).const_mul (a j)
  have hpoint : ∀ x, (φ x - scaleSpan φ h x) * scaleSpan φ a x =
      ∑ j ∈ a.support, a j * ((φ x - scaleSpan φ h x) * scaleTranslate φ j x) := by
    intro x
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (φ x - scaleSpan φ h x) * (a j * scaleTranslate φ j x)
          = (φ x - scaleSpan φ h x) * a j * scaleTranslate φ j x := by rw [← mul_assoc]
      _ = a j * (φ x - scaleSpan φ h x) * scaleTranslate φ j x := by
            rw [mul_comm (φ x - scaleSpan φ h x) (a j)]
      _ = a j * ((φ x - scaleSpan φ h x) * scaleTranslate φ j x) := by rw [mul_assoc]
  calc
    ∫ x, (φ x - scaleSpan φ h x) * scaleSpan φ a x
        = ∑ j ∈ a.support,
            ∫ x, a j * ((φ x - scaleSpan φ h x) * scaleTranslate φ j x) := by
          rw [integral_congr_ae (ae_of_all volume hpoint), integral_finsetSum a.support hint]
    _ = ∑ j ∈ a.support,
          a j * ∫ x, (φ x - scaleSpan φ h x) * scaleTranslate φ j x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact integral_const_mul (a j)
            (fun x ↦ (φ x - scaleSpan φ h x) * scaleTranslate φ j x)
    _ = ∑ j ∈ a.support, a j * 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_sub_scaleSpan_mul_scaleTranslate hL horth h hh j]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ mul_zero (a j)

/-- Orthogonal square-integrable summands add their squared integrals. -/
private theorem integral_sq_add_of_integral_mul_eq_zero {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hcross : ∫ x, f x * g x = 0) :
    ∫ x, (f x + g x) ^ 2 = (∫ x, f x ^ 2) + ∫ x, g x ^ 2 := by
  have hfg : Integrable (f * g) volume := integrable_mul_of_memLp_two hf hg
  have h2 : Integrable (fun x ↦ 2 * (f x * g x)) volume := hfg.const_mul 2
  have hf2 : Integrable (fun x ↦ f x ^ 2) volume := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) volume := hg.integrable_sq
  have hsq : ∀ x, (f x + g x) ^ 2 = f x ^ 2 + g x ^ 2 + 2 * (f x * g x) := by
    intro x
    calc
      (f x + g x) ^ 2 = f x ^ 2 + 2 * f x * g x + g x ^ 2 := by rw [add_sq]
      _ = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by rw [mul_assoc 2 (f x) (g x)]
      _ = f x ^ 2 + g x ^ 2 + 2 * (f x * g x) := by
            rw [add_right_comm (f x ^ 2) (2 * (f x * g x)) (g x ^ 2)]
  calc
    ∫ x, (f x + g x) ^ 2
        = ∫ x, f x ^ 2 + g x ^ 2 + 2 * (f x * g x) :=
          integral_congr_ae (ae_of_all volume hsq)
    _ = (∫ x, f x ^ 2 + g x ^ 2) + ∫ x, 2 * (f x * g x) :=
          integral_add (hf2.add hg2) h2
    _ = (∫ x, f x ^ 2) + (∫ x, g x ^ 2) + ∫ x, 2 * (f x * g x) := by
          rw [integral_add hf2 hg2]
    _ = (∫ x, f x ^ 2) + (∫ x, g x ^ 2) + 2 * ∫ x, f x * g x := by
          rw [integral_const_mul 2 (fun x ↦ f x * g x)]
    _ = (∫ x, f x ^ 2) + ∫ x, g x ^ 2 := by rw [hcross, mul_zero, add_zero]

/-- The squared distance to a half-scale combination is at least the squared projection error. -/
private theorem integral_sq_sub_scaleSpan_le {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h a : ℤ →₀ ℝ) (hh : ∀ j, h j = 2 * ∫ x, φ x * scaleTranslate φ j x) :
    ∫ x, (φ x - scaleSpan φ h x) ^ 2 ≤ ∫ x, (φ x - scaleSpan φ a x) ^ 2 := by
  have hdiff : MemLp (fun x ↦ φ x - scaleSpan φ h x) 2 volume :=
    hL.sub (memLp_scaleSpan hL h)
  have hgap : MemLp (fun x ↦ scaleSpan φ h x - scaleSpan φ a x) 2 volume :=
    (memLp_scaleSpan hL h).sub (memLp_scaleSpan hL a)
  have hcross :
      ∫ x, (φ x - scaleSpan φ h x) * (scaleSpan φ h x - scaleSpan φ a x) = 0 := by
    have hint1 := integrable_mul_of_memLp_two hdiff (memLp_scaleSpan hL h)
    have hint2 := integrable_mul_of_memLp_two hdiff (memLp_scaleSpan hL a)
    have h1 := integral_sub_scaleSpan_mul_scaleSpan hL horth h h hh
    have h2 := integral_sub_scaleSpan_mul_scaleSpan hL horth h a hh
    calc
      ∫ x, (φ x - scaleSpan φ h x) * (scaleSpan φ h x - scaleSpan φ a x)
          = ∫ x, (φ x - scaleSpan φ h x) * scaleSpan φ h x -
              (φ x - scaleSpan φ h x) * scaleSpan φ a x := by
            refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
            dsimp
            rw [mul_sub]
      _ = (∫ x, (φ x - scaleSpan φ h x) * scaleSpan φ h x) -
            ∫ x, (φ x - scaleSpan φ h x) * scaleSpan φ a x :=
            integral_sub hint1 hint2
      _ = 0 - 0 := congrArg₂ (fun u v ↦ u - v) h1 h2
      _ = 0 := sub_self (0 : ℝ)
  have hpyth := integral_sq_add_of_integral_mul_eq_zero hdiff hgap hcross
  have heq : ∫ x, (φ x - scaleSpan φ a x) ^ 2 =
      (∫ x, (φ x - scaleSpan φ h x) ^ 2) +
        ∫ x, (scaleSpan φ h x - scaleSpan φ a x) ^ 2 := by
    rw [← hpyth]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    dsimp
    rw [sub_add_sub_cancel (φ x) (scaleSpan φ h x) (scaleSpan φ a x)]
  rw [heq]
  exact le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg _)

/-- Comparing squared integrals compares the `L²` seminorms. -/
private theorem eLpNorm_two_le_of_integral_sq_le {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hle : ∫ x, f x ^ 2 ≤ ∫ x, g x ^ 2) :
    eLpNorm f 2 volume ≤ eLpNorm g 2 volume := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    hg.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ∀ {u : ℝ → ℝ} (x : ℝ), ‖u x‖ ^ (2 : ℝ≥0∞).toReal = u x ^ 2 := by
    intro u x
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hintf : ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal = ∫ x, f x ^ 2 :=
    integral_congr_ae (ae_of_all volume fun x ↦ hsq x)
  have hintg : ∫ x, ‖g x‖ ^ (2 : ℝ≥0∞).toReal = ∫ x, g x ^ 2 :=
    integral_congr_ae (ae_of_all volume fun x ↦ hsq x)
  have hbase : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [hintf]
    exact integral_nonneg fun x ↦ sq_nonneg (f x)
  refine Real.rpow_le_rpow hbase ?_ ?_
  · rw [hintf, hintg]
    exact hle
  · rw [ENNReal.toReal_ofNat]
    exact inv_nonneg.mpr (by norm_num)

/-- An `L²` seminorm strictly below every positive real threshold vanishes. -/
private theorem eLpNorm_eq_zero_of_forall_lt {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hlt : ∀ ε > (0 : ℝ), eLpNorm f 2 volume < ENNReal.ofReal ε) :
    eLpNorm f 2 volume = 0 := by
  have hne : eLpNorm f 2 volume ≠ ∞ := hf.eLpNorm_ne_top
  have hto : (eLpNorm f 2 volume).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hgt
    have hpos : 0 < (eLpNorm f 2 volume).toReal := not_le.mp hgt
    have hlt' : eLpNorm f 2 volume < ENNReal.ofReal (eLpNorm f 2 volume).toReal := hlt _ hpos
    rw [ENNReal.ofReal_toReal hne] at hlt'
    exact lt_irrefl _ hlt'
  rw [← ENNReal.ofReal_toReal hne, hto, ENNReal.ofReal_zero]

/-- Integer orthonormality, written as an inner product against a translate. -/
private theorem integral_translate_orthonormal {φ : ℝ → ℝ}
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0) (k : ℤ) :
    ∫ x, φ x * φ (x + (k : ℝ)) = if k = 0 then 1 else 0 := by
  have h0 := horth 0 (-k)
  have hint :
      ∫ x, φ (x - (0 : ℤ)) * φ (x - ((-k : ℤ) : ℝ)) =
        ∫ x, φ x * φ (x + (k : ℝ)) := by
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    dsimp
    have hx0 : x - ((0 : ℤ) : ℝ) = x := by
      rw [Int.cast_zero]
      exact sub_zero x
    have hxk : x - ((-k : ℤ) : ℝ) = x + (k : ℝ) := by
      rw [Int.cast_neg, sub_neg_eq_add]
    rw [hx0, hxk]
  rw [hint] at h0
  have hif :
      (if (0 : ℤ) = -k then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := by
    by_cases hk0 : k = 0
    · have hze : (0 : ℤ) = -k := by rw [hk0, neg_zero]
      rw [ite_eq_left hze, ite_eq_left hk0]
    · have hne : (0 : ℤ) ≠ -k := by
        intro hze
        exact hk0 (neg_eq_zero.mp hze.symm)
      rw [ite_eq_right hne, ite_eq_right hk0]
  rw [hif] at h0
  exact h0

/-- Every finite mask has the even-shift integral identity of a half-scale combination. -/
private theorem integral_scaleSpan_mul_shift {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h : ℤ →₀ ℝ) (k : ℤ) :
    ∫ x, scaleSpan φ h x * scaleSpan φ h (x + (k : ℝ)) =
      (1 / 2) * ∑ j ∈ h.support, h j * h (j + 2 * k) := by
  have hint : ∀ j ∈ h.support, ∀ m ∈ h.support, Integrable (fun x ↦ h j * h m *
      (scaleTranslate φ j x * scaleTranslate φ (m - 2 * k) x)) volume := by
    intro j _ m _
    exact (integrable_mul_of_memLp_two (memLp_scaleTranslate hL j)
      (memLp_scaleTranslate hL (m - 2 * k))).const_mul (h j * h m)
  have hintInner : ∀ j ∈ h.support, Integrable (fun x ↦ ∑ m ∈ h.support, h j * h m *
      (scaleTranslate φ j x * scaleTranslate φ (m - 2 * k) x)) volume := by
    intro j hj
    exact integrable_finsetSum h.support fun m hm ↦ hint j hj m hm
  calc
    ∫ x, scaleSpan φ h x * scaleSpan φ h (x + (k : ℝ))
        = ∫ x, ∑ j ∈ h.support, ∑ m ∈ h.support, h j * h m *
            (scaleTranslate φ j x * scaleTranslate φ (m - 2 * k) x) :=
          integral_congr_ae (ae_of_all volume fun x ↦ scaleSpan_mul_add h k x)
    _ = ∑ j ∈ h.support, ∑ m ∈ h.support, ∫ x, h j * h m *
          (scaleTranslate φ j x * scaleTranslate φ (m - 2 * k) x) := by
          rw [integral_finsetSum h.support hintInner]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact integral_finsetSum h.support fun m hm ↦ hint j hj m hm
    _ = ∑ j ∈ h.support, ∑ m ∈ h.support,
          h j * h m * (if j = m - 2 * k then (1 / 2 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_const_mul,
            integral_scaleTranslate_mul horth j (m - 2 * k)]
    _ = (1 / 2) * ∑ j ∈ h.support, h j * h (j + 2 * k) := sum_finsupp_evenShift_sq h k

/-- Orthonormality of the scaling function yields the even-shift mask identities. -/
private theorem sum_refinementMask_even {φ : ℝ → ℝ} (hL : MemLp φ 2 volume)
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (h : ℤ →₀ ℝ) (hae : φ =ᵐ[volume] scaleSpan φ h) (k : ℤ) :
    ∑ j ∈ h.support, h j * h (j + 2 * k) = if k = 0 then 2 else 0 := by
  have hshift : (fun x ↦ φ (x + (k : ℝ))) =ᵐ[volume]
      fun x ↦ scaleSpan φ h (x + (k : ℝ)) := by
    simpa [Function.comp_def] using
      (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae_eq_comp hae
  have hprod : (fun x ↦ φ x * φ (x + (k : ℝ))) =ᵐ[volume]
      fun x ↦ scaleSpan φ h x * scaleSpan φ h (x + (k : ℝ)) := hae.mul hshift
  have hhalf : (1 / 2) * ∑ j ∈ h.support, h j * h (j + 2 * k) =
      if k = 0 then 1 else 0 := by
    rw [← integral_scaleSpan_mul_shift hL horth h k, ← integral_congr_ae hprod]
    exact integral_translate_orthonormal horth k
  calc
    ∑ j ∈ h.support, h j * h (j + 2 * k)
        = 2 * ((1 / 2) * ∑ j ∈ h.support, h j * h (j + 2 * k)) := by
          rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    _ = 2 * (if k = 0 then 1 else 0) := by rw [hhalf]
    _ = if k = 0 then 2 else 0 := by
          by_cases hk : k = 0
          · rw [ite_eq_left hk, ite_eq_left hk, mul_one]
          · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]

/-- **Gap 11.15.** A compactly supported square-integrable scaling function whose integer
translates are orthonormal and which lies in the closed span of its half-scale translates
`φ (2 · - j)` has a finite refinement mask and the even-shift quadrature identities.
Orthonormality and the closed span are stated through integrals and `eLpNorm`, which carry
the same content as the corresponding statements in `L²`. -/
theorem exists_finite_refinementMask (φ : ℝ → ℝ) (hφ : HasCompactSupport φ)
    (hL : MemLp φ 2 (volume : Measure ℝ))
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (hspan : ∀ ε > (0 : ℝ), ∃ a : ℤ →₀ ℝ,
      eLpNorm (fun x ↦ φ x - ∑ j ∈ a.support, a j * scaleTranslate φ j x) 2 volume <
        ENNReal.ofReal ε) :
    ∃ h : ℤ →₀ ℝ,
      (∀ᵐ x : ℝ ∂volume, φ x = ∑ j ∈ h.support, h j * scaleTranslate φ j x) ∧
      ∀ k : ℤ, ∑ j ∈ h.support, h j * h (j + 2 * k) = if k = 0 then 2 else 0 := by
  let coeff : ℤ → ℝ := fun j ↦ 2 * ∫ x, φ x * scaleTranslate φ j x
  have hfin : (Function.support coeff).Finite := finite_support_refinementCoeff φ hφ
  let h : ℤ →₀ ℝ := Finsupp.ofSupportFinite coeff hfin
  have hh : ∀ j, h j = 2 * ∫ x, φ x * scaleTranslate φ j x := fun j ↦
    congrFun (Finsupp.ofSupportFinite_coe (f := coeff) (hf := hfin)) j
  have hdiff : MemLp (fun x ↦ φ x - scaleSpan φ h x) 2 volume :=
    hL.sub (memLp_scaleSpan hL h)
  have hsmall : ∀ ε > (0 : ℝ),
      eLpNorm (fun x ↦ φ x - scaleSpan φ h x) 2 volume < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨a, ha⟩ := hspan ε hε
    have hle := integral_sq_sub_scaleSpan_le hL horth h a hh
    have hnorm :=
      eLpNorm_two_le_of_integral_sq_le hdiff (hL.sub (memLp_scaleSpan hL a)) hle
    have ha' :
        eLpNorm (fun x ↦ φ x - scaleSpan φ a x) 2 volume < ENNReal.ofReal ε := by
      simpa [scaleSpan] using ha
    exact hnorm.trans_lt ha'
  have hzero := eLpNorm_eq_zero_of_forall_lt hdiff hsmall
  have hae : φ =ᵐ[volume] scaleSpan φ h := by
    have hae0 := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp hx
  refine ⟨h, ?_, fun k ↦ sum_refinementMask_even hL horth h hae k⟩
  filter_upwards [hae] with x hx
  simpa [scaleSpan] using hx

/-- **Gap 11.16.** The compactly supported Daubechies scaling mask produces a
unit-integral scaling function and a wavelet with the specified vanishing moments. -/
theorem exists_daubechies_vanishingMoments (n : ℕ) (hn : 0 < n) :
    ∃ (h : Fin (2 * n) → ℝ) (φ ψ : ℝ → ℝ),
      Integrable φ ∧ (∫ x, φ x) = 1 ∧
      Function.support φ ⊆ Icc (0 : ℝ) (2 * n - 1) ∧
      Function.support ψ ⊆ Icc (1 - (n : ℝ)) n ∧
      (∀ᵐ x : ℝ ∂volume, φ x = ∑ j, h j * φ (2 * x - j.val)) ∧
      (∀ᵐ x : ℝ ∂volume, ψ x = ∑ j : Fin (2 * n),
        (-1 : ℝ) ^ j.val * h j.rev * φ (2 * x - (j.val : ℝ) - 2 + 2 * n)) ∧
      (∀ j : ℤ, (∫ x : ℝ, φ x * φ (x - j)) = if j = 0 then 1 else 0) ∧
      ∀ k < n, Integrable (fun x : ℝ ↦ x ^ k * ψ x) ∧ (∫ x, x ^ k * ψ x) = 0 := by
  sorry

/-- The `K`-functional for the ambient norm and the sum of the
restricted ambient norm and the prescribed seminorm. -/
private def approximationKFunctional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) (p : Seminorm ℝ Y) (x : E) (t : ℝ) : ℝ :=
  sInf (range (fun y : Y ↦ ‖x - y.val‖ + t * (‖y.val‖ + p y)))

private theorem approximationKFunctional_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (x : E) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    approximationKFunctional Y p x t ≤ ‖x - y.val‖ + t * (‖y.val‖ + p y) := by
  apply csInf_le ?_ (mem_range_self y)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  positivity

/-- The approximation rate gives a sequence of near-best approximants at dyadic indices. -/
private theorem exists_dyadic_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (A : ℕ → Set E) (hA0 : ∀ n, (0 : E) ∈ A n)
    (hY : ∀ n > 0, A n ⊆ Y) {α M : ℝ} (x : E)
    (hM : ∀ n : ℕ, 0 < n → (n : ℝ) ^ α * bestApproximationError (A n) x ≤ M) :
    ∃ y : ℕ → Y, ∀ n, (y n).val ∈ A (2 ^ n) ∧ ‖x - (y n).val‖ ≤
      (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
  have h (n : ℕ) : ∃ y : Y, y.val ∈ A (2 ^ n) ∧ ‖x - y.val‖ ≤
      (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
    have hn : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have hn' : 0 < ((2 : ℝ) ^ n) ^ α := by positivity
    have hM' : ((2 : ℝ) ^ n) ^ α * bestApproximationError (A (2 ^ n)) x ≤ M := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hM (2 ^ n) hn
    have hlt : bestApproximationError (A (2 ^ n)) x < (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ hn', mul_comm]
      exact hM'.trans_lt (lt_add_one _)
    rw [bestApproximationError_eq_infDist, Metric.infDist_lt_iff ⟨0, hA0 _⟩] at hlt
    obtain ⟨z, hz, hdist⟩ := hlt
    exact ⟨⟨z, hY _ hn hz⟩, hz, (by simpa only [dist_eq_norm] using hdist.le)⟩
  exact Classical.axiomOfChoice h

/-- The Bernstein bound controls the seminorm of the difference of adjacent approximants
at the scale of the finer approximant, with a fixed factor from closure under addition. -/
private theorem seminorm_sub_le_dyadic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (A : ℕ → Set E) (hA : Monotone A) (c : ℕ)
    (hadd : ∀ n x y, x ∈ A n → y ∈ A n → x + y ∈ A (c * n))
    (hneg : ∀ n x, x ∈ A n → -x ∈ A n)
    {r α C M : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hB : ∀ n, 0 < n → ∀ x ∈ A n, ∃ y : Y, y.val = x ∧ p y ≤ C * (n : ℝ) ^ r * ‖x‖)
    (x : E) (y : ℕ → Y) (hy : ∀ n, (y n).val ∈ A (2 ^ n) ∧
      ‖x - (y n).val‖ ≤ M * ((2 : ℝ) ^ n) ^ (-α)) (n : ℕ) :
    p (y (n + 1) - y n) ≤
      (C * ((c + 1 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ r * (2 * M)) * ((2 : ℝ) ^ (r - α)) ^ n := by
  let d := (c + 1) * (2 : ℕ) ^ (n + 1)
  have hpow : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hsub : ((y (n + 1) - y n).val : E) ∈ A d := by
    apply hA (show c * (2 : ℕ) ^ (n + 1) ≤ d from Nat.mul_le_mul_right _ (Nat.le_succ c))
    rw [Submodule.coe_sub, sub_eq_add_neg]
    exact hadd _ _ _ (hy (n + 1)).1 (hneg _ _ (hA hpow (hy n).1))
  obtain ⟨z, hz, hzp⟩ := hB d hd _ hsub
  have hza : z = y (n + 1) - y n := Subtype.ext hz
  have hpow' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hpow
  have herr := (hy (n + 1)).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hpow' (neg_nonpos.mpr hα.le)) hM)
  have hdist : ‖(y (n + 1) - y n).val‖ ≤ 2 * M * ((2 : ℝ) ^ n) ^ (-α) := calc
    _ ≤ ‖x - (y (n + 1)).val‖ + ‖x - (y n).val‖ := by
      rw [Submodule.coe_sub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
        dist_comm x (y (n + 1)).val]
      exact dist_triangle _ _ _
    _ ≤ _ := by linarith [add_le_add herr (hy n).2]
  rw [hza] at hzp
  refine hzp.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
  simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), sub_eq_add_neg,
    Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  ring

/-- A dyadic bound for the increments gives a geometric bound for the seminorm. -/
private theorem exists_seminorm_le_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) (y : ℕ → E) {q D : ℝ} (hq : 1 < q) (hD : 0 ≤ D)
    (hstep : ∀ n, p (y (n + 1) - y n) ≤ D * q ^ n) :
    ∃ L ≥ 0, ∀ n, p (y n) ≤ L * q ^ n := by
  let L := p (y 0) + D / (q - 1)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hdiff : D ≤ L * (q - 1) := by
    dsimp only [L]
    rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
    linarith [mul_nonneg (apply_nonneg p (y 0)) (sub_nonneg.mpr hq.le)]
  refine ⟨L, hL, fun n ↦ ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, L]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have hsum : p (y (n + 1)) ≤ p (y n) + p (y (n + 1) - y n) := by
      simpa only [add_comm (y n) (_ - _), sub_add_cancel] using
        map_add_le_add p (y n) (y (n + 1) - y n)
    calc
      _ ≤ L * q ^ n + D * q ^ n := hsum.trans (add_le_add ih (hstep n))
      _ ≤ L * q ^ n + (L * (q - 1)) * q ^ n := by gcongr
      _ = L * q ^ (n + 1) := by rw [pow_succ]; ring

/-- Passing from a geometric sequence of `K`-functional bounds to all
positive parameters. -/
private theorem approximationKFunctional_le_of_geometric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E) (p : Seminorm ℝ Y) (x : E)
    {q β M : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hβ : 0 < β) (hM : 0 ≤ M)
    (hd : ∀ n : ℕ, approximationKFunctional Y p x (q ^ n) ≤ M * (q ^ n) ^ β) :
    ∃ C, ∀ t > 0, t ^ (-β) * approximationKFunctional Y p x t ≤ C := by
  have hmono : MonotoneOn (approximationKFunctional Y p x) (Ici 0) := by
    intro s hs t _ hst
    apply le_csInf (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact (approximationKFunctional_le p x hs y).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hst (by positivity)))
  refine ⟨max ‖x‖ (M * q ^ (-β)), fun t ht ↦ ?_⟩
  by_cases ht₁ : 1 ≤ t
  · have h := approximationKFunctional_le p x ht.le 0
    simp only [Submodule.coe_zero, sub_zero, norm_zero, map_zero, add_zero, mul_zero] at h
    have hpow : t ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁ (neg_nonpos.mpr hβ.le)
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hpow)).trans (le_max_left _ _)
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℕ, q ^ (n + 1) < t ∧ t ≤ q ^ n := by
    have hex := exists_pow_lt_of_lt_one ht hq₁
    have hn₀ : Nat.find hex ≠ 0 := by
      intro hn
      have := Nat.find_spec hex
      rw [hn, pow_zero] at this
      linarith
    refine ⟨Nat.find hex - 1, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn₀)] using Nat.find_spec hex
    · exact le_of_not_gt (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀) (by decide)))
  have hK := (hmono ht.le (show 0 ≤ q ^ n by positivity) hn₂).trans (hd n)
  calc
    _ ≤ t ^ (-β) * (M * (q ^ n) ^ β) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ (q ^ (n + 1)) ^ (-β) * (M * (q ^ n) ^ β) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hn₁.le (by linarith)) (by positivity)
    _ = M * q ^ (-β) := by
      rw [pow_succ, Real.mul_rpow (by positivity) hq.le]
      calc
        _ = M * q ^ (-β) * ((q ^ n) ^ (-β) * (q ^ n) ^ β) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by positivity : 0 < q ^ n), neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := le_max_right _ _

/-- Evaluating the functional at the dyadic approximants gives the geometric parameter bound. -/
private theorem approximationKFunctional_dyadic_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (x : E) (y : ℕ → Y)
    {α r M L : ℝ} (hα : 0 < α) (hr : α < r) (hM : 0 ≤ M)
    (hy : ∀ n : ℕ, ‖x - (y n).val‖ ≤ M * ((2 : ℝ) ^ n) ^ (-α))
    (hp : ∀ n : ℕ, p (y n) ≤ L * ((2 : ℝ) ^ (r - α)) ^ n) (n : ℕ) :
    approximationKFunctional Y p x (((2 : ℝ) ^ (-r)) ^ n) ≤
      (M + (‖x‖ + M) + L) * (((2 : ℝ) ^ (-r)) ^ n) ^ (α / r) := by
  have hr₀ : 0 < r := hα.trans hr
  let t := ((2 : ℝ) ^ (-r)) ^ n
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hr₀.le))
  have hβ₁ : α / r ≤ 1 := (div_le_one₀ hr₀).mpr hr.le
  have htn : t ^ (α / r) = ((2 : ℝ) ^ n) ^ (-α) := by
    dsimp only [t]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity),
      show -r * (α / r) = -α by field_simp]
  have hpt : t * ((2 : ℝ) ^ (r - α)) ^ n = t ^ (α / r) := by
    rw [htn]
    dsimp only [t]
    rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -r + (r - α) = -α by ring, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖(y n).val‖ ≤ ‖x‖ + M := calc
    _ ≤ ‖x‖ + ‖x - (y n).val‖ := by
      rw [← dist_zero_right (y n).val, ← dist_eq_norm, ← dist_zero_right x]
      exact (dist_triangle _ _ _).trans_eq (by rw [dist_comm (y n).val, add_comm])
    _ ≤ _ := add_le_add (le_refl _) ((hy n).trans (mul_le_of_le_one_right hM
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith))))
  refine (approximationKFunctional_le p x ht.le (y n)).trans ?_
  rw [mul_add, ← add_assoc]
  calc
    _ ≤ M * t ^ (α / r) + (‖x‖ + M) * t ^ (α / r) + L * t ^ (α / r) := by
      have he := hy n
      rw [← htn] at he
      apply add_le_add (add_le_add he ?_) ?_
      · exact ((mul_le_mul_of_nonneg_left hnorm ht.le).trans
          (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one ht.le ht₁ hβ₁)
            (by positivity))).trans_eq (mul_comm _ _)
      · exact (mul_le_mul_of_nonneg_left (hp n) ht.le).trans_eq (by rw [← mul_left_comm, hpt])
    _ = _ := by ring

/-- **Gap 11.18.** Jackson and Bernstein inequalities characterize the approximation
space with summability exponent infinity by the real $K$-method. -/
theorem bddAbove_approximation_iff_bddAbove_KFunctional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E) (p : Seminorm ℝ Y)
    (A : ℕ → Set E) (hA : Monotone A) (h₀ : A 0 = {0}) (c : ℕ)
    (hadd : ∀ n x y, x ∈ A n → y ∈ A n → x + y ∈ A (c * n))
    (hscale : ∀ n (a : ℝ) x, x ∈ A n → a • x ∈ A n)
    {r α C : ℝ} (hα : 0 < α) (hr : α < r) (hC : 0 < C)
    (hJ : ∀ (y : Y) n, 0 < n →
      bestApproximationError (A n) y.val ≤ C * (n : ℝ) ^ (-r) * p y)
    (hB : ∀ n, 0 < n → ∀ x ∈ A n, ∃ y : Y, y.val = x ∧ p y ≤ C * (n : ℝ) ^ r * ‖x‖)
    (x : E) :
    BddAbove {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = (n : ℝ) ^ α * bestApproximationError (A n) x} ↔
      BddAbove {s : ℝ | ∃ t > (0 : ℝ),
        s = t ^ (-α / r) * sInf (range (fun y : Y ↦ ‖x - y.val‖ + t * (‖y.val‖ + p y)))} := by
  have hA0 (n : ℕ) : (0 : E) ∈ A n := hA (Nat.zero_le n) (by rw [h₀]; exact mem_singleton 0)
  have hr₀ : 0 < r := hα.trans hr
  constructor
  · rintro ⟨M, hM⟩
    have hM' (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ α * bestApproximationError (A n) x ≤ M :=
      hM ⟨n, hn, rfl⟩
    have hM0 : 0 ≤ M := by
      have hh := hM' 1 one_pos
      rw [bestApproximationError_eq_infDist] at hh
      exact (mul_nonneg (Real.rpow_nonneg (by positivity) _) Metric.infDist_nonneg).trans hh
    have hY (n : ℕ) (hn : 0 < n) : A n ⊆ (Y : Set E) := by
      intro z hz
      obtain ⟨y, rfl, -⟩ := hB n hn z hz
      exact y.property
    have hneg (n : ℕ) (z : E) (hz : z ∈ A n) : -z ∈ A n := by
      simpa only [neg_one_smul] using hscale n (-1) z hz
    obtain ⟨y, hy⟩ := exists_dyadic_approximation A hA0 hY x hM'
    have hstep := seminorm_sub_le_dyadic p A hA c hadd hneg hα hC.le
      (show 0 ≤ M + 1 by positivity) hB x y hy
    obtain ⟨L, hL, hp⟩ := exists_seminorm_le_mul_pow p y
      (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hr)) (by positivity) hstep
    obtain ⟨B, hBnd⟩ := approximationKFunctional_le_of_geometric Y p x
      (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr₀))
      (div_pos hα hr₀) (show 0 ≤ M + 1 + (‖x‖ + (M + 1)) + L by positivity)
      (approximationKFunctional_dyadic_le p x y hα hr (by positivity) (fun n ↦ (hy n).2) hp)
    refine ⟨B, fun s ⟨t, ht, hs⟩ ↦ hs ▸ ?_⟩
    simpa only [neg_div, approximationKFunctional] using hBnd t ht
  · rintro ⟨M, hM⟩
    let D := max 1 C
    have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨D * M, ?_⟩
    rintro s ⟨n, hn, rfl⟩
    let t := (n : ℝ) ^ (-r)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : 0 < t := Real.rpow_pos_of_pos hn' _
    have hK : bestApproximationError (A n) x ≤ D * approximationKFunctional Y p x t := by
      rw [mul_comm, ← div_le_iff₀ hD]
      apply le_csInf (range_nonempty _)
      rintro _ ⟨y, rfl⟩
      rw [div_le_iff₀ hD, mul_comm _ D]
      have htriangle : bestApproximationError (A n) x ≤
          ‖x - y.val‖ + bestApproximationError (A n) y.val := by
        rw [bestApproximationError_eq_infDist, bestApproximationError_eq_infDist,
          ← dist_eq_norm, add_comm]
        exact Metric.infDist_le_infDist_add_dist
      refine htriangle.trans ((add_le_add (le_refl _) (hJ y n hn)).trans ?_)
      have hC' : C ≤ D := le_max_right _ _
      have h₁ : 1 ≤ D := le_max_left _ _
      change ‖x - y.val‖ + C * t * p y ≤ D * (‖x - y.val‖ + t * (‖y.val‖ + p y))
      rw [mul_add, mul_assoc C, ← mul_assoc D t, mul_add (D * t)]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) h₁)
        ((mul_le_mul_of_nonneg_right hC' (by positivity : 0 ≤ t * p y)).trans
          (by rw [← mul_assoc]; exact le_add_of_nonneg_left (by positivity)))
    have hpow : t ^ (-α / r) = (n : ℝ) ^ α := by
      dsimp only [t]
      rw [← Real.rpow_mul hn'.le, show -r * (-α / r) = α by field_simp]
    calc
      _ ≤ (n : ℝ) ^ α * (D * approximationKFunctional Y p x t) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = D * (t ^ (-α / r) * approximationKFunctional Y p x t) := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM ⟨t, ht, rfl⟩) hD.le


end NASC
