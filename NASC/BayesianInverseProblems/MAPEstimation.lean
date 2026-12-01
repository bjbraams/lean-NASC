/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Maximum a posteriori estimation

Existence and compactness of minimizing sequences for the Cameron–Martin objective.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix Topology

/-- The parallelogram identity controls the diameter of a minimizing sequence once both
images and objective values converge. -/
private theorem exists_subseq_mapEstimator_minimizing {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : E →L[ℝ] X) (hJ : IsCompactOperator J) (Φ : X → ℝ) (hΦ : Continuous Φ)
    {M m : ℝ} (u : ℕ → E) :
    let I := fun x : E ↦ ‖x‖ ^ 2 / 2 + Φ (J x)
    (∀ x, ‖x‖ ^ 2 / 4 + M ≤ I x) →
    (∀ x, m ≤ I x) → Tendsto (fun n ↦ I (u n)) atTop (𝓝 m) →
    ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 y) ∧ I y = m := by
  intro I hcoer hmin hu
  obtain ⟨B, hB⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (Metric.isBounded_range_of_tendsto _ hu)).2
  have hbounded : Bornology.IsBounded (range u) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).2 ⟨2 * Real.sqrt (B - M), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hdist : ‖u n‖ / 2 ≤ Real.sqrt (B - M) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hB (mem_range_self n), hcoer (u n)])
    rw [mem_closedBall_iff_norm, sub_zero]
    linarith only [hdist]
  let J₀ := J.toLinearMap
  have hc : IsCompact (closure (J₀ '' range u)) :=
    IsCompactOperator.isCompact_closure_image_of_bounded (f := J₀) hJ hbounded
  obtain ⟨z, -, φ, hφ, hz⟩ := hc.tendsto_subseq (x := fun n ↦ J (u n))
    (fun n ↦ subset_closure ⟨u n, mem_range_self n, rfl⟩)
  let v := u ∘ φ
  let a (p : ℕ × ℕ) := v p.1
  let b (p : ℕ × ℕ) := v p.2
  let F (p : ℕ × ℕ) := 4 * (I (a p) + I (b p) - 2 * m
    - Φ (J (a p)) - Φ (J (b p)) + 2 * Φ ((1 / 2 : ℝ) • (J (a p) + J (b p))))
  have hF : Tendsto F (atTop ×ˢ atTop) (𝓝 0) := by
    have hI := hu.comp hφ.tendsto_atTop
    have ha : Tendsto (fun p ↦ J (a p)) (atTop ×ˢ atTop) (𝓝 z) := hz.comp tendsto_fst
    have hb : Tendsto (fun p ↦ J (b p)) (atTop ×ˢ atTop) (𝓝 z) := hz.comp tendsto_snd
    have hmid : (1 / 2 : ℝ) • (z + z) = z := by rw [← two_smul ℝ z, smul_smul]; norm_num
    have hmd := (hΦ.continuousAt (x := (1 / 2 : ℝ) • (z + z))).tendsto.comp
      ((ha.add hb).const_smul (1 / 2 : ℝ))
    have hlim : 4 * (m + m - 2 * m - Φ z - Φ z + 2 * Φ z) = 0 := by ring
    have hsum := ((hI.comp tendsto_fst).add (hI.comp tendsto_snd)).sub_const (2 * m)
    have hdiff := (hsum.sub (hΦ.continuousAt.tendsto.comp ha)).sub
      (hΦ.continuousAt.tendsto.comp hb)
    simpa only [F, a, b, v, Function.comp_apply, hmid, hlim] using
      (hdiff.add (hmd.const_mul 2)).const_mul 4
  have hdist (p : ℕ × ℕ) : dist (a p) (b p) ^ 2 ≤ F p := by
    have hm := hmin ((1 / 2 : ℝ) • (a p + b p))
    simp only [I, norm_smul, Real.norm_eq_abs, map_smul, map_add, abs_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
    dsimp only [F, I]
    rw [dist_eq_norm]
    nlinarith only [hm, parallelogram_law_with_norm ℝ (a p) (b p)]
  have hv : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ Real.le_sqrt_of_sq_le (hdist p))
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hF
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr (fun _ ↦ rfl)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
  have hIcont : Continuous I :=
    ((continuous_norm.pow 2).div_const 2).add (hΦ.comp J.continuous)
  exact ⟨φ, y, hφ, hy,
    tendsto_nhds_unique (hIcont.continuousAt.tendsto.comp hy) (hu.comp hφ.tendsto_atTop)⟩

/-- **Gap 22.14.** A continuous, subquadratically bounded potential on the
compactly embedded Cameron--Martin space admits a MAP minimizer. Every
minimizing sequence has a strongly convergent subsequence. -/
theorem exists_mapEstimator_compactEmbedding {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : E →L[ℝ] X) (hJ : IsCompactOperator J)
    (Φ : X → ℝ) (hΦ : Continuous Φ)
    (hlow : ∀ ε > (0 : ℝ), ∃ M, ∀ x, M - ε * ‖x‖ ^ 2 ≤ Φ x) :
    let I := fun x : E ↦ ‖x‖ ^ 2 / 2 + Φ (J x)
    ∃ x : E, (∀ y, I x ≤ I y) ∧ ∀ u : ℕ → E,
      Tendsto (fun n ↦ I (u n)) atTop (𝓝 (I x)) →
      ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 y) ∧ I y = I x := by
  intro I
  have hJpos : 0 < ‖J‖ + 1 := by positivity
  let ε := 1 / (4 * (‖J‖ + 1) ^ 2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨M, hM⟩ := hlow ε hε
  have hcoer (x : E) : ‖x‖ ^ 2 / 4 + M ≤ I x := by
    have h := (J.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hε.le
    rw [mul_pow, ← mul_assoc] at hs
    have he : ε * (‖J‖ + 1) ^ 2 = 1 / 4 := by dsimp only [ε]; field_simp
    rw [he] at hs
    dsimp only [I]
    linarith only [hM (J x), hs]
  let m := sInf (range I)
  have hbdd : BddBelow (range I) := ⟨M, by
    rintro _ ⟨x, rfl⟩
    linarith only [hcoer x, sq_nonneg ‖x‖]⟩
  have hmin (x : E) : m ≤ I x := csInf_le hbdd (mem_range_self x)
  obtain ⟨u, -, hu, huI⟩ := exists_seq_tendsto_sInf (range_nonempty I) hbdd
  choose x hx using huI
  have hxlim : Tendsto (fun n ↦ I (x n)) atTop (𝓝 m) := by
    simpa only [hx] using hu
  obtain ⟨_, y, -, -, hy⟩ :=
    exists_subseq_mapEstimator_minimizing J hJ Φ hΦ x hcoer hmin hxlim
  have hyI : I y = m := hy
  refine ⟨y, fun z ↦ hyI.symm ▸ hmin z, fun w hw ↦ ?_⟩
  rw [hyI] at hw
  obtain ⟨φ, z, hφ, hz, hzmin⟩ :=
    exists_subseq_mapEstimator_minimizing J hJ Φ hΦ w hcoer hmin hw
  exact ⟨φ, z, hφ, hz, hzmin.trans hy.symm⟩

end NASC
