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
# Positive definite kernels

Fourier and radial Gram matrices, conditional positive definiteness and interpolation error.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix InnerProductSpace Interval ContDiff

/-- A finite list of distinct vectors admits a direction along which their inner
products are distinct, by the finite union theorem for proper subspaces. -/
theorem exists_injective_inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) (hx : Function.Injective x) :
    ∃ v : E, Function.Injective (fun i ↦ inner ℝ (x i) v) := by
  classical
  let H (ij : Fin n × Fin n) := (innerSL ℝ (x ij.1 - x ij.2)).ker
  let S := (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 ≠ ij.2).image H
  have hS : ⊤ ∉ S := by
    intro h
    obtain ⟨⟨i, j⟩, hij, htop⟩ := Finset.mem_image.mp h
    have hd : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hij).2)
    have hm : x i - x j ∈ H (i, j) := by rw [htop]; exact Submodule.mem_top
    have hz : inner ℝ (x i - x j) (x i - x j) = 0 := LinearMap.mem_ker.mp hm
    exact hd (inner_self_eq_zero.mp hz)
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem hS)
  refine ⟨v, fun i j hij ↦ ?_⟩
  by_contra h
  apply hv
  refine Set.mem_iUnion₂.mpr ⟨H (i, j),
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, ?_⟩
  apply LinearMap.mem_ker.mpr
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left, sub_eq_zero]
    using hij

/-- A step small enough to stay in the open ball and to avoid wrapping the scalar
Fourier phases. -/
private theorem exists_fourier_sample_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin n → ℝ) (v w : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), (∀ i, |δ * t i| < Real.pi) ∧
      ∀ k : Fin n, w + ((k.val : ℝ) * δ) • v ∈ Metric.ball w ε := by
  classical
  let M := ∑ i, |t i|
  let δ := min (ε / (((n : ℝ) + 1) * (‖v‖ + 1))) (Real.pi / (M + 1))
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos Real.pi_pos (by positivity))
  have harg (i : Fin n) : |δ * t i| < Real.pi := by
    have hi : |t i| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i)
    have hp : 0 < M + 1 := by positivity
    rw [abs_mul, abs_of_pos hδ]
    calc
      δ * |t i| ≤ (Real.pi / (M + 1)) * M :=
        mul_le_mul (min_le_right _ _) hi (abs_nonneg _) (by positivity)
      _ < Real.pi := by rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith only [Real.pi_pos]
  have hsample (k : Fin n) : w + ((k.val : ℝ) * δ) • v ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hk : (k.val : ℝ) < (n : ℝ) + 1 := (Nat.cast_lt.mpr k.isLt).trans (lt_add_one _)
    have hprod : (k.val : ℝ) * ‖v‖ < ((n : ℝ) + 1) * (‖v‖ + 1) :=
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg v)).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity))
    calc
      _ = δ * ((k.val : ℝ) * ‖v‖) := by ring
      _ < δ * (((n : ℝ) + 1) * (‖v‖ + 1)) := mul_lt_mul_of_pos_left hprod hδ
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  exact ⟨δ, hδ, harg, hsample⟩

/-- A finite exponential sum with distinct vector frequencies cannot vanish on an open set
unless all of its coefficients vanish. A short line segment with separated scalar frequencies
gives a nonsingular Vandermonde system. -/
theorem eq_zero_of_fourier_sum_eqOn_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    {c : Fin n → ℂ} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ w ∈ U, ∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ)) = 0) :
    c = 0 := by
  classical
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨v, hv⟩ := exists_injective_inner_right x hx
  let t (i : Fin n) := inner ℝ (x i) v
  obtain ⟨δ, hδ, harg, hsample⟩ := exists_fourier_sample_step t v w hε
  let z (i : Fin n) : ℂ := Complex.exp (-Complex.I * (δ * t i : ℝ))
  have hz : Function.Injective z := by
    intro i j hij
    have him (l : Fin n) : (-Complex.I * (δ * t l : ℝ)).im = -(δ * t l) := by simp [Complex.mul_im]
    have hmem (l : Fin n) : (-Complex.I * (δ * t l : ℝ)).im ∈ Ico (-Real.pi) Real.pi := by
      rw [him]
      have ha := abs_lt.mp (harg l)
      exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
    have he := congrArg Complex.im (exp_injOn_im_mem_Ico (hmem i) (hmem j) hij)
    rw [him, him, neg_inj] at he
    exact hv (mul_left_cancel₀ hδ.ne' he)
  let b (i : Fin n) := c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  let A := (Matrix.vandermonde z)ᵀ
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hb : A *ᵥ b = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) (h _ (hball (hsample k)))
    simp only [A, Matrix.transpose_apply, Matrix.vandermonde_apply, b, z, t, ← Complex.exp_nat_mul,
      mul_comm _ (c i * _), mul_assoc, ← Complex.exp_add, inner_add_right, real_inner_smul_right]
    congr 2
    push_cast
    ring
  have hb0 := Matrix.mulVec_injective_of_det_ne_zero hA
    (hb.trans (Matrix.mulVec_zero A).symm)
  funext i
  exact (mul_eq_zero.mp (congrFun hb0 i)).resolve_right (Complex.exp_ne_zero _)
private theorem norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero]
private theorem integral_norm_sq_fourier_sum_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (μ : Measure E) [IsFiniteMeasure μ] (x : Fin n → E) (c : Fin n → ℂ) :
    (∫ w, ‖∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))‖ ^ 2 ∂μ) =
      (∑ i, ∑ j, c i * star (c j) *
        ∫ w, Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ)) ∂μ).re := by
  let a (i : Fin n) (w : E) := c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  let d (i j : Fin n) (w : E) := c i * star (c j) *
    Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ))
  have hterm (i j : Fin n) (w : E) : a i w * star (a j w) = d i j w := by
    simp only [a, d, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, inner_sub_left, Complex.ofReal_sub]
    calc
      _ = c i * starRingEnd ℂ (c j) * (Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ)) *
          Complex.exp (Complex.I * (inner ℝ (x j) w : ℂ))) := by ac_rfl
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        ring_nf
  have hint (i j : Fin n) : Integrable (d i j) μ := by
    have hcont : Continuous (d i j) := by dsimp only [d]; fun_prop
    apply Integrable.mono' (integrable_const (‖c i * star (c j)‖)) hcont.aestronglyMeasurable
    exact ae_of_all _ fun w ↦ by
      simp only [d, norm_mul (c i * star (c j)), norm_exp_neg_I_mul_ofReal, mul_one, le_rfl]
  have hintegral : (∫ w, ∑ i, ∑ j, d i j w ∂μ) = ∑ i, ∑ j, ∫ w, d i j w ∂μ := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  have hpoint (w : E) : (∑ i, ∑ j, d i j w) = (‖∑ i, a i w‖ ^ 2 : ℝ) := by
    simp_rw [← hterm, ← Finset.mul_sum, ← star_sum, ← Finset.sum_mul, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  have hI : (∫ w, (‖∑ i, a i w‖ ^ 2 : ℝ) ∂μ) = (∑ i, ∑ j, c i * star (c j) *
        ∫ w, Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ)) ∂μ).re := by
    have he : (∫ w, ((‖∑ i, a i w‖ ^ 2 : ℝ) : ℂ) ∂μ) = Complex.ofReal (∫ w, ‖∑ i, a i w‖ ^ 2 ∂μ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun w ↦ ‖∑ i, a i w‖ ^ 2)
    rw [← Complex.ofReal_re (∫ w, (‖∑ i, a i w‖ ^ 2 : ℝ) ∂μ), ← he]
    simp only [← hpoint, hintegral, d, integral_const_mul]
  exact hI

/-- **Gap 11.9.** An open subset of the support of the spectral measure forces strict
positivity of finite Fourier Gram forms. -/
theorem fourier_gram_pos_of_spectral_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ μ.support)
    (x : Fin n → E) (hx : Function.Injective x)
    (c : Fin n → ℂ) (hc : c ≠ 0) :
    let Φ := fun z : E ↦
      ∫ w, Complex.exp (-Complex.I * (inner ℝ z w : ℂ)) ∂μ
    0 < (∑ i, ∑ j, c i * star (c j) * Φ (x i - x j)).re := by
  intro Φ
  rw [← integral_norm_sq_fourier_sum_eq μ x c]
  obtain ⟨U, hU, hUne, hUs⟩ := hμ
  let g (w : E) := ∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hb (w : E) : ‖g w‖ ≤ ∑ i, ‖c i‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one, le_rfl]
  have hI : Integrable (fun w ↦ ‖g w‖ ^ 2) μ := by
    apply Integrable.mono' (integrable_const ((∑ i, ‖c i‖) ^ 2))
      ((hg.norm.pow 2).aestronglyMeasurable)
    exact ae_of_all _ fun w ↦ by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using
        pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
  have hnn : 0 ≤ fun w ↦ ‖g w‖ ^ 2 := fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hnn) fun he ↦ hc ?_
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hI).mp he.symm
  have hG : {w | g w = 0} ∈ ae μ := hzero.mono fun w hw ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
  have hsupport := Measure.support_subset_of_isClosed
    (isClosed_eq hg continuous_const) hG
  exact eq_zero_of_fourier_sum_eqOn_open hx hU hUne fun w hw ↦ hsupport (hUs hw)

/-- Integration of a compactly supported radial profile, with support bounded by one. -/
def radialIntegral (p : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioc r 1, t * p t

/-- The defining formula of `radialIntegral`. -/
theorem radialIntegral_apply (p : ℝ → ℝ) (r : ℝ) :
    radialIntegral p r = ∫ t in Ioc r 1, t * p t := by
  rfl

/-- **Gap 11.10.** Wendland's compactly supported radial profiles are strictly
positive definite in the specified Euclidean dimension (at `d = 0` only `n ≤ 1` points are
distinct and `p 0 > 0`). -/
theorem wendland_gram_pos {d n : ℕ} (k : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x)
    (c : Fin n → ℝ) (hc : c ≠ 0) :
    let p := radialIntegral^[k] (fun t : ℝ ↦ (max (1 - t) 0) ^ (d / 2 + k + 1))
    0 < ∑ i, ∑ j, c i * c j * p ‖x i - x j‖ := by
  sorry

/-- Conditional positive semidefiniteness for radial kernels on Euclidean space. -/
def ConditionallyPosSemidefRadial (m d : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ), Function.Injective x →
    (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree < m →
      (∑ i, c i * MvPolynomial.eval (x i).ofLp P) = 0) →
    0 ≤ ∑ i, ∑ j, c i * c j * p (‖x i - x j‖ ^ 2)

/-- The defining property of `ConditionallyPosSemidefRadial`. -/
theorem conditionallyPosSemidefRadial_iff (m d : ℕ) (p : ℝ → ℝ) :
    ConditionallyPosSemidefRadial m d p ↔
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ), Function.Injective x →
        (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree < m →
          (∑ i, c i * MvPolynomial.eval (x i).ofLp P) = 0) →
        0 ≤ ∑ i, ∑ j, c i * c j * p (‖x i - x j‖ ^ 2) := Iff.rfl

/-- **Gap 11.11.** Micchelli's criterion relates dimension-independent conditional
positive semidefiniteness to the alternating derivative signs. -/
theorem conditionallyPosSemidefRadial_iff_derivative_nonneg (p : ℝ → ℝ) (m : ℕ)
    (hc : ContinuousOn p (Ici 0)) (hs : ContDiffOn ℝ ∞ p (Ioi 0)) :
    (∀ d, ConditionallyPosSemidefRadial m d p) ↔
      ∀ j : ℕ, ∀ r > (0 : ℝ), 0 ≤ (-1 : ℝ) ^ (m + j) * iteratedDeriv (m + j) p r := by
  sorry

/-- **Gap 11.13.** The power function is the length of the residual feature vector.
This residual controls the pointwise error of orthogonal kernel interpolation. -/
theorem abs_kernelInterpolation_error_le {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (feature : X → H) {ι : Type*} (sites : ι → X) (u : H) (x : X) :
    let V := Submodule.span ℝ (range (feature ∘ sites))
    let P := V.topologicalClosure.starProjection
    |inner ℝ u (feature x) - inner ℝ (P u) (feature x)| ≤ ‖feature x - P (feature x)‖ * ‖u‖ := by
  dsimp only
  rw [Submodule.inner_starProjection_left_eq_right, ← inner_sub_right]
  exact (abs_real_inner_le_norm u _).trans_eq (mul_comm _ _)

end NASC
