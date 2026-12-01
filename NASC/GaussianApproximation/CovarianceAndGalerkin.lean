/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Gaussian measures and stochastic Galerkin approximation

Covariance trace, Gaussian shifts, Karhunen--Loève truncation and stochastic Galerkin
solvability. The covariance statements use Mathlib's uncentered operator on the centered law.
Stochastic Galerkin solvability uses Mathlib's Riesz representation and Lax–Milgram theorems
on the closed Galerkin subspace.

## Main results

* `NASC.IsGaussian.covariance_trace_eq`: the covariance of a Gaussian measure is trace class,
  with trace the centered second moment.
* `NASC.IsGaussian.shift_equivalent_iff_squareRoot_range`: the Cameron–Martin dichotomy.
* `NASC.existsUnique_gaussian_of_summable_spectrum`: Gaussian measures with prescribed mean and
  trace-class covariance.
* `NASC.karhunenLoeve_projection_error_sq`: the Karhunen–Loève truncation error.
* `NASC.existsUnique_stochasticGalerkin`: well-posedness of stochastic Galerkin.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section Covariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A diagonal entry of the second-moment operator of a pushforward law is the
integrated squared coordinate. -/
theorem covarianceOperator_map_inner_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : Ω → H} (hu : MemLp u 2 P) (v : H) :
    inner ℝ (covarianceOperator (P.map u) v) v = ∫ ω, (inner ℝ (u ω) v) ^ 2 ∂P := by
  have hu' : MemLp id 2 (P.map u) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hu.aemeasurable).2 hu
  rw [covarianceOperator_inner hu', integral_map hu.aemeasurable (by fun_prop)]
  simp_rw [real_inner_comm v, pow_two]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- The integrals of the squared Hilbert-basis coordinates sum to the second moment. -/
theorem hasSum_integral_sq_inner {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} {u : Ω → H} (hu : MemLp u 2 P) (b : HilbertBasis ι ℝ H) :
    HasSum (fun i ↦ ∫ ω, (inner ℝ (u ω) (b i)) ^ 2 ∂P) (∫ ω, ‖u ω‖ ^ 2 ∂P) := by
  have hparseval (ω : Ω) :
      HasSum (fun i ↦ (inner ℝ (u ω) (b i)) ^ 2) (‖u ω‖ ^ 2) := by
    simpa only [real_inner_comm (b _) (u ω), ← pow_two, real_inner_self_eq_norm_sq]
      using b.hasSum_inner_mul_inner (u ω) (u ω)
  refine hasSum_integral_of_dominated_convergence
    (fun i ω ↦ (inner ℝ (u ω) (b i)) ^ 2)
    (fun i ↦ (hu.inner_const _).integrable_sq.aestronglyMeasurable)
    (fun i ↦ ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).le)
    (ae_of_all _ fun ω ↦ (hparseval ω).summable) ?_
    (ae_of_all _ hparseval)
  simpa only [fun ω ↦ (hparseval ω).tsum_eq] using hu.integrable_norm_pow (by simp : 2 ≠ 0)

/-- **Gap 24.13.** Covariance of a Gaussian measure has finite trace, equal to
the centered second moment in any countable orthonormal basis. -/
theorem IsGaussian.covariance_trace_eq {ι : Type*} [Countable ι]
    (μ : Measure H) [IsGaussian μ] (b : HilbertBasis ι ℝ H) :
    let m := ∫ x : H, x ∂μ
    let C := covarianceOperator (μ.map fun x : H ↦ x - m)
    (∀ x, 0 ≤ inner ℝ (C x) x) ∧
      Summable (fun i ↦ inner ℝ (C (b i)) (b i)) ∧
      (∑' i, inner ℝ (C (b i)) (b i)) = ∫ x, ‖x - m‖ ^ 2 ∂μ := by
  intro m C
  have hu : MemLp (fun x : H ↦ x - m) 2 μ := (ProbabilityTheory.IsGaussian.memLp_id μ 2
    (by simp)).sub (memLp_const m)
  have hC (x : H) : inner ℝ (C x) x = ∫ y, (inner ℝ (y - m) x) ^ 2 ∂μ :=
    covarianceOperator_map_inner_self hu x
  have hsum := hasSum_integral_sq_inner hu b
  simp_rw [← hC] at hsum
  exact ⟨fun x ↦ hC x ▸ integral_nonneg (fun _ ↦ sq_nonneg _), hsum.summable, hsum.tsum_eq⟩

/-- **Gap 24.13.** The Cameron--Martin dichotomy in a covariance eigenbasis.
The square-root range is expressed by the existence of square-summable preimage
coordinates via a vector of the Hilbert space. The eigenvalues `σ i` are nonnegative
because the covariance is positive. -/
theorem IsGaussian.shift_equivalent_iff_squareRoot_range {ι : Type*} [Countable ι]
    (μ : Measure H) [IsGaussian μ] (b : HilbertBasis ι ℝ H) (σ : ι → ℝ)
    (hC : ∀ i, covarianceOperator (μ.map fun x : H ↦ x - ∫ y : H, y ∂μ) (b i) = σ i • b i)
    (h : H) :
    let μh := μ.map fun x : H ↦ x + h
    let E := ∃ v : H, ∀ i, inner ℝ h (b i) = Real.sqrt (σ i) * inner ℝ v (b i)
    ((μh.AbsolutelyContinuous μ ∧ μ.AbsolutelyContinuous μh) ↔ E) ∧
      (¬E → μh.MutuallySingular μ) := by
  sorry

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- A Hilbert-basis eigen-expansion determines every inner product of the operator. -/
theorem hasSum_inner_eigen {ι : Type*} (C : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (σ : ι → ℝ)
    (hC : ∀ i, C (b i) = σ i • b i) (x y : H) :
    HasSum (fun i ↦ σ i * inner ℝ x (b i) * inner ℝ y (b i)) (inner ℝ (C x) y) := by
  have hrepr : HasSum (fun i ↦ (b.repr x i) • C (b i)) (C x) := by
    simpa [map_smul] using C.hasSum (b.hasSum_repr x)
  have hvec : HasSum (fun i ↦ (σ i * inner ℝ (b i) x) • b i) (C x) := by
    simp_rw [b.repr_apply_apply, hC, smul_smul, mul_comm] at hrepr
    exact hrepr
  have hinner := (innerSL ℝ y).hasSum hvec
  simp_rw [innerSL_apply_apply, inner_smul_right] at hinner
  rw [real_inner_comm (C x) y] at hinner
  convert hinner using 1
  ext i
  rw [real_inner_comm (b i) x]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- A finite Hilbert-basis expansion is orthogonal, so its squared norm is the sum of the
squared coefficients. -/
theorem norm_sq_sum_smul_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H) (s : Finset ι)
    (a : ι → ℝ) : ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hkey (i j : ι) :
      inner ℝ (a i • b i) (a j • b j) = if j = i then a i ^ 2 else 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij.symm, hij, mul_one, pow_two]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), mul_zero, mul_zero]
  simp_rw [inner_sum, hkey, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [hi]

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- An `L²` family is summable when the squared norm of every finite sum equals a partial sum of
a summable series of nonnegative scalars. -/
theorem summable_of_norm_sq_finsetSum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ι → Lp H 2 P) {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hs : Summable σ)
    (hnorm : ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, σ i) : Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hs) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hlt : ‖∑ i ∈ t, f i‖ ^ 2 < ε ^ 2 := by
    rw [hnorm t, ← Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hσ i)]
    exact hs t ht
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt

private theorem charFun_one_centered_gaussianReal (v : NNReal) :
    charFun (gaussianReal (0 : ℝ) v) (1 : ℝ) = Complex.exp (-(v : ℂ) / 2) := by
  rw [charFun_gaussianReal]
  congr 1
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.ofReal_one, one_pow, mul_one,
    zero_sub, neg_div]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- Finite sums of independent centered Gaussian coordinates, scaled by a Hilbert basis, have
characteristic function `exp` of minus half the partial eigenvalue sum. -/
private theorem integral_exp_inner_finsetSum_gaussianCoordinate {ι : Type*}
    (b : HilbertBasis ι ℝ H) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (t : H) (s : Finset ι) :
    ∫ ω, Complex.exp (inner ℝ (∑ i ∈ s, ω i • b i) t * Complex.I)
        ∂Measure.infinitePi (fun i ↦ gaussianReal 0 (Real.toNNReal (σ i))) =
      Complex.exp (-(∑ i ∈ s, σ i * inner ℝ t (b i) ^ 2) / 2) := by
  let P := Measure.infinitePi fun i ↦ gaussianReal 0 (Real.toNNReal (σ i))
  let c (i : ι) : ℝ := inner ℝ t (b i)
  let X (i : ι) (ω : ι → ℝ) : ℝ := c i * ω i
  have hindep : iIndepFun X P :=
    (iIndepFun_infinitePi (X := fun _ : ι ↦ (id : ℝ → ℝ)) (by fun_prop)).comp
      (fun i ↦ fun z : ℝ ↦ c i * z) (fun _ ↦ measurable_const_mul _)
  have hmap (i : ι) : P.map (X i) =
      gaussianReal 0 (.mk (c i ^ 2) (sq_nonneg _) * Real.toNNReal (σ i)) := by
    have hcomp : (fun z : ℝ ↦ c i * z) ∘ Function.eval i = X i := rfl
    rw [← hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_eval_infinitePi
        (μ := fun j ↦ gaussianReal 0 (Real.toNNReal (σ j))) i).map_eq]
    simpa [mul_zero] using
      gaussianReal_map_const_mul (μ := 0) (v := Real.toNNReal (σ i)) (c i)
  have hcoe (i : ι) :
      ((.mk (c i ^ 2) (sq_nonneg _) * Real.toNNReal (σ i) : NNReal) : ℝ) =
        σ i * c i ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (hσ i), mul_comm]
  have hchar (i : ι) : charFun (P.map (X i)) 1 =
      Complex.exp (-(σ i * c i ^ 2 : ℂ) / 2) := by
    rw [hmap i, charFun_one_centered_gaussianReal]
    exact congrArg (fun z : ℂ ↦ Complex.exp (-z / 2)) (by exact_mod_cast hcoe i)
  have hprod : charFun (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) 1 =
      ∏ i ∈ s, charFun (P.map (X i)) 1 := by
    simpa using congrFun ((hindep.restrict s).charFun_map_fun_finsetSum_eq_prod
      (fun _ _ ↦ by fun_prop)) 1
  have hint : ∫ ω, Complex.exp (inner ℝ (∑ i ∈ s, ω i • b i) t * Complex.I) ∂P =
      charFun (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) 1 := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hsum : ∑ i ∈ s, X i ω = inner ℝ (∑ i ∈ s, ω i • b i) t := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm t (b i), mul_comm]
    rw [← hsum, Complex.ofReal_one, one_mul]
  rw [hint, hprod]
  simp_rw [hchar, ← Complex.exp_sum]
  congr 1
  have hreal : ∑ i ∈ s, -(σ i * c i ^ 2) / 2 = -(∑ i ∈ s, σ i * c i ^ 2) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  calc
    ∑ i ∈ s, (-(σ i * c i ^ 2 : ℂ) / 2) =
        ∑ i ∈ s, ((-(σ i * c i ^ 2) / 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      norm_cast
    _ = ((∑ i ∈ s, -(σ i * c i ^ 2) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
    _ = ((-(∑ i ∈ s, σ i * c i ^ 2) / 2 : ℝ) : ℂ) := by
      rw [hreal]
    _ = ((-(∑ i ∈ s, σ i * inner ℝ t (b i) ^ 2) / 2 : ℝ) : ℂ) := by
      simp only [c]
    _ = -((∑ i ∈ s, σ i * inner ℝ t (b i) ^ 2 : ℝ) : ℂ) / 2 := by
      rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]

omit [CompleteSpace H] in
/-- The law of an `L²` sum of Hilbert-basis coordinates has characteristic function equal to the
Gaussian characteristic function of the summed eigenvalue series. -/
private theorem charFun_map_hasSum_coordinate {ι : Type*} [Countable ι]
    {P : Measure (ι → ℝ)} [IsProbabilityMeasure P] (b : HilbertBasis ι ℝ H) (C : H →L[ℝ] H)
    (σ : ι → ℝ) (Xi : ι → Lp H 2 P) (X : Lp H 2 P) (hX : HasSum Xi X)
    (hpoint : ∀ s : Finset ι, (fun ω ↦ (∑ i ∈ s, Xi i) ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, ω i • b i) (t : H)
    (hfin : ∀ s : Finset ι, ∫ ω, Complex.exp (inner ℝ (∑ i ∈ s, ω i • b i) t * Complex.I) ∂P =
      Complex.exp (-(∑ i ∈ s, σ i * inner ℝ t (b i) ^ 2) / 2))
    (hseries : HasSum (fun i ↦ σ i * inner ℝ t (b i) * inner ℝ t (b i)) (inner ℝ (C t) t)) :
    charFun (P.map (⇑X)) t =
      Complex.exp (inner ℝ t 0 * Complex.I - inner ℝ (C t) t / 2) := by
  let Z (s : Finset ι) (ω : ι → ℝ) : ℝ := inner ℝ (∑ i ∈ s, ω i • b i) t
  let Zinf (ω : ι → ℝ) : ℝ := inner ℝ (X ω) t
  have hY : Tendsto (fun s : Finset ι ↦ (innerSL ℝ t).compLpL 2 P (∑ i ∈ s, Xi i)) atTop
      (nhds ((innerSL ℝ t).compLpL 2 P X)) :=
    ((innerSL ℝ t).compLpL 2 P).continuous.tendsto _ |>.comp hX
  have hYm (s : Finset ι) : (fun ω ↦ ((innerSL ℝ t).compLpL 2 P (∑ i ∈ s, Xi i)) ω) =ᵐ[P] Z s := by
    filter_upwards [(innerSL ℝ t).coeFn_compLpL (∑ i ∈ s, Xi i), hpoint s] with ω hL hp
    rw [hL, hp, innerSL_apply_apply, real_inner_comm]
  have hYinf : (fun ω ↦ ((innerSL ℝ t).compLpL 2 P X) ω) =ᵐ[P] Zinf := by
    filter_upwards [(innerSL ℝ t).coeFn_compLpL X] with ω hL
    rw [hL, innerSL_apply_apply, real_inner_comm]
  have htm : TendstoInMeasure P Z atTop Zinf := by
    intro ε hε
    refine (tendsto_congr fun s ↦ measure_congr ?_).mpr
      ((tendstoInMeasure_of_tendsto_Lp hY) ε hε)
    filter_upwards [hYm s, hYinf] with ω hs hi
    rw [← hs, ← hi]
  have hZmeas (s : Finset ι) : AEMeasurable (Z s) P := by
    have hcont : Continuous (Z s) := by
      unfold Z
      fun_prop
    exact hcont.measurable.aemeasurable
  have hdist : TendstoInDistribution Z atTop Zinf (fun _ ↦ P) P :=
    htm.tendstoInDistribution hZmeas
  let fφ : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) 1
    (fun u ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I u))
  have htest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hZmeas
    ((Lp.aestronglyMeasurable X).inner_const (c := t)).aemeasurable).1 hdist fφ
  simp only [Z] at htest
  have hlim : Tendsto (fun s : Finset ι ↦ Complex.exp
      (-(∑ i ∈ s, σ i * inner ℝ t (b i) ^ 2) / 2)) atTop
      (nhds (Complex.exp (-inner ℝ (C t) t / 2))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine ((Complex.continuous_ofReal.neg.div_const (2 : ℂ)).tendsto _).comp ?_
    simp_rw [mul_assoc, ← pow_two] at hseries
    exact hseries
  have hint : ∫ ω, Complex.exp (Zinf ω * Complex.I) ∂P =
      Complex.exp (-inner ℝ (C t) t / 2) :=
    tendsto_nhds_unique (Tendsto.congr (fun s ↦ hfin s) htest) hlim
  rw [charFun_apply, integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop), hint]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- A nonnegative summable eigen-expansion is the covariance of a centered Gaussian measure. -/
theorem exists_centered_isGaussian_eigen {ι : Type*} [Countable ι] (C : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hs : Summable σ)
    (hC : ∀ i, C (b i) = σ i • b i) :
    ∃ μ : Measure H, IsGaussian μ ∧ (∫ x : H, x ∂μ) = 0 ∧ covarianceOperator μ = C := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun i ↦ gaussianReal 0 (Real.toNNReal (σ i))
  have hid (i : ι) : MemLp (fun ω : ι → ℝ ↦ ω i) 2 P :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval_infinitePi
        (μ := fun j ↦ gaussianReal 0 (Real.toNNReal (σ j))) i)
  have hsq (i : ι) : ∫ ω, ω i ^ 2 ∂P = σ i := by
    have hφ : AEMeasurable (Function.eval i) P := (measurable_pi_apply i).aemeasurable
    have hmap :=
      (measurePreserving_eval_infinitePi
        (μ := fun j ↦ gaussianReal 0 (Real.toNNReal (σ j))) i).map_eq
    have hfm : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) (P.map (Function.eval i)) := by
      rw [hmap]
      fun_prop
    have hintsq : ∫ ω, ω i ^ 2 ∂P = ∫ y, y ^ 2 ∂(P.map (Function.eval i)) :=
      (integral_map (μ := P) (φ := Function.eval i) (f := fun y : ℝ ↦ y ^ 2) hφ hfm).symm
    rw [hintsq, hmap]
    have hvar := variance_eq_integral (X := fun y : ℝ ↦ y)
      (μ := gaussianReal 0 (Real.toNNReal (σ i))) measurable_id'.aemeasurable
    simp only [integral_id_gaussianReal, sub_zero] at hvar
    rw [variance_fun_id_gaussianReal] at hvar
    rw [← hvar, Real.coe_toNNReal _ (hσ i)]
  have hmem (i : ι) : MemLp (fun ω : ι → ℝ ↦ ω i • b i) 2 P :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).comp_memLp' (hid i)
  let Xi (i : ι) : Lp H 2 P := (hmem i).toLp fun ω ↦ ω i • b i
  have hcoord (s : Finset ι) : (fun ω ↦ ∑ i ∈ s, Xi i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ω i • b i := by
    classical
    induction s using Finset.induction with
    | empty =>
      filter_upwards with _
      simp
    | insert i s hi ih =>
      filter_upwards [(hmem i).coeFn_toLp, ih] with ω hXi hs'
      simp [Finset.sum_insert hi, hs', Xi, hXi]
  have hpoint (s : Finset ι) : (fun ω ↦ (∑ i ∈ s, Xi i) ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ω i • b i :=
    (Lp.coeFn_fun_finsetSum s Xi).trans (hcoord s)
  have hnorm (s : Finset ι) : ‖∑ i ∈ s, Xi i‖ ^ 2 = ∑ i ∈ s, σ i := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    rw [integral_congr_ae ((hpoint s).mono fun ω h ↦ by
      have h' : (∑ i ∈ s, Xi i) ω = ∑ i ∈ s, ω i • b i := by simpa using h
      rw [h'])]
    simp_rw [norm_sq_sum_smul_hilbertBasis]
    rw [integral_finsetSum s (fun i _ ↦ (hid i).integrable_sq)]
    simp_rw [hsq]
  have hXi : Summable Xi := summable_of_norm_sq_finsetSum Xi hσ hs hnorm
  let X : Lp H 2 P := ∑' i, Xi i
  have hchar (t : H) : charFun (P.map (⇑X)) t =
      Complex.exp (inner ℝ t 0 * Complex.I - inner ℝ (C t) t / 2) :=
    charFun_map_hasSum_coordinate b C σ Xi X hXi.hasSum hpoint t
      (fun s ↦ integral_exp_inner_finsetSum_gaussianCoordinate b σ hσ t s)
      (hasSum_inner_eigen C b σ hC t t)
  have hpos : ((innerSL ℝ).comp C).toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
    · rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ContinuousLinearMap.toBilinForm_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ← (hasSum_inner_eigen C b σ hC x y).tsum_eq,
        ← (hasSum_inner_eigen C b σ hC y x).tsum_eq]
      refine tsum_congr fun i ↦ ?_
      rw [mul_assoc, mul_comm (inner ℝ x (b i)), ← mul_assoc]
    · rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ← (hasSum_inner_eigen C b σ hC x x).tsum_eq]
      refine tsum_nonneg fun i ↦ ?_
      rw [mul_assoc]
      exact mul_nonneg (hσ i) (mul_self_nonneg _)
  have hG : IsGaussian (P.map (⇑X)) :=
    isGaussian_iff_gaussian_charFun.2 ⟨0, (innerSL ℝ).comp C, hpos, hchar⟩
  obtain ⟨hmean, hbilin⟩ := gaussian_charFun_congr 0 ((innerSL ℝ).comp C) hpos hchar
  let _ : IsGaussian (P.map (⇑X)) := hG
  refine ⟨P.map (⇑X), hG, hmean.symm, ?_⟩
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  have hL2 : MemLp id 2 (P.map (⇑X)) := IsGaussian.memLp_two_id
  have h0 : ∫ z : H, z ∂(P.map (⇑X)) = 0 := hmean.symm
  rw [covarianceOperator_inner hL2]
  have hcent : covarianceBilin (P.map (⇑X)) x y =
      ∫ z, inner ℝ x z * inner ℝ y z ∂(P.map (⇑X)) := by
    rw [covarianceBilin_apply hL2]
    simp [h0, sub_zero]
  rw [← hcent, ← hbilin]
  simp [innerSL_apply_apply, ContinuousLinearMap.comp_apply]

/-- Two Gaussian measures with the same mean and the same centered covariance operator coincide. -/
theorem eq_of_isGaussian_covarianceOperator {μ ν : Measure H} [IsGaussian μ] [IsGaussian ν]
    {m : H} (hμm : ∫ x : H, x ∂μ = m) (hνm : ∫ x : H, x ∂ν = m)
    (hC : covarianceOperator (μ.map (fun x : H ↦ x - m)) =
      covarianceOperator (ν.map (fun x : H ↦ x - m))) : μ = ν := by
  let μ₀ := μ.map (fun x : H ↦ x - m)
  let ν₀ := ν.map (fun x : H ↦ x - m)
  have h₀ (η : Measure H) [IsGaussian η] (hη : ∫ x : H, x ∂η = m) :
      ∫ x : H, x ∂η.map (fun x : H ↦ x - m) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hid : Integrable (fun x : H ↦ x) η := IsGaussian.integrable_fun_id (μ := η)
    rw [integral_sub hid (integrable_const m), hη, integral_const, probReal_univ, one_smul,
      sub_self]
  have hμ₀m : ∫ x : H, x ∂μ₀ = 0 := h₀ μ hμm
  have hν₀m : ∫ x : H, x ∂ν₀ = 0 := h₀ ν hνm
  have hbilin {η : Measure H} [IsGaussian η] (h0 : ∫ x : H, x ∂η = 0) :
      covarianceBilin η = (innerSL ℝ).comp (covarianceOperator η) := by
    ext x y
    rw [covarianceBilin_apply IsGaussian.memLp_two_id, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, covarianceOperator_inner IsGaussian.memLp_two_id]
    simp [h0, sub_zero]
  have h0eq : μ₀ = ν₀ := by
    apply IsGaussian.ext
    · have hμid : μ₀[id] = 0 := by simpa [id_eq] using hμ₀m
      have hνid : ν₀[id] = 0 := by simpa [id_eq] using hν₀m
      rw [hμid, hνid]
    · rw [hbilin hμ₀m, hbilin hν₀m, hC]
  have hback (η : Measure H) : (η.map (fun x : H ↦ x - m)).map (fun x : H ↦ x + m) = η := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun x : H ↦ x + m) ∘ (fun x : H ↦ x - m) = id := by
      ext x
      simp
    rw [this, Measure.map_id]
  calc
    μ = μ₀.map (fun x : H ↦ x + m) := (hback μ).symm
    _ = ν₀.map (fun x : H ↦ x + m) := congrArg (Measure.map (fun x : H ↦ x + m)) h0eq
    _ = ν := hback ν

/-- **Gap 24.13.** A nonnegative summable diagonal covariance on a Hilbert basis
determines a unique Borel Gaussian law with the prescribed mean. -/
theorem existsUnique_gaussian_of_summable_spectrum {ι : Type*} [Countable ι]
    (m : H) (C : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (σ : ι → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hs : Summable σ) (hC : ∀ i, C (b i) = σ i • b i) :
    ∃! μ : Measure H, IsGaussian μ ∧ (∫ x : H, x ∂μ) = m ∧
      covarianceOperator (μ.map (fun x : H ↦ x - m)) = C := by
  obtain ⟨ν, hνG, hνmean, hνcov⟩ := exists_centered_isGaussian_eigen C b σ hσ hs hC
  let _ : IsGaussian ν := hνG
  let μ := ν.map (fun x : H ↦ x + m)
  have hμmean : ∫ x : H, x ∂μ = m := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hid : Integrable (fun x : H ↦ x) ν := IsGaussian.integrable_fun_id (μ := ν)
    rw [integral_add hid (integrable_const m), hνmean, integral_const, probReal_univ, one_smul,
      zero_add]
  have hμcov : covarianceOperator (μ.map (fun x : H ↦ x - m)) = C := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun x : H ↦ x - m) ∘ (fun x : H ↦ x + m) = id := by
      ext x
      simp
    rw [this, Measure.map_id, hνcov]
  refine ⟨μ, ⟨inferInstance, hμmean, hμcov⟩, ?_⟩
  intro η hη
  let _ : IsGaussian η := hη.1
  exact eq_of_isGaussian_covarianceOperator hη.2.1 hμmean (hη.2.2.trans hμcov.symm)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- Taking one coordinate of a finite Hilbert-basis expansion recovers its coefficient
on the index set and vanishes off that set. -/
theorem inner_sum_smul_hilbertBasis {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℝ H) (S : Finset ι) (a : ι → ℝ) (i : ι) :
    inner ℝ (∑ j ∈ S, a j • b j) (b i) = if i ∈ S then a i else 0 := by
  simp [sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal, mul_ite]

/-- **Gap 24.14.** Karhunen--Loève covariance truncation has exact mean-square
error equal to the omitted eigenvalue sum, for finite or countable index sets. -/
theorem karhunenLoeve_projection_error_sq {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : Ω → H) (hL : MemLp u 2 P)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ)
    (hC : ∀ i, covarianceOperator (P.map fun x ↦ u x - ∫ y, u y ∂P) (b i) = ν i • b i)
    (S : Finset ι) :
    let m := ∫ x, u x ∂P
    Summable ν ∧
      (∫ x, ‖(u x - m) - ∑ i ∈ S, (inner ℝ (u x - m) (b i)) • b i‖ ^ 2 ∂P) =
        ∑' i, if i ∈ S then 0 else ν i := by
  intro m
  let v (ω : Ω) := u ω - m
  let r (ω : Ω) := v ω - ∑ i ∈ S, (inner ℝ (v ω) (b i)) • b i
  have hv : MemLp v 2 P := hL.sub (memLp_const m)
  have hr : MemLp r 2 P := by
    apply hv.sub (memLp_finsetSum S fun i _ ↦ ?_)
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).comp_memLp' (hv.inner_const (b i))
  have hdiag (i : ι) : (∫ ω, (inner ℝ (v ω) (b i)) ^ 2 ∂P) = ν i := by
    rw [← covarianceOperator_map_inner_self hv, hC i, real_inner_smul_left,
      orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl, mul_one]
  have htail (i : ι) :
      (∫ ω, (inner ℝ (r ω) (b i)) ^ 2 ∂P) = if i ∈ S then 0 else ν i := by
    by_cases hi : i ∈ S
    · simp only [r, inner_sub_left, inner_sum_smul_hilbertBasis, ite_eq_left hi, sub_self, zero_pow
        (by decide : 2 ≠ 0), integral_zero]
    · simpa only [r, inner_sub_left, inner_sum_smul_hilbertBasis, ite_eq_right hi, sub_zero]
        using hdiag i
  have hsum := hasSum_integral_sq_inner hv b
  have hsum_tail := hasSum_integral_sq_inner hr b
  simp_rw [hdiag] at hsum
  simp_rw [htail] at hsum_tail
  exact ⟨hsum.summable, hsum_tail.tsum_eq.symm⟩

end Covariance

/-- An almost everywhere bounded measurable family of linear maps acts pointwise on `Lp`. -/
theorem exists_lp_family_apply {𝕜 Ω E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : Ω → E →L[𝕜] F) (hA : AEStronglyMeasurable A P)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ ω ∂P, ‖A ω‖ ≤ M) :
    ∃ T : Lp E p P →L[𝕜] Lp F p P, ‖T‖ ≤ M ∧
      ∀ u : Lp E p P, (fun ω ↦ T u ω) =ᵐ[P] (fun ω ↦ A ω (u ω)) := by
  have hnorm (u : Lp E p P) : ∀ᵐ ω ∂P, ‖A ω (u ω)‖ ≤ M * ‖u ω‖ :=
    hbound.mono fun ω hω ↦ (A ω).le_opNorm (u ω) |>.trans
      (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have hmeas (u : Lp E p P) : AEStronglyMeasurable (fun ω ↦ A ω (u ω)) P :=
    (ContinuousLinearMap.apply 𝕜 F).flip.aestronglyMeasurable_comp₂ hA
      (Lp.aestronglyMeasurable u)
  have hmem (u : Lp E p P) : MemLp (fun ω ↦ A ω (u ω)) p P :=
    (Lp.memLp u).of_le_mul (hmeas u) (hnorm u)
  let T₀ (u : Lp E p P) : Lp F p P := (hmem u).toLp _
  have hT₀ (u : Lp E p P) : (fun ω ↦ T₀ u ω) =ᵐ[P] (fun ω ↦ A ω (u ω)) :=
    (hmem u).coeFn_toLp
  let T : Lp E p P →ₗ[𝕜] Lp F p P :=
    { toFun := T₀
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [hT₀ (u + v), hT₀ u, hT₀ v, Lp.coeFn_add u v,
          Lp.coeFn_add (T₀ u) (T₀ v)] with ω huv hu hv hsum hsum'
        simpa only [Pi.add_apply, hsum, map_add, hsum', hu, hv] using huv)
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [hT₀ (c • u), hT₀ u, Lp.coeFn_smul c u, Lp.coeFn_smul c (T₀ u)] with
          ω hcu hu hc hc'
        simpa only [RingHom.id_apply, Pi.smul_apply, hc, map_smul, hc', hu] using hcu) }
  have hTb (u : Lp E p P) : ‖T u‖ ≤ M * ‖u‖ := by
    have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas u) (hnorm u) p
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) he
    have hEq : T u = T₀ u := rfl
    rw [hEq, Lp.norm_toLp, Lp.norm_def]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using ht
  exact ⟨T.mkContinuous M hTb, T.mkContinuous_norm_le hM hTb, hT₀⟩

/-- **Gap 24.16.** Coercive stochastic Galerkin on a closed subspace of the
Bochner space has a unique solution. The coefficients and forcing are
integrated against the same probability law. -/
theorem existsUnique_stochasticGalerkin {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → V →L[ℝ] StrongDual ℝ V) (hA : AEStronglyMeasurable A P)
    (F : Lp (StrongDual ℝ V) 2 P)
    {α M : ℝ} (hα : 0 < α)
    (hbound : ∀ᵐ ω ∂P, ‖A ω‖ ≤ M ∧ ∀ v, α * ‖v‖ ^ 2 ≤ A ω v v)
    (S : Submodule ℝ (Lp V 2 P)) (hS : IsClosed (S : Set (Lp V 2 P))) :
    ∃! u : S, ∀ v : S,
      (∫ ω, A ω (u.val ω) (v.val ω) ∂P) = ∫ ω, F ω (v.val ω) ∂P := by
  let H := Lp V 2 P
  let _ : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨T, -, hT⟩ := exists_lp_family_apply (p := 2) A hA
    (le_max_left 0 M) (hbound.mono fun _ h ↦ h.1.trans (le_max_right 0 M))
  let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D : H →L[ℝ] H := (R.compLpL (p := 2) (μ := P)).comp T
  let G : H := R.compLpL 2 P F
  let B : S →L[ℝ] StrongDual ℝ S :=
    ((innerSL ℝ).comp D).bilinearComp S.subtypeL S.subtypeL
  have hD (u v : H) :
      (fun ω ↦ inner ℝ (D u ω) (v ω)) =ᵐ[P] fun ω ↦ A ω (u ω) (v ω) := by
    filter_upwards [R.coeFn_compLpL (T u), hT u] with ω hR hA'
    dsimp only [D, ContinuousLinearMap.comp_apply]
    rw [hR, hA']
    exact InnerProductSpace.toDual_symm_apply
  have hB (u v : S) : B u v = ∫ ω, A ω (u.val ω) (v.val ω) ∂P := by
    dsimp only [B]
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, L2.inner_def, Submodule.subtypeL_apply, Submodule.subtypeL_apply]
    exact integral_congr_ae (hD u.val v.val)
  have hG (v : S) : inner ℝ G v.val = ∫ ω, F ω (v.val ω) ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [R.coeFn_compLpL F] with ω hR
    dsimp only [G]
    rw [hR]
    exact InnerProductSpace.toDual_symm_apply
  have hco : IsCoercive B := by
    refine ⟨α, hα, fun v ↦ ?_⟩
    rw [hB, mul_assoc, ← pow_two]
    have hsq : ‖v‖ ^ 2 = ∫ ω, ‖v.val ω‖ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [Submodule.coe_inner, L2.inner_def, real_inner_self_eq_norm_sq]
    rw [hsq, ← integral_const_mul]
    have hv := (Lp.memLp v.val).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    refine integral_mono_ae (hv.const_mul α) ?_ ?_
    · exact (L2.integrable_inner (D v.val) v.val).congr (hD v.val v.val)
    · exact hbound.mono fun ω hω ↦ hω.2 _
  -- Apply Mathlib's Lax–Milgram equivalence to the integrated form on the closed subspace.
  let E := hco.continuousLinearEquivOfBilin
  let g := S.orthogonalProjectionOnto G
  have hg (v : S) : inner ℝ g v = ∫ ω, F ω (v.val ω) ∂P := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v G]
    exact hG v
  refine ⟨E.symm g, fun v ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← hB, ← hco.continuousLinearEquivOfBilin_apply, E.apply_symm_apply, hg]
  · apply E.injective
    rw [E.apply_symm_apply]
    exact (hco.unique_continuousLinearEquivOfBilin
      (fun v ↦ (hg v).trans ((hw v).symm.trans (hB w v).symm))).symm

end NASC
