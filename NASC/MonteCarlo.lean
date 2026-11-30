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
# Monte Carlo and quasi-Monte Carlo

Studentized estimation, importance sampling, detailed balance, discrepancy,
component-by-component lattice selection and multilevel work estimates. The importance
sampling bound uses Mathlib's Hölder inequality for extended nonnegative integrals.
Studentized interval coverage uses Mathlib's strong law, central limit theorem, Slutsky's
theorem and the continuity-set part of the portmanteau theorem.

## Main definitions

* `NASC.sampleMean`, `NASC.sampleVariance`: the empirical mean and bias-corrected variance.
* `NASC.metropolisHastings`: Metropolis--Hastings transition weights.
* `NASC.starDiscrepancy`: the star discrepancy of a point set in the unit cube.
* `NASC.faceDerivative`: mixed partial derivatives along the coordinates of a face.
* `NASC.shiftedLatticeErrorSq`: the shift-averaged squared error of a rank-one lattice rule.

## Main results

* `NASC.sampleVariance_tendsto_and_coverage`: consistency and asymptotic coverage of the
  studentized interval.
* `NASC.importanceSampling_optimal_secondMoment`: optimality of the absolute-integrand
  proposal.
* `NASC.metropolisHastings_detailedBalance`: reversibility of Metropolis--Hastings.
* `NASC.quadrature_error_le_starDiscrepancy`: the Koksma--Hlawka inequality.
* `NASC.shiftedLatticeErrorSq_le_of_cbc`: the component-by-component construction.
* `NASC.exists_multilevel_sample_budget`: the multilevel Monte Carlo complexity theorem.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Sample mean of the first $n$ observations. At `n = 0` it is `0` (division by zero). -/
def sampleMean {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, Z k ω) / n

/-- The defining formula of `NASC.sampleMean`. -/
theorem sampleMean_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean Z n ω = (∑ k ∈ Finset.range n, Z k ω) / n :=
  (rfl)

/-- Bias-corrected sample variance, used with at least two observations. At `n = 1` the
denominator is `0` and the value is `0`. -/
def sampleVariance {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, (Z k ω - sampleMean Z n ω) ^ 2) / (n - 1)

/-- The defining formula of `NASC.sampleVariance`. -/
theorem sampleVariance_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVariance Z n ω = (∑ k ∈ Finset.range n, (Z k ω - sampleMean Z n ω) ^ 2) / (n - 1) :=
  (rfl)

/-- Expanding the empirical variance expresses it in terms of the two sample moments. -/
private theorem sampleVariance_eq_sampleMoments {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :
    sampleVariance Z (n + 2) x = (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
      (sampleMean (fun k ω ↦ Z k ω ^ 2) (n + 2) x - sampleMean Z (n + 2) x ^ 2) := by
  let m := sampleMean Z (n + 2) x
  let a := ∑ k ∈ Finset.range (n + 2), Z k x
  let b := ∑ k ∈ Finset.range (n + 2), Z k x ^ 2
  have hN : 0 < (n : ℝ) + 2 := by positivity
  have hm : m * ((n : ℝ) + 2) = a := by
    simp only [m, sampleMean_def, Nat.cast_add, Nat.cast_ofNat, a]
    exact div_mul_cancel₀ _ hN.ne'
  have hexp : ∑ k ∈ Finset.range (n + 2), (Z k x - m) ^ 2 = b - ((n : ℝ) + 2) * m ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat]
    change b - 2 * (a * m) + ((n : ℝ) + 2) * m ^ 2 = _
    rw [← hm]
    ring
  rw [sampleVariance_def]
  change (∑ k ∈ Finset.range (n + 2), (Z k x - m) ^ 2) / ((↑(n + 2) : ℝ) - 1) =
    _ * (b / (↑(n + 2) : ℝ) - m ^ 2)
  rw [hexp, Nat.cast_add, Nat.cast_ofNat]
  rw [show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring, div_mul_eq_mul_div₀]
  congr 1
  field_simp [hN.ne']

/-- The two strong laws for the first and second sample moments give variance consistency. -/
private theorem ae_tendsto_sampleVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hlaw : ∀ n, IdentDistrib (Z n) (Z 0) P P) (hZ : MemLp (Z 0) 2 P) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ sampleVariance Z (n + 2) x) atTop
      (𝓝 (variance (Z 0) P)) := by
  let W (n : ℕ) (x : Ω) := Z n x ^ 2
  have hZi : Integrable (Z 0) P := memLp_one_iff_integrable.mp (hZ.mono_exponent (by norm_num))
  have hm : ∀ᵐ x ∂P, Tendsto (fun n ↦ sampleMean Z (n + 2) x) atTop (𝓝 (∫ x, Z 0 x ∂P)) := by
    filter_upwards [strong_law_ae Z hZi (fun _ _ h ↦ hind.indepFun h) hlaw] with x hx
    simpa only [Function.comp_def, sampleMean_def, smul_eq_mul, inv_mul_eq_div]
      using hx.comp (tendsto_add_atTop_nat 2)
  have hW : iIndepFun W P := hind.comp (fun _ (z : ℝ) ↦ z ^ 2) (by fun_prop)
  have hWlaw (n : ℕ) : IdentDistrib (W n) (W 0) P P :=
    (hlaw n).comp (u := fun z : ℝ ↦ z ^ 2) (by fun_prop)
  have hmsq : ∀ᵐ x ∂P, Tendsto (fun n ↦ sampleMean W (n + 2) x) atTop (𝓝 (∫ x, W 0 x ∂P)) := by
    filter_upwards [strong_law_ae W hZ.integrable_sq (fun _ _ h ↦ hW.indepFun h) hWlaw] with x hx
    simpa only [Function.comp_def, sampleMean_def, smul_eq_mul, inv_mul_eq_div]
      using hx.comp (tendsto_add_atTop_nat 2)
  have hfactor : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have he (n : ℕ) : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + ((n : ℝ) + 1)⁻¹ := by
      have hp : 0 < (n : ℝ) + 1 := by positivity
      field_simp [hp.ne']
      ring
    simpa only [he, add_zero] using h.const_add 1
  filter_upwards [hm, hmsq] with x hmean hm2
  rw [variance_eq_sub hZ]
  simpa only [sampleVariance_eq_sampleMoments, W, Pi.pow_apply, one_mul] using
    hfactor.mul (hm2.sub (hmean.pow 2))

/-- A continuous test on the joint mean/variance limit expresses studentized coverage
as the mass of a half-line. -/
private theorem tendsto_sampleMean_coverage_of_distribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ v q : ℝ}
    (hv : 0 < v)
    (hU : TendstoInDistribution (fun (n : ℕ) ω ↦
      (Real.sqrt ((n : ℝ) + 2) / Real.sqrt v) * (sampleMean Z (n + 2) ω - μ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1))
    (hV : TendstoInMeasure P (fun n ω ↦ sampleVariance Z (n + 2) ω) atTop (fun _ ↦ v))
    (hVm : ∀ n : ℕ, AEMeasurable (sampleVariance Z (n + 2)) P) :
    Tendsto (fun n : ℕ ↦ P {x | |sampleMean Z (n + 2) x - μ| ≤
      q * Real.sqrt (sampleVariance Z (n + 2) x / ((n : ℝ) + 2))})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-q) q))) := by
  let G := gaussianReal 0 1
  let F (p : ℝ × ℝ) := |p.1| - q * Real.sqrt (p.2 / v)
  have hF : Continuous F := by fun_prop
  have hdist := hU.continuous_comp_prodMk_of_tendstoInMeasure_const hF hV hVm
  let W (x : ℝ) := F (x, v)
  have hW (x : ℝ) : W x = |x| - q := by simp [W, F, hv.ne']
  have hb : (G.map W) (frontier (Iic (0 : ℝ))) = 0 := by
    apply measure_mono_null (frontier_Iic_subset 0)
    rw [Measure.map_apply (by fun_prop : Measurable W) (measurableSet_singleton 0)]
    apply measure_mono_null (t := ({-q} : Set ℝ) ∪ {q})
    · intro x hx
      have he : W x = 0 := hx
      rw [hW, sub_eq_zero] at he
      rcases le_total 0 x with hx₀ | hx₀
      · exact Or.inr ((abs_of_nonneg hx₀).symm.trans he)
      · exact Or.inl (neg_eq_iff_eq_neg.mp ((abs_of_nonpos hx₀).symm.trans he))
    · exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_union_null (by simp) (by simp))
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hdist.tendsto hb
  have hlimset : (G.map W) (Iic 0) = G (Icc (-q) q) := by
    rw [Measure.map_apply (by fun_prop : Measurable W) measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic, hW, sub_nonpos, abs_le, mem_Icc]
  change Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ F
    (Real.sqrt ((n : ℝ) + 2) / Real.sqrt v * (sampleMean Z (n + 2) ω - μ),
      sampleVariance Z (n + 2) ω))) (Iic 0)) atTop (𝓝 ((G.map W) (Iic 0))) at hlim
  rw [hlimset] at hlim
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) measurableSet_Iic]
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, F, sub_nonpos]
  have hN : 0 < (n : ℝ) + 2 := by positivity
  have hmult : 0 < Real.sqrt ((n : ℝ) + 2) / Real.sqrt v := by positivity
  have hnon : 0 ≤ sampleVariance Z (n + 2) ω := by
    rw [sampleVariance_def, Nat.cast_add, Nat.cast_ofNat]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  rw [abs_mul, abs_of_pos hmult]
  have he : Real.sqrt ((n : ℝ) + 2) / Real.sqrt v *
      (q * Real.sqrt (sampleVariance Z (n + 2) ω / ((n : ℝ) + 2))) =
      q * Real.sqrt (sampleVariance Z (n + 2) ω / v) := by
    rw [Real.sqrt_div hnon, Real.sqrt_div hnon]
    field_simp [Real.sqrt_ne_zero'.mpr hN, Real.sqrt_ne_zero'.mpr hv]
  rw [← he, mul_le_mul_iff_right₀ hmult]

/-- The central limit theorem on centered, normalized observations gives the sample mean limit
at sample sizes at least two. -/
private theorem tendstoInDistribution_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hlaw : ∀ n, IdentDistrib (Z n) (Z 0) P P) (hZ : MemLp (Z 0) 2 P)
    {v : ℝ} (hv : 0 < v) (hvZ : v = variance (Z 0) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (Real.sqrt ((n : ℝ) + 2) / Real.sqrt v) * (sampleMean Z (n + 2) ω - ∫ x, Z 0 x ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let μ := ∫ x, Z 0 x ∂P
  let W (n : ℕ) (x : Ω) := (Z n x - μ) / Real.sqrt v
  have hZi : Integrable (Z 0) P := memLp_one_iff_integrable.mp (hZ.mono_exponent (by norm_num))
  have h0 : ∫ x, W 0 x ∂P = 0 := by
    rw [show (fun x ↦ W 0 x) = (fun x ↦ (Z 0 x - μ) / Real.sqrt v) by rfl,
      integral_div, integral_sub hZi (integrable_const _), integral_const]
    simp [Measure.real, μ]
  have h1 : ∫ x, (W 0 x) ^ 2 ∂P = 1 := by
    simp only [W, div_pow, integral_div, Real.sq_sqrt hv.le]
    have he : (∫ x, (Z 0 x - μ) ^ 2 ∂P) = v :=
      ((variance_eq_integral hZ.aemeasurable).symm.trans hvZ.symm)
    rw [he, div_self hv.ne']
  have hW : iIndepFun W P := hind.comp (fun _ (x : ℝ) ↦ (x - μ) / Real.sqrt v) (by fun_prop)
  have hWlaw (n : ℕ) : IdentDistrib (W n) (W 0) P P :=
    (hlaw n).comp (u := fun x : ℝ ↦ (x - μ) / Real.sqrt v) (by fun_prop)
  have hlim := tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1))
    h0 h1 hW hWlaw
  have conv (n : ℕ) (ω : Ω) :
      (Real.sqrt ↑(n + 2))⁻¹ * ∑ k ∈ Finset.range (n + 2), W k ω =
        (Real.sqrt ((n : ℝ) + 2) / Real.sqrt v) * (sampleMean Z (n + 2) ω - μ) := by
    have hN : 0 < (n : ℝ) + 2 := by positivity
    simp only [W, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sampleMean_def, Nat.cast_add, Nat.cast_ofNat]
    field_simp [Real.sqrt_ne_zero'.mpr hN, Real.sqrt_ne_zero'.mpr hv]
    rw [Real.sq_sqrt hN.le]
  refine ⟨fun n ↦ ?_, hlim.aemeasurable_limit, ?_⟩
  · simpa only [conv] using hlim.forall_aemeasurable (n + 2)
  · refine (hlim.tendsto.comp (tendsto_add_atTop_nat 2)).congr'
      (Eventually.of_forall fun n ↦ ?_)
    apply Subtype.ext
    apply congrArg (fun g ↦ P.map g)
    funext x
    exact conv n x

/-- **Gap 23.1.** The sample variance is strongly consistent, and the studentized
normal interval has asymptotically correct coverage for positive variance. -/
theorem sampleVariance_tendsto_and_coverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z P)
    (hlaw : ∀ n, IdentDistrib (Z n) (Z 0) P P) (h₂ : Integrable (fun x ↦ Z 0 x ^ 2) P) :
    let μ := ∫ x, Z 0 x ∂P
    let v := ∫ x, (Z 0 x - μ) ^ 2 ∂P
    (∀ᵐ x ∂P, Tendsto (fun n ↦ sampleVariance Z (n + 2) x) atTop (𝓝 v)) ∧
    (0 < v → ∀ q : ℝ, 0 < q → Tendsto
      (fun n : ℕ ↦ P {x | |sampleMean Z (n + 2) x - μ| ≤
        q * Real.sqrt (sampleVariance Z (n + 2) x / ((n : ℝ) + 2))})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-q) q)))) := by
  intro μ v
  have hZ : MemLp (Z 0) 2 P :=
    (memLp_two_iff_integrable_sq (hlaw 0).aemeasurable_fst.aestronglyMeasurable).mpr h₂
  have hvZ : v = variance (Z 0) P := (variance_eq_integral (hlaw 0).aemeasurable_fst).symm
  have hV : ∀ᵐ x ∂P, Tendsto (fun n ↦ sampleVariance Z (n + 2) x) atTop (𝓝 v) := by
    rw [hvZ]
    exact ae_tendsto_sampleVariance hind hlaw hZ
  refine ⟨hV, fun hv q _ ↦ ?_⟩
  have hZm (k : ℕ) : AEMeasurable (Z k) P := (hlaw k).aemeasurable_fst
  have hVm (n : ℕ) : AEMeasurable (sampleVariance Z (n + 2)) P := by
    unfold sampleVariance sampleMean
    fun_prop
  exact tendsto_sampleMean_coverage_of_distribution (μ := μ) (v := v) hv
    (tendstoInDistribution_sampleMean hind hlaw hZ hv hvZ)
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hVm n).aestronglyMeasurable) hV) hVm

/-- Change of measure preserves the first absolute moment of the weighted integrand,
which bounds its second moment by Cauchy–Schwarz. -/
private theorem importanceSampling_secondMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure Q] {Z L : Ω → ℝ}
    (hZ : Measurable Z) (hL : Measurable L) (hL₀ : ∀ x, 0 ≤ L x)
    {a : ℝ} (ha : 0 ≤ a) (hmass : ∫⁻ x, ENNReal.ofReal |Z x| ∂P = ENNReal.ofReal a)
    (hchange : P.restrict {x | Z x ≠ 0} =
      (Q.withDensity fun x ↦ ENNReal.ofReal (L x)).restrict {x | Z x ≠ 0}) :
    ENNReal.ofReal (a ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((Z x * L x) ^ 2) ∂Q := by
  let S := {x | Z x ≠ 0}
  let W := fun x ↦ ENNReal.ofReal |Z x|
  let l := fun x ↦ ENNReal.ofReal (L x)
  let F := fun x ↦ ENNReal.ofReal (|Z x| * L x)
  have hS : MeasurableSet S := (hZ (measurableSet_singleton 0)).compl
  have hZabs : Measurable (fun x ↦ |Z x|) := continuous_abs.measurable.comp hZ
  have hW : Measurable W := hZabs.ennreal_ofReal
  have hl : Measurable l := hL.ennreal_ofReal
  have hF : Measurable F := (hZabs.mul hL).ennreal_ofReal
  have hFl : l * W = F := by
    ext x
    exact (ENNReal.ofReal_mul (hL₀ x)).symm.trans (congrArg ENNReal.ofReal (mul_comm _ _))
  have hWsupp : Function.support W ⊆ S := by
    intro x hx hzero
    exact hx (by simp only [W, hzero, abs_zero, ENNReal.ofReal_zero])
  have hFsupp : Function.support F ⊆ S := by
    intro x hx hzero
    exact hx (by simp only [F, hzero, abs_zero, zero_mul, ENNReal.ofReal_zero])
  have hmean : ∫⁻ x, F x ∂Q = ENNReal.ofReal a := calc
    _ = ∫⁻ x in S, F x ∂Q := (setLIntegral_eq_of_support_subset hFsupp).symm
    _ = ∫⁻ x in S, W x ∂Q.withDensity l :=
      ((setLIntegral_withDensity_eq_setLIntegral_mul Q hl hW hS).trans
        (congrArg (fun g : Ω → ℝ≥0∞ ↦ ∫⁻ x in S, g x ∂Q) hFl)).symm
    _ = ∫⁻ x in S, W x ∂P := by rw [hchange]
    _ = _ := (setLIntegral_eq_of_support_subset hWsupp).trans hmass
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hconj
    (f := F) (g := fun _ ↦ 1) hF.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, hmean] at H
  have Hsq := ENNReal.rpow_le_rpow H (by norm_num : (0 : ℝ) ≤ 2)
  have hone : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [← ENNReal.rpow_mul, hone, ENNReal.rpow_one] at Hsq
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast _ 2]
  calc
    _ ≤ ∫⁻ x, F x ^ (2 : ℝ) ∂Q := Hsq
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [← Nat.cast_two, ENNReal.rpow_natCast]
      dsimp only [F]
      rw [← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) (hL₀ x)), mul_pow, mul_pow, sq_abs]

/-- **Gap 23.3.** The absolute-integrand proposal attains the least second
moment among admissible importance sampling laws, including infinite moments. -/
theorem importanceSampling_optimal_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z) (hI : Integrable Z P)
    (hpos : 0 < ∫ x, |Z x| ∂P) :
    let a := ∫ x, |Z x| ∂P
    let Q₀ := P.withDensity (fun x ↦ ENNReal.ofReal (|Z x| / a))
    let L₀ := fun x ↦ a / |Z x|
    let S := {x | Z x ≠ 0}
    Q₀ univ = 1 ∧ P.restrict S = (Q₀.withDensity (fun x ↦ ENNReal.ofReal (L₀ x))).restrict S ∧
    (∫⁻ x, ENNReal.ofReal ((Z x * L₀ x) ^ 2) ∂Q₀) = ENNReal.ofReal (a ^ 2) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (L : Ω → ℝ),
      Measurable L → (∀ x, 0 ≤ L x) →
      P.restrict S = (Q.withDensity fun x ↦ ENNReal.ofReal (L x)).restrict S →
      ENNReal.ofReal (a ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((Z x * L x) ^ 2) ∂Q := by
  intro a Q₀ L₀ S
  let ρ := fun x ↦ ENNReal.ofReal (|Z x| / a)
  let ℓ := fun x ↦ ENNReal.ofReal (L₀ x)
  have ha : 0 < a := hpos
  have hZabs : Measurable (fun x ↦ |Z x|) := continuous_abs.measurable.comp hZ
  have hρ : Measurable ρ := (hZabs.div_const a).ennreal_ofReal
  have hℓ : Measurable ℓ := (measurable_const.div hZabs).ennreal_ofReal
  have hS : MeasurableSet S := (hZ (measurableSet_singleton 0)).compl
  have hmass : ∫⁻ x, ENNReal.ofReal |Z x| ∂P = ENNReal.ofReal a :=
    (ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun x ↦ abs_nonneg (Z x))).symm
  have hnorm : Q₀ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [lintegral_mul_const _ hZabs.ennreal_ofReal, hmass, ← ENNReal.ofReal_mul ha.le,
      mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hrestore : P.restrict S = (Q₀.withDensity ℓ).restrict S := by
    have hQ : Q₀ = P.withDensity ρ := rfl
    rw [hQ, ← withDensity_mul P hρ hℓ, restrict_withDensity hS]
    symm
    refine (withDensity_congr_ae ((ae_restrict_mem hS).mono fun x hx ↦ ?_)).trans withDensity_one
    have hx₀ : |Z x| ≠ 0 := abs_ne_zero.mpr hx
    simp only [ρ, ℓ, L₀, Pi.one_apply, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) ha.le)]
    have he : |Z x| / a * (a / |Z x|) = 1 := by field_simp
    rw [he, ENNReal.ofReal_one]
  refine ⟨hnorm, hrestore, ?_, fun Q hQ L hL hL₀ hchange ↦ ?_⟩
  · have hQ : Q₀ = P.withDensity ρ := rfl
    have hSae : ∀ᵐ x ∂Q₀, x ∈ S := by
      rw [hQ, ae_withDensity_iff hρ]
      exact ae_of_all _ fun x hx hzero ↦ hx (by
        simp only [ρ, hzero, abs_zero, zero_div, ENNReal.ofReal_zero])
    have he : (fun x ↦ ENNReal.ofReal ((Z x * L₀ x) ^ 2)) =ᵐ[Q₀]
        fun _ ↦ ENNReal.ofReal (a ^ 2) := by
      filter_upwards [hSae] with x hx
      have habs : |Z x| ≠ 0 := abs_ne_zero.mpr hx
      simp only [L₀, mul_pow, ← sq_abs (Z x), div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 habs)]
    rw [lintegral_congr_ae he, lintegral_const, hnorm, mul_one]
  · exact importanceSampling_secondMoment_le P Q hZ hL hL₀ ha.le hmass hchange

/-- Metropolis--Hastings transition weights from a proposal and unnormalized target. The
target is used with positive weights; at `π x = 0` the junk division `/ 0` makes every
off-diagonal weight from `x` equal to `min (q x y) 0`. -/
def metropolisHastings {X : Type*} [DecidableEq X] (π : X → ℝ) (q : X → X → ℝ) (x y : X) :
    ℝ :=
  if x = y then 1 - ∑' z : X, if z = x then 0 else min (q x z) (π z * q z x / π x)
  else min (q x y) (π y * q y x / π x)

/-- The defining formula of `NASC.metropolisHastings`. -/
theorem metropolisHastings_def {X : Type*} [DecidableEq X] (π : X → ℝ) (q : X → X → ℝ)
    (x y : X) :
    metropolisHastings π q x y =
      if x = y then 1 - ∑' z : X, if z = x then 0 else min (q x z) (π z * q z x / π x)
      else min (q x y) (π y * q y x / π x) :=
  (rfl)

/-- **Gap 23.4.** Metropolis--Hastings gives a reversible stochastic transition
matrix and leaves the target weights invariant. The target need not be summable:
invariance follows pointwise from detailed balance and the row sums. -/
theorem metropolisHastings_detailedBalance {X : Type*} [Countable X] [DecidableEq X]
    (π : X → ℝ) (q : X → X → ℝ) (hπ : ∀ x, 0 < π x)
    (hq : ∀ x y, 0 ≤ q x y) (hqs : ∀ x, Summable (q x) ∧ (∑' y, q x y) = 1) :
    let p := metropolisHastings π q
    (∀ x y, 0 ≤ p x y ∧ π x * p x y = π y * p y x) ∧
      (∀ x, (∑' y, p x y) = 1) ∧ ∀ y, (∑' x, π x * p x y) = π y := by
  intro p
  let r : X → X → ℝ := fun x y ↦ if y = x then 0 else min (q x y) (π y * q y x / π x)
  have hr₀ (x y : X) : 0 ≤ r x y := by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact le_min (hq x y) (div_nonneg (mul_nonneg (hπ y).le (hq y x)) (hπ x).le)
  have hrq (x y : X) : r x y ≤ q x y := by
    dsimp only [r]
    split_ifs
    · exact hq x y
    · exact min_le_left _ _
  have hrs (x : X) : Summable (r x) :=
    Summable.of_nonneg_of_le (hr₀ x) (hrq x) (hqs x).1
  have hmass (x : X) : ∑' y, r x y ≤ 1 :=
    (hasSum_le (hrq x) (hrs x).hasSum (hqs x).1.hasSum).trans_eq (hqs x).2
  have hp (x y : X) : p x y = r x y + if y = x then 1 - ∑' z, r x z else 0 := by
    by_cases hxy : y = x
    · subst y
      simp only [p, metropolisHastings_def, r, eq_self, ite_true, zero_add]
    · simp only [p, metropolisHastings_def, r, hxy, Ne.symm hxy, ite_false, add_zero]
  have hbalance (x y : X) : π x * p x y = π y * p y x := by
    by_cases hxy : x = y
    · subst y
      rfl
    · simp only [p, metropolisHastings_def, hxy, Ne.symm hxy, ite_false,
        mul_min_of_nonneg _ _ (hπ _).le]
      rw [mul_div_cancel₀ _ (hπ x).ne', mul_div_cancel₀ _ (hπ y).ne', min_comm]
  have hrow (x : X) : HasSum (p x) 1 := by
    have hd : HasSum (fun y ↦ if y = x then 1 - ∑' z, r x z else 0) (1 - ∑' z, r x z) :=
      hasSum_ite_eq x _
    simpa only [← hp, add_sub_cancel] using (hrs x).hasSum.add hd
  refine ⟨fun x y ↦ ⟨?_, hbalance x y⟩, fun x ↦ (hrow x).tsum_eq, fun y ↦ ?_⟩
  · rw [hp]
    exact add_nonneg (hr₀ x y) (by split_ifs <;> linarith only [hmass x])
  · simp only [hbalance _ y, tsum_mul_left, (hrow y).tsum_eq, mul_one]

open Classical in
/-- Star discrepancy of a finite list in the cube, using lower closed boxes. For `n = 0` the
empirical term is `0 / 0 = 0` and the discrepancy is `1`, attained at the corner `x = 1`. -/
def starDiscrepancy {s n : ℕ} (P : Fin n → Fin s → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin s → ℝ, x ∈ Icc (0 : Fin s → ℝ) 1 ∧
    r = |((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n -
      ∏ j, x j|}

open Classical in
/-- The defining formula of `NASC.starDiscrepancy`. -/
theorem starDiscrepancy_def {s n : ℕ} (P : Fin n → Fin s → ℝ) :
    starDiscrepancy P = sSup {r : ℝ | ∃ x : Fin s → ℝ, x ∈ Icc (0 : Fin s → ℝ) 1 ∧
      r = |((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n -
        ∏ j, x j|} :=
  (rfl)

/-- Mixed derivative along the coordinate directions indexed by a face. -/
def faceDerivative {s : ℕ} (f : (Fin s → ℝ) → ℝ) (A : Finset (Fin s))
    (x : Fin s → ℝ) : ℝ :=
  iteratedFDeriv ℝ A.card f x (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1)

/-- The defining formula of `NASC.faceDerivative`. -/
theorem faceDerivative_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (A : Finset (Fin s))
    (x : Fin s → ℝ) :
    faceDerivative f A x =
      iteratedFDeriv ℝ A.card f x (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1) :=
  (rfl)

private instance piCube_volume_lt_top {ι : Type*} [Fintype ι] :
    Fact (volume (Icc (0 : ι → ℝ) 1) < ∞) :=
  ⟨by rw [← pi_univ_Icc, volume_pi_pi]; simp [Real.volume_Icc]⟩

section KoksmaHlawka

open Classical

/-! ### Anchored expansion -/

/-- The corner value `1` on coordinates outside a face, and the face variable on the face. -/
private def facePoint {s : ℕ} (A : Finset (Fin s)) (u : (i : A) → ℝ) (j : Fin s) : ℝ :=
  if h : j ∈ A then u ⟨j, h⟩ else 1

/-- The product of indicators that the coordinates in `A` lie below the face variable. -/
private def faceIndicator {s : ℕ} (A : Finset (Fin s)) (x : Fin s → ℝ)
    (u : (i : A) → ℝ) : ℝ :=
  ∏ j : A, if x j.1 ≤ u j then (1 : ℝ) else 0

/-- One summand of the anchored inclusion-exclusion formula. -/
private def anchoredIntegrand {s : ℕ} (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ)
    (A : Finset (Fin s)) (u : (i : A) → ℝ) : ℝ :=
  faceIndicator A x u * faceDerivative f A (facePoint A u)

/-- Anchored inclusion-exclusion of `f` at `x`, with each face integrated at the corner `1`. -/
private def anchoredSum {s : ℕ} (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ A : Finset (Fin s), (-1 : ℝ) ^ A.card *
    ∫ u : (i : A) → ℝ in Icc (0 : (i : A) → ℝ) 1, anchoredIntegrand f x A u

/-- Fraction of sample points lying in the lower box with corner `x`. -/
private def boxFraction {s n : ℕ} (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n

/-- Local discrepancy of a lower box, the summand inside `starDiscrepancy`. -/
private def localDiscrepancy {s n : ℕ} (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  boxFraction P x - ∏ j, x j

/-- Every lower box in the unit cube has discrepancy at most the star discrepancy. -/
private theorem abs_localDiscrepancy_le_starDiscrepancy {s n : ℕ}
    (P : Fin n → Fin s → ℝ) {x : Fin s → ℝ} (hx : x ∈ Icc (0 : Fin s → ℝ) 1) :
    |localDiscrepancy P x| ≤ starDiscrepancy P := by
  unfold localDiscrepancy boxFraction starDiscrepancy
  refine le_csSup ⟨1, fun r hr ↦ ?_⟩ ⟨x, hx, rfl⟩
  rcases hr with ⟨y, hy, rfl⟩
  have hy0 : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
    rw [mem_Icc, Pi.le_def, Pi.le_def] at hy
    exact fun j ↦ ⟨hy.1 j, hy.2 j⟩
  have hcard : 0 ≤ ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ y j)).card : ℝ) / n ∧
      ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ y j)).card : ℝ) / n ≤ 1 := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i ↦ ∀ j, P i j ≤ y j)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      constructor
      · positivity
      · exact (div_le_one hn).mpr (by exact_mod_cast hle)
  have hprod : 0 ≤ ∏ j, y j ∧ ∏ j, y j ≤ 1 := by
    constructor
    · exact Finset.prod_nonneg fun j _ ↦ (hy0 j).1
    · exact Finset.prod_le_one₀ (fun j _ ↦ (hy0 j).1) fun j _ ↦ (hy0 j).2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Continuity for the supremum metric transfers to the product topology on a finite cube. -/
private theorem continuous_fromPi {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : @Continuous (ι → ℝ) ℝ
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) f) :
    Continuous f := by
  rw [Metric.continuous_iff']
  intro a ε hε
  rw [Metric.continuous_iff'] at hf
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hf a ε hε)
  refine Filter.mem_of_superset ?_ hsub
  rw [ball_pi _ hδ, nhds_pi]
  exact Filter.pi_mem_pi (Set.toFinite _) fun i _ ↦ Metric.ball_mem_nhds _ hδ

/-- A face derivative of order at most `s` is continuous. -/
private theorem continuous_faceDerivative {s : ℕ} (f : (Fin s → ℝ) → ℝ) (hf : ContDiff ℝ s f)
    (A : Finset (Fin s)) : Continuous (faceDerivative f A) := by
  have hcard : A.card ≤ s := by simpa [Fintype.card_fin] using A.card_le_univ
  refine continuous_fromPi ?_
  convert (ContinuousMultilinearMap.apply ℝ (fun _ : Fin A.card ↦ Fin s → ℝ) ℝ
      (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1)).continuous.comp
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hcard)) using 2
  ext x
  rfl

/-- The anchored integrand is integrable on the unit face. -/
private theorem integrableOn_anchoredIntegrand {s : ℕ} (f : (Fin s → ℝ) → ℝ)
    (hf : ContDiff ℝ s f) (x : Fin s → ℝ) (A : Finset (Fin s)) :
    IntegrableOn (anchoredIntegrand f x A) (Icc (0 : (i : A) → ℝ) 1) := by
  have hφ : Continuous fun u : (i : A) → ℝ ↦ faceDerivative f A (facePoint A u) := by
    refine (continuous_faceDerivative f hf A).comp ?_
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j ∈ A
    · have hcoord : Continuous (fun u : (i : A) → ℝ ↦ u ⟨j, hj⟩) := by
        fun_prop
      simpa [facePoint, hj] using hcoord
    · simpa [facePoint, hj] using continuous_const
  have hmaj : IntegrableOn (fun u : (i : A) → ℝ ↦ |faceDerivative f A (facePoint A u)|)
      (Icc (0 : (i : A) → ℝ) 1) volume := hφ.abs.integrableOn_Icc
  rw [IntegrableOn] at hmaj ⊢
  refine hmaj.mono ?_ (ae_of_all _ fun u ↦ ?_)
  · have hind : Measurable fun u : (i : A) → ℝ ↦ faceIndicator A x u := by
      unfold faceIndicator
      refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
      exact Measurable.ite
        (measurableSet_le measurable_const (measurable_pi_apply j))
        measurable_const measurable_const
    exact (hind.mul hφ.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, anchoredIntegrand, abs_mul, Real.norm_eq_abs, abs_abs]
    have hind : |faceIndicator A x u| ≤ 1 := by
      unfold faceIndicator
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
      by_cases hxu : x j.1 ≤ u j
      · simp [hxu]
      · simp [hxu]
    calc |faceIndicator A x u| * |faceDerivative f A (facePoint A u)|
        ≤ 1 * |faceDerivative f A (facePoint A u)| :=
          mul_le_mul_of_nonneg_right hind (abs_nonneg _)
      _ = |faceDerivative f A (facePoint A u)| := one_mul _

/-- Append a last coordinate to a point of the cube. -/
private def appendCoord {s : ℕ} (y : Fin s → ℝ) (t : ℝ) : Fin (s + 1) → ℝ :=
  fun i ↦ if h : i = Fin.last s then t else y (i.castPred h)

private theorem appendCoord_last {s : ℕ} (y : Fin s → ℝ) (t : ℝ) :
    appendCoord y t (Fin.last s) = t := by
  simp [appendCoord]

private theorem appendCoord_castSucc {s : ℕ} (y : Fin s → ℝ) (t : ℝ) (i : Fin s) :
    appendCoord y t i.castSucc = y i := by
  simp [appendCoord, Fin.castSucc_ne_last, Fin.castPred_castSucc]

/-- Appending a zero coordinate is a continuous linear map. -/
private def snocCLM (s : ℕ) : (Fin s → ℝ) →L[ℝ] Fin (s + 1) → ℝ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.pi fun i : Fin (s + 1) ↦
      if h : i = Fin.last s then 0 else LinearMap.proj (i.castPred h)

private theorem snocCLM_apply (s : ℕ) (y : Fin s → ℝ) : snocCLM s y = appendCoord y 0 := by
  ext i
  simp only [snocCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, appendCoord]
  split_ifs <;> simp [LinearMap.proj_apply]

/-- `appendCoord y t` is the affine image of `y` under `snocCLM`. -/
private theorem appendCoord_eq_add (s : ℕ) (y : Fin s → ℝ) (t : ℝ) :
    appendCoord y t = snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ) := by
  ext i
  rw [Pi.add_apply, Pi.smul_apply]
  by_cases h : i = Fin.last s
  · rw [h, appendCoord_last, Pi.single_eq_same, snocCLM_apply, appendCoord_last]
    ring
  · rw [appendCoord, dite_eq_right (fun hh ↦ h hh), Pi.single_eq_of_ne h, smul_zero, add_zero,
      snocCLM_apply, appendCoord, dite_eq_right (fun hh ↦ h hh)]

private theorem snocCLM_single (s : ℕ) (j : Fin s) :
    snocCLM s (Pi.single j (1 : ℝ)) = Pi.single j.castSucc 1 := by
  rw [snocCLM_apply]
  ext i
  by_cases h : i = Fin.last s
  · rw [h, appendCoord_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm]
  · rw [appendCoord, dite_eq_right (fun hh ↦ h hh), Pi.single_apply, Pi.single_apply]
    have hiff : i.castPred h = j ↔ i = j.castSucc := by
      constructor
      · intro hij
        simpa [hij] using (Fin.castSucc_castPred i h).symm
      · intro hij
        subst hij
        exact Fin.castPred_castSucc (i := j)
    by_cases hij : i.castPred h = j
    · simp [hiff.mp hij]
    · have hne : i ≠ j.castSucc := fun h' ↦ hij (hiff.mpr h')
      simp [hij, hne]

/-- Slicing in the last coordinate preserves the differentiability class. -/
private theorem contDiff_snocSlice {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (t : ℝ) :
    ContDiff ℝ s fun y : Fin s → ℝ ↦ f (appendCoord y t) := by
  have haff : ContDiff ℝ s fun y : Fin s → ℝ ↦ appendCoord y t := by
    simpa [appendCoord_eq_add] using
      ((snocCLM s).contDiff.add contDiff_const : ContDiff ℝ s fun y ↦
        snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ))
  exact (hf.of_le (by exact_mod_cast (Nat.le_succ s))).comp haff

/-- The last partial derivative, as a function of the first coordinates, stays `C^s`. -/
private theorem contDiff_lastPartial {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (t : ℝ) :
    ContDiff ℝ s fun y : Fin s → ℝ ↦
      (fderiv ℝ f (appendCoord y t)) (Pi.single (Fin.last s) (1 : ℝ)) := by
  have hfd : ContDiff ℝ s (fderiv ℝ f) := hf.fderiv_right (m := s) (by exact_mod_cast le_rfl)
  have hslice : ContDiff ℝ s fun y : Fin s → ℝ ↦ fderiv ℝ f (appendCoord y t) := by
    refine hfd.comp ?_
    simpa [appendCoord_eq_add] using
      ((snocCLM s).contDiff.add contDiff_const : ContDiff ℝ s fun y ↦
        snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ))
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (Fin.last s) (1 : ℝ))).contDiff.comp hslice

/-- The fundamental theorem along the last coordinate, written with an indicator on `[0, 1]`. -/
private theorem snoc_eq_sub_indicator_integral {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (y : Fin s → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    f (appendCoord y z) = f (appendCoord y 1) - ∫ t in Icc (0 : ℝ) 1,
      if z ≤ t then (fderiv ℝ f (appendCoord y t)) (Pi.single (Fin.last s) (1 : ℝ)) else 0 := by
  let path : ℝ → Fin (s + 1) → ℝ := appendCoord y
  let φ : ℝ → ℝ := f ∘ path
  let φ' : ℝ → ℝ := fun t ↦
    (fderiv ℝ f (path t)) (Pi.single (Fin.last s) (1 : ℝ))
  have hinner : ∀ t, HasDerivAt path
      (Pi.single (Fin.last s) (1 : ℝ)) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = Fin.last s
    · have hfun : (fun t : ℝ ↦ path t i) = id := by
        ext t
        simp [path, h, appendCoord_last]
      rw [hfun, h, Pi.single_eq_same]
      exact hasDerivAt_id t
    · have hfun : (fun t : ℝ ↦ path t i) = fun _ ↦ y (i.castPred h) := by
        ext t
        simp [path, appendCoord, dite_eq_right (fun hh ↦ h hh)]
      rw [hfun, Pi.single_eq_of_ne h]
      exact hasDerivAt_const t _
  have hpath : Continuous path := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hinner t).continuousAt
  have hderiv t :=
    HasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable (by exact_mod_cast Nat.succ_ne_zero s) (path t)).hasFDerivAt)
      (hinner t)
  have hcont : Continuous φ := hf.continuous.comp hpath
  have hcont' : Continuous φ' := by
    have happ := hf.continuous_fderiv_apply (by exact_mod_cast Nat.succ_ne_zero s)
    exact happ.comp (hpath.prodMk continuous_const)
  have hle : z ≤ (1 : ℝ) := hz.2
  have hint : IntervalIntegrable φ' volume z 1 := hcont'.intervalIntegrable z 1
  have hftc : ∫ t in z..1, φ' t = φ 1 - φ z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont.continuousOn
      (fun t _ ↦ hderiv t) hint
  have hinterval : ∫ t in z..1, φ' t = ∫ t in Icc z 1, φ' t := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  have hinter : Icc (0 : ℝ) 1 ∩ Icc z 1 = Icc z 1 := by
    ext t
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1.2⟩
    · exact fun h ↦ ⟨⟨hz.1.trans h.1, h.2⟩, h⟩
  have hagree : EqOn (fun t ↦ if z ≤ t then φ' t else 0) ((Icc z 1).indicator φ')
      (Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [mem_Icc] at ht
    by_cases hzt : z ≤ t
    · have htmem : t ∈ Icc z 1 := ⟨hzt, ht.2⟩
      simp [hzt, indicator, htmem]
    · have htmem : t ∉ Icc z 1 := fun h ↦ hzt h.1
      simp [hzt, indicator, htmem]
  have hset : ∫ t in Icc z 1, φ' t =
      ∫ t in Icc (0 : ℝ) 1, if z ≤ t then φ' t else 0 := by
    symm
    calc
      ∫ t in Icc (0 : ℝ) 1, (if z ≤ t then φ' t else 0)
          = ∫ t in Icc (0 : ℝ) 1, (Icc z 1).indicator φ' t :=
            setIntegral_congr_fun measurableSet_Icc hagree
      _ = ∫ t in Icc (0 : ℝ) 1 ∩ Icc z 1, φ' t := setIntegral_indicator measurableSet_Icc
      _ = ∫ t in Icc z 1, φ' t := by rw [hinter]
  have hsub : φ z = φ 1 - ∫ t in Icc (0 : ℝ) 1, if z ≤ t then φ' t else 0 := by
    rw [← hset, ← hinterval, hftc]
    ring
  simpa [φ, φ', path] using hsub

end KoksmaHlawka

/-- **Gap 23.5.** Smooth Koksma--Hlawka with the anchored mixed derivatives,
integrated over the faces where the remaining coordinates equal one. -/
theorem quadrature_error_le_starDiscrepancy {s n : ℕ} (hn : 0 < n)
    (P : Fin n → Fin s → ℝ) (hP : ∀ i, P i ∈ Icc (0 : Fin s → ℝ) 1)
    (f : (Fin s → ℝ) → ℝ) (hf : ContDiff ℝ s f) :
    let variation := ∑ A ∈ (Finset.univ : Finset (Fin s)).powerset.erase ∅,
      ∫ u : (i : A) → ℝ in Icc 0 1,
        |faceDerivative f A (fun j ↦ if h : j ∈ A then u ⟨j, h⟩ else 1)|
    |(∑ i, f (P i)) / n - ∫ x in Icc (0 : Fin s → ℝ) 1, f x| ≤ starDiscrepancy P * variation := by
  sorry

/-- Algebraic expression for the squared shifted lattice error, restricted to the first
$r$ coordinates, using the second Bernoulli polynomial. -/
def shiftedLatticeErrorSq {s : ℕ} (n r : ℕ) (γ : Finset (Fin s) → ℝ)
    (z : Fin s → ℕ) : ℝ :=
  ∑ A ∈ ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < r)).powerset.erase ∅, γ A *
    ((∑ k ∈ Finset.range n, ∏ j ∈ A,
      let x := Int.fract ((k : ℝ) * z j / n)
      x ^ 2 - x + 1 / 6) / n)

/-- The defining formula of `NASC.shiftedLatticeErrorSq`. -/
theorem shiftedLatticeErrorSq_def {s : ℕ} (n r : ℕ) (γ : Finset (Fin s) → ℝ)
    (z : Fin s → ℕ) :
    shiftedLatticeErrorSq n r γ z =
      ∑ A ∈ ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < r)).powerset.erase ∅, γ A *
        ((∑ k ∈ Finset.range n, ∏ j ∈ A,
          let x := Int.fract ((k : ℝ) * z j / n)
          x ^ 2 - x + 1 / 6) / n) :=
  (rfl)

/-- **Gap 23.7.** The component-by-component minimizers satisfy the fractional-moment
bound on the shift-averaged lattice error. -/
theorem shiftedLatticeErrorSq_le_of_cbc {s n : ℕ} (hn : 2 ≤ n)
    (γ : Finset (Fin (s + 1)) → ℝ) (hγ : ∀ A, 0 ≤ γ A)
    (z : Fin (s + 1) → ℕ) (hz₀ : z 0 = 1) (hz : ∀ i, z i < n ∧ Nat.Coprime (z i) n)
    (hgreedy : ∀ i ≠ 0, ∀ w : ℕ, w < n → Nat.Coprime w n →
      shiftedLatticeErrorSq n (i.val + 1) γ z ≤
        shiftedLatticeErrorSq n (i.val + 1) γ (Function.update z i w))
    {l : ℝ} (hl : l ∈ Ioc (1 / 2 : ℝ) 1) :
    let ζ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * l)
    let c := 2 * ζ / (2 * Real.pi ^ 2) ^ l
    shiftedLatticeErrorSq n (s + 1) γ z ≤
      ((∑ A ∈ (Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅,
        γ A ^ l * c ^ A.card) / n.totient) ^ l⁻¹ := by
  sorry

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
