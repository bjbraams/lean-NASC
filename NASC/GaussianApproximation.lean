module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian measures and stochastic Galerkin approximation

Covariance trace, Gaussian shifts, Karhunen--Loève truncation and stochastic Galerkin
solvability. The covariance statements use Mathlib's uncentered operator on the centered law.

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

/-- **Gap 24.13.** A nonnegative summable diagonal covariance on a Hilbert basis
determines a unique Borel Gaussian law with the prescribed mean. -/
theorem existsUnique_gaussian_of_summable_spectrum {ι : Type*} [Countable ι]
    (m : H) (C : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (σ : ι → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hs : Summable σ) (hC : ∀ i, C (b i) = σ i • b i) :
    ∃! μ : Measure H, IsGaussian μ ∧ (∫ x : H, x ∂μ) = m ∧
      covarianceOperator (μ.map (fun x : H ↦ x - m)) = C := by
  sorry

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
  sorry

end NASC
