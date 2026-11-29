module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique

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
