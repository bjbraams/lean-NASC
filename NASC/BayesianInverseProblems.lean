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
# Bayesian inverse problems

Gaussian prior coordinates, observation likelihoods, Hellinger stability and variational
MAP estimators. The linear-Gaussian update uses Mathlib's multivariate Gaussian law
`ProbabilityTheory.multivariateGaussian`. Cameron–Martin nullity uses Mathlib's
second Borel–Cantelli lemma. Hellinger stability uses Mathlib’s Bochner integral comparison
bounds and elementary estimates on the exponential and inverse square root.

## Main definitions

* `NASC.gibbsLikelihood`: the unnormalized likelihood `exp (-Φ)` of a potential `Φ`.
* `NASC.posteriorMeasure`: the prior reweighted by the likelihood and normalized.
* `NASC.gaussianObservationPotential`: the quadratic potential of Gaussian noise.

## Main results

* `NASC.measure_cameronMartin_coordinates_eq_zero`: the Cameron--Martin space is null.
* `NASC.gaussian_posterior_disintegrates`: Bayes' formula for additive Gaussian noise.
* `NASC.hellingerSq_le_of_exponential_moment`: Hellinger stability of the posterior.
* `NASC.exists_mapEstimator_compactEmbedding`: existence of MAP estimators.
* `NASC.kalman_posterior_eq_gaussian`: one step of the Kalman filter.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix Topology

/-- **Gap 22.11.** An infinite Cameron--Martin coordinate range is null
under a Gaussian law with independent nondegenerate normalized coordinates. Measurability
of the coordinates is not assumed. The nonatomic Gaussian image law forces a.e.-measurability. -/
theorem measure_cameronMartin_coordinates_eq_zero {H : Type*} [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (Z : ℕ → H → ℝ) (hi : iIndepFun Z μ)
    (hlaw : ∀ j, μ.map (Z j) = gaussianReal 0 1) :
    μ {x | Summable (fun j ↦ (Z j x) ^ 2)} = 0 := by
  have hm (j : ℕ) : AEMeasurable (Z j) μ := by
    by_contra h
    obtain ⟨y, hy⟩ : ∃ y : ℝ, gaussianReal 0 1 = Measure.dirac y :=
      ⟨_, (hlaw j).symm.trans
        (Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero μ))⟩
    have hzero := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
      (measure_singleton y : volume {y} = 0)
    rw [hy, Measure.dirac_apply_of_mem (mem_singleton y)] at hzero
    exact one_ne_zero hzero
  let Y : ℕ → H → ℝ := fun j ↦ (hm j).mk (Z j)
  have hY (j : ℕ) : Measurable (Y j) := (hm j).measurable_mk
  have hZY (j : ℕ) : Z j =ᵐ[μ] Y j := (hm j).ae_eq_mk
  let s (j : ℕ) := Y j ⁻¹' Ioi (1 : ℝ)
  have hs (j : ℕ) : MeasurableSet (s j) := (hY j) measurableSet_Ioi
  have hsi : iIndepSet s μ :=
    (iIndepSet_iff_meas_biInter hs).2 fun t ↦
      (hi.congr hZY).measure_inter_preimage_eq_mul t fun _ _ ↦ measurableSet_Ioi
  have hmass (j : ℕ) : μ (s j) = gaussianReal 0 1 (Ioi 1) := by
    rw [← Measure.map_apply (hY j) measurableSet_Ioi, ← Measure.map_congr (hZY j), hlaw]
  have hpos : gaussianReal 0 1 (Ioi 1) ≠ 0 := by
    intro hz
    have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
    rw [Real.volume_Ioi] at h
    exact (by decide : (⊤ : ℝ≥0∞) ≠ 0) h
  have hlim := measure_limsup_eq_one hs hsi
    (by simp only [hmass, ENNReal.tsum_const_eq_top_of_ne_zero hpos])
  have hmeas : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ : j ≥ n ↦ hs j
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [(mem_ae_iff_prob_eq_one hmeas).2 hlim, ae_all_iff.2 hZY] with x hx hxy
  intro hsum
  have he := (tendsto_order.1 (Summable.tendsto_atTop_zero hsum)).2 1 zero_lt_one
  exact (mem_limsup_iff_frequently_mem.mp hx) <| he.mono fun j hj hxj ↦ by
    have hj' : 1 < Z j x := (hxy j).symm ▸ (mem_Ioi.mp hxj)
    nlinarith only [hj, hj']

/-- Gibbs likelihood `exp (-Φ x)` of a scalar potential, before normalization. -/
def gibbsLikelihood {X : Type*} (Φ : X → ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Φ x))

/-- The defining formula of `NASC.gibbsLikelihood`. -/
theorem gibbsLikelihood_def {X : Type*} (Φ : X → ℝ) (x : X) :
    gibbsLikelihood Φ x = ENNReal.ofReal (Real.exp (-Φ x)) :=
  (rfl)

/-- Reweight a prior by the exponential of the negative potential and normalize. In the
degenerate cases the normalizer is not inverted: a normalizer `0` (only for `μ = 0`) gives
`⊤ • 0 = 0`, and a normalizer `⊤` gives the zero measure. -/
def posteriorMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (Φ : X → ℝ) :
    Measure X :=
  (∫⁻ x, gibbsLikelihood Φ x ∂μ)⁻¹ • μ.withDensity (gibbsLikelihood Φ)

/-- The defining formula of `NASC.posteriorMeasure`. -/
theorem posteriorMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (Φ : X → ℝ) :
    posteriorMeasure μ Φ = (∫⁻ x, gibbsLikelihood Φ x ∂μ)⁻¹ • μ.withDensity (gibbsLikelihood Φ) :=
  (rfl)

/-- Quadratic observation potential `⟪z, Γ⁻¹ z⟫ / 2` of a covariance matrix `Γ`. It is used
with positive definite `Γ`; for singular `Γ` the junk inverse `Γ⁻¹ = 0` gives `0`. -/
def gaussianObservationPotential {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  inner ℝ z ((Γ⁻¹).toEuclideanLin z) / 2

/-- The defining formula of `NASC.gaussianObservationPotential`. -/
theorem gaussianObservationPotential_def {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    gaussianObservationPotential Γ z = inner ℝ z ((Γ⁻¹).toEuclideanLin z) / 2 :=
  (rfl)

open TauCeti.Probability

/-- Prefactor `(2π)^{-q/2} (det Γ)^{-1/2}` of a nondegenerate Gaussian density on `Fin q`. -/
private def gaussianPDFFactor {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin q) : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)

/-- A positive semidefinite matrix induces a nonnegative Euclidean quadratic form. -/
private theorem inner_toEuclideanLin_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ z (A.toEuclideanLin z) :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hA).inner_nonneg_right z

/-- The Gaussian observation potential of a positive definite covariance is nonnegative. -/
private theorem gaussianObservationPotential_nonneg {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    0 ≤ gaussianObservationPotential Γ z := by
  rw [gaussianObservationPotential_def]
  exact div_nonneg (inner_toEuclideanLin_nonneg hΓ.inv.posSemidef z) zero_le_two

/-- The Gaussian density is the constant prefactor times the Gibbs weight of the potential. -/
private theorem multivariateGaussianPDF_eq_factor_mul_gibbs {q : ℕ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (m y : EuclideanSpace ℝ (Fin q)) :
    multivariateGaussianPDF m Γ y =
      ENNReal.ofReal (gaussianPDFFactor Γ) *
        gibbsLikelihood (gaussianObservationPotential Γ) (y - m) := by
  have hreal := congrFun (multivariateGaussianPDFReal_def m Γ) y
  have hfac : 0 ≤ gaussianPDFFactor Γ := by
    dsimp [gaussianPDFFactor]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two Real.pi_nonneg) _)
      (Real.rpow_nonneg hΓ.det_pos.le _)
  have hexp : Real.exp (-inner ℝ (y - m) ((Γ⁻¹).toEuclideanLin (y - m)) / 2) =
      Real.exp (-gaussianObservationPotential Γ (y - m)) := by
    rw [gaussianObservationPotential_def]
    have hneg : -inner ℝ (y - m) ((Γ⁻¹).toEuclideanLin (y - m)) / 2 =
        -(inner ℝ (y - m) ((Γ⁻¹).toEuclideanLin (y - m)) / 2) := by ring
    rw [hneg]
  have hpre : (2 * Real.pi) ^ (-(Fintype.card (Fin q) : ℝ) / 2) *
      Γ.det ^ (-(1 : ℝ) / 2) = gaussianPDFFactor Γ := by
    rw [gaussianPDFFactor]
  simp only [multivariateGaussianPDF_def]
  rw [hreal, hpre, ENNReal.ofReal_mul hfac, hexp, gibbsLikelihood_def]

/-- Translating a centered Gaussian shifts the mean and leaves the covariance unchanged. -/
private theorem multivariateGaussian_zero_map_add {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian 0 S).map (fun z ↦ z + c) = multivariateGaussian c S := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z + c) = fun z ↦ z + c := by
    funext z
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← hfun, map_affine_multivariateGaussian 0 hS 1 c]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, zero_add]

/-- For a probability prior, the Gaussian observation normalizer lies in `(0, 1]`. -/
private theorem gaussianObservation_normalizer_bounds {X : Type*} [MeasurableSpace X]
    {q : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → EuclideanSpace ℝ (Fin q)) (hG : Measurable G)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin q)) :
    let Φ := fun x ↦ gaussianObservationPotential Γ (y - G x)
    0 < ∫⁻ x, gibbsLikelihood Φ x ∂μ ∧ ∫⁻ x, gibbsLikelihood Φ x ∂μ ≤ 1 := by
  intro Φ
  have hmeas : Measurable (gibbsLikelihood Φ) := by
    unfold Φ gibbsLikelihood gaussianObservationPotential
    fun_prop
  have hle (x) : gibbsLikelihood Φ x ≤ 1 := by
    unfold Φ gibbsLikelihood
    exact (ENNReal.ofReal_le_one).2
      ((Real.exp_le_one_iff).2 (neg_nonpos.mpr (gaussianObservationPotential_nonneg hΓ _)))
  have hupper : ∫⁻ x, gibbsLikelihood Φ x ∂μ ≤ 1 := by
    calc
      ∫⁻ x, gibbsLikelihood Φ x ∂μ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono hle
      _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
  have hpos : ∀ x, gibbsLikelihood Φ x ≠ 0 := by
    intro x
    unfold Φ gibbsLikelihood
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsup : Function.support (gibbsLikelihood Φ) = Set.univ := by
    ext x
    simp [Function.mem_support, hpos x]
  have hlower : 0 < ∫⁻ x, gibbsLikelihood Φ x ∂μ := by
    rw [lintegral_pos_iff_support hmeas, hsup, measure_univ]
    exact one_pos
  exact ⟨hlower, hupper⟩

/-- On the state set, the noise fiber of the joint rectangle is a translated observation. -/
private theorem gaussian_joint_fiber {X : Type*} [MeasurableSpace X] {q : ℕ}
    (G : X → EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (f : X × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) × X)
    (hf : f = fun p ↦ (G p.1 + p.2, p.1))
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : MeasurableSet A)
    (B : Set X) (x : X) :
    (multivariateGaussian 0 Γ) (Prod.mk x ⁻¹' (f ⁻¹' (A ×ˢ B))) =
      B.indicator (fun x ↦ (multivariateGaussian (G x) Γ) A) x := by
  rw [hf]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have hset : Prod.mk x ⁻¹' ((fun p : X × EuclideanSpace ℝ (Fin q) ↦
        (G p.1 + p.2, p.1)) ⁻¹' (A ×ˢ B)) =
        (fun z : EuclideanSpace ℝ (Fin q) ↦ z + G x) ⁻¹' A := by
      ext z
      simp only [mem_preimage, mem_prod, hx, and_true]
      rw [add_comm]
    rw [hset, ← Measure.map_apply (by fun_prop) hA,
      multivariateGaussian_zero_map_add hΓ.posSemidef (G x)]
  · rw [indicator_of_notMem hx]
    have hset : Prod.mk x ⁻¹' ((fun p : X × EuclideanSpace ℝ (Fin q) ↦
        (G p.1 + p.2, p.1)) ⁻¹' (A ×ˢ B)) = ∅ := by
      ext z
      simp only [mem_preimage, mem_prod, mem_empty_iff_false, hx, and_false]
    rw [hset, measure_empty]

/-- On a measurable rectangle, the joint law of `(G x + noise, x)` is the observation
integral of the unnormalized Gaussian likelihood. -/
private theorem gaussian_joint_eq_iteratedIntegral {X : Type*} [MeasurableSpace X]
    {q : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → EuclideanSpace ℝ (Fin q)) (hG : Measurable G)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} {B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let joint := (μ.prod (multivariateGaussian 0 Γ)).map
      (fun p : X × EuclideanSpace ℝ (Fin q) ↦ (G p.1 + p.2, p.1))
    let Φ := fun y x ↦ gaussianObservationPotential Γ (y - G x)
    joint (A ×ˢ B) =
      ∫⁻ y in A, ∫⁻ x in B, ENNReal.ofReal (gaussianPDFFactor Γ) *
        gibbsLikelihood (Φ y) x ∂μ ∂(volume : Measure (EuclideanSpace ℝ (Fin q))) := by
  intro joint Φ
  let c : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFFactor Γ)
  let f : X × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) × X :=
    fun p ↦ (G p.1 + p.2, p.1)
  have hf : Measurable f := by
    fun_prop
  have hpre : MeasurableSet (f ⁻¹' (A ×ˢ B)) := hf (hA.prod hB)
  have hslice (x : X) := gaussian_joint_fiber G hΓ f rfl hA B x
  have hpdf (x : X) : (multivariateGaussian (G x) Γ) A =
      ∫⁻ y in A, c * gibbsLikelihood (Φ y) x ∂volume := by
    rw [multivariateGaussian_eq_withDensity hΓ (G x), withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    rw [multivariateGaussianPDF_eq_factor_mul_gibbs hΓ (G x) y]
    simp only [c, Φ, gibbsLikelihood]
  have hbody : Measurable (fun p : X × EuclideanSpace ℝ (Fin q) ↦
      c * gibbsLikelihood (Φ p.2) p.1) := by
    have hgib : Measurable (fun p : X × EuclideanSpace ℝ (Fin q) ↦
        gibbsLikelihood (Φ p.2) p.1) := by
      unfold Φ gibbsLikelihood gaussianObservationPotential
      fun_prop
    exact hgib.const_mul c
  have hswap :
      ∫⁻ x in B, ∫⁻ y in A, c * gibbsLikelihood (Φ y) x ∂volume ∂μ =
        ∫⁻ y in A, ∫⁻ x in B, c * gibbsLikelihood (Φ y) x ∂μ ∂volume := by
    rw [← setLIntegral_prod (μ := μ)
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin q))))
        (f := fun p ↦ c * gibbsLikelihood (Φ p.2) p.1)
        ((hbody.aemeasurable
          (μ := μ.prod (volume : Measure (EuclideanSpace ℝ (Fin q))))).restrict),
      setLIntegral_prod_symm (μ := μ)
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin q))))
        (f := fun p ↦ c * gibbsLikelihood (Φ p.2) p.1)
        ((hbody.aemeasurable
          (μ := μ.prod (volume : Measure (EuclideanSpace ℝ (Fin q))))).restrict)]
  rw [Measure.map_apply hf (hA.prod hB), Measure.prod_apply hpre]
  simp_rw [hslice]
  rw [lintegral_indicator hB]
  simp_rw [hpdf]
  exact hswap

/-- The posterior mass of a measurable set depends measurably on the observation. -/
private theorem measurable_gaussian_posterior {X : Type*} [MeasurableSpace X] {q : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → EuclideanSpace ℝ (Fin q)) (hG : Measurable G)
    (Γ : Matrix (Fin q) (Fin q) ℝ) {B : Set X} (hB : MeasurableSet B) :
    let Φ := fun y x ↦ gaussianObservationPotential Γ (y - G x)
    let π := fun y ↦ posteriorMeasure μ (Φ y)
    Measurable (fun y ↦ π y B) := by
  intro Φ π
  have hgib : Measurable (fun p : X × EuclideanSpace ℝ (Fin q) ↦
      gibbsLikelihood (Φ p.2) p.1) := by
    unfold Φ gibbsLikelihood gaussianObservationPotential
    fun_prop
  have hZmeas : Measurable (fun y ↦ ∫⁻ x, gibbsLikelihood (Φ y) x ∂μ) :=
    hgib.lintegral_prod_left'
  have hBind : Measurable (fun p : X × EuclideanSpace ℝ (Fin q) ↦
      (B ×ˢ Set.univ).indicator (fun q ↦ gibbsLikelihood (Φ q.2) q.1) p) :=
    hgib.indicator (hB.prod MeasurableSet.univ)
  have hBmeas : Measurable (fun y ↦ ∫⁻ x in B, gibbsLikelihood (Φ y) x ∂μ) := by
    have hmem (x : X) (y : EuclideanSpace ℝ (Fin q)) :
        (B ×ˢ Set.univ).indicator (fun q ↦ gibbsLikelihood (Φ q.2) q.1) (x, y) =
          B.indicator (fun x ↦ gibbsLikelihood (Φ y) x) x := by
      by_cases hx : x ∈ B
      · simp [hx, indicator_of_mem, mem_prod]
      · simp [hx, indicator_of_notMem, mem_prod]
    simpa [hmem, lintegral_indicator hB] using hBind.lintegral_prod_left'
  have hform : (fun y ↦ π y B) = fun y ↦ (∫⁻ x, gibbsLikelihood (Φ y) x ∂μ)⁻¹ *
      ∫⁻ x in B, gibbsLikelihood (Φ y) x ∂μ := by
    funext y
    simp only [π]
    rw [posteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hB]
  rw [hform]
  exact hZmeas.inv.mul hBmeas

/-- The integrated Gaussian likelihood times the posterior mass is the restricted likelihood. -/
private theorem gaussian_likelihood_mul_posterior {X : Type*} [MeasurableSpace X]
    {q : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → EuclideanSpace ℝ (Fin q)) (hG : Measurable G)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin q)) {B : Set X} (hB : MeasurableSet B) :
    let Φ := fun x ↦ gaussianObservationPotential Γ (y - G x)
    (∫⁻ x, ENNReal.ofReal (gaussianPDFFactor Γ) * gibbsLikelihood Φ x ∂μ) *
        (posteriorMeasure μ Φ) B =
      ∫⁻ x in B, ENNReal.ofReal (gaussianPDFFactor Γ) *
        gibbsLikelihood Φ x ∂μ := by
  intro Φ
  let c : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFFactor Γ)
  have hc : ENNReal.ofReal (gaussianPDFFactor Γ) = c := rfl
  rw [hc]
  have hm : Measurable (fun x ↦ gibbsLikelihood Φ x) := by
    unfold Φ gibbsLikelihood gaussianObservationPotential
    fun_prop
  have hbounds := gaussianObservation_normalizer_bounds μ G hG hΓ y
  have hZne : (∫⁻ x, gibbsLikelihood Φ x ∂μ) ≠ 0 := by
    simpa [Φ] using hbounds.1.ne'
  have hZtop : (∫⁻ x, gibbsLikelihood Φ x ∂μ) ≠ ∞ := by
    simpa [Φ] using ne_top_of_le_ne_top ENNReal.one_ne_top hbounds.2
  let Z := ∫⁻ x, gibbsLikelihood Φ x ∂μ
  let w := ∫⁻ x in B, gibbsLikelihood Φ x ∂μ
  have hfull : ∫⁻ x, c * gibbsLikelihood Φ x ∂μ = c * Z :=
    lintegral_const_mul c hm
  have hset : ∫⁻ x in B, c * gibbsLikelihood Φ x ∂μ = c * w := by
    have hind : B.indicator (fun x ↦ c * gibbsLikelihood Φ x) =
        fun x ↦ c * B.indicator (fun x ↦ gibbsLikelihood Φ x) x := by
      funext x
      by_cases hx : x ∈ B
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, mul_zero]
    rw [← lintegral_indicator hB, hind, lintegral_const_mul c (hm.indicator hB),
      lintegral_indicator hB]
  rw [posteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hB, hfull]
  calc
    (c * Z) * (Z⁻¹ * w) = c * (Z * (Z⁻¹ * w)) := by rw [mul_assoc]
    _ = c * ((Z * Z⁻¹) * w) := by rw [mul_assoc]
    _ = c * (1 * w) := by rw [ENNReal.mul_inv_cancel hZne hZtop]
    _ = c * w := by rw [one_mul]
    _ = ∫⁻ x in B, c * gibbsLikelihood Φ x ∂μ := hset.symm

/-- **Gap 22.12.** With independent nondegenerate Gaussian noise, the normalized
likelihood disintegrates the joint law of observation and state. -/
theorem gaussian_posterior_disintegrates {X : Type*} [MeasurableSpace X]
    {q : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → EuclideanSpace ℝ (Fin q)) (hG : Measurable G)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.PosDef) :
    let joint := (μ.prod (multivariateGaussian 0 Γ)).map
      (fun p : X × EuclideanSpace ℝ (Fin q) ↦ (G p.1 + p.2, p.1))
    let Φ := fun y x ↦ gaussianObservationPotential Γ (y - G x)
    let π := fun y ↦ posteriorMeasure μ (Φ y)
    (∀ y, 0 < (∫⁻ x, gibbsLikelihood (Φ y) x ∂μ) ∧ (∫⁻ x, gibbsLikelihood (Φ y) x ∂μ) ≤ 1) ∧
    ∀ (A : Set (EuclideanSpace ℝ (Fin q))) (B : Set X),
      MeasurableSet A → MeasurableSet B →
      Measurable (fun y ↦ π y B) ∧
        joint (A ×ˢ B) = ∫⁻ y in A, π y B ∂(joint.map Prod.fst) := by
  intro joint Φ π
  refine ⟨fun y ↦ by simpa [Φ] using gaussianObservation_normalizer_bounds μ G hG hΓ y, ?_⟩
  intro A B hA hB
  let c : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFFactor Γ)
  have hrect : joint (A ×ˢ B) =
      ∫⁻ y in A, ∫⁻ x in B, c * gibbsLikelihood (Φ y) x ∂μ ∂volume := by
    simpa [joint, Φ, c] using gaussian_joint_eq_iteratedIntegral μ G hG hΓ hA hB
  have hπmeas : Measurable (fun y ↦ π y B) := by
    simpa [Φ, π] using measurable_gaussian_posterior μ G hG Γ hB
  have hgib : Measurable (fun p : X × EuclideanSpace ℝ (Fin q) ↦
      gibbsLikelihood (Φ p.2) p.1) := by
    unfold Φ gibbsLikelihood gaussianObservationPotential
    fun_prop
  have hdens : Measurable (fun y ↦ ∫⁻ x, c * gibbsLikelihood (Φ y) x ∂μ) :=
    (hgib.const_mul c).lintegral_prod_left'
  have hmarg : joint.map Prod.fst =
      volume.withDensity (fun y ↦ ∫⁻ x, c * gibbsLikelihood (Φ y) x ∂μ) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_fst hS, withDensity_apply _ hS]
    have hfst : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set X) := by
      ext p
      simp
    rw [hfst]
    have huniv := gaussian_joint_eq_iteratedIntegral μ G hG hΓ hS MeasurableSet.univ
    simpa [joint, Φ, c, setLIntegral_univ] using huniv
  refine ⟨hπmeas, ?_⟩
  rw [hmarg, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens hπmeas hA, hrect]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  rw [Pi.mul_apply]
  simpa [Φ, π, c] using (gaussian_likelihood_mul_posterior μ G hG hΓ y hB).symm

/-- On a set where both arguments are at most `M`, the exponential difference satisfies
the mean-value Lipschitz bound with constant `exp M`. -/
private theorem abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have bound {x y : ℝ} (h : y ≤ x) (hx : x ≤ M) :
      Real.exp x - Real.exp y ≤ Real.exp M * (x - y) := calc
    _ = Real.exp x * (1 - Real.exp (y - x)) := by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp x * (x - y) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (y - x)])
        (Real.exp_nonneg _)
    _ ≤ Real.exp M * (x - y) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr h)
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact bound h hu
  · rw [abs_sub_comm (Real.exp u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact bound h hv

/-- Every probability on a normed measurable space has a closed ball of positive mass. -/
private theorem exists_measure_closedBall_pos_of_isProbabilityMeasure {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ) : ∃ R ≥ r, 0 < μ (Metric.closedBall (0 : X) R) := by
  by_contra! h
  have hnull (n : ℕ) : μ (Metric.closedBall (0 : X) (r + n)) = 0 :=
    nonpos_iff_eq_zero.mp (h (r + n) (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have he : (⋃ n : ℕ, Metric.closedBall (0 : X) (r + n)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ - r)
    exact mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
  have hz := measure_iUnion_null_iff.mpr hnull
  rw [he, measure_univ] at hz
  exact one_ne_zero hz

/-- The inverse square root is Lipschitz on `[δ, ∞)` for positive `δ`. -/
private theorem abs_inv_sqrt_sub_inv_sqrt_le {x y δ : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : δ ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x - y| / (δ * Real.sqrt δ) := by
  have hpx := Real.sqrt_pos.2 (hδ.trans_le hx)
  have hpy := Real.sqrt_pos.2 (hδ.trans_le hy)
  have hden : δ * Real.sqrt δ ≤ (Real.sqrt x * Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    have hxs := Real.sqrt_le_sqrt hx
    have hys := Real.sqrt_le_sqrt hy
    have hm : δ ≤ Real.sqrt x * Real.sqrt y := by
      rw [← Real.mul_self_sqrt hδ.le]
      exact mul_le_mul hxs hys (Real.sqrt_nonneg _) hpx.le
    have hs : Real.sqrt δ ≤ Real.sqrt x + Real.sqrt y := hxs.trans (le_add_of_nonneg_right hpy.le)
    exact mul_le_mul hm hs (Real.sqrt_nonneg _) (by positivity)
  have he : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / ((Real.sqrt x * Real.sqrt y) * (Real.sqrt x + Real.sqrt y)) := by
    field_simp [hpx.ne', hpy.ne', (add_pos hpx hpy).ne']
    have hx' := Real.sq_sqrt (hδ.trans_le hx).le
    have hy' := Real.sq_sqrt (hδ.trans_le hy).le
    linear_combination -hx' + hy'
  have hp := mul_pos (mul_pos hpx hpy) (add_pos hpx hpy)
  rw [he, abs_div, abs_of_pos hp, abs_sub_comm y]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- A common upper bound for the potential on a closed ball of positive prior mass
gives a strictly positive lower bound on its normalizer. -/
private theorem exists_gibbsNormalizer_lowerBound {X Y : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y → ℝ) {r : ℝ} (hr : 0 < r)
    (hupp : ∀ R > (0 : ℝ), ∃ M : ℝ, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → Φ x y ≤ M)
    (hI : ∀ y, ‖y‖ ≤ r → Integrable (fun x ↦ Real.exp (-Φ x y)) μ) :
    ∃ δ > (0 : ℝ), ∀ y, ‖y‖ ≤ r → δ ≤ ∫ x, Real.exp (-Φ x y) ∂μ := by
  obtain ⟨R, hR, hmass⟩ := exists_measure_closedBall_pos_of_isProbabilityMeasure μ r
  obtain ⟨M, hM⟩ := hupp R (hr.trans_le hR)
  let S := Metric.closedBall (0 : X) R
  have hp : 0 < (μ S).toReal :=
    ENNReal.toReal_pos hmass.ne' (measure_ne_top μ S)
  refine ⟨(μ S).toReal * Real.exp (-M), mul_pos hp (Real.exp_pos _), fun y hy ↦ ?_⟩
  have hconstant : (μ S).toReal * Real.exp (-M) = ∫ x in S, Real.exp (-M) ∂μ := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [hconstant]
  apply le_trans (setIntegral_mono_on (integrable_const _) (hI y hy).integrableOn
    Metric.isClosed_closedBall.measurableSet ?_)
  · exact setIntegral_le_integral (hI y hy) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  · intro x hx
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact hM x y (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx) (hy.trans hR)

/-- The upper envelope and the data-Lipschitz envelope for a positive power of the
Gibbs likelihood, obtained from the corresponding bounds on the potential. -/
private theorem gibbsLikelihoodPower_bounds {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (Φ : X → Y → ℝ) {M ε L r : ℝ}
    (hM : ∀ x y, ‖y‖ ≤ r → M - ε * ‖x‖ ^ 2 ≤ Φ x y)
    (hLip : ∀ x y z, ‖y‖ ≤ r → ‖z‖ ≤ r →
      |Φ x y - Φ x z| ≤ L * Real.exp (ε * ‖x‖ ^ 2) * ‖y - z‖) :
    let E (p : ℝ) (x : X) := Real.exp (p * ‖x‖ ^ 2)
    let F (p : ℝ) (y : Y) (x : X) := Real.exp (-p * Φ x y)
    let D (p : ℝ) := Real.exp (-p * M) * p * L
    (∀ {p : ℝ}, 0 ≤ p → ∀ y, ‖y‖ ≤ r → ∀ x,
      F p y x ≤ Real.exp (-p * M) * E (p * ε) x) ∧
    (∀ {p : ℝ}, 0 ≤ p → ∀ y z, ‖y‖ ≤ r → ‖z‖ ≤ r → ∀ x,
      |F p y x - F p z x| ≤ D p * E ((p + 1) * ε) x * ‖y - z‖) := by
  intro E F D
  have hbound {p : ℝ} (hp : 0 ≤ p) (y : Y) (hy : ‖y‖ ≤ r) (x : X) :
      F p y x ≤ Real.exp (-p * M) * E (p * ε) x := by
    dsimp only [F, E]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hM x y hy) hp]
  have hdiff {p : ℝ} (hp : 0 ≤ p) (y z : Y) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r)
      (x : X) : |F p y x - F p z x| ≤ D p * E ((p + 1) * ε) x * ‖y - z‖ := by
    have hφ (v : Y) (hv : ‖v‖ ≤ r) : -p * Φ x v ≤ -p * M + p * ε * ‖x‖ ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (hM x v hv) hp]
    calc
      _ ≤ Real.exp (-p * M + p * ε * ‖x‖ ^ 2) *
          |-p * Φ x y - (-p * Φ x z)| := abs_exp_sub_exp_le (hφ y hy) (hφ z hz)
      _ ≤ Real.exp (-p * M + p * ε * ‖x‖ ^ 2) * (p * (L * E ε x * ‖y - z‖)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (hLip x y z hy hz) hp
      _ = _ := by
        dsimp only [E, D]
        rw [Real.exp_add]
        have he : (p + 1) * ε * ‖x‖ ^ 2 = p * ε * ‖x‖ ^ 2 + ε * ‖x‖ ^ 2 := by ring
        rw [he, Real.exp_add]
        ring
  exact ⟨@hbound, @hdiff⟩

/-- An integrable envelope on a pointwise difference controls the difference of
the two normalizing integrals. -/
private theorem abs_integral_sub_integral_le_of_abs_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g E : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hE : Integrable E μ) (D d : ℝ) (h : ∀ x, |f x - g x| ≤ D * E x * d) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ D * (∫ x, E x ∂μ) * d := by
  rw [← integral_sub hf hg]
  have h₁ := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x)
  simp only [Real.norm_eq_abs] at h₁
  have h₂ := integral_mono (hf.sub hg).abs ((hE.const_mul D).mul_const d) h
  rw [integral_mul_const, integral_const_mul] at h₂
  exact h₁.trans h₂

/-- To compare scaled likelihoods, use the error in the likelihood at the first
scale and the error in the scale times the second likelihood. -/
private theorem abs_scaled_likelihood_sub_le {U V f g K₁ K₂ K₃ K₄ : ℝ}
    (hU : 0 ≤ U) (hg : 0 ≤ g) (h₁ : U ≤ K₁) (h₂ : |f - g| ≤ K₂)
    (h₃ : |U - V| ≤ K₃) (h₄ : g ≤ K₄) :
    |U * f - V * g| ≤ K₁ * K₂ + K₃ * K₄ := by
  calc
    _ = |U * (f - g) + (U - V) * g| := by
      congr 1
      ring
    _ ≤ |U * (f - g)| + |(U - V) * g| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hU, abs_of_nonneg hg]
      exact add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (hU.trans h₁))
        (mul_le_mul h₃ h₄ hg ((abs_nonneg _).trans h₃))

/-- A bound on a density difference by a half-power exponential moment gives the
squared integral bound by the full exponential moment. -/
private theorem integral_sq_le_of_abs_le_exp {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] {μ : Measure X} {a A d : ℝ} {f : X → ℝ}
    (hf : Measurable f) (hmom : Integrable (fun x : X ↦ Real.exp (a * ‖x‖ ^ 2)) μ)
    (hroot : ∀ x, |f x| ≤ A * Real.exp ((a / 2) * ‖x‖ ^ 2) * d) :
    (∫ x, f x ^ 2 ∂μ) ≤ A ^ 2 * (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂μ) * d ^ 2 := by
  have hsq (x : X) : f x ^ 2 ≤ (A ^ 2 * Real.exp (a * ‖x‖ ^ 2)) * d ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hroot x) 2
    rw [sq_abs, mul_pow, mul_pow] at hh
    have he : Real.exp ((a / 2) * ‖x‖ ^ 2) ^ 2 = Real.exp (a * ‖x‖ ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rwa [he] at hh
  have hI := (hmom.const_mul (A ^ 2)).mul_const (d ^ 2)
  have hi : Integrable (fun x ↦ f x ^ 2) μ := by
    apply hI.mono' (hf.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq x
  have h := integral_mono hi hI hsq
  rwa [integral_mul_const, integral_const_mul] at h

/-- The normalized square root of a Gibbs density is the half-power likelihood
times the inverse square root of the normalizing integral. -/
private theorem sqrt_exp_div_eq_inv_sqrt_mul_exp_half (u Z : ℝ) :
    Real.sqrt (Real.exp (-u) / Z) = (Real.sqrt Z)⁻¹ * Real.exp (-(1 / 2 : ℝ) * u) := by
  rw [Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_half, div_eq_mul_inv, mul_comm]
  congr 2
  ring

/-- Under an exponential moment bound, the Gibbs likelihood is integrable and
its normalizer is uniformly positive on bounded data. -/
private theorem gibbsLikelihood_integrable_and_normalizer_pos {X Y : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y → ℝ)
    (hΦ : ∀ y, Measurable (fun x ↦ Φ x y))
    {r a M ε : ℝ} (hr : 0 < r) (hεa : ε ≤ a)
    (hmom : Integrable (fun x : X ↦ Real.exp (a * ‖x‖ ^ 2)) μ)
    (hupp : ∀ R > (0 : ℝ), ∃ M : ℝ, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → Φ x y ≤ M)
    (hbound : ∀ y, ‖y‖ ≤ r → ∀ x,
      Real.exp (-Φ x y) ≤ Real.exp (-M) * Real.exp (ε * ‖x‖ ^ 2)) :
    (∀ y, ‖y‖ ≤ r → Integrable (fun x ↦ Real.exp (-Φ x y)) μ) ∧
    ∃ δ > (0 : ℝ), ∀ y, ‖y‖ ≤ r → δ ≤ ∫ x, Real.exp (-Φ x y) ∂μ := by
  have hI (y : Y) (hy : ‖y‖ ≤ r) : Integrable (fun x ↦ Real.exp (-Φ x y)) μ := by
    apply (hmom.const_mul (Real.exp (-M))).mono'
    · exact (Real.continuous_exp.measurable.comp (hΦ y).neg).aestronglyMeasurable
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact (hbound y hy x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hεa (sq_nonneg _))) (Real.exp_nonneg _))
  exact ⟨hI, exists_gibbsNormalizer_lowerBound μ Φ hr hupp hI⟩

/-- The squared difference of normalized likelihood roots inherits the integrable
envelope of the root difference and the second root. -/
private theorem integral_sq_normalized_sub_le {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] {μ : Measure X} {a D B P d δ Z₁ Z₂ : ℝ} {f g : X → ℝ}
    (hmom : Integrable (fun x : X ↦ Real.exp (a * ‖x‖ ^ 2)) μ)
    (hf : Measurable f) (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    (hδ : 0 < δ) (hZ₁ : δ ≤ Z₁)
    (hR : |(Real.sqrt Z₁)⁻¹ - (Real.sqrt Z₂)⁻¹| ≤ B * d)
    (hdiff : ∀ x, |f x - g x| ≤ D * Real.exp ((a / 2) * ‖x‖ ^ 2) * d)
    (hbound : ∀ x, g x ≤ P * Real.exp ((a / 2) * ‖x‖ ^ 2)) :
    (∫ x, ((Real.sqrt Z₁)⁻¹ * f x - (Real.sqrt Z₂)⁻¹ * g x) ^ 2 ∂μ) ≤
      ((Real.sqrt δ)⁻¹ * D + B * P) ^ 2 * (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂μ) * d ^ 2 := by
  have hm : Measurable (fun x ↦ (Real.sqrt Z₁)⁻¹ * f x - (Real.sqrt Z₂)⁻¹ * g x) :=
    (measurable_const.mul hf).sub (measurable_const.mul hg)
  apply integral_sq_le_of_abs_le_exp hm hmom
  intro x
  have hZ : (Real.sqrt Z₁)⁻¹ ≤ (Real.sqrt δ)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hZ₁)
  exact (abs_scaled_likelihood_sub_le (by positivity) (hg₀ x) hZ (hdiff x) hR (hbound x))
    |>.trans_eq (by ring)

/-- Integrating the likelihood difference controls the change of the inverse
square root of its normalizer. -/
private theorem abs_inv_sqrt_normalizer_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F G E : X → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hE : Integrable E μ) {δ D d : ℝ} (hδ : 0 < δ)
    (h₁ : δ ≤ ∫ x, F x ∂μ) (h₂ : δ ≤ ∫ x, G x ∂μ)
    (hb : ∀ x, |F x - G x| ≤ D * E x * d) :
    |(Real.sqrt (∫ x, F x ∂μ))⁻¹ - (Real.sqrt (∫ x, G x ∂μ))⁻¹| ≤
      (D * (∫ x, E x ∂μ)) / (δ * Real.sqrt δ) * d := calc
  _ ≤ |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| / (δ * Real.sqrt δ) :=
    abs_inv_sqrt_sub_inv_sqrt_le hδ h₁ h₂
  _ ≤ _ := by
    rw [← mul_div_right_comm]
    exact div_le_div_of_nonneg_right (abs_integral_sub_integral_le_of_abs_sub_le hF hG hE D d hb)
      (by positivity)

/-- **Gap 22.13.** The quantitative likelihood conditions and a Fernique bound
give local Lipschitz continuity of the posterior in Hellinger distance.
The conclusion is written for the squared distance. -/
theorem hellingerSq_le_of_exponential_moment {X Y : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y → ℝ)
    (hΦ : ∀ y, Measurable (fun x ↦ Φ x y))
    (hmom : ∃ a > (0 : ℝ), Integrable (fun x : X ↦ Real.exp (a * ‖x‖ ^ 2)) μ)
    (hlow : ∀ ε r : ℝ, 0 < ε → 0 < r →
      ∃ M : ℝ, ∀ x y, ‖y‖ ≤ r → M - ε * ‖x‖ ^ 2 ≤ Φ x y)
    (hupp : ∀ r > (0 : ℝ), ∃ M : ℝ, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → Φ x y ≤ M)
    (hLip : ∀ ε r : ℝ, 0 < ε → 0 < r →
      ∃ C ≥ (0 : ℝ), ∀ x y z, ‖y‖ ≤ r → ‖z‖ ≤ r →
        |Φ x y - Φ x z| ≤ C * Real.exp (ε * ‖x‖ ^ 2) * ‖y - z‖)
    {r : ℝ} (hr : 0 < r) :
    let Z := fun y ↦ ∫ x, Real.exp (-Φ x y) ∂μ
    let rootDensity := fun y x ↦ Real.sqrt (Real.exp (-Φ x y) / Z y)
    ∃ C ≥ (0 : ℝ), ∀ y z, ‖y‖ ≤ r → ‖z‖ ≤ r →
      0 < Z y ∧ 0 < Z z ∧
      (∫ x, (rootDensity y x - rootDensity z x) ^ 2 ∂μ) / 2 ≤ C * ‖y - z‖ ^ 2 := by
  intro Z rootDensity
  obtain ⟨a, ha, hmom⟩ := hmom
  let ε := a / 4
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := hlow ε r hε hr
  obtain ⟨L, hL, hLip⟩ := hLip ε r hε hr
  let E (p : ℝ) (x : X) := Real.exp (p * ‖x‖ ^ 2)
  let F (p : ℝ) (y : Y) (x : X) := Real.exp (-p * Φ x y)
  let D (p : ℝ) := Real.exp (-p * M) * p * L
  have hF p y : Measurable (F p y) := by
    have := hΦ y
    dsimp [F]
    fun_prop
  have hD {p : ℝ} (hp : 0 ≤ p) : 0 ≤ D p := by dsimp only [D]; positivity
  obtain ⟨hbound, hdiff⟩ := gibbsLikelihoodPower_bounds Φ hM hLip
  have hmon {p q : ℝ} (hpq : p ≤ q) (x : X) : E p x ≤ E q x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq (sq_nonneg _))
  obtain ⟨hI', δ, hδ, hZδ⟩ := gibbsLikelihood_integrable_and_normalizer_pos μ Φ hΦ hr
    (ε := ε) (by dsimp [ε]; linarith) hmom hupp (fun y hy x ↦ by
      simpa only [E, F, neg_mul, one_mul] using hbound zero_le_one y hy x)
  have hI (y : Y) (hy : ‖y‖ ≤ r) : Integrable (F 1 y) μ := by
    simpa only [F, neg_mul, one_mul] using hI' y hy
  have hZ y : Z y = ∫ x, F 1 y x ∂μ := by simp only [Z, F, neg_mul, one_mul]
  have hJ : 0 ≤ ∫ x, E a x ∂μ := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  let B := (D 1 * (∫ x, E a x ∂μ)) / (δ * Real.sqrt δ)
  let A := (Real.sqrt δ)⁻¹ * D (1 / 2) + B * Real.exp (-(1 / 2) * M)
  refine ⟨A ^ 2 * (∫ x, E a x ∂μ) / 2, by positivity, ?_⟩
  intro y z hy hz
  have hy₀ : δ ≤ Z y := hZδ y hy
  have hz₀ : δ ≤ Z z := hZδ z hz
  refine ⟨hδ.trans_le hy₀, hδ.trans_le hz₀, ?_⟩
  have hR : |(Real.sqrt (Z y))⁻¹ - (Real.sqrt (Z z))⁻¹| ≤ B * ‖y - z‖ := by
    rw [hZ, hZ]
    refine abs_inv_sqrt_normalizer_sub_le (hI y hy) (hI z hz) hmom hδ
      (hZ y ▸ hy₀) (hZ z ▸ hz₀) fun x ↦ ?_
    refine (hdiff zero_le_one y z hy hz x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (hmon (by dsimp [ε]; linarith) x) (hD zero_le_one)
  have hf (v : Y) (x : X) : rootDensity v x = (Real.sqrt (Z v))⁻¹ * F (1 / 2) v x :=
    sqrt_exp_div_eq_inv_sqrt_mul_exp_half (Φ x v) (Z v)
  simp only [hf, E, A]
  have h := integral_sq_normalized_sub_le hmom (hF (1 / 2) y) (hF (1 / 2) z)
    (fun _ ↦ Real.exp_nonneg _) hδ hy₀ hR
    (fun x ↦ (hdiff (p := (1 / 2 : ℝ)) (by norm_num) y z hy hz x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmon (q := a / 2) (by dsimp [ε]; linarith) x) (hD (by norm_num))) (norm_nonneg _)))
    (fun x ↦ (hbound (p := (1 / 2 : ℝ)) (by norm_num) z hz x).trans
      (mul_le_mul_of_nonneg_left (hmon (q := a / 2) (by dsimp [ε]; linarith) x)
        (Real.exp_nonneg _)))
  dsimp only [D] at h ⊢
  linarith only [h]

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

open TauCeti.Probability

/-- A congruent copy `M C Mᵀ` of a positive semidefinite matrix stays positive semidefinite. -/
private theorem posSemidef_mul_mul_transpose {n : ℕ} {M C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) : (M * C * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same M

/-- Process noise makes the predicted covariance positive definite, even if `C` is singular. -/
private theorem posDef_mul_transpose_add {n : ℕ} {M C Q : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hQ : Q.PosDef) : (M * C * Mᵀ + Q).PosDef :=
  PosDef.posSemidef_add (posSemidef_mul_mul_transpose hC) hQ

/-- The information matrix `S⁻¹ + Hᵀ Γ⁻¹ H` is positive definite. -/
private theorem posDef_inv_add_observation {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) : (S⁻¹ + Hᵀ * Γ⁻¹ * H).PosDef := by
  refine hS.inv.add_posSemidef ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.posSemidef.conjTranspose_mul_mul_same H

/-- The law of `M x + z` for independent `x ~ N(m, C)` and `z ~ N(0, Q)` is
`N(M m, M C Mᵀ + Q)`. The prior covariance may be singular. -/
private theorem map_prod_add_eq_multivariateGaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {C Q : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ (Fin n)) :
    ((multivariateGaussian m C).prod (multivariateGaussian 0 Q)).map
        (fun p ↦ M.toEuclideanLin p.1 + p.2) =
      multivariateGaussian (M.toEuclideanLin m) (M * C * Mᵀ + Q) := by
  have hMC : (M * C * Mᵀ).PosSemidef := posSemidef_mul_mul_transpose hC
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin x + 0) =
      fun x ↦ M.toEuclideanLin x := by
    funext x
    rw [add_zero]
  have hpush : (multivariateGaussian m C).map (fun x ↦ M.toEuclideanLin x) =
      multivariateGaussian (M.toEuclideanLin m) (M * C * Mᵀ) := by
    rw [← hzero, map_affine_multivariateGaussian m hC M 0]
    simp only [add_zero]
  have hadd : ((multivariateGaussian m C).prod (multivariateGaussian 0 Q)).map
      (fun p ↦ M.toEuclideanLin p.1 + p.2) =
      (multivariateGaussian m C).map (fun x ↦ M.toEuclideanLin x) ∗
        (multivariateGaussian 0 Q).map (fun z ↦ z) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hadd, Measure.map_id', hpush, multivariateGaussian_conv_multivariateGaussian _ _ hMC hQ,
    add_zero]

/-- A real symmetric quadratic form expands by polarization. -/
private theorem inner_sub_toEuclideanLin_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x m : EuclideanSpace ℝ ι) :
    inner ℝ (x - m) (A.toEuclideanLin (x - m)) =
      inner ℝ x (A.toEuclideanLin x) - 2 * inner ℝ x (A.toEuclideanLin m) +
        inner ℝ m (A.toEuclideanLin m) := by
  have hsym (u v : EuclideanSpace ℝ ι) :
      inner ℝ u (A.toEuclideanLin v) = inner ℝ (A.toEuclideanLin u) v := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [(A.toEuclideanLin).map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym m x,
    real_inner_comm x (A.toEuclideanLin m)]
  ring

/-- A Hermitian form tested on `B x` against `y` is the transposed congruence tested on `x`. -/
private theorem inner_hermitian_toEuclideanLin_comp {n p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y (A.toEuclideanLin (B.toEuclideanLin x)) =
      inner ℝ x ((Bᵀ * A).toEuclideanLin y) := by
  have hsym (u v : EuclideanSpace ℝ (Fin p)) :
      inner ℝ u (A.toEuclideanLin v) = inner ℝ (A.toEuclideanLin u) v := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [hsym, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    real_inner_comm x (B.conjTranspose.toEuclideanLin (A.toEuclideanLin y)),
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The quadratic form of `A` at `H x` is the quadratic form of `Hᵀ A H`. -/
private theorem inner_toEuclideanLin_congruence {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (H.toEuclideanLin x) (A.toEuclideanLin (H.toEuclideanLin x)) =
      inner ℝ x ((Hᵀ * A * H).toEuclideanLin x) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin H A x

/-- For positive reals, the ratio of the reciprocal square roots is the square root of the
reciprocal ratio. -/
private theorem rpow_neg_half_div_rpow_neg_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (-(1 : ℝ) / 2) / b ^ (-(1 : ℝ) / 2) = (b / a) ^ ((1 : ℝ) / 2) := by
  have hexp : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
  rw [hexp, Real.rpow_neg ha.le, Real.rpow_neg hb.le, inv_div_inv, ← Real.div_rpow hb.le ha.le]

/-- Completing the square in the Kalman information form. The prior quadratic form plus the
Gaussian observation form differs from the posterior quadratic form by a constant. -/
private theorem kalman_information_quadratic {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat)) +
        inner ℝ (y - H.toEuclideanLin x)
          ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) =
      inner ℝ (x - (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
          ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
        ((S⁻¹ + Hᵀ * Γ⁻¹ * H).toEuclideanLin
          (x - (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))) +
        (inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
          inner ℝ ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
            ((S⁻¹ + Hᵀ * Γ⁻¹ * H).toEuclideanLin
              ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
                ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)))) := by
  let P := S⁻¹ + Hᵀ * Γ⁻¹ * H
  have hP : P.PosDef := posDef_inv_add_observation hS hΓ H
  let v := (S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y
  let mnew := P⁻¹.toEuclideanLin v
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hPm : P.toEuclideanLin mnew = v := by
    unfold mnew
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hPmap : P.toEuclideanLin =
      (S⁻¹).toEuclideanLin + (Hᵀ * Γ⁻¹ * H).toEuclideanLin := by
    unfold P
    rw [map_add]
  have hqS := inner_sub_toEuclideanLin_sub hS.inv.isHermitian x mhat
  have hqO := inner_sub_toEuclideanLin_sub hΓ.inv.isHermitian y (H.toEuclideanLin x)
  have hqP := inner_sub_toEuclideanLin_sub hP.isHermitian x mnew
  have hcross := inner_hermitian_toEuclideanLin_comp hΓ.inv.isHermitian H y x
  have hcong := inner_toEuclideanLin_congruence H Γ⁻¹ x
  have hxsplit : inner ℝ x v = inner ℝ x ((S⁻¹).toEuclideanLin mhat) +
      inner ℝ x ((Hᵀ * Γ⁻¹).toEuclideanLin y) := by
    unfold v
    rw [inner_add_right]
  have hPx : inner ℝ x (P.toEuclideanLin x) =
      inner ℝ x ((S⁻¹).toEuclideanLin x) +
        inner ℝ x ((Hᵀ * Γ⁻¹ * H).toEuclideanLin x) := by
    rw [hPmap, LinearMap.add_apply, inner_add_right]
  have hL : inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat)) +
      inner ℝ (y - H.toEuclideanLin x)
        ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) =
      inner ℝ x (P.toEuclideanLin x) - 2 * inner ℝ x v +
        inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) +
          inner ℝ y ((Γ⁻¹).toEuclideanLin y) := by
    rw [hqS, hqO, hcross, hcong, hPx, hxsplit]
    ring
  have hR : inner ℝ (x - mnew) (P.toEuclideanLin (x - mnew)) +
      (inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
        inner ℝ mnew (P.toEuclideanLin mnew)) =
      inner ℝ x (P.toEuclideanLin x) - 2 * inner ℝ x v +
        inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) +
          inner ℝ y ((Γ⁻¹).toEuclideanLin y) := by
    rw [hqP, hPm]
    ring
  exact hL.trans hR.symm

/-- Reweighting a nondegenerate Gaussian density by a Gaussian observation multiplies it by a
positive constant independent of the state and produces the information-form posterior density. -/
private theorem exists_kalman_density_factor {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF mhat S x * ENNReal.ofReal (Real.exp
        (-gaussianObservationPotential Γ (y - H.toEuclideanLin x))) =
        ENNReal.ofReal K * multivariateGaussianPDF
          ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
          (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹ x := by
  let P := S⁻¹ + Hᵀ * Γ⁻¹ * H
  have hP : P.PosDef := posDef_inv_add_observation hS hΓ H
  let _ := hP.isUnit.invertible
  let mnew := P⁻¹.toEuclideanLin ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)
  have hCnew : P⁻¹.PosDef := hP.inv
  have hprec : (P⁻¹)⁻¹ = P := inv_inv_of_invertible P
  let c := inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
    inner ℝ mnew (P.toEuclideanLin mnew)
  let K := (P⁻¹.det / S.det) ^ ((1 : ℝ) / 2) * Real.exp (-c / 2)
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (Real.rpow_pos_of_pos (div_pos hCnew.det_pos hS.det_pos) _) (Real.exp_pos _)
  refine ⟨K, hK, fun x ↦ ?_⟩
  have hquad := kalman_information_quadratic hS hΓ H mhat y x
  have hprior := congrFun (multivariateGaussianPDFReal_def mhat S) x
  have hpost := congrFun (multivariateGaussianPDFReal_def mnew P⁻¹) x
  rw [hprec] at hpost
  have hΦ : gaussianObservationPotential Γ (y - H.toEuclideanLin x) =
      inner ℝ (y - H.toEuclideanLin x)
        ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) / 2 := rfl
  let pref := (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2)
  let aS := S.det ^ (-(1 : ℝ) / 2)
  let aC := P⁻¹.det ^ (-(1 : ℝ) / 2)
  let qS := inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat))
  let qO := inner ℝ (y - H.toEuclideanLin x)
    ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x))
  let qP := inner ℝ (x - mnew) (P.toEuclideanLin (x - mnew))
  have hsum : qS + qO = qP + c := hquad
  have hexp : Real.exp (-qS / 2) * Real.exp (-(qO / 2)) =
      Real.exp (-qP / 2) * Real.exp (-c / 2) := by
    have hneg : -(qO / 2) = -qO / 2 := by ring
    rw [hneg, ← Real.exp_add, ← Real.exp_add]
    have harg : -qS / 2 + -qO / 2 = -qP / 2 + -c / 2 := by
      calc
        -qS / 2 + -qO / 2 = -(qS + qO) / 2 := by ring
        _ = -(qP + c) / 2 := by rw [hsum]
        _ = -qP / 2 + -c / 2 := by ring
    rw [harg]
  have hratio : aS / aC = (P⁻¹.det / S.det) ^ ((1 : ℝ) / 2) := by
    dsimp only [aS, aC]
    exact rpow_neg_half_div_rpow_neg_half hS.det_pos hCnew.det_pos
  have hreal : multivariateGaussianPDFReal mhat S x *
      Real.exp (-gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      K * multivariateGaussianPDFReal mnew P⁻¹ x := by
    rw [hprior, hpost, hΦ]
    dsimp only [pref, aS, aC, qS, qO, qP, K]
    have haCne : aC ≠ 0 := (Real.rpow_pos_of_pos hCnew.det_pos _).ne'
    calc
      pref * aS * Real.exp (-qS / 2) * Real.exp (-(qO / 2)) =
          pref * aS * (Real.exp (-qS / 2) * Real.exp (-(qO / 2))) := by ring
      _ = pref * aS * (Real.exp (-qP / 2) * Real.exp (-c / 2)) := by rw [hexp]
      _ = (pref * aC * Real.exp (-qP / 2)) * ((aS / aC) * Real.exp (-c / 2)) := by
        field_simp [haCne]
      _ = _ := by rw [hratio]; ring
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _), hreal,
    ENNReal.ofReal_mul (le_of_lt hK)]

/-- The normalized reweighting of a nondegenerate Gaussian by a Gaussian observation potential
is the information-form Gaussian posterior. -/
private theorem posteriorMeasure_multivariateGaussian_eq {n p : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    posteriorMeasure (multivariateGaussian mhat S)
        (fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      multivariateGaussian
        ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
          ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
        (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹ := by
  obtain ⟨K, hK, hpoint⟩ := exists_kalman_density_factor hS hΓ H mhat y
  let Cnew := (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹
  let mnew := Cnew.toEuclideanLin
    ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)
  let Φ := fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)
  have hpdf : Measurable (multivariateGaussianPDF mhat S) := measurable_multivariateGaussianPDF _ _
  have hpdfC : Measurable (multivariateGaussianPDF mnew Cnew) :=
    measurable_multivariateGaussianPDF _ _
  have hg : Measurable (gibbsLikelihood Φ) := by
    have hΦ : Measurable Φ := by
      unfold Φ gaussianObservationPotential
      fun_prop
    unfold gibbsLikelihood
    simpa only [Pi.neg_apply] using hΦ.neg.exp.ennreal_ofReal
  have hμ : multivariateGaussian mhat S =
      volume.withDensity (multivariateGaussianPDF mhat S) :=
    multivariateGaussian_eq_withDensity hS mhat
  have hfun : multivariateGaussianPDF mhat S * gibbsLikelihood Φ =
      ENNReal.ofReal K • multivariateGaussianPDF mnew Cnew := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gibbsLikelihood_def]
    exact hpoint x
  have hwith : (multivariateGaussian mhat S).withDensity (gibbsLikelihood Φ) =
      ENNReal.ofReal K • multivariateGaussian mnew Cnew := by
    rw [hμ, ← withDensity_mul _ hpdf hg, hfun, withDensity_smul _ hpdfC,
      ← multivariateGaussian_eq_withDensity (posDef_inv_add_observation hS hΓ H).inv mnew]
  have hZ : ∫⁻ x, gibbsLikelihood Φ x ∂multivariateGaussian mhat S = ENNReal.ofReal K := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwith, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
  rw [posteriorMeasure_def, hZ, hwith, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top, one_smul]

/-- **Gap 22.15.** One prediction and observation step of the Kalman recursion,
including the posterior mean and covariance in information form. The prior covariance
may be singular: the process noise covariance `Q` makes the predicted covariance definite. -/
theorem kalman_posterior_eq_gaussian {n p : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin p) (Fin n) ℝ)
    (C Q : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (hC : C.PosSemidef) (hQ : Q.PosDef) (hΓ : Γ.PosDef)
    (m : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    let pred := (multivariateGaussian m C).prod (multivariateGaussian 0 Q)
    let μ := pred.map (fun p ↦ M.toEuclideanLin p.1 + p.2)
    let Ĉ := M * C * Mᵀ + Q
    let Cnew := (Ĉ⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹
    let mnew := Cnew.toEuclideanLin
      ((Ĉ⁻¹).toEuclideanLin (M.toEuclideanLin m) + (Hᵀ * Γ⁻¹).toEuclideanLin y)
    μ = multivariateGaussian (M.toEuclideanLin m) Ĉ ∧
    Cnew.PosDef ∧
    posteriorMeasure μ (fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      multivariateGaussian mnew Cnew := by
  intro pred μ Ĉ Cnew mnew
  have hμ : μ = multivariateGaussian (M.toEuclideanLin m) Ĉ := by
    simpa [pred, μ, Ĉ] using map_prod_add_eq_multivariateGaussian M hC hQ.posSemidef m
  have hĈ : Ĉ.PosDef := by
    simpa [Ĉ] using posDef_mul_transpose_add hC hQ
  refine ⟨hμ, ?_, ?_⟩
  · simpa [Cnew, Ĉ] using (posDef_inv_add_observation hĈ hΓ H).inv
  · rw [hμ]
    simpa [Ĉ, Cnew, mnew] using
      posteriorMeasure_multivariateGaussian_eq hĈ hΓ H (M.toEuclideanLin m) y

end NASC
