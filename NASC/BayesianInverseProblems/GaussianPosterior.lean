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
# Gaussian priors and posteriors

Cameron–Martin coordinates, Gibbs likelihoods and Gaussian posterior disintegration.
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

end NASC
