module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.BorelCantelli

/-!
# Bayesian inverse problems

Gaussian prior coordinates, observation likelihoods, Hellinger stability and variational
MAP estimators. The linear-Gaussian update uses Mathlib's multivariate Gaussian law
`ProbabilityTheory.multivariateGaussian`. Cameron–Martin nullity uses Mathlib's
second Borel–Cantelli lemma.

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
  sorry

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
  sorry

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
  sorry

end NASC
