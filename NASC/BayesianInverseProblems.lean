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
      (mul_le_mul_of_nonneg_left (hmon (q := a / 2) (by dsimp [ε]; linarith) x) (Real.exp_nonneg _)))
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
