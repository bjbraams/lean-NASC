module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Conservation laws and finite volume methods

Weak and entropy formulations, scalar Riemann solvers, consistency and monotonicity of
finite volume schemes, and small-variation solutions of hyperbolic systems.
The moving-jump calculation uses Mathlib's translation invariance of Lebesgue
measure, Fubini theorem, and improper fundamental theorem of calculus.

## Main definitions

* `NASC.IsConservationTest`: a `C¹` compactly supported test function of `(t, x)`.
* `NASC.IsWeakConservationLaw`: a locally integrable weak solution of `u_t + f(u)_x = 0`,
  `u(0) = u₀`.
* `NASC.IsScalarEntropySolution`: the Kružkov entropy solution of a scalar law.
* `NASC.conservativeUpdate`, `NASC.finiteVolumeReconstruction`: three-point conservative
  schemes and their piecewise constant reconstruction.
* `NASC.IsHyperbolicOn`: strict hyperbolicity with genuinely nonlinear or linearly degenerate
  characteristic fields.

## Main results

* `NASC.isWeakConservationLaw_singleJump_iff` (Rankine–Hugoniot),
  `NASC.exists_scalarEntropySolution_and_contraction` (Kružkov),
  `NASC.isScalarEntropySolution_rarefaction`, `NASC.isScalarEntropySolution_riemann_shock`.
* `NASC.isWeakConservationLaw_of_finiteVolume_limit` (Lax–Wendroff),
  `NASC.monotoneUpdate_entropy_inequality`, `NASC.exists_int_eq_of_positive_stencil_secondMoment`,
  `NASC.upwind_L1_error_le_sqrt_mesh`, `NASC.tadmor_cell_entropy_le`.
* `NASC.exists_selfSimilar_riemann_solution` (Lax),
  `NASC.exists_smallVariation_conservation_semigroup`.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval

/-- A smooth compactly supported test for the weak conservation law. -/
def IsConservationTest (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ

/-- The defining property of `IsConservationTest`. -/
theorem isConservationTest_iff (φ : ℝ × ℝ → ℝ) :
    IsConservationTest φ ↔ ContDiff ℝ 1 φ ∧ HasCompactSupport φ :=
  Iff.rfl

/-- Weak conservation law with the initial term at time zero: `u` and `f ∘ u` are locally
integrable on `[0, ∞) × ℝ`, `u₀` is locally integrable, and the weak identity holds for every
test function. Test functions act on time and space, in that order. The integrability
conditions make every integral in the identity a genuine (non-junk) Bochner integral. -/
def IsWeakConservationLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u₀ : ℝ → E) (u : ℝ → ℝ → E) : Prop :=
  LocallyIntegrableOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) ∧
  LocallyIntegrableOn (fun p : ℝ × ℝ ↦ f (u p.1 p.2)) (Ici (0 : ℝ) ×ˢ univ) ∧
  LocallyIntegrable u₀ ∧
  ∀ φ : ℝ × ℝ → ℝ, IsConservationTest φ →
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) +
    (∫ x : ℝ, φ (0, x) • u₀ x) = 0

/-- The defining property of `IsWeakConservationLaw`. -/
theorem isWeakConservationLaw_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u₀ : ℝ → E) (u : ℝ → ℝ → E) :
    IsWeakConservationLaw f u₀ u ↔
      LocallyIntegrableOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) ∧
      LocallyIntegrableOn (fun p : ℝ × ℝ ↦ f (u p.1 p.2)) (Ici (0 : ℝ) ×ˢ univ) ∧
      LocallyIntegrable u₀ ∧
      ∀ φ : ℝ × ℝ → ℝ, IsConservationTest φ →
        (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) +
        (∫ x : ℝ, φ (0, x) • u₀ x) = 0 :=
  Iff.rfl

/-- An affine shear moves the interface (x=s t) to the fixed coordinate (x=0). -/
def conservationShear (s : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 + s * p.1)
  invFun p := (p.1, p.2 - s * p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Coordinate formula for the conservation-law shear. -/
@[simp] theorem conservationShear_apply (s : ℝ) (p : ℝ × ℝ) :
    conservationShear s p = (p.1, p.2 + s * p.1) := by
  unfold conservationShear
  rfl

/-- The shear preserves differentiability and compact support of a test. -/
theorem IsConservationTest.shear {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (s : ℝ) :
    IsConservationTest (φ ∘ conservationShear s) := by
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, p.2 + s * p.1)) := by fun_prop
  exact ⟨hφ.1.comp hs, hφ.2.comp_homeomorph (conservationShear s)⟩

/-- Compact support of a time slice of a conservation test. -/
theorem IsConservationTest.hasCompactSupport_fst {φ : ℝ × ℝ → ℝ}
    (hφ : IsConservationTest φ) (x : ℝ) :
    HasCompactSupport (fun t ↦ φ (t, x)) := by
  refine HasCompactSupport.intro (hφ.2.image continuous_fst) fun t ht ↦ ?_
  apply image_eq_zero_of_notMem_tsupport
  exact fun h ↦ ht ⟨(t, x), h, rfl⟩

/-- Compact support of a space slice of a conservation test. -/
theorem IsConservationTest.hasCompactSupport_snd {φ : ℝ × ℝ → ℝ}
    (hφ : IsConservationTest φ) (t : ℝ) :
    HasCompactSupport (fun x ↦ φ (t, x)) := by
  refine HasCompactSupport.intro (hφ.2.image continuous_snd) fun x hx ↦ ?_
  apply image_eq_zero_of_notMem_tsupport
  exact fun h ↦ hx ⟨(t, x), h, rfl⟩

/-- The derivatives of the time and space slices are the partial derivatives of the test. -/
theorem IsConservationTest.deriv_slice {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (t x : ℝ) :
    deriv (fun t ↦ φ (t, x)) t = fderiv ℝ φ (t, x) (1, 0) ∧
      deriv (fun x ↦ φ (t, x)) x = fderiv ℝ φ (t, x) (0, 1) := by
  have H := (hφ.1.differentiable one_ne_zero (t,x)).hasFDerivAt
  have ht : HasDerivAt (fun y : ℝ ↦ (y, x)) (1, 0) t := by
    simpa only [ContinuousLinearMap.inl_apply] using
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
  have hx : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x := by
    simpa only [ContinuousLinearMap.inr_apply] using
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasDerivAt
  exact ⟨(H.comp_hasDerivAt t ht).deriv, (H.comp_hasDerivAt x hx).deriv⟩

/-- Multiply an integrable scalar function by two fixed vectors on complementary sets. -/
theorem Integrable.smul_ite_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ)
    {S : Set α} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (l r : E) :
    Integrable (fun x ↦ f x • (if x ∈ S then l else r)) μ := by
  have hI := ((hf.smul_const l).indicator hS).add ((hf.smul_const r).indicator hS.compl)
  refine hI.congr ?_
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]

/-- Integrate a scalar function against a vector-valued spatial step. -/
theorem integral_smul_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ} (hf : Integrable f) (l r : E) :
    (∫ x : ℝ, f x • (if x < 0 then l else r)) =
      (∫ x in Iio (0 : ℝ), f x) • l + (∫ x in Ici (0 : ℝ), f x) • r := by
  have heq (x : ℝ) : f x • (if x < 0 then l else r) =
      (Iio 0).indicator (fun x ↦ f x • l) x + (Ici 0).indicator (fun x ↦ f x • r) x := by
    by_cases hx : x < 0
    · simp [hx, hx.not_ge]
    · simp [hx, le_of_not_gt hx]
  simp_rw [heq]
  rw [integral_add ((hf.smul_const l).indicator measurableSet_Iio)
      ((hf.smul_const r).indicator measurableSet_Ici), integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici, integral_smul_const, integral_smul_const]

/-- The partial derivative integrands against a stationary step are integrable on the half-plane. -/
theorem IsConservationTest.integrable_fderiv_smul_step {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ × ℝ → ℝ}
    (hφ : IsConservationTest φ) (v : ℝ × ℝ) (l r : E) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p v • (if p.2 < 0 then l else r))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
  have hcf : Continuous (fderiv ℝ φ · v) :=
    (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fderiv ℝ φ · v) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hcf.integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hφ.2 v)
  have hst : MeasurableSet {p : ℝ × ℝ | p.2 < 0} := measurableSet_lt measurable_snd measurable_const
  have hj := Integrable.smul_ite_const hi hst l r
  exact hj.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- The time derivative of a stationary jump cancels the initial-data term. -/
theorem integral_stationaryJump_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (l r : E) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, fderiv ℝ φ (t,x) (1,0) •
        (if x < 0 then l else r)) =
      -(∫ x : ℝ, φ (0,x) • (if x < 0 then l else r)) := by
  have hi := hφ.integrable_fderiv_smul_step (1, 0) l r
  -- Exchange the integrals before applying the one-dimensional fundamental theorem.
  rw [integral_integral_swap (hf := hi)]
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [← (hφ.deriv_slice _ x).1, integral_smul_const]
  have htime : ContDiff ℝ 1 (fun t ↦ φ (t, x)) :=
    hφ.1.comp (contDiff_id.prodMk contDiff_const)
  rw [(hφ.hasCompactSupport_fst x).integral_Ioi_deriv_eq htime 0, neg_smul]

/-- The space derivative of a stationary jump pairs its flux difference with the test trace. -/
theorem integral_stationaryJump_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (l r : E) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, fderiv ℝ φ (t,x) (0,1) •
        (if x < 0 then l else r)) =
      (∫ t in Ioi (0 : ℝ), φ (t,0)) • (l - r) := by
  rw [← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  let g (x : ℝ) := φ (t,x)
  have hgc : ContDiff ℝ 1 g := hφ.1.comp (contDiff_const.prodMk contDiff_id)
  have hgs : HasCompactSupport g := hφ.hasCompactSupport_snd t
  have hgi : Integrable (deriv g) :=
    (hgc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgs.deriv
  simp_rw [← (hφ.deriv_slice t _).2]
  rw [integral_smul_step hgi, ← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi,
    hgs.integral_Iic_deriv_eq hgc 0, hgs.integral_Ioi_deriv_eq hgc 0, neg_smul, smul_sub,
    sub_eq_add_neg]


/-- The derivatives in moving coordinates are the material derivative and the original
space derivative. -/
theorem IsConservationTest.fderiv_shear {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ)
    (s t x : ℝ) :
    let ψ := φ ∘ conservationShear s
    fderiv ℝ ψ (t, x) (1, 0) = fderiv ℝ φ (t, x + s * t) (1, 0) +
      s * fderiv ℝ φ (t, x + s * t) (0, 1) ∧
    fderiv ℝ ψ (t, x) (0, 1) = fderiv ℝ φ (t, x + s * t) (0, 1) := by
  intro ψ
  have hψ : IsConservationTest ψ := hφ.shear s
  have hφ' := (hφ.1.differentiable one_ne_zero (t, x + s * t)).hasFDerivAt
  have ht : HasDerivAt (fun v : ℝ ↦ (v, x + s * v)) (1, s) t := by
    have hx := ((hasDerivAt_id t).const_mul s).const_add x
    have H := (HasFDerivAt.prodMk (hasDerivAt_id t) hx).hasDerivAt
    simpa only [id_eq, mul_one, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using H
  have hx : HasDerivAt (fun v : ℝ ↦ (t, v + s * t)) (0, 1) x := by
    have H := (HasFDerivAt.prodMk (hasDerivAt_const x t)
      ((hasDerivAt_id x).add_const (s * t))).hasDerivAt
    simpa only [id_eq, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using H
  have ht' : deriv (fun v ↦ ψ (v, x)) t = (fderiv ℝ φ (t, x + s * t)) (1, s) :=
    (hφ'.comp_hasDerivAt t ht).deriv
  have hx' : deriv (fun v ↦ ψ (t, v)) x = (fderiv ℝ φ (t, x + s * t)) (0, 1) :=
    (hφ'.comp_hasDerivAt x hx).deriv
  have he : ((1, s) : ℝ × ℝ) = (1, 0) + s • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul] at ht'
  rw [(hψ.deriv_slice t x).1] at ht'
  rw [(hψ.deriv_slice t x).2] at hx'
  exact ⟨ht', hx'⟩

/-- The weak residual of the moving jump equals its Rankine–Hugoniot defect
multiplied by the integral of the test along the interface. -/
theorem conservationTest_integral_jump_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ × ℝ → ℝ} (hφ : IsConservationTest φ) (l r fl fr : E) (s : ℝ) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      fderiv ℝ φ (t, x) (1, 0) • (if x < s * t then l else r) +
      fderiv ℝ φ (t, x) (0, 1) • (if x < s * t then fl else fr)) +
      (∫ x : ℝ, φ (0, x) • (if x < 0 then l else r)) =
      (∫ t in Ioi (0 : ℝ), φ (t, s * t)) • ((fl - fr) - s • (l - r)) := by
  let ψ := φ ∘ conservationShear s
  have hψ : IsConservationTest ψ := hφ.shear s
  let A := fun t x : ℝ ↦ fderiv ℝ ψ (t, x) (1, 0) • (if x < 0 then l else r)
  let B := fun t x : ℝ ↦ fderiv ℝ ψ (t, x) (0, 1) •
    (if x < 0 then fl - s • l else fr - s • r)
  have htranslate (t : ℝ) :
      (∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) • (if x < s * t then l else r) +
        fderiv ℝ φ (t, x) (0, 1) • (if x < s * t then fl else fr)) =
        ∫ x : ℝ, A t x + B t x := by
    -- Translation invariance of Lebesgue measure fixes the moving spatial interface.
    rw [← integral_add_right_eq_self _ (s * t)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hlt : x + s * t < s * t ↔ x < 0 := by
      constructor <;> intro h <;> linarith only [h]
    have htime : fderiv ℝ ψ (t, x) (1, 0) = fderiv ℝ φ (t, x + s * t) (1, 0) +
        s * fderiv ℝ φ (t, x + s * t) (0, 1) := (hφ.fderiv_shear s t x).1
    have hspace : fderiv ℝ ψ (t, x) (0, 1) = fderiv ℝ φ (t, x + s * t) (0, 1) :=
      (hφ.fderiv_shear s t x).2
    simp only [A, B, hlt, htime, hspace]
    by_cases hx : x < 0 <;> simp only [hx, ite_true, ite_false] <;> module
  simp_rw [htranslate]
  have hAi := hψ.integrable_fderiv_smul_step (1, 0) l r
  have hBi := hψ.integrable_fderiv_smul_step (0, 1) (fl - s • l) (fr - s • r)
  rw [integral_integral_add hAi hBi, integral_stationaryJump_time hψ,
    integral_stationaryJump_space hψ]
  have h₀ (x : ℝ) : ψ (0, x) = φ (0, x) := by simp [ψ]
  have hs (t : ℝ) : ψ (t, 0) = φ (t, s * t) := by simp [ψ]
  simp only [h₀, hs, smul_sub]
  abel

/-- A spatial step across a measurable set is locally integrable. -/
theorem locallyIntegrable_ite_const {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsLocallyFiniteMeasure μ]
    {S : Set α} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (l r : E) :
    LocallyIntegrable (fun x ↦ if x ∈ S then l else r) μ := by
  have hmeas : StronglyMeasurable (fun x ↦ if x ∈ S then l else r) :=
    stronglyMeasurable_const.piecewise hS stronglyMeasurable_const
  refine (locallyIntegrable_const (‖l‖ + ‖r‖)).mono hmeas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hx : x ∈ S
    · simpa only [hx, ite_true] using le_add_of_nonneg_right (norm_nonneg r)
    · simpa only [hx, ite_false] using le_add_of_nonneg_left (norm_nonneg l)

/-- There is a smooth test with strictly positive integral along the interface. -/
theorem exists_conservationTest_integral_jump_pos (s : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ, IsConservationTest φ ∧ 0 < ∫ t in Ioi (0 : ℝ), φ (t, s * t) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ (p : ℝ × ℝ) := b p.1 * c p.2
  have hψ : IsConservationTest ψ := by
    refine ⟨(b.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd), ?_⟩
    refine HasCompactSupport.intro ((b.hasCompactSupport).prod (c.hasCompactSupport)) ?_
    intro y hy
    simp only [mem_prod, not_and_or] at hy
    rcases hy with hl | hr
    · have hb := image_eq_zero_of_notMem_tsupport hl
      simp only [ψ, hb, zero_mul]
    · have hc := image_eq_zero_of_notMem_tsupport hr
      simp only [ψ, hc, mul_zero]
  refine ⟨ψ ∘ conservationShear (-s), hψ.shear (-s), ?_⟩
  have hc : c 0 = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [c]))
  have hb : b 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  have he (t : ℝ) : (ψ ∘ conservationShear (-s)) (t, s * t) = b t := by
    simp only [Function.comp_apply, conservationShear_apply, neg_mul,
      add_neg_cancel, ψ, hc, mul_one]
  simp_rw [he]
  have hbi : Integrable (⇑b) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg b.nonneg' hbi.integrableOn]
  rw [Measure.restrict_apply b.continuous.isOpen_support.measurableSet]
  exact (b.continuous.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨1, by simp [hb]⟩

/-- **Gap 17.1.** A single moving jump is weakly conservative exactly when
its speed satisfies the Rankine--Hugoniot identity. -/
theorem isWeakConservationLaw_singleJump_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (l r : E) (s : ℝ) :
    IsWeakConservationLaw f (fun x ↦ if x < 0 then l else r)
      (fun t x ↦ if x < s * t then l else r) ↔
      f r - f l = s • (r - l) := by
  have hst : MeasurableSet {p : ℝ × ℝ | p.2 < s * p.1} :=
    measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)
  have hu : LocallyIntegrable (fun p : ℝ × ℝ ↦ if p.2 < s * p.1 then l else r) volume :=
    locallyIntegrable_ite_const hst l r
  have hfu : LocallyIntegrable (fun p : ℝ × ℝ ↦ f (if p.2 < s * p.1 then l else r)) volume := by
    simp_rw [apply_ite f]
    exact locallyIntegrable_ite_const (μ := volume) hst (f l) (f r)
  have hu₀ : LocallyIntegrable (fun x : ℝ ↦ if x < 0 then l else r) volume :=
    locallyIntegrable_ite_const (S := Iio 0) measurableSet_Iio l r
  constructor
  · intro H
    obtain ⟨φ, hφ, hpos⟩ := exists_conservationTest_integral_jump_pos s
    have h := conservationTest_integral_jump_eq hφ l r (f l) (f r) s
    have hw := H.2.2.2 φ hφ
    simp_rw [apply_ite f] at hw
    rw [hw] at h
    have hz : (f l - f r) - s • (l - r) = 0 := (smul_eq_zero.mp h.symm).resolve_left hpos.ne'
    have he := sub_eq_zero.mp hz
    simpa only [neg_sub, ← smul_neg] using congrArg Neg.neg he
  · intro H
    refine ⟨hu.locallyIntegrableOn _, hfu.locallyIntegrableOn _, hu₀, fun φ hφ ↦ ?_⟩
    simp_rw [apply_ite f]
    rw [conservationTest_integral_jump_eq hφ]
    have he : f l - f r = s • (l - r) := by
      simpa only [neg_sub, ← smul_neg] using congrArg Neg.neg H
    rw [he, sub_self, smul_zero]

/-- The scalar Kružkov entropy formulation, with a representative continuous in
time in local $L^1$. -/
def IsScalarEntropySolution (f u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
  (∃ C, ∀ t ≥ 0, ∀ x, |u t x| ≤ C) ∧
  (∀ᵐ x : ℝ ∂volume, u 0 x = u₀ x) ∧
  (∀ s ≥ 0, ∀ R > (0 : ℝ),
    ContinuousOn (fun t ↦ ∫ x in (-R)..R, |u t x - u s x|) (Ici 0)) ∧
  IsWeakConservationLaw f u₀ u ∧
  ∀ c (φ : ℝ × ℝ → ℝ), IsConservationTest φ → (∀ z, 0 ≤ φ z) →
    0 ≤ (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      |u t x - c| * fderiv ℝ φ (t, x) (1, 0) +
      ((if c ≤ u t x then 1 else -1) * (f (u t x) - f c)) * fderiv ℝ φ (t, x) (0, 1)) +
      ∫ x : ℝ, |u₀ x - c| * φ (0, x)

/-- The defining property of `IsScalarEntropySolution`. -/
theorem isScalarEntropySolution_iff (f u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsScalarEntropySolution f u₀ u ↔
      Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      (∃ C, ∀ t ≥ 0, ∀ x, |u t x| ≤ C) ∧
      (∀ᵐ x : ℝ ∂volume, u 0 x = u₀ x) ∧
      (∀ s ≥ 0, ∀ R > (0 : ℝ),
        ContinuousOn (fun t ↦ ∫ x in (-R)..R, |u t x - u s x|) (Ici 0)) ∧
      IsWeakConservationLaw f u₀ u ∧
      ∀ c (φ : ℝ × ℝ → ℝ), IsConservationTest φ → (∀ z, 0 ≤ φ z) →
        0 ≤ (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          |u t x - c| * fderiv ℝ φ (t, x) (1, 0) +
          ((if c ≤ u t x then 1 else -1) * (f (u t x) - f c)) * fderiv ℝ φ (t, x) (0, 1)) +
          ∫ x : ℝ, |u₀ x - c| * φ (0, x) :=
  Iff.rfl

/-- **Gap 17.3.** Kružkov's existence and $L^1$ contraction for bounded scalar
initial data and a locally Lipschitz flux, with extended-valued norms if the initial
difference is nonintegrable. -/
theorem exists_scalarEntropySolution_and_contraction (f u₀ : ℝ → ℝ) (hf : LocallyLipschitz f)
    (hu₀ : Measurable u₀) (hbound : ∃ C, ∀ x, |u₀ x| ≤ C) :
    ∃ u, IsScalarEntropySolution f u₀ u ∧
      ∀ v₀ v, Measurable v₀ → IsScalarEntropySolution f v₀ v → ∀ t ≥ 0,
        (∫⁻ x : ℝ, ENNReal.ofReal |u t x - v t x|) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal |u₀ x - v₀ x| := by
  sorry

/-- **Gap 17.4.** The rarefaction fan for a strictly convex flux uses the
inverse derivative between the two characteristic edge speeds. -/
theorem isScalarEntropySolution_rarefaction {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hcv : StrictMono (deriv f)) {l r : ℝ} (hlr : l < r) :
    let init := fun x : ℝ ↦ if x < 0 then l else r
    let fan := fun t x : ℝ ↦
      if t ≤ 0 then init x else if x / t ≤ deriv f l then l
      else if deriv f r ≤ x / t then r else Function.invFun (deriv f) (x / t)
    IsScalarEntropySolution f init fan := by
  sorry

/-- The absolute difference of two spatial steps is constant on the interval
between their interfaces and vanishes outside that interval. -/
theorem abs_step_sub_step_eq_indicator (a b l r x : ℝ) :
    |(if x < a then l else r) - (if x < b then l else r)| =
      (Ico (min a b) (max a b)).indicator (fun _ ↦ |l - r|) x := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    by_cases hx : x < a
    · simp [hx, hx.trans_le h, (not_le.mpr hx : ¬a ≤ x)]
    · by_cases hy : x < b
      · simp [hx, hy, le_of_not_gt hx, abs_sub_comm r l]
      · simp [hx, hy]
  · rw [min_eq_right h, max_eq_left h]
    by_cases hy : x < b
    · simp [hy, hy.trans_le h, (not_le.mpr hy : ¬b ≤ x)]
    · by_cases hx : x < a
      · simp [hx, hy, le_of_not_gt hy]
      · simp [hx, hy]

/-- Two spatial steps differ integrably, with the integral proportional to interface distance. -/
theorem integrable_abs_step_sub_step (a b l r : ℝ) :
    Integrable (fun x ↦ |(if x < a then l else r) - (if x < b then l else r)|) ∧
    (∫ x : ℝ, |(if x < a then l else r) - (if x < b then l else r)|) = |l - r| * |a - b| := by
  simp_rw [abs_step_sub_step_eq_indicator]
  have hv : volume (Ico (min a b) (max a b)) < ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const hv.ne), ?_⟩
  rw [integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max)), smul_eq_mul, mul_comm]
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- The local integral distance to a reference moving step is continuous in time. -/
theorem continuous_movingStep_localL1 (s l r t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Continuous (fun t ↦ ∫ x in (-R)..R,
      |(if x < s * t then l else r) - (if x < s * t₀ then l else r)|) := by
  let U (t x : ℝ) := if x < s * t then l else r
  let J := Ioc (-R) R
  let d (t t' x : ℝ) := |U t x - U t' x|
  let L : ℝ≥0 := ⟨|l - r| * |s|, by positivity⟩
  have hle : -R ≤ R := by linarith only [hR]
  simp only [intervalIntegral.integral_of_le hle]
  apply (LipschitzWith.of_dist_le_mul (K := L) ?_).continuous
  intro t w
  have hi (u v : ℝ) : Integrable (d u v) := (integrable_abs_step_sub_step (s * u) (s * v) l r).1
  rw [Real.dist_eq, ← integral_sub (hi t t₀).integrableOn (hi w t₀).integrableOn]
  have hp (x : ℝ) : |d t t₀ x - d w t₀ x| ≤ d t w x := by
    have h := abs_abs_sub_abs_le_abs_sub (U t x - U t₀ x) (U w x - U t₀ x)
    rwa [sub_sub_sub_cancel_right] at h
  calc
    _ ≤ ∫ x in J, |d t t₀ x - d w t₀ x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict J) (fun x ↦ d t t₀ x - d w t₀ x))
    _ ≤ ∫ x in J, d t w x :=
      integral_mono ((hi t t₀).sub (hi w t₀)).abs.integrableOn (hi t w).integrableOn hp
    _ ≤ ∫ x : ℝ, d t w x :=
      setIntegral_le_integral (hi t w) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ = _ := by
      rw [(integrable_abs_step_sub_step (s * t) (s * w) l r).2]
      rw [← mul_sub, abs_mul, ← mul_assoc, Real.dist_eq]
      rfl

/-- Convexity makes the entropy jump defect nonnegative for decreasing states. -/
theorem scalarEntropyShock_jump_nonneg {f : ℝ → ℝ} (hcv : ConvexOn ℝ univ f)
    {l r : ℝ} (hlr : r < l) (c : ℝ) :
    let s := (f l - f r) / (l - r)
    let q := fun y : ℝ ↦ (if c ≤ y then 1 else -1) * (f y - f c)
    0 ≤ (q l - q r) - s * (|l - c| - |r - c|) := by
  intro s q
  have hden : 0 < l - r := sub_pos.mpr hlr
  have hs : s * (l - r) = f l - f r := div_mul_cancel₀ _ hden.ne'
  by_cases hcr : c ≤ r
  · have hcl := hcr.trans hlr.le
    simp only [q, hcr, hcl, ite_true, one_mul, abs_of_nonneg (sub_nonneg.mpr hcl),
      abs_of_nonneg (sub_nonneg.mpr hcr), sub_sub_sub_cancel_right, hs]
    linarith
  by_cases hcl : c ≤ l
  · let θ := (c - r) / (l - r)
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (le_of_not_ge hcr)) hden.le
    have hθ₁ : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hcl r)
    have he : (1 - θ) • r + θ • l = c := by
      simp only [θ, smul_eq_mul]
      field_simp
      ring
    have H := hcv.2 (mem_univ r) (mem_univ l)
      (sub_nonneg.mpr hθ₁) hθ (sub_add_cancel 1 θ)
    rw [he, smul_eq_mul, smul_eq_mul] at H
    have hsc : θ * (f l - f r) = s * (c - r) := by dsimp only [θ, s]; ring
    simp only [q, hcr, hcl, ite_true, ite_false, one_mul, neg_one_mul,
      abs_of_nonneg (sub_nonneg.mpr hcl), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hcr))]
    nlinarith only [H, hsc, hs]
  · simp only [q, hcr, hcl, ite_false, neg_one_mul,
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hcl)),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hcr))]
    nlinarith only [hs]

/-- **Gap 17.4.** Decreasing Riemann data for a convex flux give the
entropy shock at the Rankine--Hugoniot speed. -/
theorem isScalarEntropySolution_riemann_shock {f : ℝ → ℝ} (hcv : ConvexOn ℝ univ f)
    {l r : ℝ} (hlr : r < l) :
    let s := (f l - f r) / (l - r)
    IsScalarEntropySolution f (fun x ↦ if x < 0 then l else r)
      (fun t x ↦ if x < s * t then l else r) := by
  intro s
  refine ⟨?_, ⟨max |l| |r|, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
      measurable_const measurable_const
  · intro t _ x
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Eventually.of_forall fun x ↦ by simp only [mul_zero]
  · intro t₀ _ R hR
    exact (continuous_movingStep_localL1 s l r t₀ hR).continuousOn
  · apply (isWeakConservationLaw_singleJump_iff f l r s).mpr
    have he : s * (l - r) = f l - f r :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')
    simp only [smul_eq_mul]
    nlinarith only [he]
  · intro c φ hφ hnonneg
    let q (y : ℝ) := (if c ≤ y then 1 else -1) * (f y - f c)
    have h := conservationTest_integral_jump_eq hφ |l - c| |r - c| (q l) (q r) s
    have hmass : 0 ≤ (∫ t in Ioi (0 : ℝ), φ (t,s*t)) := integral_nonneg fun _ ↦ hnonneg _
    have hdef := scalarEntropyShock_jump_nonneg hcv hlr c
    have htime (t x : ℝ) :
        |(if x < s * t then l else r) - c| * fderiv ℝ φ (t,x) (1,0) =
          fderiv ℝ φ (t,x) (1,0) * (if x < s * t then |l - c| else |r - c|) := by
      split_ifs <;> ring
    have hspace (t x : ℝ) :
        (if c ≤ (if x < s * t then l else r) then 1 else -1) *
            (f (if x < s * t then l else r) - f c) * fderiv ℝ φ (t,x) (0,1) =
          fderiv ℝ φ (t,x) (0,1) * (if x < s * t then q l else q r) := by
      by_cases hx : x < s * t <;> simp only [hx, ite_true, ite_false, q] <;> ring
    have hinit (x : ℝ) : |(if x < 0 then l else r) - c| * φ (0,x) =
        φ (0,x) * (if x < 0 then |l - c| else |r - c|) := by
      split_ifs <;> ring
    dsimp only
    simp only [smul_eq_mul] at h
    have hm := mul_nonneg hmass hdef
    rw [← h] at hm
    simpa only [htime, hspace, hinit] using hm

/-- The conservative three-point update associated with a two-point flux. -/
def conservativeUpdate (g : ℝ → ℝ → ℝ) (ν : ℝ) (a b c : ℝ) : ℝ :=
  b - ν * (g b c - g a b)

/-- The defining formula of `conservativeUpdate`. -/
theorem conservativeUpdate_def (g : ℝ → ℝ → ℝ) (ν : ℝ) (a b c : ℝ) :
    conservativeUpdate g ν a b c = b - ν * (g b c - g a b) := by
  rfl

/-- A conservative update leaves a constant state unchanged. -/
@[simp]
theorem conservativeUpdate_self (g : ℝ → ℝ → ℝ) (ν k : ℝ) : conservativeUpdate g ν k k k = k := by
  simp [conservativeUpdate]

/-- Piecewise constant reconstruction from a uniform space-time grid. -/
def finiteVolumeReconstruction (dt dx : ℝ) (V : ℕ → ℤ → ℝ) (t x : ℝ) : ℝ :=
  V (Nat.floor (t / dt)) (Int.floor (x / dx))

/-- The defining formula of `finiteVolumeReconstruction`. -/
theorem finiteVolumeReconstruction_def (dt dx : ℝ) (V : ℕ → ℤ → ℝ) (t x : ℝ) :
    finiteVolumeReconstruction dt dx V t x = V (Nat.floor (t / dt)) (Int.floor (x / dx)) := by
  rfl

/-- **Gap 17.5.** A bounded local $L^1$ limit of consistent conservative
finite volume approximations satisfies the weak conservation law. -/
theorem isWeakConservationLaw_of_finiteVolume_limit
    (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (V : ℕ → ℕ → ℤ → ℝ) (dt dx : ℕ → ℝ)
    (hg : Continuous (Function.uncurry g)) (hcons : ∀ a, g a a = f a)
    (hdt : ∀ k, 0 < dt k) (hdx : ∀ k, 0 < dx k)
    (hlt : Tendsto dt atTop (𝓝 0)) (hlx : Tendsto dx atTop (𝓝 0))
    (hstep : ∀ k n j, V k (n + 1) j =
      conservativeUpdate g (dt k / dx k) (V k n (j - 1)) (V k n j) (V k n (j + 1)))
    (hbd : ∃ C, (∀ k n j, |V k n j| ≤ C) ∧ (∀ t ≥ 0, ∀ x, |u t x| ≤ C) ∧ ∀ x, |u₀ x| ≤ C)
    (hu : Measurable (Function.uncurry u)) (hu₀ : Measurable u₀)
    (h₀ : ∀ R > (0 : ℝ), Tendsto (fun k ↦ ∫ x in (-R)..R,
      |finiteVolumeReconstruction (dt k) (dx k) (V k) 0 x - u₀ x|) atTop (𝓝 0))
    (hlim : ∀ R T : ℝ, 0 < R → 0 < T → Tendsto
      (fun k ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |finiteVolumeReconstruction (dt k) (dx k) (V k) t x - u t x|) atTop (𝓝 0)) :
    IsWeakConservationLaw f u₀ u := by
  sorry

/-- **Gap 17.7.** A monotone three-point conservative update satisfies the cell
entropy inequality for the numerical Kružkov flux. -/
theorem monotoneUpdate_entropy_inequality (g : ℝ → ℝ → ℝ) (ν : ℝ)
    (hmono : ∀ a b c a' b' c' : ℝ, a ≤ a' → b ≤ b' → c ≤ c' →
      conservativeUpdate g ν a b c ≤ conservativeUpdate g ν a' b' c')
    (a b c k : ℝ) :
    let G := fun x y ↦ g (max x k) (max y k) - g (min x k) (min y k)
    |conservativeUpdate g ν a b c - k| ≤ |b - k| - ν * (G b c - G a b) := by
  intro G
  have h1 := hmono a b c (max a k) (max b k) (max c k) (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _)
  have h2 := hmono k k k (max a k) (max b k) (max c k) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _)
  have h3 := hmono (min a k) (min b k) (min c k) a b c (min_le_left _ _) (min_le_left _ _)
    (min_le_left _ _)
  have h4 := hmono (min a k) (min b k) (min c k) k k k (min_le_right _ _) (min_le_right _ _)
    (min_le_right _ _)
  rw [conservativeUpdate_self] at h2 h4
  have hb : |b - k| = max b k - min b k := by
    rcases le_total b k with hbk | hbk
    · rw [max_eq_right hbk, min_eq_left hbk, abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left hbk, min_eq_right hbk, abs_of_nonneg (by linarith)]
  simp only [conservativeUpdate] at h1 h2 h3 h4 ⊢
  rw [hb, abs_le]
  simp only [G]
  constructor <;> linarith

/-- **Gap 17.8.** A positive linear stencil satisfying second-order moment
matching can only realize an integral-grid shift. -/
theorem exists_int_eq_of_positive_stencil_secondMoment
    (I : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ) (hpos : ∀ j ∈ I, 0 ≤ c j)
    (hone : ∑ j ∈ I, c j = 1) (hfirst : ∑ j ∈ I, (j : ℝ) * c j = ν)
    (hsecond : ∑ j ∈ I, (j : ℝ) ^ 2 * c j = ν ^ 2) :
    ∃ j ∈ I, (j : ℝ) = ν ∧ c j = 1 ∧ ∀ k ∈ I, k ≠ j → c k = 0 := by
  have hvar : ∑ j ∈ I, c j * ((j : ℝ) - ν) ^ 2 = 0 := by
    have hexp (j : ℤ) : c j * ((j : ℝ) - ν) ^ 2 =
        (j : ℝ) ^ 2 * c j - 2 * ν * ((j : ℝ) * c j) + ν ^ 2 * c j := by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsecond,
      hfirst, hone]
    ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    fun j hj ↦ mul_nonneg (hpos j hj) (sq_nonneg ((j : ℝ) - ν))).mp hvar
  have hsupp (j : ℤ) (hj : j ∈ I) (hc : c j ≠ 0) : (j : ℝ) = ν :=
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp (hzero j hj)).resolve_left hc))
  obtain ⟨j, hj, hcj⟩ : ∃ j ∈ I, c j ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero h] at hone
    exact zero_ne_one hone
  have hother (k : ℤ) (hk : k ∈ I) (hkj : k ≠ j) : c k = 0 := by
    by_contra hck
    exact hkj (by exact_mod_cast (hsupp k hk hck).trans (hsupp j hj hcj).symm)
  refine ⟨j, hj, hsupp j hj hcj, ?_, hother⟩
  rw [← hone, Finset.sum_eq_single j hother (fun h ↦ absurd hj h)]

/-- **Gap 17.10.** For the linear advection equation with unit speed and CFL number
`ν ∈ (0, 1]`, the monotone upwind scheme has a square-root $L^1$ error bound on
bounded-variation initial data. The step ratio is fixed and the initial values are cell
averages. -/
theorem upwind_L1_error_le_sqrt_mesh (u₀ : ℝ → ℝ)
    (hvar : eVariationOn u₀ univ < ⊤) {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    ∃ C ≥ (0 : ℝ), ∀ (dx : ℝ), 0 < dx → ∀ (V : ℕ → ℤ → ℝ),
      (∀ j : ℤ, V 0 j = (∫ x in (j : ℝ) * dx..((j : ℝ) + 1) * dx, u₀ x) / dx) →
      (∀ n j, V (n + 1) j = (1 - ν) * V n j + ν * V n (j - 1)) →
      ∀ n : ℕ,
      (∫⁻ x : ℝ, ENNReal.ofReal |V n (Int.floor (x / dx)) - u₀ (x - (n : ℝ) * ν * dx)|) ≤
        ENNReal.ofReal (C * (dx + Real.sqrt ((n : ℝ) * ν) * dx) *
          (eVariationOn u₀ univ).toReal) := by
  sorry

/-- **Gap 17.11.** Tadmor's entropy potential condition gives a cell entropy
inequality with the consistent averaged numerical entropy flux. -/
theorem tadmor_cell_entropy_le (w ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (h : ∀ a b, (w b - w a) * g a b ≤ ψ b - ψ a) (a b c : ℝ) :
    let q := fun x y ↦ ((w x + w y) * g x y - ψ x - ψ y) / 2
    w b * (g a b - g b c) + (q b c - q a b) ≤ 0 := by
  intro q
  simp only [q]
  linarith [h a b, h b c]

/-- Characteristic data for a strictly hyperbolic flux on an open state domain.
Each family is genuinely nonlinear everywhere or linearly degenerate everywhere. -/
def IsHyperbolicOn {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (U : Set (Fin n → ℝ)) (speed : Fin n → (Fin n → ℝ) → ℝ)
    (field : Fin n → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ z ∈ U, StrictMono (fun i ↦ speed i z) ∧
    (∀ i, field i z ≠ 0 ∧ fderiv ℝ f z (field i z) = speed i z • field i z)) ∧
  ∀ i, ContDiffOn ℝ 1 (speed i) U ∧ ContinuousOn (field i) U ∧
    ((∀ z ∈ U, fderiv ℝ (speed i) z (field i z) ≠ 0) ∨
      (∀ z ∈ U, fderiv ℝ (speed i) z (field i z) = 0))

/-- The defining property of `IsHyperbolicOn`. -/
theorem isHyperbolicOn_iff {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (U : Set (Fin n → ℝ)) (speed : Fin n → (Fin n → ℝ) → ℝ)
    (field : Fin n → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsHyperbolicOn f U speed field ↔
      (∀ z ∈ U, StrictMono (fun i ↦ speed i z) ∧
        (∀ i, field i z ≠ 0 ∧ fderiv ℝ f z (field i z) = speed i z • field i z)) ∧
      ∀ i, ContDiffOn ℝ 1 (speed i) U ∧ ContinuousOn (field i) U ∧
        ((∀ z ∈ U, fderiv ℝ (speed i) z (field i z) ≠ 0) ∨
          (∀ z ∈ U, fderiv ℝ (speed i) z (field i z) = 0)) :=
  Iff.rfl

/-- **Gap 17.14.** Nearby Riemann data for a strictly hyperbolic system admit a
self-similar weak solution with a bounded, small-variation profile. -/
theorem exists_selfSimilar_riemann_solution {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (hf : ContDiff ℝ 2 f)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (l : Fin n → ℝ) (hl : l ∈ U)
    (speed : Fin n → (Fin n → ℝ) → ℝ) (field : Fin n → (Fin n → ℝ) → (Fin n → ℝ))
    (h : IsHyperbolicOn f U speed field) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ r ∈ Metric.ball l δ,
      ∃ W : ℝ → Fin n → ℝ, Measurable W ∧
        (∀ ξ, W ξ ∈ U) ∧ (∀ ξ < -C, W ξ = l) ∧ (∀ ξ > C, W ξ = r) ∧
        eVariationOn W univ ≤ ENNReal.ofReal (C * ‖r - l‖) ∧
        IsWeakConservationLaw f (fun x ↦ if x < 0 then l else r) (fun t x ↦ W (x / t)) := by
  sorry

/-- **Gap 17.15.** Small-variation data for a strictly hyperbolic flux lie in an
invariant domain of weak solutions with a uniform $L^1$ Lipschitz semigroup bound. -/
theorem exists_smallVariation_conservation_semigroup {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (hf : ContDiff ℝ 2 f)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (a : Fin n → ℝ) (ha : a ∈ U)
    (speed : Fin n → (Fin n → ℝ) → ℝ) (field : Fin n → (Fin n → ℝ) → (Fin n → ℝ))
    (h : IsHyperbolicOn f U speed field) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∃ (D : Set (ℝ → Fin n → ℝ)) (S : ℝ → (ℝ → Fin n → ℝ) → ℝ → Fin n → ℝ),
      (∀ v : ℝ → Fin n → ℝ, Measurable v → Integrable (fun x ↦ v x - a) →
        eVariationOn v univ < ENNReal.ofReal δ → (∀ x, ‖v x - a‖ < δ) → v ∈ D) ∧
      (∀ v ∈ D, IsWeakConservationLaw f v (fun t x ↦ S t v x)) ∧
      (∀ v ∈ D, S 0 v =ᵐ[volume] v) ∧
      (∀ v ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        S t v ∈ D ∧ S (s + t) v =ᵐ[volume] S s (S t v)) ∧
      ∀ v ∈ D, ∀ w ∈ D, ∀ t ≥ 0,
        (∫⁻ x : ℝ, ENNReal.ofReal ‖S t v x - S t w x‖) ≤
          ENNReal.ofReal C * ∫⁻ x : ℝ, ENNReal.ofReal ‖v x - w x‖ := by
  sorry

end NASC
