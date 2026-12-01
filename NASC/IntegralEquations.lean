module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import NASC.Support.Analysis
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Integral equations

Compactness of integral operators with continuous or weakly singular kernels, Fredholm
compatibility and approximation, the projection method for second-kind equations, Nyström
nodal equations, and collocation for Volterra equations on uniform and graded meshes. The
compact-operator obstruction uses Mathlib's finite-dimensionality criterion from a totally
bounded neighborhood. The continuous-kernel compactness criterion uses Mathlib’s
Arzelà–Ascoli theorem. Fredholm compatibility uses TauCeti's index theorem for compact
perturbations of the identity. Over `RCLike 𝕜` an integral operator on `C(X, 𝕜)` is given as a
continuous linear map `A` together with the formula `A f x = ∫ K x y * f y ∂μ`.
The Nyström proof applies Banach–Steinhaus to the quadrature functionals and
Arzelà–Ascoli to the resulting integral operators.

## Main definitions

* `NASC.IsVolterraCollocation`: the piecewise polynomial collocation equations.

## Main results

* `NASC.isCompactOperator_of_continuousKernel`, `NASC.isCompactOperator_of_small_diagonal_tails`:
  compactness of integral operators.
* `NASC.exists_fredholm_solution_iff_pairing`: the Fredholm alternative for dual pairs.
* `NASC.exists_projection_secondKind_bounds`: convergence of the projection method.
* `NASC.eventually_secondKind_boundedInverse`: collectively compact approximation.
* `NASC.exists_nystrom_convergence`: convergence of the Nyström method.
* `NASC.exists_volterra_resolvent`: resolvent kernels of Volterra equations.
* `NASC.exists_volterraCollocation_error_le`, `NASC.exists_graded_volterraCollocation_error_le`:
  collocation on uniform and graded meshes.
* `NASC.not_exists_norm_le_mul_norm_of_isCompactOperator`: compact operators on
  infinite-dimensional spaces have no bounded inverse on their range.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory Polynomial
open scoped Topology Interval Matrix NNReal

/-- **Gap 21.1.** A continuous-kernel operator on continuous functions over a compact
space is compact for any finite integration measure. -/
theorem isCompactOperator_of_continuousKernel {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, 𝕜)) (A : C(X, 𝕜) →L[𝕜] C(X, 𝕜))
    (hA : ∀ f x, A f x = ∫ y, K (x, y) * f y ∂μ) :
    IsCompactOperator A := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X 𝕜
  let B := e '' (A '' Metric.closedBall 0 1)
  have heq : UniformEquicontinuous (fun g : B ↦ (g.val : X → 𝕜)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let η := ε / (μ.real univ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hK⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous K.continuous) η hη
    refine ⟨δ, hδ, fun x y hxy g ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hg⟩ := g.property
    have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    have hI (t : X) : Integrable (fun z ↦ K (t, z) * f z) μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hdiff : dist (g.val x) (g.val y) =
        ‖∫ z, (K (x, z) - K (y, z)) * f z ∂μ‖ := by
      simp only [← hg, e, ContinuousMap.isometryEquivBoundedOfCompact_apply,
        BoundedContinuousFunction.mkOfCompact_apply, dist_eq_norm, hA,
        ← integral_sub (hI x) (hI y), sub_mul]
    rw [hdiff]
    refine (norm_integral_le_of_norm_le_const (C := η) (ae_of_all _ fun z ↦ ?_)).trans_lt ?_
    · have hz : dist (x, z) (y, z) < δ := by
        simpa [Prod.dist_eq, max_lt_iff, hδ] using hxy
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((f.norm_coe_le_norm z).trans hf')).trans
        (by simpa only [dist_eq_norm] using (hK hz).le)
    · dsimp only [η]
      have hm : 0 ≤ μ.real (Set.univ : Set X) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < μ.real (Set.univ : Set X) + 1)]
      linarith
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : 𝕜) ‖A‖) (isCompact_closedBall _ _) B (fun g x hg ↦ ?_)
    heq.equicontinuous
  · refine (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap zero_lt_one).2
      ⟨e.symm '' closure B, hcompact.image e.symm.isometry.continuous, ?_⟩
    intro g hg
    exact ⟨e g, subset_closure ⟨g, hg, rfl⟩, e.symm_apply_apply g⟩
  · obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hg
    have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    simp only [Metric.mem_closedBall, dist_zero_right, e,
      ContinuousMap.isometryEquivBoundedOfCompact_apply,
      BoundedContinuousFunction.mkOfCompact_apply]
    exact ((A f).norm_coe_le_norm x).trans (A.unit_le_opNorm f hf')

/-- Integrating a continuous kernel on a compact space defines a continuous linear operator. -/
theorem exists_continuousKernel_operator {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, 𝕜)) :
    ∃ A : C(X, 𝕜) →L[𝕜] C(X, 𝕜), ∀ f x, A f x = ∫ y, K (x, y) * f y ∂μ := by
  have hcont (f : C(X, 𝕜)) : Continuous (fun x ↦ ∫ y, K (x, y) * f y ∂μ) := by
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (k := Set.univ) (f := fun x y ↦ K (x, y) * f y)
      isCompact_univ (K.continuous.mul (f.continuous.comp continuous_snd)).continuousOn
      (fun _ _ _ h ↦ (h (mem_univ _)).elim)
  have hI (f : C(X, 𝕜)) (x : X) : Integrable (fun y ↦ K (x, y) * f y) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  let A (f : C(X, 𝕜)) : C(X, 𝕜) := ⟨fun x ↦ ∫ y, K (x, y) * f y ∂μ, hcont f⟩
  have hA (f : C(X, 𝕜)) (x : X) : A f x = ∫ y, K (x, y) * f y ∂μ := rfl
  let L : C(X, 𝕜) →ₗ[𝕜] C(X, 𝕜) :=
    { toFun := A
      map_add' f g := by
        ext x
        simp only [hA, ContinuousMap.add_apply, mul_add, integral_add (hI f x) (hI g x)]
      map_smul' a f := by
        ext x
        simp only [hA, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ a,
          integral_const_mul, RingHom.id_apply] }
  refine ⟨L.mkContinuous (‖K‖ * μ.real univ) (fun f ↦ ?_), fun f x ↦ hA f x⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  have hnorm (y : X) : ‖K (x, y) * f y‖ ≤ ‖K‖ * ‖f‖ := by
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖A f x‖ ≤ (‖K‖ * ‖f‖) * μ.real univ := hA f x ▸
      norm_integral_le_of_norm_le_const (ae_of_all _ hnorm)
    _ = _ := mul_right_comm _ _ _

/-- Cutting off an off-diagonal continuous kernel in a small tube gives a continuous
kernel. The transition coefficient lies in `[0, 1]` and the kernel is unchanged
outside the tube. -/
private theorem exists_continuous_cutoffKernel {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]
    (K : X → X → 𝕜) (hK : ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2})
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : C(X × X, 𝕜)) (χ : X × X → ℝ), (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      (∀ x y, L (x, y) = χ (x, y) • K x y) ∧
      ∀ p, δ ≤ dist p.1 p.2 → χ p = 1 := by
  let χ (p : X × X) := min 1 (max 0 (2 * dist p.1 p.2 / δ - 1))
  have hχ : Continuous χ := by dsimp only [χ]; fun_prop
  let L (p : X × X) : 𝕜 := χ p • K p.1 p.2
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1 = p.2
    · have hnear : {q : X × X | dist q.1 q.2 < δ / 2} ∈ 𝓝 p :=
        (isOpen_lt continuous_dist continuous_const).mem_nhds (by
          simp only [mem_ofPred_eq, hp, dist_self]
          positivity)
      have he : L =ᶠ[𝓝 p] fun _ ↦ 0 := by
        apply Filter.Eventually.mono (p := fun q : X × X ↦ dist q.1 q.2 < δ / 2) hnear
        intro q hq
        have hzero : 2 * dist q.1 q.2 / δ - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hδ, one_mul]
          exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hq |>.le
        simp only [L, χ, max_eq_left hzero, min_eq_right zero_le_one, zero_smul]
      exact (continuousAt_congr he).2 continuousAt_const
    · exact hχ.continuousAt.smul (hK.continuousAt
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp))
  refine ⟨⟨L, hL⟩, χ, fun p ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
  have h1 : 1 ≤ 2 * dist p.1 p.2 / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith only [hp]
  exact min_eq_left (h1.trans (le_max_right _ _))

/-- **Gap 21.1.** Compactness also follows for a kernel continuous off the
diagonal when its integrable diagonal tails vanish uniformly. -/
theorem isCompactOperator_of_small_diagonal_tails {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → 𝕜) (A : C(X, 𝕜) →L[𝕜] C(X, 𝕜))
    (hK : ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2})
    (hI : ∀ x, Integrable (K x) μ)
    (hsmall : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x, (∫ y in Metric.ball x δ, ‖K x y‖ ∂μ) ≤ ε)
    (hA : ∀ f x, A f x = ∫ y, K x y * f y ∂μ) :
    IsCompactOperator A := by
  have hclosed := isClosed_setOfPred_isCompactOperator
    (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (M₁ := C(X, 𝕜)) (M₂ := C(X, 𝕜)) (σ₁₂ := RingHom.id 𝕜)
  have hclosure : A ∈ closure {B : C(X, 𝕜) →L[𝕜] C(X, 𝕜) | IsCompactOperator B} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hsmall (ε / 2) (half_pos hε)
    obtain ⟨L, χ, hχ, hL, hoff⟩ := exists_continuous_cutoffKernel K hK hδ
    obtain ⟨B, hB⟩ := exists_continuousKernel_operator μ L
    refine ⟨B, isCompactOperator_of_continuousKernel μ L B hB, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((A - B).opNorm_le_bound (half_pos hε).le fun f ↦ ?_)
      (half_lt_self hε)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hIf : Integrable (fun y ↦ K x y * f y) μ :=
      (hI x).mul_bdd f.continuous.aestronglyMeasurable
        (ae_of_all _ (f.norm_coe_le_norm))
    have hI' : Integrable (fun y ↦ L (x, y) * f y) μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hbound (y : X) : ‖(K x y - L (x, y)) * f y‖ ≤
        (Metric.ball x δ).indicator (fun z ↦ ‖K x z‖ * ‖f‖) y := by
      by_cases hy : y ∈ Metric.ball x δ
      · have hdiff : K x y - L (x, y) = (1 - χ (x, y)) • K x y := by
          rw [hL, sub_smul, one_smul]
        rw [indicator_of_mem hy, hdiff, norm_mul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hχ _).2)]
        calc
          _ ≤ ‖K x y‖ * ‖f y‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ _).1)
          _ ≤ _ := mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      · have hy' : δ ≤ dist x y := by simpa only [Metric.mem_ball, dist_comm y x, not_lt] using hy
        simp only [indicator_of_notMem hy, hL, hoff (x, y) hy', one_smul, sub_self,
          zero_mul, norm_zero, le_refl]
    rw [sub_apply, ContinuousMap.sub_apply, hA, hB, ← integral_sub hIf hI']
    simp only [← sub_mul]
    calc
      _ ≤ ∫ y, (Metric.ball x δ).indicator (fun z ↦ ‖K x z‖ * ‖f‖) y ∂μ :=
        norm_integral_le_of_norm_le
          (((hI x).norm.mul_const _).indicator Metric.isOpen_ball.measurableSet)
          (ae_of_all _ hbound)
      _ = (∫ y in Metric.ball x δ, ‖K x y‖ ∂μ) * ‖f‖ := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_mul_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall x) (norm_nonneg _)
  rwa [hclosed.closure_eq] at hclosure

/-- A pairing that vanishes on a subspace descends to the quotient against the
chosen subspace of the other variable. Nondegeneracy in that variable gives injectivity. -/
theorem exists_quotient_pairing {𝕜 X Y : Type*} [Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (R : Submodule 𝕜 X) (S : Submodule 𝕜 Y)
    (hvan : ∀ x ∈ R, ∀ y ∈ S, P x y = 0)
    (hnd : ∀ y, (∀ x, P x y = 0) → y = 0) :
    ∃ F : (X ⧸ R) →ₗ[𝕜] S →ₗ[𝕜] 𝕜, Function.Injective F.flip ∧
      ∀ x y, F (R.mkQ x) y = P x y := by
  let Q : X →ₗ[𝕜] S →ₗ[𝕜] 𝕜 := (P.flip.domRestrict S).flip
  have hQ : R ≤ Q.ker := fun x hx ↦ LinearMap.mem_ker.mpr
    (LinearMap.ext fun y ↦ hvan x hx y y.property)
  let F := R.liftQ Q hQ
  have hF (x : X) (y : S) : F (R.mkQ x) y = P x y := by
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  refine ⟨F, fun y z hyz ↦ Subtype.ext ?_, hF⟩
  apply sub_eq_zero.mp
  apply hnd
  intro x
  have he : F (R.mkQ x) y = F (R.mkQ x) z :=
    congrArg (fun l : Module.Dual 𝕜 (X ⧸ R) ↦ l (R.mkQ x)) hyz
  rw [hF, hF] at he
  rw [map_sub, sub_eq_zero.mpr he]

/-- Ranges and kernels of a pair of adjoint second-kind operators annihilate
each other under the pairing. -/
private theorem pairing_range_ker_one_sub {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (A : X →L[𝕜] X) (B : Y →L[𝕜] Y)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    ∀ x ∈ (1 - A : X →L[𝕜] X).range, ∀ y ∈ (1 - B : Y →L[𝕜] Y).ker,
      P x y = 0 := by
  rintro _ ⟨x, rfl⟩ y hy
  have hz : y - B y = 0 := LinearMap.mem_ker.mp hy
  have hB : B y = y := (sub_eq_zero.mp hz).symm
  have hx : (1 - A : X →L[𝕜] X) x = x - A x := rfl
  simp only [ContinuousLinearMap.coe_coe, hx, map_sub, LinearMap.sub_apply, hAB, hB, sub_self]

/-- The kernel and cokernel of a compact perturbation of the identity have
equal finite dimensions, by TauCeti's index-zero theorem. -/
private theorem finrank_ker_eq_finrank_quotient_range_one_sub {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {A : X →L[𝕜] X} (hA : IsCompactOperator A) :
    Module.finrank 𝕜 (1 - A : X →L[𝕜] X).ker =
      Module.finrank 𝕜 (X ⧸ (1 - A : X →L[𝕜] X).range) := by
  have h : (Module.finrank 𝕜 (1 - A : X →L[𝕜] X).ker : ℤ) -
      (Module.finrank 𝕜 (X ⧸ (1 - A : X →L[𝕜] X).range) : ℤ) = 0 :=
    by simpa only [ContinuousLinearMap.index_eq_finrank_sub] using
      ContinuousLinearMap.index_one_sub_eq_zero hA
  exact_mod_cast sub_eq_zero.mp h

/-- **Gap 21.2.** The normed dual-pair Fredholm compatibility condition for
two compact operators adjoint with respect to a nondegenerate pairing. -/
theorem exists_fredholm_solution_iff_pairing {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (A : X →L[𝕜] X) (B : Y →L[𝕜] Y)
    (hPX : ∀ x, (∀ y, P x y = 0) → x = 0) (hPY : ∀ y, (∀ x, P x y = 0) → y = 0)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) (f : X) :
    (∃ x, x - A x = f) ↔ ∀ y, B y = y → P f y = 0 := by
  let R := (1 - A : X →L[𝕜] X).range
  let S := (1 - B : Y →L[𝕜] Y).ker
  let R' := (1 - B : Y →L[𝕜] Y).range
  let S' := (1 - A : X →L[𝕜] X).ker
  have hvan := pairing_range_ker_one_sub P A B hAB
  constructor
  · rintro ⟨x, rfl⟩ y hy
    exact hvan _ ⟨x, rfl⟩ y (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hy.symm))
  · intro hf
    obtain ⟨F, hFi, hF⟩ := exists_quotient_pairing P R S hvan hPY
    have hvan' := pairing_range_ker_one_sub P.flip B A (fun y x ↦ (hAB x y).symm)
    obtain ⟨F', hFi', _⟩ := exists_quotient_pairing P.flip R' S' hvan' hPX
    have hAf := TauCeti.isFredholm_one_sub hA
    have hBf := TauCeti.isFredholm_one_sub hB
    let : FiniteDimensional 𝕜 (X ⧸ R) := hAf.finite_coker
    let : FiniteDimensional 𝕜 (Y ⧸ R') := hBf.finite_coker
    let : FiniteDimensional 𝕜 S := hBf.finite_ker
    have hX : Module.finrank 𝕜 S' = Module.finrank 𝕜 (X ⧸ R) :=
      finrank_ker_eq_finrank_quotient_range_one_sub hA
    have hY : Module.finrank 𝕜 S = Module.finrank 𝕜 (Y ⧸ R') :=
      finrank_ker_eq_finrank_quotient_range_one_sub hB
    have hle := LinearMap.finrank_le_finrank_of_injective hFi
    have hge := LinearMap.finrank_le_finrank_of_injective hFi'
    rw [Subspace.dual_finrank_eq] at hle hge
    have heq : Module.finrank 𝕜 S = Module.finrank 𝕜 (Module.Dual 𝕜 (X ⧸ R)) := by
      rw [Subspace.dual_finrank_eq]
      omega
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hFi
    have hmf : R.mkQ f = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff 𝕜 _).mp
      intro L
      obtain ⟨y, rfl⟩ := hs L
      have hy : y.val - B y.val = 0 := LinearMap.mem_ker.mp y.property
      exact (hF f y).trans (hf y (sub_eq_zero.mp hy).symm)
    have hfr : f ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hmf
    exact hfr

/-- If the second-kind equation with a projected kernel has a right-hand side in the range of
the projection, its solution also belongs to that range. -/
private theorem projection_fixed_of_secondKind {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (P K : X →L[𝕜] X)
    (hproj : ∀ x, P (P x) = P x) {z : 𝕜} (hz : z ≠ 0) (y f : X)
    (h : z • y - P (K y) = P f) : P y = y := by
  have h' := congrArg P h
  simp only [map_sub, map_smul, hproj] at h'
  have he := h'.trans h.symm
  simp only [sub_eq_add_neg] at he
  exact (smul_right_injective X hz) (add_right_cancel he)

/-- **Gap 21.5.** The projection method for a second-kind equation, with the
discrete error bounded above and below by the original projection defect. -/
theorem exists_projection_secondKind_bounds {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (K : X →L[𝕜] X) (P : ℕ → X →L[𝕜] X)
    (hproj : ∀ n x, P n (P n x) = P n x)
    (hconv : Tendsto (fun n ↦ (P n).comp K) atTop (𝓝 K))
    {z : 𝕜} (hz : z ≠ 0) (hres : Function.Bijective fun x ↦ z • x - K x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ x : X,
      ∃! y : X, P n y = y ∧ z • y - P n (K y) = P n (z • x - K x) ∧
        a * ‖x - P n x‖ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ b * ‖x - P n x‖ := by
  let D : X →L[𝕜] X := z • 1 - K
  let Dn (n : ℕ) : X →L[𝕜] X := z • 1 - (P n).comp K
  have hD : Tendsto Dn atTop (𝓝 D) := tendsto_const_nhds.sub hconv
  have hdapply : (D : X → X) = fun x ↦ z • x - K x := rfl
  have hU : IsUnit D := ContinuousLinearMap.isUnit_iff_bijective.mpr (hdapply.symm ▸ hres)
  have hDn : ∀ᶠ n in atTop, IsUnit (Dn n) :=
    hD.eventually (Units.isOpen.mem_nhds hU)
  obtain ⟨u, hu⟩ := hU
  have hi : ContinuousAt Ring.inverse D := hu ▸ NormedRing.inverse_continuousAt u
  have hInv := (hi.tendsto.comp hD).norm
  let M := ‖D‖ + 1
  let C := ‖Ring.inverse D‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨‖z‖ / M, C * ‖z‖, div_pos hz' hM, mul_pos hC hz', ?_⟩
  filter_upwards [hDn, hD.norm.eventually_le_const (lt_add_one ‖D‖),
    hInv.eventually_le_const (lt_add_one ‖Ring.inverse D‖)] with n hn hnM hnC
  obtain ⟨v, hv⟩ := hn
  let U := ContinuousLinearEquiv.unitsEquiv 𝕜 X v
  have hUeq : (U : X →L[𝕜] X) = Dn n := hv
  have hUi : ‖(U.symm : X →L[𝕜] X)‖ ≤ C := by
    dsimp only [Function.comp_apply] at hnC
    rwa [← hUeq, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv] at hnC
  intro x
  let y := U.symm (P n (D x))
  have hy : Dn n y = P n (D x) := hUeq ▸ U.apply_symm_apply _
  have hy' : z • y - P n (K y) = P n (z • x - K x) := hy
  have herror : Dn n (x - y) = z • (x - P n x) := by
    rw [map_sub, hy]
    simp only [Dn, D, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub]
    abel
  have hnorm : ‖Dn n (x - y)‖ = ‖z‖ * ‖x - P n x‖ := by rw [herror, norm_smul]
  refine ⟨y, ⟨projection_fixed_of_secondKind (P n) K (hproj n) hz y _ hy', hy', ?_, ?_⟩, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm _ M, ← hnorm]
    exact (Dn n).le_of_opNorm_le hnM _
  · have he : U.symm (Dn n (x - y)) = x - y := by simp only [← hUeq,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [mul_assoc, ← hnorm]
    simpa only [ContinuousLinearEquiv.coe_coe, he] using
      (U.symm : X →L[𝕜] X).le_of_opNorm_le hUi (Dn n (x - y))
  · intro y' hy'
    apply U.injective
    have hyy : Dn n y' = Dn n y := hy'.2.1.trans hy.symm
    simpa only [← hUeq, ContinuousLinearEquiv.coe_coe] using hyy

/-- Strong convergence controls the images of a convergent sequence under a norm-bounded
family of operators. -/
theorem tendsto_apply_of_tendsto_strong_of_norm_le {ι 𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {l : Filter ι}
    {B : ι → X →L[𝕜] Y} {A : X →L[𝕜] Y} {x : ι → X} {y : X}
    (hstrong : Tendsto (fun i ↦ B i y) l (𝓝 (A y))) (hx : Tendsto x l (𝓝 y))
    {M : ℝ} (hM : ∀ i, ‖B i‖ ≤ M) :
    Tendsto (fun i ↦ B i (x i)) l (𝓝 (A y)) := by
  have hzero : Tendsto (fun i ↦ B i (x i) - B i y) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i ↦ M * ‖x i - y‖) (fun i ↦ ?_) ?_
    · simp only [← map_sub]
      exact (B i).le_of_opNorm_le (hM i) _
    · have hnorm : Tendsto (fun i ↦ ‖x i - y‖) l (𝓝 ‖y - y‖) :=
        (hx.sub tendsto_const_nhds).norm
      simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ M) l (𝓝 M)).mul hnorm
  simpa only [sub_add_cancel, zero_add] using hzero.add hstrong

/-- If a strongly convergent sequence of operators is collectively compact and its limit
has no fixed unit vector, the differences from the identity are uniformly bounded below
on the unit sphere from some index on. -/
private theorem eventually_secondKind_unit_norm_lower_bound {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : X →L[𝕜] X) (B : ℕ → X →L[𝕜] X)
    (hinj : Function.Injective fun x ↦ x - A x)
    {K : Set X} (hK : IsCompact K)
    (hcollect : ∀ n, B n '' Metric.closedBall (0 : X) 1 ⊆ K)
    (hstrong : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (A x))) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, ‖x‖ = 1 → c ≤ ‖x - B n x‖ := by
  obtain ⟨M, hM, hKbound⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hBnorm (n : ℕ) : ‖B n‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hM.le fun x hx ↦ ?_
    have hmem : x ∈ Metric.closedBall (0 : X) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, hx, le_refl]
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hKbound (hcollect n ⟨x, hmem, rfl⟩)
  by_contra! h
  have hbad (k : ℕ) :
      ∃ n, k ≤ n ∧ ∃ x, ‖x‖ = 1 ∧ ‖x - B n x‖ < (1 : ℝ) / (k + 1) :=
    frequently_atTop.mp (h (1 / ((k : ℝ) + 1)) (by positivity)) k
  choose n hn x hx hxb using hbad
  have hmem (k : ℕ) : B (n k) (x k) ∈ K :=
    hcollect (n k) ⟨x k, by simp only [Metric.mem_closedBall, dist_zero_right, hx, le_refl], rfl⟩
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hsmall : Tendsto (fun k ↦ x k - B (n k) (x k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (hxb k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 y) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hsmall.comp hφ.tendsto_atTop).add hlim
  have hnlim : Tendsto (n ∘ φ) atTop atTop := by
    exact (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have hAy := tendsto_apply_of_tendsto_strong_of_norm_le ((hstrong y).comp hnlim) hxlim
    (fun k ↦ hBnorm (n (φ k)))
  have hy : y = A y := tendsto_nhds_unique hlim hAy
  have hyzero : y = 0 := hinj (by simp only [← hy, sub_self, map_zero])
  have hynorm : ‖y‖ = 1 :=
    tendsto_nhds_unique hxlim.norm (tendsto_const_nhds.congr fun k ↦ (hx (φ k)).symm)
  simp only [hyzero, norm_zero, zero_ne_one] at hynorm

/-- **Gap 21.7.** Collectively compact strong approximations have eventually
invertible second-kind operators with uniformly bounded inverses. -/
theorem eventually_secondKind_boundedInverse {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (A : X →L[𝕜] X) (B : ℕ → X →L[𝕜] X)
    (hA : IsCompactOperator A) (hinj : Function.Injective fun x ↦ x - A x)
    (hcollect : ∃ K : Set X, IsCompact K ∧
      ∀ n, B n '' Metric.closedBall (0 : X) 1 ⊆ K)
    (hstrong : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (A x))) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∃ U : X ≃L[𝕜] X,
      (U : X →L[𝕜] X) = 1 - B n ∧ ‖(U.symm : X →L[𝕜] X)‖ ≤ C := by
  obtain ⟨K, hK, hcollect⟩ := hcollect
  -- The compact-operator Fredholm alternative turns injectivity into invertibility.
  have hlimUnit := isUnit_one_sub_of_isCompactOperator_of_injective A hA hinj
  have hlimInj := (ContinuousLinearMap.isUnit_iff_bijective.mp hlimUnit).injective
  obtain ⟨c, hc, hevent⟩ :=
    eventually_secondKind_unit_norm_lower_bound A B hlimInj hK hcollect hstrong
  refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
  filter_upwards [hevent] with n hn
  have hB : IsCompactOperator (B n) :=
    (isCompactOperator_iff_image_closedBall_subset_compact (B n).toLinearMap one_pos).mpr
      ⟨K, hK, hcollect n⟩
  let D : X →L[𝕜] X := 1 - B n
  have hlower (x : X) : c * ‖x‖ ≤ ‖D x‖ := by
    by_cases hx : x = 0
    · simp only [hx, norm_zero, map_zero, mul_zero, le_refl]
    · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let a : 𝕜 := algebraMap ℝ 𝕜 ‖x‖⁻¹
      have ha : ‖a • x‖ = 1 := by
        simp only [a, norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx'.ne']
      have h := hn _ ha
      have hDx : ‖D (a • x)‖ = ‖x‖⁻¹ * ‖D x‖ := by
        simp only [map_smul, norm_smul, a, norm_algebraMap', Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (norm_nonneg x)]
      have h' : c ≤ ‖x‖⁻¹ * ‖D x‖ := hDx ▸ h
      rwa [← div_eq_inv_mul, le_div_iff₀ hx'] at h'
  have hinj' : Function.Injective (fun x ↦ x - B n x) := by
    intro x y hxy
    have hD : D (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
    have h0 := hlower (x - y)
    rw [hD, norm_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc)
      (norm_nonneg _)))
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_isCompactOperator_of_injective (B n) hB hinj'
  let U := ContinuousLinearEquiv.unitsEquiv 𝕜 X w
  refine ⟨U, hw, (U.symm : X →L[𝕜] X).opNorm_le_bound (inv_nonneg.mpr hc.le) fun x ↦ ?_⟩
  have hUeq : (U : X →L[𝕜] X) = D := hw
  have hx := hlower (U.symm x)
  rw [← hUeq, ContinuousLinearEquiv.coe_coe, U.apply_symm_apply] at hx
  have hdiv : ‖U.symm x‖ ≤ ‖x‖ / c := (le_div_iff₀ hc).2 (by
    simpa only [mul_comm c] using hx)
  simpa only [ContinuousLinearEquiv.coe_coe, div_eq_inv_mul] using hdiv

/-- Quadrature of a continuous kernel section against a continuous function. -/
private def nystromOperator {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    (K : C(X × X, 𝕜)) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) :
    C(X, 𝕜) →L[𝕜] C(X, 𝕜) :=
  ∑ i, (ContinuousMap.evalCLM 𝕜 (x i)).smulRight
    ((w i : 𝕜) • K.comp ⟨fun y ↦ (y, x i), by fun_prop⟩)

private theorem nystromOperator_apply {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    (K : C(X × X, 𝕜)) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (g : C(X, 𝕜)) (y : X) :
    nystromOperator K x w g y = ∑ i, (w i : 𝕜) * K (y, x i) * g (x i) := by
  simp only [nystromOperator, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Bounded quadrature functionals preserve the common modulus of continuity of the kernel
sections, up to scaling by the norm of the input function. -/
private theorem nystromOperator_uniformEquicontinuous {𝕜 X : Type*}
    [RCLike 𝕜] [MetricSpace X] [CompactSpace X]
    (K : C(X × X, 𝕜)) (L : ℕ → C(X, 𝕜) →L[𝕜] 𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hL : ∀ n, ‖L n‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    UniformEquicontinuous (fun t : ℕ × Metric.closedBall (0 : C(X, 𝕜)) R ↦
      fun y ↦ L t.1 (K.curry y * t.2.val)) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hK⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous K.curry.continuous)
      (ε / (M * R + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y z hyz t ↦ ?_⟩
  have ht : ‖t.2.val‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using t.2.property
  rw [dist_eq_norm, ← map_sub, ← sub_mul]
  calc
    _ ≤ ‖L t.1‖ * ‖(K.curry y - K.curry z) * t.2.val‖ := (L t.1).le_opNorm _
    _ ≤ M * (‖K.curry y - K.curry z‖ * R) := by
      apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
      exact mul_le_mul (hL _) (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) (by positivity) hM
    _ = (M * R) * dist (K.curry y) (K.curry z) := by rw [dist_eq_norm]; ring
    _ ≤ (M * R) * (ε / (M * R + 1)) :=
      mul_le_mul_of_nonneg_left (hK hyz).le (mul_nonneg hM hR)
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < M * R + 1), mul_add,
        mul_one, mul_comm ε]
      linarith

/-- Continuous-kernel Nyström operators associated with bounded quadrature functionals
are collectively compact by Arzelà–Ascoli. -/
private theorem nystromOperator_collectivelyCompact {𝕜 X : Type*} [RCLike 𝕜]
    [MetricSpace X] [CompactSpace X] (K : C(X × X, 𝕜))
    (B : ℕ → C(X, 𝕜) →L[𝕜] C(X, 𝕜)) (L : ℕ → C(X, 𝕜) →L[𝕜] 𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hL : ∀ n, ‖L n‖ ≤ M)
    (hB : ∀ n g y, B n g y = L n (K.curry y * g)) :
    ∃ S : Set C(X, 𝕜), IsCompact S ∧ ∀ n, B n '' Metric.closedBall 0 1 ⊆ S := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X 𝕜
  let F : ℕ × Metric.closedBall (0 : C(X, 𝕜)) 1 → BoundedContinuousFunction X 𝕜 :=
    fun t ↦ e (B t.1 t.2.val)
  have hF (t : ℕ × Metric.closedBall (0 : C(X, 𝕜)) 1) (y : X) :
      F t y = L t.1 (K.curry y * t.2.val) := by
    simpa only [F, e, ContinuousMap.isometryEquivBoundedOfCompact_apply,
      BoundedContinuousFunction.mkOfCompact_apply] using hB t.1 t.2.val y
  have heq : UniformEquicontinuous (fun t y ↦ F t y) := by
    simp only [hF]
    exact nystromOperator_uniformEquicontinuous K L hM hL zero_le_one
  have hK (y : X) : ‖K.curry y‖ ≤ ‖K‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ K.norm_coe_le_norm (y, z)
  have heq' : UniformEquicontinuous (fun g : range F ↦ (g.val : X → 𝕜)) := by
    rw [Metric.uniformEquicontinuous_iff] at heq ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq ε hε
    refine ⟨δ, hδ, fun y z hyz g ↦ ?_⟩
    obtain ⟨t, ht⟩ := g.property
    exact ht ▸ h y z hyz t
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : 𝕜) (M * ‖K‖)) (isCompact_closedBall _ _) (range F) (by
      rintro _ y ⟨t, rfl⟩
      have ht : ‖t.2.val‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using t.2.property
      rw [Metric.mem_closedBall, dist_zero_right, hF]
      exact ((L t.1).le_opNorm _).trans (mul_le_mul (hL _)
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans (hK _)))
        (norm_nonneg _) hM))
    heq'.equicontinuous
  refine ⟨e.symm '' closure (range F), hcompact.image e.symm.isometry.continuous, fun n ↦ ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨F (n, ⟨g, hg⟩), subset_closure (mem_range_self _), e.symm_apply_apply _⟩

/-- Uniform equicontinuity upgrades pointwise convergence of Nyström operators
to convergence in the supremum norm. -/
private theorem nystromOperator_tendsto {𝕜 X : Type*} [RCLike 𝕜]
    [MetricSpace X] [CompactSpace X] (K : C(X × X, 𝕜))
    (A : C(X, 𝕜) →L[𝕜] C(X, 𝕜))
    (B : ℕ → C(X, 𝕜) →L[𝕜] C(X, 𝕜)) (L : ℕ → C(X, 𝕜) →L[𝕜] 𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hL : ∀ n, ‖L n‖ ≤ M)
    (hB : ∀ n g y, B n g y = L n (K.curry y * g))
    (hpoint : ∀ g y, Tendsto (fun n ↦ L n (K.curry y * g)) atTop (𝓝 (A g y))) :
    ∀ g, Tendsto (fun n ↦ B n g) atTop (𝓝 (A g)) := by
  intro g
  have hg : g ∈ Metric.closedBall (0 : C(X, 𝕜)) ‖g‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, le_refl]
  have heq : Equicontinuous (fun n y ↦ B n g y) := by
    simp only [hB]
    exact (nystromOperator_uniformEquicontinuous K L hM hL (norm_nonneg g)).equicontinuous.comp
      (fun n ↦ (n, ⟨g, hg⟩))
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.tendsto_uniformFun_iff_pi atTop (A g)).mpr (tendsto_pi_nhds.mpr ?_))
  simpa only [hB] using hpoint g

/-- An eventually uniformly bounded family of inverse second-kind operators yields
convergence for the fixed right-hand side. -/
private theorem exists_eventually_eq_of_secondKind {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] E) (B : ℕ → E →L[𝕜] E) (f φ : E) (hφ : φ - A φ = f)
    (hstrong : Tendsto (fun n ↦ B n φ) atTop (𝓝 (A φ)))
    {C : ℝ}
    (hU : ∀ᶠ n in atTop, ∃ U : E ≃L[𝕜] E,
      (U : E →L[𝕜] E) = 1 - B n ∧ ‖(U.symm : E →L[𝕜] E)‖ ≤ C) :
    ∃ φₕ : ℕ → E, Tendsto φₕ atTop (𝓝 φ) ∧ ∀ᶠ n in atTop, φₕ n - B n (φₕ n) = f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hU
  choose U hUeq hUnorm using hN
  let φₕ (n : ℕ) := if h : N ≤ n then (U n h).symm f else φ
  have heq (n : ℕ) (hn : N ≤ n) (y : E) : U n hn y = y - B n y := by
    have h := congrArg (fun D : E →L[𝕜] E ↦ D y) (hUeq n hn)
    exact h
  have hsolve (n : ℕ) (hn : N ≤ n) : φₕ n - B n (φₕ n) = f := by
    rw [← heq n hn, show φₕ n = (U n hn).symm f by simp only [φₕ, dite_eq_left hn],
      (U n hn).apply_symm_apply]
  refine ⟨φₕ, ?_, eventually_atTop.mpr ⟨N, hsolve⟩⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have herr : Tendsto (fun n ↦ C * ‖B n φ - A φ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hstrong).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [eventually_ge_atTop N] with n hn
  have hdiff : U n hn (φₕ n - φ) = B n φ - A φ := by
    rw [map_sub, heq n hn, hsolve n hn, heq n hn, ← hφ]
    abel
  rw [← (U n hn).symm_apply_apply (φₕ n - φ), hdiff]
  exact (((U n hn).symm : E →L[𝕜] E).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hUnorm n hn) (norm_nonneg _))

/-- **Gap 21.8.** The Nyström nodal solves reconstruct continuous solutions and
converge uniformly when the quadratures converge on continuous test functions. -/
theorem exists_nystrom_convergence {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, 𝕜)) (f φ : C(X, 𝕜))
    (hφ : ∀ x, φ x = f x + ∫ y, K (x, y) * φ y ∂μ)
    (huniq : ∀ ψ : C(X, 𝕜), (∀ x, ψ x = ∫ y, K (x, y) * ψ y ∂μ) → ψ = 0)
    (x : ∀ n, Fin n → X) (w : ∀ n, Fin n → ℝ)
    (hq : ∀ g : C(X, 𝕜), Tendsto (fun n ↦ ∑ i : Fin n, (w n i : 𝕜) * g (x n i))
      atTop (𝓝 (∫ y, g y ∂μ))) :
    ∃ φₕ : ℕ → C(X, 𝕜), Tendsto φₕ atTop (𝓝 φ) ∧ ∀ᶠ n in atTop,
      ∃! c : Fin n → 𝕜, (∀ i, c i = f (x n i) +
        ∑ j, (w n j : 𝕜) * K (x n i, x n j) * c j) ∧
        ∀ y, φₕ n y = f y + ∑ j, (w n j : 𝕜) * K (y, x n j) * c j := by
  obtain ⟨A, hA⟩ := exists_continuousKernel_operator μ K
  let B (n : ℕ) := nystromOperator K (x n) (w n)
  let L (n : ℕ) : C(X, 𝕜) →L[𝕜] 𝕜 :=
    ∑ i : Fin n, (w n i : 𝕜) • ContinuousMap.evalCLM 𝕜 (x n i)
  have hL (n : ℕ) (g : C(X, 𝕜)) : L n g = ∑ i, (w n i : 𝕜) * g (x n i) := by
    simp only [L, sum_apply, smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul]
  -- Convergence on each test function gives a common bound in the operator norm.
  obtain ⟨M, hM⟩ := banach_steinhaus (g := L) fun g ↦ by
    obtain ⟨M, hM⟩ := (hq g).norm.bddAbove_range
    exact ⟨M, fun n ↦ by simpa only [hL] using hM (mem_range_self n)⟩
  have hM0 := (norm_nonneg (L 0)).trans (hM 0)
  have hB (n : ℕ) (g : C(X, 𝕜)) (y : X) :
      B n g y = L n (K.curry y * g) := by
    rw [nystromOperator_apply, hL]
    simp only [ContinuousMap.mul_apply, ContinuousMap.curry_apply, mul_assoc]
  have hpoint (g : C(X, 𝕜)) (y : X) :
      Tendsto (fun n ↦ L n (K.curry y * g)) atTop (𝓝 (A g y)) := by
    simpa only [hL, hA, ContinuousMap.mul_apply, ContinuousMap.curry_apply]
      using hq (K.curry y * g)
  have hK := isCompactOperator_of_continuousKernel μ K A hA
  have hinj : Function.Injective fun ψ ↦ ψ - A ψ := by
    intro ψ χ h
    apply sub_eq_zero.mp
    apply huniq
    intro y
    rw [← hA, map_sub]
    exact congrArg (fun g : C(X, 𝕜) ↦ g y) (sub_eq_sub_iff_sub_eq_sub.mp h)
  have hφ' : φ - A φ = f := by
    ext y
    rw [ContinuousMap.sub_apply, hA, sub_eq_iff_eq_add]
    exact hφ y
  have hstrong := nystromOperator_tendsto K A B L hM0 hM hB hpoint
  obtain ⟨C, -, hU⟩ := eventually_secondKind_boundedInverse A B hK hinj
    (nystromOperator_collectivelyCompact K B L hM0 hM hB) hstrong
  obtain ⟨φₕ, hlim, hsolve⟩ := exists_eventually_eq_of_secondKind A B f φ hφ' (hstrong φ) hU
  refine ⟨φₕ, hlim, ?_⟩
  filter_upwards [hsolve] with n hn
  have heq (y : X) : φₕ n y = f y + ∑ j, (w n j : 𝕜) * K (y, x n j) * φₕ n (x n j) := by
    have h := congrArg (fun g : C(X, 𝕜) ↦ g y) hn
    rw [ContinuousMap.sub_apply, sub_eq_iff_eq_add, nystromOperator_apply] at h
    exact h
  refine ⟨fun i ↦ φₕ n (x n i), ⟨fun i ↦ heq _, heq⟩, fun c hc ↦ ?_⟩
  funext i
  exact (hc.1 i).trans (hc.2 (x n i)).symm


section Volterra
/-- The closed triangle `a ≤ s ≤ t ≤ b`. -/
private def volterraTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}
/-- The Volterra triangle is closed. -/
private theorem isClosed_volterraTriangle (a b : ℝ) : IsClosed (volterraTriangle a b) := by
  have hset : volterraTriangle a b =
      {p : ℝ × ℝ | a ≤ p.2} ∩ ({p | p.2 ≤ p.1} ∩ {p | p.1 ≤ b}) := by
    ext p
    simp only [volterraTriangle, mem_ofPred_eq, mem_inter_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))
/-- The Volterra triangle is compact. -/
private theorem isCompact_volterraTriangle (a b : ℝ) : IsCompact (volterraTriangle a b) := by
  refine ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_Icc (a := a) (b := b))).of_isClosed_subset
    (isClosed_volterraTriangle a b) fun p hp => ?_
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
/-- A smaller time horizon embeds the triangle. -/
private theorem volterraTriangle_mono {a b c : ℝ} (hbc : b ≤ c) :
    volterraTriangle a b ⊆ volterraTriangle a c :=
  fun _p hp => ⟨hp.1, hp.2.1, hp.2.2.trans hbc⟩
/-- Retraction of the plane onto the triangle `a ≤ s ≤ t ≤ b`. -/
private def volterraClamp (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max a (min b p.1), max a (min (max a (min b p.1)) p.2))
/-- The triangle retraction is continuous. -/
private theorem continuous_volterraClamp (a b : ℝ) : Continuous (volterraClamp a b) := by
  unfold volterraClamp
  fun_prop
/-- The retraction lands in the triangle whenever `a ≤ b`. -/
private theorem volterraClamp_mem {a b : ℝ} (hab : a ≤ b) (p : ℝ × ℝ) :
    volterraClamp a b p ∈ volterraTriangle a b := by
  dsimp [volterraTriangle, volterraClamp]
  exact ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _),
    max_le hab (min_le_left _ _)⟩
/-- The retraction fixes the triangle. -/
private theorem volterraClamp_eq_of_mem {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle a b) : volterraClamp a b p = p := by
  rw [volterraClamp, min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1),
    min_eq_right hp.2.1, max_eq_right hp.1]
/-- Continuous extension of a triangle kernel to the whole plane. -/
private def volterraKernelExtend (a b : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  K (volterraClamp a b (t, s)).1 (volterraClamp a b (t, s)).2
/-- The extended kernel is continuous on the plane. -/
private theorem continuous_uncurry_volterraKernelExtend {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle a b)) :
    Continuous (Function.uncurry (volterraKernelExtend a b K)) :=
  (hK.comp_continuous (continuous_volterraClamp a b) (volterraClamp_mem hab)).congr fun _ => rfl
/-- The extension agrees with the kernel on the triangle. -/
private theorem volterraKernelExtend_eq {a b : ℝ} {K : ℝ → ℝ → ℝ} {t s : ℝ}
    (hp : (t, s) ∈ volterraTriangle a b) : volterraKernelExtend a b K t s = K t s := by
  rw [volterraKernelExtend, volterraClamp_eq_of_mem hp]
/-- A continuous kernel on a nonempty triangle is globally bounded after extension. -/
private theorem exists_volterraKernelExtend_bound {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s, ‖volterraKernelExtend a b K t s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle a b).exists_bound_of_continuousOn hK
  refine ⟨M, (norm_nonneg _).trans (hM (a, a) ⟨le_rfl, le_rfl, hab⟩), fun t s => ?_⟩
  rw [volterraKernelExtend,
    ← congr_fun (Function.uncurry_def K) (volterraClamp a b (t, s))]
  exact hM _ (volterraClamp_mem hab (t, s))
/-- Iterated Volterra kernels, beginning with the kernel itself. -/
private def volterraIteratedKernel (H : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, s => H t s
  | n + 1, t, s => ∫ v in s..t, H t v * volterraIteratedKernel H n v s
/-- Affine reparameterization of an interval integral. -/
private theorem intervalIntegral_segment (g : ℝ → ℝ) (s t : ℝ) :
    (t - s) * ∫ u in (0 : ℝ)..1, g (s + (t - s) * u) = ∫ v in s..t, g v := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g (t - s) s
  rw [smul_eq_mul] at h
  have h0 : s + (t - s) * 0 = s := by rw [mul_zero, add_zero]
  have h1 : s + (t - s) * 1 = t := by rw [mul_one, add_comm, sub_add_cancel]
  rw [h0, h1] at h
  exact h
/-- Every iterated kernel is jointly continuous. -/
private theorem continuous_uncurry_volterraIteratedKernel {H : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) (n : ℕ) :
    Continuous (Function.uncurry (volterraIteratedKernel H n)) := by
  induction n with
  | zero => simpa [Function.uncurry, volterraIteratedKernel] using hH
  | succ n ih =>
    let f : ℝ × ℝ → ℝ → ℝ := fun p u =>
      H p.1 (p.2 + (p.1 - p.2) * u) *
        volterraIteratedKernel H n (p.2 + (p.1 - p.2) * u) p.2
    have hf : Continuous (Function.uncurry f) := by
      have hlin : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (q.1.1 - q.1.2) * q.2 := by
        fun_prop
      have hHc : Continuous fun q : (ℝ × ℝ) × ℝ =>
          H q.1.1 (q.1.2 + (q.1.1 - q.1.2) * q.2) :=
        hH.comp ((continuous_fst.comp continuous_fst).prodMk hlin)
      have hIc : Continuous fun q : (ℝ × ℝ) × ℝ =>
          volterraIteratedKernel H n (q.1.2 + (q.1.1 - q.1.2) * q.2) q.1.2 :=
        ih.comp (hlin.prodMk (continuous_snd.comp continuous_fst))
      exact (hHc.mul hIc).congr fun _ => rfl
    have hint : Continuous fun p : ℝ × ℝ => (p.1 - p.2) * ∫ u in (0 : ℝ)..1, f p u :=
      (continuous_fst.sub continuous_snd).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hf 0 1)
    refine hint.congr fun p => ?_
    simpa [f, Function.uncurry, volterraIteratedKernel] using intervalIntegral_segment
      (fun v => H p.1 v * volterraIteratedKernel H n v p.2) p.2 p.1
/-- Integral of a monomial shifted to the left endpoint. -/
private theorem integral_sub_pow (n : ℕ) (s t : ℝ) :
    ∫ v in s..t, (v - s) ^ n = (t - s) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ n) s, sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
/-- The product of a kernel bound with an iterated-kernel bound. -/
private theorem volterra_integrand_mul (M x : ℝ) (n : ℕ) :
    M * (M ^ (n + 1) * x ^ n / (n.factorial : ℝ)) =
      M ^ (n + 2) / (n.factorial : ℝ) * x ^ n := by
  field_simp
  ring
/-- The factorial step relating consecutive Neumann majorants. -/
private theorem mul_div_factorial_succ (c L : ℝ) (n : ℕ) :
    c / (n.factorial : ℝ) * (L / (↑n + 1)) = c * L / ((n + 1).factorial : ℝ) := by
  have hfact : ((n + 1).factorial : ℝ) = (↑n + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  rw [hfact]
  field_simp
/-- A pure power of `M` matches the geometric-factorial majorant. -/
private theorem volterra_majorant_mul (M L : ℝ) (n : ℕ) :
    M ^ (n + 1) * L ^ n / (n.factorial : ℝ) = M * (M * L) ^ n / (n.factorial : ℝ) := by
  rw [pow_succ', mul_assoc, ← mul_pow]
/-- The integrated tail of an iterated kernel is a factorial series. -/
private theorem volterra_tail_majorant (M L : ℝ) (n : ℕ) :
    L * (M ^ (n + 2) * L ^ n / (n.factorial : ℝ)) =
      (L * M ^ 2) * (M * L) ^ n / (n.factorial : ℝ) := by
  field_simp
  ring
/-- Scalar multiples of the exponential series are summable. -/
private theorem summable_mul_pow_div_factorial (c x : ℝ) :
    Summable fun n : ℕ => c * x ^ n / (n.factorial : ℝ) := by
  simpa [mul_div_assoc] using (Real.summable_pow_div_factorial x).mul_left c
/-- The integrand bound for a homogeneous Volterra iterate. -/
private theorem volterra_homogeneous_integrand (M B s : ℝ) (n : ℕ) :
    M * (B * (M * s) ^ n / (n.factorial : ℝ)) =
      B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n := by
  field_simp
  ring
/-- Factorial bound for the iterated kernels of a bounded continuous kernel. -/
private theorem norm_volterraIteratedKernel_le {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M) :
    ∀ n : ℕ, ∀ t s : ℝ, s ≤ t →
      ‖volterraIteratedKernel H n t s‖ ≤
        M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t s _
    rw [volterraIteratedKernel, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one]
    exact hbound t s
  | succ n ih =>
    intro t s hst
    have hslice : Continuous fun v =>
        H t v * volterraIteratedKernel H n v s :=
      (hH.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uncurry_volterraIteratedKernel hH n).comp
          (continuous_id.prodMk continuous_const))
    have hint := hslice.intervalIntegrable (μ := volume) s t
    have hmaj : Continuous fun v =>
        M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow n)
    rw [volterraIteratedKernel]
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
    refine (intervalIntegral.integral_mono_on hst hint.norm (hmaj.intervalIntegrable s t)
      fun v hv => ?_).trans_eq ?_
    · calc
        ‖H t v * volterraIteratedKernel H n v s‖
            = ‖H t v‖ * ‖volterraIteratedKernel H n v s‖ := norm_mul _ _
        _ ≤ M * (M ^ (n + 1) * (v - s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (hbound t v) (ih v s hv.1) (norm_nonneg _) hM0
        _ = M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
            volterra_integrand_mul M (v - s) n
    · rw [intervalIntegral.integral_const_mul, integral_sub_pow, mul_div_factorial_succ]
/-- The Neumann series of iterated kernels. -/
private def volterraResolvent (H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∑' n, volterraIteratedKernel H n t s
/-- On a time-ordered pair the iterated kernels are absolutely summable. -/
private theorem summable_volterraIteratedKernel {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) : Summable fun n => volterraIteratedKernel H n t s :=
  Summable.of_norm_bounded (summable_mul_pow_div_factorial M (M * (t - s))) fun n => by
    calc
      ‖volterraIteratedKernel H n t s‖
          ≤ M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ) :=
            norm_volterraIteratedKernel_le hH hM0 hbound n t s hst
      _ = M * (M * (t - s)) ^ n / (n.factorial : ℝ) := volterra_majorant_mul M (t - s) n
/-- The resolvent series is continuous on each finite triangle. -/
private theorem continuousOn_uncurry_volterraResolvent {H : ℝ → ℝ → ℝ} {M a b : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M) :
    ContinuousOn (Function.uncurry (volterraResolvent H)) (volterraTriangle a b) := by
  refine (continuousOn_tsum
    (fun n => (continuous_uncurry_volterraIteratedKernel hH n).continuousOn)
    (summable_mul_pow_div_factorial M (M * (b - a))) fun n p hp => ?_).congr fun p _ => ?_
  · calc
      ‖volterraIteratedKernel H n p.1 p.2‖
          ≤ M ^ (n + 1) * (p.1 - p.2) ^ n / (n.factorial : ℝ) :=
            norm_volterraIteratedKernel_le hH hM0 hbound n p.1 p.2 hp.2.1
      _ ≤ M ^ (n + 1) * (b - a) ^ n / (n.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _)
          exact pow_le_pow_left₀ (sub_nonneg.mpr hp.2.1) (by linarith [hp.1, hp.2.2]) n
      _ = M * (M * (b - a)) ^ n / (n.factorial : ℝ) := volterra_majorant_mul M (b - a) n
  · simp [Function.uncurry, volterraResolvent]
/-- Norms of the sliced iterated kernels have summable integrals. -/
private theorem summable_volterra_norm_integral {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    Summable fun n => ∫ v in Ioc s t, ‖H t v * volterraIteratedKernel H n v s‖ := by
  refine Summable.of_nonneg_of_le
      (f := fun n => (t - s) * (M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ)))
      (fun n => ?_) (fun n => ?_) ?_
  · rw [← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
  · rw [← intervalIntegral.integral_of_le hst]
    have hslice : Continuous fun v => H t v * volterraIteratedKernel H n v s :=
      (hH.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uncurry_volterraIteratedKernel hH n).comp
          (continuous_id.prodMk continuous_const))
    have hmaj : IntervalIntegrable
        (fun _ => M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ)) volume s t :=
      intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on hst
        ((continuous_norm.comp hslice).intervalIntegrable s t) hmaj
      fun v hv => ?_).trans_eq ?_
    · have hpow : (v - s) ^ n ≤ (t - s) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hv.1) (by linarith [hv.2]) n
      calc
        ‖H t v * volterraIteratedKernel H n v s‖
            = ‖H t v‖ * ‖volterraIteratedKernel H n v s‖ := norm_mul _ _
        _ ≤ M * (M ^ (n + 1) * (v - s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (hbound t v) (norm_volterraIteratedKernel_le hH hM0 hbound n v s hv.1)
              (norm_nonneg _) hM0
        _ = M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
            volterra_integrand_mul M (v - s) n
        _ ≤ M ^ (n + 2) / (n.factorial : ℝ) * (t - s) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ) := by rw [mul_div_right_comm]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  · have htail := summable_mul_pow_div_factorial ((t - s) * M ^ 2) (M * (t - s))
    simp_rw [← volterra_tail_majorant M (t - s)] at htail
    exact htail
/-- The extended resolvent satisfies the resolvent equation on every ordered pair. -/
private theorem volterraResolvent_eq_extend {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    volterraResolvent H t s =
      H t s + ∫ v in s..t, H t v * volterraResolvent H v s := by
  have hsum := summable_volterraIteratedKernel hH hbound hM0 hst
  have hinter : ∀ n, IntegrableOn (fun v => H t v * volterraIteratedKernel H n v s)
      (Ioc s t) := by
    intro n
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact ((hH.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_uncurry_volterraIteratedKernel hH n).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable s t
  rw [volterraResolvent, hsum.tsum_eq_zero_add, volterraIteratedKernel]
  refine congrArg (H t s + ·) ?_
  simp_rw [volterraIteratedKernel, intervalIntegral.integral_of_le hst]
  rw [integral_tsum_of_summable_integral_norm hinter
    (summable_volterra_norm_integral hH hbound hM0 hst)]
  simp_rw [tsum_mul_left, volterraResolvent]
/-- On the original triangle the resolvent equation is expressed by `K`. -/
private theorem volterraResolvent_on_triangle {K : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) (hM0 : 0 ≤ M)
    (hM : ∀ t s, ‖volterraKernelExtend 0 T K t s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    volterraResolvent (volterraKernelExtend 0 T K) t s = K t s + ∫ v in s..t,
      K t v * volterraResolvent (volterraKernelExtend 0 T K) v s := by
  have hH := continuous_uncurry_volterraKernelExtend hT hK
  rw [volterraResolvent_eq_extend hH hM hM0 hs.2, volterraKernelExtend_eq ⟨hs.1, hs.2, ht.2⟩]
  refine congrArg (K t s + ·) (intervalIntegral.integral_congr fun v hv => ?_)
  have hvI : v ∈ Icc s t := by simpa [uIcc_of_le hs.2] using hv
  rw [volterraKernelExtend_eq ⟨hs.1.trans hvI.1, hvI.2, ht.2⟩]
/-- The continuous extension, cut off outside the triangle. -/
private def volterraTriangleFun (a b : ℝ) (F : ℝ → ℝ → ℝ) (s v : ℝ) : ℝ :=
  (volterraTriangle a b).indicator (fun p => volterraKernelExtend a b F p.1 p.2) (v, s)
/-- Inside the triangle the cutoff extension reproduces `F`. -/
private theorem volterraTriangleFun_eq {a b : ℝ} {F : ℝ → ℝ → ℝ} {s v : ℝ}
    (hp : (v, s) ∈ volterraTriangle a b) : volterraTriangleFun a b F s v = F v s := by
  rw [volterraTriangleFun, indicator_of_mem hp, volterraKernelExtend_eq hp]
/-- Outside the triangle the cutoff extension vanishes. -/
private theorem volterraTriangleFun_of_notMem {a b : ℝ} {F : ℝ → ℝ → ℝ} {s v : ℝ}
    (hp : (v, s) ∉ volterraTriangle a b) : volterraTriangleFun a b F s v = 0 := by
  rw [volterraTriangleFun, indicator_of_notMem hp]
/-- The cutoff extension is strongly measurable on the plane. -/
private theorem stronglyMeasurable_volterraExtendIndicator {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    StronglyMeasurable ((volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2)) :=
  (continuous_uncurry_volterraKernelExtend hab hF).stronglyMeasurable.indicator
    (isClosed_volterraTriangle a b).measurableSet
/-- Slices of the cutoff extension are interval integrable. -/
private theorem intervalIntegrable_volterraIndicator {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b))
    {φ : ℝ → ℝ × ℝ} (hφ : Measurable φ) :
    IntervalIntegrable (fun x => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (φ x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hab hF
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (((stronglyMeasurable_volterraExtendIndicator hab hF).comp_measurable
        hφ).aestronglyMeasurable.restrict)
    M (Eventually.of_forall fun x => ?_)
  rcases indicator_eq_zero_or_self (volterraTriangle a b)
      (fun p => volterraKernelExtend a b F p.1 p.2) (φ x) with hx | hx
  · rw [hx, norm_zero]; exact hM0
  · rw [hx]; exact hM (φ x).1 (φ x).2
/-- The cutoff extension is integrable on the ambient square. -/
private theorem integrableOn_volterraTriangleFun {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    IntegrableOn (Function.uncurry (volterraTriangleFun a b F)) (uIoc a b ×ˢ uIoc a b) := by
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hab hF
  have hsm := (stronglyMeasurable_volterraExtendIndicator hab hF).comp_measurable measurable_swap
  have hfin : volume (Icc a b ×ˢ Icc a b) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hint : IntegrableOn (fun p : ℝ × ℝ => (volterraTriangle a b).indicator
      (fun q => volterraKernelExtend a b F q.1 q.2) p.swap) (Icc a b ×ˢ Icc a b) := by
    refine IntegrableOn.of_bound hfin hsm.aestronglyMeasurable.restrict M
      (Eventually.of_forall fun p => ?_)
    rcases indicator_eq_zero_or_self (volterraTriangle a b)
        (fun q => volterraKernelExtend a b F q.1 q.2) p.swap with hp | hp
    · rw [hp, norm_zero]; exact hM0
    · rw [hp]; exact hM p.2 p.1
  have heq : EqOn (fun p : ℝ × ℝ => (volterraTriangle a b).indicator
      (fun q => volterraKernelExtend a b F q.1 q.2) p.swap)
      (Function.uncurry (volterraTriangleFun a b F)) (Icc a b ×ˢ Icc a b) := by
    intro p _
    simp [Function.uncurry, volterraTriangleFun, Prod.swap]
  rw [integrableOn_congr_fun heq (isClosed_Icc.prod isClosed_Icc).measurableSet] at hint
  exact hint.mono_set (by
    rw [uIoc_of_le hab]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
/-- Integrating the cutoff in the inner variable recovers the triangle integral. -/
private theorem integral_volterraTriangleFun_inner {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ∫ v in a..b, volterraTriangleFun a b F s v = ∫ v in s..b, F v s := by
  have hEq : EqOn (fun v => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (v, s))
      (fun v => volterraTriangleFun a b F s v) (Ι a b) := fun _ _ => rfl
  have hφ := (intervalIntegrable_volterraIndicator hab hF
    (measurable_id.prodMk measurable_const)).congr hEq
  have hleft := hφ.mono_set (by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hs.2)
  have hright := hφ.mono_set (by
    rw [uIcc_of_le hs.2, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 le_rfl)
  have hzero : ∫ v in a..s, volterraTriangleFun a b F s v = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hs.1 fun v hv =>
      volterraTriangleFun_of_notMem fun hmem => (not_le_of_gt hv.2) hmem.2.1,
      intervalIntegral.integral_zero]
  have hpos : ∫ v in s..b, volterraTriangleFun a b F s v = ∫ v in s..b, F v s := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hvI : v ∈ Icc s b := by simpa [uIcc_of_le hs.2] using hv
    exact volterraTriangleFun_eq ⟨hs.1, hvI.1, hvI.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hzero, zero_add, hpos]
/-- Integrating the cutoff in the outer variable recovers the triangle integral. -/
private theorem integral_volterraTriangleFun_outer {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) {v : ℝ}
    (hv : v ∈ Icc a b) :
    ∫ s in a..b, volterraTriangleFun a b F s v = ∫ s in a..v, F v s := by
  have hEq : EqOn (fun s => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (v, s))
      (fun s => volterraTriangleFun a b F s v) (Ι a b) := fun _ _ => rfl
  have hφ := (intervalIntegrable_volterraIndicator hab hF
    (measurable_const.prodMk measurable_id)).congr hEq
  have hleft := hφ.mono_set (by
    rw [uIcc_of_le hv.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hv.2)
  have hright := hφ.mono_set (by
    rw [uIcc_of_le hv.2, uIcc_of_le hab]
    exact Icc_subset_Icc hv.1 le_rfl)
  have hzero : ∫ s in v..b, volterraTriangleFun a b F s v = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hv.2 fun s hs =>
      volterraTriangleFun_of_notMem fun hmem => (not_le_of_gt hs.1) hmem.2.1,
      intervalIntegral.integral_zero]
  have hpos : ∫ s in a..v, volterraTriangleFun a b F s v = ∫ s in a..v, F v s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsI : s ∈ Icc a v := by simpa [uIcc_of_le hv.1] using hs
    exact volterraTriangleFun_eq ⟨hsI.1, hsI.2, hv.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hpos, hzero, add_zero]
/-- Fubini on the Volterra triangle for a continuous integrand. -/
private theorem intervalIntegral_volterra_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    ∫ s in a..b, ∫ v in s..b, F v s = ∫ v in a..b, ∫ s in a..v, F v s := by
  have hswap := intervalIntegral_intervalIntegral_swap (integrableOn_volterraTriangleFun hab hF)
  have hL : ∫ s in a..b, ∫ v in s..b, F v s =
      ∫ s in a..b, ∫ v in a..b, volterraTriangleFun a b F s v := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsI : s ∈ Icc a b := by simpa [uIcc_of_le hab] using hs
    exact (integral_volterraTriangleFun_inner hab hF hsI).symm
  rw [hL, hswap]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hvI : v ∈ Icc a b := by simpa [uIcc_of_le hab] using hv
  exact integral_volterraTriangleFun_outer hab hF hvI
/-- A continuous kernel times a continuous density is interval integrable. -/
private theorem intervalIntegrable_volterra_product {K : ℝ → ℝ → ℝ} {T t : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) t)) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => K t s * f s) volume 0 t := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.mul ?_ hf)
  refine hK.comp' (continuous_const.prodMk continuous_id).continuousOn fun s hs => ?_
  exact ⟨hs.1, hs.2, ht.2⟩
/-- Homogeneous continuous solutions of a Volterra equation vanish. -/
private theorem eqOn_volterra_homogeneous {K : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (0 : ℝ) T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, e t = ∫ s in (0 : ℝ)..t, K t s * e s) :
    EqOn e (fun _ => (0 : ℝ)) (Icc (0 : ℝ) T) := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle 0 T).exists_bound_of_continuousOn hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨le_rfl, le_rfl, hT⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  have hrec : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      ‖e t‖ ≤ B * (M * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hB t ht
    | succ n ih =>
      intro t ht
      have hint := intervalIntegrable_volterra_product hK
        (he.mono (Icc_subset_Icc le_rfl ht.2)) ht
      have hmaj : Continuous fun s =>
          B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
        continuous_const.mul (continuous_id.pow n)
      calc
        ‖e t‖ = ‖∫ s in (0 : ℝ)..t, K t s * e s‖ := by rw [heq t ht]
        _ ≤ ∫ s in (0 : ℝ)..t, ‖K t s * e s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
            intervalIntegral.integral_mono_on ht.1 hint.norm (hmaj.intervalIntegrable 0 t)
              fun s hs => by
                have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
                calc
                  ‖K t s * e s‖ = ‖K t s‖ * ‖e s‖ := norm_mul _ _
                  _ ≤ M * (B * (M * s) ^ n / (n.factorial : ℝ)) :=
                      mul_le_mul (hM (t, s) ⟨hs.1, hs.2, ht.2⟩) (ih s hsT) (norm_nonneg _) hM0
                  _ = B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
                      volterra_homogeneous_integrand M B s n
        _ = B * (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero n), sub_zero, mul_div_factorial_succ, mul_assoc,
              ← mul_pow]
  intro t ht
  have hzero := (summable_mul_pow_div_factorial B (M * t)).tendsto_atTop_zero
  have hle : ‖e t‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hzero fun n => hrec n t ht
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
/-- The variation-of-constants integral depends continuously on the upper limit. -/
private theorem continuousOn_volterra_variation {T : ℝ} (hT : 0 ≤ T) {R : ℝ → ℝ → ℝ}
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, R t s * g s) (Icc (0 : ℝ) T) := by
  let tclamp : ℝ → ℝ := fun t => max 0 (min T t)
  let uclamp : ℝ → ℝ := fun u => max 0 (min 1 u)
  have htC : Continuous tclamp := continuous_const.max (continuous_const.min continuous_id)
  have huC : Continuous uclamp := continuous_const.max (continuous_const.min continuous_id)
  let f : ℝ → ℝ → ℝ := fun t u =>
    R (tclamp t) (tclamp t * uclamp u) * g (tclamp t * uclamp u)
  have hmap : Continuous fun q : ℝ × ℝ => (tclamp q.1, tclamp q.1 * uclamp q.2) :=
    (htC.comp continuous_fst).prodMk
      ((htC.comp continuous_fst).mul (huC.comp continuous_snd))
  have hclamp (q : ℝ × ℝ) : 0 ≤ tclamp q.1 ∧ tclamp q.1 ≤ T ∧ 0 ≤ uclamp q.2 ∧ uclamp q.2 ≤ 1 :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  have hmem : ∀ q : ℝ × ℝ,
      (tclamp q.1, tclamp q.1 * uclamp q.2) ∈ volterraTriangle 0 T := by
    intro q
    obtain ⟨ht0, htT, hu0, hu1⟩ := hclamp q
    exact ⟨mul_nonneg ht0 hu0, mul_le_of_le_one_right ht0 hu1, htT⟩
  have hgmem : ∀ q : ℝ × ℝ, tclamp q.1 * uclamp q.2 ∈ Icc (0 : ℝ) T := by
    intro q
    obtain ⟨ht0, htT, hu0, hu1⟩ := hclamp q
    exact ⟨mul_nonneg ht0 hu0, le_trans (mul_le_of_le_one_right ht0 hu1) htT⟩
  have hf : Continuous (Function.uncurry f) := by
    have hRc : Continuous fun q : ℝ × ℝ =>
        R (tclamp q.1) (tclamp q.1 * uclamp q.2) :=
      hR.comp_continuous hmap hmem
    have hgc : Continuous fun q : ℝ × ℝ => g (tclamp q.1 * uclamp q.2) :=
      hg.comp_continuous ((htC.comp continuous_fst).mul (huC.comp continuous_snd)) hgmem
    exact (hRc.mul hgc).congr fun _ => rfl
  have hint : Continuous fun t => tclamp t * ∫ u in (0 : ℝ)..1, f t u :=
    htC.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hf 0 1)
  refine ContinuousOn.congr (hint.continuousOn.mono (subset_univ _)) fun t ht => ?_
  have htc : tclamp t = t := by
    unfold tclamp
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hsub : t * ∫ u in (0 : ℝ)..1, R t (t * u) * g (t * u) =
      ∫ s in (0 : ℝ)..t, R t s * g s := by
    simpa [sub_zero, add_zero] using
      intervalIntegral_segment (fun s => R t s * g s) 0 t
  have hint_eq : ∫ u in (0 : ℝ)..1, f t u =
      ∫ u in (0 : ℝ)..1, R t (t * u) * g (t * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hu
    have huc : uclamp u = u := by
      unfold uclamp
      rw [min_eq_right huI.2, max_eq_right huI.1]
    simp [f, htc, huc]
  rw [htc, hint_eq]
  exact hsub.symm
/-- The resolvent variation solves the inhomogeneous Volterra equation. -/
private theorem volterra_variation_solves {K R : ℝ → ℝ → ℝ} {T : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T))
    (hReq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
      R t s = K t s + ∫ v in s..t, K t v * R v s)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    g t + ∫ s in (0 : ℝ)..t, R t s * g s =
      g t + ∫ s in (0 : ℝ)..t, K t s * (g s + ∫ u in (0 : ℝ)..s, R s u * g u) := by
  set inner := fun s => ∫ u in (0 : ℝ)..s, R s u * g u
  have hRg := intervalIntegrable_volterra_product hR
    (hg.mono (Icc_subset_Icc le_rfl ht.2)) ht
  have hKg := intervalIntegrable_volterra_product hK
    (hg.mono (Icc_subset_Icc le_rfl ht.2)) ht
  have hpoint : EqOn (fun s => (∫ v in s..t, K t v * R v s) * g s)
      (fun s => R t s * g s - K t s * g s) (Icc (0 : ℝ) t) := by
    intro s hs
    dsimp
    have hsub : ∫ v in s..t, K t v * R v s = R t s - K t s := by
      rw [hReq t ht s hs]
      exact (add_sub_cancel_left (K t s) _).symm
    rw [hsub, sub_mul]
  have hsplit : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
      (∫ s in (0 : ℝ)..t, R t s * g s) - (∫ s in (0 : ℝ)..t, K t s * g s) := by
    rw [← intervalIntegral.integral_sub hRg hKg]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]
    exact hpoint
  have hF : ContinuousOn (Function.uncurry fun v s => K t v * R v s * g s)
      (volterraTriangle 0 t) := by
    have hKc : ContinuousOn (fun p : ℝ × ℝ => K t p.1) (volterraTriangle 0 t) :=
      hK.comp' (continuous_const.prodMk continuous_fst).continuousOn fun p hp =>
        ⟨le_trans hp.1 hp.2.1, hp.2.2, ht.2⟩
    have hRc : ContinuousOn (Function.uncurry R) (volterraTriangle 0 t) :=
      hR.mono (volterraTriangle_mono ht.2)
    have hgc : ContinuousOn (fun p : ℝ × ℝ => g p.2) (volterraTriangle 0 t) :=
      hg.comp' continuous_snd.continuousOn fun p hp =>
        ⟨hp.1, hp.2.1.trans (hp.2.2.trans ht.2)⟩
    exact ((hKc.mul hRc).mul hgc).congr fun _ _ => rfl
  have hdouble : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
      ∫ v in (0 : ℝ)..t, K t v * inner v := by
    have hswap := intervalIntegral_volterra_swap ht.1 hF
    have hL : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
        ∫ s in (0 : ℝ)..t, ∫ v in s..t, K t v * R v s * g s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← intervalIntegral.integral_mul_const]
    have hRgt : ∫ v in (0 : ℝ)..t, ∫ s in (0 : ℝ)..v, K t v * R v s * g s =
        ∫ v in (0 : ℝ)..t, K t v * inner v := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [intervalIntegral.integral_congr fun s _ => mul_assoc (K t v) (R v s) (g s),
        intervalIntegral.integral_const_mul]
    rw [hL, hswap, hRgt]
  have hRg_eq : ∫ s in (0 : ℝ)..t, R t s * g s =
      (∫ s in (0 : ℝ)..t, K t s * g s) + (∫ v in (0 : ℝ)..t, K t v * inner v) := by
    rw [hdouble] at hsplit
    have h := sub_eq_iff_eq_add.mp hsplit.symm
    rw [add_comm] at h
    exact h
  have hinner : ContinuousOn inner (Icc (0 : ℝ) t) :=
    continuousOn_volterra_variation ht.1 (hR.mono (volterraTriangle_mono ht.2))
      (hg.mono (Icc_subset_Icc le_rfl ht.2))
  have hKin := intervalIntegrable_volterra_product hK hinner ht
  calc
    g t + ∫ s in (0 : ℝ)..t, R t s * g s
        = g t + ((∫ s in (0 : ℝ)..t, K t s * g s) +
            (∫ v in (0 : ℝ)..t, K t v * inner v)) := by
          rw [hRg_eq]
    _ = g t + ∫ s in (0 : ℝ)..t, (K t s * g s + K t s * inner s) := by
          rw [← intervalIntegral.integral_add hKg hKin]
    _ = g t + ∫ s in (0 : ℝ)..t, K t s * (g s + inner s) := by
          refine congrArg (g t + ·) (intervalIntegral.integral_congr fun s _ => ?_)
          exact (mul_add (K t s) (g s) (inner s)).symm
/-- Two continuous solutions of the same Volterra equation agree. -/
private theorem eqOn_volterra_secondKind {K : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {g y u : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (0 : ℝ) T))
    (hyq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s)
    (hu : ContinuousOn u (Icc (0 : ℝ) T))
    (huq : ∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, K t s * u s) :
    EqOn u y (Icc (0 : ℝ) T) := by
  set e := fun t => u t - y t
  have he : ContinuousOn e (Icc (0 : ℝ) T) := hu.sub hy
  have heq : ∀ t ∈ Icc (0 : ℝ) T, e t = ∫ s in (0 : ℝ)..t, K t s * e s := by
    intro t ht
    have hKu := intervalIntegrable_volterra_product hK
      (hu.mono (Icc_subset_Icc le_rfl ht.2)) ht
    have hKy := intervalIntegrable_volterra_product hK
      (hy.mono (Icc_subset_Icc le_rfl ht.2)) ht
    dsimp [e]
    rw [huq t ht, hyq t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hKu hKy]
    refine intervalIntegral.integral_congr fun _ _ => (mul_sub _ _ _).symm
  have h0 := eqOn_volterra_homogeneous hT hK he heq
  intro t ht
  exact eq_of_sub_eq_zero (h0 ht)
end Volterra

/-- **Gap 21.9.** Continuous Volterra kernels have resolvents and give unique
continuous second-kind solutions on the time interval. -/
theorem exists_volterra_resolvent (K : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}) :
    ∃ R : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry R) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
        R t s = K t s + ∫ v in s..t, K t v * R v s) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
        let y := fun t ↦ g t + ∫ s in (0 : ℝ)..t, R t s * g s
        ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) ∧
        ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) →
          (∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, K t s * u s) →
          EqOn u y (Icc 0 T) := by
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hT hK
  set H := volterraKernelExtend 0 T K
  have hH : Continuous (Function.uncurry H) := continuous_uncurry_volterraKernelExtend hT hK
  set R := volterraResolvent H
  have hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T) :=
    continuousOn_uncurry_volterraResolvent hH hM hM0
  have hReq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
      R t s = K t s + ∫ v in s..t, K t v * R v s :=
    fun t ht s hs => volterraResolvent_on_triangle hT hK hM0 hM ht hs
  refine ⟨R, hR, hReq, fun g hg => ?_⟩
  have hy : ContinuousOn (fun t => g t + ∫ s in (0 : ℝ)..t, R t s * g s) (Icc 0 T) :=
    hg.add (continuousOn_volterra_variation hT hR hg)
  have hyq : ∀ t ∈ Icc (0 : ℝ) T,
      g t + ∫ s in (0 : ℝ)..t, R t s * g s =
        g t + ∫ s in (0 : ℝ)..t, K t s * (g s + ∫ u in (0 : ℝ)..s, R s u * g u) :=
    fun t ht => volterra_variation_solves hK hR hReq hg ht
  exact ⟨hy, hyq, fun u hu huq => eqOn_volterra_secondKind hT hK hy hyq hu huq⟩

/-- The piecewise polynomial Volterra collocation equations. Earlier cells enter
as full integrals. At a collocation node the current polynomial enters on its
partial cell, so the equations also cover endpoint collocation. -/
def IsVolterraCollocation {n m : ℕ} (t : Fin (n + 1) → ℝ) (c : Fin m → ℝ)
    (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (p : Fin n → ℝ[X]) : Prop :=
  (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin n) (j : Fin m),
    let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
    (p i).eval τ = g τ + (∑ k ∈ Finset.univ.filter (· < i),
      ∫ s in t k.castSucc..t k.succ, K τ s * (p k).eval s) +
      ∫ s in t i.castSucc..τ, K τ s * (p i).eval s

/-- The defining equations of `NASC.IsVolterraCollocation`. -/
theorem isVolterraCollocation_iff {n m : ℕ} {t : Fin (n + 1) → ℝ} {c : Fin m → ℝ}
    {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {p : Fin n → ℝ[X]} :
    IsVolterraCollocation t c K g p ↔ (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin n) (j : Fin m),
      let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
      (p i).eval τ = g τ + (∑ k ∈ Finset.univ.filter (· < i),
        ∫ s in t k.castSucc..t k.succ, K τ s * (p k).eval s) +
        ∫ s in t i.castSucc..τ, K τ s * (p i).eval s :=
  Iff.rfl

/-- **Gap 21.10.** Smooth Volterra collocation on sufficiently fine meshes
has a uniform error of order the number of collocation nodes. -/
theorem exists_volterraCollocation_error_le {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 < T)
    (c : Fin m → ℝ) (hc : StrictMono c) (hc' : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (K : ℝ → ℝ → ℝ) (g y : ℝ → ℝ)
    (hK : ContDiff ℝ m (Function.uncurry K)) (hg : ContDiff ℝ m g)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
      StrictMono t → t 0 = 0 → t (Fin.last n) = T →
      ∀ h > (0 : ℝ), h < δ → (∀ i : Fin n, t i.succ - t i.castSucc ≤ h) →
      ∃! p : Fin n → ℝ[X], IsVolterraCollocation t c K g p ∧
        ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ), |y s - (p i).eval s| ≤ C * h ^ m := by
  sorry

/-- **Gap 21.11.** The graded collocation mesh resolves the initial singularity
of the Volterra equation, with order capped by the degree of collocation. -/
theorem exists_graded_volterraCollocation_error_le {m : ℕ} (hm : 0 < m) {T α r : ℝ}
    (hT : 0 < T) (hα : α ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (c : Fin m → ℝ) (hc : StrictMono c) (hc' : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (K : ℝ → ℝ → ℝ) (g y : ℝ → ℝ)
    (hK : ContDiff ℝ m (Function.uncurry K)) (hg : ContDiff ℝ m g)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * y s) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ < n →
      let t := fun j : Fin (n + 1) ↦ T * ((j.val : ℝ) / n) ^ r
      let W := fun t s ↦ (t - s) ^ (-α) * K t s
      ∃ p : Fin n → ℝ[X], IsVolterraCollocation t c W g p ∧
        ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          |y s - (p i).eval s| ≤ C * (T / n) ^ min (m : ℝ) (r * (1 - α)) := by
  sorry

/-- **Synopsis 21.16.** A compact operator with infinite-dimensional domain cannot
have a bounded inverse on its range: no bound `‖x‖ ≤ C ‖A x‖` holds. -/
theorem not_exists_norm_le_mul_norm_of_isCompactOperator {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : X →L[𝕜] Y) (hA : IsCompactOperator A) (hX : ¬FiniteDimensional 𝕜 X) :
    ¬∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖A x‖ := by
  rintro ⟨C, hC⟩
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hanti : AntilipschitzWith K A := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (hC (x - y)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  have hU := hanti.isUniformInducing A.uniformContinuous
  have hball := (hA.isCompact_closure_image_closedBall 1).totallyBounded
  exact hX (FiniteDimensional.of_totallyBounded_nhds_zero 𝕜
    (Metric.closedBall_mem_nhds 0 zero_lt_one)
    ((totallyBounded_image_iff hU).mp (hball.subset subset_closure)))

end NASC
