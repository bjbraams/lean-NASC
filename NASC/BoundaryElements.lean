module

public import NASC.FiniteElements
public import NASC.Support.BestApproximation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Positive
import NASC.Galerkin
import NASC.Support.Analysis

/-!
# Layer potentials and boundary elements

Single-layer jumps, the fractional trace estimate and coercivity of the Newton kernel,
and stable Galerkin approximation for compact perturbations of coercive forms.
The stability proof uses Mathlib's Fredholm alternative and coercive isomorphism theorem,
and convergence in operator norm after composition with a compact map.

## Notation

`ℝ³` is local notation for `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, the Euclidean space in
which TauCeti's Lipschitz domains and traces are set up; its boundaries carry
`NASC.frontierMeasure`.

## Main definitions

* `NASC.circleSingleLayer`: the logarithmic single-layer potential of a circle.
* `NASC.newtonSingleLayer`: the Newton single-layer potential of a surface measure.
* `NASC.boundaryHhalfNormSq`, `NASC.boundaryHminusHalfNorm`: the boundary `H^{1/2}` norm and
  its dual norm, both extended-valued.

## Main results

* `NASC.exists_circleSingleLayer_normal_jump`: the jump relation of the normal derivative.
* `NASC.exists_newtonSingleLayer_trace_bound`: mapping property `H^{-1/2} → H^{1/2}`.
* `NASC.exists_newtonSingleLayer_elliptic_bound`: ellipticity of the single-layer form.
* `NASC.eventually_galerkin_wellPosed_compactPerturbation`: Galerkin stability for compact
  perturbations of coercive operators.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Interval

local notation "ℝ³" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))

/-- The planar logarithmic single-layer potential on the radius-$R$ circle, with the density
`φ` given as a function of the angle. -/
def circleSingleLayer (R : ℝ) (φ : ℝ → ℝ) (z : ℂ) : ℝ :=
  -(R / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * Complex.exp (t * Complex.I)‖ * φ t

/-- The defining formula of `NASC.circleSingleLayer`. -/
theorem circleSingleLayer_def (R : ℝ) (φ : ℝ → ℝ) (z : ℂ) :
    circleSingleLayer R φ z = -(R / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖z - (R : ℂ) * Complex.exp (t * Complex.I)‖ * φ t :=
  (rfl)

/-- **Gap 21.12.** The exterior minus interior radial derivative of the circle
single layer is minus its density. -/
theorem exists_circleSingleLayer_normal_jump {R : ℝ} (hR : 0 < R) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hper : Function.Periodic φ (2 * Real.pi)) (θ : ℝ) :
    let u := fun r : ℝ ↦ circleSingleLayer R φ ((r : ℂ) * Complex.exp (θ * Complex.I))
    ∃ a b : ℝ, Tendsto (deriv u) (𝓝[<] R) (𝓝 a) ∧
      Tendsto (deriv u) (𝓝[>] R) (𝓝 b) ∧ b - a = -φ θ := by
  sorry

section NewtonKernel

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The single-layer potential `x ↦ ∫ φ y / (4π dist x y) dσ(y)` with the Newton kernel of
three-dimensional space, defined for any measure `σ` on a pseudometric space. It is used with
surface measure on a boundary in `ℝ³`. At `y = x` the kernel takes the junk value `0`, which
does not matter when `σ` has no atoms. -/
def newtonSingleLayer (σ : Measure X) (φ : X → ℝ) (x : X) : ℝ :=
  ∫ y, φ y / (4 * Real.pi * dist x y) ∂σ

/-- The defining formula of `NASC.newtonSingleLayer`. -/
theorem newtonSingleLayer_def (σ : Measure X) (φ : X → ℝ) (x : X) :
    newtonSingleLayer σ φ x = ∫ y, φ y / (4 * Real.pi * dist x y) ∂σ :=
  (rfl)

/-- The full squared norm of a trace of order one-half on a two-dimensional surface. -/
def boundaryHhalfNormSq (σ : Measure X) (u : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂σ) + fractionalBoundaryEnergy σ 2 u

/-- The defining formula of `NASC.boundaryHhalfNormSq`. -/
theorem boundaryHhalfNormSq_def (σ : Measure X) (u : X → ℝ) :
    boundaryHhalfNormSq σ u =
      (∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂σ) + fractionalBoundaryEnergy σ 2 u :=
  (rfl)

/-- The dual norm determined by unit fractional boundary tests. The extended-valued
version also applies before boundedness of the functional has been checked; it is `⊤` when the
pairing is unbounded on the unit ball. -/
def boundaryHminusHalfNorm (σ : Measure X) (φ : X → ℝ) : ℝ≥0∞ :=
  ⨆ u : X → ℝ, ⨆ (_ : Continuous u ∧ boundaryHhalfNormSq σ u ≤ 1),
    ENNReal.ofReal |∫ x, φ x * u x ∂σ|

/-- The defining formula of `NASC.boundaryHminusHalfNorm`. -/
theorem boundaryHminusHalfNorm_def (σ : Measure X) (φ : X → ℝ) :
    boundaryHminusHalfNorm σ φ = ⨆ u : X → ℝ, ⨆ (_ : Continuous u ∧ boundaryHhalfNormSq σ u ≤ 1),
      ENNReal.ofReal |∫ x, φ x * u x ∂σ| :=
  (rfl)

end NewtonKernel

/-- **Gap 21.13.** The Laplace single-layer mapping at trace order one-half on
a bounded Lipschitz boundary, estimated on continuous densities. -/
theorem exists_newtonSingleLayer_trace_bound {L : ℝ≥0} {Ω : Opens ℝ³}
    (hΩ : (Ω : Set ℝ³).IsLipschitzDomainWith L) (hb : Bornology.IsBounded (Ω : Set ℝ³)) :
    ∃ C ≥ (0 : ℝ), ∀ φ : ℝ³ → ℝ, Continuous φ →
      boundaryHhalfNormSq (frontierMeasure (Ω : Set ℝ³))
          (newtonSingleLayer (frontierMeasure (Ω : Set ℝ³)) φ) ≤
        ENNReal.ofReal C * boundaryHminusHalfNorm (frontierMeasure (Ω : Set ℝ³)) φ ^ 2 := by
  sorry

/-- **Gap 21.14.** The three-dimensional Newton single-layer form is elliptic
in the dual fractional trace norm, on continuous densities. The bound is stated in `ℝ≥0∞`, so
it also gives finiteness of the dual norm. -/
theorem exists_newtonSingleLayer_elliptic_bound {L : ℝ≥0} {Ω : Opens ℝ³}
    (hΩ : (Ω : Set ℝ³).IsLipschitzDomainWith L) (hb : Bornology.IsBounded (Ω : Set ℝ³)) :
    ∃ c > (0 : ℝ), ∀ φ : ℝ³ → ℝ, Continuous φ →
      ENNReal.ofReal c * boundaryHminusHalfNorm (frontierMeasure (Ω : Set ℝ³)) φ ^ 2 ≤
        ENNReal.ofReal (∫ x, φ x * newtonSingleLayer (frontierMeasure (Ω : Set ℝ³)) φ x
          ∂frontierMeasure (Ω : Set ℝ³)) := by
  sorry

/-- Factor an injective compact perturbation of a coercive operator into the coercive
operator and an invertible second-kind operator. -/
private theorem exists_secondKind_factor_of_compact_perturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D : H →L[ℂ] H) (hD : IsCompactOperator D) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 ≤ ‖inner ℂ v (A v)‖)
    (hinj : Function.Injective (A + D)) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
      (∀ x, A ((1 - K : H →L[ℂ] H) x) = (A + D) x) ∧ IsUnit (1 - K) := by
  let c : ℝ≥0 := ⟨α, hα.le⟩
  have hunitA := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A
    (show 0 < c from hα) (fun v ↦ by rw [norm_inner_symm, mul_comm]; exact hA v)
  obtain ⟨a, ha⟩ := hunitA
  let U := ContinuousLinearEquiv.unitsEquiv ℂ H a
  have hU : (U : H →L[ℂ] H) = A := ha
  let K := -(U.symm : H →L[ℂ] H).comp D
  let T := 1 - K
  have hAT (x : H) : A (T x) = (A + D) x := by
    rw [← hU]
    simp only [T, K, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, sub_neg_eq_add, map_add, U.apply_symm_apply, add_apply]
  have hK : IsCompactOperator K := (hD.clm_comp (U.symm : H →L[ℂ] H)).neg
  refine ⟨K, hK, hAT, isUnit_one_sub_of_isCompactOperator_of_injective K hK ?_⟩
  intro x y he
  exact hinj (by rw [← hAT, ← hAT, he])

/-- Solve the projected second-kind equation and transport its error estimate to the
Galerkin residual of a coercive operator plus its perturbation. -/
private theorem existsUnique_galerkin_of_bijective_projection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D K P : H →L[ℂ] H) (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (hmem : ∀ x, P x ∈ V) (hfixed : ∀ x ∈ V, P x = x)
    (hzero : ∀ x, P x = 0 ↔ V.orthogonalProjectionOnto (A x) = 0) {C M : ℝ}
    (hC : 0 ≤ C) (hnorm : ‖P‖ ≤ M)
    (hAT : ∀ x, A ((1 - K : H →L[ℂ] H) x) = (A + D) x)
    (hbij : Function.Bijective (1 - P.comp K : H →L[ℂ] H))
    (hbound : ∀ v, ‖v‖ ≤ C * ‖(1 - P.comp K : H →L[ℂ] H) v‖) :
    ∀ u : H, ∃! uh : V, (∀ v : V, inner ℂ v.val ((A + D) (u - uh.val)) = 0) ∧
      ‖u - uh.val‖ ≤ C * (1 + M) * bestApproximationError (V : Set H) u := by
  let T : H →L[ℂ] H := 1 - K
  let Tn : H →L[ℂ] H := 1 - P.comp K
  intro u
  obtain ⟨y, hy⟩ := hbij.surjective (P (T u))
  have hTy : y - P (K y) = P (T u) := hy
  have hym : y ∈ V := by
    rw [← sub_add_cancel y (P (K y)), hTy]
    exact V.add_mem (hmem _) (hmem _)
  have htest (w : H) :
      P (T w) = 0 ↔ ∀ v : V, inner ℂ v.val ((A + D) w) = 0 := by
    rw [hzero, hAT]
    constructor
    · intro hz v
      simpa only [hz, inner_zero_right] using
        (V.inner_orthogonalProjectionOnto_eq_of_mem_left v ((A + D) w)).symm
    · intro hz
      let q := V.orthogonalProjectionOnto ((A + D) w)
      have hq : inner ℂ q q = 0 :=
        (V.inner_orthogonalProjectionOnto_eq_of_mem_left q ((A + D) w)).trans (hz q)
      exact inner_self_eq_zero.mp hq
  have hproj_y : P (T y) = Tn y := by
    simp only [T, Tn, sub_apply, one_apply_eq_self, map_sub, ContinuousLinearMap.comp_apply,
      hfixed y hym]
  have herror : Tn (u - y) = u - P u := by
    rw [map_sub, hy]
    simp only [T, Tn, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub]
    abel
  refine ⟨⟨y, hym⟩, ⟨(htest (u - y)).mp ?_, ?_⟩, ?_⟩
  · rw [map_sub T, map_sub P, hproj_y, hy, sub_self]
  · have h := hbound (u - y)
    rw [herror] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_projection_le_bestApproximationError V P (hfixed) (hnorm) u)
      hC
  · rintro ⟨v, hv⟩ ⟨hvtest, _⟩
    apply Subtype.ext
    apply hbij.injective
    have h := (htest (u - v)).mpr hvtest
    rw [map_sub T, map_sub P, sub_eq_zero] at h
    have hvproj : P (T v) = Tn v := by
      simp only [T, Tn, sub_apply, one_apply_eq_self, map_sub, ContinuousLinearMap.comp_apply,
        hfixed v hv]
    rw [← hvproj, hy, ← h]

/-- **Gap 21.15.** A compact perturbation of a coercive form gives eventually
well-posed Galerkin equations and a uniform quasi-optimal error bound. -/
theorem eventually_galerkin_wellPosed_compactPerturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D : H →L[ℂ] H) (hD : IsCompactOperator D)
    {α : ℝ} (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ ‖inner ℂ v (A v)‖)
    (hinj : Function.Injective (A + D))
    (V : ℕ → Submodule ℂ H) (hV : ∀ n, FiniteDimensional ℂ (V n))
    (hdense : ∀ u, Tendsto (fun n ↦ bestApproximationError (V n : Set H) u) atTop (𝓝 0)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u : H,
      ∃! uh : V n, (∀ v : V n, inner ℂ v.val ((A + D) (u - uh.val)) = 0) ∧
        ‖u - uh.val‖ ≤ C * bestApproximationError (V n : Set H) u := by
  obtain ⟨K, hK, hAT, hunitT⟩ :=
    exists_secondKind_factor_of_compact_perturbation A D hD hα hA hinj
  let T : H →L[ℂ] H := 1 - K
  obtain ⟨t, ht⟩ := hunitT
  let E := ContinuousLinearEquiv.unitsEquiv ℂ H t
  have hE : (E : H →L[ℂ] H) = T := ht
  let _ (n : ℕ) : FiniteDimensional ℂ (V n) := hV n
  choose P hmem hfixed hzero hnorm using fun n ↦ exists_coercive_galerkinProjection A (V n) hα hA
  let M : ℝ≥0 := ⟨‖A‖ / α, div_nonneg (norm_nonneg _) hα.le⟩
  have hPstrong (x : H) : Tendsto (fun n ↦ P n x) atTop (𝓝 ((1 : H →L[ℂ] H) x)) := by
    rw [one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ (1 + (M : ℝ)) * bestApproximationError (V n : Set H) x)
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact norm_sub_projection_le_bestApproximationError (V n) (P n) (hfixed n) (hnorm n) x
    · simpa only [mul_zero] using (hdense x).const_mul ((1 : ℝ) + M)
  -- Compactness upgrades convergence of the Galerkin projections composed with K.
  have hcomp := tendsto_comp_of_tendsto_apply_of_norm_le K hK (M := M) hnorm hPstrong
  let Tn (n : ℕ) := 1 - (P n).comp K
  have hTn : Tendsto Tn atTop (𝓝 T) := by
    have he : (1 : H →L[ℂ] H).comp K = K := one_mul K
    simpa only [Tn, T, he] using tendsto_const_nhds.sub hcomp
  let C := ‖(E.symm : H →L[ℂ] H)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hEn : ‖(E.symm : H →L[ℂ] H)‖ ≤ C := by dsimp only [C]; linarith
  have hsmall : ∀ᶠ n in atTop, C * ‖Tn n - (E : H →L[ℂ] H)‖ ≤ 1 / 2 := by
    have hc := (tendsto_iff_norm_sub_tendsto_zero.mp hTn).const_mul C
    rw [mul_zero] at hc
    rw [hE]
    exact hc.eventually_le_const (by norm_num)
  refine ⟨(C / (1 - 1 / 2)) * (1 + M), by positivity, ?_⟩
  filter_upwards [hsmall] with n hn
  obtain ⟨hbij, hbound⟩ := bijective_and_norm_le_of_inverse_perturbation E (Tn n)
    hEn (q := 1 / 2) (by norm_num) hn
  exact existsUnique_galerkin_of_bijective_projection A D K (P n) (V n)
    (hmem n) (hfixed n) (hzero n) (by positivity) (hnorm n) hAT hbij hbound

end NASC
