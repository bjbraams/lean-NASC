module

public import NASC.Approximation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import NASC.Support.Analysis
import TauCeti.RingTheory.MvPolynomial.PoincareLemma

/-!
# Sobolev estimates and finite element spaces

Fractional boundary traces, convex-domain regularity, polynomial approximation, and
interpolation and divergence properties of finite elements. The Sobolev spaces, weak
Dirichlet problem and bounded boundary trace use TauCeti's corresponding APIs
(`TauCeti.W1p`, `TauCeti.Wkp`, `TauCeti.PDE.IsWeakSolutionDirichlet` and
`TauCeti.W1p.frontierTrace`).

## Notation

Domains with a Lipschitz boundary live in `WithLp 2 (ℝ × E)`, the Euclidean product of a
vertical axis and a finite-dimensional inner-product space `E`, as in TauCeti's trace theory.

The polynomial exactness proof uses TauCeti's polynomial Poincaré lemma and homogeneous
component identities. The scaled interpolation estimate uses Mathlib’s Lagrange
unisolvence and affine derivative chain rule.

## Main definitions

* `NASC.frontierMeasure`: surface measure on the frontier of such a domain.
* `NASC.fractionalBoundaryEnergy`: the squared Slobodeckij seminorm of order one-half.

## Main results

* `NASC.range_frontierTrace_eq_setOf_fractionalBoundaryEnergy_lt_top` and
  `NASC.exists_frontierTrace_fractionalBound`: the trace space is `H^{1/2}` of the boundary.
* `NASC.exists_Wkp_two_of_convex_weakDirichlet`: `H²` regularity on convex domains.
* `NASC.exists_poly_sobolev_error_le_of_convex`: the Bramble--Hilbert lemma.
* `NASC.exists_scaled_lagrange_derivative_bound`: scaled Lagrange interpolation estimates.
* `NASC.exists_uniform_interval_quasiInterpolator`: a stable quasi-interpolant.
* `NASC.exists_raviartThomas_div_eq`: the divergence of the Raviart--Thomas space.
* `NASC.exists_divergence_test_of_meanZero`: the continuous Stokes inf-sup condition.
* `NASC.exists_gradient_of_curlFree_edgePolynomial`: exactness of the edge element sequence.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set MvPolynomial TopologicalSpace TauCeti
open scoped ENNReal NNReal Matrix Interval Matrix.Norms.L2Operator

/-- A fractional boundary seminorm to the power two, written as a nonnegative integral
so that the membership condition excludes divergent integrals. -/
def fractionalBoundaryEnergy {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (σ : Measure E) (d : ℕ) (g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, ENNReal.ofReal (|g x - g y| ^ 2 / dist x y ^ (d + 1)) ∂σ) ∂σ

/-- The defining formula of `NASC.fractionalBoundaryEnergy`. -/
theorem fractionalBoundaryEnergy_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (σ : Measure E) (d : ℕ) (g : E → ℝ) :
    fractionalBoundaryEnergy σ d g =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (|g x - g y| ^ 2 / dist x y ^ (d + 1)) ∂σ) ∂σ :=
  (rfl)

section Frontier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Surface measure on the frontier of `Ω ⊆ ℝ × E`: the `dim E`-dimensional Euclidean
Hausdorff measure restricted to `frontier Ω`. It is the measure of the trace space of
`TauCeti.W1p.frontierTrace`. Its body is exposed because the codomain of that trace is
stated with the unfolded measure. -/
@[expose] def frontierMeasure (Ω : Set (WithLp 2 (ℝ × E))) : Measure (WithLp 2 (ℝ × E)) :=
  (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω)

/-- The defining formula of `NASC.frontierMeasure`. -/
theorem frontierMeasure_def (Ω : Set (WithLp 2 (ℝ × E))) :
    frontierMeasure Ω =
      (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω) :=
  (rfl)

/-- **Gap 18.6.** The image of the first Sobolev trace is the boundary
Slobodeckij space of order one-half. -/
theorem range_frontierTrace_eq_setOf_fractionalBoundaryEnergy_lt_top
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    range (TauCeti.W1p.frontierTrace (p := 2) (by norm_num) hΩ hb) =
      {g : Lp ℝ 2 (frontierMeasure (Ω : Set (WithLp 2 (ℝ × E)))) |
        fractionalBoundaryEnergy (frontierMeasure (Ω : Set (WithLp 2 (ℝ × E))))
          (Module.finrank ℝ E) g < ⊤} := by
  sorry

/-- **Gap 18.6.** The bounded trace also controls the fractional boundary
seminorm with a constant depending on the Lipschitz domain. -/
theorem exists_frontierTrace_fractionalBound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C ≥ (0 : ℝ), ∀ u : W1p volume Ω 2,
      fractionalBoundaryEnergy (frontierMeasure (Ω : Set (WithLp 2 (ℝ × E))))
        (Module.finrank ℝ E) (TauCeti.W1p.frontierTrace (p := 2) (by norm_num) hΩ hb u) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2) := by
  sorry

end Frontier

/-- **Gap 18.7.** A Lipschitz uniformly elliptic coefficient on a bounded convex
domain gives global second weak derivatives for the homogeneous Dirichlet solution. -/
theorem exists_Wkp_two_of_convex_weakDirichlet {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hcv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hLip : ∃ M, LipschitzOnWith M A Ω)
    (hsym : ∀ x ∈ Ω, (A x).IsHermitian) {α : ℝ} (hα : 0 < α)
    (hell : ∀ x ∈ Ω, ∀ v : Fin d → ℝ, α * (∑ i, v i ^ 2) ≤ dotProduct v (A x *ᵥ v)) :
    ∃ C ≥ (0 : ℝ), ∀ (f : Lp ℝ 2 (μ.restrict Ω)) (u : W1p0 μ Ω 2),
      TauCeti.PDE.IsWeakSolutionDirichlet A 0 0 f u →
      ∃ v : Wkp μ Ω 2 2, Wkp.value 2 v = W1p.value (u : W1p μ Ω 2) ∧ ‖v‖ ≤ C * ‖f‖ := by
  sorry

/-- **Gap 18.9.** The Bramble--Hilbert approximation on a bounded convex
reference domain in the weak Sobolev norm. -/
theorem exists_poly_sobolev_error_le_of_convex {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hcv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C ≥ (0 : ℝ), ∀ u : Wkp μ Ω 2 (k + 1),
      ∃ (P : MvPolynomial (Fin d) ℝ) (p : Wkp μ Ω 2 (k + 1)), P.totalDegree ≤ k ∧
        (Wkp.value (k + 1) p =ᵐ[μ.restrict Ω] fun x ↦ MvPolynomial.eval x.ofLp P) ∧
        ‖u - p‖ ≤ C * ‖Wkp.iteratedGradient k u‖ := by
  sorry

section LagrangeEstimate

open Polynomial
open scoped Polynomial

/-- On fixed interpolation nodes, the iterated derivative of the interpolation
polynomial is bounded by a fixed constant times the largest nodal value. -/
theorem exists_norm_lagrange_iteratedDeriv_le {k : ℕ} (s : Fin (k + 1) → ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (v : Fin (k + 1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i, ‖v i‖ ≤ M) → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv m (Lagrange.interpolate Finset.univ s v).eval t‖ ≤ C * M := by
  classical
  let b (i : Fin (k + 1)) := (derivative^[m]) (Lagrange.basis Finset.univ s i)
  have hB (i : Fin (k + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(b i).eval t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (b i).continuous.norm).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC₀ hC using hB
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC₀ i, fun v M hM hv t ht ↦ ?_⟩
  rw [iteratedDeriv_polynomial_eval, Lagrange.interpolate_apply, iterate_derivative_sum]
  simp_rw [iterate_derivative_C_mul, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  calc
    _ ≤ ∑ i, ‖v i * (b i).eval t‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * M := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, mul_comm (C i)]
      exact mul_le_mul (hv i) (hC i t ht) (norm_nonneg _) hM
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Interpolation on the unit interval loses at most a fixed factor in the
error of any derivative of order at most the regularity index. -/
theorem exists_reference_lagrange_derivative_bound {k r m : ℕ}
    (s : Fin (k + 1) → ℝ) (hinj : Function.Injective s) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ k + 1) (hm : m ≤ r) :
    ∃ C ≥ (0 : ℝ), ∀ (f : ℝ → ℝ), ContDiff ℝ r f → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv r f t‖ ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv m (fun x ↦ f x - (Lagrange.interpolate Finset.univ s (f ∘ s)).eval x) t‖ ≤
          C * M := by
  obtain ⟨A, hA₀, hA⟩ := exists_norm_lagrange_iteratedDeriv_le s m
  refine ⟨1 + A, by positivity, fun f hf M hM hbound t ht ↦ ?_⟩
  obtain ⟨T, hT, hTzero, hjet⟩ := exists_polynomial_jet_at_zero f r
  let g (x : ℝ) := f x - T.eval x
  have hTdiff : ContDiff ℝ r T.eval := contDiff_polynomial_eval _ _
  have hg : ContDiff ℝ r g := hf.sub hTdiff
  have hd (j : ℕ) (hj : j ≤ r) (x : ℝ) :
      iteratedDeriv j g x = iteratedDeriv j f x - iteratedDeriv j T.eval x :=
    iteratedDeriv_sub (hf.of_le (by exact_mod_cast hj)).contDiffAt
      (hTdiff.of_le (by exact_mod_cast hj)).contDiffAt
  have hzero (j : ℕ) (hj : j < r) : iteratedDeriv j g 0 = 0 := by
    rw [hd j hj.le, hjet j hj, sub_self]
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖iteratedDeriv r g x‖ ≤ M := by
    by_cases h : r = 0
    · rw [hd r le_rfl, hTzero h]
      simpa only [h, iteratedDeriv_zero, Polynomial.eval_zero, sub_zero] using hbound x hx
    · have hc : T.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hd r le_rfl, iteratedDeriv_polynomial_eval_of_natDegree_le T (by omega), hc,
        mul_zero, sub_zero]
      exact hbound x hx
  have hsmall := norm_iteratedDeriv_le_of_zero_derivatives_at_zero hg hM hzero hb
  have hdata (i : Fin (k + 1)) : ‖g (s i)‖ ≤ M := hsmall 0 (Nat.zero_le _) (s i) (hs i)
  let Q := Lagrange.interpolate Finset.univ s (g ∘ s)
  have hTdeg : T.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt T.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  have heq := Lagrange.eq_interpolate hinj.injOn hTdeg
  have hQ : Q = Lagrange.interpolate Finset.univ s (f ∘ s) - T := by
    rw [heq]
    exact map_sub (Lagrange.interpolate Finset.univ s) _ _
  have he : (fun x ↦ f x - (Lagrange.interpolate Finset.univ s (f ∘ s)).eval x) =
      fun x ↦ g x - Q.eval x := by
    funext x
    simp only [hQ, g, Polynomial.eval_sub]
    abel
  have hsub : iteratedDeriv m (fun x ↦ g x - Q.eval x) t =
      iteratedDeriv m g t - iteratedDeriv m Q.eval t :=
    iteratedDeriv_sub (hg.of_le (by exact_mod_cast hm)).contDiffAt
      (contDiff_polynomial_eval m Q).contDiffAt
  rw [he, hsub]
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hsmall m hm t ht) (hA _ M hM hdata t ht))

/-- Affine pullback of a Lagrange interpolant gives the interpolant on the reference nodes. -/
theorem lagrange_interpolate_comp_affine {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hinj : Function.Injective s) {a h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ) :
    let x := fun i ↦ a + h * s i
    let F := fun t : ℝ ↦ f (a + h * t)
    let P := Lagrange.interpolate Finset.univ x (f ∘ x)
    let Q := Lagrange.interpolate Finset.univ s (F ∘ s)
    P.comp (Polynomial.C a + Polynomial.C h * Polynomial.X) = Q := by
  dsimp only
  let x := fun i ↦ a + h * s i
  let F := fun t : ℝ ↦ f (a + h * t)
  let P := Lagrange.interpolate Finset.univ x (f ∘ x)
  let Q := Lagrange.interpolate Finset.univ s (F ∘ s)
  let L : ℝ[X] := Polynomial.C a + Polynomial.C h * Polynomial.X
  change P.comp L = Q
  have hx : Function.Injective x := fun i j he ↦ hinj
    (mul_left_cancel₀ hh (add_left_cancel he))
  have hL : L.natDegree ≤ 1 := by
    dsimp only [L]
    refine (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_C, zero_le])
      (natDegree_mul_le.trans ?_))
    simp only [natDegree_C, natDegree_X, zero_add, le_refl]
  have hP : P.natDegree < k + 1 := by
    have hpdeg : P.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := Finset.univ) (f ∘ x) hx.injOn
    by_cases hzero : P = 0
    · simpa only [hzero, natDegree_zero] using Nat.succ_pos k
    · exact (natDegree_lt_iff_degree_lt hzero).mpr hpdeg
  -- Mathlib’s unisolvence applies to the pulled-back polynomial.
  apply Lagrange.eq_interpolate_of_eval_eq (r := F ∘ s) hinj.injOn
  · rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (P.comp L).degree_le_natDegree (Nat.cast_lt.mpr ?_)
    refine natDegree_comp_le.trans_lt ?_
    exact (mul_le_mul' le_rfl hL).trans_lt (by simpa only [mul_one] using hP)
  · intro i _
    simp only [eval_comp, L, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)

/-- **Gap 18.10.** Scaled interpolation of a one-dimensional affine element,
for fixed reference nodes and derivative error measured in the supremum norm. At
`r = m = 0` this is the Lebesgue-constant bound for continuous functions. -/
theorem exists_scaled_lagrange_derivative_bound {k r m : ℕ}
    (s : Fin (k + 1) → ℝ) (hinj : Function.Injective s) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hr' : r ≤ k + 1) (hm : m ≤ r) :
    ∃ C ≥ (0 : ℝ), ∀ (a h : ℝ), 0 < h → ∀ f : ℝ → ℝ, ContDiff ℝ r f →
      let x := fun i ↦ a + h * s i
      let P := Lagrange.interpolate Finset.univ x (f ∘ x)
      ∀ y ∈ Icc a (a + h), |iteratedDeriv m (fun z ↦ f z - P.eval z) y| ≤
        C * h ^ (r - m) * intervalError a (a + h) (iteratedDeriv r f) := by
  obtain ⟨K, hK, hbound⟩ := exists_reference_lagrange_derivative_bound s hinj hs hr' hm
  refine ⟨K, hK, fun a h hh f hf ↦ ?_⟩
  dsimp only
  let F := fun t : ℝ ↦ f (a + h * t)
  let x := fun i ↦ a + h * s i
  let P := Lagrange.interpolate Finset.univ x (f ∘ x)
  let Q := Lagrange.interpolate Finset.univ s (F ∘ s)
  have hQ : P.comp (Polynomial.C a + Polynomial.C h * Polynomial.X) = Q :=
    lagrange_interpolate_comp_affine hinj hh.ne' f
  have hF : ContDiff ℝ r F :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  let M := intervalError a (a + h) (iteratedDeriv r f)
  have hb (z : ℝ) (hz : z ∈ Icc a (a + h)) : ‖iteratedDeriv r f z‖ ≤ M := by
    rw [Real.norm_eq_abs, show M = intervalError a (a + h) (iteratedDeriv r f) from rfl,
      intervalError_def]
    have hcont : Continuous (iteratedDeriv r f) := hf.continuous_iteratedDeriv r le_rfl
    exact le_csSup ((isCompact_Icc.image hcont.abs).bddAbove) ⟨z, hz, rfl⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb a ⟨le_rfl, by linarith⟩)
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDeriv r F t‖ ≤ h ^ r * M := by
    have heq : iteratedDeriv r F t = h ^ r * iteratedDeriv r f (a + h * t) :=
      iteratedDeriv_comp_add_mul hf a h t
    rw [heq, norm_mul, Real.norm_eq_abs (h ^ r), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb _ ⟨by nlinarith only [ht.1, hh],
      by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hh.le]⟩) (by positivity)
  intro y hy
  let t := (y - a) / h
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hh.le,
      (div_le_one hh).mpr (by linarith only [hy.2])⟩
  have hty : a + h * t = y := by dsimp only [t]; field_simp; ring
  let e := fun z ↦ f z - P.eval z
  have he : ContDiff ℝ m e := (hf.of_le (by exact_mod_cast hm)).sub (contDiff_polynomial_eval m P)
  have hE : (fun z ↦ F z - Q.eval z) = fun z ↦ e (a + h * z) := by
    funext z
    simp only [← hQ, e, F, eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hz := hbound F hF _ (mul_nonneg (by positivity) hM) hB t ht
  rw [hE, iteratedDeriv_comp_add_mul he, hty, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hz
  apply le_of_mul_le_mul_left _ (pow_pos hh m)
  calc
    _ ≤ K * (h ^ r * M) := hz
    _ = h ^ m * (K * h ^ (r - m) * M) := by
      have heq : h ^ r = h ^ m * h ^ (r - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
      rw [heq]
      ring

end LagrangeEstimate

/-- **Gap 18.11.** A uniform linear-element quasi-interpolant obtained by dual
cell moments. These moments are defined on weak Sobolev representatives. -/
theorem exists_uniform_interval_quasiInterpolator :
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 0 < n →
      ∃ I : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2,
      ∀ u : W1p volume Ω 2,
        let h := (n : ℝ)⁻¹
        let coeff := fun i : Fin (n + 1) ↦
          if i.val < n then (∫ s in (0 : ℝ)..1, (4 - 6 * s) * W1p.value u ((i.val + s) * h))
          else (∫ s in (0 : ℝ)..1, (6 * s - 2) * W1p.value u ((n - 1 + s) * h))
        (W1p.value (I u) =ᵐ[volume.restrict Ω] fun x ↦
          ∑ i : Fin (n + 1), coeff i * max 0 (1 - |(n : ℝ) * x - i.val|)) ∧
        I (I u) = I u ∧ ‖I u‖ ≤ C * ‖u‖ ∧
        ‖W1p.value (u - I u)‖ ≤ C * h * ‖W1p.gradient u‖ := by
  sorry

/-- **Gap 18.20.** The divergence of the reference Raviart--Thomas polynomial
space `RT_k = (P_k)^d + x · H_k` is the full pressure polynomial space `P_k`. Here `H_k` is
the space of homogeneous polynomials of degree `k`, so the part of `p` of degree below `k`
must come from the divergence of the `(P_k)^d` component. -/
theorem exists_raviartThomas_div_eq {K : Type*} [Field K] [CharZero K] {d k : ℕ} (hd : 0 < d)
    (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ k) :
    ∃ (v : Fin d → MvPolynomial (Fin d) K) (q : MvPolynomial (Fin d) K),
      (∀ i, (v i).totalDegree ≤ k) ∧ MvPolynomial.IsHomogeneous q k ∧
      (∑ i, MvPolynomial.pderiv i (v i + MvPolynomial.X i * q)) = p := by
  classical
  let q (j : ℕ) := ((d : K) + (j : K))⁻¹ • homogeneousComponent j p
  have hq (j : ℕ) : (q j).IsHomogeneous j := by
    rw [← mem_homogeneousSubmodule]
    exact (homogeneousSubmodule (Fin d) K j).smul_mem _ (by
      rw [mem_homogeneousSubmodule]; exact homogeneousComponent_isHomogeneous j p)
  have hdiv (j : ℕ) : (∑ i : Fin d, pderiv i (X i * q j)) = homogeneousComponent j p := by
    calc
      _ = (∑ i : Fin d, (X i * pderiv i (q j) + q j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      _ = j • q j + d • q j := by
        rw [Finset.sum_add_distrib, (hq j).sum_X_mul_pderiv]
        simp
      _ = homogeneousComponent j p := by
        have hj : (d : K) + (j : K) ≠ 0 := by
          exact_mod_cast (by omega : d + j ≠ 0)
        rw [← add_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_add, add_comm (j : K)]
        simp only [q, smul_smul, mul_inv_cancel₀ hj, one_smul]
  let v (i : Fin d) := ∑ j ∈ Finset.range k, X i * q j
  refine ⟨v, q k, ?_, hq k, ?_⟩
  · intro i
    apply totalDegree_finsetSum_le
    intro j hj
    calc
      _ ≤ (X i : MvPolynomial (Fin d) K).totalDegree + (q j).totalDegree :=
        totalDegree_mul _ _
      _ ≤ k := by
        rw [totalDegree_X]
        have hqj := (hq j).totalDegree_le
        have hjk := Finset.mem_range.mp hj
        omega
  have hpart (i : Fin d) : v i + X i * q k = ∑ j ∈ Finset.range (k + 1), X i * q j := by
    rw [Finset.sum_range_succ]
  simp only [hpart, map_sum]
  rw [Finset.sum_comm]
  simp_rw [hdiv]
  -- TauCeti identifies the sum of homogeneous components up to any degree bound.
  exact sum_homogeneousComponent_of_totalDegree_le hp

/-- **Gap 18.21.** Continuous divergence inf-sup for the Stokes problem on a bounded,
connected Lipschitz domain. The velocity is written componentwise in the zero-trace space. -/
theorem exists_divergence_test_of_meanZero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin d)))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ β > (0 : ℝ), ∀ q : Lp ℝ 2 (μ.restrict Ω), (∫ x, q x ∂μ.restrict Ω) = 0 →
      ∃ v : Fin (d + 1) → W1p0 μ Ω 2, ‖v‖ ≤ 1 ∧
        β * ‖q‖ ≤ ∫ x : EuclideanSpace ℝ (Fin (d + 1)), q x *
          (∑ i, (W1p.gradient (v i : W1p μ Ω 2) x).ofLp i) ∂μ.restrict Ω := by
  sorry

/-- **Gap 18.22.** Exactness at the first-kind polynomial edge space.
The higher-order part has zero radial component and the curl-free condition
is equality of crossed weak-coordinate derivatives on polynomials. -/
theorem exists_gradient_of_curlFree_edgePolynomial {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (u w : Fin 3 → MvPolynomial (Fin 3) K)
    (hu : ∀ i, (u i).totalDegree ≤ k) (hw : ∀ i, (w i).totalDegree ≤ k + 1)
    (hr : (∑ i, MvPolynomial.X i * w i) = 0)
    (hcurl : ∀ i j, MvPolynomial.pderiv i (u j + w j) = MvPolynomial.pderiv j (u i + w i)) :
    ∃ p : MvPolynomial (Fin 3) K, p.totalDegree ≤ k + 1 ∧
      ∀ i, MvPolynomial.pderiv i p = u i + w i := by
  let P (i : Fin 3) := u i + w i
  let W (i : Fin 3) := homogeneousComponent (k + 1) (w i)
  have hcomp (i : Fin 3) : homogeneousComponent (k + 1) (P i) = W i := by
    dsimp only [P, W]
    rw [map_add, homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le (hu i)), zero_add]
  have hsymm (i j : Fin 3) : pderiv i (W j) = pderiv j (W i) := by
    rw [← hcomp j, ← hcomp i, ← homogeneousComponent_pderiv, ← homogeneousComponent_pderiv]
    exact congrArg (homogeneousComponent k) (hcurl i j)
  have hradial : ∑ i : Fin 3, X i * W i = 0 := by
    have h := congrArg (homogeneousComponent (k + 2)) hr
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [mul_comm (X i) (w i), (isHomogeneous_X K i).homogeneousComponent_mul_right]
    have hk : 1 ≤ k + 2 := by omega
    rw [ite_eq_left hk, (by omega : k + 2 - 1 = k + 1), mul_comm]
  have htop (j : Fin 3) : W j = 0 := by
    have he := pderiv_sum_X_mul_of_isHomogeneous
      (P := W) (homogeneousComponent_isHomogeneous (k + 1) (w j)) (hsymm j)
    rw [hradial, map_zero, ← Nat.cast_smul_eq_nsmul K] at he
    have hn : ((k + 1 + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : k + 1 + 1 ≠ 0)
    exact (smul_eq_zero.mp he.symm).resolve_left hn
  have hdeg (i : Fin 3) : (P i).totalDegree ≤ k := by
    have hs : (P i).totalDegree ≤ k + 1 :=
      (totalDegree_add _ _).trans (max_le ((hu i).trans (Nat.le_succ _)) (hw i))
    by_contra! h
    have hd : (P i).totalDegree = k + 1 := by omega
    have hp : P i ≠ 0 := by
      intro hp
      simp only [hp, totalDegree_zero] at h
      omega
    exact homogeneousComponent_totalDegree_ne_zero _ hp (hd ▸ (hcomp i).trans (htop i))
  -- Apply the polynomial Poincaré lemma after eliminating the top homogeneous part.
  obtain ⟨p, hp, hpderiv⟩ := exists_pderiv_eq P
    (fun i ↦ (mem_restrictTotalDegree _ _ _).2 (hdeg i)) (fun i j ↦ hcurl j i)
  exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, hpderiv⟩

end NASC
