module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import NASC.DiscreteFourier
import NASC.Quadrature
import NASC.Support.Analysis

/-!
# Polynomial and rational approximation

Haar spaces, alternation, interpolation estimates, Faber's divergence theorem, Jackson's
bound, Bernstein ellipses and Chebyshev coefficients, Chebyshev barycentric interpolation,
best rational approximation, and Padé approximation (de Montessus and Stieltjes series). See
section 10 of the gap catalogue.

The Chebyshev coefficient estimate pulls the Bernstein ellipse back to a strip and applies
TauCeti's strip decay theorem through the NASC Fourier bound.

## Main definitions

* `NASC.IsHaarSpace V n`: interpolation of arbitrary data at `n` distinct points by a unique
  element of `V`.
* `NASC.intervalError a b f`: the supremum of `|f|` over `[a, b]`.
* `NASC.bernsteinEllipse ρ`, `NASC.chebyshevNodes n`, `NASC.IsRationalPairOn`,
  `NASC.IsPadePair`.

## Main results

* `NASC.isHaarSpace_iff_forall_eq_zero`: unisolvence is equivalent to the zero-count property.
* `NASC.forall_intervalError_le_iff_exists_alternation`: Chebyshev's alternation theorem.
* `NASC.exists_lagrange_remainder`: the Lagrange interpolation remainder.
* `NASC.exists_not_tendsto_uniform_lagrange`: Faber's theorem.
* `NASC.exists_polynomial_uniform_error_le_jackson`: Jackson's theorem.
* `NASC.exists_analyticOnNhd_of_geometric_polyApprox`,
  `NASC.norm_chebyshevCoeff_le_of_analyticOnEllipse`: Bernstein's theorem in both directions.
* `NASC.eval_lagrange_chebyshevNodes_eq_barycentric`: the Chebyshev barycentric formula.
* `NASC.exists_best_rational_uniform`: existence and uniqueness of best rational approximation.
* `NASC.exists_padePair_and_eq_cross`, `NASC.exists_pade_row_tendstoUniformlyOn`,
  `NASC.exists_padePair_of_stieltjes`: Padé pairs, de Montessus, Stieltjes series.

The Haar-space proof uses Mathlib's finite-dimensional injectivity-surjectivity
criterion for evaluation. The interpolation remainder uses Mathlib's nodal
polynomial and the generalized Rolle theorem `NASC.exists_iteratedDeriv_eq_zero_of_strictMono`.
The Stieltjes Padé denominator is obtained by reversing a monic polynomial orthogonal
for the measure with density `x ^ (m + 1 - n)`, using `NASC.existsUnique_monicOrthogonal`.
The barycentric formula uses Mathlib's Lagrange weights and derivative identities
for the Chebyshev polynomials.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial MeasureTheory
open scoped Interval Topology

/-- A space `V` of continuous functions is unisolvent at every `n` distinct points: arbitrary
data at `n` distinct points are interpolated by exactly one element of `V`. The definition does
not tie `n` to the dimension of `V`. -/
def IsHaarSpace {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ)) (n : ℕ) : Prop :=
  ∀ (x : Fin n → K) (y : Fin n → ℝ), Function.Injective x →
    ∃! v : V, ∀ i, v.val (x i) = y i

/-- The defining property of `IsHaarSpace`. -/
theorem isHaarSpace_iff {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ)) (n : ℕ) :
    IsHaarSpace V n ↔ ∀ (x : Fin n → K) (y : Fin n → ℝ), Function.Injective x →
      ∃! v : V, ∀ i, v.val (x i) = y i := by
  unfold IsHaarSpace
  exact Iff.rfl

/-- **Gap 10.2.** On a finite-dimensional space, unisolvence of interpolation is
equivalent to the zero-count property. -/
theorem isHaarSpace_iff_forall_eq_zero {K : Type*} [TopologicalSpace K]
    (V : Submodule ℝ C(K, ℝ)) (n : ℕ) (hdim : Module.finrank ℝ V = n)
    [FiniteDimensional ℝ V] :
    IsHaarSpace V n ↔
      ∀ (v : V) (x : Fin n → K), Function.Injective x → (∀ i, v.val (x i) = 0) → v = 0 := by
  constructor
  · intro h v x hx hv
    obtain ⟨w, _, hw⟩ := h x (fun _ ↦ 0) hx
    have hzero : ∀ i, (0 : V).val (x i) = 0 := fun _ ↦ rfl
    exact (hw v hv).trans (hw 0 hzero).symm
  · intro h x y hx
    let E : V →ₗ[ℝ] Fin n → ℝ :=
      { toFun := fun v i ↦ v.val (x i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hE : Function.Injective E := by
      intro u v huv
      apply sub_eq_zero.mp
      apply h (u - v) x hx
      intro i
      exact sub_eq_zero.mpr (congrFun huv i)
    have hn : Module.finrank ℝ V = Module.finrank ℝ (Fin n → ℝ) := by
      rw [hdim, Module.finrank_pi, Fintype.card_fin]
    obtain ⟨v, hv⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hE y
    exact ⟨v, congrFun hv, fun w hw ↦ hE ((funext hw).trans hv.symm)⟩

/-- Supremum of the absolute error over a compact interval on which the function is
continuous. Callers of the uniform approximation results supply this continuity. For an
empty interval, or a function unbounded on the interval, the value is the junk value `0`. -/
def intervalError (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Icc a b)

/-- The defining formula for `intervalError`. -/
theorem intervalError_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalError a b f = sSup ((fun x ↦ |f x|) '' Icc a b) := by
  unfold intervalError
  rfl

/-- **Gap 10.3.** Alternation characterizes the best polynomial, with an explicit
alternating sequence of extremal errors. -/
theorem forall_intervalError_le_iff_exists_alternation {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) {n : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ n) :
    (∀ q : ℝ[X], q.natDegree ≤ n →
      intervalError a b (fun x ↦ f x - p.eval x) ≤ intervalError a b (fun x ↦ f x - q.eval x)) ↔
    ∃ (x : Fin (n + 2) → ℝ) (s : ℝ),
      StrictMono x ∧ (∀ i, x i ∈ Icc a b) ∧ (s = 1 ∨ s = -1) ∧
      ∀ i, f (x i) - p.eval (x i) = s * (-1 : ℝ) ^ i.val *
        intervalError a b (fun t ↦ f t - p.eval t) := by
  sorry

/-- Subtracting the interpolating polynomial and a nodal correction creates
an additional zero at the evaluation point. -/
theorem exists_iteratedDeriv_eq_zero_of_nodal_correction {n : ℕ}
    (nodes : Fin n → ℝ) (hn : Function.Injective nodes) {a b x : ℝ}
    (hx : x ∈ Icc a b) (ha : ∀ i, nodes i ∈ Icc a b) (hnode : ¬ ∃ i, nodes i = x)
    (f : ℝ → ℝ) (hf : ContDiff ℝ n f) (p q : ℝ[X]) (c : ℝ)
    (hp : ∀ i, p.eval (nodes i) = f (nodes i)) (hq : ∀ i, q.eval (nodes i) = 0)
    (hc : f x - p.eval x = c * q.eval x) :
    ∃ t ∈ Icc a b, iteratedDeriv n (fun u ↦ f u - (p + C c * q).eval u) t = 0 := by
  classical
  let s := insert x (Finset.univ.image nodes)
  have hcard : s.card = n + 1 := by
    have hxmem : x ∉ Finset.univ.image nodes := by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hnode
    simp only [s, Finset.card_insert_of_notMem hxmem, Finset.card_image_of_injective _ hn,
      Finset.card_univ, Fintype.card_fin]
  let r := p + C c * q
  let g := fun t ↦ f t - r.eval t
  have hrDiff := contDiff_polynomial_eval n r
  have hroots {t : ℝ} (ht : t ∈ s) : t ∈ Icc a b ∧ g t = 0 := by
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with rfl | ⟨i, rfl⟩
    · refine ⟨hx, ?_⟩
      simp only [g, r, eval_add, eval_mul, eval_C]
      linarith only [hc]
    · refine ⟨ha i, ?_⟩
      simp only [g, r, eval_add, eval_mul, eval_C, hp i, hq i, mul_zero, add_zero, sub_self]
  let z := s.orderEmbOfFin hcard
  exact exists_iteratedDeriv_eq_zero_of_strictMono g (hf.sub hrDiff) z z.strictMono
    (fun i ↦ (hroots (s.orderEmbOfFin_mem hcard i)).1)
    (fun i ↦ (hroots (s.orderEmbOfFin_mem hcard i)).2)

/-- **Gap 10.5.** Lagrange interpolation has the classical derivative remainder at
distinct real nodes. Any compact interval containing the nodes and evaluation point suffices. -/
theorem exists_lagrange_remainder {n : ℕ} (nodes : Fin n → ℝ) (hn : Function.Injective nodes)
    {a b x : ℝ} (hx : x ∈ Icc a b) (ha : ∀ i, nodes i ∈ Icc a b)
    (f : ℝ → ℝ) (hf : ContDiff ℝ n f) :
    ∃ z ∈ Icc a b,
      f x - (Lagrange.interpolate Finset.univ nodes (f ∘ nodes)).eval x =
        iteratedDeriv n f z / n.factorial * ∏ i, (x - nodes i) := by
  classical
  let p := Lagrange.interpolate Finset.univ nodes (f ∘ nodes)
  have hp : p.degree < n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (f ∘ nodes) hn.injOn
  have hnodal (i : Fin n) : p.eval (nodes i) = f (nodes i) :=
    Lagrange.eval_interpolate_at_node _ hn.injOn (Finset.mem_univ _)
  by_cases hnode : ∃ i, nodes i = x
  · obtain ⟨i, rfl⟩ := hnode
    refine ⟨nodes i, ha i, ?_⟩
    have hprod : (∏ j, (nodes i - nodes j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hnodal i, sub_self, hprod, mul_zero]
  let q := Lagrange.nodal Finset.univ nodes
  have hqN : q.natDegree = n := by
    simp only [q, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  have hqEval : q.eval x ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun i _ h ↦ hnode ⟨i, h.symm⟩)
  let c := (f x - p.eval x) / q.eval x
  let r := p + C c * q
  have hrD : r.natDegree ≤ n := by
    simpa only [max_self] using natDegree_add_le_of_le (natDegree_le_of_degree_le hp.le)
      ((natDegree_C_mul_le c q).trans hqN.le)
  have hrC : r.coeff n = c := by
    have hqC : q.coeff n = 1 :=
      hqN ▸ (Lagrange.nodal_monic (s := Finset.univ) (v := nodes)).coeff_natDegree
    simp only [r, coeff_add, coeff_C_mul, coeff_eq_zero_of_degree_lt hp, hqC, mul_one, zero_add]
  obtain ⟨t, htab, htz⟩ := exists_iteratedDeriv_eq_zero_of_nodal_correction
    nodes hn hx ha hnode f hf p q c hnodal
    (fun i ↦ Lagrange.eval_nodal_at_node (Finset.mem_univ i)) (div_mul_cancel₀ _ hqEval).symm
  have hrDiff := contDiff_polynomial_eval n r
  have hder : iteratedDeriv n f t = (n.factorial : ℝ) * c := by
    rw [iteratedDeriv_fun_sub hf.contDiffAt hrDiff.contDiffAt,
      iteratedDeriv_polynomial_eval_of_natDegree_le r hrD, hrC] at htz
    exact sub_eq_zero.mp htz
  refine ⟨t, htab, ?_⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hder, mul_comm (n.factorial : ℝ), mul_div_cancel_right₀ _ hfac,
    ← Lagrange.eval_nodal]
  exact (div_mul_cancel₀ _ hqEval).symm

/-- **Gap 10.7.** For any triangular array of distinct nodes there is a continuous
function whose polynomial interpolants fail to converge uniformly. -/
theorem exists_not_tendsto_uniform_lagrange {a b : ℝ} (hab : a < b)
    (nodes : ∀ n, Fin (n + 1) → ℝ) (hinj : ∀ n, Function.Injective (nodes n))
    (hmem : ∀ n i, nodes n i ∈ Icc a b) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      ¬Tendsto (fun n ↦ intervalError a b (fun x ↦
        f x - (Lagrange.interpolate Finset.univ (nodes n) (f ∘ nodes n)).eval x))
          atTop (nhds 0) := by
  sorry

/-- **Gap 10.8.** Jackson's polynomial approximation bound in terms of a Hölder
seminorm of the $k$-th derivative. -/
theorem exists_polynomial_uniform_error_le_jackson {n k : ℕ} (hk : k < n)
    (f : ℝ → ℝ) (hf : ContDiff ℝ k f) {M α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hhold : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k f x - iteratedDeriv k f y| ≤ M * |x - y| ^ α) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |f x - p.eval x| ≤ (1 + Real.pi ^ 2 / 2) ^ (k + 1) * M /
        ((∏ j : Fin k, ((n - j.val : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) ^ α) := by
  sorry

/-- Bernstein ellipse with foci at $-1$ and $1$, parameterized by the sum of semiaxes. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ := {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

/-- Membership in the open Bernstein ellipse. -/
theorem mem_bernsteinEllipse {ρ : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ := by
  unfold bernsteinEllipse
  exact Iff.rfl

/-- The sum of distances to the two foci of a complex cosine is twice the
hyperbolic cosine of its imaginary argument. -/
theorem complex_cos_focal_distance (z : ℂ) :
    ‖Complex.cos z - 1‖ + ‖Complex.cos z + 1‖ = 2 * Real.cosh z.im := by
  let w := Complex.exp (z * Complex.I)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hc : Complex.cos z = (w + w⁻¹) / 2 := by
    rw [Complex.cos, neg_mul, Complex.exp_neg]
  have hsub : Complex.cos z - 1 = (w - 1) ^ 2 / (2 * w) := by
    rw [hc]
    field_simp [hw]
    ring
  have hadd : Complex.cos z + 1 = (w + 1) ^ 2 / (2 * w) := by
    rw [hc]
    field_simp [hw]
    ring
  have hn : ‖w‖ = Real.exp (-z.im) := by
    simp only [w, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_sub]
  calc
    _ = (‖w + 1‖ ^ 2 + ‖w - 1‖ ^ 2) / (2 * ‖w‖) := by
      rw [hadd, hsub, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat,
        ← add_div, add_comm (‖w - 1‖ ^ 2)]
    _ = ‖w‖ + ‖w‖⁻¹ := by
      rw [parallelogram_law_with_norm ℂ, norm_one, one_pow]
      field_simp
    _ = _ := by rw [hn, Real.cosh_eq, Real.exp_neg, inv_inv]; ring

/-- An open horizontal strip of half-width `log ρ` maps into the Bernstein ellipse under cosine. -/
theorem complex_cos_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : |z.im| < Real.log ρ) : Complex.cos z ∈ bernsteinEllipse ρ := by
  rw [mem_bernsteinEllipse, complex_cos_focal_distance]
  have hlog := Real.log_pos hρ
  calc
    _ < 2 * Real.cosh (Real.log ρ) := mul_lt_mul_of_pos_left
      (Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos hlog])) (by norm_num)
    _ = _ := by rw [Real.cosh_log (by positivity)]; ring

/-- **Gap 10.9.** Geometrically decaying uniform polynomial errors give an analytic
extension to the open Bernstein ellipse. -/
theorem exists_analyticOnNhd_of_geometric_polyApprox (f : ℝ → ℂ) {ρ M : ℝ}
    (hρ : 1 < ρ) (hM : 0 ≤ M) (p : ℕ → ℂ[X]) (hdeg : ∀ n, (p n).natDegree ≤ n)
    (happrox : ∀ n x, x ∈ Icc (-1 : ℝ) 1 → ‖f x - (p n).eval (x : ℂ)‖ ≤ M / ρ ^ n) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (bernsteinEllipse ρ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, g x = f x := by
  sorry

/-- The Fourier coefficient of the cosine pullback is the normalized cosine
moment over half the period. -/
private theorem fourierCoeffOn_cos_eq_half_period {f : ℂ → ℂ}
    (hf : Continuous (fun t : ℝ ↦ f (Real.cos t))) (k : ℕ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f (Real.cos t)) k =
      (1 / Real.pi : ℝ) •
        ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t) := by
  let T := 2 * Real.pi
  let E (t : ℝ) : ℂ := Complex.exp (-(k : ℂ) * t * Complex.I) * f (Real.cos t)
  have hE : Continuous E := ((Complex.continuous_exp.comp (by fun_prop)).mul hf)
  have hT (t : ℝ) : fourier (-(k : ℤ)) (t : AddCircle T) • f (Real.cos t) = E t := by
    rw [fourier_coe_apply]
    simp only [E, smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    congr 2
    dsimp only [T]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have href (t : ℝ) : E (T - t) + E t =
      (2 : ℝ) • (Real.cos ((k : ℝ) * t) • f (Real.cos t)) := by
    have harg : -(k : ℂ) * ((T - t : ℝ) : ℂ) * Complex.I =
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (k : ℂ) * t * Complex.I := by
      dsimp only [T]
      push_cast
      ring
    have hcos : Real.cos (T - t) = Real.cos t := by
      dsimp only [T]
      rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
    dsimp only [E]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, hcos,
      ← add_mul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_mul,
      Complex.ofReal_natCast, neg_mul]
    simpa only [neg_mul] using
      congrArg (· * f (Complex.cos t)) (Complex.two_cos ((k : ℂ) * t)).symm
  have hEc : Continuous (fun t ↦ E (T - t)) :=
    hE.comp (continuous_const.sub continuous_id)
  have hI : (∫ t in Real.pi..T, E t) = ∫ t in (0 : ℝ)..Real.pi, E (T - t) := by
    have hhalf : T - Real.pi = Real.pi := by dsimp only [T]; ring
    simpa only [hhalf, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (f := E) (a := 0) (b := Real.pi) T).symm
  rw [fourierCoeffOn_eq_integral, sub_zero]
  -- Identify the full-period integrand, then reflect its second half.
  change (1 / T : ℝ) • (∫ t in (0 : ℝ)..T, fourier (-(k : ℤ)) (t : AddCircle T) •
    f (Real.cos t)) = _
  simp_rw [hT]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable 0 Real.pi)
    (hE.intervalIntegrable Real.pi T), hI, add_comm,
    ← intervalIntegral.integral_add (hEc.intervalIntegrable 0 Real.pi)
      (hE.intervalIntegrable 0 Real.pi)]
  simp_rw [href, intervalIntegral.integral_smul, smul_smul]
  congr 1
  dsimp only [T]
  field_simp [Real.pi_ne_zero]

/-- **Gap 10.11.** Chebyshev coefficients decay geometrically for holomorphic
functions bounded on the open Bernstein ellipse. -/
theorem norm_chebyshevCoeff_le_of_analyticOnEllipse (f : ℂ → ℂ) {ρ M : ℝ}
    (hρ : 1 < ρ) (hf : AnalyticOnNhd ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) :
    let c := ((if k = 0 then 1 else 2) / Real.pi : ℝ) •
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t)
    ‖c‖ ≤ (if k = 0 then 1 else 2) * M / ρ ^ k := by
  let a := Real.log ρ
  have ha : 0 < a := Real.log_pos hρ
  let g (z : ℂ) := f (Complex.cos z)
  have hmaps : MapsTo Complex.cos {z : ℂ | |z.im| < a} (bernsteinEllipse ρ) :=
    fun _ hz ↦ complex_cos_mem_bernsteinEllipse hρ hz
  have hg : AnalyticOnNhd ℂ g {z | |z.im| < a} :=
    hf.comp Complex.analyticOnNhd_cos hmaps
  have hper : Function.Periodic (fun t : ℝ ↦ g t) (2 * Real.pi) := by
    intro t
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.cos_add_two_pi]
  have hcont : Continuous (fun t : ℝ ↦ f (Real.cos t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hgt : AnalyticAt ℂ g t := hg _ (by simpa only [mem_ofPred_eq, Complex.ofReal_im, abs_zero])
    simpa only [Function.comp_def, g, ← Complex.ofReal_cos] using hgt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  -- The strip Fourier bound uses the full open-strip width.
  have hb := norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip ha hg
    (fun z hz ↦ hM _ (hmaps hz)) hper (k : ℤ)
  have he : Real.exp (-(a * |((k : ℤ) : ℝ)|)) = (ρ ^ k)⁻¹ := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), mul_comm, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hc : ‖(1 / Real.pi : ℝ) •
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) • f (Real.cos t)‖ ≤ M / ρ ^ k := by
    rw [← fourierCoeffOn_cos_eq_half_period hcont k]
    simpa only [g, ← Complex.ofReal_cos, he, ← div_eq_mul_inv] using hb
  let d : ℝ := if k = 0 then 1 else 2
  have hd : 0 ≤ d := by dsimp only [d]; split_ifs <;> norm_num
  -- Extract the nonnegative normalization factor from the norm.
  change ‖(d / Real.pi : ℝ) • _‖ ≤ d * M / ρ ^ k
  rw [div_eq_mul_one_div, ← smul_smul, norm_smul, Real.norm_of_nonneg hd]
  calc
    _ ≤ d * (M / ρ ^ k) := mul_le_mul_of_nonneg_left hc hd
    _ = _ := by ring

/-- Chebyshev--Lobatto nodes of degree $n$. Interpolation uses positive degree; for `n = 0`
the single node is `Real.cos 0 = 1`, by the junk value of division by zero. -/
def chebyshevNodes (n : ℕ) (j : Fin (n + 1)) : ℝ := Real.cos (j.val * Real.pi / n)

/-- The defining formula for the Chebyshev--Lobatto nodes. -/
theorem chebyshevNodes_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevNodes n j = Real.cos (j.val * Real.pi / n) := by
  unfold chebyshevNodes
  rfl

/-- The parameter interval for the cosine mesh. -/
private theorem chebyshevNodeAngle_mem_Icc {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    (j.val : ℝ) * Real.pi / n ∈ Icc 0 Real.pi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨by positivity, (div_le_iff₀ hn').mpr (by
    rw [mul_comm Real.pi]
    gcongr)⟩

/-- Distinct indices in the Chebyshev–Lobatto mesh give distinct nodes. -/
private theorem injective_chebyshevNodes {n : ℕ} (hn : 0 < n) :
    Function.Injective (chebyshevNodes n) := by
  intro i j hij
  have h := Real.strictAntiOn_cos.injOn (chebyshevNodeAngle_mem_Icc hn i)
    (chebyshevNodeAngle_mem_Icc hn j) hij
  apply Fin.ext
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' := mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hn').mp h)
  exact_mod_cast h'

/-- The Chebyshev polynomial product with the two interval endpoints adjoined as roots. -/
private def chebyshevLobattoPolynomial (n : ℕ) : ℝ[X] :=
  (X ^ 2 - 1) * Chebyshev.U ℝ ((n : ℤ) - 1)

private theorem chebyshevNodes_eq_one_of_val_eq_zero {n : ℕ} {j : Fin (n + 1)}
    (hj : j.val = 0) : chebyshevNodes n j = 1 := by
  simp only [chebyshevNodes, hj, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]

private theorem chebyshevNodes_eq_neg_one_of_val_eq_degree {n : ℕ} (hn : 0 < n)
    {j : Fin (n + 1)} (hj : j.val = n) : chebyshevNodes n j = -1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [chebyshevNodes, hj, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn', Real.cos_pi]

private theorem chebyshevU_eval_chebyshevNodes_eq_zero {n : ℕ} (hn : 0 < n)
    (j : Fin (n + 1)) (hj₀ : j.val ≠ 0) (hj₁ : j.val ≠ n) :
    (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (chebyshevNodes n j) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let θ := (j.val : ℝ) * Real.pi / n
  have hθ₀ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ < Real.pi := by
    apply (div_lt_iff₀ hn').mpr
    have hj : (j.val : ℝ) < n := by exact_mod_cast lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj₁
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right hj Real.pi_pos
  have h := Chebyshev.U_real_cos θ ((n : ℤ) - 1)
  have harg : (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = n := by push_cast; ring
  have hθ : (n : ℝ) * θ = (j.val : ℝ) * Real.pi := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn'.ne'
  rw [harg, hθ, Real.sin_nat_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₁).ne'

/-- The Lobatto product vanishes at each mesh node. -/
private theorem eval_chebyshevLobattoPolynomial (n : ℕ) (hn : 0 < n) (j : Fin (n + 1)) :
    (chebyshevLobattoPolynomial n).eval (chebyshevNodes n j) = 0 := by
  simp only [chebyshevLobattoPolynomial, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  by_cases h₀ : j.val = 0
  · simp only [chebyshevNodes_eq_one_of_val_eq_zero h₀, one_pow, sub_self, zero_mul]
  by_cases h₁ : j.val = n
  · simp only [chebyshevNodes_eq_neg_one_of_val_eq_degree hn h₁, neg_one_sq, sub_self, zero_mul]
  rw [chebyshevU_eval_chebyshevNodes_eq_zero hn j h₀ h₁, mul_zero]

/-- The derivative at a Lobatto node has the usual endpoint factor of two. -/
private theorem eval_derivative_chebyshevLobattoPolynomial {n : ℕ} (hn : 0 < n)
    (j : Fin (n + 1)) :
    (derivative (chebyshevLobattoPolynomial n)).eval (chebyshevNodes n j) =
      n * (-1 : ℝ) ^ j.val * (if j.val = 0 ∨ j.val = n then 2 else 1) := by
  have h := Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) ((n : ℤ) - 1)
  have hi : (n : ℤ) - 1 + 1 = n := by omega
  have hcoef : (((n : ℤ) - 1 : ℤ) : ℝ[X]) + 1 = C (n : ℝ) := by
    push_cast
    simp only [C_eq_natCast]
    ring
  rw [hi, hcoef] at h
  have hD : derivative (chebyshevLobattoPolynomial n) =
      X * Chebyshev.U ℝ ((n : ℤ) - 1) + C (n : ℝ) * Chebyshev.T ℝ n := by
    simp only [chebyshevLobattoPolynomial, derivative_mul, derivative_sub, derivative_X_pow,
      derivative_one, sub_zero, Nat.cast_ofNat, C_ofNat]
    linear_combination -h
  rw [hD, eval_add, eval_mul, eval_mul, eval_X, eval_C]
  have ht : (Chebyshev.T ℝ n).eval (chebyshevNodes n j) = (-1 : ℝ) ^ j.val := by
    rw [chebyshevNodes, Chebyshev.eval_T_real_cos_int_mul_pi_div hn.ne', Int.cast_negOnePow_natCast]
  rw [ht]
  have hindex : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  by_cases h₀ : j.val = 0
  · rw [chebyshevNodes_eq_one_of_val_eq_zero h₀, Chebyshev.U_eval_one,
      ite_eq_left (Or.inl h₀), h₀, pow_zero, mul_one, one_mul]
    push_cast
    ring
  by_cases h₁ : j.val = n
  · rw [chebyshevNodes_eq_neg_one_of_val_eq_degree hn h₁, hindex,
      Chebyshev.U_eval_neg_one, Int.cast_negOnePow_natCast, ite_eq_left (Or.inr h₁), h₁]
    have hN : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    have hp : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := calc
      _ = (-1 : ℝ) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := pow_succ _ _
    rw [Int.cast_natCast, hN, hp]
    ring
  rw [chebyshevU_eval_chebyshevNodes_eq_zero hn j h₀ h₁, mul_zero, zero_add,
    ite_eq_right (not_or.mpr ⟨h₀, h₁⟩), mul_one]

/-- Chebyshev–Lobatto nodal weights agree with the explicit alternating weights up to a
common nonzero factor. -/
private theorem exists_nodalWeight_chebyshevNodes_eq_mul {n : ℕ} (hn : 0 < n) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ j : Fin (n + 1),
      Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j =
        a * ((-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)) := by
  let P := chebyshevLobattoPolynomial n
  let Q := Lagrange.nodal Finset.univ (chebyshevNodes n)
  have hi : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hdeg : P.degree = (n + 1 : ℕ) := by
    dsimp only [P, chebyshevLobattoPolynomial]
    rw [degree_mul, hi, Chebyshev.degree_U_natCast, ← C_1, degree_X_pow_sub_C two_pos]
    norm_cast
    omega
  have hP : P ≠ 0 := degree_ne_bot.mp (hdeg ▸ WithBot.coe_ne_bot)
  let d := P.leadingCoeff
  have hd : d ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hQdeg : Q.degree = (n + 1 : ℕ) := by
    simp only [Q, Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
  have hscaled : P = C d * Q := by
    apply eq_of_degree_le_of_eval_index_eq (v := chebyshevNodes n) Finset.univ
      (injective_chebyshevNodes hn).injOn
    · rw [hdeg, Finset.card_univ, Fintype.card_fin]
    · rw [degree_C_mul hd, hdeg, hQdeg]
    · rw [leadingCoeff_mul_monic (show Q.Monic from Lagrange.nodal_monic), leadingCoeff_C]
    · intro j hj
      rw [eval_mul, eval_C, Lagrange.eval_nodal_at_node hj, mul_zero]
      exact eval_chebyshevLobattoPolynomial n hn j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨d / n, div_ne_zero hd hn', fun j ↦ ?_⟩
  let e : ℝ := if j.val = 0 ∨ j.val = n then 2 else 1
  have he : e ≠ 0 := by dsimp only [e]; split_ifs <;> norm_num
  have hv : (derivative P).eval (chebyshevNodes n j) = n * (-1 : ℝ) ^ j.val * e :=
    eval_derivative_chebyshevLobattoPolynomial hn j
  have hder : d * (derivative Q).eval (chebyshevNodes n j) = n * (-1 : ℝ) ^ j.val * e := by
    simpa only [hscaled, derivative_C_mul, eval_mul, eval_C] using hv
  have hsign : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hden : (derivative Q).eval (chebyshevNodes n j) ≠ 0 := by
    rw [← mul_ne_zero_iff_left hd, hder]
    exact mul_ne_zero (mul_ne_zero hn' (pow_ne_zero _ (by norm_num))) he
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]
  change ((derivative Q).eval (chebyshevNodes n j))⁻¹ = d / n * ((-1 : ℝ) ^ j.val / e)
  field_simp
  linear_combination -((-1 : ℝ) ^ j.val) * hder - (n : ℝ) * e * hsign

/-- **Synopsis 10.12.** Explicit Chebyshev barycentric weights evaluate the interpolant
away from the nodes. -/
theorem eval_lagrange_chebyshevNodes_eq_barycentric {n : ℕ} (hn : 0 < n)
    (y : Fin (n + 1) → ℝ) (x : ℝ) (hx : ∀ j, x ≠ chebyshevNodes n j) :
    let w := fun j : Fin (n + 1) ↦
      (-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)
    (Lagrange.interpolate Finset.univ (chebyshevNodes n) y).eval x =
      (∑ j, w j * y j / (x - chebyshevNodes n j)) /
        ∑ j, w j / (x - chebyshevNodes n j) := by
  dsimp only
  let w (j : Fin (n + 1)) :=
    (-1 : ℝ) ^ j.val / (if j.val = 0 ∨ j.val = n then 2 else 1)
  obtain ⟨a, ha, hw⟩ := exists_nodalWeight_chebyshevNodes_eq_mul hn
  rw [Lagrange.eval_interpolate_not_at_node' y (injective_chebyshevNodes hn).injOn (fun i _ ↦ hx i)]
  have hnum :
      (∑ j, Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j *
        (x - chebyshevNodes n j)⁻¹ * y j) =
        a * ∑ j, w j * y j / (x - chebyshevNodes n j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw j]
    simp only [w, div_eq_mul_inv]
    ring
  have hden :
      (∑ j, Lagrange.nodalWeight Finset.univ (chebyshevNodes n) j *
        (x - chebyshevNodes n j)⁻¹) =
        a * ∑ j, w j / (x - chebyshevNodes n j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [hw j, w, div_eq_mul_inv, mul_assoc]
  rw [hnum, hden, mul_div_mul_left _ _ ha]


/-- On an interval a rational pair is admissible when it meets the degree bounds
and has no denominator zero. Uncancelled poles are therefore excluded. -/
def IsRationalPairOn (s : Set ℝ) (m n : ℕ) (p q : ℝ[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ ∀ x ∈ s, q.eval x ≠ 0

/-- The defining property of `IsRationalPairOn`. -/
theorem isRationalPairOn_iff {s : Set ℝ} {m n : ℕ} {p q : ℝ[X]} :
    IsRationalPairOn s m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ ∀ x ∈ s, q.eval x ≠ 0 := by
  unfold IsRationalPairOn
  exact Iff.rfl

/-- **Gap 10.13.** A best real rational approximant exists and its values are unique.
Polynomial representatives need not be unique. -/
theorem exists_best_rational_uniform {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (m n : ℕ) :
    ∃ p q : ℝ[X], IsRationalPairOn (Icc a b) m n p q ∧
      ∀ P Q : ℝ[X], IsRationalPairOn (Icc a b) m n P Q →
        let e := intervalError a b (fun x ↦ f x - p.eval x / q.eval x)
        let E := intervalError a b (fun x ↦ f x - P.eval x / Q.eval x)
        e ≤ E ∧ (E = e → ∀ x ∈ Icc a b, P.eval x / Q.eval x = p.eval x / q.eval x) := by
  sorry

/-- Degree and coefficient conditions for a formal Padé pair. Coefficients of the
product are written as finite convolution to include singular entries in the table. -/
def IsPadePair {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) (p q : K[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
    ∀ k ≤ m + n, p.coeff k = ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j)

/-- The defining property of `IsPadePair`. -/
theorem isPadePair_iff {K : Type*} [Field K] {c : ℕ → K} {m n : ℕ} {p q : K[X]} :
    IsPadePair c m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      ∀ k ≤ m + n, p.coeff k = ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j) := by
  unfold IsPadePair
  exact Iff.rfl

/-- A Padé pair specifies the truncation of the product with the formal series. -/
private theorem IsPadePair.trunc_eq {K : Type*} [Field K] {c : ℕ → K} {m n : ℕ}
    {p q : K[X]} (h : IsPadePair c m n p q) :
    PowerSeries.trunc (m + n + 1) ((q : PowerSeries K) * PowerSeries.mk c) = p := by
  ext k
  rw [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [h.2.2.2 k (by omega), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)).symm

/-- The homogeneous equations on the high coefficients of a Padé product
have a nonzero solution because there is one more denominator coefficient than equation. -/
private theorem exists_pade_denominator {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) :
    ∃ q : K[X], q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ k, m < k → k ≤ m + n →
      PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) = 0 := by
  let f : degreeLT K (n + 1) →ₗ[K] Fin n → K :=
    LinearMap.pi fun i ↦
      { toFun q := PowerSeries.coeff (m + 1 + i.val) ((q.val : PowerSeries K) * PowerSeries.mk c)
        map_add' q r := by simp [add_mul]
        map_smul' a q := by simp }
  have hker : LinearMap.ker f ≠ ⊥ := by
    rw [ne_eq, LinearMap.ker_eq_bot]
    intro hinj
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(Polynomial.degreeLTEquiv K (n + 1)).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hd
    omega
  obtain ⟨⟨q, hq⟩, hf, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hq' : q ≠ 0 := fun h ↦ hne (Subtype.ext h)
  refine ⟨q, ?_, hq', fun k hk hkn ↦ ?_⟩
  · rwa [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hq',
      Nat.lt_succ_iff] at hq
  · let i : Fin n := ⟨k - (m + 1), by omega⟩
    have hi : m + 1 + i.val = k := by dsimp only [i]; omega
    have hfi := congrFun (LinearMap.mem_ker.mp hf) i
    simpa only [f, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hi] using hfi

/-- Truncating a Padé denominator times the formal series gives a Padé numerator. -/
private theorem isPadePair_trunc {K : Type*} [Field K] (c : ℕ → K) {m n : ℕ}
    {q : K[X]} (hqdeg : q.natDegree ≤ n) (hq : q ≠ 0)
    (hhigh : ∀ k, m < k → k ≤ m + n →
      PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) = 0) :
    IsPadePair c m n (PowerSeries.trunc (m + 1) ((q : PowerSeries K) * PowerSeries.mk c)) q := by
  refine ⟨Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _), hqdeg, hq, fun k hk ↦ ?_⟩
  have hc : PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) =
      ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_trunc, ← hc]
  split_ifs with h
  · rfl
  · exact (hhigh k (by omega) hk).symm

/-- **Gap 10.14.** Formal Padé pairs exist, and their rational functions agree by
cross-multiplication. -/
theorem exists_padePair_and_eq_cross {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) :
    ∃ p q : K[X], IsPadePair c m n p q ∧
      ∀ P Q : K[X], IsPadePair c m n P Q → p * Q = P * q := by
  obtain ⟨q, hqdeg, hq, hhigh⟩ := exists_pade_denominator c m n
  let S := PowerSeries.mk c
  let T := PowerSeries.trunc (m + n + 1) (R := K)
  let p := PowerSeries.trunc (m + 1) ((q : PowerSeries K) * S)
  have hp : IsPadePair c m n p q := isPadePair_trunc c hqdeg hq hhigh
  refine ⟨p, q, hp, fun P Q hP ↦ ?_⟩
  have hL : T (↑(p * Q) : PowerSeries K) = p * Q :=
    PowerSeries.trunc_coe_eq_self
      ((natDegree_mul_le.trans (add_le_add hp.1 hP.2.1)).trans_lt (Nat.lt_succ_self _))
  have hR : T (↑(P * q) : PowerSeries K) = P * q :=
    PowerSeries.trunc_coe_eq_self
      ((natDegree_mul_le.trans (add_le_add hP.1 hp.2.1)).trans_lt (Nat.lt_succ_self _))
  calc
    p * Q = T ((p : PowerSeries K) * (Q : PowerSeries K)) := by
      simpa only [Polynomial.coe_mul] using hL.symm
    _ = T (((q : PowerSeries K) * S) * (Q : PowerSeries K)) := by
      rw [← hp.trunc_eq]
      exact PowerSeries.trunc_trunc_mul _ _
    _ = T (((Q : PowerSeries K) * S) * (q : PowerSeries K)) := by
      rw [mul_right_comm (q : PowerSeries K), mul_comm (q : PowerSeries K) (Q : PowerSeries K),
        mul_right_comm (Q : PowerSeries K)]
    _ = T ((P : PowerSeries K) * (q : PowerSeries K)) := by
      rw [← hP.trunc_eq]
      exact (PowerSeries.trunc_trunc_mul _ _).symm
    _ = P * q := by simpa only [Polynomial.coe_mul] using hR

/-- **Gap 10.15.** De Montessus convergence of the fixed-denominator-degree row.
The polynomial of actual poles is given explicitly and has no cancellation. -/
theorem exists_pade_row_tendstoUniformlyOn {f H : ℂ → ℂ} (Q : ℂ[X])
    {r : ℝ} (hr : 0 < r) (hQ : Q.eval 0 ≠ 0)
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < r ∧ H z ≠ 0)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 r))
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) r, Q.eval z ≠ 0 → f z = H z / Q.eval z) :
    ∃ P D : ℕ → ℂ[X],
      (∀ᶠ m in atTop, IsPadePair (fun k ↦ iteratedDeriv k f 0 / k.factorial) m Q.natDegree
          (P m) (D m) ∧ (D m).eval 0 = 1) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.closedBall 0 r → (∀ z ∈ K, Q.eval z ≠ 0) →
        TendstoUniformlyOn (fun m z ↦ (P m).eval z / (D m).eval z) f atTop K := by
  sorry

/-- Weighting a positive moment measure by a power preserves infinite moment support. -/
private theorem hasInfiniteMomentSupport_withDensity_pow {μ : Measure ℝ}
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : HasInfiniteMomentSupport μ) (d : ℕ) :
    HasInfiniteMomentSupport (μ.withDensity fun x : ℝ ↦ ENNReal.ofReal (x ^ d)) := by
  classical
  have hd : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ d)) := by fun_prop
  obtain ⟨hmom, hinf⟩ := (hasInfiniteMomentSupport_iff μ).mp hμ
  rw [hasInfiniteMomentSupport_iff]
  refine ⟨fun k ↦ ?_, fun s hs ↦ ?_⟩
  · apply (integrable_withDensity_iff_integrable_smul' hd (ae_of_all _ fun _ ↦
      ENNReal.ofReal_lt_top)).2
    apply (hmom (d + k)).congr
    filter_upwards [hnonneg] with x hx
    rw [ENNReal.toReal_ofReal (pow_nonneg hx _), smul_eq_mul, pow_add]
  · apply hinf (insert 0 s)
    filter_upwards [(ae_withDensity_iff hd).1 hs, hnonneg] with x hxs hx
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · exact Finset.mem_insert_of_mem (hxs (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos h _)))

/-- Signed reversal of the coefficients of a real polynomial, with a specified length. -/
private def stieltjesDenominator (u : ℝ[X]) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j ((-1 : ℂ) ^ j * (u.coeff (n - j) : ℂ))

private theorem coeff_stieltjesDenominator (u : ℝ[X]) (n j : ℕ) :
    (stieltjesDenominator u n).coeff j =
      if j ≤ n then (-1 : ℂ) ^ j * (u.coeff (n - j) : ℂ) else 0 := by
  simp only [stieltjesDenominator, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- The high coefficients of the Padé equations are integrals of the reversed
orthogonal polynomial against shifted monomials. -/
private theorem stieltjes_convolution_eq_integral {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {n k : ℕ} (hnk : n ≤ k) {u : ℝ[X]} (hu : u.natDegree = n) :
    ∑ j ∈ Finset.range (k + 1), (stieltjesDenominator u n).coeff j *
        ((-1 : ℂ) ^ (k - j) * (∫ x, x ^ (k - j) ∂μ : ℝ)) =
      (-1 : ℂ) ^ k * (∫ x, x ^ (k - n) * u.eval x ∂μ : ℝ) := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk))
    (fun j _ hj ↦ by
      rw [coeff_stieltjesDenominator, ite_eq_right (by simpa using hj), zero_mul])]
  calc
    _ = (-1 : ℂ) ^ k *
        ((∑ j ∈ Finset.range (n + 1), u.coeff (n - j) * (∫ x, x ^ (k - j) ∂μ)) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_stieltjesDenominator, ite_eq_left hjn, ← Nat.add_sub_of_le (hjn.trans hnk), pow_add]
      rw [Nat.add_sub_of_le (hjn.trans hnk)]
      ring
    _ = _ := by
      congr 2
      rw [← Finset.sum_range_reflect (fun j ↦ u.coeff (n - j) * ∫ x, x ^ (k - j) ∂μ)]
      simp only [Nat.add_sub_cancel]
      have he (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
          n - (n - j) = j ∧ k - (n - j) = k - n + j := by
        have := Finset.mem_range.mp hj
        omega
      have hsum : ∑ j ∈ Finset.range (n + 1), u.coeff (n - (n - j)) *
          (∫ x, x ^ (k - (n - j)) ∂μ) =
          ∑ j ∈ Finset.range (n + 1), ∫ x, u.coeff j * x ^ (k - n + j) ∂μ := by
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [(he j hj).1, (he j hj).2, integral_const_mul]
      rw [hsum, ← integral_finsetSum _ (fun j _ ↦ (hmom _).const_mul _)]
      congr 1 with x
      rw [eval_eq_sum_range, hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring

/-- **Gap 10.16.** A Stieltjes series with a nonnegative measure of infinite support
has normalized Padé approximants in the stated half of the table. Finiteness of `μ` is the
case `k = 0` of the moment hypothesis. -/
theorem exists_padePair_of_stieltjes {μ : Measure ℝ}
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x)
    (hinf : ∀ s : Finset ℝ, ¬(∀ᵐ x ∂μ, x ∈ s))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (m n : ℕ) (hmn : n ≤ m + 1) :
    ∃ p q : ℂ[X], IsPadePair (fun k ↦ (-1 : ℂ) ^ k * (∫ x, x ^ k ∂μ : ℝ)) m n p q ∧
      q.eval 0 = 1 := by
  -- The shift makes the first high coefficient correspond to the constant test polynomial.
  let d := m + 1 - n
  let ρ (x : ℝ) := ENNReal.ofReal (x ^ d)
  let ν := μ.withDensity ρ
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hν : HasInfiniteMomentSupport ν :=
    hasInfiniteMomentSupport_withDensity_pow hnonneg
      ((hasInfiniteMomentSupport_iff μ).mpr ⟨hmom, hinf⟩) d
  obtain ⟨u, hu, -⟩ := existsUnique_monicOrthogonal ν hν
  have hudeg := ((isMonicOrthogonalSeq_iff ν u).mp hu).1
  let q := stieltjesDenominator (u n) n
  have hq0 : q.eval 0 = 1 := by
    have hc : (u n).coeff n = 1 := by
      simpa only [(hudeg n).2] using (hudeg n).1.coeff_natDegree
    dsimp only [q]
    rw [← coeff_zero_eq_eval_zero, coeff_stieltjesDenominator, ite_eq_left (Nat.zero_le _),
      pow_zero, one_mul, Nat.sub_zero, hc]
    exact Complex.ofReal_one
  have hqdeg : q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [q, coeff_stieltjesDenominator, ite_eq_right hj.not_ge]
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hq0
  let c (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (∫ x, x ^ k ∂μ : ℝ)
  have hhigh (k : ℕ) (hk : m < k) (hkn : k ≤ m + n) :
      PowerSeries.coeff k ((q : PowerSeries ℂ) * PowerSeries.mk c) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, c, q]
    rw [stieltjes_convolution_eq_integral hmom (by omega) (hudeg n).2]
    have hdeg : (X ^ (k - (m + 1)) : ℝ[X]).degree < n := by
      rw [degree_X_pow, Nat.cast_lt]
      omega
    have hz := hu.polynomialMomentPair_eq_zero hν hdeg
    dsimp only [ν] at hz
    rw [polynomialMomentPair_def, integral_withDensity_eq_integral_toReal_smul hρ
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hz
    have hi : (∫ x, x ^ (k - n) * (u n).eval x ∂μ) = 0 := calc
      _ = ∫ x, (ρ x).toReal • (X ^ (k - (m + 1)) : ℝ[X]).eval x * (u n).eval x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hnonneg] with x hx
        dsimp only [ρ]
        rw [ENNReal.toReal_ofReal (pow_nonneg hx _), smul_eq_mul, eval_pow, eval_X,
          ← pow_add, show d + (k - (m + 1)) = k - n by dsimp only [d]; omega]
      _ = 0 := by simpa only [smul_eq_mul, mul_assoc] using hz
    simp [hi]
  exact ⟨_, q, isPadePair_trunc c hqdeg hq hhigh, hq0⟩

end NASC
