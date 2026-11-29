module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Calculus and analysis helpers

An inverse perturbation estimate, convergence of operator compositions with a compact map,
and topic-free facts from one-variable calculus:
derivative bound along a segment, Taylor remainders, derivatives along an affine path,
continuity from derivatives within a set, the generalized Rolle theorem, derivatives of polynomial
evaluation, and the injectivity of the complex exponential on a horizontal strip.

## Main results

* `NASC.bijective_and_norm_le_of_inverse_perturbation`: an inverse perturbation estimate
  using Mathlib’s Neumann-series criterion.
* `NASC.tendsto_comp_of_tendsto_apply_of_norm_le`: Mathlib's Ascoli convergence theorem
  upgrades bounded pointwise operator convergence after composition with a compact map.
* `NASC.norm_sub_endpoints_le_half`: `‖f 1 - f 0‖ ≤ C / 2` when `‖f' t‖ ≤ C t` on `[0, 1]`.
* `NASC.HasFDerivAt.hasDerivAt_comp_add_smul`: the derivative of `s ↦ f (x + s • d)`.
* `NASC.iteratedDeriv_comp_add_mul` and `NASC.iteratedDerivWithin_comp_add_mul_Icc`:
  scaling of iterated derivatives under an affine map.
* `NASC.exists_polynomial_jet_at_zero` and `NASC.norm_iteratedDeriv_le_of_zero_derivatives_at_zero`:
  polynomial Taylor jets and a descending derivative bound from the mean-value inequality.
* `NASC.continuousOn_of_forall_hasDerivWithinAt`: differentiability within a set gives
  continuity on it.
* `NASC.exists_deriv_eq_secantSlope`: the mean-value theorem on an ordered or unordered segment.
* `NASC.exists_iteratedDeriv_eq_zero_of_strictMono`: the generalized Rolle theorem.
* `NASC.isBigO_sub_taylorWithinEval_zero`: the order of a Taylor remainder at zero.
* `NASC.iteratedDeriv_polynomial_eval`, `NASC.iteratedDeriv_polynomial_eval_of_natDegree_le`,
  `NASC.contDiff_polynomial_eval`: polynomial evaluation is smooth, with its iterated
  derivatives given by formal differentiation.
* `NASC.exp_injOn_im_mem_Ico`: `Complex.exp` is injective on `-π ≤ im z < π`.
-/

public section

namespace NASC

open Set Polynomial Filter
open scoped NNReal Topology

/-- An operator perturbed by less than the reciprocal of the inverse norm remains bijective.
The quantitative lower bound uses the same bound on the relative perturbation. -/
theorem bijective_and_norm_le_of_inverse_perturbation {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (D : E ≃L[𝕜] F) (A : E →L[𝕜] F) {C q : ℝ}
    (hC : ‖(D.symm : F →L[𝕜] E)‖ ≤ C) (hq : q < 1)
    (hA : C * ‖A - (D : E →L[𝕜] F)‖ ≤ q) :
    Function.Bijective A ∧ ∀ v, ‖v‖ ≤ C / (1 - q) * ‖A v‖ := by
  let T := (D.symm : F →L[𝕜] E).comp ((D : E →L[𝕜] F) - A)
  have hT : ‖T‖ ≤ q := by
    calc
      _ ≤ ‖(D.symm : F →L[𝕜] E)‖ * ‖(D : E →L[𝕜] F) - A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ‖(D : E →L[𝕜] F) - A‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
      _ ≤ q := by rw [norm_sub_rev]; exact hA
  have hTapply (v : E) : (1 - T) v = D.symm (A v) := by
    simp only [T, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub,
      ContinuousLinearEquiv.symm_apply_apply, sub_sub_cancel]
  have hbij : Function.Bijective (1 - T : E →L[𝕜] E) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one (hT.trans_lt hq))
  have heq : D ∘ (1 - T : E →L[𝕜] E) = A := by
    ext v
    rw [Function.comp_apply, hTapply, D.apply_symm_apply]
  refine ⟨heq ▸ D.bijective.comp hbij, fun v ↦ ?_⟩
  have hnorm : ‖v‖ ≤ C * ‖A v‖ + q * ‖v‖ := by
    calc
      ‖v‖ = ‖(1 - T) v + T v‖ := by
        rw [sub_apply, one_apply_eq_self, sub_add_cancel]
      _ ≤ ‖(1 - T) v‖ + ‖T v‖ := norm_add_le _ _
      _ ≤ C * ‖A v‖ + q * ‖v‖ := by
        rw [hTapply]
        exact add_le_add
          (((D.symm : F →L[𝕜] E).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith only [hnorm])

/-- A norm-bounded family that converges pointwise converges uniformly on each compact set. -/
theorem tendstoUniformlyOn_of_tendsto_apply_of_norm_le {ι 𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}
    {B : ι → E →L[𝕜] F} {A : E →L[𝕜] F} {M : ℝ≥0} (hM : ∀ n, ‖B n‖ ≤ M)
    {K : Set E} (hK : IsCompact K) (hpt : ∀ x ∈ K, Tendsto (fun n ↦ B n x) l (𝓝 (A x))) :
    TendstoUniformlyOn (fun n x ↦ B n x) A l K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (n : ι) (x : K) := B n x.val
  have hL (n : ι) : LipschitzWith M (f n) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [f, dist_eq_norm, Subtype.dist_eq, ← map_sub] using
      (B n).le_of_opNorm_le (hM n) (x.val - y.val)
  have heq : UniformEquicontinuous f := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let δ := ε / ((M : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨δ, hδ, fun x y hxy n ↦ ((hL n).dist_le_mul x y).trans_lt ?_⟩
    calc
      (M : ℝ) * dist x y ≤ ((M : ℝ) + 1) * dist x y := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity)).mp hxy
  -- Mathlib's Ascoli convergence theorem on the subtype of a compact set.
  have h := UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.equicontinuous.tendsto_uniformFun_iff_pi l (fun x : K ↦ A x.val)).mpr
      (tendsto_pi_nhds.mpr fun x ↦ hpt x.val x.property))
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr h

/-- Composing on the right with a compact operator upgrades norm-bounded pointwise convergence
of continuous linear maps to convergence in operator norm. -/
theorem tendsto_comp_of_tendsto_apply_of_norm_le {ι 𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {l : Filter ι} {B : ι → F →L[𝕜] G} {A : F →L[𝕜] G} (D : E →L[𝕜] F)
    (hD : IsCompactOperator D) {M : ℝ≥0} (hM : ∀ n, ‖B n‖ ≤ M)
    (hpt : ∀ x, Tendsto (fun n ↦ B n x) l (𝓝 (A x))) :
    Tendsto (fun n ↦ (B n).comp D) l (𝓝 (A.comp D)) := by
  obtain ⟨K, hK, hDK⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact D.toLinearMap one_pos).mp hD
  have hu := tendstoUniformlyOn_of_tendsto_apply_of_norm_le hM hK (fun x _ ↦ hpt x)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (half_pos hε).le fun x hx ↦ ?_) (half_lt_self hε)
  have hxD : D x ∈ K := hDK ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right, hx] using
    (le_refl (1 : ℝ)), rfl⟩
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_sub_rev]
  simpa only [dist_eq_norm] using (hn (D x) hxD).le

/-- An injective identity minus a compact operator is a unit by the Fredholm alternative. -/
theorem isUnit_one_sub_of_isCompactOperator_of_injective {𝕜 H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    (K : H →L[𝕜] H) (hK : IsCompactOperator K)
    (h : Function.Injective (1 - K : H →L[𝕜] H)) : IsUnit (1 - K) := by
  -- The Mathlib compact-operator Fredholm alternative excludes a nontrivial eigenspace.
  rcases hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : 𝕜) ≠ 0) with he | hr
  · obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp he)
    have hKx : K x = x := by
      simpa only [ContinuousLinearMap.coe_coe, one_smul] using Module.End.mem_eigenspace_iff.mp hx
    exact (hn (h (by simp only [sub_apply, one_apply_eq_self, hKx, sub_self, map_zero]))).elim
  · simpa only [spectrum.mem_resolventSet_iff, map_one] using hr

/-- A linear bound for the derivative along a unit-interval path integrates to half its slope. -/
theorem norm_sub_endpoints_le_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C : ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ C * t) :
    ‖f 1 - f 0‖ ≤ C / 2 := by
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le (B := fun t : ℝ ↦ C * t) zero_le_one
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      exact hC t (Ioo_subset_Icc_self ht))
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, integral_id, one_pow, zero_pow (by decide),
    sub_zero] at h
  linarith only [h]

/-- The scalar derivative of a composition with an affine path, given its Fréchet derivative. -/
theorem HasFDerivAt.hasDerivAt_comp_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E →L[ℝ] F} {x d : E}
    {t : ℝ} (hf : HasFDerivAt f D (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (D d) t := by
  simpa only [one_smul, Function.comp_def, id_eq] using
    hf.comp_hasDerivAt t (((hasDerivAt_id t).smul_const d).const_add x)

open scoped Pointwise in
/-- The derivatives on an affine image of a closed interval scale by one
power of the slope for each differentiation. -/
theorem iteratedDerivWithin_comp_add_mul_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a h N : ℝ}
    (hh : 0 < h) (hN : 0 < N) {f : ℝ → E} {j k : ℕ} (hjk : j ≤ k)
    (hf : ContDiffOn ℝ k f (Icc a (a + h * N))) {t : ℝ} (ht : t ∈ Icc 0 N) :
    iteratedDerivWithin j (fun t ↦ f (a + h * t)) (Icc 0 N) t =
      h ^ j • iteratedDerivWithin j f (Icc a (a + h * N)) (a + h * t) := by
  let T : ℝ →L[ℝ] ℝ := h • ContinuousLinearMap.id ℝ ℝ
  let F (s : ℝ) := f (a + s)
  have hT : T ⁻¹' Icc 0 (h * N) = Icc 0 N := by
    ext s
    change (0 ≤ h * s ∧ h * s ≤ h * N) ↔ (0 ≤ s ∧ s ≤ N)
    rw [mul_nonneg_iff_of_pos_left hh, mul_le_mul_iff_right₀ hh]
  have hmem : T t ∈ Icc 0 (h * N) := by
    change t ∈ T ⁻¹' Icc 0 (h * N)
    rwa [hT]
  have hF : ContDiffOn ℝ k F (Icc 0 (h * N)) := by
    exact hf.comp (show ContDiffOn ℝ k (fun s : ℝ ↦ a + s) (Icc 0 (h * N)) from by fun_prop)
      (fun s hs ↦ ⟨le_add_of_nonneg_right hs.1, by gcongr; exact hs.2⟩)
  have hui : UniqueDiffOn ℝ (Icc 0 (h * N)) := uniqueDiffOn_Icc (mul_pos hh hN)
  have huT : UniqueDiffOn ℝ (T ⁻¹' Icc 0 (h * N)) := hT ▸ uniqueDiffOn_Icc hN
  have he := T.iteratedFDerivWithin_comp_right hF hui huT hmem (Nat.cast_le.mpr hjk)
  rw [hT] at he
  change iteratedDerivWithin j (F ∘ T) (Icc 0 N) t = _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, he,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod]
  have hv : a +ᵥ Icc 0 (h * N) = Icc a (a + h * N) := by
    change (fun s ↦ a + s) '' Icc 0 (h * N) = _
    rw [image_const_add_Icc, add_zero]
  simp only [T, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, F,
    iteratedDerivWithin_comp_const_add, hv]

/-- A function with a derivative within `X` at every point of `X` is continuous on `X`. -/
theorem continuousOn_of_forall_hasDerivWithinAt {f : ℝ → ℝ} {X D : Set ℝ}
    (hderiv : ∀ x ∈ X, ∃ d ∈ D, HasDerivWithinAt f d X x) : ContinuousOn f X :=
  fun x hx ↦ (hderiv x hx).choose_spec.2.continuousWithinAt

/-- The secant slope on a closed interval is a derivative at a point of that interval. -/
theorem exists_deriv_eq_secantSlope {f : ℝ → ℝ} {l r a b : ℝ}
    (h : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    ∃ t ∈ Icc l r, deriv f t = (f b - f a) / (b - a) := by
  have ordered (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hlt : a < b) :
      ∃ t ∈ Icc l r, deriv f t = (f b - f a) / (b - a) := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt
      (fun x hx ↦ (h x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (h x (hsub (Ioo_subset_Icc_self hx))).differentiableWithinAt)
    exact ⟨t, hsub (Ioo_subset_Icc_self ht), ht'⟩
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ordered a b ha hb hab
  · obtain ⟨t, ht, htf⟩ := ordered b a hb ha hba
    refine ⟨t, ht, htf.trans ?_⟩
    rw [← neg_sub (f b) (f a), ← neg_sub b a, neg_div_neg_eq]

/-- A real function with $n+1$ ordered zeros on an interval has a zero of its
$n$-th derivative there. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono_of_contDiffAt {n : ℕ} {a b : ℝ} (f : ℝ → ℝ)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ n f t) (x : Fin (n + 1) → ℝ) (hm : StrictMono x)
    (hx : ∀ i, x i ∈ Icc a b) (hz : ∀ i, f (x i) = 0) :
    ∃ z ∈ Icc a b, iteratedDeriv n f z = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, hx 0, by simpa only [iteratedDeriv_zero] using hz 0⟩
  | succ n ih =>
      -- Mathlib's Rolle theorem gives a zero of the derivative between successive nodes.
      have h (i : Fin (n + 1)) : ∃ z ∈ Ioo (x i.castSucc) (x i.succ), deriv f z = 0 := by
        have hsub : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
          Icc_subset_Icc (hx i.castSucc).1 (hx i.succ).2
        apply exists_deriv_eq_zero (hm Fin.castSucc_lt_succ)
          (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
          ((hz i.castSucc).trans (hz i.succ).symm)
      choose z hI hzero using h
      have hmono : StrictMono z := by
        intro i j hij
        exact (hI i).2.trans_le
          ((hm.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hI j).1.le)
      have hmem (i) : z i ∈ Icc a b :=
        ⟨(hx i.castSucc).1.trans (hI i).1.le, (hI i).2.le.trans (hx i.succ).2⟩
      have hd (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ n (deriv f) t :=
        (hf t ht).derivWithin (by simp only [Nat.cast_succ, le_rfl])
      simpa only [iteratedDeriv_succ'] using ih (deriv f) hd z hmono hmem hzero

/-- A real function with $n+1$ ordered zeros on an interval has a zero of its
$n$-th derivative there. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono {n : ℕ} {a b : ℝ} (f : ℝ → ℝ)
    (hf : ContDiff ℝ n f) (x : Fin (n + 1) → ℝ) (hm : StrictMono x)
    (hx : ∀ i, x i ∈ Icc a b) (hz : ∀ i, f (x i) = 0) :
    ∃ z ∈ Icc a b, iteratedDeriv n f z = 0 := by
  exact exists_iteratedDeriv_eq_zero_of_strictMono_of_contDiffAt f
    (fun _ _ ↦ hf.contDiffAt) x hm hx hz

/-- The iterated analytic derivative of polynomial evaluation agrees with iterated
formal differentiation. -/
theorem iteratedDeriv_polynomial_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : 𝕜[X]) :
    iteratedDeriv n (fun t ↦ p.eval t) = fun x ↦ (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ n ih =>
      have he : deriv (fun t ↦ p.eval t) = fun x ↦ p.derivative.eval x :=
        funext fun _ ↦ Polynomial.deriv p
      rw [iteratedDeriv_succ', he, Function.iterate_succ_apply]
      exact ih _

/-- At the degree bound, the derivative is the top coefficient multiplied by the
factorial of its index. -/
theorem iteratedDeriv_polynomial_eval_of_natDegree_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) {n : ℕ} (h : p.natDegree ≤ n) (x : 𝕜) :
    iteratedDeriv n (fun t ↦ p.eval t) x = (n.factorial : 𝕜) * p.coeff n := by
  have hzero : (derivative^[n] p).natDegree ≤ 0 :=
    (natDegree_iterate_derivative p n).trans (by rw [Nat.sub_eq_zero_of_le h])
  have he := congrArg (Polynomial.eval x) (eq_C_of_natDegree_le_zero hzero)
  rw [iteratedDeriv_polynomial_eval]
  dsimp only
  rw [he, eval_C, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

/-- The derivative of a composition with an affine real argument scales by the
corresponding power of its slope. -/
theorem iteratedDeriv_comp_add_mul {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (a h t : ℝ) :
    iteratedDeriv n (fun s ↦ f (a + h * s)) t = h ^ n * iteratedDeriv n f (a + h * t) := by
  have hg : ContDiff ℝ n (fun s ↦ f (a + s)) := hf.comp (contDiff_const.add contDiff_id)
  rw [congrFun (iteratedDeriv_comp_const_mul hg h) t,
    iteratedDeriv_comp_const_add]

/-- Taylor coefficients at zero give a polynomial with the prescribed
derivatives of orders less than its truncation index. -/
theorem exists_polynomial_jet_at_zero (f : ℝ → ℝ) (r : ℕ) :
    ∃ T : ℝ[X], T.natDegree ≤ r - 1 ∧ (r = 0 → T = 0) ∧
      (∀ j < r, iteratedDeriv j T.eval 0 = iteratedDeriv j f 0) := by
  let c (i : ℕ) := iteratedDeriv i f 0 / (i.factorial : ℝ)
  let T := ∑ i ∈ Finset.range r, Polynomial.monomial i (c i)
  refine ⟨T, ?_, ?_, fun j hj ↦ ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_monomial_le (c i)).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  · intro hr
    simp only [T, hr, Finset.range_zero, Finset.sum_empty]
  have hc : T.coeff j = c j := by
    simp [T, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.mem_range.mpr hj]
  rw [iteratedDeriv_polynomial_eval]
  change ((derivative^[j]) T).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, hc, nsmul_eq_mul]
  dsimp only [c]
  rw [mul_comm, div_mul_cancel₀]
  exact_mod_cast (Nat.factorial_ne_zero j)

/-- On the unit interval, a derivative bound propagates down through vanishing
endpoint derivatives by the mean-value inequality. -/
theorem norm_iteratedDeriv_le_of_zero_derivatives_at_zero {r : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ r g) {M : ℝ} (hM : 0 ≤ M)
    (hzero : ∀ j < r, iteratedDeriv j g 0 = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv r g t‖ ≤ M) :
    ∀ j ≤ r, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j g t‖ ≤ M := by
  have hb (d : ℕ) : d ≤ r → ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (r - d) g t‖ ≤ M := by
    induction d with
    | zero => simpa only [Nat.sub_zero] using fun _ : 0 ≤ r ↦ hbound
    | succ d ih =>
      intro hd t ht
      let j := r - (d + 1)
      have hj : j < r := by dsimp only [j]; omega
      have hj' : j + 1 = r - d := by dsimp only [j]; omega
      have hdiff := hg.differentiable_iteratedDeriv j (by exact_mod_cast hj)
      -- Integrate the derivative bound in the form of Mathlib's segment mean-value inequality.
      have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1))
        (fun x hx ↦ by
          rw [← iteratedDeriv_succ, hj']
          exact ih (by omega) x (Ico_subset_Icc_self hx)) t ht
      rw [hzero j hj, sub_zero, sub_zero] at h
      exact h.trans (mul_le_of_le_one_right hM ht.2)
  intro j hj t ht
  simpa only [Nat.sub_sub_self hj] using hb (r - j) (Nat.sub_le _ _) t ht

/-- Polynomial evaluation is smooth, indeed analytic. -/
theorem contDiff_polynomial_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] (n : WithTop ℕ∞)
    (p : 𝕜[X]) : ContDiff 𝕜 n (fun t ↦ p.eval t) := by
  have he : (fun t : 𝕜 ↦ aeval t p) = fun t ↦ p.eval t :=
    funext fun t ↦ congrFun (coe_aeval_eq_eval t) p
  rw [← he]
  exact Polynomial.contDiff_aeval p n

/-- The complex exponential is injective on the half-open strip `-π ≤ im z < π`. -/
theorem exp_injOn_im_mem_Ico :
    Set.InjOn Complex.exp {x | x.im ∈ Set.Ico (-Real.pi) Real.pi} := by
  intro x hx y hy he
  simp only [Set.mem_ofPred_eq, Set.mem_Ico] at hx hy
  have hneg : Complex.exp (-x) = Complex.exp (-y) := by
    rw [Complex.exp_neg, Complex.exp_neg, he]
  apply neg_injective
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi _ _ _ _ hneg
  · simpa only [Complex.neg_im, neg_lt_neg_iff] using hx.2
  · simpa only [Complex.neg_im, neg_neg] using neg_le_neg hx.1
  · simpa only [Complex.neg_im, neg_lt_neg_iff] using hy.2
  · simpa only [Complex.neg_im, neg_neg] using neg_le_neg hy.1

open Asymptotics

/-- Taylor approximation of degree `p` to a `C^(p+1)` function has a remainder of order
`p+1` at the origin. -/
theorem isBigO_sub_taylorWithinEval_zero {f : ℝ → ℝ} {p : ℕ}
    (hf : ContDiff ℝ (p + 1 : ℕ) f) :
    (fun t ↦ f t - taylorWithinEval f p univ 0 t) =O[𝓝 0] (fun t ↦ t ^ (p + 1)) := by
  -- Mathlib's Taylor little-o estimate at degree `p+1` leaves a single monomial.
  have h₁ : (fun t ↦ f t - taylorWithinEval f (p + 1) univ 0 t) =O[𝓝 0] (fun t ↦ t ^ (p + 1)) := by
    simpa only [sub_zero] using (taylor_isLittleO_univ hf (x₀ := 0)).isBigO
  have h₂ : (fun t ↦ taylorWithinEval f (p + 1) univ 0 t - taylorWithinEval f p univ 0 t)
      =O[𝓝 0] (fun t ↦ t ^ (p + 1)) := by
    refine ((isBigO_refl (fun t : ℝ ↦ t ^ (p + 1)) (𝓝 0)).const_mul_left
      (((p + 1 : ℝ) * p.factorial)⁻¹ * iteratedDeriv (p + 1) f 0)).congr_left fun t ↦ ?_
    simp only [taylorWithinEval_succ, sub_zero, iteratedDerivWithin_univ, smul_eq_mul,
      add_sub_cancel_left, mul_right_comm]
  exact (h₁.add h₂).congr_left fun t ↦ sub_add_sub_cancel _ _ _

/-- Rescaling the argument preserves the order of a real big-O estimate at zero. -/
theorem isBigO_comp_mul_const_zero {f : ℝ → ℝ} {p : ℕ}
    (h : f =O[𝓝 0] (fun t ↦ t ^ p)) (c : ℝ) :
    (fun t ↦ f (c * t)) =O[𝓝 0] (fun t ↦ t ^ p) := by
  have hc₁ : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
  have hc : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc₁.continuousAt.tendsto (x := (0 : ℝ))
  exact (h.comp_tendsto hc).trans <|
    ((isBigO_refl (fun t : ℝ ↦ t ^ p) (𝓝 0)).const_mul_left (c ^ p)).congr_left fun t ↦
      (mul_pow c t p).symm

/-- A nonzero multiple of a power cannot have larger order at the origin. -/
theorem eq_zero_of_mul_pow_isBigO {m n : ℕ} {c : ℝ} (hmn : m < n)
    (h : (fun t : ℝ ↦ c * t ^ m) =O[𝓝 0] (fun t ↦ t ^ n)) : c = 0 := by
  by_contra hc
  have hne : ∃ᶠ x : ℝ in 𝓝 0, x ^ n ≠ 0 := by
    have hmem : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
    exact (hmem.mono (fun _ hx ↦ pow_ne_zero n hx)).frequently.filter_mono nhdsWithin_le_nhds
  exact (isLittleO_pow_pow hmn).not_isBigO hne ((isBigO_const_mul_left_iff hc).mp h)

/-- A geometric two-step estimate forces convergence to the error center. -/
theorem tendsto_of_abs_sub_succ_le {x : ℕ → ℝ} {z q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ n, |x (n + 2) - z| ≤ q * |x (n + 1) - z|) : Tendsto x atTop (𝓝 z) := by
  have hb (n : ℕ) : |x (n + 1) - z| ≤ q ^ n * |x 1 - z| := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ q * |x (n + 1) - z| := h n
        _ ≤ q * (q ^ n * |x 1 - z|) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (n + 1) * |x 1 - z| := by rw [pow_succ']; ring
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) hb ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const |x 1 - z|

end NASC
