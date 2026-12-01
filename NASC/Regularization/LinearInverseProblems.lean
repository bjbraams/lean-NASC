/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Linear inverse problems and regularization

Picard's range criterion, the generalized inverse, convergence under parameter selection,
Tikhonov and discrepancy methods, and Landweber iteration. Tikhonov existence uses
Mathlib's Lax--Milgram equivalence in the pivot Hilbert space. Picard reconstruction uses
Mathlib's summability criterion for orthogonal families. The generalized inverse uses Mathlib's
orthogonal projections and closed graph theorem. The discrepancy parameter exists by Mathlib's
intermediate value theorem, and the Landweber estimate uses its finite-sum Cauchy–Schwarz
inequality. `K†` denotes the Hilbert adjoint `K.adjoint`.

## Main definitions

* `NASC.generalizedInverseDomain`: the domain `range K ⊕ (range K)ᗮ` of the generalized
  inverse.
* `NASC.tikhonovNormalOp`: the Tikhonov normal operator `α • 1 + K† K`.
* `NASC.landweberFilter`: the Landweber iteration as a filter of the normal operator.

## Main results

* `NASC.exists_eq_image_iff_picard`: Picard's criterion.
* `NASC.exists_generalizedInverse_closedGraph`: the Moore--Penrose generalized inverse.
* `NASC.regularization_tendsto_of_noise_control`: convergence of a priori parameter choices.
* `NASC.exists_tikhonov_normal_solve`: Tikhonov regularization and its noise amplification.
* `NASC.tikhonov_error_le_of_adjoint_source`: the Tikhonov error under a source condition.
* `NASC.exists_morozov_parameter`: Morozov's discrepancy principle.
* `NASC.landweberFilter_norm_le_and_tendsto`, `NASC.exists_landweber_discrepancy_tendsto`:
  Landweber iteration with a priori and discrepancy stopping.
-/

public section

noncomputable section

namespace NASC

open Set Filter
open scoped Topology

/-- **Gap 22.5.** Noise amplification and exact-data consistency give regularization
convergence for an a priori parameter choice. The noise level `δ` tends to its limit along
any filter `l` (typically `𝓝[>] 0`), the parameter choice `α` maps `l` to the filter `l'` along
which the regularization `R` is consistent on the exact data `y₀`, and `δ ‖R (α δ)‖ → 0`. -/
theorem regularization_tendsto_of_noise_control {X Y β : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ℝ} {l' : Filter β} (R : β → Y →L[ℝ] X) (α : ℝ → β) (data : ℝ → Y)
    (y₀ : Y) (x : X) (hα : Tendsto α l l') (hR : Tendsto (fun a ↦ R a y₀) l' (𝓝 x))
    (hnoise : ∀ᶠ δ in l, ‖data δ - y₀‖ ≤ δ)
    (hsmall : Tendsto (fun δ ↦ δ * ‖R (α δ)‖) l (𝓝 0)) :
    Tendsto (fun δ ↦ R (α δ) (data δ)) l (𝓝 x) := by
  have hbase := hR.comp hα
  have herror : Tendsto (fun δ ↦ R (α δ) (data δ - y₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hnoise] with δ hd
    calc
      _ ≤ ‖R (α δ)‖ * ‖data δ - y₀‖ := (R (α δ)).le_opNorm _
      _ ≤ ‖R (α δ)‖ * δ := mul_le_mul_of_nonneg_left hd (R (α δ)).opNorm_nonneg
      _ = _ := mul_comm _ _
  simpa only [map_sub, Function.comp_apply, sub_add_cancel, zero_add] using herror.add hbase

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Gap 22.3.** Picard's criterion and its reconstruction from a complete
positive singular system, with arbitrary index sets allowed. -/
theorem exists_eq_image_iff_picard {ι : Type*}
    (K : X →L[ℝ] Y) (e : ι → X) (g : ι → Y) (σ : ι → ℝ)
    (he : Orthonormal ℝ e) (hg : Orthonormal ℝ g) (hσ : ∀ i, 0 < σ i)
    (hK : ∀ i, K (e i) = σ i • g i ∧ K.adjoint (g i) = σ i • e i)
    (hcomplete : ∀ v, (∀ i, inner ℝ v (g i) = 0) ↔ K.adjoint v = 0) (y : Y) :
    let coeff := fun i ↦ inner ℝ y (g i) / σ i
    (∃ x, K x = y) ↔
      ((∀ v, K.adjoint v = 0 → inner ℝ y v = 0) ∧ Summable (fun i ↦ coeff i ^ 2) ∧
        K (∑' i, coeff i • e i) = y) := by
  classical
  intro coeff
  refine ⟨?_, fun h ↦ ⟨_, h.2.2⟩⟩
  rintro ⟨x, hx⟩
  have hcoeff (i : ι) : coeff i = inner ℝ x (e i) := by
    dsimp only [coeff]
    rw [← hx, ← K.adjoint_inner_right, (hK i).2, real_inner_smul_right, mul_comm,
      mul_div_cancel_right₀ _ (hσ i).ne']
  have hperp (v : Y) (hv : K.adjoint v = 0) : inner ℝ y v = 0 := by
    rw [← hx, ← K.adjoint_inner_right, hv, inner_zero_right]
  have hs : Summable (fun i ↦ coeff i ^ 2) := by
    simpa only [hcoeff, real_inner_comm x, Real.norm_eq_abs, sq_abs] using
      he.inner_products_summable x
  have hsum : Summable (fun i ↦ coeff i • e i) :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable coeff).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs] using hs)
  let w := ∑' i, coeff i • e i
  have hw (i : ι) : inner ℝ (g i) (K w) = inner ℝ y (g i) := by
    have hmap := ((innerSL ℝ (g i)).comp K).map_tsum hsum
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hmap
    rw [hmap]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      (fun j ↦ (hK j).1), orthonormal_iff_ite.mp hg,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single i]
    · simp only [eq_self, ite_true, coeff, div_mul_cancel₀ _ (hσ i).ne']
    · intro j hj
      simp only [Ne.symm hj, ite_false]
  let v := y - K w
  have hvinner (i : ι) : inner ℝ v (g i) = 0 := by
    dsimp only [v]
    rw [inner_sub_left, real_inner_comm (g i) (K w), hw, sub_self]
  have hv := (hcomplete v).mp hvinner
  have hzero : ‖v‖ ^ 2 = 0 := by
    calc
      ‖v‖ ^ 2 = inner ℝ (y - K w) v := (real_inner_self_eq_norm_sq v).symm
      _ = 0 := by
        rw [inner_sub_left, hperp v hv, ← K.adjoint_inner_right, hv, inner_zero_right, sub_zero]
  have hn : ‖v‖ = 0 := by nlinarith only [hzero]
  exact ⟨hperp, hs, (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm⟩

/-- The natural domain of the generalized inverse, allowing nonclosed range. -/
def generalizedInverseDomain (K : X →L[ℝ] Y) : Submodule ℝ Y :=
  K.toLinearMap.range ⊔ K.toLinearMap.rangeᗮ

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The defining formula of `NASC.generalizedInverseDomain`. -/
theorem generalizedInverseDomain_def (K : X →L[ℝ] Y) :
    generalizedInverseDomain K = K.toLinearMap.range ⊔ K.toLinearMap.rangeᗮ :=
  (rfl)

/-- On the natural domain of the generalized inverse the normal equations admit a linear
solution operator with values in the orthogonal complement of the kernel. -/
private theorem exists_generalizedInverse_normal (K : X →L[ℝ] Y) :
    ∃ P : generalizedInverseDomain K →ₗ[ℝ] X, ∀ y,
      P y ∈ K.kerᗮ ∧ K.adjoint (K (P y) - y.val) = 0 := by
  let V := K.kerᗮ
  let U := K.range.topologicalClosure
  have hU : CompleteSpace U := K.range.isClosed_topologicalClosure.completeSpace_coe
  have hVperp : Vᗮ = K.ker := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, K.isClosed_ker.submodule_topologicalClosure_eq]
  let A : V →ₗ[ℝ] K.range := K.toLinearMap.rangeRestrict.comp V.subtype
  have hA : Function.Bijective A := by
    constructor
    · apply (LinearMap.ker_eq_bot).mp
      apply le_antisymm _ bot_le
      intro v hv
      have hK : K v.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      have hj : v.val ∈ K.ker ⊓ V := ⟨hK, v.property⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hj
      exact by simpa only [Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero] using hj
    · rintro ⟨y, x, rfl⟩
      let v := V.orthogonalProjectionOnto x
      have hperp := V.sub_starProjection_mem_orthogonal x
      have hdiff : K (x - V.starProjection x) = 0 := by
        rw [hVperp] at hperp
        exact hperp
      exact ⟨v, Subtype.ext ((sub_eq_zero.mp ((K.map_sub _ _).symm.trans hdiff)).symm)⟩
  let projToClosure := U.starProjection.toLinearMap.comp (generalizedInverseDomain K).subtype
  let proj : generalizedInverseDomain K →ₗ[ℝ] K.range := projToClosure.codRestrict _ fun y ↦ by
    obtain ⟨y₁, h₁, y₂, h₂, hy⟩ := Submodule.mem_sup.mp y.property
    have h₁' : y₁ ∈ U := K.range.le_topologicalClosure h₁
    have h₂' : y₂ ∈ Uᗮ := by rwa [Submodule.orthogonal_closure]
    have hz : U.starProjection y₂ = 0 :=
      congrArg Subtype.val (U.orthogonalProjectionOnto_eq_zero_iff.mpr h₂')
    dsimp only [projToClosure, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    rwa [← hy, map_add, U.starProjection_eq_self_iff.mpr h₁', hz, add_zero]
  let e := LinearEquiv.ofBijective A hA
  let P := V.subtype.comp (e.symm.toLinearMap.comp proj)
  refine ⟨P, fun y ↦ ⟨(e.symm (proj y)).property, ?_⟩⟩
  have hproj : K (P y) = U.starProjection y.val :=
    congrArg Subtype.val (e.apply_symm_apply (proj y))
  have hr := U.sub_starProjection_mem_orthogonal y.val
  rw [Submodule.orthogonal_closure, K.orthogonal_range, ← hproj, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hr
  rw [map_sub, hr, sub_self]

/-- All normal solutions agree after projection onto the orthogonal complement of the kernel. -/
private theorem eq_starProjection_of_generalizedInverse_normal (K : X →L[ℝ] Y)
    {x z : X} {y : Y} (hz : z ∈ K.kerᗮ)
    (hx : K.adjoint (K x - y) = 0) (hn : K.adjoint (K z - y) = 0) :
    K.kerᗮ.starProjection x = z := by
  have hdiff : x - z ∈ (K.adjoint.comp K).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, map_sub]
    simp only [map_sub, sub_eq_zero] at hx hn ⊢
    exact hx.trans hn.symm
  rw [K.ker_adjoint_comp_self] at hdiff
  have hz' : K.kerᗮ.starProjection (x - z) = 0 := by
    apply (LinearMap.mem_ker (f := K.kerᗮ.starProjection.toLinearMap)).mp
    rwa [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal_eq_closure,
      K.isClosed_ker.submodule_topologicalClosure_eq]
  apply sub_eq_zero.mp
  simpa only [map_sub, Submodule.starProjection_eq_self_iff.mpr hz] using hz'

/-- The graph of the minimum-norm normal solution is cut out by closed conditions. -/
private theorem isClosed_generalizedInverse_graph (K : X →L[ℝ] Y)
    (P : generalizedInverseDomain K →ₗ[ℝ] X)
    (hP : ∀ y, P y ∈ K.kerᗮ ∧ K.adjoint (K (P y) - y.val) = 0) :
    IsClosed {p : Y × X | ∃ y : generalizedInverseDomain K, p = (y.val, P y)} := by
  let D := generalizedInverseDomain K
  let V := K.kerᗮ
  have hgraph : {p : Y × X | ∃ y : D, p = (y.val, P y)} =
      {p : Y × X | p.2 ∈ V} ∩ {p : Y × X | K.adjoint (K p.2 - p.1) = 0} := by
    ext ⟨y, x⟩
    constructor
    · rintro ⟨v, h⟩
      have hy : y = v.val := congrArg Prod.fst h
      have hx : x = P v := congrArg Prod.snd h
      exact ⟨hx ▸ (hP v).1, (hx ▸ hy ▸ (hP v).2)⟩
    · rintro ⟨hx, hn⟩
      have hn' : K.adjoint (K x - y) = 0 := hn
      have hr : y - K x ∈ K.rangeᗮ := by
        rw [K.orthogonal_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          map_sub, sub_eq_zero]
        exact (sub_eq_zero.mp (by simpa only [map_sub] using hn')).symm
      have hyD : y ∈ D := Submodule.mem_sup.mpr ⟨K x, ⟨x, rfl⟩, _, hr, add_sub_cancel _ _⟩
      let v : D := ⟨y, hyD⟩
      have h := eq_starProjection_of_generalizedInverse_normal K (hP v).1 hn (hP v).2
      rw [V.starProjection_eq_self_iff.mpr hx] at h
      exact ⟨v, Prod.ext rfl h⟩
  rw [hgraph]
  exact (K.ker.isClosed_orthogonal.preimage continuous_snd).inter
    (isClosed_eq (K.adjoint.continuous.comp ((K.continuous.comp continuous_snd).sub continuous_fst))
      continuous_const)

/-- The normal solution map is continuous exactly when the original operator has closed range.
The reverse implication uses Mathlib's closed graph theorem. -/
private theorem continuous_iff_isClosed_range_generalizedInverse (K : X →L[ℝ] Y)
    (P : generalizedInverseDomain K →ₗ[ℝ] X)
    (hP : ∀ y, P y ∈ K.kerᗮ ∧ K.adjoint (K (P y) - y.val) = 0) :
    Continuous P ↔ IsClosed (range K) := by
  let D := generalizedInverseDomain K
  let V := K.kerᗮ
  constructor
  · intro hPc
    obtain ⟨C, _, hbound⟩ := SemilinearMapClass.nnbound_of_continuous P hPc
    let A : V →L[ℝ] Y := K.comp V.subtypeL
    have hanti : AntilipschitzWith C A := A.antilipschitz_of_bound fun v ↦ by
      let y : D := ⟨A v, Submodule.mem_sup_left ⟨v.val, rfl⟩⟩
      have hzero : K.adjoint (K v.val - y.val) = 0 := by
        dsimp only [y, A, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
        exact (congrArg K.adjoint (sub_self (K v.val))).trans (map_zero _)
      have heq := eq_starProjection_of_generalizedInverse_normal K (hP y).1 hzero (hP y).2
      rw [V.starProjection_eq_self_iff.mpr v.property] at heq
      have hb' : ‖P y‖ ≤ (C : ℝ) * ‖A v‖ := by exact_mod_cast hbound y
      rw [← heq] at hb'
      exact hb'
    have hA : range A = range K := by
      apply Subset.antisymm
      · rintro y ⟨v, hv⟩
        exact ⟨v.val, hv⟩
      rintro y ⟨x, rfl⟩
      have hv := V.sub_starProjection_mem_orthogonal x
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        K.isClosed_ker.submodule_topologicalClosure_eq, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hv
      exact ⟨V.orthogonalProjectionOnto x, hv.symm⟩
    rw [← hA]
    exact hanti.isClosed_range A.uniformContinuous
  · intro hclosed
    have : CompleteSpace K.range := hclosed.completeSpace_coe
    have ht : D = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have : CompleteSpace D := by
      rw [ht]
      exact (isClosed_univ : IsClosed ((⊤ : Submodule ℝ Y) : Set Y)).completeSpace_coe
    apply P.continuous_of_isClosed_graph
    convert (isClosed_generalizedInverse_graph K P hP).preimage
      (continuous_subtype_val.prodMap continuous_id) using 1
    ext ⟨y, x⟩
    constructor
    · intro h
      exact ⟨y, Prod.ext rfl ((P.mem_graph_iff _).mp h)⟩
    · rintro ⟨v, h⟩
      have hy : y = v := Subtype.ext (congrArg Prod.fst h)
      exact (P.mem_graph_iff _).mpr (hy ▸ congrArg Prod.snd h)

/-- **Gap 22.4.** The generalized inverse is a closed, densely defined map
returning the minimum-norm least-squares solution. Boundedness is equivalent
to closed range. -/
theorem exists_generalizedInverse_closedGraph (K : X →L[ℝ] Y) :
    let D := generalizedInverseDomain K
    Dense (D : Set Y) ∧
      ∃ P : D →ₗ[ℝ] X,
        IsClosed {p : Y × X | ∃ y : D, p = (y.val, P y)} ∧
        (∀ y : D, K.adjoint (K (P y) - y.val) = 0 ∧
          ∀ x, K.adjoint (K x - y.val) = 0 → ‖P y‖ ≤ ‖x‖) ∧
        (Continuous P ↔ IsClosed (range K)) := by
  let D := generalizedInverseDomain K
  let V := K.kerᗮ
  obtain ⟨P, hP⟩ := exists_generalizedInverse_normal K
  have hD : D.topologicalClosure = ⊤ := by
    apply top_unique
    have hle : K.range.topologicalClosure ⊔ K.rangeᗮ ≤ D.topologicalClosure :=
      sup_le (Submodule.topologicalClosure_mono le_sup_left)
        (le_sup_right.trans D.le_topologicalClosure)
    have : CompleteSpace K.range.topologicalClosure :=
      K.range.isClosed_topologicalClosure.completeSpace_coe
    rw [← Submodule.orthogonal_closure, Submodule.sup_orthogonal_of_hasOrthogonalProjection] at hle
    exact hle
  refine ⟨Submodule.dense_iff_topologicalClosure_eq_top.mpr hD, P,
    isClosed_generalizedInverse_graph K P hP, fun y ↦ ⟨(hP y).2, ?_⟩,
    continuous_iff_isClosed_range_generalizedInverse K P hP⟩
  intro x hx
  rw [← eq_starProjection_of_generalizedInverse_normal K (hP y).1 hx (hP y).2]
  exact V.norm_starProjection_apply_le x

/-- The Tikhonov normal operator `α • 1 + K† K`. -/
def tikhonovNormalOp (K : X →L[ℝ] Y) (α : ℝ) : X →L[ℝ] X :=
  α • (1 : X →L[ℝ] X) + K.adjoint.comp K

/-- The defining formula of `NASC.tikhonovNormalOp`. -/
theorem tikhonovNormalOp_apply (K : X →L[ℝ] Y) (α : ℝ) (v : X) :
    tikhonovNormalOp K α v = α • v + K.adjoint (K v) := by
  simp only [tikhonovNormalOp, add_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply]

/-- Testing the normal operator against a vector gives its coercive bilinear form. -/
theorem tikhonov_normal_inner (K : X →L[ℝ] Y) (α : ℝ) (v w : X) :
    inner ℝ (α • v + K.adjoint (K v)) w = α * inner ℝ v w + inner ℝ (K v) (K w) := by
  rw [inner_add_left, real_inner_smul_left, K.adjoint_inner_left]

/-- Testing the normal equation against the solution gives the Tikhonov noise budget. -/
theorem norm_le_of_tikhonov_normal (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {x : X} {y : Y} (h : α • x + K.adjoint (K x) = K.adjoint y) :
    ‖x‖ ≤ ‖y‖ / (2 * Real.sqrt α) := by
  have heq := congrArg (fun v : X ↦ inner ℝ v x) h
  simp only [tikhonov_normal_inner, K.adjoint_inner_left, real_inner_self_eq_norm_sq] at heq
  have hbound := heq.le.trans (real_inner_le_norm y (K x))
  have hsq : 4 * α * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith only [hbound, sq_nonneg (‖K x‖ - ‖y‖ / 2)]
  apply (le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hα))).mpr
  apply (sq_le_sq₀ (by positivity) (norm_nonneg y)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]
  nlinarith only [hsq]

/-- The normal equation gives the exact Tikhonov objective difference. -/
theorem tikhonov_objective_eq_add_error (K : X →L[ℝ] Y) (α : ℝ) (y : Y) (x v : X)
    (h : α • x + K.adjoint (K x) = K.adjoint y) :
    ‖K v - y‖ ^ 2 + α * ‖v‖ ^ 2 =
      (‖K x - y‖ ^ 2 + α * ‖x‖ ^ 2) + (‖K (v - x)‖ ^ 2 + α * ‖v - x‖ ^ 2) := by
  have heq := congrArg (fun z : X ↦ inner ℝ z (v - x)) h
  simp only [tikhonov_normal_inner, K.adjoint_inner_left] at heq
  have hcancel : inner ℝ (K x - y) (K (v - x)) + α * inner ℝ x (v - x) = 0 := by
    rw [inner_sub_left]
    linarith only [heq]
  have hs : x + (v - x) = v := by abel
  have hKs : (K x - y) + K (v - x) = K v - y := by rw [map_sub]; abel
  have hn := norm_add_sq_real x (v - x)
  have hKn := norm_add_sq_real (K x - y) (K (v - x))
  rw [hs] at hn
  rw [hKs] at hKn
  rw [hn, hKn]
  nlinarith only [hcancel]

/-- **Gap 22.6.** Tikhonov regularization is the unique quadratic minimizer.
The regularized inverse has the bound $1/(2\sqrt{\alpha})$. -/
theorem exists_tikhonov_normal_solve (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) :
    ∃ R : Y →L[ℝ] X, ‖R‖ ≤ (2 * Real.sqrt α)⁻¹ ∧ ∀ y : Y,
      α • R y + K.adjoint (K (R y)) = K.adjoint y ∧
      ∀ x : X, x ≠ R y →
        ‖K (R y) - y‖ ^ 2 + α * ‖R y‖ ^ 2 < ‖K x - y‖ ^ 2 + α * ‖x‖ ^ 2 := by
  let N := tikhonovNormalOp K α
  have hN (v : X) : N v = α • v + K.adjoint (K v) := tikhonovNormalOp_apply K α v
  let B : X →L[ℝ] StrongDual ℝ X := (innerSL ℝ).comp N
  have hB (v w : X) : B v w = inner ℝ (N v) w := by
    simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hco : IsCoercive B := by
    refine ⟨α, hα, fun v ↦ ?_⟩
    rw [hB, hN, tikhonov_normal_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖K v‖]
  let A := hco.continuousLinearEquivOfBilin
  have hA (v : X) : A v = N v :=
    (hco.unique_continuousLinearEquivOfBilin (fun w ↦ (hB v w).symm)).symm
  let R := (A.symm : X →L[ℝ] X).comp K.adjoint
  have hR (y : Y) : α • R y + K.adjoint (K (R y)) = K.adjoint y := by
    rw [← hN, ← hA]
    exact A.apply_symm_apply (K.adjoint y)
  refine ⟨R, R.opNorm_le_bound (by positivity) ?_, fun y ↦ ⟨hR y, ?_⟩⟩
  · intro y
    simpa only [div_eq_mul_inv, mul_comm ‖y‖] using norm_le_of_tikhonov_normal K hα (hR y)
  · intro v hv
    rw [tikhonov_objective_eq_add_error K α y (R y) v (hR y)]
    exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))))

/-- Applying a Tikhonov solver to exact data is a contraction on the source space. -/
theorem norm_tikhonov_exactData_le (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {z w : X} (h : α • z + K.adjoint (K z) = K.adjoint (K w)) : ‖z‖ ≤ ‖w‖ := by
  by_cases hz : z = 0
  · simpa only [hz, norm_zero] using norm_nonneg w
  have htest := congrArg (fun x : X ↦ inner ℝ x (w - z)) h
  simp only [tikhonov_normal_inner, K.adjoint_inner_left] at htest
  have hprod : α * inner ℝ z (w - z) = ‖K (w - z)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sub K w z, inner_sub_left]
    rw [map_sub] at htest
    linarith only [htest]
  have hnn : 0 ≤ inner ℝ z (w - z) :=
    nonneg_of_mul_nonneg_right (hprod.symm ▸ sq_nonneg _) hα
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hnn
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  rw [← pow_two]
  exact (sub_nonneg.mp hnn).trans (real_inner_le_norm z w)

/-- **Gap 22.7.** Tikhonov error under the order-one source condition.
The inequality separates data noise from approximation bias. -/
theorem tikhonov_error_le_of_adjoint_source (K : X →L[ℝ] Y) (w : X) (y : Y)
    {α δ : ℝ} (hα : 0 < α) (R : Y →L[ℝ] X)
    (hR : ∀ d, α • R d + K.adjoint (K (R d)) = K.adjoint d)
    (hnoise : ‖y - K (K.adjoint (K w))‖ ≤ δ) :
    ‖R y - K.adjoint (K w)‖ ≤ δ / (2 * Real.sqrt α) + α * ‖w‖ := by
  let x := K.adjoint (K w)
  let z := R (K w)
  let N := tikhonovNormalOp K α
  have hN (v : X) : N v = α • v + K.adjoint (K v) := tikhonovNormalOp_apply K α v
  have hR' (d : Y) : N (R d) = K.adjoint d := (hN _).trans (hR d)
  have hinj : Function.Injective N := by
    intro a b hab
    have he : α • (a - b) + K.adjoint (K (a - b)) = K.adjoint 0 := by
      rw [← hN, map_sub, hab, sub_self, map_zero]
    have hnorm := norm_le_of_tikhonov_normal K hα he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [norm_zero, zero_div] using hnorm))
  have hbias : x - R (K x) = α • z := by
    apply hinj
    rw [map_sub, hR', map_smul, hR', hN]
    exact add_sub_cancel_right _ _
  have hsplit : R y - x = R (y - K x) - α • z := by rw [← hbias, map_sub]; abel
  have hnoise' : ‖R (y - K x)‖ ≤ δ / (2 * Real.sqrt α) :=
    (norm_le_of_tikhonov_normal K hα (hR (y - K x))).trans
      (div_le_div_of_nonneg_right hnoise (by positivity))
  have hb : ‖α • z‖ ≤ α * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_le_mul_of_nonneg_left (norm_tikhonov_exactData_le K hα (hR (K w))) hα.le
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add hnoise' hb)

/-- Coercivity of the Tikhonov normal operator bounds its inverse on its range. -/
private theorem mul_norm_le_tikhonovNormalOp (K : X →L[ℝ] Y) (α : ℝ) (v : X) :
    α * ‖v‖ ≤ ‖tikhonovNormalOp K α v‖ := by
  by_cases hv : v = 0
  · rw [hv, map_zero, norm_zero, mul_zero]
  have hn := norm_pos_iff.mpr hv
  have hc : α * ‖v‖ ^ 2 ≤ inner ℝ (tikhonovNormalOp K α v) v := by
    rw [tikhonovNormalOp_apply, tikhonov_normal_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [mul_assoc, ← pow_two]
  exact hc.trans (real_inner_le_norm _ _)

/-- Solutions of the Tikhonov normal equations vary continuously at positive parameters. -/
private theorem continuousOn_tikhonovSolution (K : X →L[ℝ] Y) (y : Y) (u : ℝ → X)
    (hu : ∀ α > 0, tikhonovNormalOp K α (u α) = K.adjoint y) : ContinuousOn u (Ioi 0) := by
  intro α hα
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun β ↦ (|α - β| * ‖u α‖) / β) (𝓝[Ioi (0 : ℝ)] α) (𝓝 0) := by
    have ht : ContinuousWithinAt (fun β : ℝ ↦ β) (Ioi 0) α := continuousWithinAt_id
    have hconst : ContinuousWithinAt (fun _ : ℝ ↦ α) (Ioi 0) α := continuousWithinAt_const
    have h := ((hconst.sub ht).abs.mul_const ‖u α‖).div ht (ne_of_gt hα)
    simp only [ContinuousWithinAt, Pi.sub_apply, sub_self, abs_zero, zero_mul,
      zero_div, Pi.div_apply] at h
    exact h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hdiff : tikhonovNormalOp K β (u β - u α) = (α - β) • u α := by
    rw [map_sub, hu β hβ, ← hu α hα, tikhonovNormalOp_apply, tikhonovNormalOp_apply,
      add_sub_add_right_eq_sub, sub_smul]
  apply (le_div_iff₀ hβ).mpr
  have hbound := mul_norm_le_tikhonovNormalOp K β (u β - u α)
  simpa only [hdiff, norm_smul, Real.norm_eq_abs, mul_comm β] using hbound

/-- The Tikhonov residual attains every positive discrepancy below the data norm. -/
private theorem exists_tikhonov_discrepancy_eq (K : X →L[ℝ] Y) (hK : DenseRange K)
    {y : Y} {δ : ℝ} (hδ : 0 < δ) (hy : δ < ‖y‖) :
    ∃ (x : X) (α : ℝ), 0 < α ∧ ‖K x - y‖ = δ ∧
      α • x + K.adjoint (K x) = K.adjoint y := by
  classical
  let R (α : ℝ) := if _hα : 0 < α then (exists_tikhonov_normal_solve K _hα).choose else 0
  let u (α : ℝ) := R α y
  let d (α : ℝ) := ‖K (u α) - y‖
  have hu (α : ℝ) (hα : 0 < α) : α • u α + K.adjoint (K (u α)) = K.adjoint y := by
    simpa only [u, R, dite_eq_left hα] using
      ((exists_tikhonov_normal_solve K hα).choose_spec.2 y).1
  have hobj (α : ℝ) (hα : 0 < α) (z : X) : d α ^ 2 + α * ‖u α‖ ^ 2 ≤
      ‖K z - y‖ ^ 2 + α * ‖z‖ ^ 2 := by
    rw [tikhonov_objective_eq_add_error K α y (u α) z (hu α hα)]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg _)))
  have hd : ContinuousOn d (Ioi 0) :=
    ((K.continuous.comp_continuousOn
      (continuousOn_tikhonovSolution K y u (fun α hα ↦ (tikhonovNormalOp_apply K α _).trans
        (hu α hα)))).sub continuousOn_const).norm
  obtain ⟨v, hv⟩ := Metric.mem_closure_iff.mp (hK y) δ hδ
  obtain ⟨z, rfl⟩ := hv.1
  have hz : ‖K z - y‖ < δ := by simpa only [dist_comm y, dist_eq_norm] using hv.2
  let α₀ := (δ ^ 2 - ‖K z - y‖ ^ 2) / (‖z‖ ^ 2 + 1)
  have hα₀ : 0 < α₀ := div_pos (sub_pos.mpr (sq_lt_sq₀ (norm_nonneg _) hδ.le |>.mpr hz))
    (by positivity)
  have hdα : d α₀ ≤ δ := by
    have hprod : α₀ * (‖z‖ ^ 2 + 1) = δ ^ 2 - ‖K z - y‖ ^ 2 := by
      dsimp only [α₀]
      exact div_mul_cancel₀ _ (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
    nlinarith only [hobj α₀ hα₀ z, mul_nonneg hα₀.le (sq_nonneg ‖u α₀‖), hprod, hα₀.le]
  let β := max α₀ (‖K‖ * ‖K.adjoint y‖ / (‖y‖ - δ))
  have hαβ : α₀ ≤ β := le_max_left _ _
  have hβ : 0 < β := hα₀.trans_le hαβ
  have hcoef : ‖K‖ * ‖K.adjoint y‖ ≤ β * (‖y‖ - δ) := by
    exact (div_le_iff₀ (sub_pos.mpr hy)).mp (le_max_right α₀ _)
  have hnormβ := mul_norm_le_tikhonovNormalOp K β (u β)
  rw [tikhonovNormalOp_apply, hu β hβ] at hnormβ
  have hsmall : ‖K (u β)‖ ≤ ‖y‖ - δ := by
    apply (mul_le_mul_iff_left₀ hβ).mp
    calc
      _ ≤ (‖K‖ * ‖u β‖) * β := mul_le_mul_of_nonneg_right (K.le_opNorm _) hβ.le
      _ = ‖K‖ * (β * ‖u β‖) := by ring
      _ ≤ ‖K‖ * ‖K.adjoint y‖ := mul_le_mul_of_nonneg_left hnormβ K.opNorm_nonneg
      _ ≤ _ := by simpa only [mul_comm β] using hcoef
  have hdβ : δ ≤ d β := by
    linarith only [norm_le_insert' y (K (u β)), hsmall, norm_sub_rev y (K (u β))]
  obtain ⟨α, hα, he⟩ := intermediate_value_Icc hαβ
    (hd.mono (fun a ha ↦ hα₀.trans_le ha.1)) ⟨hdα, hdβ⟩
  have hα' : 0 < α := hα₀.trans_le hα.1
  exact ⟨u α, α, hα', he, hu α hα'⟩

/-- **Gap 22.8.** The minimum-norm solution in a discrepancy ball is a
Tikhonov solution at positive discrepancy parameter when zero is infeasible. -/
theorem exists_morozov_parameter (K : X →L[ℝ] Y) (hK : DenseRange K)
    {y : Y} {δ : ℝ} (hδ : 0 < δ) (hy : δ < ‖y‖) :
    ∃ (x : X) (α : ℝ), 0 < α ∧ ‖K x - y‖ = δ ∧
      α • x + K.adjoint (K x) = K.adjoint y ∧
      α * (‖y‖ - δ) ≤ ‖K‖ ^ 2 * δ ∧
      ∀ z : X, ‖K z - y‖ ≤ δ → (‖x‖ ≤ ‖z‖ ∧ (‖x‖ = ‖z‖ → x = z)) := by
  obtain ⟨x, α, hα, hres, hn⟩ := exists_tikhonov_discrepancy_eq K hK hδ hy
  refine ⟨x, α, hα, hres, hn, ?_, fun w hw ↦ ?_⟩
  · have hnormal : α • x = K.adjoint (y - K x) := by
      rw [map_sub, ← hn, add_sub_cancel_right]
    have hop := K.adjoint.le_opNorm (y - K x)
    rw [← hnormal, norm_smul, Real.norm_of_nonneg hα.le, ContinuousLinearMap.adjoint.norm_map,
      norm_sub_rev, hres] at hop
    have htri := norm_le_insert' y (K x)
    have hKx := K.le_opNorm x
    have hlow : ‖y‖ - δ ≤ ‖K‖ * ‖x‖ := by
      rw [norm_sub_rev y (K x), hres] at htri
      linarith only [htri, hKx]
    calc
      _ ≤ α * (‖K‖ * ‖x‖) := mul_le_mul_of_nonneg_left hlow hα.le
      _ = ‖K‖ * (α * ‖x‖) := by ring
      _ ≤ ‖K‖ * (‖K‖ * δ) := mul_le_mul_of_nonneg_left hop K.opNorm_nonneg
      _ = _ := by ring
  · have htest := tikhonov_objective_eq_add_error K α y x w hn
    rw [hres] at htest
    have hsq := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hw
    have hnn := add_nonneg (sq_nonneg ‖K (w - x)‖) (mul_nonneg hα.le (sq_nonneg ‖w - x‖))
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      apply (mul_le_mul_iff_right₀ hα).mp
      nlinarith only [htest, hsq, hnn]
    · intro heq
      rw [heq] at htest
      have hzero : α * ‖w - x‖ ^ 2 ≤ 0 := by
        nlinarith only [htest, hsq, sq_nonneg ‖K (w - x)‖]
      have h := (mul_nonpos_iff_pos_imp_nonpos.mp hzero).1 hα
      exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h]))).symm

/-- Landweber filter with an initial gradient step, so index $m$ includes $m+1$ terms. -/
def landweberFilter (K : X →L[ℝ] Y) (a : ℝ) (m : ℕ) : Y →L[ℝ] X :=
  a • ∑ j ∈ Finset.range (m + 1), ((1 - a • K.adjoint.comp K) ^ j).comp K.adjoint

/-- The defining formula of `NASC.landweberFilter`. -/
theorem landweberFilter_def (K : X →L[ℝ] Y) (a : ℝ) (m : ℕ) :
    landweberFilter K a m =
      a • ∑ j ∈ Finset.range (m + 1), ((1 - a • K.adjoint.comp K) ^ j).comp K.adjoint :=
  (rfl)

/-- One Landweber step dissipates at least the step size times the squared image norm. -/
private theorem landweber_step_norm_sq_le (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (x : X) :
    ‖(1 - a • K.adjoint.comp K : X →L[ℝ] X) x‖ ^ 2 + a * ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hop := (K.adjoint).le_opNorm (K x)
  rw [ContinuousLinearMap.adjoint.norm_map] at hop
  have hsq : a ^ 2 * ‖K.adjoint (K x)‖ ^ 2 ≤ a * ‖K x‖ ^ 2 := by
    calc
      _ ≤ a ^ 2 * (‖K‖ * ‖K x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hop)
          (sq_nonneg _)
      _ = (a * ‖K‖ ^ 2) * (a * ‖K x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hstep
  simp only [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
    norm_sub_sq_real, real_inner_smul_right, K.adjoint_inner_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg ha, mul_pow]
  linarith only [hsq]

/-- Landweber powers are contractions, including the zeroth power. -/
private theorem norm_pow_landweber_step_apply_le (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (v : X) :
    ‖((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ m) v‖ ≤ ‖v‖ := by
  induction m with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := landweber_step_norm_sq_le K ha hstep
      (((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ m) v)
    have hnorm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (by positivity)).trans h)
    exact hnorm.trans ih

/-- Summing the energy descent inequalities bounds the accumulated squared image norms. -/
private theorem landweber_step_sum_norm_sq_le (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (v : X) :
    let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
    ‖(T ^ m) v‖ ^ 2 + a * (∑ j ∈ Finset.range m, ‖K ((T ^ j) v)‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  intro T
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Finset.sum_range_zero, mul_zero, add_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ' T m, mul_apply_eq_comp, mul_add]
    have h := landweber_step_norm_sq_le K ha hstep ((T ^ m) v)
    linarith only [ih, h]

/-- Applying the Landweber filter to exact data gives the identity minus the error power. -/
private theorem landweberFilter_apply_exact (K : X →L[ℝ] Y) (a : ℝ) (m : ℕ) (x : X) :
    landweberFilter K a m (K x) = x - ((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ (m + 1)) x := by
  let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
  have hsum (n : ℕ) :
      a • (∑ j ∈ Finset.range n, (T ^ j) (K.adjoint (K x))) = x - (T ^ n) x := by
    induction n with
    | zero => simp only [Finset.sum_range_zero, smul_zero, pow_zero, one_apply_eq_self, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, smul_add, ih, pow_succ T n, mul_apply_eq_comp]
      have hT : T x = x - a • K.adjoint (K x) := by
        simp only [T, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply]
      rw [hT, map_sub, map_smul]
      abel
  simpa only [landweberFilter_def, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, T] using hsum (m + 1)

/-- The adjoint power intertwines the primal and dual Landweber steps. -/
private theorem landweber_step_pow_adjoint_apply (K : X →L[ℝ] Y) (a : ℝ) (m : ℕ) (y : Y) :
    let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
    let S : Y →L[ℝ] Y := 1 - a • K.comp K.adjoint
    (T ^ m) (K.adjoint y) = K.adjoint ((S ^ m) y) := by
  intro T S
  induction m with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ' T m, pow_succ' S m, mul_apply_eq_comp,
      mul_apply_eq_comp, ih]
    simp only [T, S, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      map_sub, map_smul]

/-- The Landweber reconstruction bound for arbitrary data follows by applying the energy
descent estimate to the adjoint filter. -/
private theorem norm_landweberFilter_le (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) :
    ‖landweberFilter K a m‖ ≤ Real.sqrt (a * ((m : ℝ) + 1)) := by
  let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
  have hT : star T = T := by
    dsimp only [T]
    rw [star_sub, star_one, star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [← ContinuousLinearMap.adjoint.norm_map (landweberFilter K a m)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hadj :
      (landweberFilter K a m).adjoint x = a • ∑ j ∈ Finset.range (m + 1), K ((T ^ j) x) := by
    change (a • ∑ j ∈ Finset.range (m + 1), (T ^ j).comp K.adjoint).adjoint x = _
    simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, map_sum,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, star_pow, hT, smul_apply,
      sum_apply, ContinuousLinearMap.comp_apply]
  rw [hadj, norm_smul, Real.norm_of_nonneg ha]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  let Q (j : ℕ) := ‖K ((T ^ j) x)‖
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := Q)
  rw [Finset.card_range, Nat.cast_succ] at hCS
  have henergy := landweber_step_sum_norm_sq_le K ha hstep (m + 1) x
  have henergy' : a * (∑ j ∈ Finset.range (m + 1), Q j ^ 2) ≤ ‖x‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans henergy
  calc
    _ ≤ a ^ 2 * (∑ j ∈ Finset.range (m + 1), Q j) ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sum_le _ _)) (sq_nonneg _)
    _ ≤ a ^ 2 * (((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = (a * ((m : ℝ) + 1)) * (a * ∑ j ∈ Finset.range (m + 1), Q j ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy' (by positivity)

/-- The error powers converge strongly to zero on the range of the Hilbert adjoint. -/
private theorem tendsto_pow_landweber_step_apply_adjoint (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (y : Y) :
    Tendsto (fun m : ℕ ↦ ((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ m) (K.adjoint y))
      atTop (𝓝 0) := by
  let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
  let S : Y →L[ℝ] Y := 1 - a • K.comp K.adjoint
  let f (n : ℕ) : ℝ := ‖(T ^ n) (K.adjoint y)‖ ^ 2
  have hf : Antitone f := antitone_nat_of_succ_le fun m ↦ by
    dsimp only [f]
    rw [pow_succ' T, mul_apply_eq_comp]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (by simpa only [pow_one] using
        norm_pow_landweber_step_apply_le K ha.le hstep 1 ((T ^ m) (K.adjoint y)))
  have hS : a * ‖K.adjoint‖ ^ 2 ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map]
  have hsum (n : ℕ) : a * (n : ℝ) * f n ≤ ‖y‖ ^ 2 := by
    have h := landweber_step_sum_norm_sq_le K.adjoint ha.le hS n y
    dsimp only at h
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    have hc : (∑ j ∈ Finset.range n, f n) ≤ ∑ j ∈ Finset.range n, f j :=
      Finset.sum_le_sum fun j hj ↦ hf (Finset.mem_range.mp hj).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
    calc
      _ ≤ a * ∑ j ∈ Finset.range n, f j := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hc ha.le
      _ = a * ∑ j ∈ Finset.range n, ‖K.adjoint ((S ^ j) y)‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun z : X ↦ ‖z‖ ^ 2) (landweber_step_pow_adjoint_apply K a j y)
      _ ≤ _ := (le_add_of_nonneg_left (sq_nonneg _)).trans h
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (‖y‖ ^ 2 / (a * ε ^ 2))
  have hlarge := (div_lt_iff₀ (by positivity : 0 < a * ε ^ 2)).mp hN
  have hsmall : f N < ε ^ 2 := by
    have hpos : 0 < a * (N : ℝ) := by
      have hNN : 0 < (N : ℝ) := (div_nonneg (sq_nonneg _) (by positivity)).trans_lt hN
      positivity
    apply (mul_lt_mul_iff_right₀ hpos).mp
    calc
      _ ≤ ‖y‖ ^ 2 := hsum N
      _ < ε ^ 2 * ((N : ℝ) * a) := by
        convert hlarge using 1
        ring
      _ = _ := by ring
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hf hn).trans_lt hsmall)

/-- On the source space of an injective operator, error powers converge strongly to zero. -/
private theorem tendsto_pow_landweber_step_apply (K : X →L[ℝ] Y)
    (hK : Function.Injective K) {a : ℝ} (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) :
    Tendsto (fun m : ℕ ↦ ((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ m) x) atTop (𝓝 0) := by
  let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
  have hdense : DenseRange K.adjoint := by
    change Dense (K.adjoint.range : Set X)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    have hker : K.ker = ⊥ := LinearMap.ker_eq_bot.mpr hK
    rw [← K.orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
  change Tendsto (fun m : ℕ ↦ (T ^ m) x) atTop (𝓝 0)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hdense x) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_landweber_step_apply_adjoint K ha hstep y) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hdist : ‖x - K.adjoint y‖ < ε / 2 := by simpa only [dist_eq_norm] using hy
  have hz : ‖(T ^ n) (K.adjoint y)‖ < ε / 2 := by simpa only [dist_zero_right] using hN n hn
  have hsum : x = (x - K.adjoint y) + K.adjoint y := (sub_add_cancel _ _).symm
  calc
    _ ≤ ‖(T ^ n) (x - K.adjoint y)‖ + ‖(T ^ n) (K.adjoint y)‖ := by
      conv_lhs => rw [hsum, map_add]
      exact norm_add_le _ _
    _ ≤ ‖x - K.adjoint y‖ + ‖(T ^ n) (K.adjoint y)‖ :=
      add_le_add_left (norm_pow_landweber_step_apply_le K ha.le hstep n (x - K.adjoint y)) _
    _ < ε := by linarith only [hdist, hz]

/-- **Gap 22.9.** The Landweber filter converges on exact data and has the
square-root amplification bound for perturbed data. -/
theorem landweberFilter_norm_le_and_tendsto (K : X →L[ℝ] Y)
    (hK : Function.Injective K) {a : ℝ} (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 < 1) :
    (∀ m, ‖landweberFilter K a m‖ ≤ Real.sqrt (a * ((m : ℝ) + 1))) ∧
      ∀ x : X, Tendsto (fun m ↦ landweberFilter K a m (K x)) atTop (𝓝 x) := by
  refine ⟨norm_landweberFilter_le K ha.le hstep.le, fun x ↦ ?_⟩
  have hpow := (tendsto_pow_landweber_step_apply K hK ha hstep.le x).comp
    (tendsto_add_atTop_nat 1)
  simpa only [landweberFilter_apply_exact, sub_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := x)).sub hpow

/-- The dual Landweber power propagates residuals in the data space. -/
private theorem landweberFilter_residual (K : X →L[ℝ] Y) (a : ℝ) (m : ℕ) (y : Y) :
    K (landweberFilter K a m y) - y =
      -((1 - a • K.comp K.adjoint : Y →L[ℝ] Y) ^ (m + 1)) y := by
  have he : K (landweberFilter K a m y) = landweberFilter K.adjoint a m (K.adjoint y) := by
    simp only [landweberFilter_def, smul_apply, sum_apply, map_smul, map_sum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_adjoint]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (landweber_step_pow_adjoint_apply K.adjoint a j (K.adjoint y)).symm
  rw [he, landweberFilter_apply_exact, ContinuousLinearMap.adjoint_adjoint, sub_sub_cancel_left]

/-- The image norms of the primal Landweber powers decrease by dual contractivity. -/
private theorem antitone_norm_image_pow_landweber_step (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (x : X) :
    Antitone (fun n : ℕ ↦ ‖K (((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ n) x)‖) := by
  let S : Y →L[ℝ] Y := 1 - a • K.comp K.adjoint
  have hS : a * ‖K.adjoint‖ ^ 2 ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map]
  have he (n : ℕ) : K (((1 - a • K.adjoint.comp K : X →L[ℝ] X) ^ n) x) = (S ^ n) (K x) := by
    simpa only [S, ContinuousLinearMap.adjoint_adjoint] using
      (landweber_step_pow_adjoint_apply K.adjoint a n x).symm
  apply antitone_nat_of_succ_le fun n ↦ ?_
  simp only [he, pow_succ' S, mul_apply_eq_comp]
  simpa only [pow_one, ContinuousLinearMap.adjoint_adjoint] using
    norm_pow_landweber_step_apply_le K.adjoint ha hS 1 ((S ^ n) (K x))

/-- A late block of the energy estimate bounds the terminal residual by the earlier error. -/
private theorem landweber_step_tail_norm_sq_le (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (x : X) (N j : ℕ) :
    let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
    a * (j : ℝ) * ‖K ((T ^ (j + N)) x)‖ ^ 2 ≤ ‖(T ^ N) x‖ ^ 2 := by
  intro T
  have h := landweber_step_sum_norm_sq_le K ha hstep j ((T ^ N) x)
  have hsum : (∑ k ∈ Finset.range j, ‖K ((T ^ (j + N)) x)‖ ^ 2) ≤
      ∑ k ∈ Finset.range j, ‖K ((T ^ k) ((T ^ N) x))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    rw [← mul_apply_eq_comp, ← pow_add]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (antitone_norm_image_pow_landweber_step K ha hstep x (Nat.add_le_add_right
        (Finset.mem_range.mp hk).le N))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum ha).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

/-- The discrepancy residuals for perturbed and exact data differ by at most the noise. -/
private theorem norm_landweberFilter_residual_le_add (K : X →L[ℝ] Y) {a : ℝ}
    (ha : 0 ≤ a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (m : ℕ) (y z : Y) :
    ‖K (landweberFilter K a m y) - y‖ ≤ ‖K (landweberFilter K a m z) - z‖ + ‖y - z‖ := by
  let S : Y →L[ℝ] Y := 1 - a • K.comp K.adjoint
  have hS : a * ‖K.adjoint‖ ^ 2 ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map]
  have hbound : ‖(S ^ (m + 1)) (y - z)‖ ≤ ‖y - z‖ := by
    simpa only [S, ContinuousLinearMap.adjoint_adjoint] using
      norm_pow_landweber_step_apply_le K.adjoint ha hS (m + 1) (y - z)
  simp only [landweberFilter_residual, norm_neg]
  change ‖(S ^ (m + 1)) y‖ ≤ ‖(S ^ (m + 1)) z‖ + ‖y - z‖
  exact (norm_le_insert' _ _).trans (add_le_add_right (by simpa only [map_sub] using hbound) _)

/-- A positive discrepancy threshold has a first crossing for every datum. -/
private theorem exists_landweber_discrepancy_le (K : X →L[ℝ] Y) (hK : DenseRange K)
    {a : ℝ} (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 ≤ 1) (y : Y) {r : ℝ} (hr : 0 < r) :
    ∃ m, ‖K (landweberFilter K a m y) - y‖ ≤ r := by
  have hd : Dense (K.range : Set Y) := hK
  have hclosure : K.range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  have hker : K.adjoint.ker = ⊥ := by
    rw [← K.orthogonal_range, ← Submodule.orthogonal_closure, hclosure,
      Submodule.top_orthogonal_eq_bot]
  have hS : a * ‖K.adjoint‖ ^ 2 ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map]
  have hpow := (tendsto_pow_landweber_step_apply K.adjoint
    (LinearMap.ker_eq_bot.mp hker) ha hS y).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := (hpow.norm.eventually_lt_const (by simpa only [norm_zero] using hr)).exists
  refine ⟨m, le_of_lt ?_⟩
  simpa only [landweberFilter_residual, norm_neg, Function.comp_apply,
    ContinuousLinearMap.adjoint_adjoint] using hm

/-- The accepted residual controls the reconstruction bias for finitely many early indices,
while strong convergence controls the remaining indices. -/
private theorem tendsto_landweber_exact_of_discrepancy (K : X →L[ℝ] Y)
    (hK : Function.Injective K) {a γ : ℝ} (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 ≤ 1)
    (x : X) (m : ℝ → ℕ)
    (hres : ∀ δ > (0 : ℝ), ‖K (landweberFilter K a (m δ) (K x)) - K x‖ ≤ (γ + 1) * δ) :
    Tendsto (fun δ ↦ landweberFilter K a (m δ) (K x)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  let R (n : ℕ) := landweberFilter K a n (K x)
  have ht : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto R atTop (𝓝 x) := by
    have hpow := (tendsto_pow_landweber_step_apply K hK ha hstep x).comp (tendsto_add_atTop_nat 1)
    simpa only [R, landweberFilter_apply_exact, Function.comp_apply, sub_zero] using
      (tendsto_const_nhds (x := x)).sub hpow
  apply Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hfinite : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N,
      (γ + 1) * δ < ‖K (R n) - K x‖ ∨ R n = x := by
    apply (Finset.eventually_all (Finset.range N)).mpr
    intro n _
    by_cases hn : R n = x
    · exact Eventually.of_forall fun _ ↦ Or.inr hn
    have hpos : 0 < ‖K (R n) - K x‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ hn (hK he)))
    have hprod : Tendsto (fun δ : ℝ ↦ (γ + 1) * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (γ + 1)
    exact (hprod.eventually_lt_const hpos).mono fun _ h ↦ Or.inl h
  filter_upwards [hfinite, self_mem_nhdsWithin] with δ hf hδ
  by_cases hm : N ≤ m δ
  · exact hN _ hm
  · obtain hlt | he := hf (m δ) (Finset.mem_range.mpr (lt_of_not_ge hm))
    · exact False.elim (not_lt_of_ge (hres δ hδ) hlt)
    · change dist (R (m δ)) x < ε
      simpa only [he, dist_self] using hε

/-- The failed discrepancy test at the preceding index bounds noise amplification. -/
private theorem tendsto_landweber_noise_of_discrepancy (K : X →L[ℝ] Y)
    (hK : Function.Injective K) {a γ : ℝ} (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 ≤ 1)
    (hγ : 1 < γ) (x : X) (m : ℝ → ℕ) (e : ℝ → Y)
    (he : ∀ δ > 0, ‖e δ‖ ≤ δ)
    (hprev : ∀ δ > (0 : ℝ), ∀ j < m δ,
      (γ - 1) * δ < ‖K (landweberFilter K a j (K x)) - K x‖) :
    Tendsto (fun δ ↦ landweberFilter K a (m δ) (e δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let T : X →L[ℝ] X := 1 - a • K.adjoint.comp K
  have hγ' : 0 < γ - 1 := sub_pos.mpr hγ
  apply Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_landweber_step_apply K hK ha hstep x) ((γ - 1) * ε / 2) (by positivity)
  let N := N₀ + 1
  have hN : ‖(T ^ N) x‖ < (γ - 1) * ε / 2 := by
    simpa only [dist_zero_right] using hN₀ N (Nat.le_succ N₀)
  have ht : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall := ht.eventually_lt_const
    (show 0 < ε / (Real.sqrt (a * ((2 * N : ℕ) + 1)) + 1) by positivity)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ (hδ : 0 < δ) hδsmall
  let n := m δ
  have hnoise' : ‖landweberFilter K a n (e δ)‖ ≤ Real.sqrt (a * ((n : ℝ) + 1)) * δ :=
    ((landweberFilter K a n).le_opNorm _).trans
      (mul_le_mul (norm_landweberFilter_le K ha.le hstep n) (he δ hδ)
        (norm_nonneg _) (by positivity))
  rw [dist_zero_right]
  apply hnoise'.trans_lt
  by_cases hn : 2 * N ≤ n
  · have hnpos : 0 < n := by dsimp only [N] at hn; omega
    let j := n - N
    have hj : j + N = n := Nat.sub_add_cancel (by omega)
    have hc : (n : ℝ) + 1 ≤ 4 * (j : ℝ) := by exact_mod_cast (show n + 1 ≤ 4 * j by
      dsimp only [N] at *; omega)
    have hp := hprev δ hδ (n - 1) (by omega)
    rw [landweberFilter_apply_exact, map_sub, sub_sub_cancel_left, norm_neg,
      Nat.sub_add_cancel hnpos] at hp
    have htail := landweber_step_tail_norm_sq_le K ha.le hstep x N j
    dsimp only at htail
    rw [hj] at htail
    apply (sq_lt_sq₀ (by positivity) hε.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : ((γ - 1) * δ) ^ 2 ≤ ‖K ((T ^ n) x)‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hp.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a * (j : ℝ) by positivity)
    have h3 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hN
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha.le)
      (sq_nonneg ((γ - 1) * δ))
    apply (mul_lt_mul_iff_right₀ (show 0 < (γ - 1) ^ 2 by positivity)).mp
    nlinarith only [h2, htail, h3, h4]
  · have hn' : (n : ℝ) + 1 ≤ (2 * N : ℕ) + 1 := by
      exact_mod_cast (show n + 1 ≤ 2 * N + 1 by omega)
    have hle := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn' ha.le)
    have hbound := mul_le_mul_of_nonneg_right
      (hle.trans (le_add_of_nonneg_right zero_le_one)) hδ.le
    exact hbound.trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ (by positivity :
        0 < Real.sqrt (a * ((2 * N : ℕ) + 1)) + 1)).mp hδsmall)

/-- **Gap 22.9.** The first discrepancy crossing exists for dense-range data
and yields a regular parameter choice for the Landweber iteration. -/
theorem exists_landweber_discrepancy_tendsto (K : X →L[ℝ] Y)
    (hK : Function.Injective K) (hKd : DenseRange K) {a γ : ℝ}
    (ha : 0 < a) (hstep : a * ‖K‖ ^ 2 < 1) (hγ : 1 < γ)
    (x : X) (d : ℝ → Y) (hnoise : ∀ δ > (0 : ℝ), ‖d δ - K x‖ ≤ δ) :
    ∃ m : ℝ → ℕ, (∀ δ > (0 : ℝ),
      ‖K (landweberFilter K a (m δ) (d δ)) - d δ‖ ≤ γ * δ ∧
        ∀ j < m δ, γ * δ < ‖K (landweberFilter K a j (d δ)) - d δ‖) ∧
      Tendsto (fun δ ↦ landweberFilter K a (m δ) (d δ)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  classical
  have hex (δ : ℝ) (hδ : 0 < δ) :
      ∃ n, ‖K (landweberFilter K a n (d δ)) - d δ‖ ≤ γ * δ :=
    exists_landweber_discrepancy_le K hKd ha hstep.le (d δ) (by positivity)
  let m (δ : ℝ) := if hδ : 0 < δ then Nat.find (hex δ hδ) else 0
  have hm (δ : ℝ) (hδ : 0 < δ) :
      ‖K (landweberFilter K a (m δ) (d δ)) - d δ‖ ≤ γ * δ ∧
        ∀ j < m δ, γ * δ < ‖K (landweberFilter K a j (d δ)) - d δ‖ := by
    simp only [m, dite_eq_left hδ]
    exact ⟨Nat.find_spec (hex δ hδ), fun j hj ↦ lt_of_not_ge (Nat.find_min (hex δ hδ) hj)⟩
  refine ⟨m, hm, ?_⟩
  have hbase := tendsto_landweber_exact_of_discrepancy K hK ha hstep.le x m (fun δ hδ ↦ by
    have h := norm_landweberFilter_residual_le_add K ha.le hstep.le (m δ) (K x) (d δ)
    rw [norm_sub_rev (K x) (d δ)] at h
    linarith only [h, (hm δ hδ).1, hnoise δ hδ])
  have hpert := tendsto_landweber_noise_of_discrepancy K hK ha hstep.le hγ x m (fun δ ↦ d δ - K x)
    hnoise (fun δ hδ j hj ↦ by
      have h := norm_landweberFilter_residual_le_add K ha.le hstep.le j (d δ) (K x)
      linarith only [h, (hm δ hδ).2 j hj, hnoise δ hδ])
  simpa only [map_sub, sub_add_cancel, zero_add] using hpert.add hbase

end Hilbert

end NASC
