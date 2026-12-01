module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NASC.Support.Analysis
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Numerical optimization

Constrained optimality, Wolfe and Dennis--Moré conditions, gradient descent and the
first-order lower bound, proximal and accelerated proximal gradient methods,
Krasnosel'skiĭ--Mann iteration, primal-dual splitting, self-concordance, and finite transport
duality. See section 9 of the gap catalogue.

## Main definitions

* `NASC.IsWolfeStep`, `NASC.IsSpanFirstOrder`, `NASC.HasConvexEpigraph` and
  `NASC.IsProximalPoint`.

## Main results

* `NASC.exists_kkt_multipliers`, `NASC.kkt_strict_local_min_of_hessian`: first- and
  second-order optimality conditions.
* `NASC.summable_wolfe_gradient_sq`: Zoutendijk's theorem.
* `NASC.tendsto_error_ratio_iff_dennisMore`: the Dennis--Moré characterization.
* `NASC.abs_gradientModel_error_le`, `NASC.gradientDescent_objective_error_le`: the descent
  lemma and the `O(1/k)` rate of gradient descent.
* `NASC.exists_firstOrder_lowerBound`: the first-order lower complexity bound.
* `NASC.exists_weakLimit_krasnoselskiiMann`: Krasnosel'skiĭ--Mann convergence.
* `NASC.fista_objective_le`: the `O(1/k²)` rate of FISTA.
* `NASC.primalDualHybridGradient_gap_le`: the ergodic primal-dual gap.
* `NASC.newton_mem_and_decrement_le_of_selfConcordance`: the self-concordant Newton step.
* `NASC.exists_optimal_transport_and_potentials`: finite Kantorovich duality for real
  marginals of equal mass, derived from TauCeti's `TauCeti.exists_cost_eq_finiteDualValue`.

The gradient descent estimate uses TauCeti's supporting-plane bound for a convex function.
Krasnosel'skiĭ--Mann convergence uses TauCeti's Milman--Pettis theorem and weak compactness.
-/

public section

noncomputable section

namespace NASC

open Filter Set
open scoped InnerProductSpace Matrix NNReal ContDiff

section KKT

open ContinuousLinearMap InnerProductSpace

/-- The Gram operator of a linearly independent finite family is a linear automorphism. -/
private theorem gram_isInvertible {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {v : ι → E} (hv : LinearIndependent ℝ v) :
    (pi fun i ↦ (innerSL ℝ (v i)).comp
      (Fintype.linearCombination ℝ v).toContinuousLinearMap).IsInvertible := by
  set embed : (ι → ℝ) →L[ℝ] E := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  set gram : (ι → ℝ) →L[ℝ] (ι → ℝ) := pi fun i ↦ (innerSL ℝ (v i)).comp embed
  have hembed : ⇑embed = Fintype.linearCombination ℝ v := LinearMap.coe_toContinuousLinearMap' _
  have hzero (μ : ι → ℝ) (hμ : gram μ = 0) : μ = 0 := by
    have horth (i : ι) : inner ℝ (v i) (embed μ) = 0 := by
      have hi := congrFun hμ i
      simpa only [gram, pi_apply, comp_apply, innerSL_apply_apply, Pi.zero_apply] using hi
    have hself : inner ℝ (embed μ) (embed μ) = 0 := by
      have hsum : inner ℝ (∑ i, μ i • v i) (embed μ) =
          ∑ i, μ i * inner ℝ (v i) (embed μ) := by
        rw [sum_inner]
        simp only [real_inner_smul_left]
      calc inner ℝ (embed μ) (embed μ)
          = inner ℝ (Fintype.linearCombination ℝ v μ) (embed μ) := by
            nth_rw 1 [hembed]
        _ = inner ℝ (∑ i, μ i • v i) (embed μ) := by
            nth_rw 1 [Fintype.linearCombination_apply]
        _ = ∑ i, μ i * inner ℝ (v i) (embed μ) := hsum
        _ = 0 := by simp only [horth, mul_zero, Finset.sum_const_zero]
    ext i
    refine (Fintype.linearIndependent_iff.mp hv μ ?_) i
    rw [← Fintype.linearCombination_apply, ← hembed]
    exact inner_self_eq_zero.mp hself
  have hinj : Function.Injective gram := fun μ ν h ↦
    sub_eq_zero.mp (hzero (μ - ν) (by rw [map_sub, h, sub_self]))
  have hsurj : Function.Surjective (gram : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hker : gram.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrng : gram.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [← ContinuousLinearEquiv.coe_ofBijective gram hker hrng]
  exact isInvertible_equiv

/-- A linearly independent finite family realizes every prescribed list of inner products. -/
private theorem exists_inner_eq_of_linearIndependent {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {v : ι → E} (hv : LinearIndependent ℝ v) (b : ι → ℝ) :
    ∃ d : E, ∀ i, inner ℝ (v i) d = b i := by
  let embed := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  let gram := pi fun i ↦ (innerSL ℝ (v i)).comp embed
  have hInv : gram.IsInvertible := gram_isInvertible hv
  refine ⟨embed (gram.inverse b), fun i ↦ ?_⟩
  have hi := congrFun (hInv.self_apply_inverse b) i
  simpa only [gram, pi_apply, comp_apply, innerSL_apply_apply] using hi

/-- Along a direction `d`, the active constraints can be held at their linear model by a
correction in the span of the active gradients. The corrected curve passes through `x` with
derivative `d`. -/
private theorem exists_activeCorrection_curve {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (c : ιe ⊕ ιi → E → ℝ) (x d : E) (hc : ∀ i, ContDiffAt ℝ 1 (c i) x)
    (hind : LinearIndependent ℝ (fun i : {i : ιe ⊕ ιi // c i x = 0} ↦ gradient (c i.1) x)) :
    ∃ curve : ℝ → E, curve 0 = x ∧ HasDerivAt curve d 0 ∧
      ∀ᶠ t in nhds 0, ∀ i : {i : ιe ⊕ ιi // c i x = 0},
        c i.1 (curve t) = t * inner ℝ (gradient (c i.1) x) d := by
  have := Fintype.ofFinite {i : ιe ⊕ ιi // c i x = 0}
  let ιa := {i : ιe ⊕ ιi // c i x = 0}
  let v : ιa → E := fun i ↦ gradient (c i.1) x
  let embed : (ιa → ℝ) →L[ℝ] E := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  let gram : (ιa → ℝ) →L[ℝ] (ιa → ℝ) := pi fun i ↦ (innerSL ℝ (v i)).comp embed
  have hgram : gram.IsInvertible := gram_isInvertible hind
  let β : ιa → ℝ := fun i ↦ inner ℝ (v i) d
  let γ' : ℝ × (ιa → ℝ) →L[ℝ] E :=
    (fst ℝ ℝ (ιa → ℝ)).smulRight d + embed.comp (snd ℝ ℝ (ιa → ℝ))
  let σ' : ℝ × (ιa → ℝ) →L[ℝ] (ιa → ℝ) := (fst ℝ ℝ (ιa → ℝ)).smulRight β
  let φ : ℝ × (ιa → ℝ) → ιa → ℝ := fun p ↦ (fun i ↦ c i.1 (x + γ' p)) - σ' p
  let φ' : ℝ × (ιa → ℝ) →L[ℝ] (ιa → ℝ) := gram.comp (snd ℝ ℝ (ιa → ℝ))
  have hγp (t : ℝ) (μ : ιa → ℝ) : γ' (t, μ) = t • d + embed μ := by
    simp only [γ', FunLike.coe_add, Pi.add_apply, smulRight_apply, coe_fst', comp_apply, coe_snd']
  have hσp (t : ℝ) (μ : ιa → ℝ) (i : ιa) : σ' (t, μ) i = t * β i := by
    simp only [σ', smulRight_apply, coe_fst', Pi.smul_apply, smul_eq_mul]
  have hbase : x + γ' (0, 0) = x := by simp only [hγp, zero_smul, map_zero, add_zero]
  have hcomp (i : ιa) : HasStrictFDerivAt (fun p ↦ c i.1 (x + γ' p))
      ((fderiv ℝ (c i.1) x).comp γ') (0, 0) := by
    have hγs : HasStrictFDerivAt (fun p ↦ x + γ' p) γ' (0, 0) :=
      γ'.hasStrictFDerivAt.const_add x
    have hc0 := (hc i.1).hasStrictFDerivAt_fderiv one_ne_zero
    have hc_pt : HasStrictFDerivAt (c i.1) (fderiv ℝ (c i.1) x) (x + γ' (0, 0)) := by
      rw [hbase]
      exact hc0
    exact HasStrictFDerivAt.comp (x := (0, 0)) hc_pt hγs
  have hvec : HasStrictFDerivAt (fun p (i : ιa) ↦ c i.1 (x + γ' p))
      (pi fun i ↦ (fderiv ℝ (c i.1) x).comp γ') (0, 0) := hasStrictFDerivAt_pi.mpr hcomp
  have hφderiv := (hvec.sub σ'.hasStrictFDerivAt).congr_of_eventuallyEq (f₁ := φ)
    (Eventually.of_forall fun _ ↦ rfl)
  have hφeq : (pi fun i ↦ (fderiv ℝ (c i.1) x).comp γ') - σ' = φ' := by
    refine DFunLike.ext _ _ fun p ↦ ?_
    refine funext fun i ↦ ?_
    obtain ⟨t, μ⟩ := p
    rw [sub_apply, Pi.sub_apply, pi_apply, comp_apply, hγp, hσp, ← inner_gradient_left]
    rw [inner_add_right, real_inner_smul_right]
    simp only [φ', comp_apply, coe_snd', gram, pi_apply, innerSL_apply_apply, β, v]
    ring
  have hφ : HasStrictFDerivAt φ φ' (0, 0) := hφeq ▸ hφderiv
  have hright : φ' ∘L inr ℝ ℝ (ιa → ℝ) = gram := by
    simp only [φ', comp_assoc, snd_comp_inr, comp_id]
  have hinv : (φ' ∘L inr ℝ ℝ (ιa → ℝ)).IsInvertible := by
    rw [hright]
    exact hgram
  let ψ : ℝ → ιa → ℝ := hφ.implicitFunctionOfProdDomain hinv
  have hψ0 : ψ 0 = 0 :=
    (hφ.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hleft : φ' ∘L inl ℝ ℝ (ιa → ℝ) = 0 := by
    simp only [φ', comp_assoc, snd_comp_inl, comp_zero]
  have hψder : HasStrictFDerivAt ψ (0 : ℝ →L[ℝ] (ιa → ℝ)) 0 := by
    have hzero : (-(φ' ∘L inr ℝ ℝ (ιa → ℝ)).inverse ∘L (φ' ∘L inl ℝ ℝ (ιa → ℝ))) = 0 := by
      simp only [hleft, comp_zero, neg_zero]
    exact hzero ▸ hφ.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hψd : HasDerivAt ψ 0 0 := by
    simpa only [zero_apply] using hψder.hasFDerivAt.hasDerivAt
  let curve : ℝ → E := fun t ↦ x + (t • d + embed (ψ t))
  have hcurve0 : curve 0 = x := by simp only [curve, hψ0, map_zero, zero_smul, add_zero]
  have hdir : HasDerivAt (fun t ↦ t • d + embed (ψ t)) d 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const d
    have hemp : HasDerivAt (fun t ↦ embed (ψ t)) (embed 0) 0 :=
      embed.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hψd
    have hadd := hlin.add hemp
    simp only [one_smul, map_zero, add_zero] at hadd
    exact hadd.congr_of_eventuallyEq <| Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]
  have hcurve : HasDerivAt curve d 0 := by simpa only [curve] using hdir.const_add x
  have hval : ∀ᶠ t in nhds 0, ∀ i : ιa, c i.1 (curve t) = t * inner ℝ (v i) d := by
    have hφ0 : φ (0, 0) = 0 := by
      ext i
      simp only [φ, Pi.sub_apply, Pi.zero_apply, hγp, zero_smul, map_zero, add_zero, hσp,
        zero_mul, sub_self, i.2]
    filter_upwards [hφ.eventually_apply_implicitFunctionOfProdDomain hinv] with t ht i
    have hi := congrFun ht i
    have hcurve_t : curve t = x + γ' (t, ψ t) := by simp only [curve, hγp]
    rw [hφ0, Pi.zero_apply] at hi
    simp only [φ, Pi.sub_apply, hσp, sub_eq_zero, β, v] at hi
    rw [← hcurve_t] at hi
    exact hi
  exact ⟨curve, hcurve0, hcurve, hval⟩

/-- No feasible local minimum admits a linearized descent direction. -/
private theorem false_of_linearized_descent {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x d : E)
    (hf : ContDiffAt ℝ 1 f x) (hc : ∀ i, ContDiffAt ℝ 1 (c i) x)
    (hx : (∀ i, c (.inl i) x = 0) ∧ ∀ j, 0 ≤ c (.inr j) x)
    (hmin : IsLocalMinOn f {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y} x)
    (hind : LinearIndependent ℝ
      (fun i : {i : ιe ⊕ ιi // c i x = 0} ↦ gradient (c i.1) x))
    (hd_eq : ∀ i, inner ℝ (gradient (c (.inl i)) x) d = 0)
    (hd_ineq : ∀ j, c (.inr j) x = 0 → 0 ≤ inner ℝ (gradient (c (.inr j)) x) d)
    (hd_f : inner ℝ (gradient f x) d < 0) : False := by
  obtain ⟨curve, hcurve0, hcurve, hval⟩ := exists_activeCorrection_curve c x d hc hind
  let S := {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y}
  have htend : Tendsto curve (nhds 0) (nhds x) := by
    simpa only [hcurve0] using hcurve.continuousAt.tendsto
  have heq : ∀ᶠ t in nhds 0, ∀ i, c (.inl i) (curve t) = 0 := by
    filter_upwards [hval] with t ht i
    simpa only [hd_eq, mul_zero] using ht ⟨.inl i, hx.1 i⟩
  have hineq : ∀ᶠ t in nhdsWithin 0 (Ioi 0), ∀ j, c (.inr j) x = 0 →
      0 ≤ c (.inr j) (curve t) := by
    filter_upwards [hval.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 j hj
    rw [ht ⟨.inr j, hj⟩]
    exact mul_nonneg (le_of_lt ht0) (hd_ineq j hj)
  have hinact : ∀ᶠ t in nhds 0, ∀ j, c (.inr j) x ≠ 0 → 0 < c (.inr j) (curve t) := by
    have hpos : ∀ᶠ y in nhds x, ∀ j, c (.inr j) x ≠ 0 → 0 < c (.inr j) y := by
      rw [eventually_all]
      intro j
      by_cases hj : c (.inr j) x = 0
      · exact Eventually.of_forall fun _ hne ↦ (hne hj).elim
      · have hlt : 0 < c (.inr j) x := lt_of_le_of_ne (hx.2 j) (Ne.symm hj)
        filter_upwards [(tendsto_order.1 (hc (.inr j)).continuousAt.tendsto).1 0 hlt] with y hy _
        exact hy
    exact htend.eventually hpos
  have hfeas : ∀ᶠ t in nhdsWithin 0 (Ioi 0), curve t ∈ S := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hineq,
      hinact.filter_mono nhdsWithin_le_nhds] with t htEq htIneq htInact
    exact ⟨htEq, fun j ↦ by
      by_cases hj : c (.inr j) x = 0
      · exact htIneq j hj
      · exact (htInact j hj).le⟩
  have hlt : ∀ᶠ t in nhdsWithin 0 (Ioi 0), f (curve t) < f x := by
    have hfd : HasDerivAt (f ∘ curve) (inner ℝ (gradient f x) d) 0 := by
      have hf' := (hf.differentiableAt one_ne_zero).hasFDerivAt
      simpa only [← inner_gradient_left] using
        hf'.comp_hasDerivAt_of_eq (x := 0) hcurve hcurve0.symm
    have hneg := (tendsto_order.1 hfd.tendsto_slope_zero_right).2 0 hd_f
    filter_upwards [hneg, self_mem_nhdsWithin] with t ht ht0
    have hs : t⁻¹ * (f (curve t) - f x) < 0 := by
      simpa only [Function.comp_apply, zero_add, hcurve0, smul_eq_mul] using ht
    have hmul := mul_lt_mul_of_pos_left hs ht0
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
    exact sub_lt_zero.mp hmul
  have hmin' : ∀ᶠ y in nhds x, y ∈ S → f x ≤ f y := by
    simpa only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, S] using hmin
  obtain ⟨t, ⟨⟨hfeas_t, hlt_t⟩, hge⟩⟩ :=
    ((hfeas.and hlt).and
      ((htend.mono_left nhdsWithin_le_nhds).eventually hmin')).exists
  exact lt_irrefl _ (hlt_t.trans_le (hge hfeas_t))

end KKT

open InnerProductSpace

/-- A local minimum on the feasible set is a local minimum on the active level set:
near `x`, inactive inequalities stay positive. -/
private theorem isLocalMinOn_activeLevel {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E)
    (hc : ∀ i, ContDiffAt ℝ 1 (c i) x)
    (hx : (∀ i, c (.inl i) x = 0) ∧ ∀ j, 0 ≤ c (.inr j) x)
    (hmin : IsLocalMinOn f {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y} x) :
    IsLocalMinOn f {y | ∀ i : {i : ιe ⊕ ιi // c i x = 0}, c i.1 y = c i.1 x} x := by
  let ιa := {i : ιe ⊕ ιi // c i x = 0}
  have hset : {y | ∀ i : ιa, c i.1 y = c i.1 x} = {y | ∀ i : ιa, c i.1 y = 0} := by
    ext y
    constructor
    · intro hy i
      rw [hy i, i.2]
    · intro hy i
      rw [hy i, i.2]
  have hpos : ∀ᶠ y in nhds x, ∀ j, c (.inr j) x ≠ 0 → 0 < c (.inr j) y := by
    rw [eventually_all]
    intro j
    by_cases hj : c (.inr j) x = 0
    · exact Eventually.of_forall fun _ hne ↦ (hne hj).elim
    · have hlt : 0 < c (.inr j) x := lt_of_le_of_ne (hx.2 j) (Ne.symm hj)
      filter_upwards [(tendsto_order.1 (hc (.inr j)).continuousAt.tendsto).1 0 hlt] with y hy _
      exact hy
  rw [hset, IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  have hmin' : ∀ᶠ y in nhds x, y ∈ {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y} →
      f x ≤ f y := by
    simpa only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hmin
  filter_upwards [hmin', hpos] with y hy hypos hM
  exact hy ⟨fun i ↦ hM ⟨.inl i, hx.1 i⟩, fun j ↦ by
    by_cases hj : c (.inr j) x = 0
    · exact le_of_eq (hM ⟨.inr j, hj⟩).symm
    · exact (hypos j hj).le⟩

/-- Normalize the equality-constrained multipliers so that the objective coefficient is `1`.
Linear independence forces that coefficient to be nonzero. -/
private theorem exists_stationary_kktMultiplier {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E)
    [Fintype {i : ιe ⊕ ιi // c i x = 0}]
    (hind : LinearIndependent ℝ
      (fun i : {i : ιe ⊕ ιi // c i x = 0} ↦ gradient (c i.val) x))
    (Λ : {i : ιe ⊕ ιi // c i x = 0} → ℝ) (Λ₀ : ℝ)
    (hΛ : (Λ, Λ₀) ≠ 0)
    (hsum : (∑ i, Λ i • (toDual ℝ E) (gradient (c i.1) x)) +
        Λ₀ • (toDual ℝ E) (gradient f x) = 0) :
    let η : ιe ⊕ ιi → ℝ := fun i ↦ if h : c i x = 0 then -Λ ⟨i, h⟩ / Λ₀ else 0
    gradient f x = ∑ i, η i • gradient (c i) x := by
  intro η
  let ιa := {i : ιe ⊕ ιi // c i x = 0}
  let v : ιa → E := fun i ↦ gradient (c i.1) x
  let f' : ιa → StrongDual ℝ E := fun i ↦ toDual ℝ E (v i)
  let φ' : StrongDual ℝ E := toDual ℝ E (gradient f x)
  have hsum' : (∑ i, Λ i • f' i) + Λ₀ • φ' = 0 := by
    simpa only [f', φ', v] using hsum
  have hindep : LinearIndependent ℝ f' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum0 : ∑ i, g i • v i = 0 := by
      apply (toDual ℝ E).injective
      rw [map_sum, map_zero]
      simpa only [map_smulₛₗ, starRingEnd_apply, star_trivial, f', v] using hg
    intro i
    exact (Fintype.linearIndependent_iff.mp hind g hsum0) i
  have hΛ0 : Λ₀ ≠ 0 := by
    intro h0
    apply hΛ
    rw [Prod.mk_eq_zero]
    refine ⟨?_, h0⟩
    ext i
    exact (Fintype.linearIndependent_iff.mp hindep Λ
      (by simpa only [h0, zero_smul, add_zero] using hsum')) i
  apply ext_inner_right ℝ
  intro w
  have happ : ∑ i, Λ i * inner ℝ (v i) w + Λ₀ * inner ℝ (gradient f x) w = 0 := by
    have happly := congrArg (fun L : StrongDual ℝ E ↦ L w) hsum'
    simpa only [add_apply, zero_apply, f', φ', sum_apply, smul_apply, toDual_apply_apply,
      smul_eq_mul, v] using happly
  have hdiv : inner ℝ (gradient f x) w = ∑ i, (-Λ i / Λ₀) * inner ℝ (v i) w := by
    have hrest : Λ₀ * inner ℝ (gradient f x) w = -∑ i, Λ i * inner ℝ (v i) w := by
      linarith only [happ]
    calc inner ℝ (gradient f x) w
        = (Λ₀ * inner ℝ (gradient f x) w) / Λ₀ := by rw [mul_div_cancel_left₀ _ hΛ0]
      _ = (-∑ i, Λ i * inner ℝ (v i) w) / Λ₀ := by rw [hrest]
      _ = ∑ i, (-Λ i / Λ₀) * inner ℝ (v i) w := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have := Classical.decPred fun i : ιe ⊕ ιi ↦ c i x = 0
  have hagree : ∑ i, η i * inner ℝ (gradient (c i) x) w =
      ∑ i : ιa, (-Λ i / Λ₀) * inner ℝ (v i) w := by
    have hmem (i : ιe ⊕ ιi) :
        i ∈ ({i | c i x = 0} : Set (ιe ⊕ ιi)).toFinset ↔ c i x = 0 := by
      simp
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        simp only [η, dite_eq_right ((hmem i).not.mp hi), zero_mul]),
      Finset.sum_subtype _ hmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [η, dite_eq_left i.2, v]
  rw [sum_inner]
  simp_rw [real_inner_smul_left]
  rw [hdiv]
  exact hagree.symm

/-- An inequality multiplier produced by the normalized Lagrange relation is nonnegative.
A negative value would be a linearized descent direction. -/
private theorem kkt_inequalityMultiplier_nonneg {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 1 f x) (hc : ∀ i, ContDiffAt ℝ 1 (c i) x)
    (hx : (∀ i, c (.inl i) x = 0) ∧ ∀ j, 0 ≤ c (.inr j) x)
    (hmin : IsLocalMinOn f {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y} x)
    (hind : LinearIndependent ℝ
      (fun i : {i : ιe ⊕ ιi // c i x = 0} ↦ gradient (c i.val) x))
    (Λ : {i : ιe ⊕ ιi // c i x = 0} → ℝ) (Λ₀ : ℝ)
    (η : ιe ⊕ ιi → ℝ)
    (hη : η = fun i ↦ if h : c i x = 0 then -Λ ⟨i, h⟩ / Λ₀ else 0)
    (hstat : gradient f x = ∑ i, η i • gradient (c i) x) :
    ∀ j, 0 ≤ η (.inr j) := by
  intro j
  by_contra hj
  have hj0 : η (.inr j) < 0 := lt_of_not_ge hj
  have hact : c (.inr j) x = 0 := by
    by_contra hne
    exact hj0.ne (by simp only [hη, dite_eq_right hne])
  have := Fintype.ofFinite {i : ιe ⊕ ιi // c i x = 0}
  have := Classical.decEq {i : ιe ⊕ ιi // c i x = 0}
  let ιa := {i : ιe ⊕ ιi // c i x = 0}
  let v : ιa → E := fun i ↦ gradient (c i.1) x
  let i0 : ιa := ⟨.inr j, hact⟩
  obtain ⟨d, hd⟩ := exists_inner_eq_of_linearIndependent hind (Pi.single i0 1)
  apply false_of_linearized_descent f c x d hf hc hx hmin hind
  · intro i
    have hne : (⟨.inl i, hx.1 i⟩ : ιa) ≠ i0 := by
      intro h
      exact Sum.inl_ne_inr (congrArg Subtype.val h)
    simpa only [Pi.single_eq_of_ne hne] using hd ⟨.inl i, hx.1 i⟩
  · intro k hk
    by_cases h : (⟨.inr k, hk⟩ : ιa) = i0
    · have h1 := hd ⟨.inr k, hk⟩
      rw [h, Pi.single_eq_same] at h1
      have hidx : Sum.inr k = i0.1 := congrArg Subtype.val h
      rw [hidx, h1]
      exact zero_le_one
    · have h0 : inner ℝ (gradient (c (.inr k)) x) d = 0 := by
        simpa only [Pi.single_eq_of_ne h] using hd ⟨.inr k, hk⟩
      exact h0.symm.le
  · rw [hstat, sum_inner]
    simp_rw [real_inner_smul_left]
    have hcoord : ∑ i, η i * inner ℝ (gradient (c i) x) d = η (.inr j) := by
      have := Classical.decPred fun i : ιe ⊕ ιi ↦ c i x = 0
      have hsub : ∑ i, η i * inner ℝ (gradient (c i) x) d =
          ∑ i : ιa, η i.1 * inner ℝ (v i) d := by
        have hmem (i : ιe ⊕ ιi) :
            i ∈ ({i | c i x = 0} : Set (ιe ⊕ ιi)).toFinset ↔ c i x = 0 := by
          simp
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
            simp only [hη, dite_eq_right ((hmem i).not.mp hi), zero_mul]),
          Finset.sum_subtype _ hmem]
      rw [hsub]
      simp only [v]
      rw [Fintype.sum_eq_single i0 (fun i hi ↦ by
        have h0 := hd i
        rw [Pi.single_eq_of_ne hi] at h0
        rw [h0, mul_zero])]
      have h1 := hd i0
      rw [Pi.single_eq_same] at h1
      rw [h1, mul_one]
    rw [hcoord]
    exact hj0

/-- **Gap 9.2.** First-order multiplier existence under linear independence of the
equality and active inequality gradients. Inequalities use the convention $c_i(x)\ge 0$.
The objective and the constraints are `C¹` near `x`. -/
theorem exists_kkt_multipliers {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 1 f x) (hc : ∀ i, ContDiffAt ℝ 1 (c i) x)
    (hx : (∀ i, c (.inl i) x = 0) ∧ ∀ j, 0 ≤ c (.inr j) x)
    (hmin : IsLocalMinOn f {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y} x)
    (hind : LinearIndependent ℝ
      (fun i : {i : ιe ⊕ ιi // c i x = 0} ↦ gradient (c i.val) x)) :
    ∃ η : ιe ⊕ ιi → ℝ,
      gradient f x = ∑ i, η i • gradient (c i) x ∧
      (∀ i : ιi, 0 ≤ η (.inr i)) ∧ ∀ i, η i * c i x = 0 := by
  have := Fintype.ofFinite {i : ιe ⊕ ιi // c i x = 0}
  let ιa := {i : ιe ⊕ ιi // c i x = 0}
  let v : ιa → E := fun i ↦ gradient (c i.1) x
  have hminA : IsLocalMinOn f {y | ∀ i : ιa, c i.1 y = c i.1 x} x :=
    isLocalMinOn_activeLevel f c x hc hx hmin
  let f' : ιa → StrongDual ℝ E := fun i ↦ toDual ℝ E (v i)
  let φ' : StrongDual ℝ E := toDual ℝ E (gradient f x)
  have hc' (i : ιa) : HasStrictFDerivAt (fun y ↦ c i.1 y) (f' i) x := by
    simpa only [f', toDual_gradient, v] using
      (hc i.1).hasStrictFDerivAt_fderiv one_ne_zero
  have hf' : HasStrictFDerivAt f φ' x := by
    simpa only [φ', toDual_gradient] using hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hextr : IsLocalExtrOn f {y | ∀ i : ιa, c i.1 y = c i.1 x} x := by
    simpa only [IsLocalExtrOn, IsExtrFilter, IsLocalMinOn] using Or.inl hminA
  obtain ⟨Λ, Λ₀, hΛ, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hc' hf'
  let η : ιe ⊕ ιi → ℝ := fun i ↦ if h : c i x = 0 then -Λ ⟨i, h⟩ / Λ₀ else 0
  have hstat : gradient f x = ∑ i, η i • gradient (c i) x :=
    exists_stationary_kktMultiplier f c x hind Λ Λ₀ hΛ
      (by simpa only [v, f', φ'] using hsum)
  have hsign : ∀ j, 0 ≤ η (.inr j) :=
    kkt_inequalityMultiplier_nonneg f c x hf hc hx hmin hind Λ Λ₀ η rfl hstat
  have hcomp : ∀ i, η i * c i x = 0 := by
    intro i
    by_cases hi : c i x = 0
    · simp only [hi, mul_zero]
    · simp only [η, dite_eq_right hi, zero_mul]
  exact ⟨η, hstat, hsign, hcomp⟩

/-- On the feasible set every term `η_i c_i` is nonnegative, so their sum is nonnegative. -/
private theorem sum_eta_mul_constraint_nonneg {E ιe ιi : Type*} [NormedAddCommGroup E]
    [Fintype ιe] [Fintype ιi] (c : ιe ⊕ ιi → E → ℝ) (η : ιe ⊕ ιi → ℝ) {y : E}
    (hη : ∀ j : ιi, 0 ≤ η (.inr j))
    (hy : (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y) :
    0 ≤ ∑ i, η i * c i y := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  cases i with
  | inl i => simp only [hy.1 i, mul_zero, le_rfl]
  | inr j => exact mul_nonneg (hη j) (hy.2 j)

/-- Complementarity and feasibility make every term `η_i c_i(x)` zero. -/
private theorem sum_eta_mul_constraint_eq_zero {E ιe ιi : Type*} [NormedAddCommGroup E]
    [Fintype ιe] [Fintype ιi] (c : ιe ⊕ ιi → E → ℝ) (η : ιe ⊕ ιi → ℝ) {x : E}
    (hx : ∀ i, c (.inl i) x = 0) (hmul : ∀ j : ιi, η (.inr j) * c (.inr j) x = 0) :
    ∑ i, η i * c i x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  cases i with
  | inl i => simp only [hx i, mul_zero]
  | inr j => exact hmul j

/-- Stationarity is the vanishing of the derivative of `y ↦ f y - ∑ η_i c_i y`. -/
private theorem fderiv_lagrange_eq_zero {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E) (η : ιe ⊕ ιi → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (c i) x)
    (hstat : gradient f x = ∑ i, η i • gradient (c i) x) :
    fderiv ℝ (fun y ↦ f y - ∑ i, η i * c i y) x = 0 := by
  have h2 : (2 : ℕ∞ω) ≠ 0 := by simp
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt h2
  have hc1 (i) : DifferentiableAt ℝ (c i) x := (hc i).differentiableAt h2
  have hmul (i) : fderiv ℝ (fun y ↦ η i * c i y) x = η i • fderiv ℝ (c i) x :=
    fderiv_const_mul (hc1 i) (η i)
  have hsumd : DifferentiableAt ℝ (fun y ↦ ∑ i, η i * c i y) x :=
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hc1 i).const_mul (η i)).hasFDerivAt).differentiableAt
  have hfd : fderiv ℝ f x = ∑ i, η i • fderiv ℝ (c i) x := by
    simpa only [map_sum, map_smulₛₗ, starRingEnd_apply, star_trivial, toDual_gradient] using
      congrArg (⇑(toDual ℝ E)) hstat
  rw [fderiv_fun_sub hf1 hsumd, fderiv_fun_sum fun i _ ↦ (hc1 i).const_mul (η i)]
  simp_rw [hmul]
  rw [hfd, sub_self]

/-- The first-order remainder, divided by the step length, tends to zero along a sequence. -/
private theorem tendsto_diffQuotient_sub_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x : E} {z : ℕ → E}
    (hg : HasFDerivAt g (fderiv ℝ g x) x) (hz : Tendsto z atTop (nhds x)) :
    Tendsto (fun n ↦ (g (z n) - g x) / ‖z n - x‖ -
        (fderiv ℝ g x) ((‖z n - x‖)⁻¹ • (z n - x))) atTop (nhds 0) := by
  have hrem : Tendsto (fun y ↦ ‖g y - g x - (fderiv ℝ g x) (y - x)‖ / ‖y - x‖)
      (nhds x) (nhds 0) := hg.isLittleO.norm_norm.tendsto_div_nhds_zero
  have hseq : Tendsto (fun n ↦ (g (z n) - g x - (fderiv ℝ g x) (z n - x)) / ‖z n - x‖)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (hrem.comp hz).congr fun n ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_norm]
  refine hseq.congr fun n ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

/-- A unit limit of normalized feasible steps lies in the critical cone. -/
private theorem critical_direction_of_feasible_seq {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x d0 : E) (η : ιe ⊕ ιi → ℝ) (z : ℕ → E)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (c i) x)
    (hx : ∀ i, c (.inl i) x = 0)
    (hη : ∀ j : ιi, 0 ≤ η (.inr j) ∧ η (.inr j) * c (.inr j) x = 0)
    (hstat : gradient f x = ∑ i, η i • gradient (c i) x)
    (hz : Tendsto z atTop (nhds x)) (hzS : ∀ n, (∀ i, c (.inl i) (z n) = 0) ∧
      ∀ j, 0 ≤ c (.inr j) (z n))
    (hzf : ∀ n, f (z n) ≤ f x)
    (hd : Tendsto (fun n ↦ (‖z n - x‖)⁻¹ • (z n - x)) atTop (nhds d0)) :
    (∀ i, fderiv ℝ (c (.inl i)) x d0 = 0) ∧
      ∀ j : ιi, c (.inr j) x = 0 → 0 ≤ fderiv ℝ (c (.inr j)) x d0 ∧
        (0 < η (.inr j) → fderiv ℝ (c (.inr j)) x d0 = 0) := by
  have h2 : (2 : ℕ∞ω) ≠ 0 := by simp
  have hslope (g : E → ℝ) (hg : HasFDerivAt g (fderiv ℝ g x) x) :
      Tendsto (fun n ↦ (g (z n) - g x) / ‖z n - x‖) atTop (nhds ((fderiv ℝ g x) d0)) := by
    have herr := tendsto_diffQuotient_sub_fderiv hg hz
    have hdir : Tendsto (fun n ↦ (fderiv ℝ g x) ((‖z n - x‖)⁻¹ • (z n - x))) atTop
        (nhds ((fderiv ℝ g x) d0)) :=
      (((fderiv ℝ g x).continuous.tendsto d0).comp hd).congr fun n ↦ by
        simp only [Function.comp_apply]
    simpa only [sub_add_cancel, zero_add] using herr.add hdir
  have hEq : ∀ i, fderiv ℝ (c (.inl i)) x d0 = 0 := by
    intro i
    have hg := ((hc (.inl i)).differentiableAt h2).hasFDerivAt
    have hzero : ∀ n, (c (.inl i) (z n) - c (.inl i) x) / ‖z n - x‖ = 0 := by
      intro n
      rw [(hzS n).1 i, hx i, sub_self, zero_div]
    exact tendsto_nhds_unique ((hslope _ hg).congr hzero) tendsto_const_nhds
  have hActive : ∀ j, c (.inr j) x = 0 → 0 ≤ fderiv ℝ (c (.inr j)) x d0 := by
    intro j hj
    have hg := ((hc (.inr j)).differentiableAt h2).hasFDerivAt
    have hnn : ∀ n, 0 ≤ (c (.inr j) (z n) - c (.inr j) x) / ‖z n - x‖ := by
      intro n
      have hnum : 0 ≤ c (.inr j) (z n) - c (.inr j) x := by simp only [hj, sub_zero, hzS n |>.2 j]
      exact div_nonneg hnum (norm_nonneg _)
    exact ge_of_tendsto' (hslope _ hg) hnn
  have hobj : (fderiv ℝ f x) d0 ≤ 0 := by
    have hg := (hf.differentiableAt h2).hasFDerivAt
    have hle : ∀ n, (f (z n) - f x) / ‖z n - x‖ ≤ 0 := by
      intro n
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hzf n)) (norm_nonneg _)
    exact le_of_tendsto' (hslope _ hg) hle
  have hnn_term : ∀ i, 0 ≤ η i * (fderiv ℝ (c i) x) d0 := by
    intro i
    cases i with
    | inl i => simp only [hEq i, mul_zero, le_rfl]
    | inr j =>
      by_cases hj : c (.inr j) x = 0
      · exact mul_nonneg (hη j).1 (hActive j hj)
      · have hη0 : η (.inr j) = 0 := (mul_eq_zero.mp (hη j).2).resolve_right hj
        simp only [hη0, zero_mul, le_rfl]
  have hsum0 : ∑ i, η i * (fderiv ℝ (c i) x) d0 = 0 := by
    have happly : (fderiv ℝ f x) d0 = ∑ i, η i * (fderiv ℝ (c i) x) d0 := by
      rw [← inner_gradient_left, hstat, sum_inner]
      simp_rw [real_inner_smul_left, inner_gradient_left]
    exact le_antisymm (happly ▸ hobj) (Finset.sum_nonneg fun i _ ↦ hnn_term i)
  have hterm : ∀ i, η i * (fderiv ℝ (c i) x) d0 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn_term i).mp hsum0 i (Finset.mem_univ _)
  refine ⟨hEq, fun j hj ↦ ⟨hActive j hj, fun hηpos ↦ ?_⟩⟩
  exact (mul_eq_zero.mp (hterm (.inr j))).resolve_left hηpos.ne'

/-- The second derivative is homogeneous of degree two. -/
private theorem iteratedFDeriv_two_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {z u : E} {r : ℝ} :
    iteratedFDeriv ℝ 2 L z (fun _ : Fin 2 ↦ r • u) =
      r ^ 2 * iteratedFDeriv ℝ 2 L z (fun _ : Fin 2 ↦ u) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, starRingEnd_apply,
    star_trivial, smul_eq_mul, pow_two] using
    (iteratedFDeriv ℝ 2 L z).map_smul_univ (fun _ : Fin 2 ↦ r) (fun _ ↦ u)

/-- With a vanishing derivative, the order-two Taylor formula is an integral of the Hessian. -/
private theorem lagrange_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (x v : E) (hfd : fderiv ℝ L x = 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (x + t • v)) :
    L (x + v) - L x =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedFDeriv ℝ 2 L (x + t • v) (fun _ : Fin 2 ↦ v) := by
  have hord : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1) L (x + t • v) := by
    intro t ht
    rw [hord]
    exact hseg t ht
  have hty := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hseg'
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hty
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hfd, zero_apply, smul_eq_mul,
    one_mul, add_zero] at hty
  rw [hty, add_sub_cancel_left]

/-- A positive Hessian at a unit vector makes the Lagrangian increase along nearby steps
pointing that way. -/
private theorem eventually_strict_increase_of_hessian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E → ℝ) {x d0 : E} {v : ℕ → E}
    (hL : ContDiffAt ℝ 2 L x) (hfd : fderiv ℝ L x = 0)
    (hv : Tendsto v atTop (nhds 0)) (hne : ∀ n, v n ≠ 0)
    (hd : Tendsto (fun n ↦ (‖v n‖)⁻¹ • v n) atTop (nhds d0))
    (hpos : 0 < iteratedFDeriv ℝ 2 L x (fun _ : Fin 2 ↦ d0)) :
    ∀ᶠ n in atTop, L x < L (x + v n) := by
  set Q : E → E → ℝ := fun z u ↦ iteratedFDeriv ℝ 2 L z (fun _ : Fin 2 ↦ u)
  have hjoint : ContinuousAt (fun p : E × E ↦ Q p.1 p.2) (x, d0) := by
    have hA : ContinuousAt (iteratedFDeriv ℝ 2 L) x :=
      hL.continuousAt_iteratedFDeriv (by simp)
    exact (hA.comp continuous_fst.continuousAt).eval
      (continuous_pi fun _ : Fin 2 ↦ continuous_snd).continuousAt
  have hpre : (fun p : E × E ↦ Q p.1 p.2) ⁻¹' Metric.ball (Q x d0) (Q x d0 / 2) ∈
      nhds (x, d0) := hjoint (Metric.ball_mem_nhds _ (half_pos hpos))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨εA, hεA, hAball⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨εB, hεB, hBball⟩ := Metric.mem_nhds_iff.mp hB
  have hnear := hL.eventually (by simp)
  obtain ⟨ε, hε, hεL⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hv_small : ∀ᶠ n in atTop, ‖v n‖ < min ε εA := by
    have hnorm : Tendsto (fun n ↦ ‖v n‖) atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mp hv
    exact hnorm.eventually (gt_mem_nhds (lt_min hε hεA))
  have hd_small : ∀ᶠ n in atTop, ‖(‖v n‖)⁻¹ • v n - d0‖ < εB := by
    have hnorm : Tendsto (fun n ↦ ‖(‖v n‖)⁻¹ • v n - d0‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hd)
    exact hnorm.eventually (gt_mem_nhds hεB)
  filter_upwards [hv_small, hd_small] with n hn hdn
  set d := (‖v n‖)⁻¹ • v n
  have ht : 0 < ‖v n‖ := norm_pos_iff.mpr (hne n)
  have hv_eq : v n = ‖v n‖ • d := by
    simp only [d, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (x + t • v n) := by
    intro t ht_mem
    apply hεL
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht_mem.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht_mem.2) (lt_min_iff.mp hn).1
  have hsub := lagrange_sub_eq_integral L x (v n) hfd hseg
  have hrew (t : ℝ) : (1 - t) * Q (x + t • v n) (v n) =
      ‖v n‖ ^ 2 * ((1 - t) * Q (x + t • v n) d) := by
    have hvfun : (fun _ : Fin 2 ↦ v n) = fun _ ↦ ‖v n‖ • d := by
      ext
      exact hv_eq
    have hvQ : Q (x + t • v n) (v n) = Q (x + t • v n) (‖v n‖ • d) := by
      simp only [Q, hvfun]
    have hscale : Q (x + t • v n) (‖v n‖ • d) =
        ‖v n‖ ^ 2 * Q (x + t • v n) d := by
      simp only [Q, iteratedFDeriv_two_const_smul]
    rw [hvQ, hscale]
    ring
  rw [← sub_pos, hsub, intervalIntegral.integral_congr fun t _ ↦ hrew t,
    intervalIntegral.integral_const_mul]
  refine mul_pos (pow_pos ht 2) ?_
  have hlower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Q x d0 / 2 < Q (x + s • v n) d := by
    have hballA : x + s • v n ∈ Metric.ball x εA := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs1) (lt_min_iff.mp hn).2
    have hdB : d ∈ Metric.ball d0 εB := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hdn
    have hmem := hAB (Set.mk_mem_prod (hAball hballA) (hBball hdB))
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hmem
    linarith
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · intro s hs
    have hball : x + s • v n ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) (lt_min_iff.mp hn).1
    have hCd : ContinuousAt (fun z ↦ Q z d) (x + s • v n) :=
      ((hεL _ hball).continuousAt_iteratedFDeriv (by simp)).eval continuousAt_const
    have hpath : ContinuousAt (fun s : ℝ ↦ x + s • v n) s :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hQcont : ContinuousAt (fun t : ℝ ↦ Q (x + t • v n) d) s :=
      ContinuousAt.comp' (f := fun t : ℝ ↦ x + t • v n) (x := s) hCd hpath
    exact ((continuous_const.continuousAt.sub continuousAt_id).mul
      hQcont).continuousWithinAt
  · intro s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2)
      ((half_pos hpos).trans (hlower s (le_of_lt hs.1) hs.2)).le
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    rw [sub_zero, one_mul]
    exact (half_pos hpos).trans (hlower 0 le_rfl zero_le_one)

/-- **Gap 9.2.** Positivity of the Lagrangian Hessian on the critical cone
suffices for strict constrained local optimality. The objective and the constraints are
`C²` near `x`. -/
theorem kkt_strict_local_min_of_hessian {E ιe ιi : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιe] [Fintype ιi]
    (f : E → ℝ) (c : ιe ⊕ ιi → E → ℝ) (x : E) (η : ιe ⊕ ιi → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (c i) x)
    (hx : (∀ i, c (.inl i) x = 0) ∧ (∀ j, 0 ≤ c (.inr j) x))
    (hstat : gradient f x = ∑ i, η i • gradient (c i) x)
    (hmul : ∀ i : ιi, 0 ≤ η (.inr i) ∧ η (.inr i) * c (.inr i) x = 0)
    (h₂ : ∀ w : E, w ≠ 0 →
      (∀ i, fderiv ℝ (c (.inl i)) x w = 0) →
      (∀ i : ιi, c (.inr i) x = 0 →
        0 ≤ fderiv ℝ (c (.inr i)) x w ∧
          (0 < η (.inr i) → fderiv ℝ (c (.inr i)) x w = 0)) →
      0 < iteratedFDeriv ℝ 2 (fun y ↦ f y - ∑ i, η i * c i y) x (fun _ ↦ w)) :
    ∀ᶠ y in nhdsWithin x {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y},
      y ≠ x → f x < f y := by
  set L : E → ℝ := fun y ↦ f y - ∑ i, η i * c i y
  set S := {y | (∀ i, c (.inl i) y = 0) ∧ ∀ j, 0 ≤ c (.inr j) y}
  have hLx : L x = f x := by
    simp only [L, sum_eta_mul_constraint_eq_zero c η hx.1 fun j ↦ (hmul j).2, sub_zero]
  have hLle : ∀ y ∈ S, L y ≤ f y := by
    intro y hy
    simpa only [L] using sub_le_self (f y)
      (sum_eta_mul_constraint_nonneg c η (fun j ↦ (hmul j).1) hy)
  have hfd := fderiv_lagrange_eq_zero f c x η hf hc hstat
  by_contra hbad
  have hfreq : ∃ᶠ y in nhdsWithin x S, y ≠ x ∧ f y ≤ f x := by
    simpa only [not_eventually, not_imp, not_lt] using hbad
  obtain ⟨y, hy, hp⟩ := exists_seq_forall_of_frequently hfreq
  have hmem : ∀ᶠ n in atTop, y n ∈ S := (tendsto_nhdsWithin_iff.mp hy).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  let z : ℕ → E := fun n ↦ y (n + N)
  have hzS : ∀ n, z n ∈ S := fun n ↦ hN _ (Nat.le_add_left _ _)
  have hz_nhds : Tendsto z atTop (nhds x) :=
    (tendsto_nhdsWithin_iff.mp hy).1.comp (tendsto_add_atTop_nat N)
  have hzne : ∀ n, z n ≠ x := fun n ↦ (hp (n + N)).1
  have hzf : ∀ n, f (z n) ≤ f x := fun n ↦ (hp (n + N)).2
  let d : ℕ → E := fun n ↦ (‖z n - x‖)⁻¹ • (z n - x)
  have hd1 : ∀ n, d n ∈ Metric.sphere (0 : E) 1 := by
    intro n
    have ht : 0 < ‖z n - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hzne n))
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    simp only [d, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  obtain ⟨d0, hd0, φ, hmono, hφ⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hd1
  have hd0ne : d0 ≠ 0 := by
    intro h
    rw [Metric.mem_sphere, h, dist_self] at hd0
    exact zero_ne_one hd0
  have hL : ContDiffAt ℝ 2 L x := by
    simpa only [L, smul_eq_mul] using
      ContDiffAt.sub hf
        (ContDiffAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hc i).const_smul (η i))
  let v : ℕ → E := fun n ↦ z (φ n) - x
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [v, Function.comp_apply, sub_self] using
      ((hz_nhds.comp hmono.tendsto_atTop).sub (tendsto_const_nhds (x := x)))
  have hzφ : Tendsto (fun n ↦ z (φ n)) atTop (nhds x) :=
    (hz_nhds.comp hmono.tendsto_atTop).congr fun n ↦ by simp only [Function.comp_apply]
  have hdφ : Tendsto (fun n ↦ (‖z (φ n) - x‖)⁻¹ • (z (φ n) - x)) atTop (nhds d0) :=
    hφ.congr fun n ↦ by simp only [Function.comp_apply, d]
  have hcone := critical_direction_of_feasible_seq f c x d0 η (fun n ↦ z (φ n)) hf hc
    hx.1 hmul hstat hzφ
    (fun n ↦ by simpa only [S, mem_ofPred] using hzS (φ n)) (fun n ↦ hzf (φ n)) hdφ
  have hpos : 0 < iteratedFDeriv ℝ 2 L x (fun _ ↦ d0) := by
    simpa only [L] using h₂ d0 hd0ne hcone.1 hcone.2
  have hfdL : fderiv ℝ L x = 0 := by simpa only [L] using hfd
  have hgt := eventually_strict_increase_of_hessian L hL hfdL hv
    (fun n ↦ sub_ne_zero.mpr (hzne (φ n))) hdφ hpos
  obtain ⟨n, hn⟩ := hgt.exists
  have hle : L (z (φ n)) ≤ L x := by
    rw [hLx]
    exact (hLle _ (hzS (φ n))).trans (hzf (φ n))
  have hvn : x + v n = z (φ n) := by simp only [v, add_sub_cancel]
  rw [hvn] at hn
  exact lt_irrefl _ (hn.trans_le hle)

section Proximal

variable {H : Type*} [NormedAddCommGroup H]

/-- An extended-valued objective has a convex epigraph over real heights. -/
def HasConvexEpigraph [Module ℝ H] (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The defining property of `HasConvexEpigraph`. -/
theorem hasConvexEpigraph_iff [Module ℝ H] {f : H → EReal} :
    HasConvexEpigraph f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  unfold HasConvexEpigraph
  exact Iff.rfl

/-- Proximity step of an extended-valued objective. The input step size is positive. -/
def IsProximalPoint (f : H → EReal) (t : ℝ) (x z : H) : Prop :=
  0 < t ∧
    ∀ y, f z + (‖z - x‖ ^ 2 / (2 * t) : ℝ) ≤ f y + (‖y - x‖ ^ 2 / (2 * t) : ℝ)

/-- The defining property of `IsProximalPoint`. -/
theorem isProximalPoint_iff {f : H → EReal} {t : ℝ} {x z : H} :
    IsProximalPoint f t x z ↔ 0 < t ∧
      ∀ y, f z + (‖z - x‖ ^ 2 / (2 * t) : ℝ) ≤ f y + (‖y - x‖ ^ 2 / (2 * t) : ℝ) := by
  unfold IsProximalPoint
  exact Iff.rfl

end Proximal

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Wolfe conditions along a descent direction. -/
def IsWolfeStep (f : H → ℝ) (x p : H) (c₁ c₂ a : ℝ) : Prop :=
  0 < a ∧ f (x + a • p) ≤ f x + c₁ * a * inner ℝ (gradient f x) p ∧
    c₂ * inner ℝ (gradient f x) p ≤ inner ℝ (gradient f (x + a • p)) p

/-- The defining property of `IsWolfeStep`. -/
theorem isWolfeStep_iff {f : H → ℝ} {x p : H} {c₁ c₂ a : ℝ} :
    IsWolfeStep f x p c₁ c₂ a ↔ 0 < a ∧
      f (x + a • p) ≤ f x + c₁ * a * inner ℝ (gradient f x) p ∧
      c₂ * inner ℝ (gradient f x) p ≤ inner ℝ (gradient f (x + a • p)) p := by
  unfold IsWolfeStep
  exact Iff.rfl

/-- **Gap 9.3.** Zoutendijk's summability bound for a sequence of Wolfe steps. -/
theorem summable_wolfe_gradient_sq {f : H → ℝ} (x p : ℕ → H) (a : ℕ → ℝ)
    {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (_h₁₂ : c₁ < c₂) (h₂ : c₂ < 1)
    (_hf : Differentiable ℝ f) (hbd : BddBelow (range f))
    (hLip : ∃ L, LipschitzWith L (gradient f))
    (hdescent : ∀ k, inner ℝ (gradient f (x k)) (p k) < 0)
    (hstep : ∀ k, x (k + 1) = x k + a k • p k ∧ IsWolfeStep f (x k) (p k) c₁ c₂ (a k)) :
    Summable (fun k ↦ (inner ℝ (gradient f (x k)) (p k) / ‖p k‖) ^ 2) := by
  -- Gap 9.3 gives differentiability and the usual ordering of Wolfe parameters.
  -- Once the steps and gradients are given, the estimates use only the two Wolfe inequalities.
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨m, hm⟩ := hbd
  let g := fun k ↦ inner ℝ (gradient f (x k)) (p k)
  let C := (L : ℝ) / (c₁ * (1 - c₂))
  have hc : 0 < c₁ * (1 - c₂) := mul_pos h₁ (sub_pos.mpr h₂)
  have hC : 0 ≤ C := div_nonneg L.coe_nonneg hc.le
  have hbound (k : ℕ) : (g k / ‖p k‖) ^ 2 ≤ C * (f (x k) - f (x (k + 1))) := by
    obtain ⟨hx, ha, hdec, hcurv⟩ := hstep k
    rw [← hx] at hdec hcurv
    have hdist := hL.dist_le_mul (x (k + 1)) (x k)
    rw [dist_eq_norm, dist_eq_norm, hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha] at hdist
    rw [← hx] at hdist
    have hfdr : (1 - c₂) * (-g k) ≤ (L : ℝ) * a k * ‖p k‖ ^ 2 := calc
      _ ≤ inner ℝ (gradient f (x (k + 1)) - gradient f (x k)) (p k) := by
        rw [inner_sub_left]
        dsimp only [g]
        linarith only [hcurv]
      _ ≤ ‖gradient f (x (k + 1)) - gradient f (x k)‖ * ‖p k‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * (a k * ‖p k‖)) * ‖p k‖ :=
        mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = _ := by ring
    have hfp : c₁ * a k * (-g k) ≤ f (x k) - f (x (k + 1)) := by
      dsimp only [g]
      linarith only [hdec]
    have hp : 0 < ‖p k‖ := norm_pos_iff.mpr fun hp ↦ by
      have h := hdescent k
      rw [hp, inner_zero_right] at h
      exact lt_irrefl _ h
    dsimp only [C]
    rw [div_pow, div_le_iff₀ (pow_pos hp 2), mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]
    have hleft := mul_le_mul_of_nonneg_left hfdr
      (mul_nonneg h₁.le (neg_nonneg.mpr (hdescent k).le))
    have hright := mul_le_mul_of_nonneg_left hfp (mul_nonneg L.coe_nonneg (sq_nonneg ‖p k‖))
    nlinarith only [hleft, hright]
  refine summable_of_sum_range_le (c := C * (f (x 0) - m)) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, C * (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hbound k
    _ = C * (f (x 0) - f (x n)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ f (x k))]
    _ ≤ C * (f (x 0) - m) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hm (mem_range_self (x n))) _) hC

/-- The two Dennis–Moré ratios have equivalent limits once the tangent-model error is
negligible and the step length is compared to the two successive errors. -/
private theorem tendsto_dennisMore_ratios_iff
    (u v w r m : ℕ → ℝ) {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hu : ∀ k, 0 < u k) (hw : ∀ k, 0 < w k)
    (hv : ∀ k, 0 ≤ v k) (hr : ∀ k, 0 ≤ r k) (hm : ∀ k, 0 ≤ m k)
    (hprev : ∀ k, u k ≤ v k + w k) (hstep : ∀ k, w k ≤ u k + v k)
    (hforward : ∀ k, r k ≤ A * v k + m k) (hreverse : ∀ k, v k ≤ C * (r k + m k))
    (hM : Tendsto (fun k ↦ m k / u k) atTop (nhds 0)) :
    Tendsto (fun k ↦ v k / u k) atTop (nhds 0) ↔
      Tendsto (fun k ↦ r k / w k) atTop (nhds 0) := by
  constructor
  · intro h
    have hlim : Tendsto (fun k ↦ 2 * (A * (v k / u k) + m k / u k)) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using ((h.const_mul A).add hM).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (hr k) (hw k).le) ?_ hlim
    filter_upwards [(tendsto_order.1 h).2 _ (by norm_num : 0 < (1 / 2 : ℝ))] with k hk
    have hhalf := (div_lt_iff₀ (hu k)).mp hk
    have hden : u k ≤ 2 * w k := by linarith only [hprev k, hhalf]
    have hscale := mul_le_mul_of_nonneg_right hden
      (add_nonneg (mul_nonneg hA (div_nonneg (hv k) (hu k).le)) (div_nonneg (hm k) (hu k).le))
    rw [mul_add, ← mul_assoc, mul_comm (u k) A, mul_assoc A, mul_div_cancel₀ _ (hu k).ne',
      mul_div_cancel₀ _ (hu k).ne'] at hscale
    apply (div_le_iff₀ (hw k)).mpr
    exact (hforward k).trans (hscale.trans_eq (by ring))
  · intro h
    have hlim : Tendsto (fun k ↦ 2 * C * (r k / w k + m k / u k)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (h.add hM).const_mul (2 * C)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (hv k) (hu k).le) ?_ hlim
    have hδ : (0 : ℝ) < (1 / 2) / C := div_pos (by norm_num) hC
    filter_upwards [(tendsto_order.1 h).2 _ hδ] with k hk
    have hhalf := (lt_div_iff₀ hC).mp hk
    have hscaled := mul_le_mul_of_nonneg_left (hstep k) (div_nonneg (hr k) (hw k).le)
    rw [div_mul_cancel₀ _ (hw k).ne'] at hscaled
    have hb := mul_le_mul_of_nonneg_left (add_le_add hscaled (le_refl (m k))) hC.le
    have hvbound := (hreverse k).trans hb
    have hm' : m k / u k * u k = m k := div_mul_cancel₀ _ (hu k).ne'
    have hd := mul_le_mul_of_nonneg_right hhalf.le (hv k)
    apply (div_le_iff₀ (hu k)).mpr
    nlinarith only [hvbound, congrArg (C * ·) hm', hd]

/-- **Gap 9.5.** Dennis--Moré characterization of superlinear convergence for a
quasi-Newton recurrence near a zero of the gradient. The model operators `B k` need not be
invertible. -/
theorem tendsto_error_ratio_iff_dennisMore {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (x p : ℕ → H) (B : ℕ → H →L[ℝ] H) (z : H) (hz : gradient f z = 0)
    (hH : Function.Bijective (fderiv ℝ (gradient f) z))
    (hlim : Tendsto x atTop (nhds z)) (hne : ∀ k, x k ≠ z ∧ p k ≠ 0)
    (hstep : ∀ k, x (k + 1) = x k + p k ∧ B k (p k) = -gradient f (x k)) :
    Tendsto (fun k ↦ ‖x (k + 1) - z‖ / ‖x k - z‖) atTop (nhds 0) ↔
      Tendsto (fun k ↦ ‖B k (p k) - fderiv ℝ (gradient f) z (p k)‖ / ‖p k‖)
        atTop (nhds 0) := by
  let A := fderiv ℝ (gradient f) z
  let D := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hH.1) (LinearMap.range_eq_top.mpr hH.2)
  have hD : (D : H →L[ℝ] H) = A := ContinuousLinearEquiv.coe_ofBijective ..
  let C := ‖(D.symm : H →L[ℝ] H)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let d := fun k ↦ x k - z
  let e := fun k ↦ x (k + 1) - z
  let m := fun k ↦ gradient f (x k) - A (d k)
  let R := fun k ↦ B k (p k) - A (p k)
  have hgrad : ContDiff ℝ 1 (gradient f) := by
    have heq : gradient f = (InnerProductSpace.toDual ℝ H).symm ∘ fderiv ℝ f := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hderiv := (hgrad.differentiable (by norm_num) z).hasFDerivAt
  have hm : Tendsto (fun k ↦ ‖m k‖ / ‖d k‖) atTop (nhds 0) := by
    have h := (hderiv.isLittleO.comp_tendsto hlim).norm_norm
    have h' := (Asymptotics.isLittleO_iff_tendsto (fun k hk ↦
      (hne k).1 (sub_eq_zero.mp (norm_eq_zero.mp hk)) |>.elim)).mp h
    simpa only [m, d, A, Function.comp_apply, hz, sub_zero] using h'
  have hstep' (k : ℕ) : p k = e k - d k := by
    dsimp only [e, d]
    rw [(hstep k).1]
    abel
  have herror (k : ℕ) : R k = -(A (e k) + m k) := by
    simp only [R, m, d, e, (hstep k).1, (hstep k).2, map_sub, map_add]
    abel
  have hforward (k : ℕ) : ‖R k‖ ≤ ‖A‖ * ‖e k‖ + ‖m k‖ := by
    rw [herror, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) le_rfl)
  have hreverse (k : ℕ) : ‖e k‖ ≤ C * (‖R k‖ + ‖m k‖) := by
    have hsum : A (e k) = -(R k + m k) := by rw [herror]; abel
    have h := (D.symm : H →L[ℝ] H).le_opNorm (A (e k))
    have he : (D.symm : H →L[ℝ] H) (A (e k)) = e k := by
      rw [← hD, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, D.symm_apply_apply]
    rw [he, hsum, norm_neg] at h
    exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_add_le _ _)
      (norm_nonneg _) (by positivity))
  refine tendsto_dennisMore_ratios_iff (fun k ↦ ‖d k‖) (fun k ↦ ‖e k‖) (fun k ↦ ‖p k‖)
    (fun k ↦ ‖R k‖) (fun k ↦ ‖m k‖) hC (norm_nonneg A)
    (fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hne k).1))
    (fun k ↦ norm_pos_iff.mpr (hne k).2) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ?_ ?_ hforward hreverse hm
  · intro k
    have heq : d k = e k - p k := by rw [hstep']; abel
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  · exact fun k ↦ by rw [hstep', add_comm]; exact norm_sub_le _ _

/-- A Lipschitz gradient gives a quadratic bound on the affine model error. -/
theorem abs_gradientModel_error_le {f : H → ℝ} (hf : Differentiable ℝ f)
    {L : ℝ≥0} (hLip : LipschitzWith L (gradient f)) (x y : H) :
    |f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let e := fun s : ℝ ↦ f (x + s • d) - f x - s * inner ℝ (gradient f x) d
  have hd (s : ℝ) :
      HasDerivAt e (inner ℝ (gradient f (x + s • d) - gradient f x) d) s := by
    have hp := HasFDerivAt.hasDerivAt_comp_add_smul (hf (x + s • d)).hasFDerivAt
    simp only [← inner_gradient_left] at hp
    simpa only [e, inner_sub_left, one_mul, id_eq] using
      (hp.sub_const (f x)).fun_sub ((hasDerivAt_id s).mul_const (inner ℝ (gradient f x) d))
  have hnorm : ‖e 1 - e 0‖ ≤ ((L : ℝ) * ‖d‖ ^ 2) / 2 := by
    apply norm_sub_endpoints_le_half (fun s _ ↦ hd s)
    intro s hs
    have h := hLip.dist_le_mul (x + s • d) x
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1] at h
    calc
      _ ≤ ‖gradient f (x + s • d) - gradient f x‖ * ‖d‖ := norm_inner_le_norm _ _
      _ ≤ (L : ℝ) * (s * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring
  simp only [Real.norm_eq_abs, e, d, one_smul, one_mul, add_sub_cancel, zero_smul,
    add_zero, sub_self, zero_mul, sub_zero] at hnorm
  linarith only [hnorm]

/-- A gradient step with reciprocal smoothness trades objective error for squared distance. -/
theorem gradient_step_sub_le {f : H → ℝ} (hf : Differentiable ℝ f)
    (hcv : ConvexOn ℝ univ f) {L : ℝ≥0} (hL : 0 < L)
    (hLip : LipschitzWith L (gradient f)) (x y : H) :
    let p := x - ((L : ℝ)⁻¹) • gradient f x
    f p - f y ≤ (L : ℝ) / 2 * (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) := by
  let g := gradient f x
  let p := x - ((L : ℝ)⁻¹) • g
  have hl : (L : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hL.ne'
  have hmod := le_of_abs_le (abs_gradientModel_error_le hf hLip x p)
  have hcv' := hcv.inner_gradient_sub_le (hf x) y
  have hs : inner ℝ g (p - y) = inner ℝ g (p - x) - inner ℝ g (y - x) := by
    simp only [inner_sub_right]
    ring
  have hp₁ : x - y = (p - y) + (L : ℝ)⁻¹ • g := by
    dsimp only [p]
    abel
  have hp₂ : p - x = -((L : ℝ)⁻¹ • g) := by
    dsimp only [p]
    abel
  have he : (L : ℝ) / 2 * (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) =
      inner ℝ g (p - y) + (L : ℝ) / 2 * ‖p - x‖ ^ 2 := by
    rw [hp₁, hp₂, norm_add_sq_real, norm_neg, real_inner_smul_right,
      real_inner_comm g (p - y)]
    field_simp [hl]
    ring
  exact le_trans (by linarith only [hmod, hcv', hs]) he.ge

/-- **Gap 9.7.** The objective error of gradient descent at step $1/L$ is bounded
by the initial squared distance divided by the number of steps. -/
theorem gradientDescent_objective_error_le {f : H → ℝ} (hf : Differentiable ℝ f)
    (hcv : ConvexOn ℝ univ f) {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzWith L (gradient f))
    {x₀ z : H} (hz : ∀ y, f z ≤ f y) {k : ℕ} (hk : 0 < k) :
    let step := fun y ↦ y - ((L : ℝ)⁻¹) • gradient f y
    f (step^[k] x₀) - f z ≤ (L : ℝ) * ‖x₀ - z‖ ^ 2 / (2 * k) := by
  let step := fun y : H ↦ y - ((L : ℝ)⁻¹) • gradient f y
  let u := fun j : ℕ ↦ step^[j] x₀
  let q := fun j : ℕ ↦ f (u j) - f z
  let E := fun j : ℕ ↦ (L : ℝ) / 2 * ‖u j - z‖ ^ 2
  have hu (j : ℕ) : u (j + 1) = step (u j) := Function.iterate_succ_apply' ..
  have hw (j : ℕ) : q (j + 1) ≤ E j - E (j + 1) := by
    dsimp only [q, E]
    rw [hu j]
    have h := gradient_step_sub_le hf hcv hL hLip (u j) z
    linarith only [h]
  have hmono (j : ℕ) : q (j + 1) ≤ q j := by
    dsimp only [q]
    rw [hu j]
    have h := gradient_step_sub_le hf hcv hL hLip (u j) (u j)
    simp only [sub_self, norm_zero, zero_pow (n := 2) (by decide), zero_sub] at h
    have hnon := mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)
      (sq_nonneg ‖step (u j) - u j‖)
    linarith only [h, hnon]
  have hq (j : ℕ) : |q j| = q j := abs_of_nonneg (sub_nonneg.mpr (hz _))
  have htel (j : ℕ) : (j : ℝ) * |q j| ≤ E 0 - E j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hq j] at ih
      rw [Nat.cast_succ, hq (j + 1)]
      have hm := mul_le_mul_of_nonneg_left (hmono j) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))
      linarith only [hm, ih, hw j]
  have hE : 0 ≤ E k := by
    dsimp only [E]
    positivity
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := htel k
  rw [hq k] at h
  apply (le_div_iff₀ (mul_pos two_pos hk')).mpr
  have h0 : E 0 = (L : ℝ) / 2 * ‖x₀ - z‖ ^ 2 := rfl
  rw [h0] at h
  linarith only [h, hE]

/-- Membership in the affine span model for first-order methods. -/
def IsSpanFirstOrder (f : H → ℝ) (x : ℕ → H) : Prop :=
  ∀ k, x k - x 0 ∈ Submodule.span ℝ (range (fun j : Fin k ↦ gradient f (x j.val)))

/-- The defining property of `IsSpanFirstOrder`. -/
theorem isSpanFirstOrder_iff {f : H → ℝ} {x : ℕ → H} :
    IsSpanFirstOrder f x ↔
      ∀ k, x k - x 0 ∈ Submodule.span ℝ (range (fun j : Fin k ↦ gradient f (x j.val))) := by
  unfold IsSpanFirstOrder
  exact Iff.rfl

private theorem norm_sq_affine (a b : H) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  have hsq (c : ℝ) (v : H) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_add_sq_real, hsq (1 - t) a, hsq t b, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real]; ring
/-- A convex step toward a nonexpansive image is Fejér monotone about a fixed point. -/
private theorem norm_sq_kmStep_le {T : H → H} {D : Set H} (hLip : LipschitzOnWith 1 T D)
    {x p : H} (hx : x ∈ D) (hp : p ∈ D) (hTp : T p = p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • (T x - x) - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - t * (1 - t) * ‖T x - x‖ ^ 2 := by
  have hcomb : (1 - t) • (x - p) + t • (T x - p) = x + t • (T x - x) - p := by module
  have hdist : ‖T x - p‖ ≤ ‖x - p‖ := by
    simpa only [hTp, NNReal.coe_one, one_mul, dist_eq_norm] using hLip.dist_le_mul x hx p hp
  rw [← hcomb, norm_sq_affine, sub_sub_sub_cancel_right, norm_sub_rev x (T x)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2, ht.1, ht.2]
/-- The residual of a nonexpansive map does not increase along a convex step. -/
private theorem norm_kmResidual_le {T : H → H} {D : Set H} (hcv : Convex ℝ D)
    (hT : MapsTo T D D) (hLip : LipschitzOnWith 1 T D) {x : H} (hx : x ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • (T x - x) - T (x + t • (T x - x))‖ ≤ ‖x - T x‖ := by
  set x' := x + t • (T x - x)
  have hx' : x' ∈ D := hcv.add_smul_sub_mem hx (hT hx) ht
  have hdecomp : x' - T x' = (1 - t) • (x - T x) + (T x - T x') := by dsimp only [x']; module
  have hsub : x - x' = t • (x - T x) := by dsimp only [x']; module
  have hn : ‖(1 - t) • (x - T x)‖ = (1 - t) * ‖x - T x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hTle : ‖T x - T x'‖ ≤ ‖x - x'‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hLip.dist_le_mul x hx x' hx'
  have hstep : ‖x - x'‖ = t * ‖x - T x‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by rw [hn]; linarith [hTle.trans_eq hstep])
/-- Antitone nonnegative sequences with summable weighted squares vanish if the weights diverge. -/
private theorem tendsto_zero_of_antitone_of_not_summable {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hb : Antitone b) (hb0 : ∀ k, 0 ≤ b k) (hsum : Summable fun k ↦ a k * b k ^ 2)
    (hdiv : ¬ Summable a) : Tendsto b atTop (nhds 0) := by
  have hL := tendsto_atTop_ciInf hb ⟨0, by rintro _ ⟨k, rfl⟩; exact hb0 k⟩
  set L := ⨅ k, b k
  by_contra hne
  have hsq (k) : L ^ 2 * a k ≤ a k * b k ^ 2 :=
    (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ge_of_tendsto' hL hb0) (hb.le_of_tendsto hL k) 2) (ha k)).trans_eq
      (mul_comm _ _)
  exact hdiv ((summable_mul_left_iff (pow_ne_zero 2 (fun h ↦ hne (h ▸ hL)))).mp
    (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (ha k)) hsq hsum))
private theorem tendsto_inner_sub_of_toWeakSpace {u : ℕ → H} {a v : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (nhds (toWeakSpace ℝ H a))) :
    Tendsto (fun n ↦ inner ℝ (u n - a) v) atTop (nhds 0) := by
  exact (by simpa only [InnerProductSpace.toDual_apply_apply, sub_self, ← inner_sub_right] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
        (InnerProductSpace.toDual ℝ H v)).sub (tendsto_const_nhds (x := inner ℝ v a)) :
    Tendsto (fun n ↦ inner ℝ v (u n - a)) atTop (nhds 0)).congr
    fun n ↦ real_inner_comm (u n - a) v
/-- A weak limit of a nonexpansive orbit with vanishing residual is a fixed point. -/
private theorem fixedPoint_of_tendsto_toWeakSpace_of_residual {T : H → H} {D : Set H}
    (hD : IsClosed D) (hcv : Convex ℝ D) (hLip : LipschitzOnWith 1 T D) {u : ℕ → H}
    (hu : ∀ n, u n ∈ D) (hres : Tendsto (fun n ↦ T (u n) - u n) atTop (nhds 0)) {z : H}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (nhds (toWeakSpace ℝ H z))) :
    z ∈ D ∧ T z = z := by
  have hclosed : IsClosed (toWeakSpace ℝ H '' D) := by
    rw [← hD.closure_eq, hcv.toWeakSpace_closure ℝ]; exact isClosed_closure
  obtain ⟨_, hz', heq⟩ := hclosed.mem_of_tendsto hweak
    (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hu n))
  have hzD : z ∈ D := (toWeakSpace ℝ H).injective heq ▸ hz'
  set d := z - T z; set r := fun n ↦ T (u n) - u n
  have hr : Tendsto r atTop (nhds 0) := by simpa only [r] using hres
  have hpt (n : ℕ) : (u n - z) + (r n + d) = T (u n) - T z := by dsimp only [d, r]; abel
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hbd (n : ℕ) : ‖u n - z‖ ≤ C + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add (hC _ (mem_range_self n)) le_rfl)
  have hr0 : Tendsto (fun n ↦ inner ℝ (u n - z) (r n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa only [Real.norm_eq_abs] using (abs_real_inner_le_norm (u n - z) (r n)).trans
        (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))) (by
      simpa only [norm_zero, mul_zero] using (hr.norm.const_mul (C + ‖z‖))))
  have hcross0 : Tendsto (fun n ↦ 2 * inner ℝ (u n - z) (r n + d)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using ((hr0.const_mul 2).add
      ((tendsto_inner_sub_of_toWeakSpace hweak).const_mul 2)).congr fun n ↦ by
        rw [← mul_add, ← inner_add_right]
  have hsq (n : ℕ) : ‖r n + d‖ ^ 2 + 2 * inner ℝ (u n - z) (r n + d) ≤ 0 := by
    have hle : ‖(u n - z) + (r n + d)‖ ≤ ‖u n - z‖ := by
      simpa only [hpt n, NNReal.coe_one, one_mul, dist_eq_norm] using
        hLip.dist_le_mul (u n) (hu n) z hzD
    linarith [norm_add_sq_real (u n - z) (r n + d), pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have hlim := ((hr.add (tendsto_const_nhds (x := d))).norm.pow 2).add hcross0
  exact ⟨hzD, (sub_eq_zero.mp (by simpa only [d] using norm_eq_zero.mp ((sq_eq_zero_iff).mp
    (le_antisymm (le_of_tendsto' (by simpa only [zero_add, add_zero] using hlim) hsq)
      (sq_nonneg ‖d‖))))).symm⟩
/-- Weak cluster points of an orbit with convergent squared distances coincide. -/
private theorem eq_of_weakCluster_of_tendsto_norm_sq {u : ℕ → H} {a b : H} {La Lb : ℝ}
    (ha : Tendsto (fun n ↦ ‖u n - a‖ ^ 2) atTop (nhds La))
    (hb : Tendsto (fun n ↦ ‖u n - b‖ ^ 2) atTop (nhds Lb)) {φ ψ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (hwa : Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (nhds (toWeakSpace ℝ H a)))
    (hwb : Tendsto (fun n ↦ toWeakSpace ℝ H (u (ψ n))) atTop (nhds (toWeakSpace ℝ H b))) :
    a = b := by
  have aux {c d : H} {Lc Ld : ℝ} {ρ : ℕ → ℕ}
      (hc : Tendsto (fun n ↦ ‖u n - c‖ ^ 2) atTop (nhds Lc))
      (hd : Tendsto (fun n ↦ ‖u n - d‖ ^ 2) atTop (nhds Ld)) (hρ : Tendsto ρ atTop atTop)
      (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u (ρ n))) atTop (nhds (toWeakSpace ℝ H c))) :
      Ld = Lc + ‖c - d‖ ^ 2 := tendsto_nhds_unique (hd.comp hρ) <| by
    simpa only [add_zero, mul_zero] using
      (((hc.comp hρ).add (tendsto_const_nhds (x := ‖c - d‖ ^ 2))).add
        ((tendsto_inner_sub_of_toWeakSpace (v := c - d) hw).const_mul 2)).congr fun n ↦ by
          simp only [Function.comp_apply]
          have hx : u (ρ n) - d = (u (ρ n) - c) + (c - d) := by abel
          rw [hx, norm_add_sq_real, add_right_comm]
  have hLb := aux ha hb hφ hwa
  have hLa := aux hb ha hψ hwb
  rw [norm_sub_rev] at hLa
  exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp (by linarith)))
/-- Orbit membership, residual vanishing, and convergence of squared distances to fixed points. -/
private theorem km_iterate_control (T : H → H) (D : Set H) (s : ℕ → ℝ) (x : ℕ → H)
    (hcv : Convex ℝ D) (hT : MapsTo T D D) (hLip : LipschitzOnWith 1 T D) (hx : x 0 ∈ D)
    (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (hsum : ¬ Summable fun k ↦ s k * (1 - s k))
    (hstep : ∀ k, x (k + 1) = x k + s k • (T (x k) - x k)) (p : H) (hp : p ∈ D)
    (hpT : T p = p) : (∀ k, x k ∈ D) ∧ Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) ∧
      (∀ k, ‖x k - p‖ ≤ ‖x 0 - p‖) ∧ ∀ q, q ∈ D → T q = q →
        Tendsto (fun k ↦ ‖x k - q‖ ^ 2) atTop (nhds (⨅ k, ‖x k - q‖ ^ 2)) := by
  have hmem : ∀ k, x k ∈ D := by
    intro k; induction k with
    | zero => exact hx
    | succ k ih => simpa only [hstep k] using hcv.add_smul_sub_mem ih (hT ih) (hs k)
  have hfejer {q : H} (hq : q ∈ D) (hqT : T q = q) (k : ℕ) : ‖x (k + 1) - q‖ ^ 2 ≤
      ‖x k - q‖ ^ 2 - s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2 := by
    simpa only [← hstep k] using norm_sq_kmStep_le hLip (hmem k) hq hqT (hs k)
  have ha (k : ℕ) : 0 ≤ s k * (1 - s k) := mul_nonneg (hs k).1 (sub_nonneg.mpr (hs k).2)
  have hdrop {q : H} (hq : q ∈ D) (hqT : T q = q) (k : ℕ) :
      ‖x (k + 1) - q‖ ^ 2 ≤ ‖x k - q‖ ^ 2 := by
    linarith [hfejer hq hqT k, mul_nonneg (ha k) (sq_nonneg ‖T (x k) - x k‖)]
  have hresLe (k : ℕ) : ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ := by
    have h := by simpa only [← hstep k] using norm_kmResidual_le hcv hT hLip (hmem k) (hs k)
    rwa [norm_sub_rev (x (k + 1)) (T (x (k + 1))), norm_sub_rev (x k) (T (x k))] at h
  have hsumsq : Summable fun k ↦ s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2 :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (ha k) (sq_nonneg _)) fun n ↦ by
      calc ∑ k ∈ Finset.range n, s k * (1 - s k) * ‖T (x k) - x k‖ ^ 2
          ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hfejer hp hpT k]
        _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
        _ ≤ ‖x 0 - p‖ ^ 2 := by linarith [sq_nonneg ‖x n - p‖]
  have hres : Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_antitone_of_not_summable ha
      (antitone_nat_of_succ_le hresLe) (fun _ ↦ norm_nonneg _) hsumsq hsum)
  have hball (k : ℕ) : ‖x k - p‖ ≤ ‖x 0 - p‖ :=
    (antitone_nat_of_succ_le fun j ↦ le_of_sq_le_sq (hdrop hp hpT j) (norm_nonneg (x j - p)))
      (Nat.zero_le k)
  exact ⟨hmem, hres, hball, fun q hq hqT ↦ tendsto_atTop_ciInf
    (antitone_nat_of_succ_le (hdrop hq hqT)) ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩⟩
/-- **Gap 9.12.** Krasnosel'skiĭ--Mann convergence for a closed convex invariant
set and a divergent relaxation budget. The limit is characterized by scalar products. -/
theorem exists_weakLimit_krasnoselskiiMann (T : H → H) (D : Set H) (s : ℕ → ℝ) (x : ℕ → H)
    (hD : IsClosed D) (hcv : Convex ℝ D) (hT : MapsTo T D D)
    (hLip : LipschitzOnWith 1 T D) (hfix : ∃ z ∈ D, T z = z) (hx : x 0 ∈ D)
    (hs : ∀ k, s k ∈ Icc (0 : ℝ) 1) (hsum : ¬ Summable fun k ↦ s k * (1 - s k))
    (hstep : ∀ k, x (k + 1) = x k + s k • (T (x k) - x k)) :
    ∃ z ∈ D, T z = z ∧
      Tendsto (fun k ↦ T (x k) - x k) atTop (nhds 0) ∧
      ∀ y, Tendsto (fun k ↦ inner ℝ y (x k)) atTop (nhds (inner ℝ y z)) := by
  obtain ⟨p, hp, hpT⟩ := hfix
  obtain ⟨hmem, hres, hball, hsq⟩ :=
    km_iterate_control T D s x hcv hT hLip hx hs hsum hstep p hp hpT
  have hK := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)) p ‖x 0 - p‖
  obtain ⟨-, ⟨z, -, rfl⟩, φ, hφ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    (x := fun n ↦ toWeakSpace ℝ H (x n)) fun n ↦ mem_image_of_mem _
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hball n))
  have hz := fixedPoint_of_tendsto_toWeakSpace_of_residual hD hcv hLip (fun n ↦ hmem (φ n))
    (hres.comp hφ.tendsto_atTop) hlim
  refine ⟨z, hz.1, hz.2, hres, fun y ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨-, ⟨z', -, rfl⟩, ψ, hψ, hlim'⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
    (x := fun n ↦ toWeakSpace ℝ H (x (ns n))) fun n ↦ mem_image_of_mem _
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hball (ns n)))
  have hidx := hns.comp hψ.tendsto_atTop
  have hz' := fixedPoint_of_tendsto_toWeakSpace_of_residual hD hcv hLip (fun n ↦ hmem (ns (ψ n)))
    (hres.comp hidx) hlim'
  have heq : z' = z := (eq_of_weakCluster_of_tendsto_norm_sq (hsq z hz.1 hz.2)
    (hsq z' hz'.1 hz'.2) hφ.tendsto_atTop hidx hlim hlim').symm
  have hy := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim')
    (InnerProductSpace.toDual ℝ H y)
  exact ⟨ψ, by simpa only [InnerProductSpace.toDual_apply_apply, heq] using hy⟩

/-- **Gap 9.9.** Accelerated proximal gradient converges at the inverse-square
objective rate. The proximal objective retains its extended-valued domain. -/
theorem fista_objective_le {f : H → ℝ} {g : H → EReal}
    (hf : Differentiable ℝ f) (hcv : ConvexOn ℝ univ f) (hg : HasConvexEpigraph g)
    (hclosed : IsClosed {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hproper : ∀ y, g y ≠ ⊥)
    {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzWith L (gradient f))
    (x y : ℕ → H) (t : ℕ → ℝ) (z : H) (hfinite : g z ≠ ⊤)
    (hz : ∀ v, (f z : EReal) + g z ≤ (f v : EReal) + g v)
    (hy : y 0 = x 0) (ht : t 0 = 1)
    (h : ∀ k,
      IsProximalPoint g (L : ℝ)⁻¹ (y k - (L : ℝ)⁻¹ • gradient f (y k)) (x (k + 1)) ∧
      t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) :
    ∀ k : ℕ, 0 < k → (f (x k) : EReal) + g (x k) ≤
      ((f z : EReal) + g z) + (2 * (L : ℝ) * ‖x 0 - z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 : ℝ) := by
  sorry

/-- **Gap 9.14.** A full Newton step lies in the domain of a closed self-concordant
function when its decrement is less than the reciprocal self-concordance constant. -/
theorem newton_mem_and_decrement_le_of_selfConcordance
    {f : H → ℝ} {U : Set H} (hU : IsOpen U) (hcv : ConvexOn ℝ U f)
    (hclosed : IsClosed {p : H × ℝ | p.1 ∈ U ∧ f p.1 ≤ p.2})
    (hf : ContDiffOn ℝ 3 f U) {M : ℝ} (hM : 0 < M)
    (Hess : H → H ≃L[ℝ] H)
    (hHess : ∀ x ∈ U, HasFDerivAt (gradient f) (Hess x : H →L[ℝ] H) x)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < inner ℝ v (Hess x v))
    (hsc : ∀ x ∈ U, ∀ v,
      |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)| ≤ 2 * M * (inner ℝ v (Hess x v)) ^ (3 / 2 : ℝ))
    {x : H} (hx : x ∈ U) :
    let dec := fun x ↦ Real.sqrt (inner ℝ (gradient f x) ((Hess x).symm (gradient f x)))
    let next := x - (Hess x).symm (gradient f x)
    M * dec x < 1 → next ∈ U ∧ dec next ≤ M * dec x ^ 2 / (1 - M * dec x) ^ 2 := by
  sorry

end Hilbert

/-- **Gap 9.8.** A smooth convex quadratic witness for the first-order span lower
bound in dimension at least $2k+1$. -/
theorem exists_firstOrder_lowerBound {n k : ℕ} (hk : 0 < k) (hn : 2 * k + 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : ℝ≥0} (hL : 0 < L) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)),
      z ≠ x₀ ∧ ConvexOn ℝ univ f ∧ ContDiff ℝ ∞ f ∧ LipschitzWith L (gradient f) ∧
      (∀ y, f z ≤ f y) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x₀ → IsSpanFirstOrder f x →
        3 * (L : ℝ) * ‖x₀ - z‖ ^ 2 / (32 * ((k : ℝ) + 1) ^ 2) ≤ f (x k) - f z ∧
        ‖x₀ - z‖ ^ 2 / 8 ≤ ‖x k - z‖ ^ 2 := by
  sorry

/-- **Gap 9.13.** Ergodic primal-dual gap for the extrapolated primal-dual
hybrid gradient scheme. The objective functions in this version are finite-valued. -/
theorem primalDualHybridGradient_gap_le {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (K : H →L[ℝ] J) (g : H → ℝ) (fstar : J → ℝ)
    (hg : ConvexOn ℝ univ g) (hf : ConvexOn ℝ univ fstar)
    (x : ℕ → H) (y : ℕ → J) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hbound : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (hstep : ∀ k,
      IsProximalPoint (fun v ↦ (g v : EReal)) τ (x k - τ • K.adjoint (y k)) (x (k + 1)) ∧
      IsProximalPoint (fun v ↦ (fstar v : EReal)) σ
        (y k + σ • K ((2 : ℝ) • x (k + 1) - x k)) (y (k + 1)))
    {k : ℕ} (hk : 0 < k) (v : H) (w : J) :
    let X := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, x (j + 1)
    let Y := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, y (j + 1)
    let L := fun x y ↦ inner ℝ y (K x) - fstar y + g x
    L X w - L v Y ≤ (‖v - x 0‖ ^ 2 / τ + ‖w - y 0‖ ^ 2 / σ) / k := by
  sorry

/-- Finite Kantorovich duality with primal and dual attainment for probability vectors.
Nonnegative marginals may have zero coordinates. This is the real-vector form of TauCeti's
`TauCeti.exists_cost_eq_finiteDualValue`. -/
theorem exists_optimal_transport_and_potentials_of_sum_eq_one {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ha₁ : ∑ i, a i = 1) (hb₁ : ∑ j, b j = 1) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      (∑ i, ∑ j, C i j * P i j) = (∑ i, f i * a i) + (∑ j, g j * b j) := by
  let μ : PMF (Fin m) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (a i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha i, ha₁, ENNReal.ofReal_one])
  let ν : PMF (Fin n) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (b j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hb j, hb₁, ENNReal.ofReal_one])
  have hμ (i : Fin m) : (μ i).toReal = a i := ENNReal.toReal_ofReal (ha i)
  have hν (j : Fin n) : (ν j).toReal = b j := ENNReal.toReal_ofReal (hb j)
  obtain ⟨A, φ, ψ, -, hfeas, hcost⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue (fun q ↦ C q.1 q.2) μ ν
  refine ⟨fun i j ↦ A.toRealFun (i, j), φ, ψ, fun i j ↦ A.toRealFun_nonneg _,
    fun i ↦ (A.sum_toRealFun_row i).trans (hμ i), fun j ↦ (A.sum_toRealFun_col j).trans (hν j),
    hfeas, ?_⟩
  rw [TauCeti.TransportMatrix.cost_def, TauCeti.finiteDualValue_def, Fintype.sum_prod_type]
    at hcost
  simpa only [hμ, hν, mul_comm (a _), mul_comm (b _)] using hcost

/-- Finite Kantorovich duality with primal and dual attainment (synopsis 9.16) for nonnegative
real marginals of equal total mass. Nonnegative marginals may have zero coordinates. For total
mass zero the plan is zero. -/
theorem exists_optimal_transport_and_potentials {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hab : ∑ i, a i = ∑ j, b j) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      (∑ i, ∑ j, C i j * P i j) = (∑ i, f i * a i) + (∑ j, g j * b j) := by
  set s := ∑ i, a i with hs
  rcases (Finset.sum_nonneg fun i _ ↦ ha i : 0 ≤ s).eq_or_lt with h0 | hpos
  · have ha0 (i : Fin m) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ha i).mp h0.symm i (Finset.mem_univ i)
    have hb0 (j : Fin n) : b j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hb j).mp (hab ▸ h0.symm) j (Finset.mem_univ j)
    refine ⟨0, fun i ↦ -∑ j, |C i j|, 0, fun _ _ ↦ le_rfl, fun i ↦ by simp [ha0],
      fun j ↦ by simp [hb0], fun i j ↦ ?_, by simp [ha0, hb0]⟩
    have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (C i j)) (Finset.mem_univ j)
    simp only [Pi.zero_apply, add_zero]
    linarith only [hle, neg_abs_le (C i j)]
  · have hs0 : s ≠ 0 := hpos.ne'
    obtain ⟨P, f, g, hP, hrow, hcol, hfg, hcost⟩ :=
      exists_optimal_transport_and_potentials_of_sum_eq_one (fun i ↦ a i / s) (fun j ↦ b j / s)
        C (fun i ↦ div_nonneg (ha i) hpos.le) (fun j ↦ div_nonneg (hb j) hpos.le)
        (by rw [← Finset.sum_div]; exact div_self hs0)
        (by rw [← Finset.sum_div, ← hab]; exact div_self hs0)
    refine ⟨s • P, f, g, fun i j ↦ mul_nonneg hpos.le (hP i j), fun i ↦ ?_, fun j ↦ ?_, hfg, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i]
      field_simp
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hcol j]
      field_simp
    · have he : (∑ i, ∑ j, C i j * (s • P) i j) = s * ∑ i, ∑ j, C i j * P i j := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [he, hcost, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by field_simp

end NASC
