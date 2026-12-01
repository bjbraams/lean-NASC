/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NASC.Support.Analysis
import TauCeti.Analysis.Convex.Differentiability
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
# Constrained optimization

Karush–Kuhn–Tucker multipliers and a second-order sufficient condition.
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

end NASC
