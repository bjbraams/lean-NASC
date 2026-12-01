/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Support.BestApproximation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IsLUB
import NASC.Support.LinearAlgebra
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Variational and mixed Galerkin methods

Banach inf-sup solvability, Fortin's criterion, quasi-optimality, Strang consistency,
energy quasi-optimality, Aubin--Nitsche duality, saddle point problems, and coercivity of the
symmetric interior penalty form. The Banach inf-sup proof uses Mathlib's
quotient norm and Hahn–Banach norming functional. A bilinear form on
`V × W` is a continuous linear map `A : V →L[ℝ] StrongDual ℝ W`, and `A v w` is its value.

## Main definitions

* `NASC.IsMixedSolution`: the two equations of a saddle point problem.
* `NASC.sipgForm`: the symmetric interior penalty quadratic form, written in terms of the
  broken gradient energy, the face fluxes and the jumps.

The mixed solvers use TauCeti's closed-range theorem and controlled lifting from a dual
inf-sup bound. A coercive quadratic energy has a minimizer by completeness, and its first
variation is taken using Mathlib's derivative theorem for local minima.

## Main results

* `NASC.bijective_iff_infSup_of_reflexive`: the Banach--Nečas--Babuška theorem.
* `NASC.norm_restrict_ge_of_fortin`: Fortin's criterion for the discrete inf-sup condition.
* `NASC.norm_galerkinError_le_of_infSup`: Babuška quasi-optimality, and
  `NASC.norm_galerkinError_le_of_infSup_hilbert` its Xu--Zikatanov improvement.
* `NASC.norm_galerkinError_le_strang`: Strang's lemma for inconsistent discrete forms.
* `NASC.galerkin_energy_error_le`: energy quasi-optimality of conforming Galerkin solutions.
* `NASC.norm_weak_galerkinError_le_of_dualApproximation`: the Aubin--Nitsche estimate.
* `NASC.existsUnique_mixedSolution_of_infSup`, `NASC.exists_mixed_quasi_optimal_constant`:
  Brezzi's saddle point theory.
* `NASC.half_add_le_sipgForm`: coercivity of the symmetric interior penalty form, from the
  weighted Cauchy--Schwarz inequality `NASC.sq_sum_inner_le_sum_mul_sum_div`.
-/

public section

noncomputable section

namespace NASC

open Set Filter
open scoped Topology
open scoped InnerProductSpace

open scoped NNReal in
/-- The Galerkin projection of a coercive operator is bounded, fixes its trial space,
and has zero value precisely when the projected residual vanishes. -/
theorem exists_coercive_galerkinProjection {𝕜 H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] [CompleteSpace V]
    {α : ℝ} (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ ‖inner 𝕜 v (A v)‖) :
    ∃ P : H →L[𝕜] H, (∀ x, P x ∈ V) ∧ (∀ x ∈ V, P x = x) ∧
      (∀ x, P x = 0 ↔ V.orthogonalProjectionOnto (A x) = 0) ∧ ‖P‖ ≤ ‖A‖ / α := by
  let Q := V.orthogonalProjectionOnto
  let G := Q.comp (A.comp V.subtypeL)
  have hcoer (v : V) : α * ‖v‖ ^ 2 ≤ ‖inner 𝕜 (G v) v‖ := by
    rw [norm_inner_symm (𝕜 := 𝕜) (G v), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      V.inner_orthogonalProjectionOnto_eq_of_mem_left v]
    exact hA v.val
  let c : ℝ≥0 := ⟨α, hα.le⟩
  -- The coercive isomorphism theorem applies to the orthogonal compression of A.
  have hu := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map G
    (show 0 < c from hα) (fun v ↦ by
      rw [mul_comm]
      exact hcoer v)
  obtain ⟨u, hu⟩ := hu
  let U := ContinuousLinearEquiv.unitsEquiv 𝕜 V u
  have hU : (U : V →L[𝕜] V) = G := hu
  let P := V.subtypeL.comp ((U.symm : V →L[𝕜] V).comp (Q.comp A))
  have hP (x : H) : P x = (U.symm (Q (A x))).val := rfl
  refine ⟨P, fun x ↦ (U.symm (Q (A x))).property, ?_, ?_, ?_⟩
  · intro x hx
    have he : Q (A x) = U ⟨x, hx⟩ :=
      congrArg (fun f : V →L[𝕜] V ↦ f ⟨x, hx⟩) hU.symm
    rw [hP, he, U.symm_apply_apply]
  · intro x
    have hzero : ((0 : V) : H) = 0 := rfl
    rw [hP, ← hzero, Subtype.coe_inj]
    constructor
    · intro hx
      exact U.symm.injective (hx.trans (U.symm.map_zero).symm)
    · intro hx
      simp only [Q, hx, map_zero]
  · refine P.opNorm_le_bound (div_nonneg (norm_nonneg _) hα.le) fun x ↦ ?_
    let y := U.symm (Q (A x))
    have hnorm : ‖G y‖ ≤ ‖A‖ * ‖x‖ := by
      have he : G y = Q (A x) := hU ▸ U.apply_symm_apply (Q (A x))
      rw [he]
      exact (V.norm_orthogonalProjectionOnto_apply_le _).trans (A.le_opNorm x)
    have he : ‖P x‖ = ‖y‖ := by rw [hP, Submodule.norm_coe]
    rw [he]
    by_cases hy : y = 0
    · rw [hy, norm_zero]
      positivity
    have hq := (hcoer y).trans (norm_inner_le_norm _ _)
    have hbound : α * ‖y‖ ≤ ‖G y‖ :=
      le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hq)
        (norm_pos_iff.mpr hy)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hα).mpr (hbound.trans hnorm)

section Banach

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Gap 18.1.** The Banach--Nečas--Babuška theorem. The inf-sup condition
is written as a uniform lower bound for the map to the test-space dual. The trial space is
a Banach space and the test space is reflexive (hence complete). -/
theorem bijective_iff_infSup_of_reflexive [CompleteSpace V]
    (A : V →L[ℝ] StrongDual ℝ W)
    (hW : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W)) :
    Function.Bijective A ↔
      (∃ α > (0 : ℝ), ∀ v, α * ‖v‖ ≤ ‖A v‖) ∧ (∀ w, (∀ v, A v w = 0) → w = 0) := by
  constructor
  · intro hA
    have h := (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz A).mp hA
    refine ⟨antilipschitzWith_iff_exists_mul_le_norm.mp h.2, ?_⟩
    intro w hw
    obtain ⟨f, hf⟩ := exists_dual_vector'' ℝ w
    obtain ⟨v, rfl⟩ := hA.2 f
    exact norm_eq_zero.mp (hf.2.symm.trans (hw v))
  · rintro ⟨hα, hsep⟩
    obtain ⟨K, hK⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := A)).mpr hα
    refine ⟨hK.injective, fun f ↦ ?_⟩
    by_contra hf
    let R := A.range
    have hR : IsClosed (R : Set (StrongDual ℝ W)) := hK.isClosed_range A.uniformContinuous
    have hfR : f ∉ R := hf
    have hq : ‖R.mkQL f‖ ≠ 0 := fun h ↦ hfR (by
      have hm := (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure
        (S := R.toAddSubgroup) (m := f)).mp h
      simpa only [Submodule.coe_toAddSubgroup, hR.closure_eq, SetLike.mem_coe] using hm)
    obtain ⟨g, hg⟩ := exists_dual_vector'' ℝ (R.mkQL f)
    obtain ⟨w, hw⟩ := hW (g.comp R.mkQL)
    have hzero : w = 0 := hsep w fun v ↦ by
      have hz : R.mkQL (A v) = 0 := by
        exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨v, rfl⟩
      rw [← NormedSpace.dual_def, hw, ContinuousLinearMap.comp_apply, hz, map_zero]
    have hz : g (R.mkQL f) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← hw, hzero, map_zero, zero_apply]
    exact hq (hg.2.symm.trans hz)

/-- **Gap 18.2.** A Fortin map that preserves the pairing transfers the
continuous inf-sup lower bound to the discrete trial space. -/
theorem norm_restrict_ge_of_fortin (A : V →L[ℝ] StrongDual ℝ W)
    (X : Submodule ℝ V) (Y : Submodule ℝ W) (P : W →L[ℝ] Y)
    {α γ : ℝ} (hγ : 0 < γ) (hA : ∀ v, α * ‖v‖ ≤ ‖A v‖)
    (hP : ∀ w, γ * ‖P w‖ ≤ ‖w‖)
    (hfortin : ∀ (v : X) (w : W), A v.val (P w).val = A v.val w) :
    ∀ v : X, γ * α * ‖v‖ ≤ ‖(A v.val).comp Y.subtypeL‖ := by
  intro v
  let R := (A v.val).comp Y.subtypeL
  have hbound : ‖A v.val‖ ≤ ‖R‖ / γ := by
    refine (A v.val).opNorm_le_bound (div_nonneg R.opNorm_nonneg hγ.le) fun w ↦ ?_
    have hpair : R (P w) = A v.val w := hfortin v w
    rw [← hpair]
    have hw : ‖P w‖ ≤ ‖w‖ / γ := (le_div_iff₀ hγ).mpr (by simpa [mul_comm] using hP w)
    calc
      _ ≤ ‖R‖ * ‖P w‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖w‖ / γ) := mul_le_mul_of_nonneg_left hw R.opNorm_nonneg
      _ = _ := by ring
  have h := (hA v.val).trans hbound
  have hmul := (le_div_iff₀ hγ).mp h
  simpa only [R, Submodule.norm_coe, mul_left_comm, mul_comm, mul_assoc] using hmul

/-- Restriction to the discrete test space preserves the bilinear operator bound. -/
theorem norm_bilinear_restrict_le (A : V →L[ℝ] StrongDual ℝ W) (v : V) (Y : Submodule ℝ W) :
    ‖(A v).comp Y.subtypeL‖ ≤ ‖A‖ * ‖v‖ := by
  calc
    _ ≤ ‖A v‖ * ‖Y.subtypeL‖ := (A v).opNorm_comp_le _
    _ ≤ ‖A v‖ * 1 := mul_le_mul_of_nonneg_left Y.norm_subtypeL_le (A v).opNorm_nonneg
    _ = ‖A v‖ := mul_one _
    _ ≤ _ := A.le_opNorm v

/-- **Gap 18.3.** Babuška quasi-optimality for a discrete solution
satisfying Galerkin orthogonality. -/
theorem norm_galerkinError_le_of_infSup (A : V →L[ℝ] StrongDual ℝ W)
    (X : Submodule ℝ V) (Y : Submodule ℝ W) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v.val).comp Y.subtypeL‖)
    (u : V) (uh : X) (horth : ∀ w : Y, A (u - uh.val) w.val = 0) :
    ‖u - uh.val‖ ≤ (1 + ‖A‖ / α) * bestApproximationError (X : Set V) u := by
  let c : ℝ := 1 + ‖A‖ / α
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg A.opNorm_nonneg hα.le)
  have hpoint (v : X) : ‖u - uh.val‖ ≤ c * ‖u - v.val‖ := by
    have hr : (A (v - uh).val).comp Y.subtypeL = -((A (u - v.val)).comp Y.subtypeL) := by
      ext w
      have hz := horth w
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.coe_sub,
        map_sub, sub_apply, neg_apply] at hz ⊢
      linarith only [hz]
    have hstab' := hstab (v - uh)
    have hrnorm : ‖(A (v - uh).val).comp Y.subtypeL‖ =
        ‖(A (u - v.val)).comp Y.subtypeL‖ := by
      rw [hr]
      exact norm_neg ((A (u - v.val)).comp Y.subtypeL)
    rw [hrnorm, ← Submodule.norm_coe, Submodule.coe_sub] at hstab'
    have hv : ‖v.val - uh.val‖ ≤ ‖A‖ / α * ‖u - v.val‖ := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hα).mpr (by
        simpa only [mul_comm ‖v.val - uh.val‖] using
          hstab'.trans (norm_bilinear_restrict_le A (u - v.val) Y))
    calc
      _ ≤ ‖u - v.val‖ + ‖v.val - uh.val‖ := by
        simpa only [dist_eq_norm] using dist_triangle u v.val uh.val
      _ ≤ ‖u - v.val‖ + (‖A‖ / α) * ‖u - v.val‖ := add_le_add_right hv _
      _ = _ := by dsimp only [c]; ring
  rw [bestApproximationError_def, mul_comm (1 + ‖A‖ / α)]
  apply (div_le_iff₀ hc).mp
  refine le_csInf ⟨‖u - 0‖, ⟨0, X.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (div_le_iff₀ hc).mpr (by
    simpa only [mul_comm ‖u - v‖] using hpoint ⟨v, hv⟩)

/-- If a vector is made orthogonal to a nonzero vector (e) by subtracting its component on
the line through (e), the product of the two norms is bounded by `‖p‖ * ‖e + p‖`. -/
theorem norm_sub_inner_div_smul_mul_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e p : H} (he : e ≠ 0) :
    ‖p - (inner ℝ e p / ‖e‖ ^ 2) • e‖ * ‖e‖ ≤ ‖p‖ * ‖e + p‖ := by
  set c := inner ℝ e p
  have hn : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr he)
  have horth : ‖p - (c / ‖e‖ ^ 2) • e‖ ^ 2 * ‖e‖ ^ 2 = ‖p‖ ^ 2 * ‖e‖ ^ 2 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm e p]
    field_simp
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, horth, norm_add_sq_real]
  nlinarith only [sq_nonneg (‖p‖ ^ 2 + c)]

/-- **Gap 18.3.** The inner-product trial-space improvement of the inf-sup
quasi-optimality factor (Xu--Zikatanov). Kato's identity `‖1 - P‖ = ‖P‖` for the Galerkin
projection holds in any inner-product space, so neither completeness nor an orthogonal
projection onto `X` is needed. The hypothesis `X ≠ ⊥` excludes the case `uh = 0`, where the
bound can fail. -/
theorem norm_galerkinError_le_of_infSup_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] StrongDual ℝ W)
    (X : Submodule ℝ H) (Y : Submodule ℝ W)
    (hn : X ≠ ⊥) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v.val).comp Y.subtypeL‖)
    (u : H) (uh : X) (horth : ∀ w : Y, A (u - uh.val) w.val = 0) :
    ‖u - uh.val‖ ≤ ‖A‖ / α * bestApproximationError (X : Set H) u := by
  let e := u - uh.val
  by_cases he : e = 0
  · have h : u - uh.val = 0 := he
    rw [h, norm_zero, bestApproximationError_eq_infDist]
    exact mul_nonneg (div_nonneg A.opNorm_nonneg hα.le) Metric.infDist_nonneg
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff X).mp hn
  have hxpos : 0 < ‖(⟨x, hx⟩ : X)‖ := norm_pos_iff.mpr (fun h ↦ hx₀ (congrArg Subtype.val h))
  have hA : α ≤ ‖A‖ :=
    le_of_mul_le_mul_right
      ((hstab ⟨x, hx⟩).trans (norm_bilinear_restrict_le A x Y)) hxpos
  have hc : 0 < ‖A‖ / α := div_pos (hα.trans_le hA) hα
  have hpoint (v : X) : ‖u - uh.val‖ ≤ (‖A‖ / α) * ‖u - v.val‖ := by
    let p := uh - v
    by_cases hp : p = 0
    · have hv : uh = v := sub_eq_zero.mp hp
      rw [hv]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hα).mpr hA)
    let c := inner ℝ e p.val / ‖e‖ ^ 2
    let w := p.val - c • e
    have hpair : (A w).comp Y.subtypeL = (A p.val).comp Y.subtypeL := by
      ext y
      have hy : A e y.val = 0 := horth y
      simp only [w, map_sub, map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        sub_apply, smul_apply, hy, smul_zero, sub_zero]
    have hpw : α * ‖p‖ ≤ ‖A‖ * ‖w‖ := by
      have hp' := hstab p
      rw [← hpair] at hp'
      exact hp'.trans (norm_bilinear_restrict_le A w Y)
    have hgeom : ‖w‖ * ‖e‖ ≤ ‖p‖ * ‖u - v.val‖ := by
      have hadd : e + p.val = u - v.val := by
        simp only [e, p, Submodule.coe_sub]
        abel
      simpa only [w, c, hadd, Submodule.norm_coe] using
        norm_sub_inner_div_smul_mul_norm_le (p := p.val) he
    have hmul : (α * ‖e‖) * ‖p‖ ≤ (‖A‖ * ‖u - v.val‖) * ‖p‖ := calc
      _ = (α * ‖p‖) * ‖e‖ := by ring
      _ ≤ (‖A‖ * ‖w‖) * ‖e‖ := mul_le_mul_of_nonneg_right hpw (norm_nonneg _)
      _ = ‖A‖ * (‖w‖ * ‖e‖) := mul_assoc _ _ _
      _ ≤ ‖A‖ * (‖p‖ * ‖u - v.val‖) := mul_le_mul_of_nonneg_left hgeom A.opNorm_nonneg
      _ = _ := by ring
    have hb := le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hp)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    simpa only [mul_comm α] using hb
  rw [bestApproximationError_def, mul_comm (‖A‖ / α)]
  apply (div_le_iff₀ hc).mp
  refine le_csInf ⟨‖u - 0‖, ⟨0, X.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (div_le_iff₀ hc).mpr (by
    simpa only [mul_comm ‖u - v‖] using hpoint ⟨v, hv⟩)

/-- **Gap 18.4.** An inconsistent discrete form is controlled by the
approximation error and the dual norm of its consistency defect. -/
theorem norm_galerkinError_le_strang (A : V →L[ℝ] StrongDual ℝ W)
    (X : Submodule ℝ V) (Y : Submodule ℝ W) (Ah : X →L[ℝ] StrongDual ℝ Y)
    {α : ℝ} (hα : 0 < α) (hstab : ∀ v : X, α * ‖v‖ ≤ ‖Ah v‖)
    (u : V) (uh : X) (f : StrongDual ℝ W) (fh : StrongDual ℝ Y)
    (hsol : A u = f) (hsh : Ah uh = fh) (v : X) :
    ‖u - uh.val‖ ≤ (1 + ‖A‖ / α) * ‖u - v.val‖ +
      ‖fh - f.comp Y.subtypeL + (A v.val).comp Y.subtypeL - Ah v‖ / α := by
  let D := fh - f.comp Y.subtypeL + (A v.val).comp Y.subtypeL - Ah v
  have hsplit : Ah (uh - v) = (A (u - v.val)).comp Y.subtypeL + D := by
    ext w
    simp only [D, ← hsol, ← hsh, ContinuousLinearMap.comp_apply, map_sub, sub_apply, add_apply]
    abel
  have hstab' : α * ‖uh.val - v.val‖ ≤ ‖A‖ * ‖u - v.val‖ + ‖D‖ := by
    have hs := hstab (uh - v)
    rw [hsplit, ← Submodule.norm_coe, Submodule.coe_sub] at hs
    exact hs.trans ((norm_add_le ((A (u - v.val)).comp Y.subtypeL) D).trans
      (add_le_add_left (norm_bilinear_restrict_le A (u - v.val) Y) _))
  have hv : ‖uh.val - v.val‖ ≤ (‖A‖ * ‖u - v.val‖ + ‖D‖) / α :=
    (le_div_iff₀ hα).mpr (by simpa only [mul_comm ‖uh.val - v.val‖] using hstab')
  calc
    ‖u - uh.val‖ ≤ ‖u - v.val‖ + ‖v.val - uh.val‖ := by
      simpa only [dist_eq_norm] using dist_triangle u v.val uh.val
    _ = ‖u - v.val‖ + ‖uh.val - v.val‖ := by rw [norm_sub_rev v.val uh.val]
    _ ≤ ‖u - v.val‖ + (‖A‖ * ‖u - v.val‖ + ‖D‖) / α := add_le_add_right hv _
    _ = _ := by rw [add_div]; ring

/-- **Gap 18.13.** Energy quasi-optimality for a conforming Galerkin approximation:
the Galerkin error has the least energy `A e e` (the squared energy norm) among all errors
`u - v` with `v` in the trial space. -/
theorem galerkin_energy_error_le (A : V →L[ℝ] StrongDual ℝ V)
    (hA : ∀ v w, A v w = A w v) (hpos : ∀ v, 0 ≤ A v v)
    (X : Submodule ℝ V) (u : V) (uh : X) (horth : ∀ w : X, A (u - uh.val) w.val = 0)
    (v : X) :
    A (u - uh.val) (u - uh.val) ≤ A (u - v.val) (u - v.val) := by
  let e := u - uh.val
  let w := uh - v
  have hsplit : u - v.val = e + w.val := by
    simp only [e, w, Submodule.coe_sub]
    abel
  have hew : A e w.val = 0 := horth w
  have hwe : A w.val e = 0 := (hA _ _).trans hew
  rw [hsplit]
  simp only [map_add, add_apply, hew, hwe, add_zero, zero_add]
  exact le_add_of_nonneg_right (hpos w.val)

/-- **Gap 18.14.** Aubin--Nitsche improvement from approximation of all dual
solutions for the weaker Hilbert-space norm. -/
theorem norm_weak_galerkinError_le_of_dualApproximation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : V →L[ℝ] StrongDual ℝ V) (J : V →L[ℝ] H) (X : Submodule ℝ V)
    (e : V) (horth : ∀ v : X, A e v.val = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdual : ∀ g : H, ∃ z : V, (∀ v, A v z = inner ℝ (J v) g) ∧
      ∃ w : X, ‖z - w.val‖ ≤ δ * ‖g‖) :
    ‖J e‖ ≤ ‖A‖ * δ * ‖e‖ := by
  by_cases he : ‖J e‖ = 0
  · rw [he]
    positivity
  have hp : 0 < ‖J e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  obtain ⟨z, hz, w, hw⟩ := hdual (J e)
  have hpair : A e (z - w.val) = ‖J e‖ ^ 2 := by
    rw [map_sub, horth, sub_zero, hz, real_inner_self_eq_norm_sq]
  have hbound : ‖J e‖ ^ 2 ≤ (‖A‖ * δ * ‖e‖) * ‖J e‖ :=
    calc
      _ = ‖A e (z - w.val)‖ := by rw [hpair, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖A e‖ * ‖z - w.val‖ := (A e).le_opNorm _
      _ ≤ (‖A‖ * ‖e‖) * (δ * ‖J e‖) :=
        mul_le_mul (A.le_opNorm e) hw (norm_nonneg _) (mul_nonneg A.opNorm_nonneg (norm_nonneg _))
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ hp).mp (by
    simpa only [← pow_two, mul_comm ‖J e‖ (‖A‖ * δ * ‖e‖)] using hbound)

/-- Equations for a mixed problem in the ambient spaces: `A u v + B v p = f v` for all
`v` and `B u q = g q` for all `q`. -/
def IsMixedSolution (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W)
    (f : StrongDual ℝ V) (g : StrongDual ℝ W) (u : V) (p : W) : Prop :=
  (∀ v, A u v + B v p = f v) ∧ ∀ q, B u q = g q

/-- The defining equations of `NASC.IsMixedSolution`. -/
theorem isMixedSolution_iff {A : V →L[ℝ] StrongDual ℝ V} {B : V →L[ℝ] StrongDual ℝ W}
    {f : StrongDual ℝ V} {g : StrongDual ℝ W} {u : V} {p : W} :
    IsMixedSolution A B f g u p ↔ (∀ v, A u v + B v p = f v) ∧ ∀ q, B u q = g q :=
  Iff.rfl

open scoped NNReal in
/-- An inf-sup bound for the transposed form gives a controlled lift of each right-hand side. -/
theorem exists_constraint_preimage_of_infSup [CompleteSpace V]
    (B : V →L[ℝ] StrongDual ℝ W)
    (hW : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W)) {β : ℝ} (hβ : 0 < β)
    (hB : ∀ q : W, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q).comp B‖)
    (g : StrongDual ℝ W) :
    ∃ v, B v = g ∧ ‖v‖ ≤ (2 / β) * ‖g‖ := by
  let k : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hk (l : StrongDual ℝ (StrongDual ℝ W)) : ‖l‖ ≤ k * ‖l.comp B‖ := by
    obtain ⟨q, rfl⟩ := hW l
    have hq := (NormedSpace.inclusionInDoubleDualLi ℝ (E := W)).norm_map q
    have hq' : ‖NormedSpace.inclusionInDoubleDual ℝ W q‖ = ‖q‖ := hq
    rw [hq']
    exact (le_inv_mul_iff₀ hβ).mpr (hB q)
  have hcoef : (k : ℝ) = β⁻¹ := rfl
  have hk' : (k : ℝ) < 2 / β := by
    rw [hcoef, inv_eq_one_div]
    exact div_lt_div_of_pos_right (by norm_num) hβ
  -- TauCeti gives the ball-image closure from the dual lower bound and a lift of controlled norm.
  exact B.exists_preimage_norm_le_of_mem_closure
    (B.mem_closure_image_closedBall_of_norm_le_norm_comp hk) hk' g

/-- A symmetric, coercive quadratic energy minus a continuous linear functional
attains its minimum on a real Banach space. -/
theorem exists_isMin_quadraticEnergy [CompleteSpace V] (A : V →L[ℝ] StrongDual ℝ V)
    (hS : ∀ x y, A x y = A y x) {α : ℝ} (hα : 0 < α)
    (hA : ∀ x, α * ‖x‖ ^ 2 ≤ A x x) (f : StrongDual ℝ V) :
    ∃ x, ∀ y, A x x / 2 - f x ≤ A y y / 2 - f y := by
  let φ (x : V) := A x x / 2 - f x
  have hφ : Continuous φ := ((A.continuous.clm_apply continuous_id).div_const _).sub f.continuous
  have hbod : BddBelow (range φ) := by
    refine ⟨-(‖f‖ ^ 2 / (2 * α)), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hf : f x ≤ ‖f‖ * ‖x‖ := (le_abs_self _).trans (f.le_opNorm x)
    rw [← neg_div, div_le_iff₀ (mul_pos (by norm_num) hα)]
    dsimp only [φ]
    nlinarith only [mul_le_mul_of_nonneg_left (hA x) hα.le,
      mul_le_mul_of_nonneg_left hf hα.le, sq_nonneg (α * ‖x‖ - ‖f‖)]
  let m := sInf (range φ)
  have hle (x : V) : m ≤ φ x := csInf_le hbod (mem_range_self x)
  have hgap (x y : V) : α / 4 * ‖x - y‖ ^ 2 ≤ φ x + φ y - 2 * m := by
    have hmid : φ x + φ y - 2 * φ ((1 / 2 : ℝ) • (x + y)) = A (x - y) (x - y) / 4 := by
      simp only [φ, map_smul, map_add, map_sub, add_apply, sub_apply, smul_apply,
        smul_eq_mul, hS y x]
      ring
    linarith only [hmid, hle ((1 / 2 : ℝ) • (x + y)), hA (x - y)]
  obtain ⟨s, _, hs, hsR⟩ := exists_seq_tendsto_sInf (range_nonempty φ) hbod
  choose x hx using hsR
  have hxlim : Tendsto (φ ∘ x) atTop (𝓝 m) := hs.congr fun i ↦ (hx i).symm
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hε' : 0 < α * ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hxlim.eventually_lt_const (lt_add_of_pos_right m hε'))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra! hij
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hij 2)
      (by positivity : 0 ≤ α / 4)
    have hi' : φ (x i) < m + α * ε ^ 2 / 8 := hN i hi
    have hj' : φ (x j) < m + α * ε ^ 2 / 8 := hN j hj
    linarith only [hgap (x i) (x j), hpow, hi', hj']
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have he := tendsto_nhds_unique ((hφ.tendsto y).comp hy) hxlim
  exact ⟨y, fun x ↦ he.trans_le (hle x)⟩

/-- The first variation of a symmetric coercive quadratic energy gives the
equation with the prescribed continuous linear functional. -/
theorem surjective_of_symmetric_coercive [CompleteSpace V]
    (A : V →L[ℝ] StrongDual ℝ V) (hS : ∀ x y, A x y = A y x)
    {α : ℝ} (hα : 0 < α) (hA : ∀ x, α * ‖x‖ ^ 2 ≤ A x x) : Function.Surjective A := by
  intro f
  obtain ⟨x, hx⟩ := exists_isMin_quadraticEnergy A hS hα hA f
  refine ⟨x, ContinuousLinearMap.ext fun y ↦ ?_⟩
  let p (t : ℝ) := A (x + t • y) (x + t • y) / 2 - f (x + t • y)
  let r := A x y - f y
  have hp (t : ℝ) : p t = p 0 + t * r + t ^ 2 * (A y y / 2) := by
    simp only [p, r, map_add, add_apply, map_smul,
      smul_apply, smul_eq_mul, hS y x]
    ring
  have hmin : IsLocalMin p 0 := Filter.Eventually.of_forall fun t ↦ by
    simpa only [p, zero_smul, add_zero] using hx (x + t • y)
  have hd : HasDerivAt p r 0 := by
    rw [funext hp]
    convert (((hasDerivAt_const (0 : ℝ) (p 0)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const r)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (A y y / 2))) using 1
    all_goals first | rfl | norm_num [id]
  -- The derivative of the one-variable variation vanishes at its minimum.
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)

/-- A Banach space with a continuous coercive bilinear form is reflexive. The symmetric part
is onto the dual, and symmetry then represents each bidual functional by evaluation. -/
theorem surjective_inclusionInDoubleDual_of_coerciveBilinear [CompleteSpace V]
    (A : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α)
    (hA : ∀ x, α * ‖x‖ ^ 2 ≤ A x x) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) := by
  let C := (1 / 2 : ℝ) • (A + A.flip)
  have hC (x y : V) : C x y = (A x y + A y x) / 2 := by
    simp only [C, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hsur : Function.Surjective C :=
    surjective_of_symmetric_coercive C (fun x y ↦ by rw [hC, hC, add_comm])
      hα fun x ↦ by simpa only [hC, add_self_div_two] using hA x
  intro f
  obtain ⟨x, hx⟩ := hsur (f.comp C)
  refine ⟨x, ContinuousLinearMap.ext fun l ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur l
  rw [NormedSpace.dual_def, hC y x, add_comm, ← hC, hx, ContinuousLinearMap.comp_apply]

/-- Coercivity gives the norm lower bound for the operator associated to a bilinear form. -/
theorem mul_norm_le_of_coercive_form (A : V →L[ℝ] StrongDual ℝ V) {α : ℝ}
    (hA : ∀ x, α * ‖x‖ ^ 2 ≤ A x x) (v : V) : α * ‖v‖ ≤ ‖A v‖ := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, mul_zero]
    exact norm_nonneg _
  have he : α * ‖v‖ * ‖v‖ ≤ ‖A v‖ * ‖v‖ := by
    rw [mul_assoc, ← pow_two]
    exact (hA v).trans ((le_abs_self _).trans ((A v).le_opNorm v))
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hv)

/-- A nonzero vector has positive energy under a coercive bilinear form. -/
theorem eq_zero_of_coercive_form_vanish (A : V →L[ℝ] StrongDual ℝ V) {α : ℝ}
    (hα : 0 < α) (hA : ∀ x, α * ‖x‖ ^ 2 ≤ A x x) (v : V) (hv : A v v = 0) : v = 0 := by
  by_contra hn
  exact (mul_pos hα (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge (hv ▸ hA v)

/-- Two solutions of the same mixed system coincide under kernel coercivity and inf-sup. -/
theorem eq_of_isMixedSolution (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ v, B v = 0 → α * ‖v‖ ^ 2 ≤ A v v)
    (hB : ∀ q : W, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q).comp B‖)
    {f : StrongDual ℝ V} {g : StrongDual ℝ W} {x y : V × W}
    (hx : IsMixedSolution A B f g x.1 x.2) (hy : IsMixedSolution A B f g y.1 y.2) : x = y := by
  let v := x.1 - y.1
  let q := x.2 - y.2
  have hv : B v = 0 := by
    ext w
    simp only [v, map_sub, sub_apply, hx.2 w, hy.2 w, sub_self, zero_apply]
  have he (w : V) : A v w + B w q = 0 := by
    simp only [v, q, map_sub, sub_apply]
    linarith only [hx.1 w, hy.1 w]
  have hA₀ : A v v = 0 := by simpa only [hv, zero_apply, add_zero] using he v
  have hv₀ : v = 0 := by
    by_contra hn
    exact (mul_pos hα (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge (hA₀ ▸ hA v hv)
  have hB₀ : (NormedSpace.inclusionInDoubleDual ℝ W q).comp B = 0 := by
    ext w
    simpa only [ContinuousLinearMap.comp_apply, NormedSpace.dual_def, hv₀, map_zero, zero_apply,
      zero_add] using he w
  have hq₀ : q = 0 := by
    have hh := hB q
    rw [hB₀, norm_zero] at hh
    by_contra hn
    exact (mul_pos hβ (norm_pos_iff.mpr hn)).not_ge hh
  exact Prod.ext (sub_eq_zero.mp hv₀) (sub_eq_zero.mp hq₀)

/-- **Gap 18.18.** Coercivity on the kernel and the constraint inf-sup condition
give unique saddle point solvability for a real Banach space `V` and a reflexive space `W`.
Reflexivity of `V` is not assumed: the two conditions imply it. -/
theorem existsUnique_mixedSolution_of_infSup [CompleteSpace V]
    (hW : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ v, B v = 0 → α * ‖v‖ ^ 2 ≤ A v v)
    (hB : ∀ q : W, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q).comp B‖)
    (f : StrongDual ℝ V) (g : StrongDual ℝ W) :
    ∃! up : V × W, IsMixedSolution A B f g up.1 up.2 := by
  let K := B.ker
  let _ : CompleteSpace K := B.isClosed_ker.completeSpace_coe
  let A₀ := ((A.comp K.subtypeL).flip.comp K.subtypeL).flip
  have hA₀ (v : K) : α * ‖v‖ ^ 2 ≤ A₀ v v :=
    hA v.val (LinearMap.mem_ker.mp v.property)
  have hK := surjective_inclusionInDoubleDual_of_coerciveBilinear A₀ hα hA₀
  have hA₀sur : Function.Surjective A₀ :=
    ((bijective_iff_infSup_of_reflexive A₀ hK).mpr
      ⟨⟨α, hα, fun v ↦ mul_norm_le_of_coercive_form A₀ hA₀ v⟩,
        fun v hv ↦ eq_zero_of_coercive_form_vanish A₀ hα hA₀ v (hv v)⟩).surjective
  have hBsur : Function.Surjective B := fun g' ↦
    let ⟨v, hv, _⟩ := exists_constraint_preimage_of_infSup B hW hβ hB g'
    ⟨v, hv⟩
  obtain ⟨u₀, hu₀⟩ := hBsur g
  obtain ⟨z, hz⟩ := hA₀sur ((f - A u₀).comp K.subtypeL)
  let u := u₀ + z.val
  have hu : B u = g := by
    have hzB : B z.val = 0 := z.prop
    rw [map_add, hu₀, hzB, add_zero]
  let l := f - A u
  have hl (v : V) (hv : v ∈ B.ker) : l v = 0 := by
    have he := congrArg (fun k : StrongDual ℝ K ↦ k ⟨v, hv⟩) hz
    have he' : A z.val v = f v - A u₀ v := he
    simp only [l, u, map_add, sub_apply, add_apply, he']
    abel
  have hclosed : IsClosed (B.range : Set (StrongDual ℝ W)) := by
    rw [LinearMap.range_eq_top.mpr hBsur, Submodule.top_coe]
    exact isClosed_univ
  -- The closed-range theorem identifies the annihilator of the constraint kernel.
  have hmem : l ∈ (ContinuousLinearMap.precomp ℝ B :
      StrongDual ℝ (StrongDual ℝ W) →L[ℝ] StrongDual ℝ V).range := by
    rw [B.range_precomp_eq_orthogonalBilin_ker hclosed]
    exact hl
  obtain ⟨ψ, hψ⟩ := hmem
  obtain ⟨p, hp⟩ := hW ψ
  have hup : IsMixedSolution A B f g u p := by
    refine ⟨fun v ↦ ?_, fun q ↦ congrArg (fun d : StrongDual ℝ W ↦ d q) hu⟩
    have he := congrArg (fun d : StrongDual ℝ V ↦ d v) hψ
    have he' : ψ (B v) = f v - A u v := he
    rw [← hp, NormedSpace.dual_def] at he'
    linarith only [he']
  refine ⟨⟨u, p⟩, hup, fun up hup' ↦ ?_⟩
  exact eq_of_isMixedSolution A B hα hβ hA hB hup' hup

/-- A bilinear form, evaluated on two vectors, is bounded by its operator norm. -/
theorem abs_bilinear_apply_le (A : V →L[ℝ] StrongDual ℝ W) (x : V) (y : W) :
    |A x y| ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
  ((A x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))

/-- Lift the constraint residual of a trial-space approximant and leave a kernel error. -/
private theorem exists_discrete_constraint_correction
    (B : V →L[ℝ] StrongDual ℝ W) (X : Submodule ℝ V) (Y : Submodule ℝ W)
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {β : ℝ} (hβ : 0 < β)
    (hinfsup : ∀ q : Y, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q.val).comp
      (B.comp X.subtypeL)‖) (u : V) (v uh : X)
    (hcon : ∀ q : Y, B (u - uh.val) q.val = 0) :
    ∃ z : X, ‖z‖ ≤ (2 / β) * (‖B‖ * ‖u - v.val‖) ∧
      ∀ q : Y, B (v - uh - z).val q.val = 0 := by
  let B₀ := ((B.comp X.subtypeL).flip.comp Y.subtypeL).flip
  have hB₀ (v : X) (q : Y) : B₀ v q = B v.val q.val := rfl
  have hYref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hinf₀ (q : Y) : β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ Y q).comp B₀‖ :=
    hinfsup q
  let g := -((B (u - v.val)).comp Y.subtypeL)
  have hg : ‖g‖ ≤ ‖B‖ * ‖u - v.val‖ := by
    have he : ‖g‖ = ‖(B (u - v.val)).comp Y.subtypeL‖ :=
      norm_neg ((B (u - v.val)).comp Y.subtypeL)
    rw [he]
    exact norm_bilinear_restrict_le B (u - v.val) Y
  obtain ⟨z, hz, hzbound⟩ := exists_constraint_preimage_of_infSup B₀ hYref hβ hinf₀ g
  refine ⟨z, hzbound.trans (mul_le_mul_of_nonneg_left hg (by positivity)), fun t ↦ ?_⟩
  have ht : B z.val t.val = -B (u - v.val) t.val := by
    have he := congrArg (fun f : StrongDual ℝ Y ↦ f t) hz
    simpa only [hB₀, g, neg_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      using he
  have hu : B (u - uh.val) t.val = 0 := hcon t
  simp only [Submodule.coe_sub, map_sub, sub_apply] at hu ⊢
  rw [ht, map_sub, sub_apply]
  linarith only [hu]

/-- Estimate the kernel part of a discrete primal error using coercivity and orthogonality. -/
private theorem mul_norm_mixed_kernel_error_le
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W) (X : Submodule ℝ V)
    {α : ℝ} (e : V) (η : W) (r z : X)
    (hker : α * ‖r‖ ^ 2 ≤ A r.val r.val)
    (he : A r.val r.val = -A e r.val - A z.val r.val - B r.val η) :
    α * ‖r‖ ≤ (‖A‖ + ‖B‖) * ((‖e‖ + ‖η‖) + ‖z‖) := by
  let M := ‖A‖ + ‖B‖
  let δ := ‖e‖ + ‖η‖
  have hM : 0 ≤ M := add_nonneg A.opNorm_nonneg B.opNorm_nonneg
  have hA_M : ‖A‖ ≤ M := le_add_of_nonneg_right B.opNorm_nonneg
  have hB_M : ‖B‖ ≤ M := le_add_of_nonneg_left A.opNorm_nonneg
  by_cases hr₀ : r = 0
  · rw [hr₀, norm_zero, mul_zero]
    exact mul_nonneg hM (add_nonneg (add_nonneg (norm_nonneg e) (norm_nonneg η)) (norm_nonneg z))
  have hAr := abs_bilinear_apply_le A e r.val
  have hAz := abs_bilinear_apply_le A z.val r.val
  have hBr := abs_bilinear_apply_le B r.val η
  rw [Submodule.norm_coe] at hAr hAz hBr
  rw [Submodule.norm_coe] at hAz
  have h₁ := (abs_le.mp hAr).1
  have h₂ := (abs_le.mp hAz).1
  have h₃ := (abs_le.mp hBr).1
  have hn : (‖A‖ * ‖e‖ * ‖r‖ + ‖A‖ * ‖z‖ * ‖r‖ +
      ‖B‖ * ‖r‖ * ‖η‖) ≤ (M * (δ + ‖z‖)) * ‖r‖ := by
    calc
      _ ≤ M * ‖e‖ * ‖r‖ + M * ‖z‖ * ‖r‖ + M * ‖r‖ * ‖η‖ := by gcongr
      _ = _ := by dsimp only [δ]; ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hr₀)
  nlinarith only [h₁, h₂, h₃, hker, he, hn]

/-- Test the multiplier error through the inf-sup bound and the first mixed equation. -/
private theorem mul_norm_mixed_multiplier_error_le
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W)
    (X : Submodule ℝ V) (Y : Submodule ℝ W) {β : ℝ}
    (hinfsup : ∀ q : Y, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q.val).comp
      (B.comp X.subtypeL)‖) (e : V) (η : W) (s : Y)
    (horth : ∀ t : X, A e t.val + B t.val (η + s.val) = 0) :
    β * ‖s‖ ≤ (‖A‖ + ‖B‖) * (‖e‖ + ‖η‖) := by
  let M := ‖A‖ + ‖B‖
  have hM : 0 ≤ M := add_nonneg A.opNorm_nonneg B.opNorm_nonneg
  have hA_M : ‖A‖ ≤ M := le_add_of_nonneg_right B.opNorm_nonneg
  have hB_M : ‖B‖ ≤ M := le_add_of_nonneg_left A.opNorm_nonneg
  let g' := (NormedSpace.inclusionInDoubleDual ℝ W s.val).comp (B.comp X.subtypeL)
  refine (hinfsup s).trans (g'.opNorm_le_bound (mul_nonneg hM (by positivity)) fun t ↦ ?_)
  have he := horth t
  rw [map_add] at he
  have hg' : g' t = -A e t.val - B t.val η := by
    dsimp only [g', ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, NormedSpace.dual_def]
    have he' : B t.val s.val = -A e t.val - B t.val η := by
      linarith only [he]
    exact he'
  have hnorm : ‖g' t‖ ≤ (‖A‖ * ‖e‖ + ‖B‖ * ‖η‖) * ‖t‖ := by
    rw [hg']
    have hA' := abs_bilinear_apply_le A e t.val
    have hB' := abs_bilinear_apply_le B t.val η
    simp only [Submodule.norm_coe] at hA' hB'
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_right_comm ‖B‖]
    exact add_le_add hA' hB'
  exact hnorm.trans (by rw [mul_add]; gcongr)

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- Combine the discrete velocity and multiplier estimates for one comparison pair. -/
private theorem norm_add_le_mixed_error_of_multiplier_bound
    {e : V} {η t : W} {β M cU δ : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hu : ‖e‖ ≤ cU * δ) (hδ₂ : ‖η‖ ≤ δ)
    (hms : β * ‖t‖ ≤ M * (‖e‖ + ‖η‖)) :
    ‖e‖ + ‖η + t‖ ≤ ((1 + cU) * (1 + M / β)) * δ := by
  have hps : ‖t‖ ≤ (M / β) * ((cU + 1) * δ) := by
    have he : ‖e‖ + ‖η‖ ≤ (cU + 1) * δ := by
      rw [add_mul, one_mul]
      exact add_le_add hu hδ₂
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hβ).mpr (hms.trans (mul_le_mul_of_nonneg_left he hM))
  calc
    _ ≤ cU * δ + (‖η‖ + ‖t‖) := add_le_add hu (norm_add_le _ _)
    _ ≤ cU * δ + (δ + (M / β) * ((cU + 1) * δ)) := add_le_add le_rfl (add_le_add hδ₂ hps)
    _ = _ := by ring

omit [NormedSpace ℝ V] in
/-- Bound the mixed velocity error by the approximation and constraint corrections. -/
private theorem norm_mixed_velocity_le_of_bounds {e z r : V} {α M cZ δ : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (he : ‖e‖ ≤ δ) (hzδ : ‖z‖ ≤ cZ * δ)
    (hmr : α * ‖r‖ ≤ M * (δ + ‖z‖)) :
    ‖e + z + r‖ ≤ ((1 + cZ) * (1 + M / α)) * δ := by
  have hru : ‖r‖ ≤ (M / α) * ((1 + cZ) * δ) := by
    have hz' : δ + ‖z‖ ≤ (1 + cZ) * δ := by rw [add_mul, one_mul]; exact add_le_add le_rfl hzδ
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hα).mpr (hmr.trans (mul_le_mul_of_nonneg_left hz' hM))
  calc
    _ ≤ ‖e‖ + ‖z‖ + ‖r‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ δ + cZ * δ + (M / α) * ((1 + cZ) * δ) := add_le_add (add_le_add he hzδ) hru
    _ = _ := by ring

/-- **Gap 18.19.** Uniform discrete saddle stability yields quasi-optimality with
constants independent of the discrete subspaces. -/
theorem exists_mixed_quasi_optimal_constant
    (A : V →L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] StrongDual ℝ W) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ C ≥ (0 : ℝ), ∀ (X : Submodule ℝ V) (Y : Submodule ℝ W)
      (_ : FiniteDimensional ℝ X) (_ : FiniteDimensional ℝ Y),
      (∀ v : X, (∀ q : Y, B v.val q.val = 0) → α * ‖v‖ ^ 2 ≤ A v.val v.val) →
      (∀ q : Y, β * ‖q‖ ≤ ‖(NormedSpace.inclusionInDoubleDual ℝ W q.val).comp
        (B.comp X.subtypeL)‖) →
      ∀ (u : V) (p : W) (uh : X) (ph : Y),
        (∀ v : X, A (u - uh.val) v.val + B v.val (p - ph.val) = 0) →
        (∀ q : Y, B (u - uh.val) q.val = 0) →
        ‖u - uh.val‖ + ‖p - ph.val‖ ≤ C *
          (bestApproximationError (X : Set V) u + bestApproximationError (Y : Set W) p) := by
  let M := ‖A‖ + ‖B‖
  let cZ := (2 / β) * M
  let cU := (1 + cZ) * (1 + M / α)
  let c := (1 + cU) * (1 + M / β)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hB_M : ‖B‖ ≤ M := le_add_of_nonneg_left A.opNorm_nonneg
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc.le, fun X Y hX hY hker hinfsup u p uh ph horth hcon ↦ ?_⟩
  let _ : FiniteDimensional ℝ X := hX
  let _ : FiniteDimensional ℝ Y := hY
  apply le_mul_add_bestApproximationError_of_forall _ _ ⟨0, X.zero_mem⟩ ⟨0, Y.zero_mem⟩ u p hc
  intro v hv q hq
  let δ := ‖u - v‖ + ‖p - q‖
  let v₀ : X := ⟨v, hv⟩
  obtain ⟨z, hz, hr⟩ := exists_discrete_constraint_correction B X Y hβ hinfsup u v₀ uh hcon
  have hzδ : ‖z‖ ≤ cZ * δ := by
    dsimp only [cZ]
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hB_M (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hM)
      (by positivity))
  let r := v₀ - uh - z
  let s : Y := ⟨q, hq⟩ - ph
  have hue : u - uh.val = (u - v) + z.val + r.val := by
    simp only [r, Submodule.coe_sub, v₀]
    abel
  have hpe : p - ph.val = (p - q) + s.val := by simp only [s, Submodule.coe_sub]; abel
  have ha : A r.val r.val =
      -(A (u - v) r.val) - A z.val r.val - B r.val (p - q) := by
    have he := horth r
    rw [hue, hpe] at he
    have hzero : B r.val s.val = 0 := hr s
    simp only [map_add, add_apply, hzero, add_zero] at he
    linarith only [he]
  have hmr : α * ‖r‖ ≤ M * (δ + ‖z‖) :=
    mul_norm_mixed_kernel_error_le A B X (u - v) (p - q) r z (hker r hr) ha
  have hu : ‖u - uh.val‖ ≤ cU * δ := by
    rw [hue]
    exact norm_mixed_velocity_le_of_bounds hα hM (le_add_of_nonneg_right (norm_nonneg _)) hzδ hmr
  have hms : β * ‖s‖ ≤ M * (‖u - uh.val‖ + ‖p - q‖) :=
    mul_norm_mixed_multiplier_error_le A B X Y hinfsup (u - uh.val) (p - q) s
      (fun t ↦ hpe ▸ horth t)
  rw [hpe]
  exact norm_add_le_mixed_error_of_multiplier_bound hβ hM hu
    (le_add_of_nonneg_left (norm_nonneg _)) hms

end Banach

section InteriorPenalty

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The symmetric interior penalty quadratic form `G - 2 ∑ ⟪aᵢ, jᵢ⟫ + η ∑ ‖jᵢ‖² / hᵢ`.
Here `G` is the broken gradient energy, `aᵢ` the face averages of the normal fluxes, `jᵢ`
the jumps, `hᵢ` the face sizes and `η` the penalty parameter. -/
def sipgForm (s : Finset ι) (h : ι → ℝ) (a j : ι → H) (G η : ℝ) : ℝ :=
  G - 2 * (∑ i ∈ s, inner ℝ (a i) (j i)) + η * ∑ i ∈ s, ‖j i‖ ^ 2 / h i

/-- The defining formula of `NASC.sipgForm`. -/
theorem sipgForm_def (s : Finset ι) (h : ι → ℝ) (a j : ι → H) (G η : ℝ) :
    sipgForm s h a j G η =
      G - 2 * (∑ i ∈ s, inner ℝ (a i) (j i)) + η * ∑ i ∈ s, ‖j i‖ ^ 2 / h i :=
  (rfl)

/-- **Gap 18.17.** The symmetric interior penalty quadratic form controls half of the
broken gradient energy plus the weighted jump norm under the inverse trace bound. -/
theorem half_add_le_sipgForm (s : Finset ι) (h : ι → ℝ) (hpos : ∀ i ∈ s, 0 < h i)
    (j a : ι → H) {c G η : ℝ} (hG : 0 ≤ G) (htrace : (∑ i ∈ s, h i * ‖a i‖ ^ 2) ≤ c ^ 2 * G)
    (hpen : 2 * c ^ 2 + 1 / 2 ≤ η) :
    (G + ∑ i ∈ s, ‖j i‖ ^ 2 / h i) / 2 ≤ sipgForm s h a j G η := by
  rw [sipgForm_def]
  set T := ∑ i ∈ s, ‖j i‖ ^ 2 / h i
  set S := ∑ i ∈ s, inner ℝ (a i) (j i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (hpos i hi).le
  have hs : S ^ 2 ≤ c ^ 2 * G * T :=
    (sq_sum_inner_le_sum_mul_sum_div s hpos a j).trans (mul_le_mul_of_nonneg_right htrace hT)
  have hm : 0 ≤ G / 2 + 2 * c ^ 2 * T := by positivity
  have hc : 2 * S ≤ G / 2 + 2 * c ^ 2 * T := by
    by_cases hS : S ≤ 0
    · linarith only [hS, hm]
    apply (sq_le_sq₀ (by linarith only [hS]) hm).mp
    nlinarith only [hs, sq_nonneg (G / 2 - 2 * c ^ 2 * T)]
  have hη := mul_le_mul_of_nonneg_right hpen hT
  linarith only [hc, hη]

end InteriorPenalty

end NASC
