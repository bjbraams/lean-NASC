module

public import NASC.Support.BestApproximation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import NASC.Support.LinearAlgebra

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

open Set
open scoped InnerProductSpace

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
  sorry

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
  sorry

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
