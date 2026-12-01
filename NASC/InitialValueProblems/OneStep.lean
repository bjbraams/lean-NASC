/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import NASC.InitialValueProblems.Multistep

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# One-step methods for initial value problems

Euler polygons, variable-step convergence, Runge--Kutta stages and rooted trees, and collocation.
See section 14 of the gap catalogue. The Euler polygon limit uses Mathlib's Picard–Lindelöf
construction and mean-value estimate for Banach-valued curves. The multistep methods are
re-exported from `NASC.InitialValueProblems.Multistep`.

## Main definitions

* `NASC.RungeKuttaTableau`: the coefficients `(A, b, c)` of an `s`-stage method, with
  `RungeKuttaTableau.IsStageSolution` (the stage equations) and `RungeKuttaTableau.update`.
* `NASC.RungeKuttaTree`: rooted trees with ordered children, with `order`, `density`,
  `orderedWeight`, the elementary weights `stageWeight`, `weight` and the elementary
  differential `differential`.
* `NASC.RungeKuttaTableau.HasAutonomousOrder` in `NASC.InitialValueProblems.Order`:
  classical order on smooth autonomous problems.

## Main results

* `NASC.exists_eulerPolygon_uniform_limit`, `NASC.oneStep_final_error_le`.
* `NASC.RungeKuttaTableau.existsUnique_stages`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_simplifying`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_collocation`.
* `NASC.RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight` (Butcher) and
  `NASC.RungeKuttaTableau.exists_update_bSeries` in `NASC.InitialValueProblems.Order`.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial Asymptotics
open scoped Matrix Topology Interval NNReal

/-- A one-step error bound propagates across one nonnegative increment of the exponential
comparison bound. The offset is the ratio of the local error coefficient to the growth rate. -/
theorem step_error_le_exponential {e e' B a d a' : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (he : e ≤ B * (Real.exp a - 1))
    (hstep : e' ≤ (1 + d) * e + d * B) (ha' : a' = a + d) :
    e' ≤ B * (Real.exp a' - 1) := by
  have hrec : e' + B ≤ (1 + d) * (e + B) := by linarith only [hstep]
  have hshift : e + B ≤ B * Real.exp a := by linarith only [he]
  have hbound : e' + B ≤ B * Real.exp a' := calc
    _ ≤ (1 + d) * (e + B) := hrec
    _ ≤ (1 + d) * (B * Real.exp a) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ ≤ Real.exp d * (B * Real.exp a) :=
      mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp d)
        (mul_nonneg hB (Real.exp_pos _).le)
    _ = _ := by rw [ha', Real.exp_add]; ring
  linarith only [hbound]

/-- Mathlib's Picard fixed point is an integral curve taking values in the Picard ball. -/
private theorem exists_euler_limit_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {t₀ T : ℝ} {y₀ : E} {b M L : ℝ≥0}
    (hT : t₀ ≤ T)
    (hf : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (Icc t₀ T ×ˢ Metric.closedBall y₀ b))
    (hbd : ∀ t ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M)
    (hLip : ∀ t ∈ Icc t₀ T, ∀ x ∈ Metric.closedBall y₀ b, ∀ y ∈ Metric.closedBall y₀ b,
      ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hM : (M : ℝ) * (T - t₀) ≤ b) :
    ∃ u : ℝ → E, u t₀ = y₀ ∧
      (∀ t ∈ Icc t₀ T, u t ∈ Metric.closedBall y₀ b ∧
        HasDerivWithinAt u (f t (u t)) (Icc t₀ T) t) := by
  let t₀' : Icc t₀ T := ⟨t₀, le_rfl, hT⟩
  have hpl : IsPicardLindelof f t₀' y₀ b 0 M L := {
    lipschitzOnWith t ht := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using hLip t ht x hx y hy
    continuousOn x hx := hf.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx⟩
    norm_le := hbd
    mul_max_le := by
      simpa only [t₀', sub_self, max_eq_left (sub_nonneg.mpr hT), NNReal.coe_zero, sub_zero]
        using hM }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
    (Metric.mem_closedBall_self (show (0 : ℝ) ≤ 0 by rfl))
  have hmem (t : ℝ) : α.compProj t ∈ Metric.closedBall y₀ (b : ℝ) :=
    α.compProj_mem_closedBall hpl.mul_max_le
  refine ⟨α.compProj, ?_, fun t ht ↦ ⟨hmem t, ?_⟩⟩
  · change α.compProj (t₀' : ℝ) = _
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply (ODE.hasDerivWithinAt_picard_Icc t₀'.property hf α.continuous_compProj.continuousOn
      (fun s _ ↦ hmem s) y₀ ht).congr_of_mem _ ht
    intro s hs
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]

/-- Uniform continuity of the derivative along a compact solution interval gives an Euler
defect of any prescribed linear size for sufficiently short steps. -/
private theorem exists_euler_defect_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u F : ℝ → E} {t₀ T c : ℝ} (hc : 0 < c)
    (hF : ContinuousOn F (Icc t₀ T))
    (hu : ∀ s ∈ Icc t₀ T, HasDerivWithinAt u (F s) (Icc t₀ T) s) :
    ∃ δ > 0, ∀ l ∈ Icc t₀ T, ∀ s ∈ Icc l T, s - l ≤ δ →
      ‖u s - u l - (s - l) • F l‖ ≤ c * (s - l) := by
  obtain ⟨d, hd, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) c hc
  refine ⟨d / 2, by positivity, fun l hl s hs hds ↦ ?_⟩
  let g (q : ℝ) := u q - (q - l) • F l
  have hsub : Icc l s ⊆ Icc t₀ T := Icc_subset_Icc hl.1 hs.2
  have hg (q : ℝ) (hq : q ∈ Icc l s) :
      HasDerivWithinAt g (F q - F l) (Icc l s) q := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r - l) • F l) (F l) q := by
      simpa only [one_smul] using ((hasDerivAt_id' q).sub_const l).smul_const (F l)
    exact ((hu q (hsub hq)).mono hsub).sub hlin.hasDerivWithinAt
  have hnorm (q : ℝ) (hq : q ∈ Ico l s) : ‖F q - F l‖ ≤ c := by
    have hq' := Ico_subset_Icc_self hq
    have hdql : dist q l < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
      linarith only [hq.2, hds, hd]
    exact le_of_lt (by simpa only [dist_eq_norm] using hunif q (hsub hq') l hl hdql)
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' hg hnorm s ⟨hs.1, le_rfl⟩
  dsimp only [g] at hn
  rw [sub_self l, zero_smul, sub_zero, sub_right_comm] at hn
  exact hn

/-- An Euler step with defect bounded linearly by its width obeys the exponential error bound.
The endpoint may lie inside a mesh interval, giving the same estimate for interpolation. -/
private theorem eulerStep_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {f : ℝ → E → E} {y : E} {l s t₀ L B : ℝ}
    (hs : l ≤ s) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdef : ‖u s - u l - (s - l) • f l (u l)‖ ≤ (L * B) * (s - l))
    (hLip : ‖f l (u l) - f l y‖ ≤ L * ‖u l - y‖)
    (he : ‖u l - y‖ ≤ B * (Real.exp (L * (l - t₀)) - 1)) :
    ‖u s - (y + (s - l) • f l y)‖ ≤ B * (Real.exp (L * (s - t₀)) - 1) := by
  let d := s - l
  let D := u s - u l - d • f l (u l)
  let w := d • (f l (u l) - f l y)
  have hdecomp : u s - (y + d • f l y) = (u l - y) + w + D := by
    simp only [D, w, smul_sub]
    abel
  refine step_error_le_exponential hB (mul_nonneg hL (sub_nonneg.mpr hs)) he ?_ (by ring)
  rw [hdecomp]
  have hw : ‖w‖ ≤ d * (L * ‖u l - y‖) := by
    simp only [w, d, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_mul_of_nonneg_left hLip (sub_nonneg.mpr hs)
  calc
    _ ≤ ‖u l - y‖ + ‖w‖ + ‖D‖ := (norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖u l - y‖ + d * (L * ‖u l - y‖) + (L * B) * d :=
      add_le_add (add_le_add_right hw _) hdef
    _ = _ := by ring

/-- The Euler mesh stays in the Picard ball when the field is bounded there. -/
private theorem eulerMesh_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ T b M : ℝ} {y₀ : E} {n : ℕ} {t : Fin (n + 1) → ℝ}
    {y : Fin (n + 1) → E} (ht : Monotone t) (h₀ : t 0 = t₀) (hT : t (Fin.last n) = T)
    (hy₀ : y 0 = y₀) (hM : 0 ≤ M) (hMb : M * (T - t₀) ≤ b)
    (hbd : ∀ t ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M)
    (hy : ∀ i : Fin n, y i.succ = y i.castSucc + (t i.succ - t i.castSucc) •
      f (t i.castSucc) (y i.castSucc)) :
    ∀ i, y i ∈ Metric.closedBall y₀ b := by
  have hm (i : Fin (n + 1)) : t i ∈ Icc t₀ T :=
    ⟨h₀ ▸ ht (Fin.zero_le i), hT ▸ ht (Fin.le_last i)⟩
  have hbound (i : Fin (n + 1)) : ‖y i - y₀‖ ≤ M * (t i - t₀) := by
    refine Fin.induction ?_ (fun i ih ↦ ?_) i
    · simp only [hy₀, h₀, sub_self, norm_zero, mul_zero, le_refl]
    have hb : y i.castSucc ∈ Metric.closedBall y₀ b := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ih.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right (hm _).2 _) hM).trans hMb)
    let d := t i.succ - t i.castSucc
    have hd : 0 ≤ d := sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))
    rw [hy]
    rw [add_sub_right_comm]
    calc
      _ ≤ ‖y i.castSucc - y₀‖ + ‖d • f (t i.castSucc) (y i.castSucc)‖ := norm_add_le _ _
      _ ≤ M * (t i.castSucc - t₀) + d * M := by
        rw [norm_smul, Real.norm_of_nonneg hd]
        exact add_le_add ih (mul_le_mul_of_nonneg_left (hbd _ (hm _) _ hb) hd)
      _ = _ := by dsimp only [d]; ring
  intro i
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hbound i).trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right (hm i).2 _) hM).trans hMb)

/-- The variable-step Euler polygons are uniformly close to an integral curve as the
maximum step size tends to zero. -/
private theorem eulerPolygon_approx_of_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {u : ℝ → E}
    {t₀ T : ℝ} {y₀ : E} {b M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 < L) (hbM : M * (T - t₀) ≤ b)
    (hf : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (Icc t₀ T ×ˢ Metric.closedBall y₀ b))
    (hbd : ∀ t ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M)
    (hLip : ∀ t ∈ Icc t₀ T, ∀ x ∈ Metric.closedBall y₀ b,
      ∀ y ∈ Metric.closedBall y₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hu₀ : u t₀ = y₀) (hu : ∀ t ∈ Icc t₀ T, u t ∈ Metric.closedBall y₀ b ∧
      HasDerivWithinAt u (f t (u t)) (Icc t₀ T) t) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t : Fin (n + 1) → ℝ)
      (y : Fin (n + 1) → E), StrictMono t → t 0 = t₀ → t (Fin.last n) = T → y 0 = y₀ →
      (∀ i : Fin n, t i.succ - t i.castSucc ≤ δ ∧
        y i.succ = y i.castSucc + (t i.succ - t i.castSucc) • f (t i.castSucc) (y i.castSucc)) →
      ∀ (i : Fin n) (s : ℝ), s ∈ Icc (t i.castSucc) (t i.succ) →
        ‖u s - (y i.castSucc + (s - t i.castSucc) • f (t i.castSucc) (y i.castSucc))‖ ≤ ε := by
  intro ε hε
  let B := ε / Real.exp (L * (T - t₀))
  have hB : 0 < B := div_pos hε (Real.exp_pos _)
  have hder (t : ℝ) (ht : t ∈ Icc t₀ T) := (hu t ht).2
  have hcont : ContinuousOn (fun t ↦ f t (u t)) (Icc t₀ T) :=
    hf.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hder))
      (fun t ht ↦ ⟨ht, (hu t ht).1⟩)
  obtain ⟨δ, hδ, hdef⟩ := exists_euler_defect_le (mul_pos hL hB) hcont hder
  refine ⟨δ, hδ, fun n t y hstrict h₀ hlast hy₀ hmesh i s hs ↦ ?_⟩
  have ht (j : Fin (n + 1)) : t j ∈ Icc t₀ T :=
    ⟨h₀ ▸ hstrict.monotone (Fin.zero_le j), hlast ▸ hstrict.monotone (Fin.le_last j)⟩
  have hball := eulerMesh_mem_closedBall hstrict.monotone h₀ hlast hy₀ hM hbM hbd
    (fun j ↦ (hmesh j).2)
  have he (j : Fin n) (q : ℝ) (hq : q ∈ Icc (t j.castSucc) (t j.succ))
      (ih : ‖u (t j.castSucc) - y j.castSucc‖ ≤
        B * (Real.exp (L * (t j.castSucc - t₀)) - 1)) :
      ‖u q - (y j.castSucc + (q - t j.castSucc) • f (t j.castSucc) (y j.castSucc))‖ ≤
        B * (Real.exp (L * (q - t₀)) - 1) :=
    eulerStep_error_le hq.1 hL.le hB.le
      (hdef _ (ht _) q ⟨hq.1, hq.2.trans (ht _).2⟩ (by linarith only [hq.2, (hmesh j).1]))
      (hLip _ (ht _) _ (hu _ (ht _)).1 _ (hball _)) ih
  have hgrid (j : Fin (n + 1)) :
      ‖u (t j) - y j‖ ≤ B * (Real.exp (L * (t j - t₀)) - 1) := by
    refine Fin.induction ?_ (fun j ih ↦ ?_) j
    · simp only [h₀, hu₀, hy₀, sub_self, norm_zero, mul_zero, Real.exp_zero, le_refl]
    rw [(hmesh j).2]
    exact he j _ ⟨hstrict.monotone (Fin.castSucc_le_succ j), le_rfl⟩ ih
  apply (he i _ hs (hgrid _)).trans
  calc
    _ ≤ B * Real.exp (L * (T - t₀)) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply (sub_le_self _ zero_le_one).trans
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.2.trans (ht _).2) _) hL.le)
    _ = ε := div_mul_cancel₀ _ (Real.exp_ne_zero _)

/-- **Gap 14.1.** Euler polygons converge uniformly on the certified Picard rectangle.
An interpolant is described by its value at every point of each mesh interval. -/
theorem exists_eulerPolygon_uniform_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) {a b M L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hf : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2)
      (Icc t₀ (t₀ + a) ×ˢ Metric.closedBall y₀ b))
    (hbd : ∀ t ∈ Icc t₀ (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M)
    (hLip : ∀ t ∈ Icc t₀ (t₀ + a), ∀ x ∈ Metric.closedBall y₀ b,
      ∀ y ∈ Metric.closedBall y₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖) :
    let T := t₀ + min a (b / M)
    ∃ u : ℝ → E, u t₀ = y₀ ∧
      (∀ t ∈ Icc t₀ T, u t ∈ Metric.closedBall y₀ b ∧
        HasDerivWithinAt u (f t (u t)) (Icc t₀ T) t) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t : Fin (n + 1) → ℝ)
        (y : Fin (n + 1) → E), StrictMono t → t 0 = t₀ → t (Fin.last n) = T → y 0 = y₀ →
        (∀ i : Fin n, t i.succ - t i.castSucc ≤ δ ∧
          y i.succ = y i.castSucc + (t i.succ - t i.castSucc) • f (t i.castSucc) (y i.castSucc)) →
        ∀ (i : Fin n) (s : ℝ), s ∈ Icc (t i.castSucc) (t i.succ) →
          ‖u s - (y i.castSucc + (s - t i.castSucc) • f (t i.castSucc) (y i.castSucc))‖ ≤ ε := by
  intro T
  have hT : t₀ ≤ T := by
    change t₀ ≤ t₀ + min a (b / M)
    exact le_add_of_nonneg_right (le_min ha.le (by positivity))
  have hT' : T ≤ t₀ + a := add_le_add_right (min_le_left _ _) _
  have hbM : M * (T - t₀) ≤ b := by
    change M * (t₀ + min a (b / M) - t₀) ≤ b
    rw [add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq
      (by field_simp)
  let L' : ℝ≥0 := ⟨max 1 L, zero_le_one.trans (le_max_left _ _)⟩
  have hL' : 0 < (L' : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have hsub : Icc t₀ T ⊆ Icc t₀ (t₀ + a) := Icc_subset_Icc_right hT'
  have hf' := hf.mono (Set.prod_mono hsub (Subset.rfl))
  have hbd' (t : ℝ) (ht : t ∈ Icc t₀ T) (y : E) (hy : y ∈ Metric.closedBall y₀ b) :
      ‖f t y‖ ≤ M := hbd t (hsub ht) y hy
  have hLip' (t : ℝ) (ht : t ∈ Icc t₀ T) (u : E) (hu : u ∈ Metric.closedBall y₀ b)
      (y : E) (hy : y ∈ Metric.closedBall y₀ b) :
      ‖f t u - f t y‖ ≤ L' * ‖u - y‖ :=
    (hLip t (hsub ht) u hu y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨u, hu₀, hu⟩ := exists_euler_limit_curve (b := ⟨b, hb.le⟩) (M := ⟨M, hM.le⟩)
    (L := L') hT hf' hbd' hLip' hbM
  exact ⟨u, hu₀, hu, eulerPolygon_approx_of_hasDerivWithinAt hM.le hL' hbM hf' hbd' hLip' hu₀ hu⟩

/-- **Gap 14.4.** An order-$p$ local defect and a Lipschitz increment function give the
variable-step one-step convergence bound. (For `n > 0` the step hypotheses force `0 < h` and
`0 ≤ C`; for `n = 0` both sides vanish.) -/
theorem oneStep_final_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (u : ℝ → E) (y : Fin (n + 1) → E)
    (Φ : ℝ → E → ℝ → E) (p : ℕ) {h C L : ℝ} (hL : 0 < L)
    (h₀ : y 0 = u (t 0))
    (hstep : ∀ i : Fin n,
      let d := t i.succ - t i.castSucc
      d ≤ h ∧ y i.succ = y i.castSucc + d • Φ (t i.castSucc) (y i.castSucc) d ∧
        ‖u (t i.succ) - u (t i.castSucc) - d • Φ (t i.castSucc) (u (t i.castSucc)) d‖ ≤
          C * d ^ (p + 1))
    (hLip : ∀ t x z d, ‖Φ t x d - Φ t z d‖ ≤ L * ‖x - z‖) :
    ‖u (t (Fin.last n)) - y (Fin.last n)‖ ≤
      h ^ p * (C / L) * (Real.exp (L * (t (Fin.last n) - t 0)) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp only [Fin.last_zero, h₀, sub_self, norm_zero, mul_zero, Real.exp_zero, le_refl]
  have hd (i : Fin n) : 0 < t i.succ - t i.castSucc :=
    sub_pos.mpr (ht Fin.castSucc_lt_succ)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hh : 0 < h := (hd i₀).trans_le (hstep i₀).1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hstep i₀).2.2) (pow_pos (hd i₀) _)
  let B := h ^ p * (C / L)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hh.le _) (div_nonneg hC hL.le)
  let e (i : Fin (n + 1)) := ‖u (t i) - y i‖
  have he : ∀ i, e i ≤ B * (Real.exp (L * (t i - t 0)) - 1) := by
    refine Fin.induction ?_ (fun i ih ↦ ?_)
    · simp only [e, h₀, sub_self, norm_zero, mul_zero, Real.exp_zero, sub_self, le_refl]
    let d := t i.succ - t i.castSucc
    have hdi : 0 < d := hd i
    obtain ⟨hdh, hy, hdef⟩ := hstep i
    let defect := u (t i.succ) - u (t i.castSucc) - d • Φ (t i.castSucc) (u (t i.castSucc)) d
    let inc := Φ (t i.castSucc) (u (t i.castSucc)) d - Φ (t i.castSucc) (y i.castSucc) d
    have hdecomp : u (t i.succ) - y i.succ =
        (u (t i.castSucc) - y i.castSucc) + d • inc + defect := by
      have hy' : y i.succ = y i.castSucc + d • Φ (t i.castSucc) (y i.castSucc) d := hy
      rw [hy']
      simp only [inc, defect, smul_sub]
      abel
    have hloc : C * d ^ (p + 1) ≤ L * d * B := by
      rw [pow_succ]
      calc
        C * (d ^ p * d) ≤ C * (h ^ p * d) := by gcongr
        _ = L * d * B := by dsimp only [B]; field_simp
    have hrec : e i.succ ≤ (1 + L * d) * e i.castSucc + L * d * B := by
      calc
        e i.succ ≤ e i.castSucc + ‖d • inc‖ + ‖defect‖ := by
          dsimp only [e]
          rw [hdecomp]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ e i.castSucc + d * (L * e i.castSucc) + C * d ^ (p + 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdi]
          have hinc := mul_le_mul_of_nonneg_left
            (hLip (t i.castSucc) (u (t i.castSucc)) (y i.castSucc) d) hdi.le
          exact add_le_add (add_le_add le_rfl hinc) hdef
        _ ≤ (1 + L * d) * e i.castSucc + L * d * B := by linarith only [hloc]
    exact step_error_le_exponential hB (mul_nonneg hL.le hdi.le) ih hrec
      (by dsimp only [d]; ring)
  exact he (Fin.last n)

/-- Coefficients of a Runge--Kutta tableau. -/
structure RungeKuttaTableau (s : ℕ) where
  /-- Stage matrix. -/
  A : Matrix (Fin s) (Fin s) ℝ
  /-- Final weights. -/
  b : Fin s → ℝ
  /-- Stage abscissas. -/
  c : Fin s → ℝ

namespace RungeKuttaTableau

variable {s : ℕ} (T : RungeKuttaTableau s)

/-- The implicit Runge--Kutta stage equations at time $t$. -/
def IsStageSolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) : Prop :=
  ∀ i, Y i = y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j)

/-- The defining property of `IsStageSolution`. -/
theorem isStageSolution_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) :
    T.IsStageSolution f t h y Y ↔ ∀ i, Y i = y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j) :=
  Iff.rfl

/-- The Runge--Kutta update from a specified solution of the stage equations. -/
def update {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) : E :=
  y + h • ∑ j, T.b j • f (t + T.c j * h) (Y j)

/-- The defining formula of `update`. -/
theorem update_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) :
    T.update f t h y Y = y + h • ∑ j, T.b j • f (t + T.c j * h) (Y j) := by
  rfl

/-- **Gap 14.5.** The stage equations have a unique solution under the
maximum absolute row sum contraction criterion. -/
theorem existsUnique_stages {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) {L q : ℝ} (hL : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1)
    (hf : ∀ t x z, ‖f t x - f t z‖ ≤ L * ‖x - z‖)
    (hcontract : ∀ i, |h| * L * (∑ j, |T.A i j|) ≤ q) :
    ∃! Y : Fin s → E, T.IsStageSolution f t h y Y := by
  let Φ : (Fin s → E) → Fin s → E := fun Y i ↦ y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j)
  have hlip (Y Z : Fin s → E) : dist (Φ Y) (Φ Z) ≤ q * dist Y Z := by
    refine (dist_pi_le_iff (mul_nonneg hq dist_nonneg)).2 fun i ↦ ?_
    have heq : Φ Y i - Φ Z i =
        h • ∑ j, T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j)) := by
      simp only [Φ, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    have hterm (j : Fin s) : ‖T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j))‖ ≤
        |T.A i j| * (L * dist Y Z) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hf _ _ _).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using dist_le_pi_dist Y Z j) hL
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖∑ j, T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j))‖
        ≤ |h| * ∑ j, |T.A i j| * (L * dist Y Z) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
            (abs_nonneg h)
      _ = |h| * L * (∑ j, |T.A i j|) * dist Y Z := by rw [← Finset.sum_mul]; ring
      _ ≤ q * dist Y Z := mul_le_mul_of_nonneg_right (hcontract i) dist_nonneg
  have hK : ContractingWith (⟨q, hq⟩ : NNReal) Φ :=
    ⟨NNReal.coe_lt_coe.mp hq', LipschitzWith.of_dist_le_mul fun Y Z ↦ hlip Y Z⟩
  refine ⟨ContractingWith.fixedPoint Φ hK, fun i ↦ ?_, fun Y hY ↦ ?_⟩
  · exact (congrFun (ContractingWith.fixedPoint_isFixedPt (f := Φ) hK) i).symm
  · exact hK.fixedPoint_unique (funext fun i ↦ (hY i).symm)

end RungeKuttaTableau

/-- A finite rooted tree with ordered children. -/
inductive RungeKuttaTree
  /-- The tree with a root whose `m` ordered children are the given subtrees. -/
  | node (m : ℕ) (child : Fin m → RungeKuttaTree)

namespace RungeKuttaTree

/-- Number of vertices of a rooted tree. -/
def order : RungeKuttaTree → ℕ
  | .node _ f => 1 + ∑ i, order (f i)

/-- The order of a tree is one plus the orders of its children. -/
theorem order_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).order = 1 + ∑ i, (f i).order := by
  rw [order]

/-- Tree density, the product of the subtree orders at every vertex. -/
def density : RungeKuttaTree → ℕ
  | t@(.node _ f) => t.order * ∏ i, density (f i)

/-- The density of a tree is its order times the densities of its children. -/
theorem density_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).density = (node m f).order * ∏ i, (f i).density := by
  rw [density]

/-- Product of the factorials of the numbers of children. This denominator
works when summing over ordered rooted trees. -/
def orderedWeight : RungeKuttaTree → ℕ
  | .node m f => m.factorial * ∏ i, orderedWeight (f i)

/-- The ordered weight of a tree is `m!` times the ordered weights of its `m` children. -/
theorem orderedWeight_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).orderedWeight = m.factorial * ∏ i, (f i).orderedWeight := by
  rw [orderedWeight]

/-- The elementary Runge--Kutta stage weight of a tree. -/
def stageWeight {s : ℕ} (T : RungeKuttaTableau s) : RungeKuttaTree → Fin s → ℝ
  | .node _ f, i => ∏ k, ∑ j, T.A i j * stageWeight T (f k) j

/-- The stage weight recursion `Φᵢ(t) = ∏ₖ ∑ⱼ aᵢⱼ Φⱼ(tₖ)` over the children `tₖ`. -/
theorem stageWeight_node {s : ℕ} (T : RungeKuttaTableau s) (m : ℕ)
    (f : Fin m → RungeKuttaTree) (i : Fin s) :
    (node m f).stageWeight T i = ∏ k, ∑ j, T.A i j * (f k).stageWeight T j := by
  rw [stageWeight]

/-- The elementary Runge--Kutta weight of a tree. -/
def weight {s : ℕ} (T : RungeKuttaTableau s) (t : RungeKuttaTree) : ℝ :=
  ∑ i, T.b i * t.stageWeight T i

/-- The defining formula of `weight`. -/
theorem weight_def {s : ℕ} (T : RungeKuttaTableau s) (t : RungeKuttaTree) :
    t.weight T = ∑ i, T.b i * t.stageWeight T i := by
  rfl

/-- The elementary differential of a rooted tree for an autonomous vector field. -/
def differential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (y : E) : RungeKuttaTree → E
  | .node m c => iteratedFDeriv ℝ m f y (fun i ↦ differential f y (c i))

/-- The elementary differential of a tree is the `m`-th derivative of `f` applied to the
elementary differentials of its `m` children. -/
theorem differential_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (y : E) (m : ℕ) (c : Fin m → RungeKuttaTree) :
    (node m c).differential f y = iteratedFDeriv ℝ m f y (fun i ↦ (c i).differential f y) := by
  rw [differential]

/-- Every rooted tree has at least one vertex. -/
theorem order_pos (t : RungeKuttaTree) : 0 < t.order := by
  cases t
  rw [order_node]
  omega

/-- The ordered weight of every rooted tree is positive. -/
theorem orderedWeight_pos (t : RungeKuttaTree) : 0 < t.orderedWeight := by
  induction t with
  | node m f ih =>
    rw [orderedWeight_node]
    exact mul_pos m.factorial_pos (Finset.prod_pos fun i _ ↦ ih i)

/-- The density of every rooted tree is positive. -/
theorem density_pos (t : RungeKuttaTree) : 0 < t.density := by
  induction t with
  | node _ f ih =>
    rw [density_node]
    exact mul_pos (order_pos _) (Finset.prod_pos fun i _ ↦ ih i)

private def nodeOfChildren {n : ℕ}
    (p : Σ m : Fin (n + 1), Fin m.1 → RungeKuttaTree) : RungeKuttaTree :=
  node p.1.1 p.2

private theorem nodeOfChildren_injective (n : ℕ) :
    Function.Injective (nodeOfChildren (n := n)) := by
  rintro ⟨m, f⟩ ⟨k, g⟩ h
  injection h with hm hg
  obtain rfl : m = k := Fin.ext hm
  obtain rfl : f = g := eq_of_heq hg
  rfl

private def childrenEmbedding (n : ℕ) :
    (Σ m : Fin (n + 1), Fin m.1 → RungeKuttaTree) ↪ RungeKuttaTree :=
  ⟨nodeOfChildren, nodeOfChildren_injective n⟩

private theorem childrenEmbedding_apply {n : ℕ}
    (p : Σ m : Fin (n + 1), Fin m.1 → RungeKuttaTree) :
    childrenEmbedding n p = node p.1.1 p.2 := rfl

/-- The ordered rooted trees with at most `p` vertices. -/
def finsetOrderLe : ℕ → Finset RungeKuttaTree
  | 0 => ∅
  | n + 1 =>
    (((Finset.univ : Finset (Fin (n + 1))).sigma fun m ↦
      Fintype.piFinset fun _ : Fin m.1 ↦ finsetOrderLe n).map (childrenEmbedding n)).filter
      fun t ↦ t.order ≤ n + 1

/-- Membership in `finsetOrderLe p` is the bound on the number of vertices. -/
theorem mem_finsetOrderLe (p : ℕ) (t : RungeKuttaTree) :
    t ∈ finsetOrderLe p ↔ t.order ≤ p := by
  induction p generalizing t with
  | zero =>
    simp only [finsetOrderLe, Finset.notMem_empty, false_iff]
    exact fun h ↦ not_le_of_gt (order_pos t) h
  | succ n ih =>
    rw [finsetOrderLe, Finset.mem_filter]
    constructor
    · intro ht
      exact ht.2
    · intro ht
      refine ⟨?_, ht⟩
      rw [Finset.mem_map]
      cases t with
      | node m f =>
        have hsum : ∑ i, (f i).order ≤ n := by
          rw [order_node] at ht
          omega
        have hm : m < n + 1 := by
          have hmle : m ≤ ∑ i, (f i).order :=
            calc
              m = ∑ i : Fin m, (1 : ℕ) := by simp
              _ ≤ ∑ i, (f i).order := Finset.sum_le_sum fun i _ ↦ order_pos (f i)
          omega
        refine ⟨⟨⟨m, hm⟩, f⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Fintype.mem_piFinset]
        refine ⟨Finset.mem_univ _, fun i ↦ (ih (f i)).2 ?_⟩
        exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

/-- Summing over trees of order at most `n + 1` is summing over admissible children. -/
theorem sum_finsetOrderLe_succ {γ : Type*} [AddCommMonoid γ] (n : ℕ) (φ : RungeKuttaTree → γ) :
    ∑ t ∈ finsetOrderLe (n + 1), φ t =
      ∑ m : Fin (n + 1), ∑ g ∈ (Fintype.piFinset fun _ : Fin m.1 ↦ finsetOrderLe n).filter
        (fun g ↦ (node m.1 g).order ≤ n + 1), φ (node m.1 g) := by
  rw [finsetOrderLe, Finset.filter_map, Finset.sum_map]
  have hfin :
      ((Finset.univ : Finset (Fin (n + 1))).sigma fun m ↦
          Fintype.piFinset fun _ : Fin m.1 ↦ finsetOrderLe n).filter
        ((fun t ↦ t.order ≤ n + 1) ∘ (childrenEmbedding n)) =
      (Finset.univ : Finset (Fin (n + 1))).sigma fun m ↦
        (Fintype.piFinset fun _ : Fin m.1 ↦ finsetOrderLe n).filter
          fun g ↦ (node m.1 g).order ≤ n + 1 := by
    ext p
    cases p with
    | mk m g =>
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter,
        Function.comp_apply, childrenEmbedding_apply]
      simp only [Finset.mem_univ, true_and]
  rw [hfin, Finset.sum_sigma]
  rfl

end RungeKuttaTree


end NASC
