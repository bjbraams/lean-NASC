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
* `NASC.RungeKuttaTableau.HasAutonomousOrder`: classical order on smooth autonomous problems.

## Main results

* `NASC.exists_eulerPolygon_uniform_limit`, `NASC.oneStep_final_error_le`.
* `NASC.RungeKuttaTableau.existsUnique_stages`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight` (Butcher),
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_simplifying`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_collocation`,
  `NASC.RungeKuttaTableau.exists_update_bSeries`.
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

/-- Autonomous order tested on smooth finite-dimensional initial value problems.
The stage family must follow the local branch through the initial value. -/
def RungeKuttaTableau.HasAutonomousOrder {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ (p + 1 : ℕ) f →
    (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
    (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
    (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
    (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1))

/-- The defining property of `RungeKuttaTableau.HasAutonomousOrder`. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (u : ℝ → EuclideanSpace ℝ (Fin n)) (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ (p + 1 : ℕ) f →
      (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
      (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
      (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
      (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) :=
  Iff.rfl

private theorem isBigO_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (hmn : n ≤ m) (c : ℝ) (v : E) :
    (fun h : ℝ ↦ (h ^ m * c) • v) =O[𝓝 0] (fun h ↦ h ^ n) := by
  refine IsBigO.of_bound (|c| * ‖v‖) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hab : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hh
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs, abs_pow]
  calc
    |h| ^ m * |c| * ‖v‖ ≤ |h| ^ n * |c| * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg h) hab hmn) (abs_nonneg c))
        (norm_nonneg v)
    _ = (|c| * ‖v‖) * |h| ^ n := by ring

/-- The iterated derivative of `f` along the line `y + s • v` is the Fréchet derivative on `v`. -/
private theorem iteratedDeriv_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y v : E} {n : ℕ} (hf : ContDiff ℝ n f) {k : ℕ} (hk : k ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (y + s • v)) t =
      iteratedFDeriv ℝ k f (y + t • v) (fun _ : Fin k ↦ v) := by
  induction k generalizing n t with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfun : iteratedDeriv k (fun s : ℝ ↦ f (y + s • v)) =
        fun s ↦ iteratedFDeriv ℝ k f (y + s • v) (fun _ : Fin k ↦ v) := by
      ext s
      exact ih hf (Nat.le_of_succ_le hk) s
    rw [iteratedDeriv_succ, hfun]
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_of_succ_le hk)
    let φ : E → E := fun z ↦ iteratedFDeriv ℝ k f z (fun _ : Fin k ↦ v)
    have hφ : Differentiable ℝ φ := hdiff.continuousMultilinear_apply_const (fun _ ↦ v)
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    have hAt : DifferentiableAt ℝ φ (y + t • v) := hφ (y + t • v)
    have hcomp : HasDerivAt (fun s ↦ φ (y + s • v)) ((fderiv ℝ φ (y + t • v)) v) t := by
      simpa [Function.comp_def] using hAt.hasFDerivAt.comp_hasDerivAt t hline
    rw [hcomp.deriv]
    rw [fderiv_continuousMultilinear_apply_const_apply (hdiff (y + t • v)) (fun _ ↦ v) v]
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ v) = fun _ : Fin k ↦ v := funext fun _ ↦ rfl
    rw [← htail, ← iteratedFDeriv_succ_apply_left (m := fun _ : Fin (k + 1) ↦ v)]

/-- The Taylor remainder of a `C^{n+1}` map is `O(‖v‖^{n+1})` at the origin. -/
private theorem sub_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y : E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    (fun v ↦ f (y + v) - ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v)) =O[𝓝 (0 : E)]
      fun v ↦ ‖v‖ ^ (n + 1) := by
  let D := iteratedFDeriv ℝ (n + 1) f
  have hD : Continuous D := hf.continuous_iteratedFDeriv le_rfl
  rcases Metric.continuousAt_iff.mp hD.continuousAt 1 zero_lt_one with ⟨δ, hδ, hnear⟩
  let M := ‖D y‖ + 1
  refine IsBigO.of_bound M ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  let g : ℝ → E := fun s ↦ f (y + s • v)
  have hg : ContDiff ℝ (n + 1) g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hball : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Icc 0 1) s‖ ≤ M * ‖v‖ ^ (n + 1) := by
    intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hg.contDiffAt hs,
      iteratedDeriv_add_smul hf le_rfl s]
    have hdist : dist (y + s • v) y < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hball
    have hnorm : ‖D (y + s • v)‖ ≤ M := by
      have hsub : ‖D (y + s • v) - D y‖ < 1 := by
        simpa [dist_eq_norm] using hnear hdist
      have htri := norm_le_norm_add_norm_sub (D y) (D (y + s • v))
      have hsym : ‖D y - D (y + s • v)‖ = ‖D (y + s • v) - D y‖ := norm_sub_rev _ _
      linarith
    refine (ContinuousMultilinearMap.le_opNorm (D (y + s • v)) (fun _ ↦ v)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg v) _)
  have hrem := taylor_mean_remainder_bound hg.contDiffOn (x := 1)
    (by simp [zero_le_one]) hbound
  have hpoly : taylorWithinEval g n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [sub_zero, one_pow, mul_one, Finset.mem_range] at hk ⊢
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        (hg.of_le (by exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp hk))).contDiffAt
        (by simp [zero_le_one]),
      iteratedDeriv_add_smul hf (Nat.le_succ_of_le (Nat.lt_succ_iff.mp hk)) 0]
    simp
  have hle : ‖f (y + v) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v)‖ ≤
      M * ‖v‖ ^ (n + 1) / (n.factorial : ℝ) := by
    simpa [g, hpoly] using hrem
  refine hle.trans ?_
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _)]
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  exact div_le_self
    (mul_nonneg (add_nonneg (norm_nonneg (D y)) zero_le_one) (pow_nonneg (norm_nonneg v) _)) hfac

/-- The stage coefficient `∑ⱼ aᵢⱼ Φⱼ(t) / σ(t)` of an ordered tree. -/
private def stageSeriesCoeff {s : ℕ} (T : RungeKuttaTableau s) (i : Fin s)
    (t : RungeKuttaTree) : ℝ :=
  (∑ j, T.A i j * t.stageWeight T j) / t.orderedWeight

/-- Partial stage series through trees of order at most `q`. -/
private def seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
    (h ^ t.order * stageSeriesCoeff T i t) • t.differential f y

/-- The elementary differential of `f` at a partial stage series expands over child tuples. -/
private theorem iteratedFDeriv_seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q k : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (h : ℝ) :
    iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        ((h ^ ∑ i, (g i).order) * ∏ i, stageSeriesCoeff T j (g i)) •
          (RungeKuttaTree.node k g).differential f y := by
  have hsum := (iteratedFDeriv ℝ k f y).map_sum_finset
    (fun (_ : Fin k) t ↦ (h ^ t.order * stageSeriesCoeff T j t) • t.differential f y)
    (fun _ ↦ RungeKuttaTree.finsetOrderLe q)
  rw [seriesIncrement, hsum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, RungeKuttaTree.differential_node,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- A product of stage coefficients is the stage weight of the parent tree. -/
private theorem prod_stageSeriesCoeff_eq {s : ℕ} (T : RungeKuttaTableau s) (j : Fin s) {k : ℕ}
    (g : Fin k → RungeKuttaTree) :
    (k.factorial : ℝ)⁻¹ * ∏ i, stageSeriesCoeff T j (g i) =
      (RungeKuttaTree.node k g).stageWeight T j /
        (RungeKuttaTree.node k g).orderedWeight := by
  have how (i) : ((g i).orderedWeight : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (RungeKuttaTree.orderedWeight_pos (g i)).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
  have hprod : (∏ i, ((g i).orderedWeight : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ how i
  rw [RungeKuttaTree.stageWeight_node, RungeKuttaTree.orderedWeight_node]
  simp only [stageSeriesCoeff, Finset.prod_div_distrib]
  field_simp
  rw [Nat.cast_mul, Nat.cast_prod]
  ring

/-- A power at least `1` is `O(h)` at the origin. -/
private theorem pow_isBigO_id {n : ℕ} (hn : 1 ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 0] fun h ↦ h := by
  exact (isBigO_pow_smul hn (1 : ℝ) (1 : ℝ)).congr
    (fun _ ↦ by simp [smul_eq_mul, mul_one]) fun h ↦ pow_one h

/-- The partial stage series begins with the linear term in `h`. -/
private theorem seriesIncrement_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) :
    (fun h : ℝ ↦ seriesIncrement T q f y i h) =O[𝓝 0] fun h ↦ h := by
  have hs : (fun h : ℝ ↦ seriesIncrement T q f y i h) =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
        fun h ↦ (h ^ t.order * stageSeriesCoeff T i t) • t.differential f y := by
    ext h
    simp only [seriesIncrement, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun t _ ↦ ?_
  exact (isBigO_pow_smul (Nat.succ_le_of_lt (RungeKuttaTree.order_pos t))
    (stageSeriesCoeff T i t) (t.differential f y)).congr_right fun h ↦ pow_one h

/-- If `v` is `O(h)`, then `‖v‖^n` is `O(h^n)`. -/
private theorem norm_pow_isBigO {E : Type*} [NormedAddCommGroup E] {n : ℕ} {v : ℝ → E}
    (hv : v =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h ↦ ‖v h‖ ^ n) =O[𝓝 0] fun h ↦ h ^ n := by
  obtain ⟨C, _, hv⟩ := hv.exists_nonneg
  refine IsBigO.of_bound (C ^ n) ?_
  filter_upwards [hv.bound] with h hh
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, abs_pow]
  have hle : ‖v h‖ ≤ C * |h| := by simpa [Real.norm_eq_abs] using hh
  calc
    ‖v h‖ ^ n ≤ (C * |h|) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
    _ = C ^ n * |h| ^ n := mul_pow _ _ _

/-- Replacing one constant tuple by another changes the multilinear value by `O(‖r‖)`. -/
private theorem sub_iteratedFDeriv_const_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k q : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) E) {inc r : ℝ → E}
    (hinc : inc =O[𝓝 0] (fun h : ℝ ↦ h))
    (hr : r =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ (q + 1))) :
    (fun h ↦ φ (fun _ : Fin k ↦ inc h + r h) - φ (fun _ : Fin k ↦ inc h)) =O[𝓝 0]
      (fun h ↦ h ^ (q + 1)) := by
  obtain ⟨Ci, hCi, hinc⟩ := hinc.exists_nonneg
  obtain ⟨Cr, hCr, hr⟩ := hr.exists_nonneg
  rcases k.eq_zero_or_pos with rfl | hk
  · refine (isBigO_zero (fun h : ℝ ↦ h ^ (q + 1)) (𝓝 0)).congr_left fun h ↦ ?_
    have h0 : (fun _ : Fin 0 ↦ inc h + r h) = fun _ ↦ inc h :=
      funext fun i ↦ i.elim0
    rw [h0]
    exact (sub_self _).symm
  · refine IsBigO.of_bound (‖φ‖ * k * (Ci + Cr) ^ (k - 1) * Cr) ?_
    filter_upwards [hinc.bound, hr.bound, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one]
        with h hi hrB hb
    have hab : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
    have hi' : ‖inc h‖ ≤ Ci * |h| := by simpa [Real.norm_eq_abs] using hi
    have hrpow : ‖r h‖ ≤ Cr * |h| ^ (q + 1) := by simpa [Real.norm_eq_abs, abs_pow] using hrB
    have hr1 : ‖r h‖ ≤ Cr * |h| := by
      refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ hCr)
      calc
        |h| ^ (q + 1) ≤ |h| ^ 1 :=
          pow_le_pow_of_le_one (abs_nonneg h) hab (Nat.le_add_left 1 q)
        _ = |h| := pow_one _
    set m₁ : Fin k → E := fun _ ↦ inc h + r h
    set m₂ : Fin k → E := fun _ ↦ inc h
    have hm : m₁ - m₂ = fun _ : Fin k ↦ r h := by
      ext
      simp only [m₁, m₂, Pi.sub_apply, add_sub_cancel_left]
    have hsub : ‖m₁ - m₂‖ ≤ ‖r h‖ := by
      rw [hm]
      exact pi_norm_const_le (r h)
    have hsum : ‖inc h‖ + ‖r h‖ ≤ Ci + Cr := by
      calc
        ‖inc h‖ + ‖r h‖ ≤ Ci * |h| + Cr * |h| := add_le_add hi' hr1
        _ = (Ci + Cr) * |h| := by ring
        _ ≤ Ci + Cr := mul_le_of_le_one_right (add_nonneg hCi hCr) hab
    have hmax : max ‖m₁‖ ‖m₂‖ ≤ Ci + Cr :=
      max_le ((pi_norm_const_le _).trans ((norm_add_le _ _).trans hsum))
        ((pi_norm_const_le _).trans
          ((le_add_of_nonneg_right (norm_nonneg _)).trans hsum))
    have hpow : max ‖m₁‖ ‖m₂‖ ^ (k - 1) ≤ (Ci + Cr) ^ (k - 1) :=
      pow_le_pow_left₀ (le_trans (norm_nonneg m₁) (le_max_left _ _)) hmax _
    have hK : 0 ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) := by positivity
    rw [Real.norm_eq_abs, abs_pow]
    calc
      ‖φ m₁ - φ m₂‖ ≤ ‖φ‖ * k * max ‖m₁‖ ‖m₂‖ ^ (k - 1) * ‖m₁ - m₂‖ := by
        simpa [Fintype.card_fin] using φ.norm_image_sub_le m₁ m₂
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * ‖m₁ - m₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * ‖r h‖ := mul_le_mul_of_nonneg_left hsub hK
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * (Cr * |h| ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hrpow hK
      _ = (‖φ‖ * k * (Ci + Cr) ^ (k - 1) * Cr) * |h| ^ (q + 1) := by ring

/-- The contribution of one ordered child tuple to the Taylor expansion of a stage. -/
private def childTerm {s : ℕ} (T : RungeKuttaTableau s) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) {k : ℕ}
    (g : Fin k → RungeKuttaTree) : E :=
  (h ^ ((RungeKuttaTree.node k g).order - 1) *
      ((RungeKuttaTree.node k g).stageWeight T j /
        (RungeKuttaTree.node k g).orderedWeight)) •
    (RungeKuttaTree.node k g).differential f y

/-- Trees of order at most `q`, with the step factor `h^{|t|-1}` and the stage weight. -/
private def stageOrderedSeries {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
    (h ^ (t.order - 1) * (t.stageWeight T j / t.orderedWeight)) • t.differential f y

/-- Child tuples whose parent has order greater than `q + 1`. -/
private def highChildSeries {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) : E :=
  ∑ k ∈ Finset.range (q + 1),
    ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
      fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
      childTerm T f y j h g

/-- The normalized derivative of a partial stage series is the sum over child tuples. -/
private theorem factorial_term_eq {s : ℕ} (T : RungeKuttaTableau s) (q k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) :
    (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        childTerm T f y j h g := by
  rw [iteratedFDeriv_seriesIncrement, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  unfold childTerm
  rw [smul_smul, mul_left_comm, prod_stageSeriesCoeff_eq, RungeKuttaTree.order_node,
    Nat.add_sub_cancel_left]

/-- A sum splits into the terms satisfying a predicate and the terms failing it. -/
private theorem sum_filter_split {α M : Type*} [AddCommGroup M] {p : α → Prop}
    [DecidablePred p] (s : Finset α) (f : α → M) :
    ∑ a ∈ s, f a =
      ∑ a ∈ s.filter p, f a + ∑ a ∈ s.filter fun a ↦ ¬ p a, f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, ih]
    by_cases hpa : p a
    · rw [Finset.filter_cons_of_pos p a s ha hpa,
        Finset.filter_cons_of_neg (fun b ↦ ¬ p b) a s ha (fun h ↦ h hpa),
        Finset.sum_cons, ← add_assoc]
    · rw [Finset.filter_cons_of_neg p a s ha hpa,
        Finset.filter_cons_of_pos (fun b ↦ ¬ p b) a s ha hpa, Finset.sum_cons]
      exact add_left_comm _ _ _

/-- The Taylor polynomial of the stage series splits into trees of order at most `q + 1`
and a higher-order remainder. -/
private theorem sum_deriv_seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (h : ℝ) :
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      stageOrderedSeries T (q + 1) f y j h + highChildSeries T q f y j h := by
  rw [Finset.sum_congr rfl fun k _ ↦ factorial_term_eq T q k f y j h]
  have hsplit (k : ℕ) :
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
          childTerm T f y j h g =
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1,
          childTerm T f y j h g +
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
          childTerm T f y j h g := by
    let S := Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q
    let p : (Fin k → RungeKuttaTree) → Prop :=
      fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1
    rw [sum_filter_split (p := p) S]
    refine congrArg (fun t : E ↦
      ∑ g ∈ S.filter p, childTerm T f y j h g + t) ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    exact Finset.filter_congr fun g _ ↦
      (Nat.not_le : ¬ (RungeKuttaTree.node k g).order ≤ q + 1 ↔
        q + 1 < (RungeKuttaTree.node k g).order)
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ rfl
  · unfold stageOrderedSeries childTerm
    rw [RungeKuttaTree.sum_finsetOrderLe_succ, ← Fin.sum_univ_eq_sum_range]

/-- Child tuples above order `q + 1` contribute `O(h^{q+1})` before multiplication by `h`. -/
private theorem highChildSeries_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) :
    (fun h ↦ highChildSeries T q f y j h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  have hs : (fun h ↦ highChildSeries T q f y j h) =
      ∑ k ∈ Finset.range (q + 1), ∑ g ∈
        (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
          fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
        fun h ↦ childTerm T f y j h g := by
    ext h
    simp only [highChildSeries, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun k _ ↦ IsBigO.sum fun g hg ↦ ?_
  unfold childTerm
  refine isBigO_pow_smul ?_ _ _
  have hlt : q + 1 < (RungeKuttaTree.node k g).order := (Finset.mem_filter.mp hg).2
  omega

/-- A row of coefficients turns stage series into the corresponding tree series. -/
private theorem h_smul_childSeries {s : ℕ} (T : RungeKuttaTableau s) (coeff : Fin s → ℝ)
    (q : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (h : ℝ) :
    h • ∑ j, coeff j • stageOrderedSeries T (q + 1) f y j h =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe (q + 1),
        (h ^ t.order * ((∑ j, coeff j * t.stageWeight T j) / t.orderedWeight)) •
          t.differential f y := by
  unfold stageOrderedSeries
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (fun c : ℝ ↦ c • t.differential f y) ?_
  have hpow : h * h ^ (t.order - 1) = h ^ t.order := by
    rw [← pow_succ' h (t.order - 1)]
    exact congrArg (fun n : ℕ ↦ h ^ n)
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (RungeKuttaTree.order_pos t)))
  calc
    ∑ j, h * (coeff j * (h ^ (t.order - 1) *
        (t.stageWeight T j / t.orderedWeight))) =
        ∑ j, h ^ t.order * (coeff j * t.stageWeight T j) / t.orderedWeight := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm h (coeff j), ← mul_assoc h (h ^ (t.order - 1)), hpow]
      ring
    _ = (∑ j, h ^ t.order * (coeff j * t.stageWeight T j)) / t.orderedWeight := by
      rw [← Finset.sum_div]
    _ = h ^ t.order * (∑ j, coeff j * t.stageWeight T j) / t.orderedWeight := by
      rw [← Finset.mul_sum]
    _ = h ^ t.order * ((∑ j, coeff j * t.stageWeight T j) / t.orderedWeight) :=
      mul_div_assoc _ _ _

/-- The next partial stage series is `h` times the `A`-combination of the stage series. -/
private theorem seriesIncrement_succ_eq {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) (h : ℝ) :
    seriesIncrement T (q + 1) f y i h =
      h • ∑ j, T.A i j • stageOrderedSeries T (q + 1) f y j h := by
  rw [h_smul_childSeries, seriesIncrement]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [stageSeriesCoeff]

/-- The truncated update series is `h` times the `b`-combination of the stage series. -/
private theorem weightSeries_eq {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) :
    h • ∑ j, T.b j • stageOrderedSeries T (q + 1) f y j h =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe (q + 1),
        (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y := by
  rw [h_smul_childSeries]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RungeKuttaTree.weight_def]
  refine congrArg (fun c : ℝ ↦ c • t.differential f y) ?_
  ring

/-- Multiplication by `h` raises the order of a vector-valued big-O bound by one. -/
private theorem smul_h_sum_isBigO {s : ℕ} (coeff : Fin s → ℝ) {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Fin s → ℝ → E}
    (he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ n) :
    (fun h ↦ h • ∑ j, coeff j • e j h) =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
  have hsum : (fun h ↦ ∑ j, coeff j • e j h) =O[𝓝 0] fun h ↦ h ^ n := by
    have hs : (fun h ↦ ∑ j, coeff j • e j h) = ∑ j, fun h ↦ coeff j • e j h := by
      ext h
      simp only [Finset.sum_apply]
    rw [hs]
    exact IsBigO.sum fun j _ ↦ (he j).const_smul_left (coeff j)
  obtain ⟨C, _, hsum⟩ := hsum.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hsum.bound] with h hh
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle : ‖∑ j, coeff j • e j h‖ ≤ C * |h| ^ n := by
    simpa [Real.norm_eq_abs, abs_pow] using hh
  calc
    |h| * ‖∑ j, coeff j • e j h‖ ≤ |h| * (C * |h| ^ n) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = C * |h| ^ (n + 1) := by rw [mul_left_comm, ← pow_succ']

/-- The vector field on a stage expanded through order `q` differs from the stage series of
order `q + 1` by `O(h^{q+1})`. -/
private theorem f_sub_stageOrderedSeries_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (r : ℝ → E) (hf : ContDiff ℝ (q + 1) f)
    (hr : r =O[𝓝 (0 : ℝ)] fun h ↦ h ^ (q + 1)) :
    (fun h ↦ f (y + seriesIncrement T q f y j h + r h) -
        stageOrderedSeries T (q + 1) f y j h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  let inc : ℝ → E := fun h ↦ seriesIncrement T q f y j h
  have hinc : inc =O[𝓝 0] fun h ↦ h := seriesIncrement_isBigO T q f y j
  have hv : (fun h ↦ inc h + r h) =O[𝓝 0] fun h ↦ h :=
    hinc.add (hr.trans (pow_isBigO_id (Nat.le_add_left 1 q)))
  let taylor : (ℝ → E) → ℝ → E := fun v h ↦
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v h)
  have hrem : (fun h ↦ f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hcomp := (sub_taylor_isBigO (y := y) (n := q) hf).comp_tendsto
      (hv.trans_tendsto tendsto_id)
    refine (hcomp.trans (norm_pow_isBigO hv)).congr_left fun h ↦ ?_
    rw [Function.comp_apply, ← add_assoc]
  have hpoly : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =
        ∑ k ∈ Finset.range (q + 1), fun h ↦ (k.factorial : ℝ)⁻¹ •
          (iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h + r h) -
            iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h)) := by
      ext h
      simp only [taylor, Finset.sum_apply, Finset.sum_sub_distrib, smul_sub]
    rw [hs]
    refine IsBigO.sum fun k _ ↦ ?_
    exact (sub_iteratedFDeriv_const_isBigO (k := k) (iteratedFDeriv ℝ k f y) hinc
      hr).const_smul_left _
  have hmain : (fun h ↦ taylor inc h - stageOrderedSeries T (q + 1) f y j h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : ∀ h, taylor inc h - stageOrderedSeries T (q + 1) f y j h =
        highChildSeries T q f y j h := by
      intro h
      unfold taylor
      rw [sum_deriv_seriesIncrement, add_sub_cancel_left]
    exact (highChildSeries_isBigO T q f y j).congr_left fun h ↦ (hs h).symm
  have hsplit : ∀ h, f (y + inc h + r h) - stageOrderedSeries T (q + 1) f y j h =
      (f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) +
        (taylor (fun h ↦ inc h + r h) h - taylor inc h) +
        (taylor inc h - stageOrderedSeries T (q + 1) f y j h) := by
    intro h
    rw [← sub_add_sub_cancel (f (y + inc h + r h)) (taylor inc h)
        (stageOrderedSeries T (q + 1) f y j h),
      ← sub_add_sub_cancel (f (y + inc h + r h)) (taylor (fun h ↦ inc h + r h) h)
        (taylor inc h)]
  exact ((hrem.add hpoly).add hmain).congr_left fun h ↦ (hsplit h).symm

/-- Every stage equals its partial B-series through order `q ≤ p`, up to `O(h^{q+1})`. -/
private theorem stage_sub_seriesIncrement_isBigO {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (Y : ℝ → Fin s → E) (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hY : ∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 y))
    (hstep : ∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h y (Y h)) :
    ∀ q ≤ p, ∀ i, (fun h ↦ Y h i - y - seriesIncrement T q f y i h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
  intro q
  induction q with
  | zero =>
    intro _ i
    have hfeach (j : Fin s) : (fun h ↦ f (Y h j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      ((hf.continuous.tendsto y).comp (hY j)).isBigO_one ℝ
    have heq : (fun h ↦ Y h i - y - seriesIncrement T 0 f y i h) =ᶠ[𝓝 0]
        fun h ↦ h • ∑ j, T.A i j • f (Y h j) := by
      filter_upwards [hstep] with h hs
      simp only [seriesIncrement, RungeKuttaTree.finsetOrderLe, Finset.sum_empty, sub_zero]
      rw [hs i, add_sub_cancel_left]
    refine IsBigO.congr' (smul_h_sum_isBigO (T.A i) ?_) heq.symm EventuallyEq.rfl
    intro j
    exact (hfeach j).congr_right fun _ ↦ (pow_zero _).symm
  | succ q ih =>
    intro hq i
    let rmv : Fin s → ℝ → E := fun j h ↦ Y h j - y - seriesIncrement T q f y j h
    have hrm : ∀ j, rmv j =O[𝓝 0] fun h ↦ h ^ (q + 1) := fun j ↦ ih (Nat.le_of_succ_le hq) j
    let e : Fin s → ℝ → E := fun j h ↦ f (Y h j) - stageOrderedSeries T (q + 1) f y j h
    have he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
      intro j
      refine IsBigO.congr_left (f_sub_stageOrderedSeries_isBigO T q f y j (rmv j)
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hq)) (hrm j)) fun h ↦ ?_
      unfold rmv
      rw [sub_sub, add_sub_cancel]
    have heq : (fun h ↦ Y h i - y - seriesIncrement T (q + 1) f y i h) =ᶠ[𝓝 0]
        fun h ↦ h • ∑ j, T.A i j • e j h := by
      filter_upwards [hstep] with h hs
      rw [hs i]
      rw [seriesIncrement_succ_eq, sub_sub, add_sub_add_left_eq_sub, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg (fun v : E ↦ h • v) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← smul_sub]
    exact IsBigO.congr' (smul_h_sum_isBigO (T.A i) he) heq.symm EventuallyEq.rfl

/-- **Gap 14.6.** The rooted-tree coefficient equations characterize the order
of a Runge--Kutta tableau. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight {s : ℕ}
    (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ t : RungeKuttaTree, t.order ≤ p →
      t.weight T = ((t.density : ℝ)⁻¹) := by
  sorry

/-- **Gap 14.8.** Butcher's simplifying assumptions imply the corresponding tree
order bound. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_simplifying {s : ℕ}
    (T : RungeKuttaTableau s) (p η ζ : ℕ)
    (hp : p ≤ η + ζ + 1) (hp' : p ≤ 2 * η + 2)
    (hB : ∀ q < p, (∑ i, T.b i * T.c i ^ q) = ((q + 1 : ℕ) : ℝ)⁻¹)
    (hC : ∀ q < η, ∀ i, (∑ j, T.A i j * T.c j ^ q) = T.c i ^ (q + 1) / (q + 1))
    (hD : ∀ q < ζ, ∀ j, (∑ i, T.b i * T.c i ^ q * T.A i j) =
      T.b j * (1 - T.c j ^ (q + 1)) / (q + 1)) :
    T.HasAutonomousOrder p := by
  sorry

/-- **Gap 14.9.** Orthogonality of the node polynomial gives the gain in
collocation order above the number of stages. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_collocation {s : ℕ}
    (T : RungeKuttaTableau s) (hc : Function.Injective T.c) (r : ℕ)
    (hA : ∀ i j, T.A i j = ∫ t in (0 : ℝ)..T.c i, (Lagrange.basis Finset.univ T.c j).eval t)
    (hb : ∀ j, T.b j = ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ T.c j).eval t)
    (hm : ∀ q < r, (∫ t in (0 : ℝ)..1, t ^ q * ∏ i, (t - T.c i)) = 0) :
    T.HasAutonomousOrder (s + r) := by
  sorry

/-- **Gap 14.16.** The Runge--Kutta update has the truncated B-series expansion,
summing over ordered rooted trees and dividing by their ordered weights. -/
theorem RungeKuttaTableau.exists_update_bSeries {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (y : E) (Y : ℝ → Fin s → E)
    (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hY : ∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 y))
    (hstep : ∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h y (Y h)) :
    ∃ S : Finset RungeKuttaTree, (∀ t, t ∈ S ↔ t.order ≤ p) ∧
      (fun h ↦ T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ S, (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y))
        =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  refine ⟨RungeKuttaTree.finsetOrderLe p, fun t ↦ RungeKuttaTree.mem_finsetOrderLe p t, ?_⟩
  rcases p.eq_zero_or_pos with rfl | hp
  · have hfeach (j : Fin s) : (fun h ↦ f (Y h j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      ((hf.continuous.tendsto y).comp (hY j)).isBigO_one ℝ
    have heq : ∀ h, T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ RungeKuttaTree.finsetOrderLe 0,
          (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y) =
        h • ∑ j, T.b j • f (Y h j) := by
      intro h
      rw [T.update_def]
      simp only [RungeKuttaTree.finsetOrderLe, Finset.sum_empty, add_zero, add_sub_cancel_left]
    exact (smul_h_sum_isBigO T.b (fun j ↦ (hfeach j).congr_right fun _ ↦
      (pow_zero _).symm)).congr_left fun h ↦ (heq h).symm
  · have hp' : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    have hstage (i : Fin s) :
        (fun h ↦ Y h i - y - seriesIncrement T (p - 1) f y i h) =O[𝓝 0]
          fun h ↦ h ^ ((p - 1) + 1) :=
      stage_sub_seriesIncrement_isBigO T p f y Y hf hY hstep (p - 1) (Nat.sub_le _ _) i
    let rmv : Fin s → ℝ → E := fun i h ↦ Y h i - y - seriesIncrement T (p - 1) f y i h
    let e : Fin s → ℝ → E := fun j h ↦ f (Y h j) - stageOrderedSeries T p f y j h
    have he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ p := by
      intro j
      have hle : (p - 1) + 1 ≤ p + 1 := by rw [hp']; exact Nat.le_succ _
      refine IsBigO.congr (f_sub_stageOrderedSeries_isBigO T (p - 1) f y j (rmv j)
        (hf.of_le (by exact_mod_cast hle)) (hstage j)) (fun h ↦ ?_)
        fun h ↦ congrArg (fun n ↦ h ^ n) hp'
      unfold rmv
      rw [sub_sub, add_sub_cancel, hp']
    have heq : ∀ h, T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ RungeKuttaTree.finsetOrderLe p,
          (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y) =
        h • ∑ j, T.b j • e j h := by
      intro h
      have hw := weightSeries_eq T (p - 1) f y h
      rw [hp'] at hw
      rw [T.update_def, add_sub_add_left_eq_sub, ← hw, ← smul_sub, ← Finset.sum_sub_distrib]
      refine congrArg (fun v : E ↦ h • v) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← smul_sub]
    exact (smul_h_sum_isBigO T.b he).congr_left fun h ↦ (heq h).symm

end NASC
