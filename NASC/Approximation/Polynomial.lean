/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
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
# Polynomial approximation

Haar spaces, alternation, interpolation remainders and Jackson approximation.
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

/-- The value at a maximum point is the interval error. -/
private theorem intervalError_eq_of_isMaxOn {a b : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc a b) (hf : IsMaxOn (fun t ↦ |f t|) (Icc a b) x) :
    intervalError a b f = |f x| := by
  rw [intervalError_def]
  exact (hf.isLUB hx).csSup_eq ⟨|f x|, x, hx, rfl⟩

/-- A continuous function attains its interval error on a nonempty compact interval. -/
private theorem exists_abs_eq_intervalError {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    ∃ x ∈ Icc a b, |f x| = intervalError a b f := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_abs.comp_continuousOn hf)
  exact ⟨x, hx, (intervalError_eq_of_isMaxOn hx hmax).symm⟩

/-- Absolute values on the interval are bounded by the interval error. -/
private theorem abs_le_intervalError {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ≤ intervalError a b f := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_abs.comp_continuousOn hf)
  rw [intervalError_eq_of_isMaxOn hy hmax]
  exact hmax hx

/-- The interval error of a continuous function on a nonempty interval is nonnegative. -/
private theorem intervalError_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) : 0 ≤ intervalError a b f := by
  obtain ⟨_, -, hx⟩ := exists_abs_eq_intervalError hf hab
  rw [← hx]
  exact abs_nonneg _

/-- Equally spaced nodes give a strictly monotone mesh of a nontrivial interval. -/
private theorem exists_strictMono_frac {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ x : Fin (n + 2) → ℝ, StrictMono x ∧ ∀ i, x i ∈ Icc a b := by
  let x : Fin (n + 2) → ℝ := fun i ↦ a + (i.val : ℝ) * (b - a) / ((n : ℝ) + 1)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hspan : 0 < b - a := sub_pos.mpr hab
  refine ⟨x, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    dsimp [x]
    simp only [Nat.cast_add, Nat.cast_one]
    have hmul : (i.val : ℝ) * (b - a) < ((i.val : ℝ) + 1) * (b - a) :=
      mul_lt_mul_of_pos_right (by linarith) hspan
    have hdiv : (i.val : ℝ) * (b - a) / ((n : ℝ) + 1) <
        ((i.val : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) :=
      (div_lt_div_iff_of_pos_right hden).2 hmul
    linarith
  · intro i
    have hi : (i.val : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · have hnonneg : 0 ≤ (i.val : ℝ) * (b - a) / ((n : ℝ) + 1) := by positivity
      linarith
    · have hle : (i.val : ℝ) * (b - a) / ((n : ℝ) + 1) ≤ b - a := by
        rw [div_le_iff₀ hden]
        calc
          (i.val : ℝ) * (b - a) ≤ ((n : ℝ) + 1) * (b - a) :=
            mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hab.le)
          _ = (b - a) * ((n : ℝ) + 1) := mul_comm _ _
      linarith

/-- A sign change of a polynomial produces a root in the open interval. -/
private theorem exists_eval_eq_zero_Ioo {p : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hsign : p.eval u * p.eval v < 0) : ∃ t ∈ Ioo u v, p.eval t = 0 := by
  have hcont : ContinuousOn (fun t ↦ p.eval t) (Icc u v) := p.continuous.continuousOn
  rcases mul_neg_iff.mp hsign with h | h
  · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' huv.le hcont ⟨h.2.le, h.1.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hte⟩
    · intro htu
      exact h.1.ne ((htu ▸ hte).symm)
    · intro htv
      exact h.2.ne (htv.symm ▸ hte)
  · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc huv.le hcont ⟨h.1.le, h.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hte⟩
    · intro htu
      exact h.1.ne (htu ▸ hte)
    · intro htv
      exact h.2.ne ((htv.symm ▸ hte).symm)

/-- Moving opposite the error on its maximum set strictly lowers the interval error. -/
private theorem exists_intervalError_sub_mul_lt {a b : ℝ} {e h : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b)) (hh : ContinuousOn h (Icc a b)) (hab : a ≤ b)
    (hsign : ∀ x ∈ Icc a b, |e x| = intervalError a b e → 0 < e x * h x) :
    ∃ ε > 0, intervalError a b (fun x ↦ e x - ε * h x) < intervalError a b e := by
  let E := intervalError a b e
  let K := {x ∈ Icc a b | |e x| = E}
  have hKclosed : IsClosed K := by
    have hpre : IsClosed (Icc a b ∩ (fun x ↦ |e x|) ⁻¹' {E}) :=
      (continuous_abs.comp_continuousOn he).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_singleton (x := E))
    have hEq : K = Icc a b ∩ (fun x ↦ |e x|) ⁻¹' {E} := by
      ext x
      simp [K, mem_inter_iff, mem_preimage]
    exact hEq ▸ hpre
  have hKcomp : IsCompact K := IsCompact.of_isClosed_subset isCompact_Icc hKclosed
    fun _ hx ↦ hx.1
  obtain ⟨x0, hx0, hx0E⟩ := exists_abs_eq_intervalError he hab
  have hKne : K.Nonempty := ⟨x0, hx0, hx0E⟩
  have hEpos : 0 < E := by
    have hprod := hsign x0 hx0 hx0E
    refine lt_of_le_of_ne (intervalError_nonneg he hab) ?_
    intro hE0
    have he0 : e x0 = 0 := by
      apply abs_eq_zero.mp
      rw [hx0E]
      simpa [E] using hE0.symm
    simp [he0] at hprod
  obtain ⟨xμ, hxμ, hμ⟩ := hKcomp.exists_isMinOn hKne
    ((he.mul hh).mono fun _ hx ↦ hx.1)
  let μ := e xμ * h xμ
  have hμpos : 0 < μ := hsign xμ hxμ.1 hxμ.2
  have hμle : ∀ x ∈ K, μ ≤ e x * h x := hμ
  obtain ⟨xρ, -, hρ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_abs.comp_continuousOn hh)
  let ρ := |h xρ|
  have hρle : ∀ x ∈ Icc a b, |h x| ≤ ρ := fun x hx ↦ hρ hx
  have hρpos : 0 < ρ := by
    have hbound : μ ≤ E * |h xμ| := by
      have habs : |e xμ * h xμ| = E * |h xμ| := by
        rw [abs_mul, hxμ.2]
      exact (le_abs_self _).trans habs.le
    have : 0 < |h xμ| := by
      apply lt_of_le_of_ne (abs_nonneg _)
      intro hz
      rw [← hz, mul_zero] at hbound
      exact hbound.not_gt hμpos
    exact this.trans_le (hρle xμ hxμ.1)
  let C := {x ∈ Icc a b | e x * h x ≤ μ / 2}
  have hCclosed : IsClosed C := by
    have hpre : IsClosed (Icc a b ∩ (fun x ↦ e x * h x) ⁻¹' Iic (μ / 2)) :=
      (he.mul hh).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := μ / 2))
    have hEq : C = Icc a b ∩ (fun x ↦ e x * h x) ⁻¹' Iic (μ / 2) := by
      ext x
      simp [C, mem_inter_iff, mem_preimage, mem_Iic]
    exact hEq ▸ hpre
  have hCcomp : IsCompact C := IsCompact.of_isClosed_subset isCompact_Icc hCclosed
    fun _ hx ↦ hx.1
  have hgap : ∃ γ > 0, ∀ x ∈ C, |e x| ≤ E - γ := by
    by_cases hCne : C.Nonempty
    · obtain ⟨xC, hxC, hmaxC⟩ := hCcomp.exists_isMaxOn hCne
        ((continuous_abs.comp_continuousOn he).mono fun _ hx ↦ hx.1)
      have hlt : |e xC| < E := by
        have hne : |e xC| ≠ E := by
          intro hEq
          have hCK : xC ∈ K := ⟨hxC.1, hEq⟩
          linarith [hμle xC hCK, hxC.2]
        exact lt_of_le_of_ne (abs_le_intervalError he hab hxC.1) hne
      refine ⟨E - |e xC|, by linarith, fun x hx ↦ ?_⟩
      have hle : |e x| ≤ |e xC| := hmaxC hx
      linarith
    · exact ⟨E, hEpos, fun x hx ↦ (hCne ⟨x, hx⟩).elim⟩
  obtain ⟨γ, hγ, hγle⟩ := hgap
  let ε := min (γ / (2 * ρ)) (μ / (2 * ρ ^ 2))
  have hεpos : 0 < ε := lt_min (div_pos hγ (by linarith))
    (div_pos hμpos (by positivity))
  have hεγ : ε * ρ ≤ γ / 2 := by
    have hle : ε ≤ γ / (2 * ρ) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hρpos)
    have hρne : ρ ≠ 0 := ne_of_gt hρpos
    field_simp [hρne] at hmul
    linarith
  have hεμ : ε * ρ ^ 2 ≤ μ / 2 := by
    have hle : ε ≤ μ / (2 * ρ ^ 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ρ)
    have hρne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hρpos)
    field_simp [hρne] at hmul
    linarith
  have habs_lt : ∀ x ∈ Icc a b, |e x - ε * h x| < E := by
    intro x hx
    by_cases hxC : x ∈ C
    · have hlin : |e x - ε * h x| ≤ |e x| + ε * |h x| := by
        rw [sub_eq_add_neg]
        calc
          |e x + -(ε * h x)| ≤ |e x| + |-(ε * h x)| := abs_add_le _ _
          _ = |e x| + |ε * h x| := by rw [abs_neg]
          _ = |e x| + ε * |h x| := by rw [abs_mul, abs_of_pos hεpos]
      have hle : |e x| + ε * |h x| ≤ E - γ / 2 := by
        calc
          |e x| + ε * |h x| ≤ (E - γ) + ε * ρ := by
            gcongr
            · exact hγle x hxC
            · exact hρle x hx
          _ ≤ (E - γ) + γ / 2 := by gcongr
          _ = E - γ / 2 := by ring
      exact (hlin.trans hle).trans_lt (by linarith)
    · have hprod : μ / 2 < e x * h x := lt_of_not_ge fun hle ↦ hxC ⟨hx, hle⟩
      have hsq : (e x - ε * h x) ^ 2 < E ^ 2 := by
        have he2 : e x ^ 2 ≤ E ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (intervalError_nonneg he hab)]
          exact abs_le_intervalError he hab hx
        have hh2 : h x ^ 2 ≤ ρ ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (le_of_lt hρpos)]
          exact hρle x hx
        have hcross : -2 * ε * (e x * h x) < -ε * μ := by nlinarith
        have hεsq : ε ^ 2 * ρ ^ 2 ≤ ε * (μ / 2) := by nlinarith [hεμ]
        nlinarith [he2, hh2, hcross, hεsq]
      have hltE : |e x - ε * h x| < |E| := (sq_lt_sq).1 hsq
      rwa [abs_of_pos hEpos] at hltE
  let g := fun x ↦ e x - ε * h x
  have hg : ContinuousOn g (Icc a b) := he.sub (continuousOn_const.mul hh)
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_abs.comp_continuousOn hg)
  refine ⟨ε, hεpos, ?_⟩
  rw [intervalError_eq_of_isMaxOn hy hmax]
  exact habs_lt y hy

/-- Equioscillation at `n + 2` points prevents every competitor of degree at most `n`
from having a smaller interval error. -/
private theorem intervalError_le_of_alternation {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {x : Fin (n + 2) → ℝ} {s : ℝ}
    (hxmono : StrictMono x) (hxmem : ∀ i, x i ∈ Icc a b) (hs : s = 1 ∨ s = -1)
    (halt : ∀ i, f (x i) - p.eval (x i) =
      s * (-1 : ℝ) ^ i.val * intervalError a b (fun t ↦ f t - p.eval t))
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    intervalError a b (fun t ↦ f t - p.eval t) ≤
      intervalError a b (fun t ↦ f t - q.eval t) := by
  let e := fun t ↦ f t - p.eval t
  let eqv := fun t ↦ f t - q.eval t
  have hqcont : ContinuousOn eqv (Icc a b) := hf.sub q.continuous.continuousOn
  let E := intervalError a b e
  by_contra hlt
  have hlt' : intervalError a b eqv < E := lt_of_not_ge hlt
  have hEpos : 0 < E := lt_of_le_of_lt (intervalError_nonneg hqcont hab.le) hlt'
  let r := p - q
  have hrdeg : r.natDegree ≤ n := (natDegree_sub_le_of_le hp hq).trans (max_le le_rfl le_rfl)
  have hs1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsign : ∀ i, s * (-1 : ℝ) ^ i.val * r.eval (x i) < 0 := by
    intro i
    have hbound := abs_le_intervalError hqcont hab.le (hxmem i)
    have hpow1 : ((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ i.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hr : r.eval (x i) = eqv (x i) - e (x i) := by
      rw [eval_sub]
      simp only [e, eqv]
      ring
    have habs : |s * (-1 : ℝ) ^ i.val| = 1 := by
      rcases hs with rfl | rfl <;> simp [abs_neg, abs_one, abs_pow]
    have hprod : s * (-1 : ℝ) ^ i.val * eqv (x i) ≤ |eqv (x i)| := by
      have hle := le_abs_self (s * (-1 : ℝ) ^ i.val * eqv (x i))
      rwa [abs_mul, habs, one_mul] at hle
    have hexi : e (x i) = s * (-1 : ℝ) ^ i.val * E := by simpa only [e, E] using halt i
    have hunit : s * (-1 : ℝ) ^ i.val * (s * (-1 : ℝ) ^ i.val) = 1 := by
      rw [mul_mul_mul_comm, hs1, hpow1, mul_one]
    have hdiff : s * (-1 : ℝ) ^ i.val * r.eval (x i) =
        s * (-1 : ℝ) ^ i.val * eqv (x i) - E := by
      rw [hr, hexi, mul_sub, ← mul_assoc, hunit, one_mul]
    have habslt : |eqv (x i)| < E := hbound.trans_lt hlt'
    linarith
  have hroot : ∀ i : Fin (n + 1), ∃ t ∈ Ioo (x i.castSucc) (x i.succ), r.eval t = 0 := by
    intro i
    have hltx : x i.castSucc < x i.succ := hxmono (Fin.castSucc_lt_succ_iff.mpr le_rfl)
    have h0 := hsign i.castSucc
    have h1 := hsign i.succ
    have hpow : (-1 : ℝ) ^ i.succ.val = -(-1 : ℝ) ^ i.castSucc.val := by
      simp [Fin.val_succ, Fin.val_castSucc, pow_succ]
    have hu : (s * (-1 : ℝ) ^ i.castSucc.val) * (s * (-1 : ℝ) ^ i.succ.val) = -1 := by
      rw [hpow, mul_mul_mul_comm, hs1, one_mul, mul_neg]
      have ha : (-1 : ℝ) ^ i.castSucc.val * (-1 : ℝ) ^ i.castSucc.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [ha]
    have hprod := mul_pos_of_neg_of_neg h0 h1
    rw [mul_mul_mul_comm, hu, neg_one_mul] at hprod
    exact exists_eval_eq_zero_Ioo hltx (neg_pos.mp hprod)
  let t : Fin (n + 1) → ℝ := fun i ↦ Classical.choose (hroot i)
  have ht : ∀ i, t i ∈ Ioo (x i.castSucc) (x i.succ) ∧ r.eval (t i) = 0 :=
    fun i ↦ Classical.choose_spec (hroot i)
  have htinj : Function.Injective t := by
    intro i j hij
    rcases lt_trichotomy i j with hltij | rfl | hgt
    · have : t i < t j := by
        have hi := (ht i).1.2
        have hj := (ht j).1.1
        have hxij : x i.succ ≤ x j.castSucc := hxmono.monotone (Fin.succ_le_castSucc_iff.mpr hltij)
        exact hi.trans_le (hxij.trans hj.le)
      exact (this.ne hij).elim
    · rfl
    · have : t j < t i := by
        have hj := (ht j).1.2
        have hi := (ht i).1.1
        have hxji : x j.succ ≤ x i.castSucc := hxmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        exact hj.trans_le (hxji.trans hi.le)
      exact (this.ne hij.symm).elim
  have hzero : r = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero r htinj
    (fun i ↦ (ht i).2) (hrdeg.trans_lt (by simp [Fintype.card_fin]))
  have hEq : intervalError a b eqv = E := by
    have hpq : p = q := sub_eq_zero.mp hzero
    simp [E, e, eqv, hpq]
  linarith

/-- Absolute value of an alternating target `σ (-1)^i E`. -/
private theorem abs_alternantTarget {σ E : ℝ} (hσ : σ = 1 ∨ σ = -1) (hE : 0 ≤ E) (i : ℕ) :
    |σ * (-1 : ℝ) ^ i * E| = E := by
  rcases hσ with rfl | rfl <;> simp [abs_mul, abs_pow, abs_neg, abs_one, abs_of_nonneg hE]

/-- The next alternating target is the negative of the current one. -/
private theorem alternantTarget_succ_neg (σ E : ℝ) (i : ℕ) :
    σ * (-1 : ℝ) ^ (i + 1) * E = -(σ * (-1 : ℝ) ^ i * E) := by
  rw [pow_succ, neg_mul_eq_mul_neg]
  ring

/-- A nonempty closed level set on a compact subinterval has a least element. -/
private theorem exists_isLeast_level {e : ℝ → ℝ} {a b lo hi c : ℝ}
    (he : ContinuousOn e (Icc a b)) (hsub : Icc lo hi ⊆ Icc a b)
    (hne : ({x ∈ Icc lo hi | e x = c}).Nonempty) :
    ∃ z, IsLeast {x ∈ Icc lo hi | e x = c} z := by
  let S := {x ∈ Icc lo hi | e x = c}
  have hclosed : IsClosed S := by
    have hpre : IsClosed (Icc lo hi ∩ (fun x ↦ e x) ⁻¹' {c}) :=
      (he.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := c))
    have hEq : S = Icc lo hi ∩ (fun x ↦ e x) ⁻¹' {c} := by
      ext x
      simp [S, mem_inter_iff, mem_preimage]
    exact hEq ▸ hpre
  exact (IsCompact.of_isClosed_subset isCompact_Icc hclosed fun _ hx ↦ hx.1).exists_isLeast hne

/-- A nonempty closed level set on a compact subinterval has a greatest element. -/
private theorem exists_isGreatest_level {e : ℝ → ℝ} {a b lo hi c : ℝ}
    (he : ContinuousOn e (Icc a b)) (hsub : Icc lo hi ⊆ Icc a b)
    (hne : ({x ∈ Icc lo hi | e x = c}).Nonempty) :
    ∃ z, IsGreatest {x ∈ Icc lo hi | e x = c} z := by
  let S := {x ∈ Icc lo hi | e x = c}
  have hclosed : IsClosed S := by
    have hpre : IsClosed (Icc lo hi ∩ (fun x ↦ e x) ⁻¹' {c}) :=
      (he.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := c))
    have hEq : S = Icc lo hi ∩ (fun x ↦ e x) ⁻¹' {c} := by
      ext x
      simp [S, mem_inter_iff, mem_preimage]
    exact hEq ▸ hpre
  exact (IsCompact.of_isClosed_subset isCompact_Icc hclosed
    fun _ hx ↦ hx.1).exists_isGreatest hne

/-- `C c - X` is monic of degree one up to sign, hence has degree one. -/
private theorem natDegree_C_sub_X (c : ℝ) : (C c - X : ℝ[X]).natDegree = 1 := by
  rw [← natDegree_neg, neg_sub, natDegree_X_sub_C]

/-- A product of `k` factors `C (d j) - X` has degree at most `k`. -/
private theorem natDegree_prod_C_sub_X_le {k : ℕ} (d : Fin k → ℝ) :
    (∏ j : Fin k, (C (d j) - X : ℝ[X])).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun j _ ↦ natDegree_C_sub_X (d j), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp

/-- There are exactly `i` indices in `Fin k` whose value is strictly less than `i`. -/
private theorem card_fin_lt {k i : ℕ} (hi : i ≤ k) :
    (Finset.univ.filter (fun j : Fin k ↦ j.val < i)).card = i := by
  let s := Finset.univ.filter (fun j : Fin k ↦ j.val < i)
  let e : Fin i ≃ {j : Fin k // j.val < i} :=
    { toFun := fun n ↦ ⟨⟨n.val, Nat.lt_of_lt_of_le n.isLt hi⟩, n.isLt⟩
      invFun := fun j ↦ ⟨j.1.val, j.2⟩
      left_inv := fun n ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have hsub : s.card = Fintype.card {j : Fin k // j.val < i} :=
    (Fintype.card_of_subtype s fun j ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]).symm
  have hcard : Fintype.card {j : Fin k // j.val < i} = i := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  rw [hsub, hcard]

/-- The signed nodal product through a phase is positive. -/
private theorem alternant_factor_pos {k : ℕ} {d : Fin k → ℝ} {y : ℝ} {i : ℕ} (hi : i ≤ k)
    (hneg : ∀ j : Fin k, j.val < i → d j < y) (hpos : ∀ j : Fin k, i ≤ j.val → y < d j) :
    0 < (-1 : ℝ) ^ i * ∏ j : Fin k, (d j - y) := by
  let p : Fin k → Prop := fun j ↦ j.val < i
  have hcard : (Finset.univ.filter p).card = i := card_fin_lt hi
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ p fun j ↦ d j - y
  have hnegprod : ∏ j ∈ Finset.univ.filter p, (d j - y) =
      (-1 : ℝ) ^ i * ∏ j ∈ Finset.univ.filter p, (y - d j) := by
    have hcongr : ∏ j ∈ Finset.univ.filter p, (d j - y) =
        ∏ j ∈ Finset.univ.filter p, (-(y - d j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [hcongr, Finset.prod_neg, hcard]
  have habs : 0 < ∏ j ∈ Finset.univ.filter p, (y - d j) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hlt : d j < y := by
      have hjv : j.val < i := by simpa [p, Finset.mem_filter] using hj
      exact hneg j hjv
    linarith
  have hrest : 0 < ∏ j ∈ Finset.univ.filter fun j ↦ ¬ p j, (d j - y) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjv : i ≤ j.val := by
      have hnot : ¬ j.val < i := by simpa [p, Finset.mem_filter] using hj
      exact Nat.le_of_not_lt hnot
    linarith [hpos j hjv]
  have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hrewrite : (-1 : ℝ) ^ i * ∏ j : Fin k, (d j - y) =
      (∏ j ∈ Finset.univ.filter p, (y - d j)) *
        ∏ j ∈ Finset.univ.filter fun j ↦ ¬ p j, (d j - y) := by
    rw [← hsplit, hnegprod, ← mul_assoc, ← mul_assoc, hsq, one_mul]
  rw [hrewrite]
  exact mul_pos habs hrest

/-- One more alternating extremum, or a proof that the next level set is empty. -/
private theorem extend_altChain {e : ℝ → ℝ} {a b σ E : ℝ} {m : ℕ}
    (he : ContinuousOn e (Icc a b)) (hE : 0 < E) (hσ : σ = 1 ∨ σ = -1)
    {x : Fin (m + 1) → ℝ} (hxmono : StrictMono x) (hxmem : ∀ i, x i ∈ Icc a b)
    (heval : ∀ i, e (x i) = σ * (-1 : ℝ) ^ i.val * E)
    (hleast : ∀ i : Fin m, IsLeast
      {t ∈ Icc (x i.castSucc) b | e t = σ * (-1 : ℝ) ^ (i.val + 1) * E} (x i.succ)) :
    (∃ y : Fin (m + 2) → ℝ, StrictMono y ∧ y 0 = x 0 ∧ (∀ i, y i ∈ Icc a b) ∧
      (∀ i, e (y i) = σ * (-1 : ℝ) ^ i.val * E) ∧
      ∀ i : Fin (m + 1), IsLeast
        {t ∈ Icc (y i.castSucc) b | e t = σ * (-1 : ℝ) ^ (i.val + 1) * E} (y i.succ)) ∨
    {t ∈ Icc (x (Fin.last m)) b | e t = σ * (-1 : ℝ) ^ (m + 1) * E} = ∅ := by
  let target := σ * (-1 : ℝ) ^ (m + 1) * E
  let S := {t ∈ Icc (x (Fin.last m)) b | e t = target}
  by_cases hne : S.Nonempty
  · have hsub : Icc (x (Fin.last m)) b ⊆ Icc a b := Icc_subset_Icc (hxmem _).1 le_rfl
    obtain ⟨z, hz⟩ := exists_isLeast_level he hsub hne
    have hlt : x (Fin.last m) < z := by
      refine lt_of_le_of_ne hz.1.1.1 fun hEq ↦ hE.ne' ?_
      have ha : σ * (-1 : ℝ) ^ m * E = -(σ * (-1 : ℝ) ^ m * E) := by
        have hex : e (x (Fin.last m)) = σ * (-1 : ℝ) ^ m * E := by rw [heval, Fin.val_last]
        have hez : e (x (Fin.last m)) = -(σ * (-1 : ℝ) ^ m * E) := by
          rw [hEq, hz.1.2]
          exact alternantTarget_succ_neg σ E m
        exact hex.symm.trans hez
      have hzero : σ * (-1 : ℝ) ^ m * E = 0 := by linarith
      rw [← abs_alternantTarget hσ hE.le m, hzero, abs_zero]
    let y : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x z
    have hL (i : Fin m) : y i.castSucc.castSucc = x i.castSucc := by simp [y]
    have hR (i : Fin m) : y i.castSucc.succ = x i.succ := by
      simp only [y]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) z x i.succ
    refine Or.inl ⟨y, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      cases i using Fin.lastCases with
      | last => simpa [y, Fin.snoc_castSucc, Fin.snoc_last] using hlt
      | cast i =>
        rw [hL i, hR i]
        exact hxmono i.castSucc_lt_succ
    · simp [y]
    · intro i
      cases i using Fin.lastCases with
      | last =>
        have hyz : y (Fin.last (m + 1)) = z := by simp [y]
        rw [hyz]
        exact hsub ⟨hz.1.1.1, hz.1.1.2⟩
      | cast i => simpa [y] using hxmem i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [y, target, Fin.val_last] using hz.1.2
      | cast i => simpa [y] using heval i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [y, target, Fin.val_last] using hz
      | cast i =>
        have hval : i.castSucc.val = i.val := by simp
        rw [hL i, hR i, hval]
        exact hleast i
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- An alternating chain of length `m + 1`, or a shorter chain that stops early. -/
private theorem exists_altChain_or_blocked {e : ℝ → ℝ} {a b z0 σ E : ℝ}
    (he : ContinuousOn e (Icc a b)) (hE : 0 < E) (hσ : σ = 1 ∨ σ = -1)
    (hz0 : z0 ∈ Icc a b) (he0 : e z0 = σ * E) (m : ℕ) :
    (∃ x : Fin (m + 1) → ℝ, StrictMono x ∧ x 0 = z0 ∧ (∀ i, x i ∈ Icc a b) ∧
      (∀ i, e (x i) = σ * (-1 : ℝ) ^ i.val * E) ∧
      ∀ i : Fin m, IsLeast
        {t ∈ Icc (x i.castSucc) b | e t = σ * (-1 : ℝ) ^ (i.val + 1) * E} (x i.succ)) ∨
    ∃ k ≤ m, ∃ x : Fin (k + 1) → ℝ, StrictMono x ∧ x 0 = z0 ∧ (∀ i, x i ∈ Icc a b) ∧
      (∀ i, e (x i) = σ * (-1 : ℝ) ^ i.val * E) ∧
      (∀ i : Fin k, IsLeast
        {t ∈ Icc (x i.castSucc) b | e t = σ * (-1 : ℝ) ^ (i.val + 1) * E} (x i.succ)) ∧
      {t ∈ Icc (x (Fin.last k)) b | e t = σ * (-1 : ℝ) ^ (k + 1) * E} = ∅ := by
  induction m with
  | zero =>
      refine Or.inl ⟨fun _ ↦ z0, ?_, rfl, fun _ ↦ hz0, ?_, fun i ↦ i.elim0⟩
      · rw [Fin.strictMono_iff_lt_succ]; intro i; exact i.elim0
      · intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega); simpa [hi, pow_zero] using he0
  | succ m ih =>
      rcases ih with ⟨x, hxmono, hx0, hxmem, heval, hleast⟩ |
        ⟨k, hk, x, hxmono, hx0, hxmem, heval, hleast, hempty⟩
      · rcases extend_altChain he hE hσ hxmono hxmem heval hleast with
          ⟨y, hmy, hy0, hymem, hey, hyleast⟩ | hempty
        · exact Or.inl ⟨y, hmy, hy0.trans hx0, hymem, hey, hyleast⟩
        · exact Or.inr ⟨m, Nat.le_succ m, x, hxmono, hx0, hxmem, heval, hleast, hempty⟩
      · exact Or.inr ⟨k, hk.trans (Nat.le_succ m), x, hxmono, hx0, hxmem, heval, hleast, hempty⟩

/-- A blocked alternant of length at most `n` is improved by a polynomial of degree
at most `n`. -/
private theorem exists_natDegree_le_intervalError_lt_of_blocked
    {e : ℝ → ℝ} {a b σ E : ℝ} {k n : ℕ} {x : Fin (k + 1) → ℝ} {p : ℝ[X]}
    (he : ContinuousOn e (Icc a b)) (hab : a ≤ b) (hE : 0 < E) (hσ : σ = 1 ∨ σ = -1)
    (hEeq : intervalError a b e = E) (hxmono : StrictMono x)
    (hxmem : ∀ i, x i ∈ Icc a b)
    (heval : ∀ i, e (x i) = σ * (-1 : ℝ) ^ i.val * E)
    (hleast : ∀ i : Fin k, IsLeast {t ∈ Icc (x i.castSucc) b |
      e t = σ * (-1 : ℝ) ^ (i.val + 1) * E} (x i.succ))
    (hempty : {t ∈ Icc (x (Fin.last k)) b | e t = σ * (-1 : ℝ) ^ (k + 1) * E} = ∅)
    (h0 : IsLeast {t ∈ Icc a b | |e t| = E} (x 0)) (hk : k ≤ n)
    (hp : p.natDegree ≤ n) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧
      intervalError a b (fun t ↦ e t - (q.eval t - p.eval t)) < E := by
  have hdiv : ∀ j : Fin k, ∃ w, IsGreatest
      {t ∈ Icc (x j.castSucc) (x j.succ) | e t = σ * (-1 : ℝ) ^ j.val * E} w ∧
      w < x j.succ := by
    intro j
    have hsub := Icc_subset_Icc (hxmem j.castSucc).1 (hxmem j.succ).2
    have hne : ({t ∈ Icc (x j.castSucc) (x j.succ) |
        e t = σ * (-1 : ℝ) ^ j.val * E}).Nonempty :=
      ⟨x j.castSucc, ⟨le_rfl, (hxmono j.castSucc_lt_succ).le⟩,
        by rw [heval, Fin.val_castSucc]⟩
    obtain ⟨w, hw⟩ := exists_isGreatest_level he hsub hne
    refine ⟨w, hw, lt_of_le_of_ne hw.1.1.2 fun hEq ↦ hE.ne' ?_⟩
    have hex : e (x j.succ) = σ * (-1 : ℝ) ^ (j.val + 1) * E := by
      simpa [Fin.val_succ] using heval j.succ
    have hez : e (x j.succ) = σ * (-1 : ℝ) ^ j.val * E := by rw [← hEq, hw.1.2]
    have ha : σ * (-1 : ℝ) ^ j.val * E = -(σ * (-1 : ℝ) ^ j.val * E) :=
      hez.symm.trans (hex.trans (alternantTarget_succ_neg σ E j.val))
    have hz : σ * (-1 : ℝ) ^ j.val * E = 0 := by linarith
    rw [← abs_alternantTarget hσ hE.le j.val, hz, abs_zero]
  choose w hw using hdiv
  let d : Fin k → ℝ := fun j ↦ (w j + x j.succ) / 2
  have hd : ∀ j, w j < d j ∧ d j < x j.succ := by
    intro j; have hlt := (hw j).2; constructor <;> simp only [d] <;> linarith
  let δ : ℝ[X] := ∏ j : Fin k, (C (d j) - X)
  have hsign : ∀ y ∈ Icc a b, |e y| = E → 0 < e y * (σ * δ.eval y) := by
    intro y hy hyE
    let s := Finset.univ.filter (fun j : Fin (k + 1) ↦ x j ≤ y)
    have hsne : s.Nonempty :=
      ⟨0, by simpa [s, Finset.mem_filter] using h0.2 ⟨hy, hyE⟩⟩
    let i := s.max' hsne
    obtain ⟨himem, hib⟩ := Finset.isGreatest_max' (s := s) hsne
    have hix : x i ≤ y := by simpa [s, Finset.mem_filter] using himem
    have himax (j : Fin (k + 1)) (hj : x j ≤ y) : j ≤ i :=
      hib (by simpa [s, Finset.mem_filter] using hj)
    have hey : e y = σ * (-1 : ℝ) ^ i.val * E := by
      rcases abs_eq_abs.mp
          (hyE.trans (abs_alternantTarget hσ hE.le i.val).symm) with hey | hey
      · exact hey
      · obtain ⟨j, hj⟩ | hj := i.eq_castSucc_or_eq_last
        · have hix' : x j.castSucc ≤ y := by simpa [hj] using hix
          have hmem : y ∈ {t ∈ Icc (x j.castSucc) b |
              e t = σ * (-1 : ℝ) ^ (j.val + 1) * E} :=
            ⟨⟨hix', hy.2⟩, by
              rw [hey, hj, Fin.val_castSucc]
              exact (alternantTarget_succ_neg σ E j.val).symm⟩
          have hle : j.succ ≤ j.castSucc := by simpa [hj] using himax j.succ ((hleast j).2 hmem)
          exact False.elim (not_le_of_gt j.castSucc_lt_succ hle)
        · have hix' : x (Fin.last k) ≤ y := by simpa [hj] using hix
          have hmem : y ∈ {t ∈ Icc (x (Fin.last k)) b |
              e t = σ * (-1 : ℝ) ^ (k + 1) * E} :=
            ⟨⟨hix', hy.2⟩, by
              rw [hey, hj, Fin.val_last]
              exact (alternantTarget_succ_neg σ E k).symm⟩
          cases hempty ▸ hmem
    have hsep : 0 < (-1 : ℝ) ^ i.val * ∏ j : Fin k, (d j - y) := by
      refine alternant_factor_pos (Nat.le_of_lt_succ i.isLt) ?_ ?_
      · intro j hjv
        have hle : j.succ ≤ i := by rw [Fin.le_def]; simp only [Fin.val_succ]; omega
        exact (hd j).2.trans_le ((hxmono.monotone hle).trans hix)
      · intro j hjv
        by_cases hji : j.val = i.val
        · have hiEq : i = j.castSucc := Fin.ext (by simp [Fin.val_castSucc, hji])
          have hys : y < x j.succ := lt_of_not_ge fun hge ↦ by
            have hle := himax j.succ hge; rw [Fin.le_def, hiEq] at hle
            simp [Fin.val_succ, Fin.val_castSucc] at hle
          exact ((hw j).1.2 ⟨⟨by simpa [hiEq] using hix, hys.le⟩,
            by rw [hey, hiEq, Fin.val_castSucc]⟩).trans_lt (hd j).1
        · have hyx : y < x j.castSucc := lt_of_not_ge fun hge ↦ by
            have hle := himax j.castSucc hge; rw [Fin.le_def] at hle
            simp only [Fin.val_castSucc] at hle; omega
          exact (hyx.trans_le (hw j).1.1.1.1).trans (hd j).1
    have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hprod : δ.eval y = ∏ j : Fin k, (d j - y) := by
      simp [δ, eval_prod, eval_sub, eval_C, eval_X]
    have hmul : e y * (σ * δ.eval y) =
        E * ((-1 : ℝ) ^ i.val * ∏ j : Fin k, (d j - y)) := by
      rw [hey, hprod]
      calc
        (σ * (-1 : ℝ) ^ i.val * E) * (σ * ∏ j : Fin k, (d j - y)) =
            (σ * σ) * (E * ((-1 : ℝ) ^ i.val * ∏ j : Fin k, (d j - y))) := by ring
        _ = E * ((-1 : ℝ) ^ i.val * ∏ j : Fin k, (d j - y)) := by rw [hσ1, one_mul]
    rw [hmul]; exact mul_pos hE hsep
  obtain ⟨ε, -, hlt⟩ := exists_intervalError_sub_mul_lt he
    (continuousOn_const.mul δ.continuous.continuousOn) hab fun y hy habs ↦
      hsign y hy (habs.trans hEeq)
  refine ⟨p + C (σ * ε) * δ, natDegree_add_le_of_degree_le hp <|
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_C_sub_X_le d).trans hk), ?_⟩
  have hEqf : (fun t ↦ e t - ((p + C (σ * ε) * δ).eval t - p.eval t)) =
      fun t ↦ e t - ε * (σ * δ.eval t) := by ext t; rw [eval_add, eval_mul, eval_C]; ring
  rw [hEqf]; rwa [hEeq] at hlt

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
  constructor
  · intro hbest
    let e : ℝ → ℝ := fun t ↦ f t - p.eval t
    have he : ContinuousOn e (Icc a b) := hf.sub p.continuous.continuousOn
    let E := intervalError a b e
    by_cases hEz : E = 0
    · obtain ⟨x, hxmono, hxmem⟩ := exists_strictMono_frac hab n
      refine ⟨x, 1, hxmono, hxmem, Or.inl rfl, fun i ↦ ?_⟩
      have hz : e (x i) = 0 := abs_eq_zero.mp <| le_antisymm
        (by simpa [E, hEz] using abs_le_intervalError he hab.le (hxmem i)) (abs_nonneg _)
      simp [e, E, hEz, hz]
    · have hEpos : 0 < E := lt_of_le_of_ne (intervalError_nonneg he hab.le) (Ne.symm hEz)
      let K := {t ∈ Icc a b | |e t| = E}
      have hKc : IsClosed K := by
        convert (continuous_abs.comp_continuousOn he).preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_singleton (x := E)) using 1
        ext t; simp [K, mem_inter_iff, mem_preimage]
      obtain ⟨t0, ht0, ht0E⟩ := exists_abs_eq_intervalError he hab.le
      obtain ⟨z0, hz0⟩ :=
        (IsCompact.of_isClosed_subset isCompact_Icc hKc fun _ h ↦ h.1).exists_isLeast
          (⟨t0, ht0, ht0E⟩ : K.Nonempty)
      obtain ⟨σ, hσ, he0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ e z0 = σ * E := by
        rcases (abs_eq (a := e z0) (b := E)
          (intervalError_nonneg he hab.le)).mp hz0.1.2 with h | h
        · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
        · exact ⟨-1, Or.inr rfl, by rw [h, neg_eq_neg_one_mul]⟩
      rcases exists_altChain_or_blocked he hEpos hσ hz0.1.1 he0 (n + 1) with
        ⟨x, hxmono, -, hxmem, heval, -⟩ |
        ⟨k, hk, x, hxmono, hx0, hxmem, heval, hleast, hempty⟩
      · exact ⟨x, σ, hxmono, hxmem, hσ, heval⟩
      · rcases lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨q, hq, hltq⟩ := exists_natDegree_le_intervalError_lt_of_blocked he hab.le
            hEpos hσ rfl hxmono hxmem heval hleast hempty (hx0.symm ▸ hz0)
            (Nat.le_of_lt_succ hlt) hp
          have hfun : (fun t ↦ f t - q.eval t) =
              fun t ↦ e t - (q.eval t - p.eval t) := by
            ext t; simp only [e]; ring
          have hcmp := by simpa [hfun] using hbest q hq
          exact False.elim (hcmp.not_gt hltq)
        · exact ⟨x, σ, hxmono, hxmem, hσ, heval⟩
  · rintro ⟨x, s, hxmono, hxmem, hs, halt⟩ q hq
    exact intervalError_le_of_alternation hab hf hp hxmono hxmem hs halt hq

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

end NASC
