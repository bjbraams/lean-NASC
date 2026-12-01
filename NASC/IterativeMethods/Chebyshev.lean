/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.EigenvalueMethods
public import NASC.IterativeMethods.SOR

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Chebyshev semi-iteration

The minimax property of the scaled Chebyshev polynomial on a spectral interval.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace ComplexOrder
open Filter Matrix Polynomial

/-- Beyond either endpoint, a polynomial bounded by one on the unit interval is dominated
in absolute value by the Chebyshev polynomial of its degree bound. -/
private theorem abs_eval_le_abs_eval_chebyshev {m : ℕ} {p : ℝ[X]} {x : ℝ}
    (hp : p.natDegree ≤ m) (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1)
    (hx : 1 ≤ |x|) : |p.eval x| ≤ |(Chebyshev.T ℝ m).eval x| := by
  have bound {q : ℝ[X]} {y : ℝ} (hq : q.natDegree ≤ m)
      (hbq : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |q.eval z| ≤ 1) (hy : 1 ≤ y) :
      |q.eval y| ≤ |(Chebyshev.T ℝ m).eval y| := by
    have ext (r : ℝ[X]) (hr : r.natDegree ≤ m)
        (hbr : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r.eval z| ≤ 1) :
        r.eval y ≤ (Chebyshev.T ℝ m).eval y := by
      -- Mathlib's extremal derivative theorem includes the polynomial itself at order zero.
      simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy
        ((natDegree_le_iff_degree_le).mp hr) hbr
    have hn : (-q).natDegree ≤ m := by simpa using hq
    have hbn : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(-q).eval z| ≤ 1 := by simpa using hbq
    exact (abs_le.mpr ⟨by simpa using neg_le_neg (ext _ hn hbn), ext _ hq hbq⟩).trans
      (le_abs_self _)
  by_cases h : 0 ≤ x
  · exact bound hp hb (by simpa [abs_of_nonneg h] using hx)
  · have hx' : 1 ≤ -x := by simpa [abs_of_neg (lt_of_not_ge h)] using hx
    have hdeg : (p.comp (-X)).natDegree ≤ m :=
      natDegree_comp_le.trans (by simpa using hp)
    have hb' (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |(p.comp (-X)).eval y| ≤ 1 := by
      simpa using hb (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he : |(Chebyshev.T ℝ m).eval (-x)| = |(Chebyshev.T ℝ m).eval x| := by
      rw [Chebyshev.T_eval_neg, abs_mul]
      simp
    simpa only [eval_comp, eval_neg, eval_X, neg_neg, he] using bound hdeg hb' hx'

/-- An affine substitution preserves a polynomial degree bound. -/
private theorem natDegree_comp_affine_le {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m)
    {c d : ℝ} (hc : c ≠ 0) : (p.comp (C c * X + C d)).natDegree ≤ m := by
  exact natDegree_comp_le.trans (by rwa [natDegree_add_C, natDegree_C_mul_X _ hc, mul_one])

/-- The normalized affine transform of the Chebyshev polynomial attains its uniform bound
at the right endpoint. -/
private theorem exists_chebyshev_affine_attainer {a b c d t : ℝ} {m : ℕ}
    (hab : a < b) (hc : 0 < c) (hb : d + c = b) (ht_eval : c * t + d = 1)
    (hpair : ∀ y, y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b)
    (hTt : 0 < |(Chebyshev.T ℝ m).eval t|) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 1 = 1 ∧
      1 / |(Chebyshev.T ℝ m).eval t| = sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b) := by
  let T := Chebyshev.T ℝ m
  have hT : T.natDegree ≤ m := by simp [T, Chebyshev.natDegree_T]
  have ht : (1 - d) / c = t := by
    apply (div_eq_iff hc.ne').mpr
    linarith only [ht_eval, mul_comm c t]
  let p := C (T.eval t)⁻¹ * T.comp (C c⁻¹ * X + C (-d / c))
  have hpe (x : ℝ) : p.eval x = (T.eval t)⁻¹ * T.eval ((x - d) / c) := by
    dsimp only [p]
    rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
    congr 1
    field_simp [hc.ne']
    ring_nf
  refine ⟨p, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hT (inv_ne_zero hc.ne'))
  · rw [hpe, ht, inv_mul_cancel₀ (abs_pos.mp hTt)]
  · refine (IsGreatest.csSup_eq ?_).symm
    refine ⟨⟨b, ⟨hab.le, le_rfl⟩, ?_⟩, ?_⟩
    · have hbc : (b - d) / c = 1 := by rw [← hb, add_sub_cancel_left, div_self hc.ne']
      dsimp only
      rw [hpe, hbc, Chebyshev.T_eval_one, mul_one, abs_inv, one_div]
    · rintro _ ⟨x, hx, rfl⟩
      have hid : c * ((x - d) / c) + d = x := by
        rw [mul_comm c, div_mul_cancel₀ _ hc.ne', sub_add_cancel]
      have hy : (x - d) / c ∈ Set.Icc (-1 : ℝ) 1 := (hpair _).mpr (by rwa [hid])
      -- Mathlib bounds Chebyshev polynomials by one on the canonical interval.
      have he : |T.eval ((x - d) / c)| ≤ 1 :=
        abs_le.mpr (Chebyshev.eval_T_real_mem_Icc _ hy)
      dsimp only
      rw [hpe, abs_mul, abs_inv, one_div]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (abs_nonneg _))

/-- Normalizing the interval bound and changing variables gives a lower bound for
every polynomial with the prescribed normalization. -/
private theorem one_div_abs_eval_chebyshev_le_csSup {p : ℝ[X]} {a b c d t : ℝ} {m : ℕ}
    (hab : a < b) (hc : 0 < c) (ht : 1 ≤ |t|) (ht_eval : c * t + d = 1)
    (hpair : ∀ y, y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b)
    (hTt : 0 < |(Chebyshev.T ℝ m).eval t|) (hp : p.natDegree ≤ m) (hp₁ : p.eval 1 = 1) :
    1 / |(Chebyshev.T ℝ m).eval t| ≤ sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b) := by
  let M := sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)
  have hM (x : ℝ) (hx : x ∈ Set.Icc a b) : |p.eval x| ≤ M :=
    le_csSup (isCompact_Icc.image p.continuous.abs).bddAbove ⟨x, hx, rfl⟩
  have hMpos : 0 < M := by
    by_contra! hz
    have he : p = 0 := p.eq_zero_of_infinite_isRoot <| (Set.Ioo_infinite hab).mono
      fun x hx ↦ abs_eq_zero.mp (le_antisymm ((hM x (Set.Ioo_subset_Icc_self hx)).trans hz)
        (abs_nonneg _))
    simp [he] at hp₁
  let q := C M⁻¹ * p.comp (C c * X + C d)
  have hqd : q.natDegree ≤ m := (natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hp hc.ne')
  have hqe (x : ℝ) : q.eval x = M⁻¹ * p.eval (c * x + d) := by simp [q, eval_comp]
  have hqb (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |q.eval x| ≤ 1 := by
    rw [hqe, abs_mul, abs_of_nonneg (inv_nonneg.mpr hMpos.le), ← inv_mul_cancel₀ hMpos.ne']
    exact mul_le_mul_of_nonneg_left (hM _ ((hpair _).mp hx)) (inv_nonneg.mpr hMpos.le)
  have h := abs_eval_le_abs_eval_chebyshev hqd hqb ht
  rw [hqe, ht_eval, hp₁, mul_one, abs_of_nonneg (inv_nonneg.mpr hMpos.le)] at h
  exact (div_le_iff₀ hTt).mpr (by
    simpa [mul_comm] using (inv_le_iff_one_le_mul₀' hMpos).mp h)


/-- **Gap 5.11.** The rescaled Chebyshev polynomial attains the semi-iteration minimax
budget on a spectral interval `[a, b]` that does not contain `1`, on either side of it. -/
theorem isLeast_chebyshevSemiIteration {a b : ℝ} (hab : a < b) (h₁ : 1 ∉ Set.Icc a b)
    (m : ℕ) :
    IsLeast {t : ℝ | ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 1 = 1 ∧
      t = sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)}
      (1 / |(Polynomial.Chebyshev.T ℝ m).eval ((2 - a - b) / (b - a))|) := by
  let c : ℝ := (b - a) / 2
  let d : ℝ := (a + b) / 2
  let t : ℝ := (1 - d) / c
  let T := Chebyshev.T ℝ m
  have hc : 0 < c := by dsimp only [c]; linarith
  have ha : d - c = a := by dsimp only [c, d]; ring_nf
  have hb : d + c = b := by dsimp only [c, d]; ring_nf
  have hpair (y : ℝ) : y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b := by
    rw [← ha, ← hb]
    constructor
    · intro hy
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hy.1 hc.le],
        by nlinarith [mul_le_mul_of_nonneg_left hy.2 hc.le]⟩
    · intro hy
      refine ⟨(mul_le_mul_iff_left₀ hc).mp ?_, (mul_le_mul_iff_left₀ hc).mp ?_⟩
      · linarith [hy.1]
      · linarith [hy.2]
  have ht_eval : c * t + d = 1 := by
    dsimp only [t]
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
    ring_nf
  have ht : 1 ≤ |t| := by
    by_contra! h
    have hmem := (hpair t).mp ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    exact h₁ (ht_eval ▸ hmem)
  have ht_explicit : t = (2 - a - b) / (b - a) := by
    dsimp only [t, c, d]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring_nf
  rw [← ht_explicit]
  -- Folding `T` keeps the minimizing value and its witness in the same notation.
  change IsLeast _ (1 / |T.eval t|)
  have hTt : 0 < |T.eval t| := by
    have h := abs_eval_le_abs_eval_chebyshev (p := (1 : ℝ[X])) (m := m) (by simp)
      (by simp) ht
    simp only [eval_one, abs_one] at h
    exact zero_lt_one.trans_le h
  exact ⟨exists_chebyshev_affine_attainer hab hc hb ht_eval hpair hTt,
    fun _ ⟨p, hp, hp₁, ht'⟩ ↦ ht' ▸
      one_div_abs_eval_chebyshev_le_csSup hab hc ht ht_eval hpair hTt hp hp₁⟩

end NASC
