/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Support.BestApproximation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import NASC.LowRankApproximation
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Sparse grids and tractability

Cardinality of sparse grid index sets and tractability of tensor products.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-- Sparse-grid hierarchical indices: level vectors `l` of total level below `n`, and for each
coordinate one of the $2^{l_j}$ odd nodes of the offset level $l_j$. -/
def SparseGridIndex (d n : ℕ) : Type :=
  Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n}, ∀ j : Fin d, Fin (2 ^ (l.val j).val)

/-- The concrete finite indexing of the sparse-grid hierarchical nodes. -/
instance instFintypeSparseGridIndex (d n : ℕ) : Fintype (SparseGridIndex d n) :=
  inferInstanceAs (Fintype (Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n},
    ∀ j : Fin d, Fin (2 ^ (l.val j).val)))

/-- The defining formula of `NASC.SparseGridIndex`. -/
theorem sparseGridIndex_def (d n : ℕ) :
    SparseGridIndex d n =
      Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n}, ∀ j : Fin d, Fin (2 ^ (l.val j).val) :=
  (rfl)

/-- Level vectors of fixed total level are equivalent to multisets of coordinate labels. -/
private def sparseGridLevelEquiv (d n : ℕ) (i : Fin n) :
    {l : {l : Fin d → Fin n // ∑ j, (l j).val < n} //
      ∑ j, (l.val j).val = i.val} ≃ Sym (Fin d) i.val := by
  let e : {l : {l : Fin d → Fin n // ∑ j, (l j).val < n} //
      ∑ j, (l.val j).val = i.val} ≃ {l : Fin d → ℕ // ∑ j, l j = i.val} :=
    { toFun := fun l ↦ ⟨fun j ↦ (l.val.val j).val, l.property⟩
      invFun := fun l ↦
        let x (j : Fin d) : Fin n := ⟨l.val j, by
          have hj : l.val j ≤ ∑ k, l.val k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          exact hj.trans_lt (l.property.symm ▸ i.isLt)⟩
        ⟨⟨x, l.property.symm ▸ i.isLt⟩, l.property⟩
      left_inv := fun l ↦ Subtype.ext (Subtype.ext (funext fun j ↦ Fin.ext rfl))
      right_inv := fun l ↦ Subtype.ext (funext fun _ ↦ rfl) }
  exact e.trans (Sym.equivNatSumOfFintype (Fin d) i.val).symm

/-- **Gap 24.2.** The sparse-grid node count is the weighted sum of the
numbers of level vectors at each total level. -/
theorem card_sparseGridIndex (d n : ℕ) (hd : 0 < d) :
    Fintype.card (SparseGridIndex d n) =
      ∑ i ∈ Finset.range n, 2 ^ i * (d - 1 + i).choose (d - 1) := by
  classical
  let L := {l : Fin d → Fin n // ∑ j, (l j).val < n}
  let level (l : L) : Fin n := ⟨∑ j, (l.val j).val, l.property⟩
  calc
    Fintype.card (SparseGridIndex d n) = ∑ l : L, 2 ^ (level l).val := by
      have h : Fintype.card (Σ l : L, ∀ j : Fin d, Fin (2 ^ (l.val j).val)) =
          ∑ l : L, Fintype.card (∀ j : Fin d, Fin (2 ^ (l.val j).val)) :=
        Fintype.card_sigma
      have he : Fintype.card (SparseGridIndex d n) = Fintype.card (Σ l : L,
          ∀ j : Fin d, Fin (2 ^ (l.val j).val)) :=
        Fintype.card_congr (Equiv.cast (sparseGridIndex_def d n))
      rw [he]
      simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, level] using h
    _ = ∑ p : Σ i : Fin n, {l : L // level l = i}, 2 ^ p.1.val :=
      Fintype.sum_equiv (Equiv.sigmaFiberEquiv level).symm _ _ (fun _ ↦ rfl)
    _ = ∑ i : Fin n, ∑ _ : {l : L // level l = i}, 2 ^ i.val :=
      Fintype.sum_sigma (fun p : Σ i : Fin n, {l : L // level l = i} ↦ 2 ^ p.1.val)
    _ = ∑ i : Fin n, 2 ^ i.val * (d - 1 + i.val).choose (d - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcard : Fintype.card {l : L // level l = i} = Fintype.card (Sym (Fin d) i.val) :=
        Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Fin.ext_iff).trans
          (sparseGridLevelEquiv d n i))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Sym.card_sym_eq_choose,
        Fintype.card_fin, mul_comm]
      have he : d + i.val - 1 = i.val + (d - 1) := by omega
      rw [he, Nat.choose_symm_add, add_comm]
      rfl
    _ = _ := Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i * (d - 1 + i).choose (d - 1)) n

/-- Substitute the accuracy that makes the information cost bound equal to the
chosen index. -/
private theorem rpow_le_sq_div_of_tractability {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hmono : Antitone u) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, u n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-p))
    {k : ℕ} (hk : a < k) : u k ^ p ≤ (a / (k : ℝ)) ^ 2 := by
  let b := a / (k : ℝ)
  have hk₀ : 0 < (k : ℝ) := ha.trans hk
  have hb : 0 < b := div_pos ha hk₀
  have hb₁ : b < 1 := (div_lt_one hk₀).mpr hk
  let ε := b ^ p⁻¹
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hb _, Real.rpow_lt_one hb.le hb₁ (inv_pos.mpr hp)⟩
  have hεp : ε ^ p = b := Real.rpow_inv_rpow hb.le hp.ne'
  obtain ⟨n, hn, hn'⟩ := h ε hε
  have heq : a * ε ^ (-p) = k := by
    rw [Real.rpow_neg hε.1.le, hεp]
    dsimp only [b]
    field_simp
  rw [heq] at hn'
  have hnk : n ≤ k := by exact_mod_cast hn'
  calc
    u k ^ p ≤ (ε ^ (2 : ℕ)) ^ p := Real.rpow_le_rpow (hu k) ((hmono hnk).trans hn) hp.le
    _ = (ε ^ p) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast_mul hε.1.le, ← Real.rpow_mul_natCast hε.1.le, mul_comm]
    _ = b ^ 2 := by rw [hεp]

/-- The inverse squares of the positive integers are summable. -/
private theorem summable_inv_nat_add_one_sq : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- A polynomial cost bound yields a summable tail by comparison with the
inverse squares. -/
private theorem summable_tail_of_tractability {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hmono : Antitone u) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, u n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-p)) :
    let m := Nat.ceil (2 * a)
    Summable (fun j : ℕ ↦ u (m + j) ^ p) ∧
      (∑' j : ℕ, u (m + j) ^ p) ≤ a ^ 2 * ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹ := by
  let m := Nat.ceil (2 * a)
  have ham : a < (m : ℝ) := (by linarith : a < 2 * a).trans_le (Nat.le_ceil _)
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (ha.trans ham))
  have hle (j : ℕ) : u (m + j) ^ p ≤ a ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hmj : a < ((m + j : ℕ) : ℝ) := ham.trans_le (by exact_mod_cast Nat.le_add_right m j)
    refine (rpow_le_sq_div_of_tractability hu hmono ha hp h hmj).trans ?_
    rw [div_pow, div_eq_mul_inv]
    gcongr
    exact_mod_cast (show j + 1 ≤ m + j by omega)
  have hs := summable_inv_nat_add_one_sq.mul_left (a ^ 2)
  have hsum := hs.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hu (m + j)) _) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left]

/-- An antitone sequence whose power tail is summable is bounded at any index by
the corresponding arithmetic mean of the tail. -/
private theorem le_of_tsum_rpow_le {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hmono : Antitone u)
    {m k : ℕ} {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hS : Summable (fun j : ℕ ↦ u (m + j) ^ t))
    (h : (∑' j : ℕ, u (m + j) ^ t) ≤ ((k : ℝ) + 1) * b ^ t) : u (m + k) ≤ b := by
  apply (Real.rpow_le_rpow_iff (hu _) hb ht).mp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  calc
    ((k : ℝ) + 1) * u (m + k) ^ t = ∑ j ∈ Finset.range (k + 1), u (m + k) ^ t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ j ∈ Finset.range (k + 1), u (m + j) ^ t := by
      refine Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow (hu _) (hmono ?_) ht.le
      exact Nat.add_le_add_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) m
    _ ≤ ∑' j : ℕ, u (m + j) ^ t := hS.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (hu _) _
    _ ≤ _ := h

/-- A polynomial tractability bound implies summability of a suitable power of
the dimension-scaled spectral tails. -/
private theorem summable_tail_of_polynomial_tractability (σ : ℕ → ℕ → ℝ)
    (hpos : ∀ d j, 0 ≤ σ d j) (hmono : ∀ d, Antitone (σ d)) :
    (∃ C p q : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ (d : ℕ), 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)) →
    (∃ D C p q t : ℝ, 0 < D ∧ 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < t ∧
      ∀ d : ℕ, 0 < d →
        let m := Nat.ceil (D * (d : ℝ) ^ p)
        Summable (fun j : ℕ ↦ σ d (m + j) ^ t) ∧
          (∑' j : ℕ, σ d (m + j) ^ t) ≤ C * (d : ℝ) ^ q) := by
  rintro ⟨C, p, q, hC, hp, hq, h⟩
  let K := ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹
  have hK : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 * C, C ^ 2 * K, q, q * 2, p + 1, by positivity, by positivity, hq,
    by positivity, by positivity, ?_⟩
  intro d hd
  let a := C * (d : ℝ) ^ q
  have ha : 0 < a := mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hd) _)
  have he (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-(p + 1)) := by
    obtain ⟨n, hn, hn'⟩ := h d hd ε hε
    exact ⟨n, hn, hn'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by linarith)) ha.le)⟩
  have ht := summable_tail_of_tractability (hpos d) (hmono d) ha (by positivity) he
  rw [show 2 * a = 2 * C * (d : ℝ) ^ q by dsimp [a]; ring] at ht
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  change a ^ 2 * K = C ^ 2 * K * (d : ℝ) ^ (q * 2)
  dsimp only [a]
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _) q 2]
  norm_num
  ring

/-- **Gap 24.4.** Polynomial tractability is equivalent to a dimension-scaled
summability condition on the tail of the squared singular values. Each side forces
`σ d j → 0`, so decay is not assumed. -/
theorem polynomial_tractability_iff_summable_tail (σ : ℕ → ℕ → ℝ)
    (hpos : ∀ d j, 0 ≤ σ d j) (hmono : ∀ d, Antitone (σ d)) :
    (∃ C p q : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ (d : ℕ), 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)) ↔
    (∃ D C p q t : ℝ, 0 < D ∧ 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < t ∧
      ∀ d : ℕ, 0 < d →
        let m := Nat.ceil (D * (d : ℝ) ^ p)
        Summable (fun j : ℕ ↦ σ d (m + j) ^ t) ∧
          (∑' j : ℕ, σ d (m + j) ^ t) ≤ C * (d : ℝ) ^ q) := by
  constructor
  · exact summable_tail_of_polynomial_tractability σ hpos hmono
  · rintro ⟨D, C, p, q, t, hD, hC, hp, hq, ht, h⟩
    refine ⟨D + C + 2, 2 * t, max p q, by positivity, by positivity,
      hp.trans (le_max_left _ _), ?_⟩
    intro d hd ε hε
    let a := (d : ℝ) ^ max p q
    let e := ε ^ (2 * t)
    let m := Nat.ceil (D * (d : ℝ) ^ p)
    let k := Nat.ceil (C * (d : ℝ) ^ q / e)
    have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have ha : 1 ≤ a := Real.one_le_rpow hd₁ (hp.trans (le_max_left _ _))
    have he : 0 < e := Real.rpow_pos_of_pos hε.1 _
    have he₁ : 1 ≤ e⁻¹ := by
      apply (one_le_inv₀ he).mpr
      exact Real.rpow_le_one hε.1.le hε.2.le (by positivity)
    have hα := Real.rpow_le_rpow_of_exponent_le hd₁ (le_max_left p q)
    have hβ := Real.rpow_le_rpow_of_exponent_le hd₁ (le_max_right p q)
    have hk : C * (d : ℝ) ^ q ≤ (k : ℝ) * e := (div_le_iff₀ he).mp (Nat.le_ceil _)
    have hsq : (ε ^ (2 : ℕ)) ^ t = e := by
      dsimp only [e]
      rw [Real.rpow_mul hε.1.le, Real.rpow_ofNat]
    obtain ⟨hsum, hbound⟩ := h d hd
    refine ⟨m + k, le_of_tsum_rpow_le (hpos d) (hmono d) ht (by positivity) hsum ?_, ?_⟩
    · rw [hsq]
      exact hbound.trans (hk.trans (mul_le_mul_of_nonneg_right (by linarith) he.le))
    · rw [Nat.cast_add, Real.rpow_neg hε.1.le]
      have ha' : 1 ≤ a * e⁻¹ := one_le_mul_of_one_le_of_one_le ha he₁
      have hm₁ : (m : ℝ) ≤ D * a * e⁻¹ + a * e⁻¹ := by
        refine (Nat.ceil_lt_add_one (show 0 ≤ D * (d : ℝ) ^ p by positivity)).le.trans ?_
        have hx : D * (d : ℝ) ^ p ≤ D * a * e⁻¹ := by
          calc
            _ ≤ D * a := mul_le_mul_of_nonneg_left hα hD.le
            _ ≤ _ := le_mul_of_one_le_right (by positivity) he₁
        exact add_le_add hx ha'
      have hk₁ : (k : ℝ) ≤ C * a * e⁻¹ + a * e⁻¹ := by
        refine (Nat.ceil_lt_add_one (show 0 ≤ C * (d : ℝ) ^ q / e by positivity)).le.trans ?_
        rw [div_eq_mul_inv]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hC)
          (inv_nonneg.mpr he.le)) ha'
      exact (add_le_add hm₁ hk₁).trans_eq (by ring)

end NASC
