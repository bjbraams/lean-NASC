/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Conditioning
public import NASC.FloatingPoint.RoundingError
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import NASC.Support.Algebra
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Backward errors of matrix factorization

Componentwise bounds for rounded Gaussian elimination and Cholesky factorization.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

/-- The computed stages of unpivoted Gaussian elimination, with independently rounded
divisions, products and subtractions. The first n pivot rows lie in the m input rows. -/
def IsRoundedElimination {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (u : ℝ)
    (B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  B 0 = A ∧ ∀ k : Fin n,
    let row := Fin.castLE hnm k
    (∀ j, k ≤ j → U k j = B k.castSucc row j) ∧
    (∀ j, j < k → U k j = 0) ∧
    L row k = 1 ∧
    (∀ i, i < row → L i k = 0) ∧
    (∀ i, row < i → B k.castSucc row k ≠ 0 ∧
      HasRelativeError u (B k.castSucc i k / B k.castSucc row k) (L i k) ∧
      ∀ j, k < j → ∃ p : ℝ, HasRelativeError u (L i k * U k j) p ∧
        HasRelativeError u (B k.castSucc i j - p) (B k.succ i j))

/-- Rounded elimination starts at `A`, reads row `k` of stage `k` into `U`, has a unit pivot in
`L`, and rounds each multiplier, product and subtraction below the pivot. -/
theorem isRoundedElimination_iff {m n : ℕ} {hnm : n ≤ m} {A L : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {u : ℝ} {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ} :
    IsRoundedElimination hnm A L U u B ↔ B 0 = A ∧ ∀ k : Fin n,
      (∀ j, k ≤ j → U k j = B k.castSucc (Fin.castLE hnm k) j) ∧
      (∀ j, j < k → U k j = 0) ∧
      L (Fin.castLE hnm k) k = 1 ∧
      (∀ i, i < Fin.castLE hnm k → L i k = 0) ∧
      (∀ i, Fin.castLE hnm k < i → B k.castSucc (Fin.castLE hnm k) k ≠ 0 ∧
        HasRelativeError u (B k.castSucc i k / B k.castSucc (Fin.castLE hnm k) k) (L i k) ∧
        ∀ j, k < j → ∃ p : ℝ, HasRelativeError u (L i k * U k j) p ∧
          HasRelativeError u (B k.castSucc i j - p) (B k.succ i j)) := Iff.rfl

/-- A backward recurrence `x t = x (t + 1) / (1 + ε) + c t * (1 + δ)`, with `|ε|` and `|δ|`
at most `u`, factors `x 0` through a budget `γᵣ` on the last term and `γ_{k+1}` on summand `k`. -/
private lemma exists_factor_rounded_recurrence {u : ℝ} {r : ℕ} (hu : 0 ≤ u)
    (hr : (r : ℝ) * u < 1) (x c : ℕ → ℝ)
    (hstep : ∀ t, t < r → ∃ ε δ : ℝ, |ε| ≤ u ∧ |δ| ≤ u ∧
      x t = x (t + 1) * (1 + ε)⁻¹ + c t * (1 + δ)) :
    ∃ α : ℝ, |α| ≤ roundingGamma u r ∧ ∃ β : ℕ → ℝ,
      (∀ k, k < r → |β k| ≤ roundingGamma u (k + 1)) ∧
        x 0 = x r * (1 + α) + ∑ k ∈ Finset.range r, c k * (1 + β k) := by
  induction r with
  | zero =>
    exact ⟨0, by simp [roundingGamma_zero], fun _ => 0, fun k hk => (Nat.not_lt_zero k hk).elim,
      by simp⟩
  | succ r ih =>
    have hsmall : (r : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (Nat.le_succ r) hr
    obtain ⟨α, hα, β, hβ, hx⟩ := ih hsmall fun t ht => hstep t (Nat.lt_succ_of_lt ht)
    obtain ⟨ε, δ, hε, hδ, hrec⟩ := hstep r (Nat.lt_succ_self r)
    have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega : 1 ≤ r + 1) hr
    have hinv : |(1 + ε)⁻¹ - 1| ≤ roundingGamma u 1 := by
      simpa [_root_.zpow_neg_one] using
        abs_zpow_one_add_sub_one_le hu hu1 hε (s := -1) (Or.inr rfl)
    have hδγ : |(1 + δ) - 1| ≤ roundingGamma u 1 := by
      simpa [add_sub_cancel_left] using hδ.trans (le_roundingGamma_one hu1)
    have hα1 : |(1 + α) - 1| ≤ roundingGamma u r := by simpa [add_sub_cancel_left] using hα
    have htail : |(1 + ε)⁻¹ * (1 + α) - 1| ≤ roundingGamma u (r + 1) := by
      rw [mul_comm]; exact (abs_mul_sub_one_le hα1 hinv).trans (roundingGamma_add_add_mul_le hu hr)
    have hnew : |(1 + δ) * (1 + α) - 1| ≤ roundingGamma u (r + 1) := by
      rw [mul_comm]; exact (abs_mul_sub_one_le hα1 hδγ).trans (roundingGamma_add_add_mul_le hu hr)
    let α' := (1 + ε)⁻¹ * (1 + α) - 1
    let β' : ℕ → ℝ := fun k => if k < r then β k else (1 + δ) * (1 + α) - 1
    have hα' : 1 + α' = (1 + ε)⁻¹ * (1 + α) := by unfold α'; ring
    have hβr : 1 + β' r = (1 + δ) * (1 + α) := by unfold β'; rw [ite_eq_right (lt_irrefl r)]; ring
    have hsum : ∑ k ∈ Finset.range r, c k * (1 + β' k) =
        ∑ k ∈ Finset.range r, c k * (1 + β k) := by
      refine Finset.sum_congr rfl fun k hk => ?_; simp [β', Finset.mem_range.mp hk]
    refine ⟨α', htail, β', ?_, ?_⟩
    · intro k hk
      by_cases hkr : k < r
      · simpa [β', hkr] using hβ k hkr
      · have hk' : k = r := by omega
        simpa [β', hkr, hk'] using hnew
    · calc
        x 0 = x (r + 1) * ((1 + ε)⁻¹ * (1 + α)) +
            (∑ k ∈ Finset.range r, c k * (1 + β k) + c r * ((1 + δ) * (1 + α))) := by
          rw [hx, hrec]; ring
        _ = x (r + 1) * (1 + α') +
            (∑ k ∈ Finset.range r, c k * (1 + β' k) + c r * (1 + β' r)) := by
          rw [← hα', ← hβr, hsum]
        _ = x (r + 1) * (1 + α') + ∑ k ∈ Finset.range (r + 1), c k * (1 + β' k) := by
          rw [← Finset.sum_range_succ]

/-- A linear form with coefficients at most `γₙ` is bounded by `γₙ` times the absolute sum. -/
private lemma abs_linear_perturbation_le {u : ℝ} {n : ℕ}
    (x : ℝ) {α : ℝ} (hα : |α| ≤ roundingGamma u n) (c : ℕ → ℝ) {r : ℕ} {β : ℕ → ℝ}
    (hβ : ∀ k, k < r → |β k| ≤ roundingGamma u n) :
    |x * α + ∑ k ∈ Finset.range r, c k * β k| ≤
      roundingGamma u n * (|x| + ∑ k ∈ Finset.range r, |c k|) := by
  have hmid : |x * α| + ∑ k ∈ Finset.range r, |c k * β k| ≤
      roundingGamma u n * |x| + ∑ k ∈ Finset.range r, roundingGamma u n * |c k| := by
    refine add_le_add ?_ ?_
    · rw [abs_mul, mul_comm (roundingGamma _ _)]
      exact mul_le_mul_of_nonneg_left hα (abs_nonneg _)
    · refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul, mul_comm (roundingGamma _ _)]
      exact mul_le_mul_of_nonneg_left (hβ k (Finset.mem_range.mp hk)) (abs_nonneg _)
  calc
    |x * α + ∑ k ∈ Finset.range r, c k * β k| ≤ |x * α| + |∑ k ∈ Finset.range r, c k * β k| :=
      abs_add_le _ _
    _ ≤ |x * α| + ∑ k ∈ Finset.range r, |c k * β k| :=
      add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ roundingGamma u n * |x| + ∑ k ∈ Finset.range r, roundingGamma u n * |c k| := hmid
    _ = roundingGamma u n * (|x| + ∑ k ∈ Finset.range r, |c k|) := by rw [mul_add, Finset.mul_sum]

/-- Entries after the active prefix do not contribute, so the dot product is the prefix sum. -/
private lemma sum_eq_range_succ_of_prefix {n r : ℕ} (hr : r < n) (f : Fin n → ℝ) (c : ℕ → ℝ)
    (hmatch : ∀ k : Fin n, k.val ≤ r → f k = c k.val)
    (hzero : ∀ k : Fin n, r < k.val → f k = 0) :
    ∑ k, f k = ∑ t ∈ Finset.range r, c t + c r := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun k => k.val ≤ r) f
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val ≤ r), f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => hzero k ?_; exact lt_of_not_ge (Finset.mem_filter.mp hk).2
  rw [← hsplit, htail, add_zero, ← Finset.sum_range_succ]; refine Finset.sum_bij' (fun k _ => k.val)
    (fun t ht => ⟨t, Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_of_lt hr)⟩)
    (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_of_lt_succ (Finset.mem_range.mp ht)⟩)
    (fun k _ => Fin.ext rfl) (fun _ _ => rfl)
    (fun k hk => hmatch k (Finset.mem_filter.mp hk).2)

/-- The absolute values of the first `r` active products are at most the full absolute row sum. -/
private lemma sum_abs_prefix_le {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) {r : ℕ} (hr : r ≤ n) :
    ∑ t ∈ Finset.range r, (if ht : t < n then |L i ⟨t, ht⟩| * |U ⟨t, ht⟩ j| else 0) ≤
      ∑ k, |L i k| * |U k j| := by
  let f : ℕ → ℝ := fun t => if ht : t < n then |L i ⟨t, ht⟩| * |U ⟨t, ht⟩ j| else 0
  have hfull : ∑ k, |L i k| * |U k j| = ∑ t ∈ Finset.range n, f t := by
    rw [← Fin.sum_univ_eq_sum_range f]; refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, dite_eq_left k.isLt, Fin.eta]
  rw [hfull]; refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun t _ _ => ?_
  by_cases ht : t < n
  · rw [dite_eq_left ht]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [dite_eq_right ht]

/-- **Gap 3.3.** Rounded elimination yields an entrywise residual bound in terms of the
computed factors. -/
theorem IsRoundedElimination.abs_residual_le {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    {B : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ}
    (h : IsRoundedElimination hnm A L U u B) (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1)
    (i : Fin m) (j : Fin n) :
    |(L * U) i j - A i j| ≤ roundingGamma u n * ∑ k, |L i k| * |U k j| := by
  have hE := isRoundedElimination_iff.mp h; let r := min i.val j.val
  have hrn : r < n := lt_of_le_of_lt (min_le_right _ _) j.isLt
  have hru : (r : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (Nat.le_of_lt hrn) hn
  let x : ℕ → ℝ := fun t => if ht : t < n + 1 then B ⟨t, ht⟩ i j else 0
  let c : ℕ → ℝ := fun t => if ht : t < n then L i ⟨t, ht⟩ * U ⟨t, ht⟩ j else 0
  have hstep : ∀ t, t < r → ∃ ε δ : ℝ, |ε| ≤ u ∧ |δ| ≤ u ∧
      x t = x (t + 1) * (1 + ε)⁻¹ + c t * (1 + δ) := by
    intro t ht; have htn : t < n := ht.trans hrn; have ht1 : t + 1 < n + 1 := by omega
    let k : Fin n := ⟨t, htn⟩; have hrow : Fin.castLE hnm k < i := by
      rw [Fin.lt_def, Fin.val_castLE]; exact ht.trans_le (min_le_left _ _)
    have hcol : k < j := by
      rw [Fin.lt_def]; exact ht.trans_le (min_le_right _ _)
    rcases hE.2 k with ⟨-, -, -, -, hbelow⟩; rcases hbelow i hrow with ⟨-, -, hj⟩
    obtain ⟨p, hp, hsub⟩ := hj j hcol; obtain ⟨δ, hδ, hpδ⟩ := (hasRelativeError_iff u _ _).mp hp
    obtain ⟨ε, hε, hεeq⟩ := (hasRelativeError_iff u _ _).mp hsub; have hεne : 1 + ε ≠ 0 := by
      have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega : 1 ≤ n) hn
      linarith [abs_le.mp hε]
    have hxt : x t = B k.castSucc i j := by
      have hidx : (⟨t, Nat.lt_succ_of_lt htn⟩ : Fin (n + 1)) = k.castSucc :=
        Fin.ext (by simp [k])
      dsimp only [x]; rw [dite_eq_left (Nat.lt_succ_of_lt htn), hidx]
    have hxt1 : x (t + 1) = B k.succ i j := by
      have hidx : (⟨t + 1, ht1⟩ : Fin (n + 1)) = k.succ := Fin.ext (by simp [k])
      dsimp only [x]; rw [dite_eq_left ht1, hidx]
    have hct : c t = L i k * U k j := by simp [c, dite_eq_left htn, k]
    refine ⟨ε, δ, hε, hδ, ?_⟩
    rw [hxt, hxt1, hct]; have hmul : B k.succ i j =
        (B k.castSucc i j - L i k * U k j * (1 + δ)) * (1 + ε) := by simpa [hpδ] using hεeq
    have hback : B k.succ i j * (1 + ε)⁻¹ =
        B k.castSucc i j - L i k * U k j * (1 + δ) := by
      rw [hmul, mul_assoc, mul_inv_cancel₀ hεne, mul_one]
    exact (sub_eq_iff_eq_add.mp hback.symm)
  obtain ⟨α, hα, β, hβ, hx⟩ := exists_factor_rounded_recurrence hu hru x c hstep
  have hxA : x 0 = A i j := by simp [x, hE.1]
  have hprod : (L * U) i j = ∑ t ∈ Finset.range r, c t + c r := by
    rw [Matrix.mul_apply]; refine sum_eq_range_succ_of_prefix hrn (fun k => L i k * U k j) c ?_ ?_
    · intro k hk
      simp [c, dite_eq_left (hk.trans_lt hrn), Fin.eta]
    · intro k hk
      by_cases hij : i.val ≤ j.val
      · have hLi : L i k = 0 := by
          have hlt : i < Fin.castLE hnm k := by
            rw [Fin.lt_def, Fin.val_castLE]; dsimp only [r] at hk; rwa [min_eq_left hij] at hk
          exact (hE.2 k).2.2.2.1 i hlt
        rw [hLi, zero_mul]
      · have hU0 : U k j = 0 := by
          have hlt : j < k := by
            rw [Fin.lt_def]; dsimp only [r] at hk; rwa [min_eq_right (le_of_not_ge hij)] at hk
          exact (hE.2 k).2.1 j hlt
        rw [hU0, mul_zero]
  have habs : |c r| + ∑ t ∈ Finset.range r, |c t| ≤ ∑ k, |L i k| * |U k j| := by
    rw [add_comm, ← Finset.sum_range_succ]; have hcong : ∑ t ∈ Finset.range (r + 1), |c t| =
        ∑ t ∈ Finset.range (r + 1),
          (if ht : t < n then |L i ⟨t, ht⟩| * |U ⟨t, ht⟩ j| else 0) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htn : t < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_of_lt hrn)
      simp [c, dite_eq_left htn, abs_mul]
    rw [hcong]; exact sum_abs_prefix_le L U i j (Nat.succ_le_of_lt hrn)
  have hγ (t : ℕ) (ht : t ≤ r + 1) : roundingGamma u t ≤ roundingGamma u n :=
    roundingGamma_mono hu (ht.trans (Nat.succ_le_of_lt hrn)) hn
  have hform : ∃ θ : ℝ, |θ| ≤ roundingGamma u n ∧
      A i j - (L * U) i j = c r * θ + ∑ t ∈ Finset.range r, c t * β t := by
    have hsplit : ∑ t ∈ Finset.range r, c t * (1 + β t) =
        ∑ t ∈ Finset.range r, c t + ∑ t ∈ Finset.range r, c t * β t := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    by_cases hij : i.val ≤ j.val
    · have hr : r = i.val := min_eq_left hij
      have hi : i = Fin.castLE hnm ⟨r, hrn⟩ := by
        apply Fin.ext; simp [hr]
      have hdiag : L i ⟨r, hrn⟩ = 1 := by simpa [hi] using (hE.2 ⟨r, hrn⟩).2.2.1
      have hle : (⟨r, hrn⟩ : Fin n) ≤ j := by
        rw [Fin.le_def]; dsimp only [r]; rw [min_eq_left hij]; exact hij
      have hU : U ⟨r, hrn⟩ j = B (⟨r, hrn⟩ : Fin n).castSucc i j := by
        simpa [hi] using (hE.2 ⟨r, hrn⟩).1 j hle
      have hxr : x r = c r := by
        have hlt : r < n + 1 := Nat.lt_succ_of_lt hrn
        have hidx : x r = B (⟨r, hrn⟩ : Fin n).castSucc i j := by
          have hcast : (⟨r, hrn⟩ : Fin n).castSucc = ⟨r, hlt⟩ := Fin.ext (by simp)
          dsimp only [x]; rw [dite_eq_left hlt, hcast]
        simp [c, dite_eq_left hrn, hdiag, hU, hidx, one_mul]
      refine ⟨α, hα.trans (hγ r (Nat.le_succ r)), ?_⟩; rw [← hxA, hx, hprod, hxr, hsplit]; ring
    · have hji : j.val < i.val := lt_of_not_ge hij
      have hr : r = j.val := min_eq_right hji.le; let k : Fin n := ⟨r, hrn⟩
      have hrow : Fin.castLE hnm k < i := by
        rw [Fin.lt_def, Fin.val_castLE]; simpa [k, hr] using hji
      obtain ⟨hpiv, hdiv, -⟩ := (hE.2 k).2.2.2.2 i hrow
      have hU : U k k = B k.castSucc (Fin.castLE hnm k) k := (hE.2 k).1 k le_rfl
      have hUpos : U k k ≠ 0 := by simpa [hU] using hpiv
      obtain ⟨δ, hδ, hδeq⟩ := (hasRelativeError_iff u _ _).mp hdiv; have hδne : 1 + δ ≠ 0 := by
        have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega : 1 ≤ n) hn
        linarith [abs_le.mp hδ]
      have hxt : x r = B k.castSucc i j := by
        have hlt : r < n + 1 := Nat.lt_succ_of_lt hrn
        have hidx : k.castSucc = ⟨r, hlt⟩ := Fin.ext (by simp [k])
        dsimp only [x]; rw [dite_eq_left hlt, hidx]
      have hcr : c r = L i k * U k k := by
        have hk : k = ⟨j.val, j.isLt⟩ := Fin.ext (by simp [k, hr])
        simp [c, dite_eq_left hrn, k, hk]
      have hxr : x r = c r * (1 + δ)⁻¹ := by
        have hcol : j = k := Fin.ext (by simp [k, hr])
        have hmul : L i k * U k k = x r * (1 + δ) := by
          calc
            L i k * U k k = (x r / U k k) * (1 + δ) * U k k := by rw [hδeq, hU, hxt, hcol]
            _ = x r * (1 + δ) := by rw [mul_right_comm, div_mul_cancel₀ _ hUpos]
        calc
          x r = x r * (1 + δ) * (1 + δ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hδne, mul_one]
          _ = c r * (1 + δ)⁻¹ := by rw [← hmul, hcr]
      let θ := (1 + δ)⁻¹ * (1 + α) - 1; have hθ : |θ| ≤ roundingGamma u n := by
        have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega : 1 ≤ n) hn
        have hinv : |(1 + δ)⁻¹ - 1| ≤ roundingGamma u 1 := by
          simpa [_root_.zpow_neg_one] using
            abs_zpow_one_add_sub_one_le hu hu1 hδ (s := -1) (Or.inr rfl)
        have hr1 : ((r + 1 : ℕ) : ℝ) * u < 1 :=
          natCast_mul_lt_one_of_le hu (Nat.succ_le_of_lt hrn) hn
        have hpair : |(1 + δ)⁻¹ * (1 + α) - 1| ≤ roundingGamma u (r + 1) := by
          rw [mul_comm]
          exact (abs_mul_sub_one_le (by simpa [add_sub_cancel_left] using hα) hinv).trans
            (roundingGamma_add_add_mul_le hu hr1)
        exact hpair.trans (hγ (r + 1) le_rfl)
      refine ⟨θ, hθ, ?_⟩; rw [← hxA, hx, hprod, hxr, hsplit]; unfold θ; ring
  obtain ⟨θ, hθ, hdiff⟩ := hform; rw [abs_sub_comm, hdiff]
  have hβn : ∀ t, t < r → |β t| ≤ roundingGamma u n :=
    fun t ht => (hβ t ht).trans
      (hγ (t + 1) ((Nat.succ_le_of_lt ht).trans (Nat.le_succ r)))
  exact (abs_linear_perturbation_le (c r) hθ c hβn).trans
    (mul_le_mul_of_nonneg_left habs (roundingGamma_nonneg hu hn))

/-- Upper triangular Cholesky data with the relative rounding model at each dot-product,
subtraction, square-root and division operation. -/
def IsRoundedCholesky {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : Prop :=
  R.IsUpperTriangular ∧ ∀ i j, i ≤ j →
    ∃ s : ℝ, ∃ sums : Fin (n + 1) → ℝ,
      sums 0 = 0 ∧
      s = sums i.castSucc ∧
      (∀ k : Fin n, k < i → ∃ q : ℝ,
        HasRelativeError u (R k i * R k j) q ∧
        (if k.val = 0 then sums k.succ = q else
          HasRelativeError u (sums k.castSucc + q) (sums k.succ))) ∧
      ∃ a : ℝ, (if i.val = 0 then a = A i j else HasRelativeError u (A i j - s) a) ∧
        if i = j then 0 < a ∧ HasRelativeError u (Real.sqrt a) (R i j)
        else R i i ≠ 0 ∧ HasRelativeError u (a / R i i) (R i j)

/-- Rounded Cholesky data: `R` is upper triangular and each entry with `i ≤ j` comes from a
rounded partial dot product, a rounded subtraction and a rounded square root or division. -/
theorem isRoundedCholesky_iff {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} {u : ℝ} :
    IsRoundedCholesky A R u ↔ R.IsUpperTriangular ∧ ∀ i j, i ≤ j →
      ∃ s : ℝ, ∃ sums : Fin (n + 1) → ℝ,
        sums 0 = 0 ∧
        s = sums i.castSucc ∧
        (∀ k : Fin n, k < i → ∃ q : ℝ,
          HasRelativeError u (R k i * R k j) q ∧
          (if k.val = 0 then sums k.succ = q else
            HasRelativeError u (sums k.castSucc + q) (sums k.succ))) ∧
        ∃ a : ℝ, (if i.val = 0 then a = A i j else HasRelativeError u (A i j - s) a) ∧
          if i = j then 0 < a ∧ HasRelativeError u (Real.sqrt a) (R i j)
          else R i i ≠ 0 ∧ HasRelativeError u (a / R i i) (R i j) := Iff.rfl

private lemma abs_prod_inv_sub_one_le {u : ℝ} {m : ℕ} (hm : (m : ℝ) * u < 1) (δ : Fin m → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) : |(∏ i, (1 + δ i)⁻¹) - 1| ≤ roundingGamma u m := by
  simpa [abs_one, mul_one, _root_.zpow_neg_one] using (hasRelativeError_prod_zpow hm hδ
    (s := fun _ => -1) (fun _ => Or.inr rfl)).abs_sub_le

private lemma abs_prod_factor_inv_sub_one_le {u : ℝ} {m : ℕ} (hm : (m : ℝ) * u < 1)
    (δ : Fin m → ℝ) (hδ : ∀ i, |δ i| ≤ u) :
    |((∏ i, (1 + δ i))⁻¹) - 1| ≤ roundingGamma u m := by
  rw [← Finset.prod_inv_distrib]; exact abs_prod_inv_sub_one_le hm δ hδ

private lemma sub_eq_prod_inv_factor {p : ℝ} {m : ℕ} (δ : Fin m → ℝ) (hne : ∀ i, 1 + δ i ≠ 0) :
    p - p * ∏ i, (1 + δ i) = (p * ∏ i, (1 + δ i)) * ((∏ i, (1 + δ i))⁻¹ - 1) := by
  have hb : (∏ i, (1 + δ i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  rw [mul_sub, mul_one, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private lemma one_add_ne_zero_of_abs_le {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) : 1 + δ ≠ 0 := by
  linarith [abs_le.mp hδ]

private lemma chol_factor_residual {u : ℝ} {n m : ℕ}
    (hn : roundingGamma u m ≤ roundingGamma u (n + 1)) (hm : (m : ℝ) * u < 1) {a c0 : ℝ}
    (δ : Fin m → ℝ) (hδ : ∀ i, |δ i| ≤ u) (hne : ∀ i, 1 + δ i ≠ 0)
    (hc : c0 = a * ∏ i, (1 + δ i)) :
    ∃ θ : ℝ, |θ| ≤ roundingGamma u (n + 1) ∧ a - c0 = c0 * θ := by
  refine ⟨(∏ i, (1 + δ i))⁻¹ - 1, (abs_prod_factor_inv_sub_one_le hm δ hδ).trans hn, ?_⟩
  rw [hc]; exact sub_eq_prod_inv_factor δ hne

private lemma abs_roundedDot_prefix_le {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) {ρ : ℕ} (hρ : ρ ≤ n) (c s : ℕ → ℝ) (h0 : s 0 = 0)
    (hstep : ∀ t, t < ρ → ∃ δ ε : ℝ, |δ| ≤ u ∧ (t = 0 → s 1 = c 0 * (1 + δ)) ∧
      (t ≠ 0 → |ε| ≤ u ∧ s (t + 1) = (s t + c t * (1 + δ)) * (1 + ε))) :
    |s ρ - ∑ k ∈ Finset.range ρ, c k| ≤ roundingGamma u ρ * ∑ k ∈ Finset.range ρ, |c k| := by
  have claim : ∀ t, t ≤ ρ → |s t - ∑ k ∈ Finset.range t, c k| ≤
      roundingGamma u t * ∑ k ∈ Finset.range t, |c k| := by
    intro t; induction t with
    | zero => intro _; simp [h0, roundingGamma_zero]
    | succ t ih =>
      intro ht; obtain ⟨δ, ε, hδ, hzero, hpos⟩ := hstep t (Nat.lt_of_succ_le ht)
      have htu : ((t + 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
      have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega) hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; by_cases ht0 : t = 0
      · rw [ht0, Finset.sum_range_zero, hzero ht0]
        have heq : c 0 * (1 + δ) - (0 + c 0) = c 0 * δ := by ring
        rw [heq, abs_mul, mul_comm, Finset.sum_range_zero]; simp only [zero_add]
        exact mul_le_mul_of_nonneg_right (hδ.trans (le_roundingGamma_one hu1)) (abs_nonneg _)
      · obtain ⟨hε, hs⟩ := hpos ht0
        have ih' := ih (Nat.le_of_lt (Nat.lt_of_succ_le ht)); set S := ∑ k ∈ Finset.range t, c k
        set A := ∑ k ∈ Finset.range t, |c k|
        have htu0 : (t : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hn
        have hγt : u ≤ roundingGamma u t := (le_roundingGamma_one hu1).trans
          (roundingGamma_mono hu (by omega) htu0)
        have hab : |s t + c t * (1 + δ) - (S + c t)| ≤ roundingGamma u t * (A + |c t|) := by
          have heq : s t + c t * (1 + δ) - (S + c t) = (s t - S) + c t * δ := by ring
          calc
            _ = |(s t - S) + c t * δ| := by rw [heq]
            _ ≤ |s t - S| + |c t * δ| := abs_add_le _ _
            _ = |s t - S| + |c t| * |δ| := by rw [abs_mul]
            _ ≤ roundingGamma u t * A + |c t| * roundingGamma u t := by
              exact add_le_add ih'
                (mul_le_mul_of_nonneg_left (hδ.trans hγt) (abs_nonneg _))
            _ = roundingGamma u t * (A + |c t|) := by ring
        have hb : |S + c t| ≤ A + |c t| := (abs_add_le _ _).trans
          (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
        have hcoe : roundingGamma u t + u + roundingGamma u t * u ≤ roundingGamma u (t + 1) := by
          exact (add_le_add (add_le_add le_rfl (le_roundingGamma_one hu1))
            (mul_le_mul_of_nonneg_left (le_roundingGamma_one hu1)
              (roundingGamma_nonneg hu htu0))).trans
            (roundingGamma_add_add_mul_le hu (j := t) (k := 1) htu)
        have herr := abs_mul_one_add_sub_le_of_abs_sub_le hab hb hε
        rw [← hs] at herr; exact herr.trans (mul_le_mul_of_nonneg_right hcoe
          (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)))
  exact claim ρ le_rfl

/-- **Gap 3.8.** A completed rounded Cholesky factorization has componentwise backward error
controlled by the Gram product of the entrywise absolute factor. -/
theorem IsRoundedCholesky.abs_residual_le {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ} (h : IsRoundedCholesky A R u) (hA : A.IsHermitian)
    (hu : 0 ≤ u) (hn : ((n + 1 : ℕ) : ℝ) * u < 1) (i j : Fin n) :
    |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * ∑ k, |R k i| * |R k j| := by
  suffices hord : ∀ a b : Fin n, a ≤ b → |(Rᵀ * R) a b - A a b| ≤
      roundingGamma u (n + 1) * ∑ k, |R k a| * |R k b| by
    by_cases hij : i ≤ j
    · exact hord i j hij
    · have hji : j ≤ i := le_of_not_ge hij
      have hR : (Rᵀ * R) i j = (Rᵀ * R) j i := (isSymm_transpose_mul_self R).apply j i
      have hAs : A i j = A j i := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congr_fun (congr_fun hA j) i
      simpa [hR, hAs, mul_comm] using hord j i hji
  intro i j hij; obtain ⟨sd, sums, hsums0, hs, hdot, aval, ha, hfin⟩ := h.2 i j hij
  let c : ℕ → ℝ := fun t => if ht : t < n then R ⟨t, ht⟩ i * R ⟨t, ht⟩ j else 0
  let sfun : ℕ → ℝ := fun t => if ht : t < n + 1 then sums ⟨t, ht⟩ else 0
  have hil : i.val < n := i.isLt; have h0 : sfun 0 = 0 := by
    have hidx : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    dsimp only [sfun]; rw [dite_eq_left (Nat.succ_pos n), hidx, hsums0]
  have hstep : ∀ t, t < i.val → ∃ δ ε : ℝ, |δ| ≤ u ∧ (t = 0 → sfun 1 = c 0 * (1 + δ)) ∧
      (t ≠ 0 → |ε| ≤ u ∧ sfun (t + 1) = (sfun t + c t * (1 + δ)) * (1 + ε)) := by
    intro t ht; have htn : t < n := ht.trans hil; let k : Fin n := ⟨t, htn⟩
    obtain ⟨q, hq, hadd⟩ := hdot k (by rw [Fin.lt_def]; simpa [k] using ht)
    obtain ⟨δ, hδ, hqδ⟩ := (hasRelativeError_iff u _ _).mp hq
    have hq' : q = c t * (1 + δ) := by simp [c, dite_eq_left htn, k, hqδ]
    by_cases ht0 : t = 0
    · refine ⟨δ, 0, hδ, fun _ => ?_, fun hne => (hne ht0).elim⟩
      have hlt : 1 < n + 1 := by omega
      have hadd0 : sums k.succ = q := by simpa [k, ht0] using hadd
      have hidx : k.succ = ⟨1, hlt⟩ := Fin.ext (by simp [k, ht0])
      dsimp only [sfun]; rw [dite_eq_left hlt, ← hidx, hadd0, hq', ht0]
    · have hadd' : HasRelativeError u (sums k.castSucc + q) (sums k.succ) := by
        simpa [k, ht0] using hadd
      obtain ⟨ε, hε, hεeq⟩ := (hasRelativeError_iff u _ _).mp hadd'
      refine ⟨δ, ε, hδ, fun hz => (ht0 hz).elim, fun _ => ⟨hε, ?_⟩⟩
      have hsc : sfun t = sums k.castSucc := by
        have hidx : (⟨t, Nat.lt_succ_of_lt htn⟩ : Fin (n + 1)) = k.castSucc :=
          Fin.ext (by simp [k])
        dsimp only [sfun]; rw [dite_eq_left (Nat.lt_succ_of_lt htn), hidx]
      have ht1 : t + 1 < n + 1 := Nat.succ_lt_succ htn; have hss : sfun (t + 1) = sums k.succ := by
        have hidx : (⟨t + 1, ht1⟩ : Fin (n + 1)) = k.succ := Fin.ext (by simp [k])
        dsimp only [sfun]; rw [dite_eq_left ht1, hidx]
      rw [hss, hεeq, hsc, hq']
  have htail := abs_roundedDot_prefix_le hu hn (Nat.le_of_lt hil) c sfun h0 hstep
  have hsd : sfun i.val = sd := by
    have hlt : i.val < n + 1 := Nat.lt_succ_of_lt hil
    have hidx : (⟨i.val, hlt⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    dsimp only [sfun]; rw [dite_eq_left hlt, hidx, ← hs]
  have hgram : (Rᵀ * R) i j = ∑ t ∈ Finset.range i.val, c t + c i.val := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine sum_eq_range_succ_of_prefix hil (fun k => R k i * R k j) c ?_ ?_
    · intro k hk; simp [c, dite_eq_left (hk.trans_lt hil), Fin.eta]
    · intro k hk; rw [h.1 (by rw [Fin.lt_def]; exact hk), zero_mul]
  have hcρ : c i.val = R i i * R i j := by simp [c, dite_eq_left hil, Fin.eta]
  have habs : ∑ t ∈ Finset.range i.val, |c t| + |c i.val| ≤ ∑ k, |R k i| * |R k j| := by
    have hr : i.val + 1 ≤ n := Nat.succ_le_of_lt hil
    have hsucc : ∑ t ∈ Finset.range (i.val + 1), |c t| =
        ∑ t ∈ Finset.range i.val, |c t| + |c i.val| :=
      Finset.sum_range_succ (fun t => |c t|) i.val
    refine le_of_eq_of_le hsucc.symm ?_; have hcong : ∑ t ∈ Finset.range (i.val + 1), |c t| =
        ∑ t ∈ Finset.range (i.val + 1),
          (if ht : t < n then |Rᵀ i ⟨t, ht⟩| * |R ⟨t, ht⟩ j| else 0) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htn : t < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) hr
      simp [c, dite_eq_left htn, abs_mul, Matrix.transpose_apply]
    rw [hcong]
    exact (sum_abs_prefix_le Rᵀ R i j hr).trans (le_of_eq <| by simp [Matrix.transpose_apply])
  have hγ (t : ℕ) (ht : t ≤ n + 1) : roundingGamma u t ≤ roundingGamma u (n + 1) :=
    roundingGamma_mono hu ht hn
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one hu (by omega) hn
  have hsplit : A i j - (Rᵀ * R) i j =
      (sfun i.val - ∑ t ∈ Finset.range i.val, c t) + (A i j - sd - c i.val) := by
    rw [hgram, hsd]; ring
  have hres : ∃ θ : ℝ, |θ| ≤ roundingGamma u (n + 1) ∧
      A i j - sd - c i.val = c i.val * θ := by
    by_cases hρ : i.val = 0
    · have ha0 : aval = A i j := by simpa [hρ] using ha
      have hp0 : A i j - sd = aval := by rw [ha0, ← hsd, hρ, h0, sub_zero]
      by_cases hijj : i = j
      · have hsqp : 0 < aval ∧ HasRelativeError u (Real.sqrt aval) (R i i) := by
          simpa [hijj] using hfin
        obtain ⟨hpos, hsqrt⟩ := hsqp; obtain ⟨η, hη, hηeq⟩ := (hasRelativeError_iff u _ _).mp hsqrt
        have hneη := one_add_ne_zero_of_abs_le hu1 hη; let δ : Fin 2 → ℝ := fun _ => η
        have hc : c i.val = (A i j - sd) * ∏ k : Fin 2, (1 + δ k) := by
          have hRii : R i i = Real.sqrt aval * (1 + η) := hηeq
          have hRij : R i j = R i i := congr_arg (R i) hijj.symm
          have hfac : ∏ k : Fin 2, (1 + δ k) = (1 + η) * (1 + η) := by simp [δ, pow_two]
          calc
            c i.val = R i i * R i j := hcρ
            _ = aval * ((1 + η) * (1 + η)) := by
              simp only [hRij, hRii]
              calc
                (Real.sqrt aval * (1 + η)) * (Real.sqrt aval * (1 + η)) =
                    Real.sqrt aval * Real.sqrt aval * ((1 + η) * (1 + η)) := by ring
                _ = aval * ((1 + η) * (1 + η)) := by rw [Real.mul_self_sqrt hpos.le]
            _ = (A i j - sd) * ∏ k : Fin 2, (1 + δ k) := by rw [← hp0, hfac]
        exact chol_factor_residual (hγ 2 (by omega))
          (natCast_mul_lt_one_of_le hu (by omega) hn) δ (fun _ => hη) (fun _ => hneη) hc
      · have hdiv : R i i ≠ 0 ∧ HasRelativeError u (aval / R i i) (R i j) := by
          simpa [hijj] using hfin
        obtain ⟨hR, hquot⟩ := hdiv; obtain ⟨η, hη, hηeq⟩ := (hasRelativeError_iff u _ _).mp hquot
        have hneη := one_add_ne_zero_of_abs_le hu1 hη; let δ : Fin 1 → ℝ := fun _ => η
        have hc : c i.val = (A i j - sd) * ∏ k : Fin 1, (1 + δ k) := by
          have hfac : ∏ k : Fin 1, (1 + δ k) = 1 + η := by simp [δ]
          calc
            c i.val = R i i * R i j := hcρ
            _ = aval * (1 + η) := by simp only [hηeq]; rw [← mul_assoc, mul_div_cancel₀ _ hR]
            _ = (A i j - sd) * ∏ k : Fin 1, (1 + δ k) := by rw [← hp0, hfac]
        exact chol_factor_residual (hγ 1 (by omega))
          (natCast_mul_lt_one_of_le hu (by omega) hn) δ (fun _ => hη) (fun _ => hneη) hc
    · have herr : HasRelativeError u (A i j - sd) aval := by simpa [hρ] using ha
      obtain ⟨ε, hε, hεeq⟩ := (hasRelativeError_iff u _ _).mp herr; by_cases hijj : i = j
      · have hsqp : 0 < aval ∧ HasRelativeError u (Real.sqrt aval) (R i i) := by
          simpa [hijj] using hfin
        obtain ⟨hpos, hsqrt⟩ := hsqp; obtain ⟨η, hη, hηeq⟩ := (hasRelativeError_iff u _ _).mp hsqrt
        let δ : Fin 3 → ℝ := fun k => if k = 0 then ε else η; have hδ3 : ∀ k, |δ k| ≤ u := by
          intro k; by_cases hk0 : k = 0 <;> simp [δ, hk0, hε, hη]
        have hc : c i.val = (A i j - sd) * ∏ k : Fin 3, (1 + δ k) := by
          have hRii : R i i = Real.sqrt aval * (1 + η) := hηeq
          have hRij : R i j = R i i := congr_arg (R i) hijj.symm
          have hprod : ∏ k : Fin 3, (1 + δ k) = (1 + ε) * (1 + η) * (1 + η) := by
            simp [δ, Fin.prod_univ_three]
          have hscale : aval * (1 + η) * (1 + η) =
              (A i j - sd) * ((1 + ε) * (1 + η) * (1 + η)) := by
            have hmul := congrArg (fun x => x * (1 + η) * (1 + η)) hεeq
            simpa [mul_assoc] using hmul
          calc
            c i.val = R i i * R i j := hcρ
            _ = aval * (1 + η) * (1 + η) := by
              simp only [hRij, hRii]
              calc
                (Real.sqrt aval * (1 + η)) * (Real.sqrt aval * (1 + η)) =
                    Real.sqrt aval * Real.sqrt aval * (1 + η) * (1 + η) := by ring
                _ = aval * (1 + η) * (1 + η) := by rw [Real.mul_self_sqrt hpos.le]
            _ = (A i j - sd) * ∏ k : Fin 3, (1 + δ k) := by rw [hscale, hprod]
        exact chol_factor_residual (hγ 3 (by have := hil; omega))
          (natCast_mul_lt_one_of_le hu (by have := hil; omega) hn) δ hδ3
          (fun k => one_add_ne_zero_of_abs_le hu1 (hδ3 k)) hc
      · have hdiv : R i i ≠ 0 ∧ HasRelativeError u (aval / R i i) (R i j) := by
          simpa [hijj] using hfin
        obtain ⟨hR, hquot⟩ := hdiv; obtain ⟨η, hη, hηeq⟩ := (hasRelativeError_iff u _ _).mp hquot
        let δ : Fin 2 → ℝ := fun k => if k = 0 then ε else η; have hδ2 : ∀ k, |δ k| ≤ u := by
          intro k; by_cases hk0 : k = 0 <;> simp [δ, hk0, hε, hη]
        have hc : c i.val = (A i j - sd) * ∏ k : Fin 2, (1 + δ k) := by
          have hprod : ∏ k : Fin 2, (1 + δ k) = (1 + ε) * (1 + η) := by simp [δ, Fin.prod_univ_two]
          have hscale : aval * (1 + η) = (A i j - sd) * ((1 + ε) * (1 + η)) := by
            simpa [mul_assoc] using congrArg (fun x => x * (1 + η)) hεeq
          calc
            c i.val = R i i * R i j := hcρ
            _ = aval * (1 + η) := by simp only [hηeq]; rw [← mul_assoc, mul_div_cancel₀ _ hR]
            _ = (A i j - sd) * ∏ k : Fin 2, (1 + δ k) := by rw [hscale, hprod]
        exact chol_factor_residual (hγ 2 (by have := hil; omega))
          (natCast_mul_lt_one_of_le hu (by have := hil; omega) hn) δ hδ2
          (fun k => one_add_ne_zero_of_abs_le hu1 (hδ2 k)) hc
  obtain ⟨θ, hθ, hθeq⟩ := hres; rw [abs_sub_comm, hsplit, hθeq]
  have hsum : |(sfun i.val - ∑ t ∈ Finset.range i.val, c t) + c i.val * θ| ≤
      roundingGamma u (n + 1) * (∑ t ∈ Finset.range i.val, |c t| + |c i.val|) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, mul_add]; exact add_le_add
      (htail.trans (mul_le_mul_of_nonneg_right (hγ i.val
        (Nat.le_trans (Nat.le_of_lt hil) (Nat.le_succ _)))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      (by
        calc
          |c i.val| * |θ| = |θ| * |c i.val| := mul_comm _ _
          _ ≤ roundingGamma u (n + 1) * |c i.val| :=
            mul_le_mul_of_nonneg_right hθ (abs_nonneg _))
  exact hsum.trans (mul_le_mul_of_nonneg_left habs (roundingGamma_nonneg hu hn))

end NASC
