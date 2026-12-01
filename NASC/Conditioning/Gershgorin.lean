/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import NASC.Support.Algebra
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Topology.Instances.Matrix

/-!
# Gershgorin discs

Spectral inclusion and the count of characteristic roots in separated unions of discs.
-/

public section

noncomputable section

namespace NASC

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Set Filter

/-- The straight-line homotopy from the diagonal of `A` to `A`, scaling each off-diagonal
entry by `t`. -/
def gershgorinHomotopy {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  fun i j ↦ if i = j then A i i else (t : ℂ) * A i j

/-- At time `0` the homotopy is the diagonal of `A`. -/
theorem gershgorinHomotopy_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    gershgorinHomotopy A 0 = Matrix.diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases hij : i = j
  · simp [gershgorinHomotopy, hij, Matrix.diagonal]
  · simp [gershgorinHomotopy, hij, Matrix.diagonal]

/-- At time `1` the homotopy has returned to `A`. -/
theorem gershgorinHomotopy_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    gershgorinHomotopy A 1 = A := by
  ext i j
  by_cases hij : i = j
  · simp [gershgorinHomotopy, hij]
  · simp [gershgorinHomotopy, hij]

/-- The homotopy depends continuously on the time parameter. -/
theorem continuous_gershgorinHomotopy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Continuous (gershgorinHomotopy A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · simpa [gershgorinHomotopy, hij] using continuous_const
  · simp only [gershgorinHomotopy, hij]
    refine ((continuous_mul_const (A i j)).comp Complex.continuous_ofReal).congr fun _ ↦ rfl

/-- The closed Gershgorin disc centered at a diagonal entry. -/
def gershgorinDisc {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i : n) :
    Set ℂ :=
  Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖)

/-- A point lies in the `i`-th Gershgorin disc when its distance to `A i i` is at most the
off-diagonal absolute row sum. -/
theorem mem_gershgorinDisc_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {i : n} {z : ℂ} :
    z ∈ gershgorinDisc A i ↔ ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  rw [gershgorinDisc, Metric.mem_closedBall, dist_eq_norm]

section GershgorinCount

variable {n : Type*} [Fintype n] [DecidableEq n]

open Classical Metric Polynomial
open scoped Topology

/-- For `t ∈ [0, 1]` each Gershgorin disc of the homotopy sits inside the corresponding disc
of `A`. -/
theorem gershgorinDisc_homotopy_subset (A : Matrix n n ℂ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (i : n) : gershgorinDisc (gershgorinHomotopy A t) i ⊆ gershgorinDisc A i := by
  intro z hz
  rw [mem_gershgorinDisc_iff] at hz ⊢
  simp only [gershgorinHomotopy, ite_true] at hz
  refine hz.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp only [ite_eq_right hji, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht₀]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₁

/-- A diagonal entry lies in its own Gershgorin disc. -/
theorem diagonal_mem_gershgorinDisc (A : Matrix n n ℂ) (i : n) : A i i ∈ gershgorinDisc A i := by
  rw [mem_gershgorinDisc_iff, sub_self, norm_zero]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every characteristic root lies in some Gershgorin disc. -/
theorem exists_gershgorinDisc_of_mem_roots (A : Matrix n n ℂ) {z : ℂ}
    (hz : z ∈ A.charpoly.roots) : ∃ i, z ∈ gershgorinDisc A i := by
  have hroot : A.charpoly.IsRoot z := (mem_roots (Matrix.charpoly_monic A).ne_zero).mp hz
  have hμ : Module.End.HasEigenvalue A.toLin' z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' z).mpr
      (Matrix.charpoly_toLin' A ▸ hroot)
  simpa [gershgorinDisc] using eigenvalue_mem_ball hμ

/-- On `[0, 1]` every characteristic root of the homotopy lies in a Gershgorin disc of `A`. -/
theorem exists_gershgorinDisc_of_mem_roots_homotopy (A : Matrix n n ℂ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) {z : ℂ} (hz : z ∈ (gershgorinHomotopy A t).charpoly.roots) :
    ∃ i, z ∈ gershgorinDisc A i := by
  obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots (gershgorinHomotopy A t) hz
  exact ⟨i, gershgorinDisc_homotopy_subset A ht₀ ht₁ i hi⟩

/-- Closed balls of a small common radius about finitely many centres lie in prescribed
neighbourhoods and are pairwise more than twice that radius apart. -/
theorem exists_pos_closedBall_subset_and_lt_dist {T : Finset ℂ} {U : ℂ → Set ℂ}
    (hU : ∀ w ∈ T, U w ∈ 𝓝 w) : ∃ r > 0, (∀ w ∈ T, closedBall w r ⊆ U w) ∧
      ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, closedBall w r ⊆ U w :=
    (Finset.eventually_all T).2 fun w hw ↦ eventually_closedBall_subset (hU w hw)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' :=
    (Finset.eventually_all T).2 fun w _ ↦ (Finset.eventually_all T).2 fun w' _ ↦
      eventually_imp_distrib_left.2 fun hww ↦
        (eventually_lt_nhds (half_pos (dist_pos.mpr hww))).mono fun _ hr ↦ by linarith
  have hnear := (h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))
  obtain ⟨r, hr, hsub, hsep⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  exact ⟨r, mem_Ioi.mp hr, hsub, hsep⟩

/-- Evaluation of the characteristic polynomial converges uniformly on a sphere when the matrix
depends continuously on a real parameter. -/
theorem tendstoUniformlyOn_charpoly_eval_sphere {A : ℝ → Matrix n n ℂ} (hA : Continuous A)
    (t₀ : ℝ) (c : ℂ) (r : ℝ) : TendstoUniformlyOn (fun t z ↦ (A t).charpoly.eval z)
      (fun z ↦ (A t₀).charpoly.eval z) (𝓝 t₀) (sphere c r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let N : ℕ := Fintype.card n + 1
  let B : ℝ := ‖c‖ + |r|
  have hN : 0 < N := Nat.succ_pos _
  have hcoeff : ∀ i ∈ Finset.range N, ∀ᶠ t in 𝓝 t₀,
      ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i < ε / N := by
    intro i _
    have hlim : Tendsto (fun t ↦ ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i)
        (𝓝 t₀) (𝓝 0) := by
      have hcoeff : Tendsto (fun t ↦ (A t).charpoly.coeff i) (𝓝 t₀)
          (𝓝 ((A t₀).charpoly.coeff i)) :=
        ((Matrix.continuous_charpoly_coeff i).comp hA).tendsto t₀
      have hconst : Tendsto (fun _ : ℝ ↦ (A t₀).charpoly.coeff i) (𝓝 t₀)
          (𝓝 ((A t₀).charpoly.coeff i)) := tendsto_const_nhds
      have hsub := hcoeff.sub hconst
      rw [sub_self ((A t₀).charpoly.coeff i)] at hsub
      have hnorm := (continuous_norm.tendsto (0 : ℂ)).comp hsub
      rw [norm_zero] at hnorm
      have hpow : Tendsto (fun _ : ℝ ↦ B ^ i) (𝓝 t₀) (𝓝 (B ^ i)) := tendsto_const_nhds
      have hmul := hnorm.mul hpow
      rw [zero_mul] at hmul
      exact hmul
    refine (Metric.tendsto_nhds.mp hlim (ε / N) (div_pos hε (Nat.cast_pos.mpr hN))).mono
      fun t ht ↦ ?_
    have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (abs_nonneg _)
    rw [dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hB _))] at ht
    exact ht
  rw [← Finset.eventually_all] at hcoeff
  filter_upwards [hcoeff] with t ht z hz
  have hdeg (s : ℝ) : (A s).charpoly.natDegree + 1 = N := by
    rw [Matrix.charpoly_natDegree_eq_dim]
  have hsum : (A t).charpoly.eval z - (A t₀).charpoly.eval z = ∑ i ∈ Finset.range N,
      ((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i := by
    rw [eval_eq_sum_range, eval_eq_sum_range, hdeg t, hdeg t₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← sub_mul]
  rw [dist_eq_norm, ← norm_neg, neg_sub, hsum]
  refine (norm_sum_le _ _).trans_lt ?_
  have hterm : ∀ i ∈ Finset.range N,
      ‖((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i‖ < ε / N := by
    intro i hi
    have hzB : ‖z‖ ≤ B := by
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = dist z c + ‖c‖ := by rw [← dist_eq_norm]
        _ = r + ‖c‖ := by rw [mem_sphere.mp hz]
        _ ≤ |r| + ‖c‖ := by gcongr; exact le_abs_self r
        _ = B := add_comm _ _
    calc ‖((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i‖
        = ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * ‖z‖ ^ i := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzB i) (norm_nonneg _)
      _ < ε / N := ht i hi
  refine (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne') hterm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hN.ne')

/-- The analytic order of a nonzero polynomial is its root multiplicity. -/
private theorem analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, analyticOrderAt_eval hp, ENat.toNat_natCast]

/-- Inside a disc, the sum of analytic orders of a polynomial is the sum of its root
multiplicities. -/
private theorem finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p : ℂ[X]) (hp : p ≠ 0)
    (c : ℂ)
    (r : ℝ) : ∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ p.eval w) z =
      ∑ z ∈ p.roots.toFinset.filter (· ∈ ball c r), p.rootMultiplicity z := by
  classical
  simp_rw [analyticOrderNatAt_eval_eq_rootMultiplicity hp]
  have hs : (ball c r ∩ Function.support fun z ↦ p.rootMultiplicity z).Finite :=
    p.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      have hroot : p.IsRoot z :=
        (rootMultiplicity_pos hp).mp (Nat.pos_of_ne_zero (Function.mem_support.mp hz.2))
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot)
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hs]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  simp only [Set.Finite.mem_toFinset, mem_inter_iff, Function.mem_support, Finset.mem_filter,
    Multiset.mem_toFinset, mem_roots hp]
  constructor
  · intro ⟨hz, hmul⟩
    exact ⟨(rootMultiplicity_pos hp).mp (Nat.pos_of_ne_zero hmul), hz⟩
  · intro ⟨hroot, hz⟩
    exact ⟨hz, ((rootMultiplicity_pos hp).mpr hroot).ne'⟩

/-- Filtering characteristic roots by a predicate sums their multiplicities. -/
theorem card_roots_filter_eq_sum_rootMultiplicity (p : ℂ[X]) (U : Set ℂ) :
    (p.roots.filter (· ∈ U)).card =
      ∑ z ∈ p.roots.toFinset.filter (· ∈ U), p.rootMultiplicity z := by
  classical
  rw [← Multiset.toFinset_sum_count_eq (p.roots.filter (· ∈ U))]
  refine Finset.sum_congr ?_ fun z hz ↦ ?_
  · ext z
    simp [Multiset.mem_toFinset, Finset.mem_filter]
  · rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2, count_roots]

/-- If the balls about `S` are disjoint and contain every root, their multiplicity sums add up
to the number of roots. -/
theorem sum_rootMultiplicity_ball_eq_roots_card (p : ℂ[X]) (_hp : p ≠ 0) (S : Finset ℂ) {r : ℝ}
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hcover : ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r) :
    ∑ w ∈ S, ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z =
      p.roots.card := by
  classical
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  have hdisjT : Set.PairwiseDisjoint (S : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun z hz hz' ↦
      Set.disjoint_left.mp (hdisj hw hw' hne) (Finset.mem_filter.mp hz).2
        (Finset.mem_filter.mp hz').2
  have hunion : S.biUnion T = p.roots.toFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, _, hzT⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzT).1
    · intro hz
      obtain ⟨w, hw, hball⟩ := hcover z (Multiset.mem_toFinset.mp hz)
      exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hz, hball⟩⟩
  rw [← Finset.sum_biUnion hdisjT, hunion, ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun z _ ↦ (count_roots (a := z) p).symm

/-- A multiplicity sum over separated balls that already equals the number of roots leaves no
root outside those balls. -/
theorem forall_mem_ball_of_sum_rootMultiplicity (p : ℂ[X]) (hp : p ≠ 0) (S : Finset ℂ) {r : ℝ}
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hsum : ∑ w ∈ S, ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z =
      p.roots.card) :
    ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r := by
  classical
  intro z hz
  by_contra hmiss
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  have hdisjT : Set.PairwiseDisjoint (S : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun x hx hx' ↦
      Set.disjoint_left.mp (hdisj hw hw' hne) (Finset.mem_filter.mp hx).2
        (Finset.mem_filter.mp hx').2
  have hsub : S.biUnion T ⊆ p.roots.toFinset.erase z := by
    intro x hx
    have hxroot : x ∈ p.roots.toFinset := by
      obtain ⟨w, -, hxT⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxT).1
    refine Finset.mem_erase.mpr ⟨?_, hxroot⟩
    intro hxz
    subst hxz
    obtain ⟨w, hw, hxT⟩ := Finset.mem_biUnion.mp hx
    exact hmiss ⟨w, hw, (Finset.mem_filter.mp hxT).2⟩
  have hzS : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr hz
  have hpos : 0 < p.rootMultiplicity z :=
    (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp hz)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ ↦ Nat.zero_le (p.rootMultiplicity i)
  have hsumT : ∑ x ∈ S.biUnion T, p.rootMultiplicity x = p.roots.card := by
    rw [Finset.sum_biUnion hdisjT]
    exact hsum
  have htotal : ∑ x ∈ p.roots.toFinset, p.rootMultiplicity x = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun z _ ↦ (count_roots (a := z) p).symm
  rw [← htotal,
    ← Finset.sum_erase_add (s := p.roots.toFinset) (f := fun x ↦ p.rootMultiplicity x) hzS]
    at hsumT
  have hlt := lt_add_of_pos_right
    (∑ x ∈ p.roots.toFinset.erase z, p.rootMultiplicity x) hpos
  exact (hle.trans_lt hlt).ne hsumT

/-- Roots in `U` are the roots in the balls centred in `U`, once those balls miss `V` and every
root lies in `U ∪ V`. -/
theorem card_roots_filter_eq_sum_ball (p : ℂ[X]) (_hp : p ≠ 0) (U V : Set ℂ) (S : Finset ℂ)
    {r : ℝ} (hUV : ∀ z ∈ p.roots, z ∈ U ∪ V)
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hU : ∀ w ∈ S, w ∈ U → Disjoint (ball w r) V)
    (hV : ∀ w ∈ S, w ∉ U → Disjoint (ball w r) U)
    (hcover : ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r) :
    (p.roots.filter (· ∈ U)).card = ∑ w ∈ S.filter (· ∈ U),
      ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z := by
  classical
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  let SU := S.filter (· ∈ U)
  have hdisjT : Set.PairwiseDisjoint (SU : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun z hz hz' ↦ Set.disjoint_left.mp
      (hdisj (Finset.mem_of_mem_filter w hw) (Finset.mem_of_mem_filter w' hw') hne)
      (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz').2
  have hunion : SU.biUnion T = p.roots.toFinset.filter (· ∈ U) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hzT⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hwS, hwU⟩ := Finset.mem_filter.mp hw
      obtain ⟨hzroot, hzball⟩ := Finset.mem_filter.mp hzT
      refine Finset.mem_filter.mpr ⟨hzroot, ?_⟩
      have hzV : z ∉ V := Set.disjoint_left.mp (hU w hwS hwU) hzball
      exact (hUV z (Multiset.mem_toFinset.mp hzroot)).resolve_right hzV
    · intro hz
      obtain ⟨hzroot, hzU⟩ := Finset.mem_filter.mp hz
      obtain ⟨w, hwS, hzball⟩ := hcover z (Multiset.mem_toFinset.mp hzroot)
      have hwU : w ∈ U := by
        by_contra hwU
        exact Set.disjoint_left.mp (hV w hwS hwU) hzball hzU
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hwU⟩,
        Finset.mem_filter.mpr ⟨hzroot, hzball⟩⟩
  rw [card_roots_filter_eq_sum_rootMultiplicity, ← hunion, Finset.sum_biUnion hdisjT]

/-- At time `0` the roots in the selected union are the diagonal entries indexed by `I`. -/
theorem card_roots_filter_gershgorinHomotopy_zero (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) :
    ((gershgorinHomotopy A 0).charpoly.roots.filter
      (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = I.card := by
  classical
  let U : Set ℂ := ⋃ i ∈ I, gershgorinDisc A i
  rw [gershgorinHomotopy_zero, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have hmap : Finset.univ.val.map (fun i ↦ X - C (A i i)) =
      (Finset.univ.val.map fun i ↦ A i i).map fun a ↦ X - C a := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ rfl
  rw [hmap, roots_multiset_prod_X_sub_C, Multiset.filter_map, Multiset.card_map]
  have hmem (i : n) : A i i ∈ U ↔ i ∈ I := by
    constructor
    · intro hi
      by_contra hnot
      exact h.notMem_of_mem_left hi
        (mem_iUnion₂_of_mem hnot (diagonal_mem_gershgorinDisc A i))
    · intro hi
      exact mem_iUnion₂_of_mem hi (diagonal_mem_gershgorinDisc A i)
  dsimp only [U] at hmem
  rw [← Finset.filter_val, ← Finset.card_def]
  refine congrArg Finset.card ?_
  ext i
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hi⟩
    exact (hmem i).mp (by simpa [Function.comp_apply] using hi)
  · intro hi
    exact ⟨Finset.mem_univ _, by simpa [Function.comp_apply] using (hmem i).mpr hi⟩

/-- Along the Gershgorin homotopy, the number of roots in the selected union is locally constant
on `[0, 1]`. -/
theorem card_roots_filter_gershgorinHomotopy_eventually_eq (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 →
      ((gershgorinHomotopy A t).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card =
      ((gershgorinHomotopy A t₀).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card := by
  classical
  let U : Set ℂ := ⋃ i ∈ I, gershgorinDisc A i
  let V : Set ℂ := ⋃ i ∉ I, gershgorinDisc A i
  by_cases hI : I = ∅
  · subst hI
    filter_upwards with t _
    have hzero (s : ℝ) : ((gershgorinHomotopy A s).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ (∅ : Finset n), gershgorinDisc A i)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z _
      simp
    exact (hzero t).trans (hzero t₀).symm
  · by_cases hJ : Iᶜ = ∅
    · have hIu : I = Finset.univ := (Finset.compl_eq_empty_iff I).mp hJ
      have hcard (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ((gershgorinHomotopy A t).charpoly.roots.filter
            (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = Fintype.card n := by
        have hmem : ∀ z ∈ (gershgorinHomotopy A t).charpoly.roots,
            z ∈ ⋃ i ∈ I, gershgorinDisc A i := by
          intro z hz
          obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots_homotopy A ht.1 ht.2 hz
          exact mem_iUnion₂_of_mem (hIu ▸ Finset.mem_univ i) hi
        rw [Multiset.filter_eq_self.mpr hmem,
          ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
      filter_upwards with t ht
      rw [hcard t ht, hcard t₀ ht₀]
    · let p : ℝ → ℂ[X] := fun t ↦ (gershgorinHomotopy A t).charpoly
      let S := (p t₀).roots.toFinset
      have hp (t : ℝ) : p t ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have hroot (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ (p t).roots) :
          z ∈ U ∪ V := by
        obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots_homotopy A ht.1 ht.2 hz
        by_cases hiI : i ∈ I
        · exact Or.inl (mem_iUnion₂_of_mem hiI hi)
        · exact Or.inr (mem_iUnion₂_of_mem hiI hi)
      have hUcl : IsClosed U := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
      have hVcl : IsClosed V := by
        have hVeq : V = ⋃ i ∈ Finset.univ.filter (· ∉ I), gershgorinDisc A i := by
          ext z
          simp [V, mem_iUnion, Finset.mem_filter, Finset.mem_univ]
        rw [hVeq]
        exact isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
      have hS : ∀ w ∈ S, w ∈ U ∨ w ∈ V := fun w hw ↦
        hroot t₀ ht₀ (Multiset.mem_toFinset.mp hw)
      obtain ⟨r, hr, hsub, hsep⟩ := exists_pos_closedBall_subset_and_lt_dist (T := S)
          (U := fun w ↦ if w ∈ U then Vᶜ else Uᶜ) fun w hw ↦ by
        by_cases hwU : w ∈ U
        · simpa [hwU] using hVcl.isOpen_compl.mem_nhds (h.notMem_of_mem_left hwU)
        · have hwV : w ∈ V := (hS w hw).resolve_left hwU
          simpa [hwU] using hUcl.isOpen_compl.mem_nhds (h.notMem_of_mem_right hwV)
      have hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r) :=
        fun w hw w' hw' hne ↦ ball_disjoint_ball <| by linarith [hsep w hw w' hw' hne]
      have hballU (w) (hw : w ∈ S) (hwU : w ∈ U) : Disjoint (ball w r) V := by
        rw [Set.disjoint_left]
        intro z hz hzV
        have hsubw := hsub w hw
        rw [ite_eq_left hwU] at hsubw
        exact hsubw (ball_subset_closedBall hz) hzV
      have hballV (w) (hw : w ∈ S) (hwU : w ∉ U) : Disjoint (ball w r) U := by
        rw [Set.disjoint_left]
        intro z hz hzU
        have hsubw := hsub w hw
        rw [ite_eq_right hwU] at hsubw
        exact hsubw (ball_subset_closedBall hz) hzU
      have hsphere (w) (hw : w ∈ S) {z : ℂ} (hz : z ∈ sphere w r) : (p t₀).eval z ≠ 0 := by
        intro hzero
        have hzS : z ∈ S := Multiset.mem_toFinset.mpr ((mem_roots (hp t₀)).mpr hzero)
        have hdist : dist z w = r := mem_sphere.mp hz
        by_cases hzw : z = w
        · exact hr.ne' <| by simpa [hzw, dist_self] using hdist.symm
        · linarith [hsep z hzS w hw hzw, hdist]
      have hH : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ S,
          ∑ᶠ z ∈ ball w r, analyticOrderNatAt (fun ξ ↦ (p t).eval ξ) z =
            ∑ᶠ z ∈ ball w r, analyticOrderNatAt (fun ξ ↦ (p t₀).eval ξ) z := by
        rw [Finset.eventually_all]
        intro w hw
        exact TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
          ((AnalyticOnNhd.eval_polynomial (p t₀)).mono (subset_univ _))
          (Eventually.of_forall fun t ↦
            (AnalyticOnNhd.eval_polynomial (p t)).mono (subset_univ _))
          (tendstoUniformlyOn_charpoly_eval_sphere (continuous_gershgorinHomotopy A) t₀ w r)
          fun z hz ↦ hsphere w hw hz
      filter_upwards [hH] with t ht htI
      have heq (w) (hw : w ∈ S) :
          (∑ z ∈ (p t).roots.toFinset.filter (· ∈ ball w r), (p t).rootMultiplicity z) =
            ∑ z ∈ (p t₀).roots.toFinset.filter (· ∈ ball w r), (p t₀).rootMultiplicity z := by
        rw [← finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p t) (hp t) w r,
          ← finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p t₀) (hp t₀) w r]
        exact ht w hw
      have hcover0 : ∀ z ∈ (p t₀).roots, ∃ w ∈ S, z ∈ ball w r :=
        fun z hz ↦ ⟨z, Multiset.mem_toFinset.mpr hz, mem_ball_self hr⟩
      have hsum0 :
          ∑ w ∈ S, ∑ z ∈ (p t₀).roots.toFinset.filter (· ∈ ball w r), (p t₀).rootMultiplicity z =
            (p t₀).roots.card :=
        sum_rootMultiplicity_ball_eq_roots_card (p t₀) (hp t₀) S hdisj hcover0
      have hsumt :
          ∑ w ∈ S, ∑ z ∈ (p t).roots.toFinset.filter (· ∈ ball w r), (p t).rootMultiplicity z =
            (p t).roots.card := by
        rw [Finset.sum_congr rfl fun w hw ↦ heq w hw, hsum0,
          ← (IsAlgClosed.splits (p t₀)).natDegree_eq_card_roots,
          ← (IsAlgClosed.splits (p t)).natDegree_eq_card_roots,
          Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
      have hcovert : ∀ z ∈ (p t).roots, ∃ w ∈ S, z ∈ ball w r :=
        forall_mem_ball_of_sum_rootMultiplicity (p t) (hp t) S hdisj hsumt
      rw [card_roots_filter_eq_sum_ball (p t) (hp t) U V S (fun z hz ↦ hroot t htI hz) hdisj
          hballU hballV hcovert,
        card_roots_filter_eq_sum_ball (p t₀) (hp t₀) U V S (fun z hz ↦ hroot t₀ ht₀ hz) hdisj
          hballU hballV hcover0]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      exact heq w (Finset.mem_of_mem_filter w hw)

end GershgorinCount

/-- The closed Gershgorin disc does not depend on the equality decision procedure. -/
private theorem gershgorinDisc_decidableEq {n : Type*} [Fintype n] (d₁ d₂ : DecidableEq n)
    (A : Matrix n n ℂ) (i : n) :
    @gershgorinDisc n _ d₁ A i = @gershgorinDisc n _ d₂ A i := by
  unfold gershgorinDisc
  refine congrArg (Metric.closedBall (A i i)) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext j
  simp [Finset.mem_erase]

/-- **Gap 2.12.** A union of Gershgorin discs disjoint from all the others contains
exactly as many characteristic roots, counted with multiplicity, as indices. -/
theorem card_roots_filter_mem_gershgorinDiscs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) :
    letI := Classical.propDecidable
    (A.charpoly.roots.filter (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = I.card := by
  let instEq : DecidableEq n := inferInstance
  let d₀ : DecidableEq n := fun a b ↦ Classical.propDecidable (a = b)
  have hdisc (i : n) := gershgorinDisc_decidableEq instEq d₀ A i
  have h' : Disjoint (⋃ i ∈ I, @gershgorinDisc n _ d₀ A i)
      (⋃ i ∉ I, @gershgorinDisc n _ d₀ A i) := by
    simpa [hdisc] using h
  classical
  let : DecidableEq n := d₀
  let count : Icc (0 : ℝ) 1 → ℕ := fun t ↦
    ((gershgorinHomotopy A t.1).charpoly.roots.filter
      (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card
  have hloc : IsLocallyConstant count := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    refine (mem_nhds_subtype _ t₀ _).2 ⟨_,
      card_roots_filter_gershgorinHomotopy_eventually_eq A I h' t₀.2, fun t ht ↦ ?_⟩
    simpa [count] using ht t.2
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hconst := hloc.apply_eq_of_isPreconnected hpre.isPreconnected_univ
    (x := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (y := ⟨1, right_mem_Icc.mpr zero_le_one⟩) (mem_univ _) (mem_univ _)
  have hzero := card_roots_filter_gershgorinHomotopy_zero A I h'
  calc (A.charpoly.roots.filter (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card
      = count ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by simp [count, gershgorinHomotopy_one]
    _ = count ⟨0, left_mem_Icc.mpr zero_le_one⟩ := hconst.symm
    _ = I.card := by simpa [count] using hzero

end NASC
