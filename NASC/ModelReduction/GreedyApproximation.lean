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
# Greedy approximation

Kolmogorov widths and Hilbert-space estimates for weak greedy selection.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-- Kolmogorov width over finite-dimensional linear subspaces. Nonempty compact
input sets give bounded errors for every candidate subspace. For a set with unbounded
errors the inner real `sSup` is the junk value `0`, so the definition is meant for bounded
sets. -/
def kolmogorovWidth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (n : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
    d = sSup ((bestApproximationError (V : Set H)) '' K)}

/-- The defining formula of `NASC.kolmogorovWidth`. -/
theorem kolmogorovWidth_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (n : ℕ) :
    kolmogorovWidth K n =
      sInf {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
        d = sSup ((bestApproximationError (V : Set H)) '' K)} :=
  (rfl)

private theorem bestApproximationError_bot {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (x : H) :
    bestApproximationError ((⊥ : Submodule ℝ H) : Set H) x = ‖x‖ := by
  rw [bestApproximationError_eq_infDist, Submodule.bot_coe, Metric.infDist_singleton,
    dist_zero_right]

private theorem bddAbove_bestApproximationError_image {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (K : Set H) (hK : IsCompact K) (V : Submodule ℝ H) :
    BddAbove ((bestApproximationError (V : Set H)) '' K) := by
  obtain ⟨M, hM⟩ := (hK.bddAbove_image (continuous_norm.continuousOn : ContinuousOn norm K))
  refine ⟨M, ?_⟩
  rintro d ⟨x, hx, rfl⟩
  rw [bestApproximationError_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (V.zero_mem : (0 : H) ∈ (V : Set H))).trans
    (by rw [dist_zero_right]; exact hM ⟨x, hx, rfl⟩)

private theorem kolmogorovWidth_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (_hK : IsCompact K) (_hKn : K.Nonempty) :
    kolmogorovWidth K 0 = sSup (norm '' K) := by
  have hS : {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 0 ∧
      d = sSup ((bestApproximationError (V : Set H)) '' K)} = {sSup (norm '' K)} := by
    ext d
    constructor
    · rintro ⟨V, hfd, hrank, rfl⟩
      let _ : FiniteDimensional ℝ V := hfd
      have hV : V = ⊥ := by
        refine (Submodule.eq_bot_iff V).mpr fun x hx => ?_
        have hzero :=
          (finrank_zero_iff_forall_zero (K := ℝ) (V := V)).mp
            (Nat.le_zero.mp hrank) ⟨x, hx⟩
        exact congrArg Subtype.val hzero
      rw [hV]
      exact congrArg sSup (image_congr fun x _ => bestApproximationError_bot x)
    · intro hd
      rw [mem_singleton_iff] at hd
      refine ⟨⊥, inferInstance, by simp [finrank_bot], ?_⟩
      rw [hd]
      exact congrArg sSup (image_congr fun x _ => (bestApproximationError_bot x).symm)
  rw [kolmogorovWidth_def, hS]
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ rfl
    exact ⟨sSup (norm '' K), fun y hy => le_of_eq (mem_singleton_iff.mp hy).symm⟩
  · refine le_csInf (singleton_nonempty _) fun b hb => ?_
    rw [mem_singleton_iff] at hb
    exact le_of_eq hb.symm

private theorem kolmogorovWidth_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (hK : IsCompact K) (hKn : K.Nonempty) (n : ℕ) :
    0 ≤ kolmogorovWidth K n := by
  rw [kolmogorovWidth_def]
  refine le_csInf ?_ ?_
  · exact ⟨sSup ((bestApproximationError ((⊥ : Submodule ℝ H) : Set H)) '' K), ⊥,
      inferInstance, by rw [finrank_bot]; exact Nat.zero_le n, rfl⟩
  · rintro d ⟨V, _, _, rfl⟩
    obtain ⟨x, hx⟩ := hKn
    exact le_trans (by rw [bestApproximationError_eq_infDist]; exact Metric.infDist_nonneg)
      (le_csSup (bddAbove_bestApproximationError_image K hK V) ⟨x, hx, rfl⟩)

private theorem exists_kolmogorov_subspace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (hK : IsCompact K) (_hKn : K.Nonempty) {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
      ∀ x ∈ K, bestApproximationError (V : Set H) x ≤ kolmogorovWidth K n + ε := by
  let S := {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
    d = sSup ((bestApproximationError (V : Set H)) '' K)}
  have hne : S.Nonempty := ⟨sSup ((bestApproximationError ((⊥ : Submodule ℝ H) : Set H)) '' K),
    ⊥, inferInstance, by rw [finrank_bot]; exact Nat.zero_le n, rfl⟩
  obtain ⟨d, ⟨V, hfd, hrank, rfl⟩, hd⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (kolmogorovWidth K n) hε)
  refine ⟨V, hfd, hrank, fun x hx => ?_⟩
  exact (le_csSup (bddAbove_bestApproximationError_image K hK V) ⟨x, hx, rfl⟩).trans hd.le

/-- Span of the first `n` vectors of a sequence. -/
private def greedySpan {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : ℕ → H) (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (range (fun j : Fin n ↦ g j.val))

/-- Uniform best-approximation error of `K` from `greedySpan g n`. -/
private def greedyErr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (g : ℕ → H) (n : ℕ) : ℝ :=
  sSup ((bestApproximationError (greedySpan g n : Set H)) '' K)

private theorem greedySpan_mono {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : ℕ → H) {m n : ℕ} (hmn : m ≤ n) : greedySpan g m ≤ greedySpan g n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hmn j, rfl⟩

private theorem greedyErr_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (hK : IsCompact K) (hKn : K.Nonempty) (g : ℕ → H) (n : ℕ) :
    0 ≤ greedyErr K g n := by
  obtain ⟨x, hx⟩ := hKn
  exact le_trans (by rw [bestApproximationError_eq_infDist]; exact Metric.infDist_nonneg)
    (le_csSup (bddAbove_bestApproximationError_image K hK (greedySpan g n)) ⟨x, hx, rfl⟩)

private theorem greedyErr_antitone {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (hK : IsCompact K) (hKn : K.Nonempty) (g : ℕ → H) {m n : ℕ} (hmn : m ≤ n) :
    greedyErr K g n ≤ greedyErr K g m := by
  refine csSup_le (hKn.image _) fun r hr => ?_
  obtain ⟨x, hx, hxeq⟩ := hr
  rw [← hxeq]
  refine le_trans ?_ (le_csSup (bddAbove_bestApproximationError_image K hK (greedySpan g m))
    ⟨x, hx, rfl⟩)
  rw [bestApproximationError_eq_infDist, bestApproximationError_eq_infDist]
  exact Metric.infDist_le_infDist_of_subset (greedySpan_mono g hmn) ⟨0, Submodule.zero_mem _⟩

private theorem greedyErr_le_kolmogorovWidth_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (K : Set H) (hK : IsCompact K) (hKn : K.Nonempty) (g : ℕ → H) (n : ℕ) :
    greedyErr K g n ≤ kolmogorovWidth K 0 := by
  rw [kolmogorovWidth_zero K hK hKn]
  refine csSup_le (hKn.image _) fun r hr => ?_
  obtain ⟨x, hx, hxeq⟩ := hr
  rw [← hxeq, bestApproximationError_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans
    (by rw [dist_zero_right]; exact le_csSup (hK.bddAbove_image
      (continuous_norm.continuousOn : ContinuousOn norm K)) ⟨x, hx, rfl⟩)

private theorem real_le_of_forall_pos_le_add {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hab
  have hlt : b < a := lt_of_not_ge hab
  have hle := h ((a - b) / 2) (div_pos (sub_pos.mpr hlt) two_pos)
  have hmid : b + (a - b) / 2 < a := by
    have : a - (b + (a - b) / 2) = (a - b) / 2 := by ring
    rw [← sub_pos, this]
    exact div_pos (sub_pos.mpr hlt) two_pos
  exact not_le_of_gt hmid hle

private theorem prod_nonneg_le_avg_pow {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hs : 0 < s.card) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  let w : ι → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hw : ∑ i ∈ s, w i = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
  have hgeom := Real.geom_mean_le_arith_mean_weighted s w z
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hw hz
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _) hgeom s.card
  have hL : (∏ i ∈ s, z i ^ w i) ^ s.card = ∏ i ∈ s, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast (z i ^ w i) s.card, ← Real.rpow_mul (hz i hi)]
    simp only [w]
    rw [inv_mul_cancel₀ hc, Real.rpow_one]
  have hR : ∑ i ∈ s, w i * z i = (∑ i ∈ s, z i) / s.card := by
    simp only [w, div_eq_mul_inv, mul_comm (z _), Finset.sum_mul]
  rw [hL, hR] at hpow
  exact hpow

private theorem norm_sq_sum_orthonormal {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u : ι → H} (hu : Orthonormal ℝ u)
    (c : ι → ℝ) : ‖∑ i, c i • u i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hu.inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_to_real, ← sq]

private theorem norm_constr_orthonormal {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : Fin N → H} (hu : Orthonormal ℝ u)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖(EuclideanSpace.basisFun (Fin N) ℝ).toBasis.constr ℝ u x‖ = ‖x‖ := by
  let e := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  have hs : e.constr ℝ u x = ∑ i, x i • u i := by
    rw [Module.Basis.constr_apply_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congr_fun (Module.Basis.equivFun_apply e x) i,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sum_orthonormal hu,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private theorem sum_inner_smul_eq_starProjection {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {u : ι → H}
    (hu : Orthonormal ℝ u) (x : H) [FiniteDimensional ℝ (Submodule.span ℝ (Set.range u))] :
    ∑ i, inner ℝ (u i) x • u i =
      (Submodule.span ℝ (Set.range u)).starProjection x := by
  let S := Submodule.span ℝ (Set.range u)
  let y := ∑ i, inner ℝ (u i) x • u i
  have hyS : y ∈ S := by
    refine Submodule.sum_mem _ fun i _ => ?_
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth : x - y ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ (v := u) (x := z)).mp hz
    rw [← hc]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_sub_right, hu.inner_right_fintype (fun j => inner ℝ (u j) x) i,
      sub_self, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hyS horth).symm

private theorem sum_sq_inner_eq_norm_sq_starProjection {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {u : ι → H}
    (hu : Orthonormal ℝ u) (x : H) [FiniteDimensional ℝ (Submodule.span ℝ (Set.range u))] :
    ∑ i, (inner ℝ (u i) x) ^ 2 = ‖(Submodule.span ℝ (Set.range u)).starProjection x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← sum_inner_smul_eq_starProjection hu x, hu.inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_to_real, ← sq]

private theorem norm_inner_row_le {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : Fin N → H} (hu : Orthonormal ℝ u) (x : H) :
    ‖WithLp.toLp 2 (fun j : Fin N => inner ℝ (u j) x)‖ ≤ ‖x‖ := by
  let S := Submodule.span ℝ (Set.range u)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  have hsq : ‖WithLp.toLp 2 (fun j : Fin N => inner ℝ (u j) x)‖ ^ 2 =
      ‖S.starProjection x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∑ i, ‖(WithLp.toLp 2 (fun j : Fin N => inner ℝ (u j) x)).ofLp i‖ ^ 2 =
        ∑ i, (inner ℝ (u i) x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rw [hcoord, sum_sq_inner_eq_norm_sq_starProjection hu x]
  have hle : ‖S.starProjection x‖ ≤ ‖x‖ := S.norm_starProjection_apply_le x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (by decide : (2 : ℕ) ≠ 0)).1
    (by rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2)

/-- Hadamard inequality: the absolute determinant is at most the product of the Euclidean
column norms. -/
private theorem abs_det_le_prod_col_norm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    |M.det| ≤ ∏ j : Fin k, ‖WithLp.toLp 2 (Mᵀ j)‖ := by
  let E := EuclideanSpace ℝ (Fin k)
  let v : Fin k → E := fun j => WithLp.toLp 2 (Mᵀ j)
  have hfin : Module.finrank ℝ E = Fintype.card (Fin k) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hfin v
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  have hbdet : b.toBasis.det v = ∏ i, inner ℝ (b i) (v i) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_det hfin v
  have hunit : |e.toBasis.det (⇑b)| = 1 := by
    rw [← Real.norm_eq_abs]
    exact OrthonormalBasis.det_to_matrix_orthonormalBasis e b
  have hmul : e.toBasis.toMatrix (⇑b) * b.toBasis.toMatrix v = e.toBasis.toMatrix v :=
    Module.Basis.toMatrix_mul_toMatrix (b := e.toBasis) (b' := b.toBasis) v
  have hdet : e.toBasis.det v = e.toBasis.det (⇑b) * b.toBasis.det v := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.det_mul, hmul]
  have habs : |e.toBasis.det v| = |b.toBasis.det v| := by
    rw [hdet, abs_mul, hunit, one_mul]
  have hM : e.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [← hM, habs, hbdet, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  calc
    |inner ℝ (b i) (v i)| ≤ ‖b i‖ * ‖v i‖ := abs_real_inner_le_norm _ _
    _ = ‖v i‖ := by rw [b.norm_eq_one i, one_mul]

private theorem abs_det_mul_onb {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (φ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    let U : Matrix (Fin N) (Fin N) ℝ := fun t j => (φ j) t
    |(G * U).det| = |G.det| := by
  intro U
  have hU : Uᵀ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have hsum : ∑ t, U t a * U t b = inner ℝ (φ a) (φ b) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hsum, orthonormal_iff_ite.mp φ.orthonormal]
  have hdetU : U.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  have habsU : |U.det| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hdetU, one_pow])
  rw [Matrix.det_mul, abs_mul, habsU, mul_one]

private theorem exists_submodule_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) {m : ℕ}
    (hm : Module.finrank ℝ W ≤ m) (hmE : m ≤ Module.finrank ℝ E) :
    ∃ S : Submodule ℝ E, W ≤ S ∧ Module.finrank ℝ S = m := by
  let r := m - Module.finrank ℝ W
  have hr : Module.finrank ℝ W + r = m := Nat.add_sub_of_le hm
  have horth := Submodule.finrank_add_finrank_orthogonal W
  have hrW : r ≤ Module.finrank ℝ Wᗮ := by
    have hle : Module.finrank ℝ W + r ≤ Module.finrank ℝ W + Module.finrank ℝ Wᗮ := by
      rw [hr, horth]
      exact hmE
    exact Nat.le_of_add_le_add_left hle
  let b := Module.finBasis ℝ Wᗮ
  have hv : LinearIndependent ℝ (fun i : Fin r => (b (Fin.castLE hrW i) : E)) :=
    (b.linearIndependent.comp (Fin.castLE hrW) (Fin.castLE_injective hrW)).map'
      Wᗮ.subtype (Submodule.ker_subtype Wᗮ)
  let S0 := Submodule.span ℝ (Set.range fun i : Fin r => (b (Fin.castLE hrW i) : E))
  let _ : FiniteDimensional ℝ S0 := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hS0le : S0 ≤ Wᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hrW i)).property
  have hcard : Module.finrank ℝ S0 = r := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hdisj : Disjoint W S0 := by
    rw [Submodule.disjoint_def]
    intro x hxW hxS
    have hxbot : x ∈ W ⊓ Wᗮ := ⟨hxW, hS0le hxS⟩
    rw [Submodule.inf_orthogonal_eq_bot W] at hxbot
    exact (Submodule.mem_bot ℝ).mp hxbot
  have hfin : Module.finrank ℝ ↑(W ⊔ S0) = m := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W S0
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    rw [hsup, hcard, hr]
  exact ⟨W ⊔ S0, le_sup_left, hfin⟩

private theorem span_orthonormal_index_eq {N : ℕ}
    (φ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (idx : Fin N → Bool)
    (b : Bool) (A : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hmem : ∀ a : Fin N, φ a ∈ A (idx a))
    (hcard : Fintype.card {a : Fin N // idx a = b} = Module.finrank ℝ (A b)) :
    Submodule.span ℝ (Set.range fun a : {a : Fin N // idx a = b} => φ a.1) = A b := by
  let s := {a : Fin N // idx a = b}
  let v : s → EuclideanSpace ℝ (Fin N) := fun a => φ a.1
  have hv : Orthonormal ℝ v := φ.orthonormal.comp Subtype.val Subtype.val_injective
  have hle : Submodule.span ℝ (Set.range v) ≤ A b := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact a.property ▸ hmem a.1
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Module.finrank ℝ (A b) := by
    rw [finrank_span_eq_card hv.linearIndependent, hcard]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

private theorem sum_sq_filter_eq_starProjection {N : ℕ} (C G : Matrix (Fin N) (Fin N) ℝ)
    (φ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (idx : Fin N → Bool)
    (A : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : Bool)
    [(A b).HasOrthogonalProjection]
    (hC : ∀ i j, C i j = inner ℝ (φ j) (WithLp.toLp 2 (G i)))
    (hmem : ∀ a : Fin N, φ a ∈ A (idx a))
    (hcard : Fintype.card {a : Fin N // idx a = b} = Module.finrank ℝ (A b)) :
    ∑ j ∈ Finset.univ.filter fun a => idx a = b, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 =
      ∑ i, ‖(A b).starProjection (WithLp.toLp 2 (G i))‖ ^ 2 := by
  let s := {a : Fin N // idx a = b}
  let v : s → EuclideanSpace ℝ (Fin N) := fun a => φ a.1
  have hv : Orthonormal ℝ v := φ.orthonormal.comp Subtype.val Subtype.val_injective
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hspan := span_orthonormal_index_eq φ idx b A hmem hcard
  have hcol : ∀ j, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 = ∑ i, C i j ^ 2 := by
    intro j
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_toLp, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]
  calc
    ∑ j ∈ Finset.univ.filter fun a => idx a = b, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2
        = ∑ j ∈ Finset.univ.filter fun a => idx a = b, ∑ i, C i j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => hcol j
    _ = ∑ i, ∑ j ∈ Finset.univ.filter fun a => idx a = b, C i j ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ a : s, (inner ℝ (v a) (WithLp.toLp 2 (G i))) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_subtype (p := fun a => idx a = b)
            (Finset.univ.filter fun a => idx a = b)
            (fun a => by simp [Finset.mem_filter]) (fun j => C i j ^ 2)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hC]
    _ = ∑ i, ‖(Submodule.span ℝ (Set.range v)).starProjection
          (WithLp.toLp 2 (G i))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ =>
            sum_sq_inner_eq_norm_sq_starProjection hv _
    _ = ∑ i, ‖(A b).starProjection (WithLp.toLp 2 (G i))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmemS : (Submodule.span ℝ (Set.range v)).starProjection
              (WithLp.toLp 2 (G i)) ∈ A b := hspan ▸
            (Submodule.span ℝ (Set.range v)).starProjection_apply_mem _
          have horthEq : (Submodule.span ℝ (Set.range v))ᗮ = (A b)ᗮ :=
            congrArg Submodule.orthogonal hspan
          have hvo : WithLp.toLp 2 (G i) -
              (Submodule.span ℝ (Set.range v)).starProjection (WithLp.toLp 2 (G i)) ∈
                (A b)ᗮ := horthEq ▸
            (Submodule.span ℝ (Set.range v)).sub_starProjection_mem_orthogonal _
          rw [Submodule.eq_starProjection_of_mem_orthogonal hmemS hvo]

/-- Hadamard and AM-GM once the column squares are the two projection sums. -/
private theorem det_sq_of_proj_sums {N : ℕ} (G C : Matrix (Fin N) (Fin N) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) [W.HasOrthogonalProjection]
    (idx : Fin N → Bool) (hm : 0 < Module.finrank ℝ W) (hm' : Module.finrank ℝ W < N)
    (habs : |C.det| = |G.det|)
    (hcardT : (Finset.univ.filter fun a : Fin N => idx a = true).card = Module.finrank ℝ W)
    (hcardF : (Finset.univ.filter fun a : Fin N => idx a = false).card =
      N - Module.finrank ℝ W)
    (hsumT : ∑ j ∈ Finset.univ.filter fun a => idx a = true, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 =
      ∑ i, ‖W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2)
    (hsumF : ∑ j ∈ Finset.univ.filter fun a => idx a = false, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 =
      ∑ i, ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) :
    G.det ^ 2 ≤
      ((∑ i, ‖W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) / Module.finrank ℝ W) ^
          Module.finrank ℝ W *
        ((∑ i, ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) /
            (N - Module.finrank ℝ W)) ^ (N - Module.finrank ℝ W) := by
  have hnot : Finset.univ.filter fun a : Fin N => idx a ≠ true =
      Finset.univ.filter fun a : Fin N => idx a = false := by
    ext a
    cases hidx : idx a <;> simp [hidx]
  have hsplit : ∏ j, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 =
      (∏ j ∈ Finset.univ.filter fun a => idx a = true, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2) *
        ∏ j ∈ Finset.univ.filter fun a => idx a = false, ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2 := by
    rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
  have htpos : 0 < (Finset.univ.filter fun a : Fin N => idx a = true).card := by
    rw [hcardT]; exact hm
  have hfpos : 0 < (Finset.univ.filter fun a : Fin N => idx a = false).card := by
    rw [hcardF]; exact Nat.sub_pos_of_lt hm'
  have ht := prod_nonneg_le_avg_pow (Finset.univ.filter fun a : Fin N => idx a = true)
    (fun j => ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2) htpos fun _ _ => sq_nonneg _
  have hf := prod_nonneg_le_avg_pow (Finset.univ.filter fun a : Fin N => idx a = false)
    (fun j => ‖WithLp.toLp 2 (Cᵀ j)‖ ^ 2) hfpos fun _ _ => sq_nonneg _
  rw [hsumT, hcardT] at ht
  rw [hsumF, hcardF] at hf
  have hcast : (↑(N - Module.finrank ℝ W) : ℝ) = ↑N - ↑(Module.finrank ℝ W) :=
    Nat.cast_sub (Nat.le_of_lt hm')
  rw [hcast] at hf
  rw [← sq_abs, ← habs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_det_le_prod_col_norm C) 2).trans ?_
  rw [← Finset.prod_pow, hsplit]
  exact mul_le_mul ht hf (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)) _)

/-- Cohen–DeVore determinant bound for a subordinate orthonormal basis of `W ⊕ Wᗮ`. -/
private theorem det_sq_le_block_avg {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) [W.HasOrthogonalProjection]
    (hm : 0 < Module.finrank ℝ W) (hm' : Module.finrank ℝ W < N) :
    G.det ^ 2 ≤
      ((∑ i, ‖W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) / Module.finrank ℝ W) ^
          Module.finrank ℝ W *
        ((∑ i, ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) /
            (N - Module.finrank ℝ W)) ^ (N - Module.finrank ℝ W) := by
  let E := EuclideanSpace ℝ (Fin N)
  let A : Bool → Submodule ℝ E := fun b => cond b W Wᗮ
  have hOrth : OrthogonalFamily ℝ (fun b => (A b : Type _)) fun b => (A b).subtypeₗᵢ := by
    simpa [A] using Submodule.orthogonalFamily_self (K := W)
  have hset : (Set.univ : Set Bool) = {true, false} := by
    ext b
    cases b <;> simp
  have hInt : DirectSum.IsInternal A :=
    (DirectSum.isInternal_submodule_iff_isCompl (i := true) (j := false) A
      (by decide) hset).2
      (by simpa [A, Bool.cond_true, Bool.cond_false] using W.isCompl_orthogonal)
  have hn : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
  let φ := hInt.subordinateOrthonormalBasis hn hOrth
  let idx : Fin N → Bool := fun a => hInt.subordinateOrthonormalBasisIndex hn a hOrth
  let U : Matrix (Fin N) (Fin N) ℝ := fun t j => (φ j) t
  let C := G * U
  have hC : ∀ i j, C i j = inner ℝ (φ j) (WithLp.toLp 2 (G i)) := by
    intro i j
    unfold C
    rw [Matrix.mul_apply]
    simp only [U]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [RCLike.inner_apply, RCLike.conj_to_real, PiLp.toLp_apply]
  have hmem : ∀ a, φ a ∈ A (idx a) := fun a =>
    hInt.subordinateOrthonormalBasis_subordinate hn a hOrth
  have hcard (b : Bool) : Fintype.card {a : Fin N // idx a = b} = Module.finrank ℝ (A b) := by
    rw [Fintype.card_subtype]
    simpa [idx] using hInt.card_filter_subordinateOrthonormalBasisIndex_eq hn hOrth b
  let _ : (A true).HasOrthogonalProjection := by
    simpa [A] using inferInstanceAs W.HasOrthogonalProjection
  let _ : (A false).HasOrthogonalProjection := by
    simpa [A] using inferInstanceAs Wᗮ.HasOrthogonalProjection
  have hsumA (b : Bool) [(A b).HasOrthogonalProjection] :=
    sum_sq_filter_eq_starProjection C G φ idx A b hC hmem (hcard b)
  have htrue : A true = W := by simp [A]
  have hfalse : A false = Wᗮ := by simp [A]
  have horth : Module.finrank ℝ Wᗮ = N - Module.finrank ℝ W :=
    Submodule.finrank_add_finrank_orthogonal' (K := W) (n := N - Module.finrank ℝ W)
      (by rw [hn, Nat.add_sub_of_le (Nat.le_of_lt hm')])
  have hcardT : (Finset.univ.filter fun a : Fin N => idx a = true).card =
      Module.finrank ℝ W := by
    rw [← htrue, ← hInt.card_filter_subordinateOrthonormalBasisIndex_eq hn hOrth true]
  have hcardF : (Finset.univ.filter fun a : Fin N => idx a = false).card =
      N - Module.finrank ℝ W := by
    rw [← horth, ← hfalse]
    rw [← hInt.card_filter_subordinateOrthonormalBasisIndex_eq hn hOrth false]
  have hsumT := hsumA true
  simp only [htrue] at hsumT
  have hsumF := hsumA false
  simp only [hfalse, Submodule.starProjection_orthogonal_val] at hsumF
  have habsC : |C.det| = |G.det| := by
    unfold C
    exact abs_det_mul_onb G φ
  exact det_sq_of_proj_sums G C W idx hm hm' habsC hcardT hcardF hsumT hsumF

private theorem constr_orthonormal_apply {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : Fin N → H} (_hu : Orthonormal ℝ u)
    (x : EuclideanSpace ℝ (Fin N)) :
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.constr ℝ u x = ∑ j, x j • u j := by
  let e := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  rw [Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [congr_fun (Module.Basis.equivFun_apply e x) j, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

/-- Equal block sizes turn the Cohen–DeVore determinant bound into `(2 R δ) ^ N`. -/
private theorem det_sq_le_two_radius {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n)))) [W.HasOrthogonalProjection]
    (hW : Module.finrank ℝ W = n) {R δ : ℝ} (_hR : 0 ≤ R) (_hδ : 0 ≤ δ)
    (hrow : ∀ i, ‖WithLp.toLp 2 (G i)‖ ≤ R)
    (hdist : ∀ i, bestApproximationError (W : Set _) (WithLp.toLp 2 (G i)) ≤ δ) :
    G.det ^ 2 ≤ (2 * R * δ) ^ (2 * n) := by
  have hpos : 0 < Module.finrank ℝ W := by rwa [hW]
  have hlt : Module.finrank ℝ W < 2 * n := by rw [hW]; omega
  have hbound := det_sq_le_block_avg G W hpos hlt
  have hsumR : ∑ i, ‖W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2 ≤ (2 * n : ℝ) * R ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((W.norm_starProjection_apply_le _).trans (hrow i)) 2).trans ?_
    have hconst : ∑ _ : Fin (2 * n), R ^ 2 = (2 * n : ℝ) * R ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    exact le_of_eq hconst
  have hterm : ∀ i : Fin (2 * n),
      ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2 ≤ δ ^ 2 := by
    intro i
    have hnorm : ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ =
        bestApproximationError (W : Set _) (WithLp.toLp 2 (G i)) := by
      rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
      exact (bestApproximationError_eq_infDist _ _).symm
    rw [hnorm]
    exact pow_le_pow_left₀
      (by rw [bestApproximationError_eq_infDist]; exact Metric.infDist_nonneg) (hdist i) 2
  have hsumD : ∑ i, ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2 ≤
      (2 * n : ℝ) * δ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    have hconst : ∑ _ : Fin (2 * n), δ ^ 2 = (2 * n : ℝ) * δ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    exact le_of_eq hconst
  have hsub : 2 * n - n = n := by omega
  have hsubR : (↑(2 * n) : ℝ) - ↑n = ↑n := by
    rw [Nat.cast_mul]
    ring
  rw [hW, hsub, hsubR] at hbound
  have hcard : (0 : ℝ) < n := by exact_mod_cast hn
  have havgR : (∑ i, ‖W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) / n ≤ 2 * R ^ 2 := by
    rw [div_le_iff₀ hcard]
    exact hsumR.trans_eq (by ring)
  have havgD :
      (∑ i, ‖WithLp.toLp 2 (G i) - W.starProjection (WithLp.toLp 2 (G i))‖ ^ 2) / n ≤
        2 * δ ^ 2 := by
    rw [div_le_iff₀ hcard]
    exact hsumD.trans_eq (by ring)
  refine hbound.trans ?_
  refine (mul_le_mul
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      havgR n)
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      havgD n)
    (pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) _)
    (pow_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) _)).trans ?_
  rw [← mul_pow, show (2 * R ^ 2) * (2 * δ ^ 2) = (2 * R * δ) ^ 2 by ring, pow_mul]

/-- Pull a Kolmogorov subspace back to coordinates of an orthonormal set. -/
private theorem exists_coord_subspace {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : Fin N → H} (hu : Orthonormal ℝ u)
    (W : Submodule ℝ H) [FiniteDimensional ℝ W] [W.HasOrthogonalProjection] {n : ℕ}
    (hWn : Module.finrank ℝ W ≤ n) (hnN : n ≤ N) (g : Fin N → H) {δ : ℝ}
    (hdist : ∀ i, bestApproximationError (W : Set H) (g i) ≤ δ) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin N)), Module.finrank ℝ S = n ∧
      ∀ i, bestApproximationError (S : Set _)
        (WithLp.toLp 2 (fun j => inner ℝ (u j) (g i))) ≤ δ := by
  let e := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let synth := e.constr ℝ u
  have hinj : Function.Injective synth := by
    intro x y hxy
    have h0 : ‖x - y‖ = 0 := by
      rw [← norm_constr_orthonormal hu (x - y), map_sub, hxy, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let SH := Submodule.span ℝ (Set.range u)
  let _ : FiniteDimensional ℝ SH := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let _ : CompleteSpace SH := FiniteDimensional.completeSpace ℝ SH
  have hrange : LinearMap.range synth = SH := e.constr_range ℝ
  let Wimg := W.map SH.starProjection.toLinearMap
  have hle_range : Wimg ≤ LinearMap.range synth := by
    rw [hrange]
    intro y hy
    obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hy
    exact SH.starProjection_apply_mem w
  have hfin : Module.finrank ℝ (Wimg.comap synth) ≤ n := by
    rw [LinearEquiv.finrank_eq (Submodule.comap_equiv_self_of_inj_of_le hinj hle_range)]
    exact (Submodule.finrank_map_le _ W).trans hWn
  obtain ⟨S, hSW, hS⟩ := exists_submodule_finrank_eq (Wimg.comap synth) hfin
    (by rw [finrank_euclideanSpace_fin]; exact hnN)
  refine ⟨S, hS, fun i => ?_⟩
  let row : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j => inner ℝ (u j) (g i)
  let p := W.starProjection (g i)
  let q := SH.starProjection p
  have hrow : synth row = SH.starProjection (g i) := by
    rw [constr_orthonormal_apply hu row, sum_inner_smul_eq_starProjection hu (g i)]
  have hq : q ∈ Wimg := Submodule.mem_map.mpr ⟨p, W.starProjection_apply_mem (g i), rfl⟩
  have hqS : q ∈ LinearMap.range synth := by
    rw [hrange]
    exact SH.starProjection_apply_mem p
  obtain ⟨coord, hcoord⟩ := hqS
  have hcomap : coord ∈ Wimg.comap synth := by
    rw [Submodule.mem_comap, hcoord]
    exact hq
  have hle : ‖row - coord‖ ≤ bestApproximationError (W : Set H) (g i) := by
    rw [← norm_constr_orthonormal hu (row - coord), map_sub, hrow, hcoord]
    dsimp only [q]
    rw [← ContinuousLinearMap.map_sub]
    refine (SH.norm_starProjection_apply_le (g i - p)).trans ?_
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist,
      ← bestApproximationError_eq_infDist]
  rw [bestApproximationError_eq_infDist]
  refine (Metric.infDist_le_dist_of_mem (hSW hcomap)).trans ?_
  rw [dist_eq_norm]
  exact hle.trans (hdist i)

/-- Orthonormal residuals of a weak greedy sequence, with positive diagonal Gram entries. -/
private theorem exists_weakGreedy_direction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Set H) (hK : IsCompact K) (g : ℕ → H)
    (hg : ∀ n, g n ∈ K) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsel : ∀ t, γ * greedyErr K g t ≤
      bestApproximationError (greedySpan g t : Set H) (g t))
    {N : ℕ} (hσ : 0 < greedyErr K g N) :
    ∃ u : Fin N → H, Orthonormal ℝ u ∧
      (∀ i, u i ∈ (greedySpan g i.val)ᗮ) ∧
      ∀ i, γ * greedyErr K g N ≤ inner ℝ (u i) (g i.val) := by
  have hγpos : 0 < γ := (mem_Ioc.mp hγ).1
  let _ (t : ℕ) : FiniteDimensional ℝ (greedySpan g t) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range fun j : Fin t => g j.val)
  let _ (t : ℕ) : CompleteSpace (greedySpan g t) :=
    FiniteDimensional.completeSpace ℝ (greedySpan g t)
  let r : Fin N → H := fun i => g i.val - (greedySpan g i.val).starProjection (g i.val)
  have hr : ∀ i, ‖r i‖ = bestApproximationError (greedySpan g i.val : Set H) (g i.val) := by
    intro i
    simp only [r]
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    exact (bestApproximationError_eq_infDist _ _).symm
  have hge : ∀ i, γ * greedyErr K g N ≤ ‖r i‖ := by
    intro i
    have hanti := greedyErr_antitone K hK ⟨g 0, hg 0⟩ g (Nat.le_of_lt i.isLt)
    exact ((mul_le_mul_of_nonneg_left hanti hγpos.le).trans (hsel i.val)).trans_eq (hr i).symm
  have hne : ∀ i, r i ≠ 0 := fun i =>
    norm_ne_zero_iff.mp (ne_of_gt ((mul_pos hγpos hσ).trans_le (hge i)))
  let u : Fin N → H := fun i => (‖r i‖)⁻¹ • r i
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => norm_smul_inv_norm (hne i)
  have hmem : ∀ i, u i ∈ (greedySpan g i.val)ᗮ := fun i => by
    simp only [u]
    exact Submodule.smul_mem _ _ ((greedySpan g i.val).sub_starProjection_mem_orthogonal _)
  have hsum : ∀ i, r i = ‖r i‖ • u i := fun i => by
    simp only [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne i)), one_smul]
  have horth : ∀ i j, i.val < j.val → inner ℝ (u i) (u j) = 0 := by
    intro i j hlt
    have hgi : g i.val ∈ greedySpan g j.val := Submodule.subset_span ⟨⟨i.val, hlt⟩, rfl⟩
    have hri : r i ∈ greedySpan g j.val := Submodule.sub_mem _ hgi
      (greedySpan_mono g (Nat.le_of_lt hlt) ((greedySpan g i.val).starProjection_apply_mem _))
    exact Submodule.inner_right_of_mem_orthogonal
      (by simp only [u]; exact Submodule.smul_mem _ _ hri) (hmem j)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hu1 i, one_pow]
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact horth i j hlt
      · rw [real_inner_comm]
        exact horth j i hgt
  have hdiag : ∀ i, γ * greedyErr K g N ≤ inner ℝ (u i) (g i.val) := by
    intro i
    have h0 : inner ℝ (u i) ((greedySpan g i.val).starProjection (g i.val)) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        ((greedySpan g i.val).starProjection_apply_mem (g i.val)) (hmem i)
    calc
      γ * greedyErr K g N ≤ ‖r i‖ := hge i
      _ = inner ℝ (u i) (r i) := by
        conv_rhs => rw [hsum i]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hu1 i, one_pow, mul_one]
      _ = inner ℝ (u i) (g i.val) := by
        simp only [r]
        rw [inner_sub_right, h0, sub_zero]
  exact ⟨u, hu, hmem, hdiag⟩

/-- Lower-triangular Gram determinant of the first `N` weak greedy snapshots. -/
private theorem exists_weakGreedy_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Set H) (hK : IsCompact K) (g : ℕ → H) (hg : ∀ n, g n ∈ K)
    {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsel : ∀ t, γ * greedyErr K g t ≤
      bestApproximationError (greedySpan g t : Set H) (g t))
    {N : ℕ} (hσ : 0 < greedyErr K g N) :
    ∃ u : Fin N → H, Orthonormal ℝ u ∧
      Matrix.IsLowerTriangular (fun i j : Fin N => inner ℝ (u j) (g i.val)) ∧
      (γ * greedyErr K g N) ^ N ≤
        Matrix.det (fun i j : Fin N => inner ℝ (u j) (g i.val)) ∧
      ∀ i : Fin N, ‖WithLp.toLp 2 (fun j => inner ℝ (u j) (g i.val))‖ ≤
        kolmogorovWidth K 0 := by
  obtain ⟨u, hu, hmem, hdiag⟩ := exists_weakGreedy_direction K hK g hg hγ hsel hσ
  have htri : Matrix.IsLowerTriangular (fun i j : Fin N => inner ℝ (u j) (g i.val)) := by
    intro i j hij
    have hlt : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
    have hgi : g i.val ∈ greedySpan g j.val := Submodule.subset_span ⟨⟨i.val, hlt⟩, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hgi (hmem j)
  have hdet : (γ * greedyErr K g N) ^ N ≤
      Matrix.det (fun i j : Fin N => inner ℝ (u j) (g i.val)) := by
    rw [Matrix.det_of_isLowerTriangular (fun i j : Fin N => inner ℝ (u j) (g i.val)) htri]
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => mul_nonneg (mem_Ioc.mp hγ).1.le
        (greedyErr_nonneg K hK ⟨g 0, hg 0⟩ g N)) (fun i _ => hdiag i)
  have hrow : ∀ i : Fin N, ‖WithLp.toLp 2 (fun j => inner ℝ (u j) (g i.val))‖ ≤
      kolmogorovWidth K 0 := by
    intro i
    refine (norm_inner_row_le hu (g i.val)).trans ?_
    rw [kolmogorovWidth_zero K hK ⟨g 0, hg 0⟩]
    exact le_csSup (hK.bddAbove_image
      (continuous_norm.continuousOn : ContinuousOn norm K)) ⟨g i.val, hg i.val, rfl⟩
  exact ⟨u, hu, htri, hdet, hrow⟩

private theorem weakGreedy_sq_le_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Set H) (hK : IsCompact K) (g : ℕ → H) (hg : ∀ n, g n ∈ K)
    {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsel : ∀ t, γ * greedyErr K g t ≤
      bestApproximationError (greedySpan g t : Set H) (g t))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (γ * greedyErr K g (2 * n)) ^ 2 ≤
      2 * kolmogorovWidth K 0 * (kolmogorovWidth K n + ε) := by
  by_cases hσ : greedyErr K g (2 * n) = 0
  · rw [hσ, mul_zero, zero_pow (by decide)]
    exact mul_nonneg (mul_nonneg zero_le_two (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ 0))
      (add_nonneg (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ n) hε.le)
  · have hσpos : 0 < greedyErr K g (2 * n) :=
      lt_of_le_of_ne (greedyErr_nonneg K hK ⟨g 0, hg 0⟩ g (2 * n)) (Ne.symm hσ)
    obtain ⟨u, hu, htri, hdet, hrow⟩ := exists_weakGreedy_gram K hK g hg hγ hsel hσpos
    let R := kolmogorovWidth K 0
    let δ := kolmogorovWidth K n + ε
    have hR : 0 ≤ R := kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ 0
    have hδ : 0 ≤ δ := add_nonneg (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ n) hε.le
    obtain ⟨W, hfd, hrank, hWdist⟩ :=
      exists_kolmogorov_subspace K hK ⟨g 0, hg 0⟩ (n := n) hε
    let _ : FiniteDimensional ℝ W := hfd
    let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    obtain ⟨S, hS, hSdist⟩ := exists_coord_subspace hu W hrank (by omega : n ≤ 2 * n)
      (fun i : Fin (2 * n) => g i.val) (fun i => hWdist (g i.val) (hg i.val))
    let G : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j => inner ℝ (u j) (g i.val)
    have hGdet : G.det ^ 2 ≤ (2 * R * δ) ^ (2 * n) :=
      det_sq_le_two_radius hn G S hS hR hδ (fun i => by simpa [G, R] using hrow i)
        (fun i => by simpa [G, δ] using hSdist i)
    have hlow : (γ * greedyErr K g (2 * n)) ^ (2 * n) ≤ G.det := by simpa [G] using hdet
    have hexp : ((γ * greedyErr K g (2 * n)) ^ 2) ^ (2 * n) =
        ((γ * greedyErr K g (2 * n)) ^ (2 * n)) ^ 2 :=
      ((pow_mul (γ * greedyErr K g (2 * n)) 2 (2 * n)).symm.trans
        (congrArg (fun k : ℕ => (γ * greedyErr K g (2 * n)) ^ k)
          (Nat.mul_comm 2 (2 * n)))).trans
        (pow_mul (γ * greedyErr K g (2 * n)) (2 * n) 2)
    have hsq : ((γ * greedyErr K g (2 * n)) ^ 2) ^ (2 * n) ≤ (2 * R * δ) ^ (2 * n) := by
      rw [hexp]
      exact (pow_le_pow_left₀ (pow_nonneg (mul_nonneg (mem_Ioc.mp hγ).1.le hσpos.le) _)
        hlow 2).trans hGdet
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hR) hδ)
      (by omega : 2 * n ≠ 0)).1 hsq

private theorem weakGreedy_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Set H) (hK : IsCompact K) (g : ℕ → H) (hg : ∀ n, g n ∈ K)
    {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsel : ∀ t, γ * greedyErr K g t ≤
      bestApproximationError (greedySpan g t : Set H) (g t))
    {n : ℕ} (hn : 0 < n) :
    (γ * greedyErr K g (2 * n)) ^ 2 ≤ 2 * kolmogorovWidth K 0 * kolmogorovWidth K n := by
  refine real_le_of_forall_pos_le_add fun η hη => ?_
  by_cases hd0 : kolmogorovWidth K 0 = 0
  · have h := weakGreedy_sq_le_add K hK g hg hγ hsel hn (ε := 1) one_pos
    rw [hd0, mul_zero, zero_mul] at h
    refine h.trans ?_
    rw [hd0, mul_zero, zero_mul, zero_add]
    exact hη.le
  · have hd0pos : 0 < kolmogorovWidth K 0 :=
      lt_of_le_of_ne (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ 0) (Ne.symm hd0)
    let ε : ℝ := η / (2 * kolmogorovWidth K 0)
    have hε : 0 < ε := div_pos hη (mul_pos two_pos hd0pos)
    have h := weakGreedy_sq_le_add K hK g hg hγ hsel hn hε
    refine h.trans (le_of_eq ?_)
    simp only [ε]
    rw [mul_add, mul_div_cancel₀ η (mul_pos two_pos hd0pos).ne']

private theorem weakGreedy_le_inv_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Set H) (hK : IsCompact K) (g : ℕ → H) (hg : ∀ n, g n ∈ K)
    {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hsel : ∀ t, γ * greedyErr K g t ≤
      bestApproximationError (greedySpan g t : Set H) (g t))
    {n : ℕ} (hn : 0 < n) :
    greedyErr K g (2 * n) ≤ γ⁻¹ * Real.sqrt (2 * kolmogorovWidth K 0 * kolmogorovWidth K n) := by
  have hγpos : 0 < γ := (mem_Ioc.mp hγ).1
  have hsq := weakGreedy_sq_le K hK g hg hγ hsel hn
  have hleft : 0 ≤ γ * greedyErr K g (2 * n) :=
    mul_nonneg hγpos.le (greedyErr_nonneg K hK ⟨g 0, hg 0⟩ g (2 * n))
  have hrad : 0 ≤ 2 * kolmogorovWidth K 0 * kolmogorovWidth K n :=
    mul_nonneg (mul_nonneg zero_le_two (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ 0))
      (kolmogorovWidth_nonneg K hK ⟨g 0, hg 0⟩ n)
  have hroot := (Real.le_sqrt hleft hrad).2 hsq
  have hscale : greedyErr K g (2 * n) = γ⁻¹ * (γ * greedyErr K g (2 * n)) := by
    rw [← mul_assoc, inv_mul_cancel₀ hγpos.ne', one_mul]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hγpos.le)

/-- **Gap 24.6.** The Hilbert-space weak greedy error is bounded by the geometric
mean of the initial and optimal $n$-width errors after $2n$ selections. -/
theorem weak_greedy_error_two_mul_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (hK : IsCompact K)
    (g : ℕ → H) (hg : ∀ n, g n ∈ K) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    let V := fun n ↦ Submodule.span ℝ (range (fun j : Fin n ↦ g j.val))
    let err := fun n ↦ sSup ((bestApproximationError (V n : Set H)) '' K)
    (∀ n, γ * err n ≤ bestApproximationError (V n : Set H) (g n)) →
    ∀ n : ℕ, 0 < n → err (2 * n) ≤
      γ⁻¹ * Real.sqrt (2 * kolmogorovWidth K 0 * kolmogorovWidth K n) := by
  dsimp only
  intro hsel n hn
  exact weakGreedy_le_inv_sqrt K hK g hg hγ hsel hn

end NASC
