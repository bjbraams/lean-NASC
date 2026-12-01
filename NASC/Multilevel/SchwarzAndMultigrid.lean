/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import NASC.Support.LinearAlgebra

/-!
# Multilevel and Schwarz methods

Two-grid smoothing, cycle estimates, optimal decompositions, successive correction,
and spectral bounds for additive Schwarz and BDDC lifts. Subspace corrections use the
orthogonal projections `Submodule.starProjection`, with the Hilbert inner product playing the
role of the energy inner product. Lions' lemma uses Mathlib's adjoint pairing and the
finite-dimensional inverse of an injective endomorphism. The symmetric two-grid proof uses
Mathlib's identity for the norm of an operator composed with its adjoint. The two-level
identity uses Mathlib’s Rayleigh extremum and coercive invertibility theorems.

## Main definitions

* `NASC.projectionSweep`: the error propagation operator of successive subspace correction.

## Main results

* `NASC.norm_twoGrid_le`: the two-grid bound from smoothing and approximation properties.
* `NASC.norm_symmetricTwoGrid_le`: the symmetric two-grid estimate.
* `NASC.norm_projectionSweep_sq_eq_xuZikatanov`: the Xu--Zikatanov identity.
* `NASC.norm_twoLevel_sq_eq_coarseOptimization`: the two-level convergence identity.
* `NASC.schwarz_rayleigh_bounds`: spectral bounds for additive Schwarz, and
  `NASC.schwarz_condition_bound_of_overlap_decomposition` the resulting condition bound.
* `NASC.exists_additiveInverse_isLeast_energy`: Lions' lemma.
* `NASC.exists_wCycle_uniform_bound`, `NASC.fullMultigrid_dyadic_error_le`: cycle recurrences.
* `NASC.bddc_averaging_spectral_bounds`: the BDDC spectral estimate.
-/

public section

noncomputable section

namespace NASC

open Set
open scoped NNReal

/-- **Gap 20.1.** The two-grid error operator `(1 - B A) S^ν` is bounded by the smoothing
budget times the relative inverse approximation constant. It is an identity in any normed
ring, applied to the unit `A` (for example a continuous linear equivalence). On the zero ring
the hypotheses carry no information and `0 ≤ η` is needed. -/
theorem norm_twoGrid_le {R : Type*} [SeminormedRing R] (A : Rˣ) (B S : R)
    (ν : ℕ) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (happrox : ‖(↑A⁻¹ : R) - B‖ ≤ C / ‖(A : R)‖)
    (hsmooth : ‖(A : R) * S ^ ν‖ ≤ η * ‖(A : R)‖) :
    ‖(1 - B * A) * S ^ ν‖ ≤ C * η := by
  rw [← A.inv_mul, ← sub_mul, mul_assoc]
  calc
    _ ≤ ‖(↑A⁻¹ : R) - B‖ * ‖(A : R) * S ^ ν‖ := norm_mul_le _ _
    _ ≤ (C / ‖(A : R)‖) * (η * ‖(A : R)‖) :=
      mul_le_mul happrox hsmooth (norm_nonneg _) (div_nonneg hC (norm_nonneg _))
    _ = C * η * (‖(A : R)‖ / ‖(A : R)‖) := by ring
    _ ≤ C * η := mul_le_of_le_one_right (mul_nonneg hC hη) (div_self_le_one _)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped Polynomial in
/-- The polynomial factorization used to bound the Richardson smoothing factor. -/
private theorem richardson_polynomial_factorization (n : ℕ) :
    (1 - (Polynomial.X : ℝ[X])) * (∑ i ∈ Finset.range n,
      Polynomial.C ((i : ℝ) + 1) * Polynomial.X ^ i) * (1 - Polynomial.X) =
      1 - Polynomial.C ((n : ℝ) + 1) * Polynomial.X ^ n +
        Polynomial.C (n : ℝ) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih]
    simp only [Nat.cast_succ, map_add, map_one, pow_succ]
    ring

/-- Every natural power of a positive Hilbert-space operator is positive. -/
theorem isPositive_pow [CompleteSpace H] (A : H →L[ℝ] H) (hA : A.IsPositive) (n : ℕ) :
    (A ^ n).IsPositive := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero] using ContinuousLinearMap.isPositive_one (𝕜 := ℝ) (E := H)
  | one => simpa only [pow_one] using hA
  | more n ih _ =>
    have h := ih.adjoint_conj A
    rw [← ContinuousLinearMap.star_eq_adjoint, hA.isSelfAdjoint.star_eq] at h
    change (A * (A ^ n * A)).IsPositive at h
    rwa [← pow_succ, ← pow_succ'] at h

/-- The Richardson smoothing bound follows from the positive square factor of its polynomial. -/
private theorem isPositive_richardson_difference [CompleteSpace H]
    (S : H →L[ℝ] H) (hS : S.IsPositive) (n : ℕ) :
    (((n : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ (n + 1)) • (1 : H →L[ℝ] H) -
      S ^ n * (1 - S)).IsPositive := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero, CharP.cast_eq_zero, zero_add, Nat.cast_one, pow_zero, pow_one,
      div_one, one_smul, one_mul, sub_sub_cancel] using hS
  let ρ : ℝ := (n : ℝ) / (n + 1)
  let c : ℝ := ρ ^ n / (n + 1)
  let Y := ρ⁻¹ • S
  have hρ : 0 < ρ := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by positivity)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hY : Y.IsPositive := hS.smul_of_nonneg (inv_nonneg.mpr hρ.le)
  let T (k : ℕ) := ∑ i ∈ Finset.range k, ((i : ℝ) + 1) • Y ^ i
  have hT (k : ℕ) : (T k).IsPositive := by
    induction k with
    | zero => simpa only [T, Finset.range_zero, Finset.sum_empty] using
        ContinuousLinearMap.isPositive_zero (𝕜 := ℝ) (E := H)
    | succ k hk =>
      dsimp only [T]
      rw [Finset.sum_range_succ]
      exact hk.add ((isPositive_pow Y hY k).smul_of_nonneg (by positivity))
  have hsym : star ((1 : H →L[ℝ] H) - Y) = 1 - Y := by
    rw [star_sub, star_one, hY.isSelfAdjoint.star_eq]
  have hf := congrArg (Polynomial.aeval Y) (richardson_polynomial_factorization n)
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_sum, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hf
  have hpos := ((hT n).adjoint_conj (1 - Y)).smul_of_nonneg hc
  rw [← ContinuousLinearMap.star_eq_adjoint, hsym] at hpos
  change (c • ((1 - Y) * T n * (1 - Y))).IsPositive at hpos
  have hf' : (1 - Y) * T n * (1 - Y) =
      1 - ((n : ℝ) + 1) • Y ^ n + (n : ℝ) • Y ^ (n + 1) := by
    simpa only [T, add_smul, one_smul, add_mul, smul_mul_assoc, one_mul] using hf
  rw [hf'] at hpos
  have hSe : S = ρ • Y := by rw [show Y = ρ⁻¹ • S from rfl, smul_smul,
    mul_inv_cancel₀ hρ.ne', one_smul]
  have hc_eq : (n : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ (n + 1) = c := by
    dsimp only [c, ρ]
    rw [Nat.cast_add, Nat.cast_one, div_pow, div_div, pow_succ]
  have hc₁ : c * ((n : ℝ) + 1) = ρ ^ n :=
    div_mul_cancel₀ _ (by positivity)
  have hc₂ : c * (n : ℝ) = ρ ^ (n + 1) := by
    dsimp only [c, ρ]
    rw [pow_succ]
    ring
  have hSn (k : ℕ) : S ^ k = ρ ^ k • Y ^ k :=
    (congrArg (· ^ k) hSe).trans (smul_pow ρ Y k)
  rw [hc_eq, mul_sub, mul_one, ← pow_succ, hSn n, hSn (n + 1)]
  rw [smul_add, smul_sub, smul_smul, smul_smul, hc₁, hc₂] at hpos
  convert hpos using 1
  abel

/-- **Gap 20.3.** Symmetric smoothing bounds the two-grid energy norm by the
Richardson smoothing constant. The Hilbert norm here is the energy norm. The contraction
hypothesis is the usual smoother assumption and the polynomial estimate only uses positivity. -/
theorem norm_symmetricTwoGrid_le [CompleteSpace H]
    (S : H →L[ℝ] H) (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (hS : S.IsPositive) (_hS₁ : ‖S‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ v, ‖v - V.starProjection v‖ ^ 2 ≤ C * inner ℝ ((1 - S) v) v)
    (m : ℕ) :
    ‖S ^ m * (1 - V.starProjection) * S ^ m‖ ≤
      C * ((2 * m : ℕ) : ℝ) ^ (2 * m) / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) := by
  let c := ((2 * m : ℕ) : ℝ) ^ (2 * m) / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1)
  let Q := Vᗮ.starProjection * S ^ m
  have hQstar : star Q * Q = S ^ m * (1 - V.starProjection) * S ^ m := by
    have hP : IsSelfAdjoint Vᗮ.starProjection :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr Vᗮ.starProjection_isSymmetric
    have hidem : Vᗮ.starProjection * Vᗮ.starProjection = Vᗮ.starProjection :=
      Vᗮ.isIdempotentElem_starProjection
    dsimp only [Q]
    rw [star_mul, star_pow, hS.isSelfAdjoint.star_eq, hP.star_eq,
      mul_assoc (S ^ m), ← mul_assoc Vᗮ.starProjection, hidem,
      Submodule.starProjection_orthogonal']
    exact (mul_assoc ..).symm
  have hU (v : H) :
      inner ℝ ((1 - S) ((S ^ m) v)) ((S ^ m) v) ≤ c * ‖v‖ ^ 2 := by
    have h := (isPositive_richardson_difference S hS (2 * m)).inner_nonneg_left v
    have hM : S ^ m * (1 - S) * S ^ m = S ^ (2 * m) * (1 - S) := by
      have hcomm : Commute S (1 - S) := (Commute.one_right S).sub_right (Commute.refl S)
      rw [two_mul, mul_assoc, ← (hcomm.pow_left m).eq, ← mul_assoc, ← pow_add]
    have hE : inner ℝ ((S ^ (2 * m) * (1 - S)) v) v =
        inner ℝ ((1 - S) ((S ^ m) v)) ((S ^ m) v) := by
      rw [← hM, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (hS.isSelfAdjoint.pow m).star_eq]
    change 0 ≤ inner ℝ ((c • (1 : H →L[ℝ] H) - S ^ (2 * m) * (1 - S)) v) v at h
    rw [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hE] at h
    exact sub_nonneg.mp h
  have hbound (v : H) : ‖Q v‖ ^ 2 ≤ (C * c) * ‖v‖ ^ 2 := by
    have h := happrox ((S ^ m) v)
    dsimp only [Q]
    rw [mul_apply_eq_comp, Submodule.starProjection_orthogonal',
      sub_apply, one_apply_eq_self]
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hU v) hC)
  have hc : 0 ≤ C * c := mul_nonneg hC (by dsimp only [c]; positivity)
  have hn : ‖Q‖ ≤ Real.sqrt (C * c) := Q.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hc]
    exact hbound v
  rw [← hQstar]
  calc
    ‖star Q * Q‖ = ‖Q‖ ^ 2 := by
      rw [pow_two]
      exact Q.norm_adjoint_comp_self
    _ ≤ (Real.sqrt (C * c)) ^ 2 := by gcongr
    _ = C * c := Real.sq_sqrt hc
    _ = _ := by dsimp only [c]; ring

/-- The consecutive exact subspace corrections `(1 - P_{n-1}) ⋯ (1 - P_0)`, in increasing
index order. -/
def projectionSweep {n : ℕ} (P : Fin n → H →L[ℝ] H) : H →L[ℝ] H :=
  (List.finRange n).foldl (fun E i ↦ (1 - P i) * E) 1

/-- The defining formula of `NASC.projectionSweep`. -/
theorem projectionSweep_def {n : ℕ} (P : Fin n → H →L[ℝ] H) :
    projectionSweep P = (List.finRange n).foldl (fun E i ↦ (1 - P i) * E) 1 :=
  (rfl)

/-- The partial product `(1 - P_{k - 1}) ⋯ (1 - P_0)`, with value `1` at `k = 0`. -/
@[expose]
def projectionSweepPrefix {n : ℕ} (P : Fin n → H →L[ℝ] H) (k : Fin (n + 1)) :
    H →L[ℝ] H :=
  Fin.foldl k.val (fun E i ↦ (1 - P ⟨i.val, Nat.lt_of_lt_of_le i.isLt
    (Nat.le_of_lt_succ k.isLt)⟩) * E) 1

/-- The defining formula of `NASC.projectionSweepPrefix`. -/
theorem projectionSweepPrefix_def {n : ℕ} (P : Fin n → H →L[ℝ] H) (k : Fin (n + 1)) :
    projectionSweepPrefix P k =
      Fin.foldl k.val (fun E i ↦ (1 - P ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (Nat.le_of_lt_succ k.isLt)⟩) * E) 1 :=
  rfl

@[simp]
theorem projectionSweepPrefix_zero {n : ℕ} (P : Fin n → H →L[ℝ] H) :
    projectionSweepPrefix P 0 = 1 := by
  simp [projectionSweepPrefix, Fin.foldl_zero]

/-- Each new correction is appended on the left of the partial product. -/
theorem projectionSweepPrefix_succ {n : ℕ} (P : Fin n → H →L[ℝ] H) (i : Fin n) :
    projectionSweepPrefix P i.succ =
      (1 - P i) * projectionSweepPrefix P i.castSucc := by
  rw [projectionSweepPrefix_def, projectionSweepPrefix_def]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Fin.foldl_succ_last]
  refine congrArg₂ HMul.hMul ?_ rfl
  refine congrArg (fun Q : H →L[ℝ] H ↦ 1 - Q) (congrArg P ?_)
  exact Fin.ext (Fin.val_last i.val)

/-- The full sweep is the partial product through every subspace. -/
theorem projectionSweep_eq_projectionSweepPrefix {n : ℕ} (P : Fin n → H →L[ℝ] H) :
    projectionSweep P = projectionSweepPrefix P (Fin.last n) := by
  rw [projectionSweep_def, projectionSweepPrefix_def, ← Fin.foldl_eq_finRange_foldl]
  simp only [Fin.val_last]

/-- Subspace index of a summand in a partial sweep of length `k`. -/
def sweepSpace {n : ℕ} (k : Fin (n + 1)) (j : Fin k.val) : Fin n :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩

/-- Partial-product index of a summand in a partial sweep of length `k`. -/
def sweepCut {n : ℕ} (k : Fin (n + 1)) (j : Fin k.val) : Fin (n + 1) :=
  ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩

@[simp]
theorem sweepSpace_castSucc {n : ℕ} (i : Fin n) (j : Fin i.val) :
    sweepSpace i.succ j.castSucc = sweepSpace i.castSucc j :=
  Fin.ext rfl

@[simp]
theorem sweepCut_castSucc {n : ℕ} (i : Fin n) (j : Fin i.val) :
    sweepCut i.succ j.castSucc = sweepCut i.castSucc j :=
  Fin.ext rfl

@[simp]
theorem sweepSpace_succ_last {n : ℕ} (i : Fin n) :
    sweepSpace i.succ (Fin.last i.val) = i :=
  Fin.ext rfl

@[simp]
theorem sweepCut_succ_last {n : ℕ} (i : Fin n) :
    sweepCut i.succ (Fin.last i.val) = i.castSucc :=
  Fin.ext rfl

@[simp]
theorem sweepSpace_last {n : ℕ} (j : Fin n) : sweepSpace (Fin.last n) j = j :=
  Fin.ext rfl

@[simp]
theorem sweepCut_last {n : ℕ} (j : Fin n) : sweepCut (Fin.last n) j = j.castSucc :=
  Fin.ext rfl

/-- Pythagoras at each correction: the partial sweep and the projections along the way
rebuild the squared norm. -/
theorem norm_sq_add_sum_projectionSweepPrefix {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (k : Fin (n + 1)) (v : H) :
    ‖projectionSweepPrefix (fun i ↦ (V i).starProjection) k v‖ ^ 2 +
      ∑ j : Fin k.val, ‖(V (sweepSpace k j)).starProjection
        (projectionSweepPrefix (fun i ↦ (V i).starProjection) (sweepCut k j) v)‖ ^ 2 =
      ‖v‖ ^ 2 := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    simp [projectionSweepPrefix_zero, one_apply_eq_self]
  | succ m ih =>
    have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
    have hm0 : m < n := Nat.lt_of_succ_lt_succ hm
    have ih := ih hm'
    let Q := fun t ↦ (V t).starProjection
    let i : Fin n := ⟨m, hm0⟩
    have hspace (j : Fin m) :
        sweepSpace ⟨m + 1, hm⟩ j.castSucc = sweepSpace ⟨m, hm'⟩ j :=
      Fin.ext rfl
    have hcut (j : Fin m) : sweepCut ⟨m + 1, hm⟩ j.castSucc = sweepCut ⟨m, hm'⟩ j :=
      Fin.ext rfl
    have hlastS : sweepSpace ⟨m + 1, hm⟩ (Fin.last m) = i := Fin.ext rfl
    have hlastC : sweepCut ⟨m + 1, hm⟩ (Fin.last m) = i.castSucc := Fin.ext rfl
    have hlen : projectionSweepPrefix Q ⟨m + 1, hm⟩ = projectionSweepPrefix Q i.succ :=
      congrArg _ (Fin.ext rfl)
    have hprev : projectionSweepPrefix Q ⟨m, hm'⟩ = projectionSweepPrefix Q i.castSucc :=
      congrArg _ (Fin.ext rfl)
    rw [hprev] at ih
    rw [Fin.sum_univ_castSucc, hlen, projectionSweepPrefix_succ]
    simp only [hspace, hcut, hlastS, hlastC, mul_apply_eq_comp]
    have hpy : ‖projectionSweepPrefix Q i.castSucc v‖ ^ 2 =
        ‖Q i (projectionSweepPrefix Q i.castSucc v)‖ ^ 2 +
          ‖(1 - Q i) (projectionSweepPrefix Q i.castSucc v)‖ ^ 2 := by
      simpa [Q, Submodule.starProjection_orthogonal'] using
        Submodule.norm_sq_eq_add_norm_sq_starProjection
          (projectionSweepPrefix Q i.castSucc v) (V i)
    linarith

/-- The squared norm lost by the full sweep is the sum of the successive projection energies. -/
theorem norm_sq_sub_projectionSweep_eq_sum_prefix {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection] (v : H) :
    let P := fun i ↦ (V i).starProjection
    ‖v‖ ^ 2 - ‖projectionSweep P v‖ ^ 2 =
      ∑ i, ‖P i (projectionSweepPrefix P i.castSucc v)‖ ^ 2 := by
  dsimp only
  have h := norm_sq_add_sum_projectionSweepPrefix V (Fin.last n) v
  rw [← projectionSweep_eq_projectionSweepPrefix] at h
  simp only [Fin.val_last, sweepSpace_last, sweepCut_last] at h
  linarith

/-- Sum of the components whose indices are at least `k`. -/
@[expose]
def decompositionTail {n : ℕ} (w : Fin n → H) (k : ℕ) : H :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), w j

omit [InnerProductSpace ℝ H] in
theorem decompositionTail_def {n : ℕ} (w : Fin n → H) (k : ℕ) :
    decompositionTail w k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), w j :=
  rfl

omit [InnerProductSpace ℝ H] in
theorem decompositionTail_zero {n : ℕ} (w : Fin n → H) :
    decompositionTail w 0 = ∑ i, w i := by
  simp [decompositionTail, Finset.filter_true_of_mem]

omit [InnerProductSpace ℝ H] in
theorem decompositionTail_of_ge {n : ℕ} (w : Fin n → H) {k : ℕ} (hk : n ≤ k) :
    decompositionTail w k = 0 := by
  rw [decompositionTail, Finset.sum_filter]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : ¬ k ≤ j.val := Nat.not_le.mpr (lt_of_lt_of_le j.isLt hk)
  simp [hj]

omit [InnerProductSpace ℝ H] in
/-- A tail splits off its first component. -/
theorem decompositionTail_add {n : ℕ} (w : Fin n → H) (i : Fin n) :
    decompositionTail w i.val = w i + decompositionTail w (i.val + 1) := by
  rw [decompositionTail, decompositionTail]
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ i.val + 1 ≤ j.val) := by
    intro hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Nat.not_succ_le_self i.val hi
  have hsplit : Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ i.val + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hij
      rcases Nat.eq_or_lt_of_le hij with h | h
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr (Nat.succ_le_of_lt h)
    · intro h
      rcases h with h | h
      · simp [h]
      · exact Nat.le_trans (Nat.le_succ i.val) h
  rw [hsplit, Finset.sum_insert hnot]

omit [InnerProductSpace ℝ H] in
/-- Shifting the tail index matches the tail of the shifted family. -/
theorem decompositionTail_succ {n : ℕ} (w : Fin (n + 1) → H) (k : ℕ) :
    decompositionTail w (k + 1) = decompositionTail (fun i : Fin n ↦ w i.succ) k := by
  simp only [decompositionTail, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.succ_le_succ_iff]
  have h0 : ¬ k + 1 ≤ 0 := Nat.not_succ_le_zero k
  simp [h0]

omit [InnerProductSpace ℝ H] in
/-- The strict tail in the Xu--Zikatanov sum is the tail starting one index later. -/
theorem decompositionTail_filter_lt {n : ℕ} (w : Fin n → H) (i : Fin n) :
    decompositionTail w (i.val + 1) = ∑ j ∈ Finset.univ.filter (i < ·), w j := by
  rw [decompositionTail]
  congr 1

/-- Orthogonal projection of a subspace vector plus a remainder drops the cross term. -/
theorem norm_sq_starProjection_add_sub {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (u s' : H) (hu : u ∈ V) :
    ‖V.starProjection (u + s')‖ ^ 2 - ‖V.starProjection s'‖ ^ 2 =
      ‖u + s'‖ ^ 2 - ‖s'‖ ^ 2 := by
  have huP : V.starProjection u = u := (Submodule.starProjection_eq_self_iff).mpr hu
  have hPs : V.starProjection (u + s') = u + V.starProjection s' := by
    rw [map_add, huP]
  have hinner : inner ℝ u s' = inner ℝ u (V.starProjection s') := by
    have hzero := Submodule.starProjection_inner_eq_zero s' u hu
    rw [inner_sub_left, sub_eq_zero] at hzero
    rw [real_inner_comm s' u, real_inner_comm (V.starProjection s') u, hzero]
  rw [hPs, norm_add_sq_real, norm_add_sq_real, hinner]
  ring

private theorem sum_fin_sub_telescope {n : ℕ} (a : ℕ → ℝ) :
    ∑ i : Fin n, (a i.val - a (i.val + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- For every decomposition, the strict tail energy and the squared norm add up to the
cumulative projection energy. -/
theorem sum_tail_norm_sq_eq_sub {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection] (w : ∀ i, V i) :
    ∑ i, ‖(V i).starProjection
        (decompositionTail (fun j ↦ (w j).val) (i.val + 1))‖ ^ 2 =
      ∑ i, ‖(V i).starProjection
          (decompositionTail (fun j ↦ (w j).val) i.val)‖ ^ 2 -
        ‖∑ i, (w i).val‖ ^ 2 := by
  let wv := fun j ↦ (w j).val
  have hstep (i : Fin n) :
      ‖(V i).starProjection (decompositionTail wv i.val)‖ ^ 2 -
        ‖(V i).starProjection (decompositionTail wv (i.val + 1))‖ ^ 2 =
        ‖decompositionTail wv i.val‖ ^ 2 -
          ‖decompositionTail wv (i.val + 1)‖ ^ 2 := by
    rw [decompositionTail_add wv i]
    exact norm_sq_starProjection_add_sub (w i).val (decompositionTail wv (i.val + 1))
      (w i).property
  have htel : ∑ i : Fin n, (‖decompositionTail wv i.val‖ ^ 2 -
      ‖decompositionTail wv (i.val + 1)‖ ^ 2) = ‖∑ i, (w i).val‖ ^ 2 := by
    rw [sum_fin_sub_telescope (fun k ↦ ‖decompositionTail wv k‖ ^ 2),
      decompositionTail_zero, decompositionTail_of_ge wv le_rfl]
    simp [wv]
  have hsum : ∑ i, (‖(V i).starProjection (decompositionTail wv i.val)‖ ^ 2 -
      ‖(V i).starProjection (decompositionTail wv (i.val + 1))‖ ^ 2) =
      ‖∑ i, (w i).val‖ ^ 2 := by
    simp_rw [hstep, htel]
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- A longer partial product is the tail product applied after the first correction. -/
theorem projectionSweepPrefix_succ_mul {n : ℕ} (P : Fin (n + 1) → H →L[ℝ] H)
    (k : Fin (n + 1)) :
    projectionSweepPrefix P k.succ =
      projectionSweepPrefix (fun i : Fin n ↦ P i.succ) k * (1 - P 0) := by
  induction k using Fin.induction with
  | zero =>
    rw [projectionSweepPrefix_succ P (0 : Fin (n + 1))]
    rw [Fin.castSucc_zero, projectionSweepPrefix_zero, mul_one]
    rw [projectionSweepPrefix_zero, one_mul]
  | succ k ih =>
    rw [projectionSweepPrefix_succ P k.succ, Fin.castSucc_succ k, ih]
    rw [projectionSweepPrefix_succ (fun i : Fin n ↦ P i.succ) k]
    exact (mul_assoc _ _ _).symm

/-- Adjoint of a partial product past the first correction, for orthogonal projections. -/
theorem star_projectionSweepPrefix_succ_mul [CompleteSpace H] {n : ℕ}
    (V : Fin (n + 1) → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (k : Fin (n + 1)) :
    star (projectionSweepPrefix (fun i ↦ (V i).starProjection) k.succ) =
      (1 - (V 0).starProjection) * star (projectionSweepPrefix
        (fun i : Fin n ↦ (V i.succ).starProjection) k) := by
  rw [projectionSweepPrefix_succ_mul (fun i ↦ (V i).starProjection) k, star_mul]
  have hself : IsSelfAdjoint (1 - (V 0).starProjection) :=
    (IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection (V 0))
  rw [hself.star_eq]

/-- The adjoint partial-product sum splits off the first subspace. -/
theorem sum_star_projectionSweepPrefix_succ [CompleteSpace H] {n : ℕ}
    (V : Fin (n + 1) → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (f : Fin (n + 1) → H) :
    ∑ i, (star (projectionSweepPrefix (fun j ↦ (V j).starProjection) i.castSucc)) (f i) =
      f 0 + (1 - (V 0).starProjection) (∑ i : Fin n, (star (projectionSweepPrefix
        (fun j ↦ (V j.succ).starProjection) i.castSucc)) (f i.succ)) := by
  let P := fun j ↦ (V j).starProjection
  rw [Fin.sum_univ_succ]
  have h0 :
      (star (projectionSweepPrefix P (0 : Fin (n + 1)).castSucc)) (f 0) = f 0 := by
    rw [Fin.castSucc_zero, projectionSweepPrefix_zero, star_one, one_apply_eq_self]
  rw [h0]
  refine congrArg (f 0 + ·) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.castSucc_succ i, star_projectionSweepPrefix_succ_mul V i.castSucc]
  rfl

/-- Projecting successive tails and applying the adjoint partial products recovers the sum. -/
theorem sum_star_prefix_decompositionTail [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) (hV : ∀ i, (V i).HasOrthogonalProjection)
    (w : ∀ i, V i) :
    ∑ i, (star (projectionSweepPrefix (fun j ↦ (V j).starProjection) i.castSucc))
        ((V i).starProjection (decompositionTail (fun j ↦ (w j).val) i.val)) =
      ∑ i, (w i).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    let _ : ∀ i, (V i).HasOrthogonalProjection := hV
    let P := fun i ↦ (V i).starProjection
    let V' := fun i : Fin n ↦ V i.succ
    let w' := fun i : Fin n ↦ w i.succ
    have hV' : ∀ i, (V' i).HasOrthogonalProjection := fun i ↦ hV i.succ
    have ih' := ih V' hV' w'
    let y := fun i ↦
      (V i).starProjection (decompositionTail (fun j ↦ (w j).val) i.val)
    have hy (i : Fin n) : y i.succ =
        (V' i).starProjection (decompositionTail (fun j ↦ (w' j).val) i.val) := by
      dsimp only [y, V', w']
      rw [show (i.succ).val = i.val + 1 from Fin.val_succ i, decompositionTail_succ]
    rw [sum_star_projectionSweepPrefix_succ V y]
    have hsum : (∑ i : Fin n, (star (projectionSweepPrefix
        (fun j ↦ (V j.succ).starProjection) i.castSucc)) (y i.succ)) =
        ∑ i, (w' i).val := by
      dsimp only [V'] at ih' ⊢
      simp_rw [hy]
      exact ih'
    rw [hsum, Fin.sum_univ_succ]
    have hy0 : y 0 = (V 0).starProjection (∑ i, (w i).val) := by
      dsimp only [y]
      rw [Fin.val_zero, decompositionTail_zero]
    rw [hy0, Fin.sum_univ_succ, map_add,
      (Submodule.starProjection_eq_self_iff).mpr (w 0).property, sub_apply,
      one_apply_eq_self]
    dsimp only [w']
    abel

/-- Every adjoint partial-product combination comes from a subspace decomposition. -/
theorem exists_decomposition_of_sum_star_prefix [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) (hV : ∀ i, (V i).HasOrthogonalProjection)
    (z : ∀ i, V i) :
    ∃ w : ∀ i, V i, ∑ i, (w i).val =
        ∑ i, (star (projectionSweepPrefix (fun j ↦ (V j).starProjection) i.castSucc))
          (z i).val ∧
      ∀ i, (V i).starProjection (decompositionTail (fun j ↦ (w j).val) i.val) =
        (z i).val := by
  induction n with
  | zero =>
    refine ⟨fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    simp
  | succ n ih =>
    let _ : ∀ i, (V i).HasOrthogonalProjection := hV
    let P := fun i ↦ (V i).starProjection
    let V' := fun i : Fin n ↦ V i.succ
    let z' := fun i : Fin n ↦ z i.succ
    have hV' : ∀ i, (V' i).HasOrthogonalProjection := fun i ↦ hV i.succ
    obtain ⟨w', hwsum, hwproj⟩ := ih V' hV' z'
    let v' : H := ∑ i, (w' i).val
    let u : H := (z 0).val - P 0 v'
    have hu : u ∈ V 0 :=
      Submodule.sub_mem _ (z 0).property ((V 0).starProjection_apply_mem v')
    let w : ∀ i, V i := Fin.cases ⟨u, hu⟩ w'
    refine ⟨w, ?_, ?_⟩
    · rw [sum_star_projectionSweepPrefix_succ V (fun i ↦ (z i).val), Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, sub_apply, one_apply_eq_self]
      dsimp only [u, v', P, V', z']
      rw [hwsum]
      abel
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [Fin.val_zero, decompositionTail_zero, Fin.sum_univ_succ]
        simp only [w, Fin.cases_zero, Fin.cases_succ, map_add,
          (Submodule.starProjection_eq_self_iff).mpr hu]
        dsimp only [u, v', P]
        abel
      · intro j
        rw [show (j.succ).val = j.val + 1 from Fin.val_succ j, decompositionTail_succ]
        have hs : (fun t : Fin n ↦ (w t.succ).val) = fun t ↦ (w' t).val := by
          funext t
          simp [w, Fin.cases_succ]
        rw [hs]
        simpa [w, Fin.cases_succ, V', z'] using hwproj j

/-- The quadratic form of `1 - E⋆ E` is the squared norm lost by `E`. -/
theorem inner_one_sub_star_mul_self [CompleteSpace H] (E : H →L[ℝ] H) (v : H) :
    inner ℝ ((1 - star E * E) v) v = ‖v‖ ^ 2 - ‖E v‖ ^ 2 := by
  simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_sub_left,
    ContinuousLinearMap.star_eq_adjoint, E.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- An orthogonal projection contributes only its own squared norm to the quadratic form. -/
theorem inner_starProjection_self_eq_norm_sq {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (y : H) : inner ℝ (V.starProjection y) y = ‖V.starProjection y‖ ^ 2 := by
  have h := V.starProjection_inner_eq_zero y (V.starProjection y)
    (V.starProjection_apply_mem y)
  rw [inner_sub_left, sub_eq_zero] at h
  rw [real_inner_comm y (V.starProjection y), h, real_inner_self_eq_norm_sq]

/-- The sweep defect equals the sum of the successive projected corrections. -/
theorem one_sub_star_mul_projectionSweep_eq [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection] :
    let P := fun i ↦ (V i).starProjection
    1 - star (projectionSweep P) * projectionSweep P =
      ∑ i, star (projectionSweepPrefix P i.castSucc) * P i *
        projectionSweepPrefix P i.castSucc := by
  dsimp only
  let P := fun i ↦ (V i).starProjection
  let E := projectionSweep P
  let S := 1 - star E * E
  let T := ∑ i, star (projectionSweepPrefix P i.castSucc) * P i *
    projectionSweepPrefix P i.castSucc
  have hquad (v : H) : inner ℝ (S v) v = inner ℝ (T v) v := by
    rw [inner_one_sub_star_mul_self]
    have hT : inner ℝ (T v) v =
        ∑ i, ‖P i (projectionSweepPrefix P i.castSucc v)‖ ^ 2 := by
      simp only [T, sum_apply, mul_apply_eq_comp, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.star_eq_adjoint,
        (projectionSweepPrefix P i.castSucc).adjoint_inner_left,
        inner_starProjection_self_eq_norm_sq]
    rw [hT]
    have h := norm_sq_sub_projectionSweep_eq_sum_prefix V v
    dsimp only at h
    linarith
  have hsym : ((S - T : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
    intro x y
    rw [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      inner_sub_left, inner_sub_right]
    have hS : inner ℝ (S x) y = inner ℝ x (S y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        ((IsSelfAdjoint.one _).sub (IsSelfAdjoint.star_mul_self E)) x y
    have hT : inner ℝ (T x) y = inner ℝ x (T y) := by
      simp only [T, sum_apply, mul_apply_eq_comp]
      rw [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [ContinuousLinearMap.star_eq_adjoint]
      let A := projectionSweepPrefix P i.castSucc
      have h1 := A.adjoint_inner_left y ((P i) (A x))
      have h2 := (V i).starProjection_isSymmetric (A x) (A y)
      have h3 := (real_inner_comm (A x) ((P i) (A y))).symm
      have h4 := (A.adjoint_inner_left x ((P i) (A y))).symm
      have h5 := (real_inner_comm (A.adjoint ((P i) (A y))) x).symm
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    simp only [ContinuousLinearMap.coe_coe]
    rw [hS, hT]
  have hzero : ((S - T : H →L[ℝ] H) : H →ₗ[ℝ] H) = 0 :=
    hsym.inner_map_self_eq_zero.mp fun v ↦ by
      rw [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, inner_sub_left, sub_eq_zero]
      exact hquad v
  ext v
  have hv := congr_arg (fun f : H →ₗ[ℝ] H ↦ f v) hzero
  rw [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, LinearMap.zero_apply,
    sub_eq_zero] at hv
  exact hv

/-- A vector fixed by every projection in a spanning family, along the whole sweep, is zero. -/
theorem eq_zero_of_sum_prefix_projection_eq_zero {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (hspan : ∀ v : H, ∃ w : ∀ i, V i, v = ∑ i, (w i).val) {v : H}
    (hv : ∑ i, ‖(V i).starProjection (projectionSweepPrefix
      (fun j ↦ (V j).starProjection) i.castSucc v)‖ ^ 2 = 0) : v = 0 := by
  let P := fun i ↦ (V i).starProjection
  have h0 (i : Fin n) : P i (projectionSweepPrefix P i.castSucc v) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hv i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hprefix (k : Fin (n + 1)) : projectionSweepPrefix P k v = v := by
    induction k using Fin.induction with
    | zero => simp [projectionSweepPrefix_zero, one_apply_eq_self]
    | succ i ih =>
      have hPi : P i v = 0 := by
        rw [← ih]
        exact h0 i
      rw [projectionSweepPrefix_succ, mul_apply_eq_comp, ih, sub_apply, one_apply_eq_self,
        hPi, sub_zero]
  obtain ⟨w, hw⟩ := hspan v
  have hinner : inner ℝ v v = 0 := by
    nth_rw 2 [hw]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero := (V i).starProjection_inner_eq_zero v (w i).val (w i).property
    rw [inner_sub_left, sub_eq_zero] at hzero
    rw [hzero, ← hprefix i.castSucc, h0 i, inner_zero_left]
  exact inner_self_eq_zero.mp hinner

/-- The sweep defect is injective when the subspaces span. -/
theorem injective_sweepDefect [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (hspan : ∀ v : H, ∃ w : ∀ i, V i, v = ∑ i, (w i).val) :
    Function.Injective (1 - star (projectionSweep (fun i ↦ (V i).starProjection)) *
      projectionSweep (fun i ↦ (V i).starProjection) : H →L[ℝ] H) := by
  let P := fun i ↦ (V i).starProjection
  let S := 1 - star (projectionSweep P) * projectionSweep P
  intro a b hab
  have hsub : S (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hsum : ∑ i, ‖P i (projectionSweepPrefix P i.castSucc (a - b))‖ ^ 2 = 0 := by
    have hinner := inner_one_sub_star_mul_self (projectionSweep P) (a - b)
    have hnorm := norm_sq_sub_projectionSweep_eq_sum_prefix V (a - b)
    dsimp only at hnorm
    rw [hsub, inner_zero_left] at hinner
    linarith
  exact sub_eq_zero.mp (eq_zero_of_sum_prefix_projection_eq_zero V hspan hsum)

/-- Every subspace decomposition costs at least the sweep-defect energy of a preimage. -/
theorem inner_le_sum_cumulative [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection] (x : H)
    (w : ∀ i, V i)
    (hv : ∑ i, (w i).val = (1 - star (projectionSweep (fun i ↦ (V i).starProjection)) *
      projectionSweep (fun i ↦ (V i).starProjection)) x) :
    inner ℝ ((1 - star (projectionSweep (fun i ↦ (V i).starProjection)) *
        projectionSweep (fun i ↦ (V i).starProjection)) x) x ≤
      ∑ i, ‖(V i).starProjection
        (decompositionTail (fun j ↦ (w j).val) i.val)‖ ^ 2 := by
  let P := fun i ↦ (V i).starProjection
  let E := projectionSweep P
  let S := 1 - star E * E
  have hvS : ∑ i, (w i).val = S x := by simpa [S, E, P] using hv
  let y := fun i ↦ P i (decompositionTail (fun j ↦ (w j).val) i.val)
  let z := fun i ↦ P i (projectionSweepPrefix P i.castSucc x)
  have hy : ∑ i, (star (projectionSweepPrefix P i.castSucc)) (y i) = S x := by
    simpa [y, P] using (sum_star_prefix_decompositionTail V (fun i ↦ inferInstance) w).trans hvS
  have henergy : ∑ i, ‖z i‖ ^ 2 = inner ℝ (S x) x := by
    have hinner := inner_one_sub_star_mul_self E x
    have hnorm := norm_sq_sub_projectionSweep_eq_sum_prefix V x
    dsimp only at hnorm
    calc
      ∑ i, ‖z i‖ ^ 2 = ‖x‖ ^ 2 - ‖E x‖ ^ 2 := by simpa [z, P] using hnorm.symm
      _ = inner ℝ (S x) x := by simpa [S, E] using hinner.symm
  have hcross : ∑ i, inner ℝ (y i) (z i) = inner ℝ (S x) x := by
    have hterm (i : Fin n) : inner ℝ (y i) (z i) =
        inner ℝ (y i) (projectionSweepPrefix P i.castSucc x) := by
      have hyV : y i ∈ V i := (V i).starProjection_apply_mem _
      have hzero := (V i).starProjection_inner_eq_zero
        (projectionSweepPrefix P i.castSucc x) (y i) hyV
      rw [inner_sub_left, sub_eq_zero] at hzero
      rw [real_inner_comm (z i) (y i)]
      dsimp only [z]
      rw [← hzero, real_inner_comm]
    simp_rw [hterm]
    rw [← hy, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ((projectionSweepPrefix P i.castSucc).adjoint_inner_left x (y i)).symm
  have hnn : 0 ≤ ∑ i, ‖y i - z i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i, ‖y i - z i‖ ^ 2 =
      ∑ i, ‖y i‖ ^ 2 + ∑ i, ‖z i‖ ^ 2 - 2 * ∑ i, inner ℝ (y i) (z i) := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  linarith [hnn, hexpand, henergy, hcross]

/-- The strict tail energy of a decomposition is minimized by a sweep-defect preimage. -/
theorem isLeast_strictTailEnergy [CompleteSpace H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection] (v x : H)
    (hx : (1 - star (projectionSweep (fun i ↦ (V i).starProjection)) *
      projectionSweep (fun i ↦ (V i).starProjection)) x = v) :
    IsLeast {s : ℝ | ∃ w : ∀ i, V i, v = ∑ i, (w i).val ∧
      s = ∑ i, ‖(V i).starProjection
        (∑ j ∈ Finset.univ.filter (i < ·), (w j).val)‖ ^ 2}
      (inner ℝ v x - ‖v‖ ^ 2) := by
  let P := fun i ↦ (V i).starProjection
  let E := projectionSweep P
  let S := 1 - star E * E
  have hxS : S x = v := by simpa [S, E, P] using hx
  have hγ : inner ℝ (S x) x = inner ℝ v x := by rw [hxS]
  let z : ∀ i, V i := fun i ↦ ⟨P i (projectionSweepPrefix P i.castSucc x),
    (V i).starProjection_apply_mem _⟩
  have hz : ∑ i, (star (projectionSweepPrefix P i.castSucc)) (z i).val = v := by
    have hST := one_sub_star_mul_projectionSweep_eq V
    have happ := congrArg (fun A : H →L[ℝ] H ↦ A x) hST
    simpa [z, P, S, E, hxS, sum_apply, mul_apply_eq_comp] using happ.symm
  obtain ⟨w, hw, hproj⟩ := exists_decomposition_of_sum_star_prefix V (fun _ ↦ inferInstance) z
  rw [hz] at hw
  have hstrict (w' : ∀ i, V i) (hw' : ∑ i, (w' i).val = v) :
      ∑ i, ‖P i (∑ j ∈ Finset.univ.filter (i < ·), (w' j).val)‖ ^ 2 =
        ∑ i, ‖P i (decompositionTail (fun j ↦ (w' j).val) i.val)‖ ^ 2 - ‖v‖ ^ 2 := by
    have hs := sum_tail_norm_sq_eq_sub V w'
    simp_rw [decompositionTail_filter_lt] at hs
    simpa [P, hw'] using hs
  have hmem : inner ℝ v x - ‖v‖ ^ 2 =
      ∑ i, ‖P i (∑ j ∈ Finset.univ.filter (i < ·), (w j).val)‖ ^ 2 := by
    rw [hstrict w hw]
    have hcum : ∑ i, ‖P i (decompositionTail (fun j ↦ (w j).val) i.val)‖ ^ 2 =
        ∑ i, ‖(z i).val‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hproj]
    have henergy : ∑ i, ‖(z i).val‖ ^ 2 = inner ℝ v x := by
      have hinner := inner_one_sub_star_mul_self E x
      have hnorm := norm_sq_sub_projectionSweep_eq_sum_prefix V x
      dsimp only at hnorm
      calc
        ∑ i, ‖(z i).val‖ ^ 2 = ‖x‖ ^ 2 - ‖E x‖ ^ 2 := by
          simpa [z, P] using hnorm.symm
        _ = inner ℝ (S x) x := by simpa [S, E] using hinner.symm
        _ = inner ℝ v x := by rw [hxS]
    linarith
  refine ⟨⟨w, hw.symm, hmem⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  have hle := inner_le_sum_cumulative V x w' (hw'.symm.trans hxS.symm)
  have hs := hstrict w' hw'.symm
  linarith [hγ]

/-- Minimum Rayleigh quotient of the sweep defect, and the norm identity. -/
theorem norm_sq_projectionSweep_rayleigh [FiniteDimensional ℝ H] [Nontrivial H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (hspan : ∀ v : H, ∃ w : ∀ i, V i, v = ∑ i, (w i).val) :
    let P := fun i ↦ (V i).starProjection
    let E := projectionSweep P
    let S := 1 - star E * E
    let Seq := (LinearEquiv.ofInjectiveEndo S.toLinearMap
      (injective_sweepDefect V hspan)).toContinuousLinearEquiv
    let μ : ℝ := ⨅ x : { x : H // x ≠ 0 },
      RCLike.re (inner ℝ (S ↑x) ↑x) / ‖(x : H)‖ ^ 2
    ‖E‖ ^ 2 = 1 - μ ∧ 0 < μ ∧
      (∀ v, ‖v‖ = 1 → inner ℝ (Seq.symm v) v ≤ μ⁻¹) ∧
      ∃ v, ‖v‖ = 1 ∧ inner ℝ (Seq.symm v) v = μ⁻¹ := by
  let _ : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  dsimp only
  let P := fun i ↦ (V i).starProjection
  let E := projectionSweep P
  let S := 1 - star E * E
  have hinj := injective_sweepDefect V hspan
  let Seq := (LinearEquiv.ofInjectiveEndo S.toLinearMap hinj).toContinuousLinearEquiv
  have hSeq : (Seq : H →L[ℝ] H) = S := by
    ext v
    rfl
  let μ : ℝ := ⨅ x : { x : H // x ≠ 0 },
    RCLike.re (inner ℝ (S ↑x) ↑x) / ‖(x : H)‖ ^ 2
  have hSsa : IsSelfAdjoint S :=
    (IsSelfAdjoint.one _).sub (IsSelfAdjoint.star_mul_self E)
  have hSlin : (S : H →ₗ[ℝ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSsa
  have hμev : Module.End.HasEigenvalue (S : H →ₗ[ℝ] H) μ := by
    simpa [μ] using hSlin.hasEigenvalue_iInf_of_finiteDimensional
  have hnn (x : { x : H // x ≠ 0 }) :
      0 ≤ RCLike.re (inner ℝ (S ↑x) ↑x) / ‖(x : H)‖ ^ 2 := by
    have hform := inner_one_sub_star_mul_self E x.val
    have hnorm := norm_sq_sub_projectionSweep_eq_sum_prefix V x.val
    dsimp only at hnorm
    have hle : ‖E x.val‖ ^ 2 ≤ ‖x.val‖ ^ 2 := by
      have hsum : 0 ≤ ∑ i, ‖P i (projectionSweepPrefix P i.castSucc x.val)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rw [hform, RCLike.re_to_real]
    exact div_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have hμ0 : 0 ≤ μ := Real.iInf_nonneg hnn
  have hbd : BddBelow (Set.range fun x : { x : H // x ≠ 0 } ↦
      RCLike.re (inner ℝ (S ↑x) ↑x) / ‖(x : H)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hnn x⟩
  obtain ⟨x, hx⟩ := hμev.exists_hasEigenvector
  have hx0 : x ≠ 0 := hx.2
  have hxS : S x = μ • x := hx.apply_eq_smul
  have hμpos : 0 < μ := by
    have hμne : μ ≠ 0 := by
      intro hμ
      have hxzero : S x = 0 := by simp [hxS, hμ]
      have hsum : ∑ i, ‖P i (projectionSweepPrefix P i.castSucc x)‖ ^ 2 = 0 := by
        have hinner := inner_one_sub_star_mul_self E x
        have hnorm := norm_sq_sub_projectionSweep_eq_sum_prefix V x
        dsimp only at hnorm
        rw [hxzero, inner_zero_left] at hinner
        linarith
      exact hx0 (eq_zero_of_sum_prefix_projection_eq_zero V hspan hsum)
    exact lt_of_le_of_ne hμ0 hμne.symm
  obtain ⟨u0, hu0⟩ := exists_ne (0 : H)
  have hμle1 : μ ≤ 1 := by
    have hle : μ ≤ RCLike.re (inner ℝ (S u0) u0) / ‖u0‖ ^ 2 := ciInf_le hbd ⟨u0, hu0⟩
    have hform := inner_one_sub_star_mul_self E u0
    rw [hform, RCLike.re_to_real] at hle
    have hpos : 0 < ‖u0‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      exact hu0
    have hsub : ‖u0‖ ^ 2 - ‖E u0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
      have := sq_nonneg ‖E u0‖
      linarith
    exact hle.trans ((div_le_one₀ hpos).mpr hsub)
  let u := (‖x‖⁻¹ : ℝ) • x
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hSu : S u = μ • u := by
    dsimp only [u]
    rw [map_smul, hxS, smul_smul, smul_smul, mul_comm]
  let R := star E * E
  have hR : R = 1 - S := by
    dsimp only [R, S]
    rw [sub_sub_cancel]
  have hRu : R u = (1 - μ) • u := by
    rw [hR, sub_apply, one_apply_eq_self, hSu, sub_smul, one_smul]
  have hray : R.rayleighQuotient u = 1 - μ := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hRu, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, RCLike.re_to_real, one_pow,
      div_one, mul_one]
  have hRy (y : H) (hy : y ≠ 0) : |R.rayleighQuotient y| ≤ 1 - μ := by
    have hform := inner_one_sub_star_mul_self E y
    have hle : μ ≤ (‖y‖ ^ 2 - ‖E y‖ ^ 2) / ‖y‖ ^ 2 := by
      have hci := ciInf_le hbd ⟨y, hy⟩
      rw [hform, RCLike.re_to_real] at hci
      exact hci
    have hRform : inner ℝ (R y) y = ‖E y‖ ^ 2 := by
      simp only [R, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        E.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hquot : R.rayleighQuotient y = ‖E y‖ ^ 2 / ‖y‖ ^ 2 := by
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hRform, RCLike.re_to_real]
    rw [abs_of_nonneg (by rw [hquot]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)), hquot]
    have hdiv : ‖E y‖ ^ 2 / ‖y‖ ^ 2 = 1 - (‖y‖ ^ 2 - ‖E y‖ ^ 2) / ‖y‖ ^ 2 := by
      have hself : ‖y‖ ^ 2 / ‖y‖ ^ 2 = 1 :=
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
      rw [← div_sub_div_same, hself]
      ring
    rw [hdiv]
    linarith
  have hsup : ⨆ y, |R.rayleighQuotient y| = 1 - μ := by
    apply le_antisymm
    · refine ciSup_le fun y ↦ ?_
      by_cases hy : y = 0
      · simp [hy, ContinuousLinearMap.rayleighQuotient_apply_zero, sub_nonneg.mpr hμle1]
      · exact hRy y hy
    · have habs : |1 - μ| = 1 - μ := abs_of_nonneg (sub_nonneg.mpr hμle1)
      rw [← habs, ← hray]
      exact le_ciSup R.bddAbove_rayleighQuotient u
  have hEnorm : ‖E‖ ^ 2 = 1 - μ := by
    have hRnorm : ‖R‖ = 1 - μ := by
      rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient R
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (IsSelfAdjoint.star_mul_self E)), hsup]
    rw [← hRnorm, pow_two]
    dsimp only [R]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact E.norm_adjoint_comp_self.symm
  have hpre (v : H) : S (Seq.symm v) = v := by
    rw [← hSeq, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hle (v : H) (hv : ‖v‖ = 1) : inner ℝ (Seq.symm v) v ≤ μ⁻¹ := by
    let x := Seq.symm v
    have hxS : S x = v := hpre v
    have hx0 : x ≠ 0 := by
      intro hx
      have hv0 : v = 0 := by rw [← hxS, hx, map_zero]
      simp [hv0] at hv
    have hrayμ : μ ≤ inner ℝ (S x) x / ‖x‖ ^ 2 := by
      have hci := ciInf_le hbd ⟨x, hx0⟩
      have hform := inner_one_sub_star_mul_self E x
      rw [hform, RCLike.re_to_real, Subtype.coe_mk, ← hform] at hci
      dsimp only [μ]
      exact hci
    have hγ : inner ℝ (S x) x = inner ℝ x v := by
      rw [hxS, real_inner_comm]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hγle : inner ℝ x v ≤ ‖x‖ := by
      have h := real_inner_le_norm x v
      rw [hv, mul_one] at h
      exact h
    have hμx : μ * ‖x‖ ≤ 1 := by
      have hmul : μ * ‖x‖ ^ 2 ≤ inner ℝ (S x) x :=
        (le_div_iff₀ (sq_pos_of_pos hpos)).mp hrayμ
      have hlin : inner ℝ (S x) x ≤ ‖x‖ := by
        rw [hγ]
        exact hγle
      have hsq : μ * ‖x‖ ^ 2 ≤ ‖x‖ := hmul.trans hlin
      rw [pow_two, ← mul_assoc, mul_comm] at hsq
      exact (mul_le_iff_le_one_right hpos).mp hsq
    calc
      inner ℝ x v ≤ ‖x‖ := hγle
      _ ≤ μ⁻¹ := by
        simpa using (le_inv_mul_iff₀ hμpos).mpr hμx
  have hex : ∃ v, ‖v‖ = 1 ∧ inner ℝ (Seq.symm v) v = μ⁻¹ := by
    refine ⟨u, hu1, ?_⟩
    have hx : S (μ⁻¹ • u) = u := by
      rw [map_smul, hSu, smul_smul, inv_mul_cancel₀ hμpos.ne', one_smul]
    have hinv : Seq.symm u = μ⁻¹ • u := by
      apply hinj
      rw [hpre, hx]
    rw [hinv, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
  exact ⟨hEnorm, hμpos, hle, hex⟩

/-- **Gap 20.6.** Xu--Zikatanov identity for exact subspace correction, with
orthogonal projections taken in the energy inner product. -/
theorem norm_projectionSweep_sq_eq_xuZikatanov [FiniteDimensional ℝ H] {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    (hspan : ∀ v : H, ∃ w : ∀ i, V i, v = ∑ i, (w i).val) :
    let P := fun i ↦ (V i).starProjection
    let c := sSup {t : ℝ | ∃ v : H, ‖v‖ = 1 ∧
      t = sInf {s : ℝ | ∃ w : ∀ i, V i, v = (∑ i, (w i).val) ∧
        s = ∑ i, ‖P i (∑ j ∈ Finset.univ.filter (i < ·), (w j).val)‖ ^ 2}}
    ‖projectionSweep P‖ ^ 2 = 1 - (1 + c)⁻¹ := by
  dsimp only
  by_cases hsub : Subsingleton H
  · let P := fun i ↦ (V i).starProjection
    have hempty : {t : ℝ | ∃ v : H, ‖v‖ = 1 ∧
        t = sInf {s : ℝ | ∃ w : ∀ i, V i, v = ∑ i, (w i).val ∧
          s = ∑ i, ‖P i (∑ j ∈ Finset.univ.filter (i < ·), (w j).val)‖ ^ 2}} = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, -⟩
      have hv0 : v = 0 := @Subsingleton.elim _ hsub v 0
      simp [hv0] at hv
    have hnorm : ‖projectionSweep P‖ = 0 := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound (projectionSweep P) le_rfl fun v ↦ ?_
        have hv0 : v = 0 := @Subsingleton.elim _ hsub v 0
        simp [hv0]
      · exact norm_nonneg _
    rw [hempty, Real.sSup_empty, hnorm]
    norm_num
  · let _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    let _ : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
    let P := fun i ↦ (V i).starProjection
    let E := projectionSweep P
    let S := 1 - star E * E
    have hray := norm_sq_projectionSweep_rayleigh V hspan
    simp only at hray
    obtain ⟨hEnorm, hμpos, hle, hex⟩ := hray
    let Seq := (LinearEquiv.ofInjectiveEndo S.toLinearMap
      (injective_sweepDefect V hspan)).toContinuousLinearEquiv
    let μ : ℝ := ⨅ x : { x : H // x ≠ 0 },
      RCLike.re (inner ℝ (S ↑x) ↑x) / ‖(x : H)‖ ^ 2
    have hμ : ‖E‖ ^ 2 = 1 - μ := hEnorm
    have hgreat : IsGreatest {t : ℝ | ∃ v : H, ‖v‖ = 1 ∧
        t = sInf {s : ℝ | ∃ w : ∀ i, V i, v = ∑ i, (w i).val ∧
          s = ∑ i, ‖P i (∑ j ∈ Finset.univ.filter (i < ·), (w j).val)‖ ^ 2}}
        (μ⁻¹ - 1) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨v, hv, hγ⟩ := hex
        refine ⟨v, hv, ?_⟩
        have hx : S (Seq.symm v) = v := by
          have hSeq : (Seq : H →L[ℝ] H) = S := by
            ext y
            rfl
          rw [← hSeq, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        rw [(isLeast_strictTailEnergy V v (Seq.symm v) (by simpa [S, E, P] using hx)).csInf_eq,
          (real_inner_comm v (Seq.symm v)).symm, hγ, hv, one_pow]
      · rintro _ ⟨v, hv, rfl⟩
        have hx : S (Seq.symm v) = v := by
          have hSeq : (Seq : H →L[ℝ] H) = S := by
            ext y
            rfl
          rw [← hSeq, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        rw [(isLeast_strictTailEnergy V v (Seq.symm v) (by simpa [S, E, P] using hx)).csInf_eq,
          (real_inner_comm v (Seq.symm v)).symm, hv, one_pow]
        exact sub_le_sub_right (hle v hv) 1
    rw [hgreat.csSup_eq, hμ]
    have hsum : 1 + (μ⁻¹ - 1) = μ⁻¹ := by ring
    rw [hsum, inv_inv]

/-- The inverse quadratic energy minimized over a coarse space is the energy
of the inverse compression on its orthogonal complement. -/
theorem isLeast_inverse_energy_of_compression [CompleteSpace H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] [Vᗮ.HasOrthogonalProjection]
    (R : H ≃L[ℝ] H) (hsym : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y))
    (hpos : ∀ x : H, 0 ≤ inner ℝ (R x) x)
    (C : Vᗮ ≃L[ℝ] Vᗮ) (hC : ∀ x, C x = Vᗮ.orthogonalProjectionOnto (R x.val))
    (v : H) :
    IsLeast (range (fun w : V ↦ inner ℝ (R.symm (v - w.val)) (v - w.val)))
      (inner ℝ (C.symm (Vᗮ.orthogonalProjectionOnto v)) (Vᗮ.orthogonalProjectionOnto v)) := by
  let z := C.symm (Vᗮ.orthogonalProjectionOnto v)
  let y := R z.val
  have hyproj : Vᗮ.orthogonalProjectionOnto y = Vᗮ.orthogonalProjectionOnto v := by
    rw [← hC z]
    exact C.apply_symm_apply _
  have hy : v - y ∈ V := by
    rw [← V.orthogonal_orthogonal, ← Vᗮ.orthogonalProjectionOnto_eq_zero_iff,
      map_sub, hyproj, sub_self]
  have henergy : inner ℝ (R.symm y) y = inner ℝ z (Vᗮ.orthogonalProjectionOnto v) := by
    dsimp only [y]
    rw [R.symm_apply_apply, ← Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left,
      hyproj]
  refine ⟨?_, ?_⟩
  · have h : v - (v - y) = y := by abel
    exact ⟨⟨v - y, hy⟩, by simpa only [h] using henergy⟩
  rintro _ ⟨w, rfl⟩
  let d := v - w.val - y
  have hd : d ∈ V := by
    have he : d = (v - y) - w.val := by dsimp only [d]; abel
    rw [he]
    exact V.sub_mem hy w.property
  have horth : inner ℝ (R.symm y) d = 0 := by
    dsimp only [y]
    rw [R.symm_apply_apply]
    exact (V.mem_orthogonal' _).mp z.property _ hd
  have horth' : inner ℝ (R.symm d) y = 0 := by
    have he := hsym (R.symm d) (R.symm y)
    simpa only [R.apply_symm_apply, real_inner_comm (R.symm y) d, horth] using he.symm
  have hn : 0 ≤ inner ℝ (R.symm d) d := by
    simpa only [R.apply_symm_apply, real_inner_comm d (R.symm d)] using hpos (R.symm d)
  have he : v - w.val = y + d := by dsimp only [d]; abel
  dsimp only
  rw [← henergy, he, map_add, inner_add_left, inner_add_right, inner_add_right,
    horth, horth', add_zero, zero_add]
  exact le_add_of_nonneg_right hn

/-- The worst inverse coarse energy equals the reciprocal coercivity constant
if the compression attains it on an eigenvector of unit norm. -/
theorem isGreatest_inverse_coarseEnergy [CompleteSpace H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] [Vᗮ.HasOrthogonalProjection]
    (R : H ≃L[ℝ] H) (hsym : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y))
    (hpos : ∀ x : H, 0 ≤ inner ℝ (R x) x)
    (C : Vᗮ ≃L[ℝ] Vᗮ) (hC : ∀ w, C w = Vᗮ.orthogonalProjectionOnto (R w.val))
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ (C x) x)
    {z : Vᗮ} (hz : ‖z‖ = 1) (hCe : C z = c • z) :
    IsGreatest {t : ℝ | ∃ x : H, ‖x‖ = 1 ∧ t =
      sInf (range fun w : V ↦ inner ℝ (R.symm (x - w.val)) (x - w.val))} c⁻¹ := by
  let W := Vᗮ
  let Q := W.orthogonalProjectionOnto
  have hmin (x : H) :
      sInf (range (fun w : V ↦ inner ℝ (R.symm (x - w.val)) (x - w.val))) =
        inner ℝ (C.symm (Q x)) (Q x) :=
    (isLeast_inverse_energy_of_compression V R hsym hpos C hC x).csInf_eq
  constructor
  · refine ⟨z.val, hz, ?_⟩
    rw [hmin, W.orthogonalProjectionOnto_mem_subspace_eq_self z]
    have he : C.symm z = c⁻¹ • z := by
      apply C.injective
      rw [C.apply_symm_apply, map_smul, hCe, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hmin]
    have hQ : ‖Q x‖ ≤ 1 := hx ▸ W.norm_orthogonalProjectionOnto_apply_le x
    calc
      _ ≤ ‖C.symm (Q x)‖ * ‖Q x‖ :=
        real_inner_le_norm _ _
      _ ≤ (c⁻¹ * 1) * 1 := mul_le_mul
        ((norm_symm_le_of_mul_sq_le_real_inner C hc hcoer (Q x)).trans
        (mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hc.le)))
        hQ (norm_nonneg _) (by positivity)
      _ = c⁻¹ := by rw [mul_one, mul_one]

/-- The symmetrized smoother defect is symmetric and its quadratic form is
the loss in squared norm under the smoother. -/
theorem smoother_defect_properties [CompleteSpace H]
    (S : H →L[ℝ] H) (hS : ‖S‖ < 1) (R : H ≃L[ℝ] H)
    (hR : (R : H →L[ℝ] H) = 1 - S.adjoint * S) :
    (∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y)) ∧
      (∀ x : H, inner ℝ (R x) x = ‖x‖ ^ 2 - ‖S x‖ ^ 2) ∧
      (∀ x : H, 0 ≤ inner ℝ (R x) x) := by
  have hRstar : IsSelfAdjoint (R : H →L[ℝ] H) := by
    rw [hR, ← ContinuousLinearMap.star_eq_adjoint]
    exact (IsSelfAdjoint.one _).sub (IsSelfAdjoint.star_mul_self S)
  have hsym : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hRstar
  have hform (x : H) : inner ℝ (R x) x = ‖x‖ ^ 2 - ‖S x‖ ^ 2 := by
    have he : R x = x - S.adjoint (S x) := by
      rw [← ContinuousLinearEquiv.coe_coe, hR, sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [he, inner_sub_left, S.adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hRpos (x : H) : 0 ≤ inner ℝ (R x) x := by
    rw [hform, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) ((S.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) hS.le)) 2
  exact ⟨hsym, hform, hRpos⟩

/-- **Gap 20.7.** The two-level convergence identity after transforming the energy
operator to the identity. The inverse symmetrized smoother supplies the coarse norm. The
coarse space must be proper: for `V = ⊤` the left side is `0`, while `K = 0` and the junk value
`0⁻¹ = 0` make the right side `1`. -/
theorem norm_twoLevel_sq_eq_coarseOptimization [FiniteDimensional ℝ H] [Nontrivial H]
    (S : H →L[ℝ] H) (hS : ‖S‖ < 1) (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (hV : V ≠ ⊤)
    (R : H ≃L[ℝ] H) (hR : (R : H →L[ℝ] H) = 1 - S.adjoint * S) :
    let K := sSup {t : ℝ | ∃ v : H, ‖v‖ = 1 ∧ t =
      sInf (range (fun w : V ↦ inner ℝ (R.symm (v - w.val)) (v - w.val)))}
    ‖S * (1 - V.starProjection)‖ ^ 2 = 1 - K⁻¹ := by
  let W := Vᗮ
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h ↦ hV (V.orthogonal_eq_bot_iff.mp h))
  let Q := W.orthogonalProjectionOnto
  let F := S.comp W.subtypeL
  let T := Q.comp ((R : H →L[ℝ] H).comp W.subtypeL)
  obtain ⟨hsym, hform, hRpos⟩ := smoother_defect_properties S hS R hR
  have hTstar : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    -- Expand the compression to rewrite the projection pairing.
    change inner ℝ (Q (R x.val)) y = inner ℝ x (Q (R y.val))
    rw [W.inner_orthogonalProjectionOnto_eq_of_mem_right,
      W.inner_orthogonalProjectionOnto_eq_of_mem_left, hsym]
  have hTform (x : W) : inner ℝ (T x) x = ‖x‖ ^ 2 - ‖F x‖ ^ 2 := by
    simpa only [T, F, Q, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, W.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.norm_coe] using hform x.val
  let c := 1 - ‖F‖ ^ 2
  have hF : ‖F‖ ≤ ‖S‖ := F.opNorm_le_bound (norm_nonneg _) fun x ↦ S.le_opNorm x.val
  have hc : 0 < c := by
    dsimp only [c]
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg F) (hF.trans_lt hS) two_ne_zero)
  have hcoer (x : W) : c * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
    rw [hTform]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm x) 2
    rw [mul_pow] at hn
    dsimp only [c]
    nlinarith only [hn]
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  obtain ⟨t, ht⟩ := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
    (show 0 < cNN from hc) (fun x ↦ by rw [mul_comm]; exact (hcoer x).trans (le_abs_self _))
  let C := ContinuousLinearEquiv.unitsEquiv ℝ W t
  have hC : (C : W →L[ℝ] W) = T := ht
  obtain ⟨z, hz, hTe⟩ := exists_unit_eq_smul_of_inner_eq_norm_sq_sub T hTstar F hTform
  have hCe : C z = c • z :=
    (congrArg (fun A : W →L[ℝ] W ↦ A z) hC).trans hTe
  have hcompression (w : W) : C w = Q (R w.val) :=
    congrArg (fun A : W →L[ℝ] W ↦ A w) hC
  have hCcoer (x : W) : c * ‖x‖ ^ 2 ≤ inner ℝ (C x) x := by
    have he : C x = T x := congrArg (fun A : W →L[ℝ] W ↦ A x) hC
    rw [he]
    exact hcoer x
  have hK := isGreatest_inverse_coarseEnergy V R hsym hRpos C hcompression hc hCcoer hz hCe
  dsimp only
  rw [hK.csSup_eq, inv_inv, ← V.starProjection_orthogonal', ContinuousLinearMap.mul_def,
    norm_comp_starProjection_eq_norm_comp_subtypeL, sub_sub_cancel]

/-- **Gap 20.8.** Stable decompositions and bounded overlap in the synthesis norm
give both spectral bounds for additive Schwarz with exact local solves. -/
theorem schwarz_rayleigh_bounds {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    {C D : ℝ} (hC : 0 < C)
    (hdecomp : ∀ u : H, ∃ v : ∀ i, V i, u = (∑ i, (v i).val) ∧
      (∑ i, ‖v i‖ ^ 2) ≤ C * ‖u‖ ^ 2)
    (hoverlap : ∀ v : ∀ i, V i, ‖∑ i, (v i).val‖ ^ 2 ≤ D * ∑ i, ‖v i‖ ^ 2) :
    ∀ u : H, ‖u‖ ^ 2 / C ≤ inner ℝ ((∑ i, (V i).starProjection) u) u ∧
      inner ℝ ((∑ i, (V i).starProjection) u) u ≤ D * ‖u‖ ^ 2 := by
  intro u
  -- `⟪v, u⟫ = ⟪v, P i u⟫` for `v ∈ V i`
  have hproj (i : Fin n) (v : H) (hv : v ∈ V i) :
      inner ℝ v u = inner ℝ v ((V i).starProjection u) := by
    have h := (V i).starProjection_inner_eq_zero u v hv
    rw [inner_sub_left, real_inner_comm, real_inner_comm v] at h
    linarith only [h]
  have hmem (i : Fin n) := (V i).starProjection_apply_mem u
  set p := inner ℝ ((∑ i, (V i).starProjection) u) u
  have hp : p = ∑ i, ‖(V i).starProjection u‖ ^ 2 := by
    simp only [p, FunLike.coe_sum, Finset.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hproj i _ (hmem i), real_inner_self_eq_norm_sq]
  have hp₀ : 0 ≤ p := hp ▸ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- lower bound: test the decomposition of `u` against the projections
  obtain ⟨v, hu, hv⟩ := hdecomp u
  have hsq : (‖u‖ ^ 2) ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * p := by
    have heq : ‖u‖ ^ 2 = ∑ i, inner ℝ (v i : H) ((V i).starProjection u) := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; rw [hu]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ hproj i _ (v i).2
    rw [heq, hp]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ ↦ sq_nonneg _)
      (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_
    rw [← Submodule.norm_coe, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hlow : ‖u‖ ^ 2 ≤ C * p := by
    have h := hsq.trans (mul_le_mul_of_nonneg_right hv hp₀)
    rcases (sq_nonneg ‖u‖).eq_or_lt with h' | h'
    · rw [← h']
      exact mul_nonneg hC.le hp₀
    · nlinarith only [h, h']
  refine ⟨(div_le_iff₀ hC).mpr (by linarith only [hlow]), ?_⟩
  -- upper bound: Cauchy--Schwarz and the overlap bound for the projections
  have hup : p ^ 2 ≤ D * p * ‖u‖ ^ 2 := by
    have h₁ : p ≤ ‖∑ i, (V i).starProjection u‖ * ‖u‖ := by
      simpa only [p, FunLike.coe_sum, Finset.sum_apply] using
        real_inner_le_norm ((∑ i, (V i).starProjection) u) u
    have h₂ : ‖∑ i, (V i).starProjection u‖ ^ 2 ≤ D * p := by
      rw [hp]
      exact hoverlap fun i ↦ ⟨(V i).starProjection u, hmem i⟩
    calc
      p ^ 2 ≤ (‖∑ i, (V i).starProjection u‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hp₀ h₁ 2
      _ = ‖∑ i, (V i).starProjection u‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ D * p * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  rcases hp₀.eq_or_lt with h | h
  · have hu0 : ‖u‖ ^ 2 = 0 := le_antisymm (by simpa only [← h, mul_zero] using hlow)
      (sq_nonneg _)
    rw [← h, hu0, mul_zero]
  · nlinarith only [hup, h]

/-- **Gap 20.9.** Overlap and the stable decomposition estimate with a coarse
component give the two-level Schwarz condition bound. The decomposition budget
contains the ratio of subdomain diameter to overlap. This is `NASC.schwarz_rayleigh_bounds`
with the decomposition constant `C (1 + Hdiam / δ)`; the geometric construction of such a
decomposition is not part of the statement. The hypothesis `0 ≤ Hdiam` keeps the budget
positive, which the conclusion `0 ≤ b / a` needs on the zero space. -/
theorem schwarz_condition_bound_of_overlap_decomposition {n : ℕ}
    (V : Fin n → Submodule ℝ H) [∀ i, (V i).HasOrthogonalProjection]
    {C L Hdiam δ : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hH : 0 ≤ Hdiam) (hδ : 0 < δ)
    (hdecomp : ∀ u : H, ∃ v : ∀ i, V i, u = (∑ i, (v i).val) ∧
      (∑ i, ‖v i‖ ^ 2) ≤ C * (1 + Hdiam / δ) * ‖u‖ ^ 2)
    (hcolor : ∀ v : ∀ i, V i, ‖∑ i, (v i).val‖ ^ 2 ≤ L * ∑ i, ‖v i‖ ^ 2) :
    ∃ a > (0 : ℝ), ∃ b ≥ (0 : ℝ), b / a ≤ C * L * (1 + Hdiam / δ) ∧
      ∀ u : H, a * ‖u‖ ^ 2 ≤ inner ℝ ((∑ i, (V i).starProjection) u) u ∧
        inner ℝ ((∑ i, (V i).starProjection) u) u ≤ b * ‖u‖ ^ 2 := by
  have hK : 0 < C * (1 + Hdiam / δ) := mul_pos hC (by positivity)
  have hb := schwarz_rayleigh_bounds V hK hdecomp hcolor
  refine ⟨(C * (1 + Hdiam / δ))⁻¹, inv_pos.mpr hK, L, hL, ?_, fun u ↦ ⟨?_, (hb u).2⟩⟩
  · rw [div_inv_eq_mul]
    exact le_of_eq (by ring)
  · simpa only [div_eq_inv_mul] using (hb u).1

/-- **Gap 20.5.** Lions' minimum energy characterization of the additive
subspace preconditioner, with heterogeneous local Hilbert spaces. -/
theorem exists_additiveInverse_isLeast_energy [FiniteDimensional ℝ H] {n : ℕ}
    {E : Fin n → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (I : ∀ i, E i →L[ℝ] H) (B : ∀ i, E i ≃L[ℝ] E i)
    (hB : ∀ i, IsSelfAdjoint (B i : E i →L[ℝ] E i))
    (hBpos : ∀ i x, x ≠ 0 → 0 < inner ℝ (B i x) x)
    (hs : ∀ u : H, ∃ v : ∀ i, E i, u = ∑ i, I i (v i)) :
    ∃ P : H ≃L[ℝ] H, (P : H →L[ℝ] H) =
      (∑ i, (I i).comp (((B i).symm : E i →L[ℝ] E i).comp (I i).adjoint)) ∧
      ∀ u : H, IsLeast {t : ℝ | ∃ v : ∀ i, E i, u = (∑ i, I i (v i)) ∧
        t = ∑ i, inner ℝ (B i (v i)) (v i)} (inner ℝ (P.symm u) u) := by
  let A := ∑ i, (I i).comp (((B i).symm : E i →L[ℝ] E i).comp (I i).adjoint)
  let w (x : H) (i : Fin n) := (B i).symm ((I i).adjoint x)
  have hBnonneg (i : Fin n) (v : E i) : 0 ≤ inner ℝ (B i v) v := by
    by_cases h : v = 0
    · subst v
      simp only [map_zero, inner_zero_left, le_refl]
    · exact (hBpos i v h).le
  have hAw (x : H) : A x = ∑ i, I i (w x i) := by
    simp only [A, sum_apply, ContinuousLinearMap.comp_apply, w,
      ContinuousLinearEquiv.coe_coe]
  -- The local solutions pair with a test function through the adjoints of the injections.
  have hw_inner (x : H) (i : Fin n) (v : E i) :
      inner ℝ (B i (w x i)) v = inner ℝ x (I i v) := by
    dsimp only [w]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  have hAzero (x : H) (hx : A x = 0) : x = 0 := by
    have hsum : ∑ i, inner ℝ (B i (w x i)) (w x i) = 0 := by
      simp_rw [hw_inner, ← inner_sum, ← hAw, hx, inner_zero_right]
    have hwzero (i : Fin n) : (I i).adjoint x = 0 := by
      have hwi : w x i = 0 := by
        by_contra hn
        have hp := hBpos i (w x i) hn
        have he := Finset.single_le_sum (f := fun j ↦ inner ℝ (B j (w x j)) (w x j))
          (fun j _ ↦ hBnonneg j (w x j)) (Finset.mem_univ i)
        exact hp.not_ge (he.trans_eq hsum)
      simpa only [w, ContinuousLinearEquiv.apply_symm_apply, map_zero] using
        congrArg (B i) hwi
    obtain ⟨v, hv⟩ := hs x
    have hxx : inner ℝ x x = 0 := by
      nth_rw 2 [hv]
      simp only [inner_sum, ← ContinuousLinearMap.adjoint_inner_left, hwzero, inner_zero_left,
        Finset.sum_const_zero]
    exact (inner_self_eq_zero.mp hxx)
  have hinj : Function.Injective A := by
    intro x y hxy
    exact sub_eq_zero.mp (hAzero (x - y) (by rw [map_sub, hxy, sub_self]))
  let P := (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have hP : (P : H →L[ℝ] H) = A := by
    ext x
    rfl
  refine ⟨P, hP, fun u ↦ ?_⟩
  let x := P.symm u
  have hu : ∑ i, I i (w x i) = u := by
    rw [← hAw, ← hP, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have henergy : (∑ i, inner ℝ (B i (w x i)) (w x i)) = inner ℝ x u := by
    simp_rw [hw_inner, ← inner_sum, hu]
  refine ⟨⟨w x, hu.symm, henergy.symm⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  let d (i : Fin n) := v i - w x i
  have hvw (i : Fin n) : v i = w x i + d i := by
    dsimp only [d]
    abel
  have hcross : (∑ i, inner ℝ (B i (w x i)) (d i)) = 0 := by
    simp_rw [hw_inner, d, map_sub, ← inner_sum, Finset.sum_sub_distrib, ← hv, hu, sub_self,
      inner_zero_right]
  have hexpand (i : Fin n) : inner ℝ (B i (v i)) (v i) =
      inner ℝ (B i (w x i)) (w x i) + 2 * inner ℝ (B i (w x i)) (d i) +
        inner ℝ (B i (d i)) (d i) := by
    have he := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hB i) (d i) (w x i)
    rw [hvw, map_add, inner_add_left, inner_add_right, inner_add_right]
    change inner ℝ (B i (d i)) (w x i) = inner ℝ (d i) (B i (w x i)) at he
    rw [he, real_inner_comm (d i) (B i (w x i))]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    henergy]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hBnonneg i (d i))

end Hilbert

/-- **Gap 20.2.** A W-cycle error recurrence with at least two inner
iterations preserves a uniform target contraction for a sufficiently small
two-grid factor. -/
theorem exists_wCycle_uniform_bound {γ : ℕ} (hγ : 2 ≤ γ)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ δ ∈ Ioc (0 : ℝ) ε, ∃ η > (0 : ℝ), ∀ M : ℕ → ℝ,
      (∀ k, 0 ≤ M k) → M 0 = 0 → (∀ k, M (k + 1) ≤ η + C * M k ^ γ) →
      ∀ k, M k ≤ δ := by
  let δ := min ε (1 / (2 * (C + 1)))
  have hden : 0 < 2 * (C + 1) := by positivity
  have hδ : 0 < δ := lt_min hε (one_div_pos.mpr hden)
  have hδε : δ ≤ ε := min_le_left ..
  have hδone : δ ≤ 1 := hδε.trans hε'.le
  have hsmall : δ * (2 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ hden).mp (min_le_right ..)
  have hCδ : C * δ ≤ 1 / 2 := by nlinarith only [hsmall, hδ.le]
  refine ⟨δ, ⟨hδ, hδε⟩, δ / 2, by positivity, fun M hM hzero hstep k ↦ ?_⟩
  induction k with
  | zero => rw [hzero]; exact hδ.le
  | succ k ih =>
    calc
      M (k + 1) ≤ δ / 2 + C * M k ^ γ := hstep k
      _ ≤ δ / 2 + C * δ ^ 2 := add_le_add_right
        (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (hM k) ih γ).trans (pow_le_pow_of_le_one hδ.le hδone hγ)) hC) _
      _ ≤ δ := by
        have h := mul_le_mul_of_nonneg_right hCδ hδ.le
        nlinarith only [h]

/-- **Gap 20.4.** Full multigrid preserves first-order energy accuracy on a
dyadic hierarchy when each cycle contracts more strongly than the mesh ratio. -/
theorem fullMultigrid_dyadic_error_le (e : ℕ → ℝ) {γ C h : ℝ}
    (hγ : 0 ≤ γ) (hcontract : 2 * γ < 1) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (h₀ : e 0 ≤ C * h)
    (hstep : ∀ k, e (k + 1) ≤ γ * (e k + C * h / (2 : ℝ) ^ k)) :
    ∀ k, e k ≤ (C / (1 - 2 * γ)) * h / (2 : ℝ) ^ k := by
  let K := (C / (1 - 2 * γ)) * h
  have hden : 0 < 1 - 2 * γ := sub_pos.mpr hcontract
  have hK : 0 ≤ K := mul_nonneg (div_nonneg hC hden.le) hh
  have heq : (1 - 2 * γ) * K = C * h := by
    dsimp only [K]
    field_simp
  have hK₀ : C * h ≤ K := by nlinarith only [heq, mul_nonneg hγ hK]
  have hK₁ : 2 * γ * (K + C * h) ≤ K := by
    nlinarith only [heq, mul_nonneg hden.le (mul_nonneg hC hh)]
  intro k
  induction k with
  | zero => simpa only [pow_zero, div_one] using h₀.trans hK₀
  | succ k ih =>
    calc
      e (k + 1) ≤ γ * (e k + C * h / (2 : ℝ) ^ k) := hstep k
      _ ≤ γ * (K / (2 : ℝ) ^ k + C * h / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add_left ih _) hγ
      _ = (2 * γ * (K + C * h)) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hK₁ (by positivity)

/-- **Gap 20.11.** The discrete trace bound on BDDC averaging yields the
polylogarithmic spectral estimate in the interface energy inner product. -/
theorem bddc_averaging_spectral_bounds {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (E : W →L[ℝ] H) (J : H →ₗᵢ[ℝ] W) (hJ : ∀ u, E (J u) = u)
    {C Hdiam h : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hH : h ≤ Hdiam)
    (htrace : ∀ w, ‖E w‖ ≤ C * (1 + Real.log (Hdiam / h)) * ‖w‖) :
    ∀ u : H, ‖u‖ ^ 2 ≤ inner ℝ (E (E.adjoint u)) u ∧
      inner ℝ (E (E.adjoint u)) u ≤ C ^ 2 * (1 + Real.log (Hdiam / h)) ^ 2 * ‖u‖ ^ 2 := by
  intro u
  have hid : inner ℝ (E (E.adjoint u)) u = ‖E.adjoint u‖ ^ 2 := by
    rw [← E.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hid]
  have hlower : ‖u‖ ≤ ‖E.adjoint u‖ := by
    by_cases hu : u = 0
    · rw [hu, norm_zero]
      exact norm_nonneg _
    have hpair : inner ℝ (J u) (E.adjoint u) = ‖u‖ ^ 2 := by
      rw [E.adjoint_inner_right, hJ, real_inner_self_eq_norm_sq]
    have hs := abs_real_inner_le_norm (J u) (E.adjoint u)
    rw [hpair, abs_of_nonneg (sq_nonneg _), J.norm_map] at hs
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hu)).mp (by rw [← pow_two]; exact hs)
  have hlog : 0 ≤ Real.log (Hdiam / h) := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using hH))
  have hE : ‖E‖ ≤ C * (1 + Real.log (Hdiam / h)) :=
    E.opNorm_le_bound (mul_nonneg hC (by positivity)) htrace
  have hu : ‖E.adjoint u‖ ≤ C * (1 + Real.log (Hdiam / h)) * ‖u‖ := by
    refine (E.adjoint.le_opNorm u).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hlower 2, ?_⟩
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hu 2

end NASC
