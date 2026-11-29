module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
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
  sorry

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
