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
# Reduced models

Parametric inverse operators, proper orthogonal decomposition, residual bounds and transfer
functions.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-- **Gap 24.7.** Affine parametric solution maps are holomorphic on the
Neumann region, where the convergent operator series represents the solution. -/
theorem exists_analyticOnNhd_parametric_inverse {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E ≃L[ℂ] E) (B : X →L[ℂ] (E →L[ℂ] E)) (f : E) :
    let S := {x : X | ‖(A.symm : E →L[ℂ] E).comp (B x)‖ < 1}
    ∃ u : X → E, AnalyticOnNhd ℂ u S ∧ ∀ x ∈ S,
      A (u x) + B x (u x) = f ∧ (∀ v, A v + B x v = f → v = u x) ∧
      u x = ∑' j : ℕ, ((-(A.symm : E →L[ℂ] E).comp (B x)) ^ j) (A.symm f) := by
  let T : X →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E E E (A.symm : E →L[ℂ] E)).comp B
  let L : X → (E →L[ℂ] E) := fun x ↦ 1 - (-T x)
  let ev := ContinuousLinearMap.apply ℂ E (A.symm f)
  have hnorm (x : X) (hx : ‖(A.symm : E →L[ℂ] E).comp (B x)‖ < 1) : ‖-T x‖ < 1 := by
    simpa only [norm_neg, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
      using hx
  refine ⟨fun x ↦ ev (Ring.inverse (L x)), ?_, ?_⟩
  · intro x hx
    have hL : AnalyticAt ℂ L x := analyticAt_const.sub (T.analyticAt x).neg
    have hu : IsUnit (L x) := isUnit_one_sub_of_norm_lt_one (hnorm x hx)
    exact (ev.analyticAt _).comp ((analyticOnNhd_inverse (𝕜 := ℂ) (A := E →L[ℂ] E)
      _ hu).comp hL)
  · intro x hx
    have hs := hnorm x hx
    have hu : IsUnit (L x) := isUnit_one_sub_of_norm_lt_one hs
    have hL (v : E) : L x v = A.symm (A v + B x v) := by
      simp only [L, T, sub_neg_eq_add, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, map_add,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · apply A.symm.injective
      rw [← hL]
      exact congrArg (fun M : E →L[ℂ] E ↦ M (A.symm f)) (Ring.mul_inverse_cancel _ hu)
    · intro v hv
      have hv' : L x v = A.symm f := by rw [hL, hv]
      calc
        v = (Ring.inverse (L x)) (L x v) :=
          (congrArg (fun M : E →L[ℂ] E ↦ M v) (Ring.inverse_mul_cancel _ hu)).symm
        _ = _ := congrArg (fun w : E ↦ (Ring.inverse (L x) : E →L[ℂ] E) w) hv'
    · exact ((hasSum_geom_series_inverse (-T x) hs).mapL ev).tsum_eq.symm

/-- An orthogonal projector in Euclidean coordinates is the column Gram product of an
orthonormal frame for its range. -/
private theorem exists_toEuclideanLin_mul_transpose_eq_starProjection {m k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hV : Module.finrank ℝ V = k) :
    ∃ Q : Matrix (Fin m) (Fin k) ℝ, Qᵀ * Q = 1 ∧
      (Q * Qᵀ).toEuclideanLin = V.starProjection.toLinearMap := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let J := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let Q := Matrix.toEuclideanLin.symm J.toLinearMap
  have hQ : Q.toEuclideanLin = J.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hQT : Qᵀ.toEuclideanLin = J.toLinearMap.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ]
  refine ⟨Q, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    calc
      (Qᵀ * Q).toEuclideanLin = Qᵀ.toEuclideanLin ∘ₗ Q.toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 _ _
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin := by
        rw [hQT, hQ, J.adjoint_comp_self']
        exact (Matrix.toLpLin_one (R := ℝ) (n := Fin k) (p := 2)).symm
  · have hJ : J.toContinuousLinearMap.range = V := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (b.repr.symm y).property
      · intro hx
        refine ⟨b.repr ⟨x, hx⟩, ?_⟩
        simp [J]
    have hproj (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) [W.HasOrthogonalProjection]
        (hW : J.toContinuousLinearMap.range = W) :
        J.toContinuousLinearMap ∘L J.toContinuousLinearMap.adjoint = W.starProjection := by
      subst W
      exact ContinuousLinearMap.comp_adjoint_eq_starProjection_range
        (B := J.toContinuousLinearMap) J.isometry
    calc
      (Q * Qᵀ).toEuclideanLin = Q.toEuclideanLin ∘ₗ Qᵀ.toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 _ _
      _ = V.starProjection.toLinearMap := by
        rw [hQ, hQT]
        exact congrArg ContinuousLinearMap.toLinearMap (hproj V hJ)

/-- **Gap 24.8.** POD minimizes the sum of squared Euclidean snapshot projection defects
(the squared Frobenius norm of `S - V Vᵀ S`) over orthonormal bases `V` of rank `k`, and the
minimum is the tail of the squared singular values. An energy inner product is handled by
transforming the snapshots first. -/
theorem isLeast_pod_snapshot_error_sq {m n k : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ m) :
    IsLeast {e : ℝ | ∃ V : Matrix (Fin m) (Fin k) ℝ, Vᵀ * V = 1 ∧
      e = ∑ i, ∑ j, (S i j - (V * Vᵀ * S) i j) ^ 2}
      (∑ j ∈ Finset.Ico k (min m n), S.toEuclideanLin.singularValues j ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, htail⟩ := exists_finrank_eq_sum_sq_norm_sub_projection_eq Sᵀ k
    obtain ⟨Q, hQ, hQQ⟩ := exists_toEuclideanLin_mul_transpose_eq_starProjection V
      (hV.trans (min_eq_right hk))
    let B := Matrix.toEuclideanLin.symm
      (Sᵀ.toEuclideanLin.comp V.starProjection.toLinearMap)
    have hB : B = (Q * Qᵀ * S)ᵀ := by
      apply Matrix.toEuclideanLin.injective
      calc
        B.toEuclideanLin = Sᵀ.toEuclideanLin.comp V.starProjection.toLinearMap :=
          Matrix.toEuclideanLin.apply_symm_apply _
        _ = (Sᵀ * (Q * Qᵀ)).toEuclideanLin := by
          rw [← hQQ]
          exact (Matrix.toLpLin_mul_same 2 _ _).symm
        _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have ht : ∑ i, ∑ j, ‖Sᵀ i j - B i j‖ ^ 2 =
        ∑ i ∈ Finset.Ico k (min n m), Sᵀ.toEuclideanLin.singularValues i ^ 2 := htail
    have hσ : Sᵀ.toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [hB, hσ, min_comm n m] at ht
    simp only [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs] at ht
    rw [Finset.sum_comm] at ht
    exact ⟨Q, hQ, ht.symm⟩
  · rintro _ ⟨Q, _, rfl⟩
    have hr : (Q * Qᵀ * S).rank ≤ k :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width Q))
    have h := (isLeast_rankApproximation_frobenius_sq S k).2
      ⟨Q * Qᵀ * S, hr, rfl⟩
    simpa only [Real.norm_eq_abs, sq_abs] using h

/-- **Gap 24.9.** Continuity and inf-sup bound the reduced-model error
in terms of the residual dual norm. -/
theorem residual_dualNorm_error_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] StrongDual ℝ V) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hA : ‖A‖ ≤ γ) (hinf : ∀ v, β * ‖v‖ ≤ ‖A v‖)
    (u v : V) :
    ‖A u - A v‖ / γ ≤ ‖u - v‖ ∧ ‖u - v‖ ≤ ‖A u - A v‖ / β := by
  rw [← map_sub]
  exact ⟨(div_le_iff₀ hγ).2 (by
    calc
      ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm _
      _ ≤ ‖u - v‖ * γ := by
        rw [mul_comm ‖u - v‖ γ]
        exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)),
    (le_div_iff₀ hβ).2 (by simpa only [mul_comm] using hinf (u - v))⟩

/-- The partial empirical interpolant after the indicated number of nodal corrections. -/
private def empiricalInterpolationPartial {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X) :
    ℕ → (C(X, ℝ) →L[ℝ] C(X, ℝ)) :=
  Nat.rec 0 fun j P ↦ if hj : j < m then
    P + ((ContinuousMap.evalCLM ℝ (x ⟨j, hj⟩)).comp (ContinuousLinearMap.id ℝ _ - P)).smulRight
      (ρ ⟨j, hj⟩)
    else P

/-- Each successive empirical interpolation step corrects the residual at the next node. -/
private theorem empiricalInterpolationPartial_succ {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X) (hj : j < m)
    (f : C(X, ℝ)) :
    empiricalInterpolationPartial ρ x (j + 1) f =
      empiricalInterpolationPartial ρ x j f +
        (f (x ⟨j, hj⟩) - empiricalInterpolationPartial ρ x j f (x ⟨j, hj⟩)) • ρ ⟨j, hj⟩ := by
  simp only [empiricalInterpolationPartial, dite_eq_left hj]
  rfl

/-- The partial empirical interpolation operator has norm at most two to the number of
corrections, minus one. -/
private theorem norm_empiricalInterpolationPartial_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hnorm : ∀ i, ‖ρ i‖ ≤ 1) (hj : j ≤ m) :
    ‖empiricalInterpolationPartial ρ x j‖ ≤ (2 : ℝ) ^ j - 1 := by
  induction j with
  | zero =>
    have hzero : empiricalInterpolationPartial ρ x 0 = 0 := rfl
    rw [hzero, ContinuousLinearMap.opNorm_zero, pow_zero, sub_self]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    have hpow : 1 ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hpow) fun f ↦ ?_
    let P := empiricalInterpolationPartial ρ x j
    let u := x ⟨j, hj'⟩
    have hprev : ‖P f‖ ≤ ((2 : ℝ) ^ j - 1) * ‖f‖ :=
      (P.le_opNorm f).trans (mul_le_mul_of_nonneg_right (ih hj'.le) (norm_nonneg _))
    rw [empiricalInterpolationPartial_succ ρ x hj']
    calc
      _ ≤ ‖P f‖ + ‖f u - P f u‖ * ‖ρ ⟨j, hj'⟩‖ := by
        simpa only [norm_smul] using norm_add_le (P f) ((f u - P f u) • ρ ⟨j, hj'⟩)
      _ ≤ ‖P f‖ + (‖f‖ + ‖P f‖) := by
        refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _)).trans ?_)
        rw [mul_one]
        exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm u)
          ((P f).norm_coe_le_norm u))
      _ ≤ _ := by rw [pow_succ]; linarith only [hprev]

/-- The partial interpolant lies in the supplied span and is exact at the processed nodes. -/
private theorem empiricalInterpolationPartial_interpolates {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hdiag : ∀ i, ρ i (x i) = 1) (htri : ∀ i k, i < k → ρ k (x i) = 0)
    (hj : j ≤ m) (f : C(X, ℝ)) :
    empiricalInterpolationPartial ρ x j f ∈ Submodule.span ℝ (range ρ) ∧
      ∀ i : Fin m, i.val < j → empiricalInterpolationPartial ρ x j f (x i) = f (x i) := by
  induction j with
  | zero => exact ⟨Submodule.zero_mem _, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    have ⟨hspan, hexact⟩ := ih hj'.le
    constructor
    · rw [empiricalInterpolationPartial_succ ρ x hj']
      exact Submodule.add_mem _ hspan (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · intro i hi
      rw [empiricalInterpolationPartial_succ ρ x hj', ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | he
      · rw [hexact i hlt, htri i ⟨j, hj'⟩ hlt, mul_zero, add_zero]
      · have heq : i = (⟨j, hj'⟩ : Fin m) := Fin.ext he
        rw [heq, hdiag, mul_one, add_sub_cancel]

/-- The partial interpolant reproduces each basis function whose node has been processed.
On the remaining basis functions all the processed corrections are zero. -/
private theorem empiricalInterpolationPartial_apply_basis {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hdiag : ∀ i, ρ i (x i) = 1) (htri : ∀ i k, i < k → ρ k (x i) = 0)
    (hj : j ≤ m) (i : Fin m) :
    empiricalInterpolationPartial ρ x j (ρ i) = if i.val < j then ρ i else 0 := by
  induction j with
  | zero =>
    have hzero : empiricalInterpolationPartial ρ x 0 = 0 := rfl
    rw [hzero, ite_eq_right (Nat.not_lt_zero i.val)]
    rfl
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    rw [empiricalInterpolationPartial_succ ρ x hj', ih hj'.le]
    rcases lt_trichotomy i.val j with hlt | he | hgt
    · simp only [ite_eq_left hlt, ite_eq_left (hlt.trans (Nat.lt_succ_self j)), sub_self,
        zero_smul, add_zero]
    · rw [ite_eq_right (he.not_lt), ite_eq_left (Nat.lt_succ_of_le he.le)]
      have hi : i = (⟨j, hj'⟩ : Fin m) := Fin.ext he
      rw [← hi, hdiag, ContinuousMap.zero_apply, sub_zero, one_smul, zero_add]
    · simp only [ite_eq_right (not_lt.mpr hgt.le),
        ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hgt)), htri ⟨j, hj'⟩ i hgt,
        ContinuousMap.zero_apply, sub_zero, zero_smul, zero_add]

/-- **Gap 24.10.** Unit lower triangular empirical interpolation has operator norm
at most $2^m-1$, and reproduces the supplied empirical basis. -/
theorem exists_empiricalInterpolator {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hnorm : ∀ j, ‖ρ j‖ ≤ 1) (hdiag : ∀ j, ρ j (x j) = 1)
    (htri : ∀ i j, i < j → ρ j (x i) = 0) :
    ∃ I : C(X, ℝ) →L[ℝ] C(X, ℝ), ‖I‖ ≤ (2 : ℝ) ^ m - 1 ∧
      (∀ j, I (ρ j) = ρ j) ∧
      ∀ f, (∀ j, I f (x j) = f (x j)) ∧ I f ∈ Submodule.span ℝ (range ρ) := by
  refine ⟨empiricalInterpolationPartial ρ x m,
    norm_empiricalInterpolationPartial_le ρ x hnorm le_rfl, ?_, ?_⟩
  · intro i
    rw [empiricalInterpolationPartial_apply_basis ρ x hdiag htri le_rfl,
      ite_eq_left i.isLt]
  · intro f
    obtain ⟨hs, he⟩ := empiricalInterpolationPartial_interpolates ρ x hdiag htri le_rfl f
    exact ⟨fun i ↦ he i i.isLt, hs⟩

/-- Transfer function `C (z - A)⁻¹ B` of real state-space matrices evaluated at a complex
argument. At an eigenvalue `z` of `A` the junk inverse is `0`, and so is the value. -/
def stateSpaceTransfer {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin p) (Fin m) ℂ :=
  C.map Complex.ofReal * (z • 1 - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal

/-- The defining formula of `NASC.stateSpaceTransfer`. -/
theorem stateSpaceTransfer_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    stateSpaceTransfer A B C z =
      C.map Complex.ofReal * (z • 1 - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal :=
  (rfl)

/-- **Gap 24.11.** The leading block of a stable balanced realization is stable
and has transfer error bounded by twice the discarded Hankel singular values. -/
theorem balancedTruncation_stable_transfer_error {r k m p : ℕ} (hk : 0 < k) (hr : 0 < r)
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (B : Matrix (Fin (r + k)) (Fin m) ℝ) (C : Matrix (Fin p) (Fin (r + k)) ℝ)
    (η : Fin (r + k) → ℝ) (hpos : ∀ i, 0 < η i) (hord : Antitone η)
    (hgap : η ⟨r, by omega⟩ < η ⟨r - 1, by omega⟩)
    (hstable : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0)
    (hP : A * Matrix.diagonal η + Matrix.diagonal η * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * Matrix.diagonal η + Matrix.diagonal η * A + Cᵀ * C = 0) :
    let ix : Fin r → Fin (r + k) := Fin.castLE (by omega)
    let Aᵣ := A.submatrix ix ix
    let Bᵣ := B.submatrix ix id
    let Cᵣ := C.submatrix id ix
    (∀ z ∈ spectrum ℂ (Aᵣ.map Complex.ofReal), z.re < 0) ∧ ∀ ω : ℝ,
      ‖stateSpaceTransfer A B C (ω * Complex.I) -
        stateSpaceTransfer Aᵣ Bᵣ Cᵣ (ω * Complex.I)‖ ≤
        2 * ∑ i : Fin k, η (Fin.natAdd r i) := by
  sorry

/-- **Gap 24.12.** A right tangential interpolation condition follows when the
full resolvent response lies in the trial range and the projected pencil is invertible.
This is linear algebra over any field. -/
theorem projection_transfer_right_interpolation {K : Type*} [Field K] {n r m p : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin p) (Fin n) K) (V W : Matrix (Fin n) (Fin r) K)
    (t : Fin m → K) (hM : M.det ≠ 0) (hMr : (Wᵀ * M * V).det ≠ 0)
    (hV : ∃ x : Fin r → K, V *ᵥ x = M⁻¹ *ᵥ (B *ᵥ t)) :
    (C * M⁻¹ * B) *ᵥ t = (C * V * (Wᵀ * M * V)⁻¹ * Wᵀ * B) *ᵥ t := by
  obtain ⟨x, hx⟩ := hV
  have hB : B *ᵥ t = M *ᵥ (V *ᵥ x) := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), one_mulVec]
  have hW : (Wᵀ * M * V)⁻¹ *ᵥ (Wᵀ *ᵥ (B *ᵥ t)) = x := by
    rw [hB, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ Wᵀ M,
      Matrix.mul_assoc _ (Wᵀ * M) V,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMr), one_mulVec]
  calc
    (C * M⁻¹ * B) *ᵥ t = C *ᵥ (V *ᵥ x) := by rw [hx, mulVec_mulVec, mulVec_mulVec]
    _ = C *ᵥ (V *ᵥ ((Wᵀ * M * V)⁻¹ *ᵥ (Wᵀ *ᵥ (B *ᵥ t)))) := by rw [hW]
    _ = _ := by simp only [mulVec_mulVec, Matrix.mul_assoc]

end NASC
