/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Conditioning
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# QR iteration

Unshifted QR iteration, shifted steps for unreduced Hessenberg matrices and reduction error.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter Matrix Polynomial

/-- An exact unshifted QR iteration, numbered from zero. -/
def IsQRIteration {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  B 0 = A ∧ ∀ k,
    Q k ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (R k).IsUpperTriangular ∧
    B k = Q k * R k ∧ B (k + 1) = R k * Q k

/-- An unshifted QR iteration starts at `A` and passes from `B k = Q k R k` to `R k Q k`. -/
theorem isQRIteration_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} :
    IsQRIteration A B Q R ↔ B 0 = A ∧ ∀ k,
      Q k ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧ (R k).IsUpperTriangular ∧
      B k = Q k * R k ∧ B (k + 1) = R k * Q k := Iff.rfl

/-- The accumulated unitary factor `Q₀ Q₁ ⋯ Q_{k-1}` of a QR iteration. -/
def accumulatedQ {M : Type*} [Monoid M] (Q : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => accumulatedQ Q k * Q k

/-- The empty accumulated unitary factor is the identity. -/
@[simp]
theorem accumulatedQ_zero {M : Type*} [Monoid M] (Q : ℕ → M) : accumulatedQ Q 0 = 1 := (rfl)

/-- The accumulated unitary factor multiplies by the next factor on the right. -/
theorem accumulatedQ_succ {M : Type*} [Monoid M] (Q : ℕ → M) (k : ℕ) :
    accumulatedQ Q (k + 1) = accumulatedQ Q k * Q k := (rfl)

/-- The accumulated triangular factor `R_{k-1} ⋯ R₁ R₀` of a QR iteration. -/
def accumulatedR {M : Type*} [Monoid M] (R : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => R k * accumulatedR R k

/-- The empty accumulated triangular factor is the identity. -/
@[simp]
theorem accumulatedR_zero {M : Type*} [Monoid M] (R : ℕ → M) : accumulatedR R 0 = 1 := (rfl)

/-- The accumulated triangular factor multiplies by the next factor on the left. -/
theorem accumulatedR_succ {M : Type*} [Monoid M] (R : ℕ → M) (k : ℕ) :
    accumulatedR R (k + 1) = R k * accumulatedR R k := (rfl)

section IsQRIteration

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
  {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜}

/-- **Gap 4.6.** The accumulated unitary factor of a QR iteration is unitary and conjugates
`A` to the current iterate. -/
theorem IsQRIteration.conjTranspose_accumulatedQ_mul_self_and_mul_eq
    (h : IsQRIteration A B Q R) (k : ℕ) :
    (accumulatedQ Q k)ᴴ * accumulatedQ Q k = 1 ∧ A * accumulatedQ Q k = accumulatedQ Q k * B k := by
  induction k with
  | zero => simp only [accumulatedQ_zero, h.1, conjTranspose_one, one_mul, mul_one, and_self]
  | succ k ih =>
    obtain ⟨hQ, -, hk, hnext⟩ := h.2 k
    have hs : (Q k)ᴴ * Q k = 1 := Unitary.star_mul_self_of_mem hQ
    constructor
    · rw [accumulatedQ_succ, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (accumulatedQ Q k)ᴴ, ih.1, one_mul, hs]
    · rw [accumulatedQ_succ, ← Matrix.mul_assoc, ih.2, hk, hnext]
      simp only [Matrix.mul_assoc]

/-- **Gap 4.6.** Each QR iterate is the unitary conjugate of `A` by the accumulated factor. -/
theorem IsQRIteration.eq_conjTranspose_mul_mul (h : IsQRIteration A B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k := by
  obtain ⟨h₁, h₂⟩ := h.conjTranspose_accumulatedQ_mul_self_and_mul_eq k
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, one_mul]

/-- **Gap 4.6.** One more QR step: `A P_k = P_{k+1} R_k` for the accumulated factor `P_k`. -/
theorem IsQRIteration.mul_accumulatedQ_eq (h : IsQRIteration A B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q (k + 1) * R k := by
  rw [accumulatedQ_succ, Matrix.mul_assoc, ← (h.2 k).2.2.1,
    (h.conjTranspose_accumulatedQ_mul_self_and_mul_eq k).2]

/-- **Gap 4.6.** The accumulated factors give the QR factorization of the powers of `A`. -/
theorem IsQRIteration.pow_eq_mul_accumulatedR (h : IsQRIteration A B Q R) (k : ℕ) :
    A ^ k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp only [accumulatedQ_zero, accumulatedR_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ', ih, ← Matrix.mul_assoc, h.mul_accumulatedQ_eq, accumulatedR_succ,
      Matrix.mul_assoc]

end IsQRIteration

/-- **Gap 4.7.** Unshifted QR converges, modulo diagonal phases, to the triangular
conjugate of an eigenbasis whose inverse admits elimination without pivoting. -/
theorem IsQRIteration.exists_tendsto_conjTranspose_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {B Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsQRIteration A B Q R) (X : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (eigs : Fin n → ℂ) (hord : StrictAnti fun i ↦ ‖eigs i‖) (hne : ∀ i, eigs i ≠ 0)
    (hX : A = (X : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal eigs *
      (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (hLU' : ∀ (k : ℕ) (hk : k < n),
      (((↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ)).submatrix (Fin.castLE hk.le)
        (Fin.castLE hk.le)).det ≠ 0)
    {U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (hT : T.IsUpperTriangular) (hQT : U * T = X.val) :
    ∃ phase : ℕ → Fin n → ℂ, (∀ k i, ‖phase k i‖ = 1) ∧
      Tendsto (fun k ↦ (Matrix.diagonal (phase k))ᴴ * B k * Matrix.diagonal (phase k))
        atTop (nhds (T * Matrix.diagonal eigs * T⁻¹)) := by
  sorry

/-- An unreduced upper Hessenberg matrix: upper Hessenberg with nonzero subdiagonal. -/
def IsUnreducedHessenberg {R : Type*} [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  H.IsUpperHessenberg ∧ ∀ i j : Fin n, i.val = j.val + 1 → H i j ≠ 0

/-- An unreduced Hessenberg matrix vanishes below the subdiagonal and not on it. -/
theorem isUnreducedHessenberg_iff {R : Type*} [Zero R] {n : ℕ} {H : Matrix (Fin n) (Fin n) R} :
    IsUnreducedHessenberg H ↔
      (∀ i j : Fin n, j.val + 1 < i.val → H i j = 0) ∧
        ∀ i j : Fin n, i.val = j.val + 1 → H i j ≠ 0 := by
  rw [IsUnreducedHessenberg, Matrix.isUpperHessenberg_fin_iff]

/-- Right multiplication by an upper triangular matrix scales each Hessenberg entry
on or below the subdiagonal by the corresponding column's diagonal entry. -/
theorem mul_apply_of_isUpperHessenberg_of_isUpperTriangular
    {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) R} (hH : H.IsUpperHessenberg)
    (hU : U.IsUpperTriangular) {i j : Fin n} (hij : j.val + 1 ≤ i.val) :
    (H * U) i j = H i j * U j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · have hv : k.val < j.val := h
    rw [Matrix.isUpperHessenberg_fin_iff.mp hH i k (by omega), zero_mul]
  · rw [hU h, mul_zero]

/-- Left multiplication by an upper triangular matrix scales each Hessenberg entry
on or below the subdiagonal by the corresponding row's diagonal entry. -/
theorem mul_apply_of_isUpperTriangular_of_isUpperHessenberg
    {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular)
    (hH : H.IsUpperHessenberg) {i j : Fin n} (hij : j.val + 1 ≤ i.val) :
    (U * H) i j = U i i * H i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hU h, zero_mul]
  · have hv : i.val < k.val := h
    rw [Matrix.isUpperHessenberg_fin_iff.mp hH k j (by omega), mul_zero]

/-- **Gap 4.8.** A nonsingular shifted QR step is a unitary similarity and preserves the
unreduced Hessenberg form. -/
theorem IsUnreducedHessenberg.shifted_qr_step {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {H Q R : Matrix (Fin n) (Fin n) 𝕜} (shift : 𝕜) (hH : IsUnreducedHessenberg H)
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hR : R.IsUpperTriangular)
    (hQR : H - shift • 1 = Q * R) (hne : R.det ≠ 0) :
    R * Q + shift • 1 = Qᴴ * H * Q ∧ IsUnreducedHessenberg (R * Q + shift • 1) := by
  have hQQ : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hne
  let _ : Invertible R.det := hu.invertible
  let _ : Invertible R := Matrix.invertibleOfDetInvertible R
  have hRi : (R⁻¹).IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have hscale (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      (shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) i j = 0 := by
    have hn : i ≠ j := fun h ↦ by
      have := Fin.val_eq_of_eq h
      omega
    rw [Matrix.smul_apply, Matrix.one_apply_ne hn, smul_zero]
  have hS : (H - shift • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsUpperHessenberg :=
    Matrix.isUpperHessenberg_fin_iff.mpr fun i j h ↦ by
      rw [Matrix.sub_apply, hscale i j h.le, sub_zero,
        Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h]
  have hqeq (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      Q i j = H i j * (R⁻¹) j j := by
    have he : Q = (H - shift • 1) * R⁻¹ := by
      rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [he, mul_apply_of_isUpperHessenberg_of_isUpperTriangular hS hRi hij, Matrix.sub_apply,
      hscale i j hij, sub_zero]
  have hQH : Q.IsUpperHessenberg := Matrix.isUpperHessenberg_fin_iff.mpr fun i j h ↦ by
    rw [hqeq i j h.le, Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h, zero_mul]
  have hentry (i j : Fin n) (hij : j.val + 1 ≤ i.val) :
      (R * Q + shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) i j =
        R i i * H i j * (R⁻¹) j j := by
    rw [Matrix.add_apply, hscale i j hij, add_zero,
      mul_apply_of_isUpperTriangular_of_isUpperHessenberg hR hQH hij, hqeq i j hij,
      mul_assoc]
  have hsimilar : Qᴴ * (H - shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) * Q = R * Q := by
    rw [hQR, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hshift : Qᴴ * (shift • (1 : Matrix (Fin n) (Fin n) 𝕜)) * Q = shift • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQ]
  rw [Matrix.mul_sub, Matrix.sub_mul, hshift] at hsimilar
  refine ⟨eq_sub_iff_add_eq.mp hsimilar.symm, Matrix.isUpperHessenberg_fin_iff.mpr ?_, ?_⟩
  · intro i j h
    rw [hentry i j h.le, Matrix.isUpperHessenberg_fin_iff.mp hH.1 i j h, mul_zero, zero_mul]
  · intro i j h
    rw [hentry i j h.ge]
    -- TauCeti gives the diagonal entries of the inverse of the triangular factor.
    exact mul_ne_zero (mul_ne_zero (hR.det_ne_zero_iff.mp hne i) (hH.2 i j h))
      (left_ne_zero_of_mul (Matrix.inv_apply_diag_mul_of_isUpperTriangular hR j ▸ one_ne_zero))

/-- **Gap 4.10.** Backward errors for successive unitary reductions add, with the
second error budget scaled by the first perturbed matrix norm. -/
theorem norm_conjTranspose_mul_sub_le_of_reductions {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A H D P Q : Matrix (Fin n) (Fin n) 𝕜} {u a b : ℝ}
    (hP : P ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hbu : 0 ≤ b * u)
    (h₁ : ‖P * H * Pᴴ - A‖ ≤ a * u * ‖A‖) (h₂ : ‖Q * D * Qᴴ - H‖ ≤ b * u * ‖H‖) :
    ‖(P * Q) * D * (P * Q)ᴴ - A‖ ≤ (a + b * (1 + a * u)) * u * ‖A‖ := by
  let E₂ := D - Qᴴ * H * Q
  have hQQ : Q * Qᴴ = 1 := Unitary.mul_star_self_of_mem hQ
  have hQres : Q * E₂ * Qᴴ = Q * D * Qᴴ - H := by
    dsimp only [E₂]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Q (Qᴴ * H), ← Matrix.mul_assoc Q Qᴴ,
      hQQ, one_mul, Matrix.mul_assoc H, hQQ, mul_one]
  have h₂' : ‖E₂‖ ≤ b * u * ‖H‖ := by
    rwa [← hQres, l2_opNorm_unitary_mul_mul_conjTranspose hQ] at h₂
  have hH : ‖H‖ ≤ (1 + a * u) * ‖A‖ := by
    calc
      ‖H‖ = ‖P * H * Pᴴ‖ := (l2_opNorm_unitary_mul_mul_conjTranspose hP H).symm
      _ ≤ ‖P * H * Pᴴ - A‖ + ‖A‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 + a * u) * ‖A‖ := by nlinarith only [h₁]
  have hres : (P * Q) * E₂ * (P * Q)ᴴ = P * (Q * D * Qᴴ - H) * Pᴴ := by
    rw [← hQres, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsplit : (P * Q) * D * (P * Q)ᴴ - A =
      (P * Q) * E₂ * (P * Q)ᴴ + (P * H * Pᴴ - A) := by
    rw [hres]
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_add_sub_cancel]
    simp only [Matrix.mul_assoc]
  have hscalar (t : ℝ) : b * u * ((1 + a * u) * t) + a * u * t =
      (a + b * (1 + a * u)) * u * t := by ring
  calc
    ‖(P * Q) * D * (P * Q)ᴴ - A‖
      ≤ ‖(P * Q) * E₂ * (P * Q)ᴴ‖ + ‖P * H * Pᴴ - A‖ := by
        rw [hsplit]
        exact norm_add_le ((P * Q) * E₂ * (P * Q)ᴴ) (P * H * Pᴴ - A)
    _ = ‖E₂‖ + ‖P * H * Pᴴ - A‖ := by
      rw [l2_opNorm_unitary_mul_mul_conjTranspose (mul_mem hP hQ)]
    _ ≤ b * u * ‖H‖ + a * u * ‖A‖ := add_le_add h₂' h₁
    _ ≤ b * u * ((1 + a * u) * ‖A‖) + a * u * ‖A‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hH hbu) le_rfl
    _ = _ := hscalar ‖A‖

end NASC
