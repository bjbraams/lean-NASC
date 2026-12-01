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
public import NASC.IterativeMethods.Stationary

/-!
# The Stein–Rosenberg theorem

Comparison of the Jacobi and Gauss–Seidel spectral radii for nonnegative splittings.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace ComplexOrder
open Filter Matrix Polynomial

/-- A strictly lower triangular matrix on `Fin n` is nilpotent of index `n`. -/
private theorem strictLower_nilpotent {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) : L ^ n = 0 := by
  have apply_zero (k : ℕ) (i j : Fin n) (hk : i.val < j.val + k) : (L ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      have hne : i ≠ j := by
        intro h
        subst h
        omega
      rw [pow_zero, Matrix.one_apply_ne hne]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hit : i ≤ t
      · rw [hL i t hit, zero_mul]
      · have htj : t.val < j.val + k := by
          have hti : t.val + 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_not_ge hit)
          omega
        rw [ih t j htj, mul_zero]
  ext i j
  exact apply_zero n i j (by omega)

/-- The Neumann series of a strictly lower triangular matrix is its resolvent at `1`. -/
private theorem one_sub_strictLower_inv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hL0 : ∀ i j, 0 ≤ L i j) :
    (1 - L)⁻¹ = ∑ k ∈ Finset.range n, L ^ k ∧ ∀ i j, 0 ≤ (1 - L)⁻¹ i j := by
  have hpow : L ^ n = 0 := strictLower_nilpotent hL
  have hmul : (1 - L) * ∑ k ∈ Finset.range n, L ^ k = 1 := by
    simpa [hpow] using mul_neg_geom_sum L n
  refine ⟨inv_eq_right_inv hmul, fun i j => ?_⟩
  rw [inv_eq_right_inv hmul, Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ => matrix_pow_nonneg hL0 k i j

/-- Strictly triangular summands of a nonnegative matrix are themselves nonnegative. -/
private theorem jacobi_parts_nonneg {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) :
    (∀ i j, 0 ≤ L i j) ∧ (∀ i j, 0 ≤ U i j) := by
  constructor <;> intro i j
  · by_cases hij : i ≤ j
    · simp [hL i j hij]
    · have hU0 : U i j = 0 := hU i j (le_of_lt (lt_of_not_ge hij))
      simpa [Matrix.add_apply, hU0] using hB i j
  · by_cases hji : j ≤ i
    · simp [hU i j hji]
    · have hL0 : L i j = 0 := hL i j (le_of_lt (lt_of_not_ge hji))
      simpa [Matrix.add_apply, hL0] using hB i j

/-- Powers scale the spectral radius on square matrices. -/
private theorem spectralRadius_pow_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : k ≠ 0) : spectralRadius ℂ (A ^ k) = spectralRadius ℂ A ^ k := by
  cases n with
  | zero => simp [spectrum.SpectralRadius.of_subsingleton, hk]
  | succ n =>
    have hdeg : 0 < (Polynomial.X ^ k : ℂ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hspec := spectrum.map_polynomial_aeval_of_degree_pos A (Polynomial.X ^ k) hdeg
    rw [Polynomial.aeval_X_pow] at hspec
    simp_rw [spectralRadius_eq_of_unital, hspec, iSup_image, eval_pow, eval_X, nnNorm_pow,
      ENNReal.coe_pow]
    exact (ENNReal.iSup₂_pow_of_ne_zero (fun μ (_ : μ ∈ spectrum ℂ A) => (‖μ‖₊ : ℝ≥0∞)) hk).symm

/-- Powers of a strictly lower triangular matrix sit below its Neumann series. -/
private theorem strictLower_pow_le_neumann {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hL0 : ∀ i j, 0 ≤ L i j) (r : ℕ) :
    ∀ i j, (L ^ r) i j ≤ (∑ k ∈ Finset.range n, L ^ k) i j := by
  intro i j
  rw [Matrix.sum_apply]
  by_cases hr : r < n
  · exact Finset.single_le_sum (fun k _ => matrix_pow_nonneg hL0 k i j) (Finset.mem_range.mpr hr)
  · rw [show L ^ r = 0 by
      rw [← Nat.add_sub_of_le (le_of_not_gt hr), pow_add, strictLower_nilpotent hL, zero_mul],
      Matrix.zero_apply]
    exact Finset.sum_nonneg fun k _ => matrix_pow_nonneg hL0 k i j

/-- Real matrices scale their spectral radius under positive powers. -/
private theorem realMatrixSpectralRadius_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : k ≠ 0) : realMatrixSpectralRadius (A ^ k) = realMatrixSpectralRadius A ^ k := by
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def]
  have hfun : Complex.ofReal = (⇑Complex.ofRealHom) := funext fun _ => rfl
  have hmap : (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
    simpa [hfun, RingHom.mapMatrix_apply] using (RingHom.mapMatrix Complex.ofRealHom).map_pow A k
  rw [hmap]
  exact spectralRadius_pow_eq _ hk

/-- One upper factor, preceded by lower powers, contributes a positive Gauss--Seidel entry. -/
private theorem gaussSeidel_absorb_pos {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hL0 : ∀ i j, 0 ≤ L i j) (hU0 : ∀ i j, 0 ≤ U i j)
    {q r : ℕ} {i c d : Fin n}
    (hpos : 0 < (((1 - L)⁻¹ * U) ^ q * L ^ r) i c) (hUcd : 0 < U c d) :
    0 < (((1 - L)⁻¹ * U) ^ (q + 1)) i d := by
  have hS := one_sub_strictLower_inv hL hL0
  set H := (1 - L)⁻¹ * U
  set S := ∑ k ∈ Finset.range n, L ^ k
  have hH : H = S * U := by simp [H, hS.1]
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => by simpa [← hS.1] using hS.2 x y
  have hH0 : ∀ x y, 0 ≤ H x y := fun x y => by
    rw [hH, Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hS0 x t) (hU0 t y)
  have hHq : ∀ x y, 0 ≤ (H ^ q) x y := matrix_pow_nonneg hH0 q
  have hLr : ∀ x y, (L ^ r) x y ≤ S x y := strictLower_pow_le_neumann hL hL0 r
  have hLU : ∀ x y, ((L ^ r) * U) x y ≤ H x y := fun x y => by
    rw [hH]
    simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hLr x t) (hU0 t y)
  have hprod : ∀ x y, 0 ≤ (H ^ q * L ^ r) x y := fun x y => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hHq x t) (matrix_pow_nonneg hL0 r t y)
  have hge : (H ^ q * L ^ r) i c * U c d ≤ (H ^ q * (L ^ r * U)) i d := by
    rw [← mul_assoc, Matrix.mul_apply]
    exact Finset.single_le_sum (fun t _ => mul_nonneg (hprod i t) (hU0 t d)) (Finset.mem_univ c)
  have hle : (H ^ q * (L ^ r * U)) i d ≤ (H ^ (q + 1)) i d := by
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hLU t d) (hHq i t)
  exact (mul_pos hpos hUcd).trans_le (hge.trans hle)

/-- A path in the Jacobi graph splits into a Gauss--Seidel power and a trailing lower power. -/
private theorem jacobi_path_split {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hL0 : ∀ i j, 0 ≤ L i j) (hU0 : ∀ i j, 0 ≤ U i j) {i j : Fin n}
    (p : @Quiver.Path (Fin n) (Matrix.toQuiver (L + U)) i j) :
    ∃ q r, 0 < (((1 - L)⁻¹ * U) ^ q * L ^ r) i j := by
  let B := L + U
  let H := (1 - L)⁻¹ * U
  have hS := one_sub_strictLower_inv hL hL0
  have hS0 : ∀ x y, 0 ≤ (∑ k ∈ Finset.range n, L ^ k) x y := fun x y => by
    rw [← hS.1]
    exact hS.2 x y
  have hH0 : ∀ x y, 0 ≤ H x y := fun x y => by
    rw [show H = (∑ k ∈ Finset.range n, L ^ k) * U by simp [H, hS.1], Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hS0 x t) (hU0 t y)
  induction p with
  | nil => exact ⟨0, 0, by simp [pow_zero, Matrix.one_apply_eq]⟩
  | @cons c d p e ih =>
    obtain ⟨q, r, hpos⟩ := ih
    have hedge : 0 < B c d := e.down
    by_cases hcd : c ≤ d
    · have hUcd : 0 < U c d := by simpa [B, Matrix.add_apply, hL c d hcd] using hedge
      have hdiag := gaussSeidel_absorb_pos hL hL0 hU0 hpos hUcd
      exact ⟨q + 1, 0, by simpa [pow_zero, Matrix.mul_one] using hdiag⟩
    · have hLcd : 0 < L c d := by
        simpa [B, Matrix.add_apply, hU c d (le_of_lt (lt_of_not_ge hcd))] using hedge
      refine ⟨q, r + 1, ?_⟩
      rw [pow_succ, ← mul_assoc, Matrix.mul_apply]
      have hnn : ∀ t ∈ Finset.univ, 0 ≤ (H ^ q * L ^ r) i t * L t d := fun t _ => by
        rw [Matrix.mul_apply]
        exact mul_nonneg (Finset.sum_nonneg fun s _ =>
          mul_nonneg (matrix_pow_nonneg hH0 q i s) (matrix_pow_nonneg hL0 r s t)) (hL0 t d)
      exact (mul_pos hpos hLcd).trans_le (Finset.single_le_sum hnn (Finset.mem_univ c))

/-- An irreducible Jacobi pattern forces a positive diagonal entry of a Gauss--Seidel power. -/
private theorem exists_gaussSeidel_pow_diag_pos {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hL0 : ∀ i j, 0 ≤ L i j) (hU0 : ∀ i j, 0 ≤ U i j) (hn : 2 ≤ n)
    (hirr : (L + U).IsIrreducible) :
    ∃ q i, 0 < q ∧ 0 < (((1 - L)⁻¹ * U) ^ q) i i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hUpos : ∃ a b, 0 < U a b := by
    by_contra h
    push Not at h
    have hUzero : U = 0 := by
      ext a b
      exact le_antisymm (h a b) (hU0 a b)
    obtain ⟨j, hj⟩ := hirr.exists_pos (⟨0, by omega⟩ : Fin n)
    have h0 : (⟨0, by omega⟩ : Fin n) ≤ j := by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _
    exact hj.ne' (by simp [hUzero, Matrix.add_apply, hL _ j h0])
  obtain ⟨a, b, hab⟩ := hUpos
  obtain ⟨p, -⟩ := hirr.connected b a
  obtain ⟨q, r, hpos⟩ := jacobi_path_split hL hU hL0 hU0 p
  exact ⟨q + 1, b, Nat.succ_pos _, gaussSeidel_absorb_pos hL hL0 hU0 hpos hab⟩

/-- Nonnegative matrices with the same positive entries have the same positive power entries. -/
private theorem pow_pos_iff_of_pos_iff {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (h : ∀ i j, 0 < A i j ↔ 0 < C i j)
    (k : ℕ) (i j : Fin n) : 0 < (A ^ k) i j ↔ 0 < (C ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simp [hij, pow_zero, one_apply_eq]
    · simp [pow_zero, one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ x y, 0 ≤ B x y) :
        0 < (∑ t, (B ^ k) i t * B t j) ↔ ∃ t, 0 < (B ^ k) i t ∧ 0 < B t j := by
      rw [Finset.sum_pos_iff_of_nonneg fun t _ =>
        mul_nonneg (matrix_pow_nonneg hB k i t) (hB t j)]
      constructor
      · rintro ⟨t, -, ht⟩
        rcases mul_pos_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t, h1, h2⟩
        · exact absurd (hB t j) (not_le_of_gt h2)
      · rintro ⟨t, h1, h2⟩
        exact ⟨t, Finset.mem_univ _, mul_pos h1 h2⟩
    rw [hsum hA, hsum hC]
    constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, (ih i t).1 h1, (h t j).1 h2⟩
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, (ih i t).2 h1, (h t j).2 h2⟩

/-- Positive scalings of the strict triangular parts preserve irreducibility. -/
private theorem isIrreducible_jacobi_scale {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) (hirr : (L + U).IsIrreducible) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) : (σ • L + τ • U).IsIrreducible := by
  obtain ⟨hL0, hU0⟩ := jacobi_parts_nonneg hL hU hB
  have hpos : ∀ i j, 0 < (σ • L + τ • U) i j ↔ 0 < (L + U) i j := by
    intro i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [smul_eq_mul]
    by_cases hij : i ≤ j
    · rw [hL i j hij, mul_zero, zero_add, zero_add]
      exact mul_pos_iff_of_pos_left hτ
    · rw [hU i j (le_of_lt (lt_of_not_ge hij)), mul_zero, add_zero, add_zero]
      exact mul_pos_iff_of_pos_left hσ
  have hM0 : ∀ i j, 0 ≤ (σ • L + τ • U) i j := fun i j =>
    add_nonneg (mul_nonneg hσ.le (hL0 i j)) (mul_nonneg hτ.le (hU0 i j))
  rw [isIrreducible_iff_exists_pow_pos hM0]
  intro i j
  obtain ⟨k, hk, hkpos⟩ := (isIrreducible_iff_exists_pow_pos hB).1 hirr i j
  exact ⟨k, hk, (pow_pos_iff_of_pos_iff hM0 hB hpos k i j).2 hkpos⟩

/-- A proper entrywise domination by an irreducible matrix strictly raises the radius. -/
private theorem realMatrixSpectralRadius_lt_of_le_ne {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAC : ∀ i j, A i j ≤ C i j) (hne : A ≠ C)
    (hirr : C.IsIrreducible) (hn : n ≠ 0) :
    realMatrixSpectralRadius A < realMatrixSpectralRadius C := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨r, hr, v, hv, hCv⟩ := hirr.exists_mulVec_eq_smul
  obtain ⟨s, -, hρA, y, hy, hy0, hAy⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hAyC : A *ᵥ y ≤ C *ᵥ y := by
    intro i
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAC i j) (hy j)
  have hsvec : s • y ≤ C *ᵥ y := by rw [← hAy]; exact hAyC
  have hsle : s ≤ r := le_of_smul_le_mulVec hirr.nonneg hv hCv.le hy hy0 hsvec
  have hsl : s < r := lt_of_le_of_ne hsle fun hsr => by
    have hle : r • y ≤ C *ᵥ y := by simpa [hsr] using hsvec
    have hCy := hirr.mulVec_eq_smul_of_smul_le_mulVec hv hCv hle
    have hypos : ∀ i, 0 < y i := fun i => hirr.pos_of_mulVec_eq_smul hy hy0 hCy i
    have hzero : (C - A) *ᵥ y = 0 := by rw [sub_mulVec, hCy, hAy, hsr, sub_self]
    apply hne
    ext i j
    have hprod : (C - A) i j * y j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (sub_nonneg.mpr (hAC i k)) (hy k)).mp
        (by simpa [mulVec, dotProduct] using congr_fun hzero i) j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (hypos j).ne')).symm
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hρA,
    spectralRadius_eq_of_mulVec_eq_smul hirr.nonneg hv hCv, ENNReal.ofReal_lt_ofReal_iff hr]
  exact hsl

/-- A positive diagonal entry of a positive power forces a positive spectral radius. -/
private theorem realMatrixSpectralRadius_pos_of_pow_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {q : ℕ} {i : Fin n} (hq : 0 < q) (hdiag : 0 < (A ^ q) i i) :
    0 < realMatrixSpectralRadius A := by
  set c := (A ^ q) i i
  let y : Fin n → ℝ := Pi.single i 1
  have hy : 0 ≤ y := by
    intro j
    by_cases hj : j = i
    · simp [y, hj, Pi.single_eq_same]
    · simp [y, Pi.single_eq_of_ne hj]
  have hy0 : y ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa [y, Pi.single_eq_same] using congr_fun h i
    exact one_ne_zero h1
  have hle : c • y ≤ (A ^ q) *ᵥ y := by
    intro j
    simp only [y, Pi.smul_apply, mulVec_single_one, smul_eq_mul]
    by_cases hj : j = i
    · simp [hj, c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, mul_zero]
      exact matrix_pow_nonneg hA q j i
  have hρq : ENNReal.ofReal c ≤ realMatrixSpectralRadius (A ^ q) := by
    rw [realMatrixSpectralRadius_def]
    exact ofReal_le_spectralRadius_of_smul_le_mulVec (matrix_pow_nonneg hA q) hy hy0 hle
  rw [realMatrixSpectralRadius_pow A hq.ne'] at hρq
  by_contra h
  rw [not_lt] at h
  have hzero : realMatrixSpectralRadius A = 0 := le_antisymm h bot_le
  rw [hzero, zero_pow hq.ne'] at hρq
  exact (ENNReal.ofReal_pos.2 hdiag).not_ge hρq

/-- Each strict triangular part of an irreducible Jacobi matrix is nonzero. -/
private theorem exists_jacobi_part_pos {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hL0 : ∀ i j, 0 ≤ L i j) (hU0 : ∀ i j, 0 ≤ U i j) (hn : 2 ≤ n)
    (hirr : (L + U).IsIrreducible) : (∃ i j, 0 < L i j) ∧ (∃ i j, 0 < U i j) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have hLzero : L = 0 := by
      ext i j
      exact le_antisymm (h i j) (hL0 i j)
    let i : Fin n := ⟨n - 1, by omega⟩
    obtain ⟨j, hj⟩ := hirr.exists_pos i
    have hji : j ≤ i := by rw [Fin.le_iff_val_le_val]; exact Nat.le_pred_of_lt j.isLt
    exact hj.ne' (by simp [hLzero, hU i j hji])
  · by_contra h
    push Not at h
    have hUzero : U = 0 := by
      ext i j
      exact le_antisymm (h i j) (hU0 i j)
    obtain ⟨j, hj⟩ := hirr.exists_pos (⟨0, by omega⟩ : Fin n)
    have h0 : (⟨0, by omega⟩ : Fin n) ≤ j := by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _
    exact hj.ne' (by simp [hUzero, hL _ j h0])

/-- A Gauss--Seidel eigenpair rearranges into scaled Jacobi eigenpairs. -/
private theorem gaussSeidel_eigen_scale {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) {ν : ℝ} {y : Fin n → ℝ}
    (hν : ν ≠ 0) (hHy : ((1 - L)⁻¹ * U) *ᵥ y = ν • y) :
    (ν • L + U) *ᵥ y = ν • y ∧ (L + ν⁻¹ • U) *ᵥ y = y := by
  have hmul : (1 - L) * ∑ k ∈ Finset.range n, L ^ k = 1 := by
    simpa [strictLower_nilpotent hL] using mul_neg_geom_sum L n
  have hinv : (1 - L)⁻¹ = ∑ k ∈ Finset.range n, L ^ k := inv_eq_right_inv hmul
  have hUH : (1 - L) * ((1 - L)⁻¹ * U) = U := by rw [hinv, ← mul_assoc, hmul, one_mul]
  have hUy : U *ᵥ y = ν • ((1 - L) *ᵥ y) := by
    rw [← hUH, ← mulVec_mulVec, hHy, mulVec_smul]
  have h1 : (ν • L + U) *ᵥ y = ν • y := by
    rw [add_mulVec, smul_mulVec, hUy, sub_mulVec, one_mulVec, smul_sub, add_comm,
      sub_add_cancel]
  have hsm : ν⁻¹ • (ν • L + U) = L + ν⁻¹ • U := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hν, one_smul]
  exact ⟨h1, by rw [← hsm, smul_mulVec, h1, smul_smul, inv_mul_cancel₀ hν, one_smul]⟩

/-- Stein--Rosenberg comparison when the Jacobi matrix is irreducible and `2 ≤ n`. -/
private theorem steinRosenberg_irreducible {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) (hn : 2 ≤ n) (hirr : (L + U).IsIrreducible) :
    (0 < realMatrixSpectralRadius ((1 - L)⁻¹ * U) ∧
        realMatrixSpectralRadius ((1 - L)⁻¹ * U) < realMatrixSpectralRadius (L + U) ∧
        realMatrixSpectralRadius (L + U) < 1) ∨
      (realMatrixSpectralRadius ((1 - L)⁻¹ * U) = 1 ∧ realMatrixSpectralRadius (L + U) = 1) ∨
      (1 < realMatrixSpectralRadius (L + U) ∧
        realMatrixSpectralRadius (L + U) < realMatrixSpectralRadius ((1 - L)⁻¹ * U)) := by
  obtain ⟨hL0, hU0⟩ := jacobi_parts_nonneg hL hU hB
  obtain ⟨hLpos, hUpos⟩ := exists_jacobi_part_pos hL hU hL0 hU0 hn hirr
  set H := (1 - L)⁻¹ * U
  have hH0 : ∀ i j, 0 ≤ H i j := by
    intro i j
    have hS := one_sub_strictLower_inv hL hL0
    have hHsum : H = (∑ k ∈ Finset.range n, L ^ k) * U := by simp [H, hS.1]
    rw [hHsum, Matrix.mul_apply]
    refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ (hU0 t j)
    rw [← hS.1]
    exact hS.2 i t
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, i, hq, hdiag⟩ := exists_gaussSeidel_pow_diag_pos hL hU hL0 hU0 hn hirr
  have hρpos := realMatrixSpectralRadius_pos_of_pow_diag hH0 hq hdiag
  obtain ⟨ν, -, hρ, y, hy, hy0, hHy⟩ := exists_mulVec_eq_smul_of_nonneg hH0
  have hν : 0 < ν := by
    rw [realMatrixSpectralRadius_def, hρ] at hρpos
    exact ENNReal.ofReal_pos.mp hρpos
  obtain ⟨hscale, hscale1⟩ := gaussSeidel_eigen_scale hL hν.ne' hHy
  have hirrν : (ν • L + U).IsIrreducible := by
    simpa [one_smul] using isIrreducible_jacobi_scale hL hU hB hirr hν one_pos
  have hinv : 0 < ν⁻¹ := inv_pos_of_pos hν
  have hirr1 : (L + ν⁻¹ • U).IsIrreducible := by
    simpa [one_smul] using isIrreducible_jacobi_scale hL hU hB hirr one_pos hinv
  have hypos : ∀ t, 0 < y t := fun t => hirrν.pos_of_mulVec_eq_smul hy hy0 hscale t
  have hρν : realMatrixSpectralRadius (ν • L + U) = ENNReal.ofReal ν := by
    rw [realMatrixSpectralRadius_def]
    exact spectralRadius_eq_of_mulVec_eq_smul hirrν.nonneg hypos hscale
  have hρ1 : realMatrixSpectralRadius (L + ν⁻¹ • U) = 1 := by
    rw [realMatrixSpectralRadius_def,
      spectralRadius_eq_of_mulVec_eq_smul hirr1.nonneg hypos
        (hscale1.trans (one_smul ℝ y).symm)]
    exact ENNReal.ofReal_one
  have hρGS : realMatrixSpectralRadius H = ENNReal.ofReal ν := by
    rw [realMatrixSpectralRadius_def, hρ]
  have entry1 (i j : Fin n) : (L + U) i j = L i j + U i j := by rw [Matrix.add_apply]
  have entry (c : ℝ) (i j : Fin n) : (L + c • U) i j = L i j + c * U i j := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have entryL (c : ℝ) (i j : Fin n) : (c • L + U) i j = c * L i j + U i j := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have scale_ne {c x : ℝ} (hx : 0 < x) (hc : c ≠ 1) (hcx : c * x = x) : False := by
    have hzero : (c - 1) * x = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact hcx
    exact hx.ne' ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc))
  rcases lt_trichotomy ν 1 with hlt | rfl | hgt
  · have hνinv : 1 < ν⁻¹ := (one_lt_inv₀ hν).mpr hlt
    have hle (i j) : (ν • L + U) i j ≤ (L + U) i j := by
      rw [entryL, entry1]
      exact add_le_add (mul_le_of_le_one_left (hL0 i j) hlt.le) le_rfl
    have hge (i j) : (L + U) i j ≤ (L + ν⁻¹ • U) i j := by
      rw [entry1, entry]
      exact add_le_add le_rfl (le_mul_of_one_le_left (hU0 i j) hνinv.le)
    have hneL : ν • L + U ≠ L + U := by
      obtain ⟨a, b, hab⟩ := hLpos
      intro h
      have hEq := congr_fun (congr_fun h a) b
      rw [entryL, entry1] at hEq
      exact scale_ne hab hlt.ne (add_right_cancel hEq)
    have hneU : L + U ≠ L + ν⁻¹ • U := by
      obtain ⟨a, b, hab⟩ := hUpos
      intro h
      have hEq := congr_fun (congr_fun h a) b
      rw [entry1, entry] at hEq
      exact scale_ne hab hνinv.ne' (add_left_cancel hEq).symm
    have hltJ := realMatrixSpectralRadius_lt_of_le_ne hirrν.nonneg hle hneL hirr (by omega)
    have hlt1 := realMatrixSpectralRadius_lt_of_le_ne hB hge hneU hirr1 (by omega)
    refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [hρGS]; exact ENNReal.ofReal_pos.mpr hν
    · rw [hρGS, ← hρν]; exact hltJ
    · rw [← hρ1]; exact hlt1
  · rw [inv_one, one_smul] at hρ1
    exact Or.inr (Or.inl ⟨by rw [hρGS, ENNReal.ofReal_one], hρ1⟩)
  · have hνinv : ν⁻¹ < 1 := (inv_lt_one₀ hν).mpr hgt
    have hle (i j) : (L + ν⁻¹ • U) i j ≤ (L + U) i j := by
      rw [entry, entry1]
      exact add_le_add le_rfl (mul_le_of_le_one_left (hU0 i j) hνinv.le)
    have hge (i j) : (L + U) i j ≤ (ν • L + U) i j := by
      rw [entry1, entryL]
      exact add_le_add (le_mul_of_one_le_left (hL0 i j) hgt.le) le_rfl
    have hneU : L + ν⁻¹ • U ≠ L + U := by
      obtain ⟨a, b, hab⟩ := hUpos
      intro h
      have hEq := congr_fun (congr_fun h a) b
      rw [entry, entry1] at hEq
      exact scale_ne hab hνinv.ne (add_left_cancel hEq)
    have hneL : L + U ≠ ν • L + U := by
      obtain ⟨a, b, hab⟩ := hLpos
      intro h
      have hEq := congr_fun (congr_fun h a) b
      rw [entry1, entryL] at hEq
      exact scale_ne hab hgt.ne' (add_right_cancel hEq).symm
    have hltJ := realMatrixSpectralRadius_lt_of_le_ne hirr1.nonneg hle hneU hirr (by omega)
    have hltν := realMatrixSpectralRadius_lt_of_le_ne hB hge hneL hirrν (by omega)
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [← hρ1]; exact hltJ
    · rw [hρGS, ← hρν]; exact hltν

private abbrev steinRosenbergPair (g j : ℝ≥0∞) : Prop :=
  (g = 0 ∧ j = 0) ∨ (0 < g ∧ g < j ∧ j < 1) ∨ (g = 1 ∧ j = 1) ∨ (1 < j ∧ j < g)

private theorem steinRosenberg_max_of_le {g₁ j₁ g₂ j₂ : ℝ≥0∞}
    (h₁ : steinRosenbergPair g₁ j₁) (h₂ : steinRosenbergPair g₂ j₂) (hj : j₂ ≤ j₁) :
    steinRosenbergPair (max g₁ g₂) j₁ := by
  rcases h₁ with ⟨hg₁, hj₁⟩ | ⟨hg₁, hgj₁, hj₁⟩ | ⟨hg₁, hj₁⟩ | ⟨hj₁, hjg₁⟩
  · have hj₂ : j₂ = 0 := le_antisymm (hj₁ ▸ hj) bot_le
    rcases h₂ with ⟨hg₂, -⟩ | ⟨hg₂, hgj₂, -⟩ | ⟨-, hj₂'⟩ | ⟨hj₂', -⟩
    · exact Or.inl ⟨by rw [hg₁, hg₂, max_self], hj₁⟩
    · exact False.elim ((hg₂.trans hgj₂).ne' hj₂)
    · exact False.elim (zero_ne_one (hj₂.symm.trans hj₂'))
    · exact False.elim (not_lt_of_ge bot_le (hj₂ ▸ hj₂'))
  · rcases h₂ with ⟨hg₂, -⟩ | ⟨-, hgj₂, -⟩ | ⟨-, hj₂⟩ | ⟨hj₂, -⟩
    · rw [hg₂, max_eq_left hg₁.le]
      exact Or.inr (Or.inl ⟨hg₁, hgj₁, hj₁⟩)
    · exact Or.inr (Or.inl ⟨hg₁.trans_le (le_max_left _ _), max_lt hgj₁ (hgj₂.trans_le hj), hj₁⟩)
    · exact False.elim ((hj.trans_lt hj₁).ne hj₂)
    · exact False.elim (lt_irrefl _ ((hj₂.trans_le hj).trans hj₁))
  · rcases h₂ with ⟨hg₂, -⟩ | ⟨-, hgj₂, -⟩ | ⟨hg₂, -⟩ | ⟨hj₂, -⟩
    · have h0 : (0 : ℝ≥0∞) = ⊥ := rfl
      exact Or.inr (Or.inr (Or.inl ⟨by rw [hg₁, hg₂, h0, max_eq_left bot_le], hj₁⟩))
    · have hgle : g₂ ≤ g₁ := by rw [hg₁, ← hj₁]; exact (hgj₂.trans_le hj).le
      exact Or.inr (Or.inr (Or.inl ⟨by rw [max_eq_left hgle, hg₁], hj₁⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hg₁, hg₂, max_self], hj₁⟩))
    · exact False.elim ((lt_of_lt_of_le hj₂ hj).ne' hj₁)
  · exact Or.inr (Or.inr (Or.inr ⟨hj₁, hjg₁.trans_le (le_max_left _ _)⟩))

/-- The maximum of two Stein--Rosenberg pairs is a Stein--Rosenberg pair. -/
private theorem steinRosenberg_max {g₁ j₁ g₂ j₂ : ℝ≥0∞}
    (h₁ : steinRosenbergPair g₁ j₁) (h₂ : steinRosenbergPair g₂ j₂) :
    steinRosenbergPair (max g₁ g₂) (max j₁ j₂) := by
  rcases le_total j₁ j₂ with hj | hj
  · simpa [max_comm g₁ g₂, max_eq_right hj] using steinRosenberg_max_of_le h₂ h₁ hj
  · simpa [max_eq_left hj] using steinRosenberg_max_of_le h₁ h₂ hj

private def boolFiber {n : ℕ} (b : Fin n → Bool) (a : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = a)

private def boolPrincipal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → Bool) (a : Bool) :
    Matrix (Fin (boolFiber b a).card) (Fin (boolFiber b a).card) ℝ :=
  M.submatrix ((boolFiber b a).orderEmbOfFin rfl) ((boolFiber b a).orderEmbOfFin rfl)

private theorem boolPrincipal_mul {n : ℕ} {b : Fin n → Bool} {A B : Matrix (Fin n) (Fin n) ℝ}
    (a : Bool) (hA : a = true → A.BlockTriangular b) (hB : a = false → B.BlockTriangular b) :
    boolPrincipal (A * B) b a = boolPrincipal A b a * boolPrincipal B b a := by
  let s := boolFiber b a
  let emb := s.orderEmbOfFin rfl
  ext i j
  simp only [boolPrincipal, Matrix.submatrix_apply, Matrix.mul_apply]
  have hmem (t : Fin s.card) : b (emb t) = a := by
    have ht : emb t ∈ s := Finset.orderEmbOfFin_mem s rfl t
    simpa [s, boolFiber, Finset.mem_filter] using ht
  have hkill (k : Fin n) (hk : k ∉ s) : A (emb i) k * B k (emb j) = 0 := by
    have hk' : b k ≠ a := fun hbk => hk (by simp [s, boolFiber, hbk])
    cases a
    · rw [(hB rfl) (by rw [Bool.lt_iff]; exact ⟨hmem j, Bool.eq_true_of_not_eq_false hk'⟩),
        mul_zero]
    · rw [(hA rfl) (by rw [Bool.lt_iff]; exact ⟨Bool.eq_false_of_not_eq_true hk', hmem i⟩),
        zero_mul]
  have hsub : ∑ k ∈ s, A (emb i) k * B k (emb j) = ∑ k, A (emb i) k * B k (emb j) :=
    Finset.sum_subset (Finset.subset_univ (s := s)) fun k _ hk => hkill k hk
  let e := s.orderIsoOfFin rfl
  rw [← hsub, ← Finset.sum_coe_sort (s := s) (f := fun k => A (emb i) k * B k (emb j))]
  exact (Equiv.sum_comp e.toEquiv fun x => A (emb i) ↑x * B ↑x (emb j)).symm

private theorem boolPrincipal_pow {n : ℕ} {b : Fin n → Bool} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.BlockTriangular b) (a : Bool) (k : ℕ) :
    boolPrincipal (L ^ k) b a = boolPrincipal L b a ^ k := by
  induction k with
  | zero =>
    ext i j
    rw [boolPrincipal, Matrix.submatrix_apply, pow_zero, pow_zero, Matrix.one_apply,
      Matrix.one_apply]
    exact if_congr ((boolFiber b a).orderEmbOfFin rfl).injective.eq_iff rfl rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ← ih]
    exact boolPrincipal_mul a (fun _ => hL) (fun _ => hL.pow k)

private theorem boolPrincipal_sum_pow {n : ℕ} {b : Fin n → Bool} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.BlockTriangular b) (a : Bool) (N : ℕ) :
    boolPrincipal (∑ k ∈ Finset.range N, L ^ k) b a =
      ∑ k ∈ Finset.range N, boolPrincipal L b a ^ k := by
  ext i j
  simp only [boolPrincipal, Matrix.submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa [boolPrincipal, Matrix.submatrix_apply] using
    congr_fun (congr_fun (boolPrincipal_pow hL a k) i) j

private theorem sum_range_strictLower_pow {m n : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hmn : m ≤ n) :
    ∑ k ∈ Finset.range n, L ^ k = ∑ k ∈ Finset.range m, L ^ k := by
  have htail : ∑ k ∈ Finset.Ico m n, L ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [← Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1, pow_add, strictLower_nilpotent hL,
        zero_mul]
  rw [← Finset.sum_range_add_sum_Ico (fun k => L ^ k) hmn, htail, add_zero]

/-- A Boolean block-triangular spectral radius is the maximum of the principal radii. -/
private theorem realMatrixSpectralRadius_boolBlock {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → Bool} (hM : M.BlockTriangular b) :
    realMatrixSpectralRadius M =
      max (realMatrixSpectralRadius (boolPrincipal M b false))
        (realMatrixSpectralRadius (boolPrincipal M b true)) := by
  let Mc := M.map Complex.ofReal
  have hMc : Mc.BlockTriangular b := hM.map Complex.ofRealHom
  have hsame (a : Bool) : spectrum ℂ ((boolPrincipal M b a).map Complex.ofReal) =
      spectrum ℂ (Mc.toSquareBlock b a) := by
    let s := boolFiber b a
    let e : Fin s.card ≃ {i // b i = a} := (s.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun i => by simp [s, boolFiber, Finset.mem_filter])
    have hre : reindex e.symm e.symm (M.toSquareBlock b a) = boolPrincipal M b a := rfl
    have hmap : (boolPrincipal M b a).map Complex.ofReal =
        reindex e.symm e.symm (Mc.toSquareBlock b a) := by
      unfold Mc
      rw [Matrix.map_toSquareBlock, reindex_map, hre]
    ext z
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, hmap,
      charpoly_reindex]
  have hρ (a : Bool) : realMatrixSpectralRadius (boolPrincipal M b a) =
      spectralRadius ℂ (Mc.toSquareBlock b a) := by
    rw [realMatrixSpectralRadius_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      hsame a]
  have hzero {a : Bool} (ha : a ∉ Finset.image b Finset.univ) :
      spectralRadius ℂ (Mc.toSquareBlock b a) = 0 := by
    haveI : IsEmpty {i : Fin n // b i = a} :=
      ⟨fun i => ha (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ i.1, i.2⟩)⟩
    exact spectrum.SpectralRadius.of_subsingleton _
  have hspec : spectrum ℂ Mc =
      ⋃ a : {a // a ∈ Finset.image b Finset.univ}, spectrum ℂ (Mc.toSquareBlock b a.1) := by
    ext z
    simp only [Set.mem_iUnion, Subtype.exists, mem_spectrum_iff_isRoot_charpoly, hMc.charpoly,
      Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨a, ha, hz⟩, fun ⟨a, ha, hz⟩ => ⟨a, ha, hz⟩⟩
  rw [realMatrixSpectralRadius_def, hρ false, hρ true, spectralRadius_eq_of_unital, hspec,
    iSup_iUnion]
  simp_rw [← spectralRadius_eq_of_unital, iSup_subtype]
  have hsup : (⨆ a, ⨆ (_ : a ∈ Finset.image b Finset.univ),
      spectralRadius ℂ (Mc.toSquareBlock b a)) =
      ⨆ a : Bool, spectralRadius ℂ (Mc.toSquareBlock b a) := by
    refine le_antisymm (iSup_le fun a => iSup_le fun _ =>
      le_iSup (fun c : Bool => spectralRadius ℂ (Mc.toSquareBlock b c)) a) ?_
    refine iSup_le fun a => ?_
    by_cases ha : a ∈ Finset.image b Finset.univ
    · exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    · rw [hzero ha]; exact bot_le
  rw [hsup, iSup_bool_eq, sup_comm]

private theorem exists_bool_block_of_no_path {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {s t : Fin n}
    (ht : ¬ Nonempty (@Quiver.Path (Fin n) (Matrix.toQuiver B) s t)) :
    ∃ b : Fin n → Bool, B.BlockTriangular b ∧ (∃ i, b i = false) ∧ (∃ i, b i = true) := by
  classical
  letI : Quiver (Fin n) := Matrix.toQuiver B
  let b : Fin n → Bool := fun k => if Nonempty (Quiver.Path s k) then true else false
  have hb (k : Fin n) : b k = true ↔ Nonempty (Quiver.Path s k) := by
    by_cases h : Nonempty (Quiver.Path s k)
    · simp [b, h]
    · simp [b, h]
  refine ⟨b, ?_, ⟨t, ?_⟩, ⟨s, ?_⟩⟩
  · intro i j hij
    have hlt : b j = false ∧ b i = true := by simpa [Bool.lt_iff] using hij
    have hnot : ¬ Nonempty (Quiver.Path s j) := by
      intro hp
      have := (hb j).2 hp
      simp [hlt.1] at this
    have hpos : ¬ 0 < B i j := by
      intro hpos
      obtain ⟨p⟩ := (hb i).1 hlt.2
      exact hnot ⟨p.cons ⟨hpos⟩⟩
    exact (le_antisymm (hB i j) (le_of_not_gt hpos)).symm
  · simp [b, ht]
  · exact (hb s).2 ⟨Quiver.Path.nil⟩

private theorem exists_jacobi_bool_cut {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hn : 2 ≤ n) (hred : ¬ B.IsIrreducible) :
    ∃ b : Fin n → Bool, B.BlockTriangular b ∧ (∃ i, b i = false) ∧ (∃ i, b i = true) := by
  letI : Quiver (Fin n) := Matrix.toQuiver B
  have hconn : ¬ @Quiver.IsSStronglyConnected (Fin n) (Matrix.toQuiver B) := fun h => hred ⟨hB, h⟩
  rw [Quiver.isSStronglyConnected_iff] at hconn
  push Not at hconn
  obtain ⟨s, t, hst⟩ := hconn
  by_cases hpath : Nonempty (Quiver.Path s t)
  · obtain ⟨p⟩ := hpath
    have hlen : p.length = 0 := Nat.eq_zero_of_le_zero (hst p)
    have hst' : s = t := Quiver.Path.eq_of_length_zero p hlen
    subst hst'
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hj⟩ := exists_ne s
    by_cases hsj : Nonempty (Quiver.Path s j)
    · by_cases hjs : Nonempty (Quiver.Path j s)
      · obtain ⟨psj⟩ := hsj
        obtain ⟨pjs⟩ := hjs
        have hpos : 0 < (psj.comp pjs).length := by
          rw [Quiver.Path.length_comp]
          have hsj0 : psj.length ≠ 0 := fun h0 => hj (Quiver.Path.eq_of_length_zero psj h0).symm
          have hjs0 : pjs.length ≠ 0 := fun h0 => hj (Quiver.Path.eq_of_length_zero pjs h0)
          omega
        exact False.elim (not_le_of_gt hpos (hst (psj.comp pjs)))
      · exact exists_bool_block_of_no_path hB hjs
    · exact exists_bool_block_of_no_path hB hsj
  · exact exists_bool_block_of_no_path hB hpath

private theorem blockTriangular_jacobi_parts {n : ℕ} {b : Fin n → Bool}
    {L U : Matrix (Fin n) (Fin n) ℝ} (hL0 : ∀ i j, 0 ≤ L i j) (hU0 : ∀ i j, 0 ≤ U i j)
    (hB : (L + U).BlockTriangular b) : L.BlockTriangular b ∧ U.BlockTriangular b := by
  have hzero {i j} (hij : b j < b i) : L i j = 0 ∧ U i j = 0 :=
    (add_eq_zero_iff_of_nonneg (hL0 i j) (hU0 i j)).mp (by simpa [Matrix.add_apply] using hB hij)
  exact ⟨fun i j hij => (hzero hij).1, fun i j hij => (hzero hij).2⟩

private theorem boolPrincipal_jacobi_parts {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) (b : Fin n → Bool) (a : Bool) :
    (∀ i j, i ≤ j → boolPrincipal L b a i j = 0) ∧
      (∀ i j, j ≤ i → boolPrincipal U b a i j = 0) ∧
        (∀ i j, 0 ≤ (boolPrincipal L b a + boolPrincipal U b a) i j) ∧
          ∀ i j, 0 ≤ boolPrincipal L b a i j := by
  obtain ⟨hL0, _⟩ := jacobi_parts_nonneg hL hU hB
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [boolPrincipal, Matrix.submatrix_apply] using
      hL _ _ (((boolFiber b a).orderEmbOfFin rfl).monotone hij)
  · simpa [boolPrincipal, Matrix.submatrix_apply] using
      hU _ _ (((boolFiber b a).orderEmbOfFin rfl).monotone hij)
  · simpa [boolPrincipal, Matrix.submatrix_apply, Matrix.add_apply] using hB _ _
  · simpa [boolPrincipal, Matrix.submatrix_apply] using hL0 _ _

private theorem boolPrincipal_gaussSeidel {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) {b : Fin n → Bool}
    (hBL : L.BlockTriangular b) (hBU : U.BlockTriangular b) (a : Bool) :
    boolPrincipal ((1 - L)⁻¹ * U) b a =
      (1 - boolPrincipal L b a)⁻¹ * boolPrincipal U b a := by
  obtain ⟨htri, -, -, hnn⟩ := boolPrincipal_jacobi_parts hL hU hB b a
  obtain ⟨hL0, -⟩ := jacobi_parts_nonneg hL hU hB
  have hBS : (∑ k ∈ Finset.range n, L ^ k).BlockTriangular b := by
    intro i j hij
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => hBL.pow k hij
  have hmn : (boolFiber b a).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (boolFiber b a)
  rw [(one_sub_strictLower_inv hL hL0).1,
    boolPrincipal_mul a (fun _ => hBS) (fun _ => hBU), boolPrincipal_sum_pow hBL a,
    sum_range_strictLower_pow htri hmn, ← (one_sub_strictLower_inv htri hnn).1]

/-- **Gap 5.7.** Stein--Rosenberg comparison of the Jacobi and Gauss--Seidel radii. -/
theorem stein_rosenberg {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) :
    let ρJ := realMatrixSpectralRadius (L + U)
    let ρGS := realMatrixSpectralRadius ((1 - L)⁻¹ * U)
    (ρGS = 0 ∧ ρJ = 0) ∨ (0 < ρGS ∧ ρGS < ρJ ∧ ρJ < 1) ∨
      (ρGS = 1 ∧ ρJ = 1) ∨ (1 < ρJ ∧ ρJ < ρGS) := by
  let P : ℕ → Prop := fun n => ∀ L U : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, i ≤ j → L i j = 0) → (∀ i j, j ≤ i → U i j = 0) →
      (∀ i j, 0 ≤ (L + U) i j) →
        steinRosenbergPair (realMatrixSpectralRadius ((1 - L)⁻¹ * U))
          (realMatrixSpectralRadius (L + U))
  dsimp
  refine Nat.strongRecOn (motive := P) n ?_ L U hL hU hB
  intro N ih L U hL hU hB
  cases N with
  | zero =>
    have hzero (M : Matrix (Fin 0) (Fin 0) ℝ) : realMatrixSpectralRadius M = 0 := by
      rw [realMatrixSpectralRadius_def]; exact spectrum.SpectralRadius.of_subsingleton _
    exact Or.inl ⟨hzero _, hzero _⟩
  | succ N =>
    cases N with
    | zero =>
      have hle (i j : Fin (0 + 1)) : i ≤ j := by
        rw [Fin.le_iff_val_le_val, Nat.lt_one_iff.mp i.isLt, Nat.lt_one_iff.mp j.isLt]
      have hLZ : L = 0 := by ext i j; exact hL i j (hle i j)
      have hUZ : U = 0 := by ext i j; exact hU i j (hle j i)
      rw [hLZ, hUZ, realMatrixSpectralRadius_def, realMatrixSpectralRadius_def]
      simp [sub_zero, inv_one, mul_zero, add_zero, Matrix.map_zero, spectrum.spectralRadius_zero]
      exact Or.inl ⟨rfl, rfl⟩
    | succ N =>
      by_cases hirr : (L + U).IsIrreducible
      · exact Or.inr (steinRosenberg_irreducible hL hU hB (by omega) hirr)
      · obtain ⟨b, hbB, hfalse, htrue⟩ := exists_jacobi_bool_cut hB (by omega) hirr
        obtain ⟨hL0, hU0⟩ := jacobi_parts_nonneg hL hU hB
        obtain ⟨hBL, hBU⟩ := blockTriangular_jacobi_parts hL0 hU0 hbB
        have hcard : (boolFiber b false).card + (boolFiber b true).card = N + 2 := by
          have hnot : (Finset.univ.filter fun i : Fin (N + 2) => ¬ b i = false) =
              boolFiber b true := by ext i; simp [boolFiber]
          simpa [boolFiber, hnot, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (N + 2))))
              (fun i => b i = false)
        have hlt1 : (boolFiber b false).card < N + 2 := by
          obtain ⟨i, hi⟩ := htrue
          have : 0 < (boolFiber b true).card := Finset.card_pos.mpr ⟨i, by simp [boolFiber, hi]⟩
          omega
        have hlt2 : (boolFiber b true).card < N + 2 := by
          obtain ⟨i, hi⟩ := hfalse
          have : 0 < (boolFiber b false).card := Finset.card_pos.mpr ⟨i, by simp [boolFiber, hi]⟩
          omega
        obtain ⟨hL1, hU1, hB1, -⟩ := boolPrincipal_jacobi_parts hL hU hB b false
        obtain ⟨hL2, hU2, hB2, -⟩ := boolPrincipal_jacobi_parts hL hU hB b true
        have h1 := ih (boolFiber b false).card hlt1 (boolPrincipal L b false)
          (boolPrincipal U b false) hL1 hU1 hB1
        have h2 := ih (boolFiber b true).card hlt2 (boolPrincipal L b true)
          (boolPrincipal U b true) hL2 hU2 hB2
        have hBH : ((1 - L)⁻¹ * U).BlockTriangular b := by
          rw [(one_sub_strictLower_inv hL hL0).1]
          refine BlockTriangular.mul ?_ hBU
          intro i j hij
          simp only [Matrix.sum_apply]
          exact Finset.sum_eq_zero fun k _ => hBL.pow k hij
        rw [realMatrixSpectralRadius_boolBlock hbB, realMatrixSpectralRadius_boolBlock hBH,
          boolPrincipal_gaussSeidel hL hU hB hBL hBU false,
          boolPrincipal_gaussSeidel hL hU hB hBL hBU true]
        exact steinRosenberg_max h1 h2

end NASC
