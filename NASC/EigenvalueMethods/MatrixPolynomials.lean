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
# Matrix polynomials

The determinant and kernel of the block companion pencil.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter Matrix Polynomial

/-- The block companion pencil, evaluated at `z`, of the matrix polynomial
`∑_{j ≤ d + 1} z ^ j D j` of degree at most `d + 1`: the first block row holds the
coefficients, with `z D (d + 1)` added in the last block column, and the other block rows
are `I` on the block diagonal and `-z I` on the block subdiagonal. -/
def blockCompanionPencil {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R :=
  fun (i, a) (j, b) ↦
    if i.val = 0 then D j.val a b + (if j.val = d then z * D (d + 1) a b else 0)
    else if a ≠ b then 0
    else if i = j then 1
    else if i.val = j.val + 1 then -z else 0

/-- The entries of the block companion pencil. -/
theorem blockCompanionPencil_apply {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (i j : Fin (d + 1)) (a b : Fin n) :
    blockCompanionPencil d D z (i, a) (j, b) =
      if i.val = 0 then D j.val a b + (if j.val = d then z * D (d + 1) a b else 0)
      else if a ≠ b then 0
      else if i = j then 1
      else if i.val = j.val + 1 then -z else 0 := (rfl)

/-- The lower rows of a block companion pencil encode the shift equations. -/
private theorem blockCompanionPencil_mulVec_succ {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (x : Fin (d + 1) × Fin n → R)
    (i : Fin d) (a : Fin n) :
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) =
      x (i.succ, a) - z * x (i.castSucc, a) := by
  have hentry (j : Fin (d + 1)) :
      (if i.succ = j then (1 : R) else if i.succ.val = j.val + 1 then -z else 0) *
        x (j, a) =
      (if j = i.succ then x (i.succ, a) else 0) -
        (if j = i.castSucc then z * x (i.castSucc, a) else 0) := by
    have h₁ : i.succ ≠ i.castSucc := by intro h; exact Nat.succ_ne_self _ (Fin.val_eq_of_eq h)
    have h₂ : i.succ.val = j.val + 1 ↔ j = i.castSucc := by
      simp only [Fin.val_succ, Nat.add_right_cancel_iff, Fin.ext_iff, Fin.val_castSucc, eq_comm]
    by_cases hs : j = i.succ
    · subst j
      simp [h₁]
    · by_cases hc : j = i.castSucc
      · subst j
        simp [h₁, Ne.symm h₁]
      · have heq : i.succ.val ≠ j.val + 1 := fun h ↦ hc (h₂.mp h)
        simp only [ite_eq_right (Ne.symm hs), ite_eq_right heq, ite_eq_right hs,
          ite_eq_right hc, zero_mul, sub_zero]
  calc
    (blockCompanionPencil d D z *ᵥ x) (i.succ, a) =
        ∑ j, ((if i.succ = j then 1 else if i.succ.val = j.val + 1 then -z else 0) *
          x (j, a)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a _ (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
      · simp only [blockCompanionPencil_apply, Fin.val_succ, Nat.succ_ne_zero, ite_false,
          ne_self_iff_false]
      · intro b _ hb
        simp [blockCompanionPencil_apply, Ne.symm hb]
    _ = _ := by
      simp only [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The leading row of the pencil evaluates the matrix polynomial on a lifted vector. -/
private theorem blockCompanionPencil_mulVec_zero {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) (v : Fin n → R) (a : Fin n) :
    (blockCompanionPencil d D z *ᵥ fun x ↦ z ^ x.1.val * v x.2) (0, a) =
      ((∑ j ∈ Finset.range (d + 2), z ^ j • D j) *ᵥ v) a := by
  have hentry (j : Fin (d + 1)) (b : Fin n) :
      blockCompanionPencil d D z (0, a) (j, b) * (z ^ j.val * v b) =
      z ^ j.val * (D j.val a b * v b) +
        (if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0) := by
    by_cases hj : j = Fin.last d
    · subst j
      simp only [blockCompanionPencil_apply, Fin.val_zero, ite_true, Fin.val_last, pow_succ]
      ring
    · have hj' : j.val ≠ d := by simpa only [Fin.ext_iff, Fin.val_last] using hj
      simp only [blockCompanionPencil_apply, Fin.val_zero, hj', hj, ite_true, ite_false,
        add_zero]
      ring
  calc
    (blockCompanionPencil d D z *ᵥ fun x ↦ z ^ x.1.val * v x.2) (0, a) =
        (∑ j : Fin (d + 1), z ^ j.val * (D j.val *ᵥ v) a) +
          z ^ (d + 1) * (D (d + 1) *ᵥ v) a := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hentry, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j : Fin (d + 1) ↦ fun b : Fin n ↦
          if j = Fin.last d then z ^ (d + 1) * (D (d + 1) a b * v b) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j * (D j *ᵥ v) a), ← Finset.sum_range_succ,
        Matrix.sum_mulVec]
      simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The nonleading principal part of the companion pencil is block lower triangular
with identity blocks. -/
private theorem det_blockCompanionPencil_submatrix_succ {R : Type*} [CommRing R] {d n : ℕ}
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    ((blockCompanionPencil d D z).submatrix
      (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
      (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))).det = 1 := by
  classical
  let B := (blockCompanionPencil d D z).submatrix
    (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
    (fun i : Fin d × Fin n ↦ (i.1.succ, i.2))
  let b (i : Fin d × Fin n) : (Fin d)ᵒᵈ := OrderDual.toDual i.1
  have hB : B.BlockTriangular b := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    have hij : i.val < j.val := h
    have hs : i.succ ≠ j.succ := fun he ↦ by
      have := Fin.val_eq_of_eq he
      simp only [Fin.val_succ] at this
      omega
    have hs' : i.val ≠ j.val + 1 := by omega
    simp [B, blockCompanionPencil_apply, hs, hs']
  rw [hB.det]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  suffices B.toSquareBlock b j = 1 by rw [this, Matrix.det_one]
  ext i k
  have h : i.1.1 = k.1.1 := i.2.trans k.2.symm
  have hk : i = k ↔ i.1.2 = k.1.2 := by
    constructor
    · exact fun he ↦ congrArg (fun t ↦ t.1.2) he
    · exact fun he ↦ Subtype.ext (Prod.ext h he)
  simp [B, Matrix.toSquareBlock_def, blockCompanionPencil_apply, h, Matrix.one_apply, hk]

/-- **Gap 4.19.** The determinant of the block companion pencil equals the polynomial
determinant, including the singular-polynomial case. -/
theorem det_blockCompanionPencil {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R) :
    (blockCompanionPencil d D z).det = (∑ j ∈ Finset.range (d + 2), z ^ j • D j).det := by
  classical
  let e : Fin n ⊕ (Fin d × Fin n) ≃ Fin (d + 1) × Fin n :=
    { toFun := Sum.elim (fun a ↦ (0, a)) (fun i ↦ (i.1.succ, i.2))
      invFun := fun i ↦ Fin.cases (.inl i.2) (fun k ↦ .inr (k, i.2)) i.1
      left_inv := by rintro (a | ⟨i, a⟩) <;> simp
      right_inv := by
        rintro ⟨i, a⟩
        induction i using Fin.cases <;> simp }
  let M := blockCompanionPencil d D z
  let S := M.submatrix e e
  let P := ∑ j ∈ Finset.range (d + 2), z ^ j • D j
  let delta (a : Fin n) : Fin n → R := Pi.single a 1
  let L : Matrix (Fin d × Fin n) (Fin n) R :=
    fun i a ↦ z ^ i.1.succ.val * delta a i.2
  let T : Matrix (Fin n ⊕ (Fin d × Fin n)) (Fin n ⊕ (Fin d × Fin n)) R :=
    fromBlocks 1 0 L 1
  have hT : T.det = 1 := by
    simp [T]
  have hcol (i : Fin n ⊕ (Fin d × Fin n)) (a : Fin n) :
      T i (.inl a) = z ^ (e i).1.val * delta a (e i).2 := by
    cases i with
    | inl b =>
      simp only [T, e, Equiv.coe_fn_mk, Sum.elim_inl, fromBlocks_apply₁₁,
        Fin.val_zero, pow_zero, one_mul, delta, Pi.single_apply, Matrix.one_apply, eq_comm]
    | inr b => rfl
  have hSTcol (i : Fin n ⊕ (Fin d × Fin n)) (a : Fin n) :
      (S * T) i (.inl a) =
        (M *ᵥ fun j ↦ z ^ j.1.val * delta a j.2) (e i) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
    simp only [S, Matrix.submatrix_apply, hcol]
  have h₁₁ : (S * T).toBlocks₁₁ = P := by
    ext a b
    dsimp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    rw [hSTcol]
    dsimp only [M, P, e, Equiv.coe_fn_mk, Sum.elim_inl]
    rw [blockCompanionPencil_mulVec_zero]
    dsimp only [delta]
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have h₂₁ : (S * T).toBlocks₂₁ = 0 := by
    ext p b
    rcases p with ⟨i, a⟩
    dsimp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    rw [hSTcol]
    dsimp only [M, e, Equiv.coe_fn_mk, Sum.elim_inr]
    rw [blockCompanionPencil_mulVec_succ, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  have h₂₂ : (S * T).toBlocks₂₂ = S.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    simp [T, Matrix.fromBlocks_multiply]
  have hS : S.toBlocks₂₂.det = 1 := det_blockCompanionPencil_submatrix_succ D z
  rw [← Matrix.det_submatrix_equiv_self e M, ← mul_one S.det, ← hT, ← Matrix.det_mul,
    ← Matrix.fromBlocks_toBlocks (S * T), h₁₁, h₂₁, h₂₂, Matrix.det_fromBlocks_zero₂₁,
    hS, mul_one]

/-- **Gap 4.19.** Kernel vectors of the pencil are exactly lifted polynomial kernel vectors. -/
theorem blockCompanionPencil_mulVec_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (D : ℕ → Matrix (Fin n) (Fin n) R) (z : R)
    (x : Fin (d + 1) × Fin n → R) :
    blockCompanionPencil d D z *ᵥ x = 0 ↔
      ∃ v : Fin n → R, (∑ j ∈ Finset.range (d + 2), z ^ j • D j) *ᵥ v = 0 ∧
        ∀ i a, x (i, a) = z ^ i.val * v a := by
  constructor
  · intro h
    let v (a : Fin n) := x (0, a)
    have hlift (i : Fin (d + 1)) (a : Fin n) : x (i, a) = z ^ i.val * v a := by
      induction i using Fin.induction with
      | zero => simp [v]
      | succ i ih =>
        have hrow := congrFun h (i.succ, a)
        rw [blockCompanionPencil_mulVec_succ, Pi.zero_apply, sub_eq_zero] at hrow
        rw [hrow, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
    have hx : x = fun p ↦ z ^ p.1.val * v p.2 := funext fun (i, a) ↦ hlift i a
    refine ⟨v, funext fun a ↦ ?_, hlift⟩
    have hrow := congrFun h (0, a)
    rw [hx, blockCompanionPencil_mulVec_zero] at hrow
    exact hrow
  · rintro ⟨v, hv, hlift⟩
    have hx : x = fun p ↦ z ^ p.1.val * v p.2 := funext fun (i, a) ↦ hlift i a
    ext ⟨i, a⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [hx, blockCompanionPencil_mulVec_zero, hv]
      rfl
    · rw [blockCompanionPencil_mulVec_succ, hlift, hlift, Fin.val_succ, Fin.val_castSucc,
        pow_succ', mul_assoc, sub_self, Pi.zero_apply]

end NASC
