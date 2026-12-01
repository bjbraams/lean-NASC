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
# LU factorization and partial pivoting

Leading principal minors, pivoted LU and element growth during elimination.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

/-- `L U` is a factorization of `A` with `L` unit lower triangular and `U` upper triangular. -/
def IsLU {R : Type*} [CommRing R] {n : ℕ} (A L U : Matrix (Fin n) (Fin n) R) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A

/-- An LU factorization consists of the two triangularity conditions, the unit diagonal of
`L` and the product identity. -/
theorem isLU_iff {R : Type*} [CommRing R] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) R} :
    IsLU A L U ↔
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A := Iff.rfl

/-- A leading principal submatrix of an LU factorization is the product of the leading blocks. -/
theorem IsLU.submatrix_castLE {R : Type*} [CommRing R] {n k : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R} (h : IsLU A L U) (hk : k ≤ n) :
    IsLU (A.submatrix (Fin.castLE hk) (Fin.castLE hk))
      (L.submatrix (Fin.castLE hk) (Fin.castLE hk))
      (U.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  obtain ⟨hL, hdiag, hU, hmul⟩ := h; let e := Fin.castLEEmb hk
  have hsub : (L * U).submatrix e e = L.submatrix e e * U.submatrix e e := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_map Finset.univ e (fun a ↦ L (e i) a * U a (e j))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_; have hka : k ≤ a.val := by
      by_contra! hak; exact ha (Finset.mem_map.mpr ⟨⟨a.val, hak⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hia : e i < a := (Fin.is_lt i).trans_le hka
    simp only [hL (i := e i) (j := a) hia, zero_mul]
  refine ⟨fun _ _ hij => hL hij, fun i => hdiag (e i), fun _ _ hij => hU hij, ?_⟩
  dsimp only [e] at hsub; simp only [← Fin.coe_castLEEmb hk]; rw [← hsub, hmul]

/-- **Gap 3.1.** Leading principal determinants are products of the corresponding pivots. -/
theorem IsLU.det_submatrix_castLE {R : Type*} [CommRing R] {n k : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R} (h : IsLU A L U) (hk : k ≤ n) :
    (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  have hLU := h.submatrix_castLE hk
  rw [← hLU.2.2.2, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hLU.1,
    Matrix.det_of_isUpperTriangular hLU.2.2.1,
    Finset.prod_eq_one (fun i _ => hLU.2.1 i), one_mul]
  simp only [Matrix.submatrix_apply]

/-- The determinant of a matrix with an LU factorization is the determinant of `U`. -/
theorem IsLU.det_eq {R : Type*} [CommRing R] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) R}
    (h : IsLU A L U) : A.det = U.det := by
  rw [← h.2.2.2, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ h.1]
  simp only [h.2.1, Finset.prod_const_one, one_mul]

/-- A zero pivot strictly before the last index yields a second LU factorization. -/
private theorem exists_isLU_ne_of_diag_eq_zero {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {A L U : Matrix (Fin n) (Fin n) 𝕜} (h : IsLU A L U) {k : Fin n}
    (hk : U k k = 0) (hk' : k.val + 1 < n) :
    ∃ L' U' : Matrix (Fin n) (Fin n) 𝕜, IsLU A L' U' ∧ (L', U') ≠ (L, U) := by
  obtain ⟨hL, hdiag, hU, hmul⟩ := h; let k' : Fin n := ⟨k.val + 1, hk'⟩
  have hlt : k < k' := by simp [k', Fin.lt_def]
  have hle : k ≤ k' := hlt.le
  have hne : k' ≠ k := ne_of_gt hlt; let T : Matrix (Fin n) (Fin n) 𝕜 := transvection k' k 1
  let T' : Matrix (Fin n) (Fin n) 𝕜 := transvection k' k (-1); have hTtri : T.IsLowerTriangular :=
    blockTriangular_transvection (b := OrderDual.toDual) (i := k') (j := k) hle 1
  have hTdiag (a : Fin n) : T a a = 1 := by
    have hsingle : ¬ (k' = a ∧ k = a) := fun hsab => hne (hsab.1.trans hsab.2.symm)
    simp only [T, transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply_of_ne k' k (1 : 𝕜) a a hsingle, add_zero]
  have hUtri : (T' * U).IsUpperTriangular := by
    intro a b hab; by_cases ha : a = k'
    · subst ha
      rw [transvection_mul_apply_same k' k b (-1) U]; have hUb : U k' b = 0 := hU hab
      have hUk : U k b = 0 := by
        have hbval : b.val ≤ k.val := by
          have hval : b.val < k.val + 1 := by simpa [k', Fin.lt_def] using hab
          omega
        rcases lt_or_eq_of_le hbval with hbk | hbv
        · exact hU (Fin.lt_def.mpr hbk)
        · rw [Fin.ext hbv]; exact hk
      rw [hUb, hUk, mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne k' k a b ha (-1) U]
      exact hU hab
  have hTT : T * T' = 1 := by
    simp only [T, T', transvection_mul_transvection_same k' k hne, add_neg_cancel,
      transvection_zero]
  refine ⟨L * T, T' * U, ⟨hL.mul hTtri, ?_, hUtri, ?_⟩, ?_⟩
  · intro a
    rw [mul_apply_diag_of_isLowerTriangular hL hTtri, hdiag a, hTdiag a, mul_one]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T T' U, hTT, Matrix.one_mul, hmul]
  · intro hEq
    have hLT : (L * T) k' k = L k' k + 1 := by
      rw [mul_transvection_apply_same k' k k' (1 : 𝕜) L, hdiag k', mul_one]
    have hEq' : (L * T) k' k = L k' k :=
      congr_fun (congr_fun (congrArg Prod.fst hEq) k') k
    have hbad : L k' k + 1 = L k' k + 0 := by rw [add_zero]; exact hLT.symm.trans hEq'
    exact one_ne_zero (add_left_cancel hbad)

/-- Nonzero proper leading minors produce a unique LU factorization. -/
private theorem existsUnique_isLU_of_forall_det_ne_zero {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : ∀ (k : ℕ) (hk : k < n),
      (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) :
    ∃! LU : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜, IsLU A LU.1 LU.2 := by
  induction n with
  | zero =>
    refine ⟨(1, 1), ⟨fun i _ _ => Fin.elim0 i, fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i,
      by ext i j; exact Fin.elim0 i⟩, ?_⟩
    rintro ⟨L, U⟩ _; exact Prod.ext (by ext i j; exact Fin.elim0 i) (by ext i j; exact Fin.elim0 i)
  | succ n ih =>
    let B := A.submatrix Fin.castSucc Fin.castSucc
    have hcast : (Fin.castSucc : Fin n → Fin (n + 1)) = Fin.castLE (Nat.le_succ n) := by ext i; simp
    have hB : ∀ (k : ℕ) (hk : k < n),
        (B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
      intro k hk; have hk' : k < n + 1 := hk.trans (Nat.lt_succ_self n)
      have heq : B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) =
          A.submatrix (Fin.castLE hk'.le) (Fin.castLE hk'.le) := by
        ext i j; simp only [B, Matrix.submatrix_apply, hcast]; congr 1
      simpa [heq] using hA k hk'
    obtain ⟨⟨L1, U1⟩, hLU1, huniq1⟩ := ih B hB; have hBdet : B.det ≠ 0 := by
      have hk : n < n + 1 := Nat.lt_succ_self n
      have heq : B = A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) := by
        ext i j; simp only [B, Matrix.submatrix_apply, hcast]
      simpa [heq] using hA n hk
    have hLunit : IsUnit L1.det := by
      rw [Matrix.det_of_isLowerTriangular _ hLU1.1,
        Finset.prod_eq_one (fun i _ => hLU1.2.1 i)]
      exact isUnit_one
    have hUunit : IsUnit U1.det := isUnit_iff_ne_zero.mpr (hLU1.det_eq ▸ hBdet)
    let c : Fin n → 𝕜 := fun i => A i.castSucc (Fin.last n)
    let r : Fin n → 𝕜 := fun j => A (Fin.last n) j.castSucc; let v : Fin n → 𝕜 := L1⁻¹ *ᵥ c
    let mrow : Fin n → 𝕜 := r ᵥ* U1⁻¹; let sch : 𝕜 := A (Fin.last n) (Fin.last n) - mrow ⬝ᵥ v
    let Lbig : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      of fun i j => Fin.lastCases (Fin.lastCases (1 : 𝕜) mrow j)
        (fun i => Fin.lastCases 0 (fun j => L1 i j) j) i
    let Ubig : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      of fun i j => Fin.lastCases (Fin.lastCases sch (fun _ => (0 : 𝕜)) j)
        (fun i => Fin.lastCases (v i) (fun j => U1 i j) j) i
    have hLv : L1 *ᵥ v = c := by rw [mulVec_mulVec, mul_nonsing_inv _ hLunit, one_mulVec]
    have hmU : mrow ᵥ* U1 = r := by rw [vecMul_vecMul, nonsing_inv_mul _ hUunit, vecMul_one]
    have hLbig_cast (i j : Fin n) : Lbig i.castSucc j.castSucc = L1 i j := by
      simp only [Lbig, of_apply, Fin.lastCases_castSucc]
    have hLbig_col (i : Fin n) : Lbig i.castSucc (Fin.last n) = 0 := by
      simp only [Lbig, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hLbig_row (j : Fin n) : Lbig (Fin.last n) j.castSucc = mrow j := by
      simp only [Lbig, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hLbig_diag : Lbig (Fin.last n) (Fin.last n) = 1 := by
      simp only [Lbig, of_apply, Fin.lastCases_last]
    have hUbig_cast (i j : Fin n) : Ubig i.castSucc j.castSucc = U1 i j := by
      simp only [Ubig, of_apply, Fin.lastCases_castSucc]
    have hUbig_col (i : Fin n) : Ubig i.castSucc (Fin.last n) = v i := by
      simp only [Ubig, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hUbig_row (j : Fin n) : Ubig (Fin.last n) j.castSucc = 0 := by
      simp only [Ubig, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hUbig_diag : Ubig (Fin.last n) (Fin.last n) = sch := by
      simp only [Ubig, of_apply, Fin.lastCases_last]
    have hfac : IsLU A Lbig Ubig := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
          · rw [hLbig_cast]
            exact hLU1.1 (by simpa using hij)
          · exact hLbig_col i
        · exact absurd hij (not_lt_of_ge (Fin.le_last j))
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · rw [hLbig_cast]; exact hLU1.2.1 i
        · exact hLbig_diag
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
          · rw [hUbig_cast]
            exact hLU1.2.2.1 (by simpa using hij)
          · exact hUbig_row j
        · exact absurd hij (not_lt_of_ge (Fin.le_last i))
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
          · rw [hLbig_col, zero_mul, add_zero]
            have hsum : (∑ x : Fin n, Lbig i.castSucc x.castSucc *
                Ubig x.castSucc j.castSucc) = ∑ x, L1 i x * U1 x j := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [hLbig_cast, hUbig_cast]
            rw [hsum, ← Matrix.mul_apply, hLU1.2.2.2]; simp only [B, Matrix.submatrix_apply]
          · rw [hLbig_col, zero_mul, add_zero]
            have hsum : (∑ x : Fin n, Lbig i.castSucc x.castSucc *
                Ubig x.castSucc (Fin.last n)) = ∑ x, L1 i x * v x := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [hLbig_cast, hUbig_col]
            rw [hsum, ← mulVec_apply_eq_sum, hLv]
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
          · rw [hUbig_row, mul_zero, add_zero]
            have hsum : (∑ x : Fin n, Lbig (Fin.last n) x.castSucc *
                Ubig x.castSucc j.castSucc) = ∑ x, mrow x * U1 x j := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [hLbig_row, hUbig_cast]
            rw [hsum, ← vecMul_apply_eq_sum, hmU]
          · rw [hLbig_diag, one_mul, hUbig_diag]
            have hsum : (∑ x : Fin n, Lbig (Fin.last n) x.castSucc *
                Ubig x.castSucc (Fin.last n)) = ∑ x, mrow x * v x := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [hLbig_row, hUbig_col]
            rw [hsum]; have hdot : (∑ x : Fin n, mrow x * v x) = mrow ⬝ᵥ v := rfl
            rw [hdot]; dsimp only [sch]; ring
    refine ⟨(Lbig, Ubig), hfac, ?_⟩
    rintro ⟨L, U⟩ hLU
    have hlead : IsLU B (L.submatrix Fin.castSucc Fin.castSucc)
        (U.submatrix Fin.castSucc Fin.castSucc) := by
      simpa [B, hcast] using hLU.submatrix_castLE (Nat.le_succ n)
    have hpair := huniq1 ⟨_, _⟩ hlead
    have hL1 : L.submatrix Fin.castSucc Fin.castSucc = L1 := congrArg Prod.fst hpair
    have hU1 : U.submatrix Fin.castSucc Fin.castSucc = U1 := congrArg Prod.snd hpair
    have hLij (i j : Fin n) : (L, U).1 i.castSucc j.castSucc = L1 i j :=
      congr_fun (congr_fun hL1 i) j
    have hUij (i j : Fin n) : (L, U).2 i.castSucc j.castSucc = U1 i j :=
      congr_fun (congr_fun hU1 i) j
    have hvU (i : Fin n) : U i.castSucc (Fin.last n) = v i := by
      have hmulc : L1 *ᵥ (fun j => U j.castSucc (Fin.last n)) = c := by
        ext i; rw [mulVec_apply_eq_sum]
        have hprod := congr_fun (congr_fun hLU.2.2.2 i.castSucc) (Fin.last n)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hprod
        have hzero : (L, U).1 i.castSucc (Fin.last n) = 0 :=
          hLU.1 (Fin.castSucc_lt_last i)
        rw [hzero, zero_mul, add_zero] at hprod
        have hsum : (∑ x : Fin n, (L, U).1 i.castSucc x.castSucc *
            (L, U).2 x.castSucc (Fin.last n)) = ∑ x, L1 i x * U x.castSucc (Fin.last n) := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [hLij]
        rw [hsum] at hprod; exact hprod.trans (by dsimp only [c])
      exact congr_fun (mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det L1).mpr hLunit) (hmulc.trans hLv.symm)) i
    have hmL (j : Fin n) : L (Fin.last n) j.castSucc = mrow j := by
      have hmulr : (fun i => L (Fin.last n) i.castSucc) ᵥ* U1 = r := by
        ext j; rw [vecMul_apply_eq_sum]
        have hprod := congr_fun (congr_fun hLU.2.2.2 (Fin.last n)) j.castSucc
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hprod
        have hzero : (L, U).2 (Fin.last n) j.castSucc = 0 :=
          hLU.2.2.1 (Fin.castSucc_lt_last j)
        rw [hzero, mul_zero, add_zero] at hprod
        have hsum : (∑ x : Fin n, (L, U).1 (Fin.last n) x.castSucc *
            (L, U).2 x.castSucc j.castSucc) = ∑ x, L (Fin.last n) x.castSucc * U1 x j := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [hUij]
        rw [hsum] at hprod; exact hprod.trans (by dsimp only [r])
      exact congr_fun (vecMul_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det U1).mpr hUunit) (hmulr.trans hmU.symm)) j
    have hschU : U (Fin.last n) (Fin.last n) = sch := by
      have hprod := congr_fun (congr_fun hLU.2.2.2 (Fin.last n)) (Fin.last n)
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hLU.2.1 (Fin.last n), one_mul] at hprod
      have hdot : (∑ i : Fin n, L (Fin.last n) i.castSucc * U i.castSucc (Fin.last n)) =
          mrow ⬝ᵥ v := by
        rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [hmL i, hvU i]
      rw [hdot] at hprod; have hcomm : (L, U).2 (Fin.last n) (Fin.last n) + mrow ⬝ᵥ v =
          A (Fin.last n) (Fin.last n) := by simpa [add_comm] using hprod
      have hUeq : U (Fin.last n) (Fin.last n) =
          A (Fin.last n) (Fin.last n) - mrow ⬝ᵥ v := eq_sub_of_add_eq hcomm
      dsimp only [sch]; exact hUeq
    refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
    · dsimp only
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rw [hLbig_cast]; exact hLij i j
        · rw [hLbig_col]; exact hLU.1 (Fin.castSucc_lt_last i)
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rw [hLbig_row, hmL]
        · rw [hLbig_diag]; exact hLU.2.1 _
    · dsimp only
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rw [hUbig_cast]; exact hUij i j
        · rw [hUbig_col, hvU]
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rw [hUbig_row]; exact hLU.2.2.1 (Fin.castSucc_lt_last j)
        · rw [hUbig_diag, hschU]

/-- **Gap 3.1.** The proper leading principal minors characterize uniqueness of LU. -/
theorem existsUnique_isLU_iff {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∃! LU : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜, IsLU A LU.1 LU.2) ↔
      ∀ (k : ℕ) (hk : k < n),
        (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
  constructor
  · intro huniq k hk
    obtain ⟨⟨L, U⟩, hLU, honly⟩ := huniq; rw [hLU.det_submatrix_castLE hk.le]; intro hzero
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    have hlt : (Fin.castLE hk.le i).val + 1 < n := by
      simp only [Fin.val_castLE]; omega
    obtain ⟨L', U', hLU', hne⟩ :=
      exists_isLU_ne_of_diag_eq_zero hLU hi hlt
    exact hne (honly ⟨L', U'⟩ hLU')
  · exact existsUnique_isLU_of_forall_det_ne_zero A

/-- The permutation that fixes `0` and applies `q` on the successor coordinates. -/
private def tailPerm {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.mk (Fin.cases 0 fun i => (q i).succ) (Fin.cases 0 fun i => (q.symm i).succ)
    (fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Fin.cases_succ, Equiv.symm_apply_apply])
    (fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Fin.cases_succ, Equiv.apply_symm_apply])
@[simp] private lemma tailPerm_apply_zero {n : ℕ} (q : Equiv.Perm (Fin n)) :
    tailPerm q 0 = 0 := rfl
@[simp] private lemma tailPerm_apply_succ {n : ℕ} (q : Equiv.Perm (Fin n)) (i : Fin n) :
    tailPerm q i.succ = (q i).succ := rfl

/-- **Gap 3.2.** Row pivots give an LU factorization with multipliers bounded by one. Then
`U.det ≠ 0 ↔ A.det ≠ 0` by `IsLU.det_eq` and `Matrix.det_permute`. -/
theorem exists_isLU_permuted_norm_le_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ (p : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜),
      IsLU (A.submatrix p id) L U ∧ ∀ i j, j < i → ‖L i j‖ ≤ 1 := by
  induction n with
  | zero =>
    refine ⟨1, 1, 1, ⟨fun i _ _ => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i _ _ => Fin.elim0 i, by ext i j; exact Fin.elim0 i⟩, fun i _ _ => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖A i 0‖)
      Finset.univ_nonempty
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p0; let B := A.submatrix σ id
    have hmaxB (i : Fin (n + 1)) : ‖B i 0‖ ≤ ‖B 0 0‖ := by
      simpa [B, σ, Matrix.submatrix_apply, Equiv.swap_apply_left] using
        hp0 (σ i) (Finset.mem_univ _)
    let ℓ : Fin n → 𝕜 := fun i => B i.succ 0 / B 0 0; have hℓ (i : Fin n) : ‖ℓ i‖ ≤ 1 := by
      dsimp only [ℓ]; rw [norm_div]; by_cases h0 : ‖B 0 0‖ = 0
      · rw [h0, div_zero]; exact zero_le_one
      · exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr (hmaxB i.succ)
    have hcancel (i : Fin n) : ℓ i * B 0 0 = B i.succ 0 := by
      by_cases h0 : B 0 0 = 0
      · have hent : B i.succ 0 = 0 := norm_eq_zero.mp <| le_antisymm
          ((hmaxB i.succ).trans (by simp [h0])) (norm_nonneg _)
        simp [ℓ, h0, div_zero, hent]
      · simp [ℓ, div_mul_cancel₀ (B i.succ 0) h0]
    let S : Matrix (Fin n) (Fin n) 𝕜 :=
      of fun i j => B i.succ j.succ - ℓ i * B 0 j.succ
    obtain ⟨q, L', U', hLU', hnorm'⟩ := ih S; let p := σ * tailPerm q
    let Lbig : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      of fun i j => Fin.cases (Fin.cases (1 : 𝕜) (fun _ => 0) j)
        (fun i => Fin.cases (ℓ (q i)) (fun j => L' i j) j) i
    let Ubig : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      of fun i j => Fin.cases (B 0 j) (fun i => Fin.cases (0 : 𝕜) (fun j => U' i j) j) i
    have hL00 : Lbig 0 0 = 1 := by simp [Lbig, of_apply, Fin.cases_zero]
    have hL0s (j : Fin n) : Lbig 0 j.succ = 0 := by
      simp [Lbig, of_apply, Fin.cases_zero, Fin.cases_succ]
    have hLs0 (i : Fin n) : Lbig i.succ 0 = ℓ (q i) := by
      simp [Lbig, of_apply, Fin.cases_succ, Fin.cases_zero]
    have hLss (i j : Fin n) : Lbig i.succ j.succ = L' i j := by
      simp [Lbig, of_apply, Fin.cases_succ]
    have hU0 (j : Fin (n + 1)) : Ubig 0 j = B 0 j := by simp [Ubig, of_apply, Fin.cases_zero]
    have hUs0 (i : Fin n) : Ubig i.succ 0 = 0 := by
      simp [Ubig, of_apply, Fin.cases_succ, Fin.cases_zero]
    have hUss (i j : Fin n) : Ubig i.succ j.succ = U' i j := by
      simp [Ubig, of_apply, Fin.cases_succ]
    have hp0s (j : Fin (n + 1)) : A.submatrix p id 0 j = B 0 j := by
      simp [p, B, Matrix.submatrix_apply, Equiv.Perm.coe_mul, tailPerm_apply_zero]
    have hps (i : Fin n) (j : Fin (n + 1)) :
        A.submatrix p id i.succ j = B (q i).succ j := by
      simp [p, B, Matrix.submatrix_apply, Equiv.Perm.coe_mul, tailPerm_apply_succ]
    refine ⟨p, Lbig, Ubig, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact absurd hij (not_lt_of_ge (Fin.zero_le i))
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact hL0s j
        · rw [hLss]
          exact hLU'.1 (by simpa using hij)
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact hL00
      · rw [hLss]; exact hLU'.2.1 i
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact absurd hij (lt_irrefl _)
        · exact hUs0 i
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · rw [hUss]
          exact hLU'.2.2.1 (by simpa using hij)
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp [hL00, hU0, hL0s, hUs0, Finset.sum_const_zero]
          exact (hp0s 0).symm
        · simp [hL00, hU0, hL0s, Finset.sum_const_zero]
          exact (hp0s j.succ).symm
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp [hLs0, hU0, hUs0, mul_zero, Finset.sum_const_zero, hcancel (q i)]
          exact (hps i 0).symm
        · have hsum : (∑ k : Fin n, Lbig i.succ k.succ * Ubig k.succ j.succ) =
              (L' * U') i j := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [hLss, hUss]
          rw [hsum, hLU'.2.2.2, hLs0, hU0, hps]; simp [S, of_apply]
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact absurd hij (lt_irrefl _)
        · rw [hLs0]; exact hℓ (q i)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · rw [hLss]
          exact hnorm' _ _ (by simpa using hij)

/-- A pivot step swaps the chosen row with the pivot position and performs elimination in
the trailing block. A zero pivot leaves the trailing rows unchanged. -/
def partialPivotStep {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k p : Fin n) : Matrix (Fin n) (Fin n) 𝕜 :=
  let B := A.submatrix (Equiv.swap k p) id
  fun i j ↦ if k < i ∧ k ≤ j then B i j - B i k / B k k * B k j else B i j

/-- The entries of a pivot step, in terms of the matrix with rows `k` and `p` swapped. -/
theorem partialPivotStep_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k p i j : Fin n) :
    partialPivotStep A k p i j =
      let B := A.submatrix (Equiv.swap k p) id
      if k < i ∧ k ≤ j then B i j - B i k / B k k * B k j else B i j := (rfl)

/-- A sequence of exact partial-pivoting stages, including the initial and final matrices. -/
def IsPartialPivotElimination {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  B 0 = A ∧ ∀ (k : Fin n), ∃ p : Fin n, k ≤ p ∧
    (∀ i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc p k‖) ∧
    B k.succ = partialPivotStep (B k.castSucc) k p

/-- A partial-pivoting elimination starts at `A` and passes from each stage to the next by a
pivot step at a row of maximal magnitude in the active column. -/
theorem isPartialPivotElimination_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} :
    IsPartialPivotElimination A B ↔ B 0 = A ∧ ∀ (k : Fin n), ∃ p : Fin n, k ≤ p ∧
      (∀ i, k ≤ i → ‖B k.castSucc i k‖ ≤ ‖B k.castSucc p k‖) ∧
      B k.succ = partialPivotStep (B k.castSucc) k p := Iff.rfl

/-- **Gap 3.5.** Every entry grows by at most a factor of two per elimination stage, at every
stage including the final one. -/
theorem IsPartialPivotElimination.norm_entry_le_two_pow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}
    (h : IsPartialPivotElimination A B) {M : ℝ} (hM : ∀ i j, ‖A i j‖ ≤ M)
    (k : Fin (n + 1)) (i j : Fin n) :
    ‖B k i j‖ ≤ (2 : ℝ) ^ k.val * M := by
  have hbound (l : Fin (n + 1)) : ∀ i j, ‖B l i j‖ ≤ (2 : ℝ) ^ l.val * M := by
    induction l using Fin.induction with
    | zero => simpa only [h.1, Fin.val_zero, pow_zero, one_mul] using hM
    | succ l ih =>
      obtain ⟨p, _, hmax, hnext⟩ := h.2 l; intro i j; rw [hnext]
      let C := (B l.castSucc).submatrix (Equiv.swap l p) id
      have hC (a b : Fin n) : ‖C a b‖ ≤ 2 ^ l.val * M := ih (Equiv.swap l p a) b
      have hCn : 0 ≤ (2 : ℝ) ^ l.val * M := (norm_nonneg _).trans (hC i j)
      rw [Fin.val_succ, pow_succ]
      have hdouble : (2 : ℝ) ^ l.val * 2 * M = 2 ^ l.val * M + 2 ^ l.val * M := by ring
      rw [hdouble]; dsimp only [partialPivotStep]; split
      · rename_i hij
        have hdiv : ‖C i l / C l l‖ ≤ 1 := by
          rw [norm_div]; by_cases h0 : ‖C l l‖ = 0
          · rw [h0, div_zero]
            exact zero_le_one
          · refine (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr ?_
            have hswap : l ≤ Equiv.swap l p i := by
              by_cases hip : i = p
              · simp [hip]
              · rw [Equiv.swap_apply_of_ne_of_ne hij.1.ne' hip]
                exact hij.1.le
            simpa only [C, Matrix.submatrix_apply, Equiv.swap_apply_left, id_eq] using hmax _ hswap
        refine (norm_sub_le _ _).trans (add_le_add (hC i j) ?_)
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans
          (by simpa only [one_mul] using hC l j)
      · exact (hC i j).trans (le_add_of_nonneg_right hCn)
  exact hbound k i j

end NASC
