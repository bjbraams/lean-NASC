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
# Direct methods

LU, Cholesky and QR factorizations, exact partial pivoting and rounded elimination, Householder
error accumulation, normal equations, iterative refinement and elimination graphs. Gap numbers
refer to section 3 of `GAPS.md`. The least-squares proofs use Mathlib's adjoint criterion for a
residual minimizer. Thin QR uses TauCeti's Cholesky factorization and triangular unitary
uniqueness.

## Notation

* `u` is the unit roundoff and `γₙ = roundingGamma u n`, as in `NASC.FloatingPoint`.
* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`. The Householder accumulation uses the Frobenius norm.
  Positivity of an `RCLike` scalar uses `ComplexOrder`.

## Main definitions

* `IsLU`, `partialPivotStep`, `IsPartialPivotElimination`, `IsRoundedElimination`,
  `IsRoundedCholesky`, `eliminateVertex`, `eliminateVertices`.

## Main results

* `existsUnique_isLU_iff`, `IsLU.det_submatrix_castLE`, `IsLU.det_eq`: existence, uniqueness
  and pivots of the LU factorization.
* `exists_isLU_permuted_norm_le_one`: LU with partial pivoting.
* `IsPartialPivotElimination.norm_entry_le_two_pow`: growth by at most two per stage.
* `IsRoundedElimination.abs_residual_le`, `IsRoundedCholesky.abs_residual_le`: componentwise
  backward error of rounded elimination and Cholesky.
* `exists_unitary_mul_upperTrapezoidal`, `existsUnique_thinQR`: full and thin QR.
* `exists_orthogonal_mul_of_householder_step_bound`: accumulation of Householder errors.
* `minimizesLeastSquares_iff_normalEquation`, `minimizesLeastSquares_iff_of_thinQR`.
* `limsup_le_div_one_sub_of_le_mul_add`, `limsup_norm_le_of_refinement_bound`: the error floor
  of iterative refinement.
* `eliminateVertices_adj_iff_exists_walk`: the fill-path theorem.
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

/-- **Gap 3.9.** Full QR factorization of a matrix of any shape, including rank-deficient
input. -/
theorem exists_unitary_mul_upperTrapezoidal {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜),
      Q ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
        (∀ i j, j.val < i.val → R i j = 0) ∧ Q * R = A := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜; let g := EuclideanSpace.basisFun (Fin n) 𝕜
  let f (j : Fin m) := if h : j.val < n then A.toEuclideanLin (g ⟨j.val, h⟩) else 0
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let u := LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin m))
  let Q := u.toMatrix q.toBasis e.toBasis; let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨Q, R, u.toMatrix_mem_unitaryGroup q e, ?_, ?_⟩
  · intro i j hij
    have hj : j.val < m := hij.trans i.isLt; let j' : Fin m := ⟨j.val, hj⟩
    have hf : f j' = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]; rfl
    rw [hR, ← hf]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f (hij : j' < i)
  · have hQ : Q = LinearMap.toMatrix q.toBasis e.toBasis LinearMap.id := rfl
    rw [hQ, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- An upper triangular matrix with nonzero diagonal is invertible. -/
private theorem isUnit_det_of_isUpperTriangular {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.IsUpperTriangular) (hd : ∀ i, R i i ≠ 0) :
    IsUnit R.det := by
  rw [det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- Upper triangular factors with positive diagonal have unique products with isometric columns. -/
private theorem thinQR_unique {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {Q Q' : Matrix (Fin m) (Fin n) 𝕜} {R R' : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Qᴴ * Q = 1) (hQ' : Q'ᴴ * Q' = 1) (hR : R.IsUpperTriangular)
    (hR' : R'.IsUpperTriangular) (hp : ∀ i, 0 < R i i) (hp' : ∀ i, 0 < R' i i)
    (h : Q' * R' = Q * R) : Q' = Q ∧ R' = R := by
  have hd := isUnit_det_of_isUpperTriangular hR (fun i ↦ (hp i).ne')
  let : Invertible R := Matrix.invertibleOfIsUnitDet R hd; let W := R' * R⁻¹
  have hWq : Q' * W = Q := by
    have hW : W = R' * R⁻¹ := rfl
    rw [hW, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  have hWu : W ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    calc
      Wᴴ * W = (Q' * W)ᴴ * (Q' * W) := by
        have hc : (Q' * W)ᴴ = Wᴴ * Q'ᴴ := conjTranspose_mul _ _
        rw [hc, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Q'ᴴ, hQ', Matrix.one_mul]
      _ = 1 := by rw [hWq, hQ]
  have hir : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  have hwp (i : Fin n) : 0 < W i i := by
    have hdiag : W i i = R' i i * R⁻¹ i i :=
      Matrix.mul_apply_diag_of_isUpperTriangular hR' hir i
    have heq : R⁻¹ i i = (R i i)⁻¹ :=
      eq_inv_of_mul_eq_one_left (Matrix.inv_apply_diag_mul_of_isUpperTriangular hR i)
    rw [hdiag, heq]; exact mul_pos (hp' i) (RCLike.inv_pos_of_pos (hp i))
  -- TauCeti's upper triangular unitary uniqueness applies to the change of factor.
  have hw : W = 1 :=
    Matrix.IsUpperTriangular.eq_one_of_mem_unitaryGroup (M := W) (hR'.mul hir) hWu hwp
  refine ⟨by simpa only [hw, Matrix.mul_one] using hWq, ?_⟩
  calc
    R' = W * R := by
      have hW : W = R' * R⁻¹ := rfl
      rw [hW, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    _ = R := by rw [hw, Matrix.one_mul]

/-- **Gap 3.9.** The thin QR factorization with positive diagonal is unique at full rank. -/
theorem existsUnique_thinQR {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : Function.Injective A.toEuclideanLin) :
    ∃! QR : Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      QR.1ᴴ * QR.1 = 1 ∧ QR.2.IsUpperTriangular ∧
      (∀ i, 0 < QR.2 i i) ∧ QR.1 * QR.2 = A := by
  have hmul : Function.Injective A.mulVec := by
    intro x y h
    have hxy : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) :=
      congrArg (WithLp.toLp 2) h
    exact congrArg WithLp.ofLp (hA hxy)
  -- TauCeti's Cholesky factor gives the positive diagonal and normalizes the column Gram matrix.
  have hGram := Matrix.PosDef.conjTranspose_mul_self A hmul
  obtain ⟨R, hRt, hRp, hR⟩ := hGram.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hd := isUnit_det_of_isUpperTriangular hRt (fun i ↦ (hRp i).ne'); let Q := A * R⁻¹
  have hQ : Qᴴ * Q = 1 := calc
    Qᴴ * Q = (R⁻¹)ᴴ * (Aᴴ * A) * R⁻¹ := by simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
    _ = (R * R⁻¹)ᴴ * (R * R⁻¹) := by
      simp only [← hR, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hd, conjTranspose_one, Matrix.one_mul]
  have hQR : Q * R = A := by
    have hQc : Q = A * R⁻¹ := rfl
    rw [hQc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  refine ⟨(Q, R), ⟨hQ, hRt, hRp, hQR⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨hQ', hRt', hRp', hQR'⟩
  have ⟨hq, hr⟩ := thinQR_unique hQ hQ' hRt hRt' hRp hRp' (hQR'.trans hQR.symm)
  exact Prod.ext hq hr

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- The squared Frobenius norm of a real matrix is the sum of its squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The trace of the column Gram matrix is the squared Frobenius norm. -/
theorem trace_transpose_mul_eq_frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (Aᵀ * A).trace = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  exact Finset.sum_comm

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_of_transpose_mul_eq_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (hQ : Qᵀ * Q = 1) : ‖Q * B‖ = ‖B‖ := by
  have he : ‖Q * B‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [← trace_transpose_mul_eq_frobenius_norm_sq, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, trace_transpose_mul_eq_frobenius_norm_sq]
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.ge)

/-- The product of the inverse updates returns a perturbed orthogonal iteration to
its initial frame, with multiplicative accumulation of its relative local errors. -/
theorem exists_frobenius_norm_mul_sub_le_of_orthogonal_step {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {k : ℕ}
    (B : Fin (k + 1) → Matrix ι κ ℝ) (H : Fin k → Matrix ι ι ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hH : ∀ i, (H i)ᵀ * H i = 1)
    (hstep : ∀ i, ‖B i.succ - H i * B i.castSucc‖ ≤ η * ‖B i.castSucc‖) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧
      ‖Q * B (Fin.last k) - B 0‖ ≤ ((1 + η) ^ k - 1) * ‖B 0‖ := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    let B' (i : Fin (k + 1)) := B i.castSucc; let H' (i : Fin k) := H i.castSucc
    obtain ⟨Q, hQ, herr⟩ := ih B' H' (fun i ↦ hH i.castSucc) fun i ↦ by
      simpa only [B', H', Fin.castSucc_succ] using hstep i.castSucc
    let j := Fin.last k; let P := Q * (H j)ᵀ; have hP : Pᵀ * P = 1 := by
      have hright : H j * (H j)ᵀ = 1 := mul_eq_one_comm.mp (hH j)
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, hright]
    have hcopy₀ : B' 0 = B 0 := rfl; have hcopy₁ : B' (Fin.last k) = B j.castSucc := rfl
    rw [hcopy₀, hcopy₁] at herr; have hprev : ‖B j.castSucc‖ ≤ (1 + η) ^ k * ‖B 0‖ := by
      calc
        _ = ‖Q * B j.castSucc‖ := (frobenius_norm_mul_of_transpose_mul_eq_one Q _ hQ).symm
        _ ≤ ‖Q * B j.castSucc - B 0‖ + ‖B 0‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith only [herr]
    have hbalance : P * B j.succ - B 0 =
        P * (B j.succ - H j * B j.castSucc) + (Q * B j.castSucc - B 0) := by
      have hc : P * (H j * B j.castSucc) = Q * B j.castSucc := by
        dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H j)ᵀ, hH j, Matrix.one_mul]
      rw [Matrix.mul_sub, hc]; abel
    refine ⟨P, hP, ?_⟩; have hj : j.succ = Fin.last (k + 1) := Fin.succ_last k; rw [← hj, hbalance]
    calc
      _ ≤ ‖P * (B j.succ - H j * B j.castSucc)‖ + ‖Q * B j.castSucc - B 0‖ := norm_add_le _ _
      _ ≤ η * ‖B j.castSucc‖ + ((1 + η) ^ k - 1) * ‖B 0‖ := by
        rw [frobenius_norm_mul_of_transpose_mul_eq_one P _ hP]; exact add_le_add (hstep j) herr
      _ ≤ ((1 + η) ^ (k + 1) - 1) * ‖B 0‖ := by
        have hs := mul_le_mul_of_nonneg_left hprev hη; rw [pow_succ]; linarith only [hs]

/-- The reflection with unit normal vector is orthogonal. -/
theorem transpose_mul_householder_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    ((1 : Matrix ι ι ℝ) - 2 • Matrix.vecMulVec v v)ᵀ * (1 - 2 • Matrix.vecMulVec v v) = 1 := by
  let P := Matrix.vecMulVec v v; have hs : Pᵀ = P := by
    ext i j; exact mul_comm (v j) (v i)
  have hp : P * P = P := by
    ext i j
    calc
      (P * P) i j = v i * (∑ a, v a ^ 2) * v j := by
        simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ ↦ by ring)
      _ = P i j := by rw [h, mul_one]; rfl
  -- Naming the rank-one matrix lets the idempotence relation simplify the expansion.
  change ((1 : Matrix ι ι ℝ) - 2 • P)ᵀ * (1 - 2 • P) = 1
  simp only [two_nsmul, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hs,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hp]
  abel

/-- **Gap 3.10.** Accumulation of local normwise backward errors in a sequence of
orthogonal Householder updates. The input per-stage bound is relative to the current block. -/
theorem exists_orthogonal_mul_of_householder_step_bound {m n k : ℕ}
    (B : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → Fin m → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hv : ∀ i, ∑ j, v i j ^ 2 = 1)
    (hstep : ∀ i : Fin k,
      let H : Matrix (Fin m) (Fin m) ℝ := 1 - 2 • (Matrix.vecMulVec (v i) (v i))
      ∑ j, ∑ l, (B i.succ j l - (H * B i.castSucc) j l) ^ 2 ≤
        η ^ 2 * ∑ j, ∑ l, (B i.castSucc j l) ^ 2) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, Qᵀ * Q = 1 ∧
      ∑ j, ∑ l, ((Q * B (Fin.last k)) j l - B 0 j l) ^ 2 ≤
        ((1 + η) ^ k - 1) ^ 2 * ∑ j, ∑ l, (B 0 j l) ^ 2 := by
  let H (i : Fin k) := 1 - 2 • Matrix.vecMulVec (v i) (v i)
  have hH (i : Fin k) := transpose_mul_householder_eq_one (v i) (hv i)
  have hs (i : Fin k) : ‖B i.succ - H i * B i.castSucc‖ ≤ η * ‖B i.castSucc‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hη (norm_nonneg _))
    simpa only [mul_pow, frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply] using hstep i
  obtain ⟨Q, hQ, hB⟩ := exists_frobenius_norm_mul_sub_le_of_orthogonal_step B H hη hH hs
  refine ⟨Q, hQ, ?_⟩; simpa only [mul_pow, frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply] using
    pow_le_pow_left₀ (norm_nonneg _) hB 2

end Frobenius

/-- **Gap 3.11.** Euclidean least-squares minimizers are exactly the solutions of the
matrix normal equations. -/
theorem minimizesLeastSquares_iff_normalEquation {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin m))
    (x : EuclideanSpace 𝕜 (Fin n)) :
    MinimizesLeastSquares A b x ↔
      (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin b := by
  rw [minimizesLeastSquares_iff]
  have h := ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero
    A.toEuclideanLin.toContinuousLinearMap b x
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  have h' : (∀ y, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖) ↔
      Aᴴ.toEuclideanLin (b - A.toEuclideanLin x) = 0 := h
  rw [map_sub, sub_eq_zero] at h'; rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, eq_comm]
  exact h'

/-- **Gap 3.11.** A thin QR factorization reduces least squares to a triangular solve. -/
theorem minimizesLeastSquares_iff_of_thinQR {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A Q : Matrix (Fin m) (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}
    {b : EuclideanSpace 𝕜 (Fin m)} {x : EuclideanSpace 𝕜 (Fin n)}
    (hA : Q * R = A) (hQ : Qᴴ * Q = 1) (hR : R.det ≠ 0) :
    MinimizesLeastSquares A b x ↔ x = (R⁻¹).toEuclideanLin (Qᴴ.toEuclideanLin b) := by
  rw [minimizesLeastSquares_iff_normalEquation, ← hA, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (Rᴴ) Qᴴ (Q * R), ← Matrix.mul_assoc Qᴴ Q R, hQ, one_mul,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply]
  have hU : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hinv (S : Matrix (Fin n) (Fin n) 𝕜) (hS : IsUnit S.det) (v : EuclideanSpace 𝕜 (Fin n)) :
      (S⁻¹).toEuclideanLin (S.toEuclideanLin v) = v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul S hS,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hconj : IsUnit Rᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]; exact star_ne_zero.mpr hR
  have hinj : Function.Injective (Rᴴ.toEuclideanLin) :=
    Function.LeftInverse.injective (hinv _ hconj)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (hinv R hU x).symm.trans (congrArg (R⁻¹).toEuclideanLin (hinj h))
  · subst x
    rw [← LinearMap.comp_apply R.toEuclideanLin (R⁻¹).toEuclideanLin,
      ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv R hU, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- **Gap 3.14.** A nonnegative sequence with `aᵢ₊₁ ≤ q aᵢ + c` and `0 ≤ q < 1` has
`limsup aᵢ ≤ c / (1 - q)`. The hypothesis `0 ≤ q` is needed: `q = -1`, `c = 1` and the
sequence `1, 0, 1, 0, …` give limsup `1 > 1 / 2`. -/
theorem limsup_le_div_one_sub_of_le_mul_add (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {q c : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (h : ∀ i, a (i + 1) ≤ q * a i + c) :
    Filter.limsup a Filter.atTop ≤ c / (1 - q) := by
  let d := c / (1 - q); have hqd : q * d + c = d := by
    dsimp only [d]; have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq'); field_simp; ring
  have hbound (i : ℕ) : a i ≤ q ^ i * (a 0 - d) + d := by
    induction i with
    | zero => simp only [pow_zero, one_mul, sub_add_cancel, le_refl]
    | succ i ih =>
      calc
        _ ≤ q * a i + c := h i
        _ ≤ q * (q ^ i * (a 0 - d) + d) + c := add_le_add_left (mul_le_mul_of_nonneg_left ih hq) c
        _ = _ := by rw [pow_succ]; nlinarith only [hqd]
  have hlim : Filter.Tendsto (fun i : ℕ ↦ q ^ i * (a 0 - d) + d) Filter.atTop (nhds d) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (a 0 - d)).add_const d
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop ha
  · exact (hlim.eventually_le_const hb).mono fun i hi ↦ (hbound i).trans hi

/-- **Gap 3.14.** A uniform contraction bound and a bounded perturbation give the
limiting error floor for iterative refinement. -/
theorem limsup_norm_le_of_refinement_bound {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) {q c : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ i, ‖x (i + 1) - x₀‖ ≤ q * ‖x i - x₀‖ + c) :
    Filter.limsup (fun i ↦ ‖x i - x₀‖) Filter.atTop ≤ c / (1 - q) :=
  limsup_le_div_one_sub_of_le_mul_add _ (fun _ ↦ norm_nonneg _) hq hq' h

/-- An elimination graph on the same vertices after making a vertex's neighbors a clique
and isolating that vertex. -/
def eliminateVertex {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j)
  symm := by
    constructor; intro i j h; obtain ⟨hij, hiv, hjv, h⟩ := h
    exact ⟨hij.symm, hjv, hiv, h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- After eliminating `v`, two distinct vertices other than `v` are adjacent when they were
adjacent or both were adjacent to `v`. -/
theorem eliminateVertex_adj {V : Type*} {G : SimpleGraph V} {v i j : V} :
    (eliminateVertex G v).Adj i j ↔
      i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ (G.Adj i j ∨ G.Adj i v ∧ G.Adj v j) := Iff.rfl

/-- Eliminate the vertices in an ordered list from a graph. -/
def eliminateVertices {V : Type*} (G : SimpleGraph V) (vs : List V) : SimpleGraph V :=
  vs.foldl eliminateVertex G

/-- Eliminating no vertex leaves the graph unchanged. -/
@[simp]
theorem eliminateVertices_nil {V : Type*} (G : SimpleGraph V) : eliminateVertices G [] = G :=
  (rfl)

/-- Eliminating `v :: vs` eliminates `v` first and then the vertices of `vs` in order. -/
@[simp]
theorem eliminateVertices_cons {V : Type*} (G : SimpleGraph V) (v : V) (vs : List V) :
    eliminateVertices G (v :: vs) = eliminateVertices (eliminateVertex G v) vs := (rfl)

/-- Expanding the edges of an elimination-graph walk inserts only the eliminated vertex. -/
private theorem exists_walk_of_eliminateVertex_walk {V : Type*} {G : SimpleGraph V} {v i j : V}
    (w : (eliminateVertex G v).Walk i j) :
    ∃ u : G.Walk i j, ∀ a ∈ u.support, a = v ∨ a ∈ w.support := by
  induction w with
  | nil => exact ⟨.nil, fun _ h ↦ Or.inr h⟩
  | @cons i k j h w ih =>
    obtain ⟨u, hu⟩ := ih; rcases (eliminateVertex_adj.mp h).2.2.2 with hG | ⟨hiv, hvk⟩
    · refine ⟨u.cons hG, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)
    · refine ⟨(u.cons hvk).cons hiv, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact (hu a ha).imp_right (List.mem_cons_of_mem _)

/-- A walk whose endpoints survive elimination can be shortened to avoid the eliminated vertex. -/
private theorem exists_eliminateVertex_walk_of_walk {V : Type*} {G : SimpleGraph V}
    {v i j : V} (w : G.Walk i j) (hi : i ≠ v) (hj : j ≠ v) :
    ∃ u : (eliminateVertex G v).Walk i j, u.support ⊆ w.support := by
  classical
  suffices h : ∀ N : ℕ, ∀ {a b : V} (p : G.Walk a b), a ≠ v → b ≠ v →
      p.length ≤ N → ∃ u : (eliminateVertex G v).Walk a b, u.support ⊆ p.support by
    exact h w.length w hi hj le_rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro i j w hi hj hlen; cases w with
    | nil => exact ⟨.nil, List.Subset.refl _⟩
    | @cons i k j hik w =>
      by_cases hk : k = v
      · subst k
        cases w with
        | nil => exact (hj rfl).elim
        | @cons k l j hkl w =>
          have hshort : w.length < N := by
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          obtain ⟨u, hu⟩ := ih w.length hshort w hkl.ne.symm hj le_rfl; by_cases hil : i = l
          · subst l
            exact ⟨u, fun _ ha ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))⟩
          · have he : (eliminateVertex G v).Adj i l :=
              eliminateVertex_adj.mpr ⟨hil, hi, hkl.ne.symm, Or.inr ⟨hik, hkl⟩⟩
            refine ⟨u.cons he, fun a ha ↦ ?_⟩; rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu ha))
      · have hshort : w.length < N := by
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        obtain ⟨u, hu⟩ := ih w.length hshort w hk hj le_rfl
        have he : (eliminateVertex G v).Adj i k :=
          eliminateVertex_adj.mpr ⟨hik.ne, hi, hk, Or.inl hik⟩
        refine ⟨u.cons he, fun a ha ↦ ?_⟩; rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hu ha)

/-- An eliminated vertex cannot occur along a walk starting at a surviving vertex. -/
private theorem ne_of_mem_eliminateVertex_walk {V : Type*} {G : SimpleGraph V}
    {v i j a : V} (w : (eliminateVertex G v).Walk i j) (hi : i ≠ v)
    (ha : a ∈ w.support) : a ≠ v := by
  induction w with
  | nil => exact fun h ↦ hi ((List.mem_singleton.mp ha).symm.trans h)
  | @cons s k t h w ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hi
    · exact ih (eliminateVertex_adj.mp h).2.2.1 hm

/-- **Gap 3.15.** The fill-path characterization after eliminating a list of vertices.
The walk formulation allows loop removal without changing the surviving endpoints. -/
theorem eliminateVertices_adj_iff_exists_walk {V : Type*} (G : SimpleGraph V)
    (vs : List V) {i j : V} (hij : i ≠ j) (hi : i ∉ vs) (hj : j ∉ vs) :
    (eliminateVertices G vs).Adj i j ↔
      ∃ w : G.Walk i j, ∀ v ∈ w.support, v = i ∨ v = j ∨ v ∈ vs := by
  induction vs generalizing G with
  | nil =>
    rw [eliminateVertices_nil]; refine ⟨fun h ↦ ⟨h.toWalk, ?_⟩, ?_⟩
    · simp [SimpleGraph.Walk.support]
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact (hij rfl).elim
      | @cons i k j h w =>
        have hk := hw k (List.mem_cons_of_mem _ w.start_mem_support); rcases hk with he | he | he
        · exact (h.ne he.symm).elim
        · exact he ▸ h
        · exact (List.not_mem_nil he).elim
  | cons v vs ih =>
    have hi' : i ≠ v := fun h ↦ hi (List.mem_cons.mpr (Or.inl h))
    have hj' : j ≠ v := fun h ↦ hj (List.mem_cons.mpr (Or.inl h)); rw [eliminateVertices_cons,
      ih (eliminateVertex G v) (fun h ↦ hi (List.mem_cons_of_mem _ h))
        (fun h ↦ hj (List.mem_cons_of_mem _ h))]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_walk_of_eliminateVertex_walk w; refine ⟨u, fun a ha ↦ ?_⟩
      rcases hu a ha with h | h
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
      · exact (hw a h).imp_right (Or.imp_right (List.mem_cons_of_mem _))
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := exists_eliminateVertex_walk_of_walk w hi' hj'; refine ⟨u, fun a ha ↦ ?_⟩
      have hav := ne_of_mem_eliminateVertex_walk u hi' ha
      exact (hw a (hu ha)).imp_right (Or.imp_right fun h ↦ (List.mem_cons.mp h).resolve_left hav)

end NASC
