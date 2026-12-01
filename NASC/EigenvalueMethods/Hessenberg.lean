module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder

/-!
# Householder reduction to Hessenberg and bidiagonal form

Over an `RCLike` scalar field, every square matrix is unitarily similar to an upper Hessenberg
matrix. The unitary factor may be chosen with any prescribed unit first column; that column is
the one fixed by the implicit-Q theorem. For real input the factor is orthogonal.

The same reflectors put a rectangular matrix into Golub–Kahan upper bidiagonal form. For a
prescribed unit first column of the right factor, `Uᴴ A V` has nonnegative real diagonal and
superdiagonal entries, and it has the singular values of `A`.

Both factors are products of Householder reflectors `1 - c • v vᴴ`. Each reflector is unitary by
TauCeti’s `Matrix.one_sub_smul_vecMulVec_mem_unitary`. When a vector is already a nonnegative real
multiple of the first basis vector of its block, including when it is zero, the reflector on that
block is the identity. Later reflectors fix the first basis vector, so a prescribed first column
is unchanged. The trailing block is reduced by induction.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix
open Matrix

/-- The equivalence `Fin (n + 1) ≃ Fin 1 ⊕ Fin n` sending `0` to the left summand and
`i.succ` to the right summand. -/
private def hessFinSucc (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv x := by
    cases x with
    | inl i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
    | inr i => rfl

@[simp] private lemma hessFinSucc_zero (n : ℕ) : hessFinSucc n 0 = Sum.inl 0 := by
  simp [hessFinSucc]

@[simp] private lemma hessFinSucc_succ (n : ℕ) (i : Fin n) :
    hessFinSucc n i.succ = Sum.inr i := by
  simp [hessFinSucc]

@[simp] private lemma hessFinSucc_symm_inl (n : ℕ) (i : Fin 1) :
    (hessFinSucc n).symm (Sum.inl i) = 0 := by
  simp [hessFinSucc]

@[simp] private lemma hessFinSucc_symm_inr (n : ℕ) (i : Fin n) :
    (hessFinSucc n).symm (Sum.inr i) = i.succ := by
  simp [hessFinSucc]

section Householder

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma ofReal_norm_sq_eq_star_dotProduct {n : Type*} [Fintype n] (x : n → 𝕜) :
    (‖WithLp.toLp 2 x‖ ^ 2 : 𝕜) = star x ⬝ᵥ x := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [PiLp.toLp_apply] using
      PiLp.norm_sq_eq_of_L2 (fun _ : n => 𝕜) (WithLp.toLp 2 x)
  rw [← RCLike.ofReal_pow, hsq, RCLike.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def, ← Pi.star_apply]

private lemma star_dotProduct_ofLp_eq_ofReal_norm_sq {n : Type*} [Fintype n]
    (q : EuclideanSpace 𝕜 n) :
    star (WithLp.ofLp q) ⬝ᵥ WithLp.ofLp q = (‖q‖ ^ 2 : 𝕜) := by
  rw [← ofReal_norm_sq_eq_star_dotProduct, WithLp.toLp_ofLp]

/-- Unit scalar `z / ‖z‖`, or `1` at zero, so that `star φ * z` is the real number `‖z‖`. -/
private def phase (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else z / ‖z‖

private lemma star_phase_mul_self (z : 𝕜) :
    star (phase z) * phase z = 1 ∧ phase z * star (phase z) = 1 ∧
      star (phase z) * z = (‖z‖ : 𝕜) := by
  unfold phase
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    simp [hz]
  · rw [ite_eq_right hz]
    have hnorm : ‖z / (‖z‖ : 𝕜)‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
    refine ⟨?_, ?_, ?_⟩
    · rw [RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]
    · rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]
    · have hstar : star (‖z‖ : 𝕜) = (‖z‖ : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_ofReal]
      rw [star_div₀, hstar, div_mul_eq_mul_div₀, RCLike.star_def, RCLike.conj_mul, pow_two,
        mul_div_cancel_left₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]

/-- A real-headed unit vector is the first column of a Householder reflector, and the reflector
sends that vector back to the first basis vector. -/
private lemma exists_householder_realHead {n : ℕ} (u : Fin (n + 1) → 𝕜)
    (hu : star u ⬝ᵥ u = 1) (h0 : u 0 = (‖u 0‖ : 𝕜)) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      H ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
        H *ᵥ Pi.single 0 1 = u ∧ H *ᵥ u = Pi.single 0 1 := by
  by_cases hsingle : ∀ i, i ≠ 0 → u i = 0
  · have hu_single : u = Pi.single 0 1 := by
      ext i
      by_cases hi : i = 0
      · have hdot : star (u 0) * u 0 = 1 := by
          rw [dotProduct, Finset.sum_eq_single 0
            (fun i _ hne ↦ by simp [hsingle i hne])
            (fun h ↦ False.elim (absurd (Finset.mem_univ (0 : Fin (n + 1))) h))] at hu
          exact hu
        rw [h0, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← sq] at hdot
        have hsq : ‖u 0‖ ^ 2 = 1 := by
          apply RCLike.ofReal_injective (K := 𝕜)
          rw [RCLike.ofReal_one]
          exact hdot
        have ht1 : ‖u 0‖ = 1 := by nlinarith [norm_nonneg (u 0)]
        rw [hi, h0, ht1, RCLike.ofReal_one, Pi.single_eq_same]
      · rw [hsingle i hi, Pi.single_eq_of_ne hi]
    exact ⟨1, Submonoid.one_mem _, by rw [one_mulVec]; exact hu_single.symm,
      by rw [one_mulVec]; exact hu_single⟩
  · set e : Fin (n + 1) → 𝕜 := Pi.single 0 1 with he_def
    set t : ℝ := ‖u 0‖ with ht_def
    set v := u - e with hv_def
    set s : ℝ := 2 * (1 - t) with hs_def
    set c : ℝ := 2 / s with hc_def
    have hestar : star e = e := by
      ext i
      rw [he_def]
      by_cases hi : i = 0 <;> simp [hi]
    have hue : star u ⬝ᵥ e = star (u 0) := by
      rw [he_def, dotProduct_single, mul_one, Pi.star_apply]
    have heu : e ⬝ᵥ u = u 0 := by rw [he_def, single_dotProduct, one_mul]
    have hee : e ⬝ᵥ e = 1 := by rw [he_def, single_dotProduct, one_mul, Pi.single_eq_same]
    have hvv : star v ⬝ᵥ v = (s : 𝕜) := by
      have hsub : star v ⬝ᵥ v = (1 - star (u 0)) - (u 0 - 1) := by
        rw [hv_def, star_sub, hestar, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hue,
          heu, hee]
      rw [hsub, h0, RCLike.star_def, RCLike.conj_ofReal, ht_def,
        sub_eq_add_neg (1 - (t : 𝕜)) ((t : 𝕜) - 1), neg_sub, ← two_mul, ← RCLike.ofReal_ofNat,
        ← RCLike.ofReal_one, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul, hs_def]
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hzero : star v ⬝ᵥ v = 0 := by rw [hvv, hs0, RCLike.ofReal_zero]
      have hv0 : v = 0 := by
        have hsqR : ‖WithLp.toLp 2 v‖ ^ 2 = 0 := by
          apply RCLike.ofReal_injective (K := 𝕜)
          rw [RCLike.ofReal_pow, ofReal_norm_sq_eq_star_dotProduct, hzero, RCLike.ofReal_zero]
        have hnorm : ‖WithLp.toLp 2 v‖ = 0 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 v)]
        exact (WithLp.toLp_eq_zero (p := 2) (x := v)).mp (norm_eq_zero.mp hnorm)
      have : ∀ i, i ≠ 0 → u i = 0 := by
        intro i hi
        have hi' := congr_fun hv0 i
        rw [hv_def, Pi.sub_apply, he_def, Pi.single_eq_of_ne hi, Pi.zero_apply, sub_eq_zero] at hi'
        exact hi'
      exact hsingle this
    have hcs : c * s = 2 := by rw [hc_def, div_mul_cancel₀ 2 hs_ne]
    have hc : c * c * s = 2 * c := by rw [mul_assoc, hcs, mul_comm]
    have hcst : c * (1 - t) = 1 := by
      rw [hc_def, div_mul_eq_mul_div₀, ← hs_def, div_self hs_ne]
    have hneg : c * (t - 1) = -1 := by rw [← neg_sub, mul_neg, hcst]
    set H := 1 - c • vecMulVec v (star v) with hHdef
    have hHmem := Matrix.one_sub_smul_vecMulVec_mem_unitary (v := v) (s := s) (c := c)
      (by rw [hvv, RCLike.algebraMap_eq_ofReal]) hc
    have hmul (y : Fin (n + 1) → 𝕜) :
        H *ᵥ y = y - ((c : 𝕜) * (star v ⬝ᵥ y)) • v := by
      rw [hHdef, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        ← smul_assoc, RCLike.real_smul_eq_coe_mul]
    have hse : star v ⬝ᵥ e = (t - 1 : 𝕜) := by
      rw [hv_def, star_sub, hestar, sub_dotProduct, hue, hee, h0, ht_def, RCLike.star_def,
        RCLike.conj_ofReal, ← RCLike.ofReal_one, ← RCLike.ofReal_sub]
    have hHe : H *ᵥ e = u := by
      rw [hmul, hse, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul, hneg,
        RCLike.ofReal_neg, RCLike.ofReal_one, neg_one_smul, sub_neg_eq_add, hv_def]
      exact (add_comm e (u - e)).trans (sub_add_cancel u e)
    have hHerm : Hᴴ = H := by
      rw [hHdef, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
        conjTranspose_vecMulVec, star_star]
    have hHu : H *ᵥ u = e := by
      have hstep : H *ᵥ (H *ᵥ e) = e := by
        rw [mulVec_mulVec]
        nth_rw 1 [← hHerm]
        rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hHmem, one_mulVec]
      rw [hHe] at hstep
      exact hstep
    exact ⟨H, hHmem, hHe, hHu⟩

/-- A unit vector is the first column of a unitary matrix. -/
private lemma exists_unitary_firstColumn {n : ℕ} (q : Fin (n + 1) → 𝕜) (hq : star q ⬝ᵥ q = 1) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧ Q *ᵥ Pi.single 0 1 = q := by
  set φ : 𝕜 := phase (q 0)
  have hφ := star_phase_mul_self (q 0)
  set u : Fin (n + 1) → 𝕜 := fun i ↦ star φ * q i
  have hu : star u ⬝ᵥ u = 1 := by
    have hterm (i) : star (u i) * u i = star (q i) * q i := by
      dsimp only [u]
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (a := φ) (b := star φ) (c := q i), hφ.2.1,
        one_mul]
    have hsum : star u ⬝ᵥ u = star q ⬝ᵥ q := by
      simp only [dotProduct, Pi.star_apply, hterm]
    exact hsum.trans hq
  have h0 : u 0 = (‖u 0‖ : 𝕜) := by
    dsimp only [u]
    rw [hφ.2.2, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨H, hH, hHe, -⟩ := exists_householder_realHead u hu h0
  set d : Fin (n + 1) → 𝕜 := fun i ↦ if i = 0 then φ else 1
  have hd : d ∈ unitary (Fin (n + 1) → 𝕜) := by
    rw [Pi.mem_unitary_iff]
    intro i
    by_cases hi : i = 0
    · simpa [d, hi] using ⟨hφ.1, hφ.2.1⟩
    · simp [d, hi]
  refine ⟨H * diagonal d, mul_mem hH (diagonal_mem_unitary.mpr hd), ?_⟩
  rw [← mulVec_mulVec, diagonal_mulVec_single, mul_one]
  have hsingle : Pi.single 0 (d 0) = φ • Pi.single (0 : Fin (n + 1)) (1 : 𝕜) := by
    ext i
    by_cases hi : i = 0 <;> simp [d, hi, Pi.smul_apply]
  rw [hsingle, mulVec_smul, hHe]
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  dsimp only [u]
  rw [← mul_assoc, hφ.2.1, one_mul]

/-- A unitary matrix sending a vector into the span of the first basis vector. The reflector is
the identity when that vector already lies in the span, including when it is zero. -/
private lemma exists_unitary_mulVec_single {n : ℕ} (x : Fin (n + 1) → 𝕜) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      H ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
        ∀ i, i ≠ 0 → (H *ᵥ x) i = 0 := by
  by_cases hx : ∀ i, i ≠ 0 → x i = 0
  · exact ⟨1, Submonoid.one_mem _, fun i hi ↦ by simp [one_mulVec, hx i hi]⟩
  · set ρ : ℝ := ‖WithLp.toLp 2 x‖ with hρ_def
    have hρ : ρ ≠ 0 := by
      intro hρ0
      have hx0 : x = 0 :=
        (WithLp.toLp_eq_zero (p := 2) (x := x)).mp (norm_eq_zero.mp (by simpa [ρ] using hρ0))
      exact hx fun i _ ↦ by simp [hx0]
    have hρ0 : 0 ≤ ρ := by simp [ρ]
    have hρc : (ρ : 𝕜) ≠ 0 := by exact_mod_cast hρ
    set φ : 𝕜 := phase (x 0)
    have hφ := star_phase_mul_self (x 0)
    set c : 𝕜 := star φ / (ρ : 𝕜)
    have hcstar : star c * c = 1 / (ρ : 𝕜) ^ 2 := by
      dsimp only [c]
      rw [star_div₀, star_star, RCLike.star_def, RCLike.conj_ofReal, div_mul_div_comm,
        starRingEnd_apply, hφ.2.1, ← sq]
    set u : Fin (n + 1) → 𝕜 := fun i ↦ c * x i
    have hxSq : star x ⬝ᵥ x = (ρ : 𝕜) ^ 2 := by
      rw [(ofReal_norm_sq_eq_star_dotProduct x).symm, ← hρ_def]
    have hu : star u ⬝ᵥ u = 1 := by
      have hterm (i) : star (u i) * u i = (1 / (ρ : 𝕜) ^ 2) * (star (x i) * x i) := by
        dsimp only [u]
        rw [star_mul, mul_assoc, ← mul_assoc (star c), ← mul_assoc, mul_comm (star (x i)),
          mul_assoc, hcstar]
      have hsum : star u ⬝ᵥ u = (1 / (ρ : 𝕜) ^ 2) * (star x ⬝ᵥ x) := by
        simp only [dotProduct, Pi.star_apply, hterm, Finset.mul_sum]
      rw [hsum, hxSq]
      exact one_div_mul_cancel (pow_ne_zero 2 hρc)
    have h0 : u 0 = (‖u 0‖ : 𝕜) := by
      have h0' : u 0 = ((‖x 0‖ / ρ : ℝ) : 𝕜) := by
        dsimp only [u, c]
        rw [div_mul_eq_mul_div₀, hφ.2.2, ← RCLike.ofReal_div]
      rw [h0', RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (norm_nonneg _) hρ0)]
    have hcoeff : ((ρ : 𝕜) * φ) * (star φ / (ρ : 𝕜)) = 1 := by
      rw [div_eq_mul_inv, mul_assoc, ← mul_assoc φ, hφ.2.1, one_mul, mul_inv_cancel₀ hρc]
    have hxφ : x = ((ρ : 𝕜) * φ) • u := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul]
      dsimp only [u]
      rw [← mul_assoc, hcoeff, one_mul]
    obtain ⟨H, hH, -, hHu⟩ := exists_householder_realHead u hu h0
    refine ⟨H, hH, fun i hi ↦ ?_⟩
    rw [hxφ, mulVec_smul, hHu, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]

/-- The block embedding `1 ⊕ B` on `Fin (n + 1)`, with the leading entry at index `0`. -/
private def blockDiagSucc {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 B).reindex (hessFinSucc n).symm
    (hessFinSucc n).symm

private lemma blockDiagSucc_conjTranspose {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜) :
    (blockDiagSucc B)ᴴ = blockDiagSucc Bᴴ := by
  simp [blockDiagSucc, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero]

private lemma blockDiagSucc_mem_unitary {n : ℕ} {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : B ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) :
    blockDiagSucc B ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
  rw [blockDiagSucc, reindex_apply, submatrix_equiv_mem_unitary]
  have h1 : Bᴴ * B = 1 := by rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hB]
  have h2 : B * Bᴴ = 1 := by rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hB]
  rw [Unitary.mem_iff]
  constructor <;> simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, h1, h2, fromBlocks_one]

private lemma blockDiagSucc_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (y : Fin (n + 1) → 𝕜) :
    blockDiagSucc B *ᵥ y = Fin.cases (y 0) (B *ᵥ fun k ↦ y k.succ) := by
  set e := hessFinSucc n
  set M := fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) (0 : Matrix (Fin 1) (Fin n) 𝕜)
    (0 : Matrix (Fin n) (Fin 1) 𝕜) B
  have hsub : blockDiagSucc B = M.submatrix e e := by
    simp [blockDiagSucc, M, e, reindex_apply]
  rw [hsub, submatrix_mulVec_equiv]
  ext i
  rw [Function.comp_apply]
  induction i using Fin.cases with
  | zero =>
    dsimp only [e]
    rw [hessFinSucc_zero, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, one_mulVec,
      Matrix.zero_mulVec, Pi.zero_apply, add_zero, Fin.cases_zero]
    simp [Function.comp, hessFinSucc_symm_inl]
  | succ i =>
    dsimp only [e]
    rw [hessFinSucc_succ, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add, Fin.cases_succ]
    have hvec : ((y ∘ ⇑(hessFinSucc n).symm) ∘ Sum.inr) = fun k ↦ y k.succ := by
      ext k
      rw [Function.comp_apply, Function.comp_apply, hessFinSucc_symm_inr]
    rw [hvec]

private lemma blockDiagSucc_mulVec_single {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜) :
    blockDiagSucc B *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [blockDiagSucc_mulVec]
  ext i
  induction i using Fin.cases with
  | zero => simp [Fin.cases_zero, Pi.single_eq_same]
  | succ i =>
    rw [Fin.cases_succ]
    conv_lhs =>
      enter [2]
      ext k
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
    have h0 : (fun _ : Fin n ↦ (0 : 𝕜)) = 0 := funext fun _ ↦ rfl
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]

/-- Conjugation by `1 ⊕ B` acts as conjugation by `B` on the trailing principal submatrix. -/
private lemma blockDiagSucc_conj_apply_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (i j : Fin n) :
    ((blockDiagSucc B)ᴴ * M * blockDiagSucc B) i.succ j.succ =
      (Bᴴ * Matrix.of (fun a b : Fin n ↦ M (a.succ) (b.succ)) * B) i j := by
  rw [← col_apply (A := (blockDiagSucc B)ᴴ * M * blockDiagSucc B) (i := j.succ) (j := i.succ),
    ← mulVec_single_one, blockDiagSucc_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec]
  have hEj : blockDiagSucc B *ᵥ Pi.single j.succ 1 = Fin.cases 0 (B *ᵥ Pi.single j 1) := by
    rw [blockDiagSucc_mulVec]
    ext k
    induction k using Fin.cases with
    | zero => simp [Fin.cases_zero]
    | succ k =>
      rw [Fin.cases_succ, Fin.cases_succ]
      congr 1
      ext t
      simp [Pi.single_apply, Fin.succ_inj]
  rw [hEj, blockDiagSucc_mulVec]
  simp only [Fin.cases_succ]
  have htail : (fun k : Fin n ↦ (M *ᵥ Fin.cases (0 : 𝕜) (B *ᵥ Pi.single j 1)) (Fin.succ k)) =
      Matrix.of (fun a b : Fin n ↦ M (a.succ) (b.succ)) *ᵥ (B *ᵥ Pi.single j 1) := by
    ext k
    rw [mulVec, mulVec, dotProduct, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.cases_succ, Matrix.of_apply]
  rw [htail, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, col_apply]

private lemma isUpperHessenberg_of_subdiag_tail {n : ℕ}
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hcol : ∀ i : Fin (n + 1), i ≠ 0 → M i.succ 0 = 0)
    (htail : Matrix.IsUpperHessenberg (fun a b : Fin (n + 1) ↦ M a.succ b.succ)) :
    M.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  induction j using Fin.cases with
  | zero =>
    induction i using Fin.cases with
    | zero => omega
    | succ i =>
      have hi : i ≠ 0 := by
        intro hi0
        simp only [hi0, Fin.val_zero, Fin.val_succ, Nat.zero_add] at hij
        omega
      exact hcol i hi
  | succ j =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Fin.val_succ] at hij
      omega
    | succ i =>
      exact Matrix.isUpperHessenberg_fin_iff.mp htail i j
        (by simp only [Fin.val_succ] at hij; omega)

private lemma norm_toLp_star {ι : Type*} [Fintype ι] (y : ι → 𝕜) :
    ‖WithLp.toLp 2 (star y)‖ = ‖WithLp.toLp 2 y‖ := by
  have hs : ‖WithLp.toLp 2 (star y)‖ ^ 2 = ∑ i, ‖(star y) i‖ ^ 2 := by
    simpa [PiLp.toLp_apply] using
      PiLp.norm_sq_eq_of_L2 (fun _ : ι => 𝕜) (WithLp.toLp 2 (star y))
  have hy : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    simpa [PiLp.toLp_apply] using
      PiLp.norm_sq_eq_of_L2 (fun _ : ι => 𝕜) (WithLp.toLp 2 y)
  have hsq : ‖WithLp.toLp 2 (star y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [hs, hy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, norm_star]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma vecMul_eq_star_conjTranspose_mulVec {n : ℕ} (y : Fin (n + 1) → 𝕜)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (j : Fin (n + 1)) :
    vecMul y H j = star ((Hᴴ *ᵥ star y) j) := by
  rw [vecMul_apply_eq_sum, mulVec, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, conjTranspose_apply, star_mul, star_star, star_star]

/-- A unitary matrix whose conjugate transpose sends `x` to the nonnegative multiple `‖x‖ e₀`.
The Householder factor is the identity when `x` is already such a multiple, including zero. -/
private lemma exists_unitary_conjTranspose_mulVec_nonneg {n : ℕ} (x : Fin (n + 1) → 𝕜) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
        Uᴴ *ᵥ x = (‖WithLp.toLp 2 x‖ : 𝕜) • Pi.single 0 1 := by
  set ρ : ℝ := ‖WithLp.toLp 2 x‖ with hρ
  by_cases hρ0 : ρ = 0
  · have hx0 : x = 0 :=
      (WithLp.toLp_eq_zero (p := 2) (x := x)).mp (norm_eq_zero.mp (by simpa [ρ] using hρ0))
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    rw [conjTranspose_one, one_mulVec, hx0, hρ0, RCLike.ofReal_zero, zero_smul]
  · have hρc : (ρ : 𝕜) ≠ 0 := by exact_mod_cast hρ0
    set c : 𝕜 := (ρ : 𝕜)⁻¹
    have hcstar : star c * c = ((ρ : 𝕜) ^ 2)⁻¹ := by
      dsimp only [c]
      rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal, ← _root_.mul_inv_rev, ← sq]
    set q : Fin (n + 1) → 𝕜 := fun i ↦ c * x i
    have hterm (i : Fin (n + 1)) :
        star (q i) * q i = ((ρ : 𝕜) ^ 2)⁻¹ * (star (x i) * x i) := by
      dsimp only [q]
      rw [star_mul, mul_assoc, ← mul_assoc (star c), ← mul_assoc, mul_comm (star (x i)),
        mul_assoc, hcstar]
    have hxSq : star x ⬝ᵥ x = (ρ : 𝕜) ^ 2 := by
      rw [(ofReal_norm_sq_eq_star_dotProduct x).symm, hρ]
    have hq : star q ⬝ᵥ q = 1 := by
      have hsum : star q ⬝ᵥ q = ((ρ : 𝕜) ^ 2)⁻¹ * (star x ⬝ᵥ x) := by
        simp only [dotProduct, Pi.star_apply, hterm, Finset.mul_sum]
      rw [hsum, hxSq]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hρc)
    obtain ⟨U, hU, hcol⟩ := exists_unitary_firstColumn q hq
    have hUq : Uᴴ *ᵥ q = Pi.single 0 1 := by
      have hstep : Uᴴ *ᵥ (U *ᵥ Pi.single 0 1) = Pi.single 0 1 := by
        rw [mulVec_mulVec, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU,
          one_mulVec]
      rw [hcol] at hstep
      exact hstep
    have hxq : x = (ρ : 𝕜) • q := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul]
      dsimp only [q, c]
      rw [mul_inv_cancel_left₀ hρc]
    refine ⟨U, hU, ?_⟩
    rw [hxq, mulVec_smul, hUq]

/-- A unitary matrix sending a row to the nonnegative multiple `‖y‖ e₀`. The Householder factor
is the identity when `y` is already such a multiple, including zero. -/
private lemma exists_unitary_vecMul_nonneg {n : ℕ} (y : Fin (n + 1) → 𝕜) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      H ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
        vecMul y H = (‖WithLp.toLp 2 y‖ : 𝕜) • Pi.single 0 1 := by
  obtain ⟨U, hU, hmul⟩ := exists_unitary_conjTranspose_mulVec_nonneg (star y)
  refine ⟨U, hU, ?_⟩
  ext j
  rw [vecMul_eq_star_conjTranspose_mulVec, hmul, norm_toLp_star, ← Pi.star_apply]
  have hreal : star ((‖WithLp.toLp 2 y‖ : 𝕜) • Pi.single (0 : Fin (n + 1)) (1 : 𝕜)) =
      (‖WithLp.toLp 2 y‖ : 𝕜) • Pi.single 0 1 := by
    ext j
    rw [Pi.star_apply]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, RCLike.star_def, RCLike.conj_ofReal,
      mul_comm]
    by_cases hj : j = 0
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj]
  rw [hreal]

private lemma blockDiagSucc_apply_zero_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜) :
    blockDiagSucc B 0 0 = 1 := by
  simp [blockDiagSucc, reindex_apply, submatrix_apply, Equiv.symm_symm, hessFinSucc_zero,
    fromBlocks_apply₁₁, Matrix.one_apply_eq]

private lemma blockDiagSucc_apply_zero_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (j : Fin n) : blockDiagSucc B 0 j.succ = 0 := by
  simp [blockDiagSucc, reindex_apply, submatrix_apply, Equiv.symm_symm, hessFinSucc_zero,
    hessFinSucc_succ, fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma blockDiagSucc_apply_succ_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (i : Fin n) : blockDiagSucc B i.succ 0 = 0 := by
  simp [blockDiagSucc, reindex_apply, submatrix_apply, Equiv.symm_symm, hessFinSucc_succ,
    hessFinSucc_zero, fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma blockDiagSucc_apply_succ_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (i j : Fin n) : blockDiagSucc B i.succ j.succ = B i j := by
  simp [blockDiagSucc, reindex_apply, submatrix_apply, Equiv.symm_symm, hessFinSucc_succ,
    fromBlocks_apply₂₂]

private lemma vecMul_blockDiagSucc_zero {n : ℕ} (r : Fin (n + 1) → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) : vecMul r (blockDiagSucc B) 0 = r 0 := by
  rw [vecMul_apply_eq_sum, Fin.sum_univ_succ, blockDiagSucc_apply_zero_zero, mul_one]
  have htail : ∑ j : Fin n, r j.succ * blockDiagSucc B j.succ 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [blockDiagSucc_apply_succ_zero, mul_zero]
  rw [htail, add_zero]

private lemma vecMul_blockDiagSucc_succ {n : ℕ} (r : Fin (n + 1) → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    vecMul r (blockDiagSucc B) j.succ = vecMul (fun k : Fin n ↦ r k.succ) B j := by
  rw [vecMul_apply_eq_sum, Fin.sum_univ_succ, blockDiagSucc_apply_zero_succ, mul_zero,
    zero_add, vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockDiagSucc_apply_succ_succ]

private lemma blockDiagSucc_mul_apply_zero {p q : ℕ} (L : Matrix (Fin p) (Fin p) 𝕜)
    (M : Matrix (Fin (p + 1)) (Fin q) 𝕜) (j : Fin q) :
    (blockDiagSucc L * M) 0 j = M 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagSucc_apply_zero_zero, one_mul]
  have htail : ∑ i : Fin p, blockDiagSucc L 0 i.succ * M i.succ j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [blockDiagSucc_apply_zero_succ, zero_mul]
  rw [htail, add_zero]

private lemma blockDiagSucc_mulVec_single_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜)
    (j : Fin n) :
    blockDiagSucc B *ᵥ Pi.single j.succ 1 = Fin.cases (0 : 𝕜) (B *ᵥ Pi.single j 1) := by
  rw [blockDiagSucc_mulVec]
  ext k
  induction k using Fin.cases with
  | zero => simp [Fin.cases_zero]
  | succ k =>
    rw [Fin.cases_succ, Fin.cases_succ]
    congr 1
    ext t
    simp [Pi.single_apply, Fin.succ_inj]

/-- On the trailing index block, `Lᴴ` and `R` act through the embedding `1 ⊕ ·`. -/
private lemma blockDiagSucc_mul_apply_succ_succ {p n : ℕ}
    (L : Matrix (Fin p) (Fin p) 𝕜) (M : Matrix (Fin (p + 1)) (Fin (n + 1)) 𝕜)
    (R : Matrix (Fin n) (Fin n) 𝕜) (i : Fin p) (j : Fin n) :
    ((blockDiagSucc L)ᴴ * M * blockDiagSucc R) i.succ j.succ =
      (Lᴴ * Matrix.of (fun a : Fin p ↦ fun b : Fin n ↦ M a.succ b.succ) * R) i j := by
  rw [← col_apply (A := (blockDiagSucc L)ᴴ * M * blockDiagSucc R) (i := j.succ)
      (j := i.succ), ← mulVec_single_one, blockDiagSucc_conjTranspose, ← mulVec_mulVec,
    ← mulVec_mulVec, blockDiagSucc_mulVec_single_succ, blockDiagSucc_mulVec]
  simp only [Fin.cases_succ]
  have htail :
      (fun k : Fin p ↦ (M *ᵥ Fin.cases (0 : 𝕜) (R *ᵥ Pi.single j 1)) k.succ) =
        Matrix.of (fun a : Fin p ↦ fun b : Fin n ↦ M a.succ b.succ) *ᵥ
          (R *ᵥ Pi.single j 1) := by
    ext k
    rw [mulVec, mulVec, dotProduct, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.cases_succ, Matrix.of_apply]
  rw [htail, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, col_apply]

private lemma apply_zero_of_mulVec_single {n : ℕ}
    {V : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hV : V ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
    (hcol : V *ᵥ Pi.single 0 1 = Pi.single 0 1) (k : Fin (n + 1)) :
    V 0 k = if 0 = k then (1 : 𝕜) else 0 := by
  have hUU : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hV]
  have hfun : (fun i ↦ V i 0) = Pi.single 0 1 := by
    ext i
    have hi := congr_fun hcol i
    rwa [mulVec_single_one, col_apply] at hi
  have hdot : (fun i ↦ star (V i 0)) ⬝ᵥ (fun i ↦ V i k) = if 0 = k then 1 else 0 := by
    have h := congr_fun (congr_fun hUU 0) k
    rw [Matrix.one_apply] at h
    rw [← h, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply]
  have hterm : (fun i ↦ star (V i 0)) = Pi.single 0 1 := by
    ext i
    have hVi := congr_fun hfun i
    rw [hVi]
    by_cases hi : i = 0
    · simp [hi]
    · simp [Pi.single_eq_of_ne hi]
  rw [hterm, single_dotProduct, one_mul] at hdot
  exact hdot

private lemma col_mulVec_single_of_apply {m n : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (n + 1)) 𝕜)
    {ρ : ℝ} (h : ∀ i, M i 0 = if i = 0 then (ρ : 𝕜) else 0) :
    M *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 := by
  ext i
  rw [mulVec_single_one, col_apply, h, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- Left multiplication by a unitary matrix and right multiplication by a unitary matrix preserve
singular values. -/
private lemma singularValues_toEuclideanLin_conjTranspose_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜)
    {U : Matrix (Fin m) (Fin m) 𝕜} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜))
    {V : Matrix (Fin n) (Fin n) 𝕜} (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) :
    (Uᴴ * A * V).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  let u : unitaryGroup (Fin m) 𝕜 := ⟨Uᴴ, by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU⟩
  let v : unitaryGroup (Fin n) 𝕜 := ⟨V, hV⟩
  have hVlin :
      (UnitaryGroup.toLinearIsometryEquiv v :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) = V.toEuclideanLin := by
    ext x i
    simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply, v]
  have hUlin :
      (UnitaryGroup.toLinearIsometryEquiv u :
        EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) = Uᴴ.toEuclideanLin := by
    ext x i
    simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply, u]
  have hright : (A * V).toEuclideanLin =
      A.toEuclideanLin ∘ₗ (UnitaryGroup.toLinearIsometryEquiv v :
        EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) := by
    rw [hVlin]
    simp [toEuclideanLin]
  have hleft : (Uᴴ * (A * V)).toEuclideanLin =
      (UnitaryGroup.toLinearIsometryEquiv u :
        EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) ∘ₗ
        (A * V).toEuclideanLin := by
    rw [hUlin]
    simp [toEuclideanLin]
  rw [Matrix.mul_assoc, hleft, hright, ← LinearMap.comp_assoc]
  exact (LinearMap.singularValues_comp_linearIsometryEquiv _ _).trans
    (LinearMap.singularValues_linearIsometryEquiv_comp _ _)

private lemma ite_diag_succ {a b : ℕ} {x y : 𝕜} :
    (if a + 1 = b + 1 then x else if a + 1 + 1 = b + 1 then y else 0) =
      (if a = b then x else if a + 1 = b then y else 0) := by
  by_cases hab : a = b
  · simp [hab]
  · by_cases hsup : a + 1 = b
    · simp [hab, hsup]
    · simp [hab, hsup]

/-- A matrix whose first column and first row are a nonnegative bidiagonal border, and whose
trailing block is upper bidiagonal, is upper bidiagonal. -/
private lemma entries_bidiagonal_cons {p n : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (n + 1 + 1)) 𝕜) (d0 e0 : ℝ) (d1 e1 : ℕ → ℝ)
    (hcol : ∀ i, M i 0 = if i = 0 then (d0 : 𝕜) else 0)
    (hrow : ∀ j : Fin (n + 1), M 0 j.succ = if j = 0 then (e0 : 𝕜) else 0)
    (htail : ∀ i : Fin p, ∀ j : Fin (n + 1), M i.succ j.succ =
      if i.val = j.val then (d1 i.val : 𝕜) else if i.val + 1 = j.val then (e1 i.val : 𝕜) else 0) :
    let d : ℕ → ℝ := fun k ↦ Nat.casesOn (motive := fun _ ↦ ℝ) k d0 d1
    let e : ℕ → ℝ := fun k ↦ Nat.casesOn (motive := fun _ ↦ ℝ) k e0 e1
    ∀ i j, M i j =
      if i.val = j.val then (d i.val : 𝕜) else if i.val + 1 = j.val then (e i.val : 𝕜) else 0 := by
  intro d e i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [hcol, ite_eq_left rfl]
      simp [d]
    | succ j =>
      rw [hrow, Fin.val_zero, Fin.val_succ]
      have hne : (0 : ℕ) ≠ j.val + 1 := by omega
      rw [ite_eq_right hne]
      by_cases hj : j = 0
      · simp [hj, e]
      · simp [hj]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [hcol, ite_eq_right (Fin.succ_ne_zero i), Fin.val_succ, Fin.val_zero]
      have hne : i.val + 1 ≠ 0 := by omega
      have hne2 : i.val + 1 + 1 ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hne2]
    | succ j =>
      rw [htail, Fin.val_succ, Fin.val_succ]
      have hd : d (i.val + 1) = d1 i.val := rfl
      have he : e (i.val + 1) = e1 i.val := rfl
      rw [hd, he, ite_diag_succ]

/-- One Golub–Kahan step. The left reflector clears column 0 below a nonnegative pivot, and the
right reflector, embedded as `1 ⊕ H`, clears row 0 past a nonnegative superdiagonal. -/
private lemma exists_golubKahan_border {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1 + 1)) 𝕜) :
    ∃ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
      (H : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (ρ σ : ℝ),
      U ∈ unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) ∧
      H ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧ 0 ≤ ρ ∧ 0 ≤ σ ∧
      (∀ i, (Uᴴ * A * blockDiagSucc H) i 0 = if i = 0 then (ρ : 𝕜) else 0) ∧
      (∀ j : Fin (n + 1), (Uᴴ * A * blockDiagSucc H) 0 j.succ =
        if j = 0 then (σ : 𝕜) else 0) := by
  set x : Fin (m + 1) → 𝕜 := A *ᵥ Pi.single 0 1
  obtain ⟨U, hU, hx⟩ := exists_unitary_conjTranspose_mulVec_nonneg x
  set ρ : ℝ := ‖WithLp.toLp 2 x‖
  set B : Matrix (Fin (m + 1)) (Fin (n + 1 + 1)) 𝕜 := Uᴴ * A
  have hBcol : ∀ i, B i 0 = if i = 0 then (ρ : 𝕜) else 0 := by
    intro i
    have hmul : B *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 := by
      rw [← mulVec_mulVec, hx]
    have hi := congr_fun hmul i
    rwa [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at hi
  set y : Fin (n + 1) → 𝕜 := fun k ↦ B 0 k.succ
  obtain ⟨H, hH, hy⟩ := exists_unitary_vecMul_nonneg y
  set σ : ℝ := ‖WithLp.toLp 2 y‖
  set C : Matrix (Fin (m + 1)) (Fin (n + 1 + 1)) 𝕜 := B * blockDiagSucc H
  refine ⟨U, H, ρ, σ, hU, hH, norm_nonneg _, norm_nonneg _, ?_, ?_⟩
  · intro i
    have hfix : C *ᵥ Pi.single 0 1 = B *ᵥ Pi.single 0 1 := by
      rw [← mulVec_mulVec, blockDiagSucc_mulVec_single]
    have hB : B *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 :=
      col_mulVec_single_of_apply B hBcol
    have hi := congr_fun (hfix.trans hB) i
    rwa [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hi
  · intro j
    have hrow : ((Uᴴ * A) * blockDiagSucc H) 0 =
        vecMul (fun i ↦ (Uᴴ * A) 0 i) (blockDiagSucc H) :=
      mul_apply_eq_vecMul (Uᴴ * A) (blockDiagSucc H) 0
    rw [congr_fun hrow j.succ, vecMul_blockDiagSucc_succ]
    have hy' : vecMul y H j = if j = 0 then (σ : 𝕜) else 0 := by
      have hj := congr_fun hy j
      rwa [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at hj
    have htail : (fun k : Fin (n + 1) ↦ (Uᴴ * A) 0 k.succ) = y := rfl
    rw [htail, hy']

end Householder

/-- **Gap 4.8.** Householder reduction: every square matrix is unitarily similar to an upper
Hessenberg matrix by a unitary matrix with a prescribed unit first column. For real input the
reduction is orthogonal. The first column is what the implicit-Q theorem fixes. -/
theorem exists_unitary_conjTranspose_mul_upperHessenberg {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (q : EuclideanSpace 𝕜 (Fin (n + 1)))
    (hq : ‖q‖ = 1) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
      (∀ i, Q i 0 = q i) ∧ (Qᴴ * A * Q).IsUpperHessenberg := by
  induction n with
  | zero =>
    have hdot : star (q 0) * q 0 = 1 := by
      have h := star_dotProduct_ofLp_eq_ofReal_norm_sq q
      rw [hq, RCLike.ofReal_one, one_pow] at h
      simpa [dotProduct, Fin.sum_univ_one] using h
    let Q : Matrix (Fin (0 + 1)) (Fin (0 + 1)) 𝕜 := fun _ _ ↦ q 0
    have hfin (i : Fin (0 + 1)) : i = 0 := by
      apply Fin.ext
      have hlt : (i : ℕ) < 1 := i.isLt
      omega
    refine ⟨Q, ?_, ?_, ?_⟩
    · rw [Unitary.mem_iff, star_eq_conjTranspose]
      constructor
      · ext i j
        obtain rfl := hfin i
        obtain rfl := hfin j
        rw [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, Matrix.one_apply_eq]
        dsimp only [Q]
        exact hdot
      · ext i j
        obtain rfl := hfin i
        obtain rfl := hfin j
        rw [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, Matrix.one_apply_eq]
        dsimp only [Q]
        rw [mul_comm]
        exact hdot
    · intro i
      obtain rfl := hfin i
      rfl
    · rw [Matrix.isUpperHessenberg_fin_iff]
      intro i j hij
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      omega
  | succ n ih =>
    have hq' : star (WithLp.ofLp q) ⬝ᵥ WithLp.ofLp q = 1 := by
      rw [star_dotProduct_ofLp_eq_ofReal_norm_sq, hq, RCLike.ofReal_one, one_pow]
    obtain ⟨U, hU, hUcol⟩ := exists_unitary_firstColumn (WithLp.ofLp q) hq'
    set S : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 := Uᴴ * A * U
    set x : Fin (n + 1) → 𝕜 := fun i ↦ S i.succ 0
    obtain ⟨H, hH, hx⟩ := exists_unitary_mulVec_single x
    set E : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 := blockDiagSucc Hᴴ
    have hE : E ∈ unitary (Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) :=
      blockDiagSucc_mem_unitary (Unitary.star_mem hH)
    have hE0 : E *ᵥ Pi.single 0 1 = Pi.single 0 1 := blockDiagSucc_mulVec_single Hᴴ
    set S1 : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 := Eᴴ * S * E
    have hS1col : ∀ i : Fin (n + 1), i ≠ 0 → S1 i.succ 0 = 0 := by
      intro i hi
      rw [← col_apply (A := S1) (i := 0) (j := i.succ)]
      dsimp only [S1]
      rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, hE0,
        blockDiagSucc_conjTranspose, conjTranspose_conjTranspose, blockDiagSucc_mulVec]
      simp only [Fin.cases_succ]
      have hxfun : (fun k : Fin (n + 1) ↦ (S *ᵥ Pi.single 0 1) (k.succ)) = x := by
        ext k
        rw [mulVec_single_one, col_apply]
      rw [hxfun]
      exact hx i hi
    set C : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      Matrix.of fun a b : Fin (n + 1) ↦ S1 (a.succ) (b.succ)
    set e0 : EuclideanSpace 𝕜 (Fin (n + 1)) := EuclideanSpace.basisFun (Fin (n + 1)) 𝕜 0
    have he0 : ‖e0‖ = 1 :=
      (OrthonormalBasis.orthonormal
        (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜)).norm_eq_one 0
    obtain ⟨R, hR, hRcol, hRH⟩ := ih C e0 he0
    set E2 : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 := blockDiagSucc R
    have hE2 : E2 ∈ unitary (Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) :=
      blockDiagSucc_mem_unitary hR
    have hE20 : E2 *ᵥ Pi.single 0 1 = Pi.single 0 1 := blockDiagSucc_mulVec_single R
    have hR0 : R *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      ext j
      rw [mulVec_single_one, col_apply, hRcol]
      by_cases hj : j = 0
      · simp [e0, hj, EuclideanSpace.basisFun_apply, Pi.single_eq_same]
      · dsimp only [e0]
        rw [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hj]
    have hRfix : Rᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have hstep : Rᴴ *ᵥ (R *ᵥ Pi.single 0 1) = Pi.single 0 1 := by
        rw [mulVec_mulVec, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hR, one_mulVec]
      rw [hR0] at hstep
      exact hstep
    set Q := U * E * E2
    refine ⟨Q, mul_mem (mul_mem hU hE) hE2, ?_, ?_⟩
    · intro i
      rw [← col_apply (A := Q) (i := 0) (j := i)]
      dsimp only [Q]
      rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, hE20, hE0, hUcol]
    · have hSim : Qᴴ * A * Q = E2ᴴ * S1 * E2 := by
        simp only [Q, S1, S, conjTranspose_mul, Matrix.mul_assoc]
      rw [hSim]
      refine isUpperHessenberg_of_subdiag_tail ?_ ?_
      · intro i hi
        rw [← col_apply (A := E2ᴴ * S1 * E2) (i := 0) (j := i.succ), ← mulVec_single_one,
          ← mulVec_mulVec, ← mulVec_mulVec, hE20]
        dsimp only [E2]
        rw [blockDiagSucc_conjTranspose, blockDiagSucc_mulVec]
        simp only [Fin.cases_succ]
        have hy : ∀ k : Fin (n + 1), k ≠ 0 → (S1 *ᵥ Pi.single 0 1) k.succ = 0 := by
          intro k hk
          rw [mulVec_single_one, col_apply]
          exact hS1col k hk
        have htail : (fun k : Fin (n + 1) ↦ (S1 *ᵥ Pi.single 0 1) (k.succ)) =
            ((S1 *ᵥ Pi.single 0 1) ((0 : Fin (n + 1)).succ)) • Pi.single 0 1 := by
          ext k
          by_cases hk : k = 0
          · simp [hk, Pi.single_eq_same]
          · rw [hy k hk, Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]
        rw [htail, mulVec_smul, hRfix, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]
      · have htailM : (fun a b : Fin (n + 1) ↦ (E2ᴴ * S1 * E2) (a.succ) (b.succ)) =
            Rᴴ * C * R := by
          ext a b
          simpa [E2, C] using blockDiagSucc_conj_apply_succ R S1 a b
        rw [htailM]
        exact hRH

/-- **Gap 4.16.** Golub–Kahan bidiagonalization: for every unit starting vector `v` there is a
unitary reduction `Uᴴ A V` to upper bidiagonal form with nonnegative real diagonal `d` and
superdiagonal `e`, in which `V` has first column `v`. It preserves the singular values. -/
theorem exists_unitary_conjTranspose_mul_bidiagonal {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (v : EuclideanSpace 𝕜 (Fin (n + 1))) (hv : ‖v‖ = 1) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (d e : ℕ → ℝ),
      U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
      V ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧ (∀ i, V i 0 = v i) ∧
      (∀ k, 0 ≤ d k) ∧ (∀ k, 0 ≤ e k) ∧
      (∀ i j, (Uᴴ * A * V) i j =
        if i.val = j.val then (d i.val : 𝕜) else if i.val + 1 = j.val then (e i.val : 𝕜) else 0) ∧
      (Uᴴ * A * V).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  induction n generalizing m with
  | zero =>
    have hvdot : star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v = 1 := by
      rw [star_dotProduct_ofLp_eq_ofReal_norm_sq, hv, RCLike.ofReal_one, one_pow]
    cases m with
    | zero =>
      obtain ⟨V, hV, hVcol⟩ := exists_unitary_firstColumn (WithLp.ofLp v) hvdot
      refine ⟨1, V, fun _ ↦ 0, fun _ ↦ 0, Submonoid.one_mem _, hV, ?_, fun _ ↦ le_rfl,
        fun _ ↦ le_rfl, ?_,
        singularValues_toEuclideanLin_conjTranspose_mul A (Submonoid.one_mem _) hV⟩
      · intro i
        have hi := congr_fun hVcol i
        rwa [mulVec_single_one, col_apply] at hi
      · intro i
        exact i.elim0
    | succ p =>
      obtain ⟨V, hV, hVcol⟩ := exists_unitary_firstColumn (WithLp.ofLp v) hvdot
      set x : Fin (p + 1) → 𝕜 := (A * V) *ᵥ Pi.single 0 1
      obtain ⟨U, hU, hx⟩ := exists_unitary_conjTranspose_mulVec_nonneg x
      set ρ : ℝ := ‖WithLp.toLp 2 x‖
      refine ⟨U, V, fun k ↦ if k = 0 then ρ else 0, fun _ ↦ 0, hU, hV, ?_, ?_,
        fun _ ↦ le_rfl, ?_,
        singularValues_toEuclideanLin_conjTranspose_mul A hU hV⟩
      · intro i
        have hi := congr_fun hVcol i
        rwa [mulVec_single_one, col_apply] at hi
      · intro k
        dsimp
        by_cases hk : k = 0
        · rw [ite_eq_left hk]
          exact norm_nonneg _
        · rw [ite_eq_right hk]
      · intro i j
        have hj : j = 0 := by
          apply Fin.ext
          have hlt : (j : ℕ) < 1 := j.isLt
          omega
        obtain rfl := hj
        have hmul : (Uᴴ * A * V) *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 := by
          calc (Uᴴ * A * V) *ᵥ Pi.single 0 1
              = (Uᴴ * (A * V)) *ᵥ Pi.single 0 1 := by rw [Matrix.mul_assoc]
            _ = Uᴴ *ᵥ ((A * V) *ᵥ Pi.single 0 1) := by rw [← mulVec_mulVec]
            _ = (ρ : 𝕜) • Pi.single 0 1 := hx
        have hi := congr_fun hmul i
        rw [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero] at hi
        by_cases hiz : i = 0
        · rw [hiz] at hi ⊢
          simp only [Fin.val_zero] at hi ⊢
          exact hi
        · have hval : i.val ≠ 0 := by
            intro h
            exact hiz (Fin.ext h)
          have hne : i.val + 1 ≠ 0 := by omega
          simp only [Fin.val_zero, hval, hne, hiz, hi, ↓reduceIte]
  | succ n ih =>
    have hvdot : star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v = 1 := by
      rw [star_dotProduct_ofLp_eq_ofReal_norm_sq, hv, RCLike.ofReal_one, one_pow]
    cases m with
    | zero =>
      obtain ⟨V, hV, hVcol⟩ := exists_unitary_firstColumn (WithLp.ofLp v) hvdot
      refine ⟨1, V, fun _ ↦ 0, fun _ ↦ 0, Submonoid.one_mem _, hV, ?_, fun _ ↦ le_rfl,
        fun _ ↦ le_rfl, ?_,
        singularValues_toEuclideanLin_conjTranspose_mul A (Submonoid.one_mem _) hV⟩
      · intro i
        have hi := congr_fun hVcol i
        rwa [mulVec_single_one, col_apply] at hi
      · intro i
        exact i.elim0
    | succ p =>
      obtain ⟨V0, hV0, hV0col⟩ := exists_unitary_firstColumn (WithLp.ofLp v) hvdot
      obtain ⟨U0, H, ρ, σ, hU0, hH, hρ, hσ, hCcol, hCrow⟩ :=
        exists_golubKahan_border (A * V0)
      set C : Matrix (Fin (p + 1)) (Fin ((n + 1) + 1)) 𝕜 :=
        U0ᴴ * (A * V0) * blockDiagSucc H
      set S : Matrix (Fin p) (Fin (n + 1)) 𝕜 :=
        Matrix.of fun (a : Fin p) (b : Fin (n + 1)) ↦ C a.succ b.succ
      set e0 : EuclideanSpace 𝕜 (Fin (n + 1)) := EuclideanSpace.basisFun (Fin (n + 1)) 𝕜 0
      have he0 : ‖e0‖ = 1 :=
        (OrthonormalBasis.orthonormal
          (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜)).norm_eq_one 0
      obtain ⟨U1, V1, d1, e1, hU1, hV1, hV1col, hd1, he1, hS, -⟩ := ih S e0 he0
      have hV1e : V1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        ext j
        rw [mulVec_single_one, col_apply, hV1col]
        by_cases hj : j = 0
        · simp [e0, hj, EuclideanSpace.basisFun_apply, Pi.single_eq_same]
        · dsimp only [e0]
          rw [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hj]
      set Ls : Matrix (Fin (p + 1)) (Fin (p + 1)) 𝕜 := blockDiagSucc U1
      set Rs : Matrix (Fin ((n + 1) + 1)) (Fin ((n + 1) + 1)) 𝕜 := blockDiagSucc V1
      set Hs : Matrix (Fin ((n + 1) + 1)) (Fin ((n + 1) + 1)) 𝕜 := blockDiagSucc H
      set U : Matrix (Fin (p + 1)) (Fin (p + 1)) 𝕜 := U0 * Ls
      set V : Matrix (Fin ((n + 1) + 1)) (Fin ((n + 1) + 1)) 𝕜 := V0 * Hs * Rs
      have hU : U ∈ unitary (Matrix (Fin (p + 1)) (Fin (p + 1)) 𝕜) :=
        mul_mem hU0 (blockDiagSucc_mem_unitary hU1)
      have hV : V ∈ unitary (Matrix (Fin ((n + 1) + 1)) (Fin ((n + 1) + 1)) 𝕜) :=
        mul_mem (mul_mem hV0 (blockDiagSucc_mem_unitary hH)) (blockDiagSucc_mem_unitary hV1)
      have hform : Uᴴ * A * V = Lsᴴ * C * Rs := by
        dsimp only [U, V, C, Ls, Rs, Hs]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      set d : ℕ → ℝ := fun k ↦ Nat.casesOn (motive := fun _ ↦ ℝ) k ρ d1
      set e : ℕ → ℝ := fun k ↦ Nat.casesOn (motive := fun _ ↦ ℝ) k σ e1
      refine ⟨U, V, d, e, hU, hV, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [← col_apply (A := V) (i := 0) (j := i)]
        dsimp only [V]
        rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, blockDiagSucc_mulVec_single,
          blockDiagSucc_mulVec_single, hV0col]
      · intro k
        cases k with
        | zero => exact hρ
        | succ k => exact hd1 k
      · intro k
        cases k with
        | zero => exact hσ
        | succ k => exact he1 k
      · rw [hform]
        refine entries_bidiagonal_cons (Lsᴴ * C * Rs) ρ σ d1 e1 ?_ ?_ ?_
        · intro i
          have hmul : (Lsᴴ * C * Rs) *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 := by
            have hC : C *ᵥ Pi.single 0 1 = (ρ : 𝕜) • Pi.single 0 1 :=
              col_mulVec_single_of_apply C hCcol
            rw [← mulVec_mulVec, ← mulVec_mulVec, blockDiagSucc_mulVec_single, hC,
              mulVec_smul, blockDiagSucc_conjTranspose, blockDiagSucc_mulVec_single]
          have hi := congr_fun hmul i
          rwa [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero] at hi
        · intro j
          have hrow0 : ∀ t, (C * Rs) 0 t = C 0 t := by
            intro t
            rw [Matrix.mul_apply_eq_vecMul]
            induction t using Fin.cases with
            | zero => exact vecMul_blockDiagSucc_zero (fun i ↦ C 0 i) V1
            | succ t =>
              rw [vecMul_blockDiagSucc_succ]
              have hsmul : (fun k : Fin (n + 1) ↦ C 0 k.succ) = (σ : 𝕜) • Pi.single 0 1 := by
                ext k
                rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, hCrow, mul_ite, mul_one,
                  mul_zero]
              rw [hsmul, vecMul_apply_eq_sum]
              simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
              rw [← Finset.mul_sum, ← dotProduct]
              have hdot : Pi.single (0 : Fin (n + 1)) (1 : 𝕜) ⬝ᵥ (fun k ↦ V1 k t) =
                  if 0 = t then (1 : 𝕜) else 0 := by
                rw [single_dotProduct, one_mul, apply_zero_of_mulVec_single hV1 hV1e]
              rw [hdot, hCrow, mul_ite, mul_one, mul_zero]
              by_cases ht : t = 0
              · simp [ht]
              · have ht0 : 0 ≠ t := fun h ↦ ht h.symm
                simp [ht, ht0]
          rw [Matrix.mul_assoc, blockDiagSucc_conjTranspose, blockDiagSucc_mul_apply_zero,
            hrow0, hCrow]
        · intro i j
          have hsand := blockDiagSucc_mul_apply_succ_succ U1 C V1 i j
          rw [hsand]
          simpa [S] using hS i j
      · rw [singularValues_toEuclideanLin_conjTranspose_mul A hU hV]

end NASC
