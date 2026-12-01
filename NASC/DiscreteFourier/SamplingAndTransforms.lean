/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import NASC.Support.Algebra
import NASC.Support.Analysis

/-!
# Discrete Fourier analysis and sampling

Fourier matrices, circulants, radix-two recursion, aliasing, trigonometric interpolation,
Shannon sampling and Prony reconstruction. The cyclic formulas use Mathlib's
unnormalized ZMod Fourier transform `ZMod.dft` and its standard additive character, circulants
are Mathlib's `Matrix.circulant`, periodic Fourier coefficients are Mathlib's `fourierCoeffOn`
on `[0, 2π]`, and the bandlimit condition uses Mathlib's Fourier transform `𝓕` (with the
`2π` in the exponent). Analytic strip decay uses TauCeti's shifted contour bound and Mathlib's
analytic identity theorem. Prony reconstruction uses Mathlib's Vandermonde nonsingularity criterion.

The sampling proof uses Mathlib's Fourier inversion, Fourier Hilbert basis, and Parseval
identity for Fourier coefficients on an interval.

## Main definitions

* `NASC.fourierMatrix`: the cyclic Fourier matrix `(ζ^{-ij})` on `ZMod n`.
* `NASC.cyclicConvolution`: cyclic convolution on `ZMod n`.
* `NASC.fourierRoot`: the root of unity `exp(-2πi/n)`.
* `NASC.radixTwoTransform`: the radix-two even/odd recursion.

## Main results

* `NASC.fourierMatrix_gram_mulVec`: `Fᴴ F = n I` and `F x = dft x`.
* `NASC.dft_cyclicConvolution_and_mul`: the convolution theorem in both directions.
* `NASC.fourierMatrix_mul_circulant`: the Fourier matrix diagonalizes circulants.
* `NASC.fourierRoot_pow`: the bridge from `fourierRoot` to `ZMod.stdAddChar`.
* `NASC.radixTwoTransform_eq_sum`: the radix-two recursion computes the DFT.
* `NASC.fourierCoeffOn_aliasing`: aliasing of sampled Fourier coefficients.
* `NASC.norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip`: analytic strip decay.
* `NASC.existsUnique_trigonometric_interpolant`: trigonometric interpolation.
* `NASC.tsum_sinc_smul_samples_eq`: Shannon's sampling theorem.
* `NASC.existsUnique_prony_annihilator`, `NASC.exists_perm_of_expSum_samples_eq`: Prony's method.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Filter
open scoped FourierTransform
open scoped Matrix Interval Topology

/-- The unnormalized cyclic Fourier matrix in the negative-exponent convention. -/
def fourierMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j ↦ ZMod.stdAddChar (-(i * j))

/-- The entry in row `i` and column `j` of the Fourier matrix. -/
theorem fourierMatrix_apply (n : ℕ) [NeZero n] (i j : ZMod n) :
    fourierMatrix n i j = ZMod.stdAddChar (-(i * j)) := by
  rfl

/-- **Gap 13.1.** The cyclic Fourier matrix has Gram matrix $nI$ and acts by the
bundled discrete Fourier transform. -/
theorem fourierMatrix_gram_mulVec (n : ℕ) [NeZero n] :
    (fourierMatrix n)ᴴ * fourierMatrix n = (n : ℂ) • 1 ∧
      ∀ x : ZMod n → ℂ, fourierMatrix n *ᵥ x = ZMod.dft x := by
  constructor
  · have hstar (t : ZMod n) : star (ZMod.stdAddChar (-t)) = ZMod.stdAddChar t := by
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
        Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix_apply, hstar,
      ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
    rw [AddChar.sum_mulShift (i - j) (ZMod.isPrimitive_stdAddChar n), ZMod.card,
      Matrix.smul_apply, Matrix.one_apply]
    simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · intro x
    funext i
    simp only [Matrix.mulVec, dotProduct, fourierMatrix_apply, ZMod.dft_apply, smul_eq_mul,
      mul_comm i]

/-- Cyclic convolution on a finite cyclic group. -/
def cyclicConvolution {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) : ZMod n → ℂ :=
  fun j ↦ ∑ k, a k * b (j - k)

/-- Cyclic convolution evaluated at a group element. -/
theorem cyclicConvolution_apply {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) (j : ZMod n) :
    cyclicConvolution a b j = ∑ k, a k * b (j - k) := by
  rfl

/-- The Fourier transform takes cyclic convolution to pointwise multiplication. -/
theorem dft_cyclicConvolution {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) :
    ZMod.dft (cyclicConvolution a b) = ZMod.dft a * ZMod.dft b := by
  funext j
  simp only [ZMod.dft_apply, smul_eq_mul, Pi.mul_apply]
  rw [Finset.sum_mul]
  simp only [cyclicConvolution_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun t ↦ ?_
  simp only [Equiv.subRight_apply]
  have hangle : -(t * j) = -(k * j) + -((t - k) * j) := by ring
  rw [hangle, AddChar.map_add_eq_mul]
  ring

/-- **Gap 13.2.** The Fourier transform interchanges cyclic convolution and
pointwise multiplication with the unnormalized scale factor. -/
theorem dft_cyclicConvolution_and_mul {n : ℕ} [NeZero n] (a b : ZMod n → ℂ) :
    ZMod.dft (cyclicConvolution a b) = ZMod.dft a * ZMod.dft b ∧
      (n : ℂ) • ZMod.dft (a * b) = cyclicConvolution (ZMod.dft a) (ZMod.dft b) := by
  refine ⟨dft_cyclicConvolution a b, ZMod.dft.injective ?_⟩
  rw [map_smul, dft_cyclicConvolution]
  funext j
  simp only [ZMod.dft_dft, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **Gap 13.3.** The explicit Fourier similarity of a circulant, expressed
without needing a matrix inverse at a potentially empty index type. -/
theorem fourierMatrix_mul_circulant {n : ℕ} [NeZero n] (a : ZMod n → ℂ) :
    fourierMatrix n * Matrix.circulant a = Matrix.diagonal (ZMod.dft a) * fourierMatrix n := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.circulant_apply, fourierMatrix_apply,
    Matrix.diagonal_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ZMod.dft_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun k ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [mul_right_comm, ← AddChar.map_add_eq_mul]
  congr 3
  ring

/-- The negative-exponent root of unity for a transform of length $n$. -/
def fourierRoot (n : ℕ) : ℂ := Complex.exp (-(2 * Real.pi / n : ℝ) * Complex.I)

/-- The defining formula of `fourierRoot`. -/
theorem fourierRoot_def (n : ℕ) :
    fourierRoot n = Complex.exp (-(2 * Real.pi / n : ℝ) * Complex.I) := by
  rfl

/-- Powers of `fourierRoot n` are the values of Mathlib's standard additive character of
`ZMod n` at negated residues; this links the `ℕ`-indexed radix-two convention to `ZMod.dft`. -/
theorem fourierRoot_pow (n : ℕ) [NeZero n] (m : ℕ) :
    fourierRoot n ^ m = ZMod.stdAddChar (-(m : ZMod n)) := by
  have hcast : (-(m : ZMod n)) = ((-(m : ℤ) : ℤ) : ZMod n) := by push_cast; rfl
  rw [hcast, ZMod.stdAddChar_coe, fourierRoot_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The radix-two even/odd recursion on an input of length $2^k$.
The value argument is only used at indices less than the transform length. -/
def radixTwoTransform : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, a, _ => a 0
  | k + 1, a, j =>
    let l := j % (2 ^ k)
    radixTwoTransform k (fun i ↦ a (2 * i)) l +
      fourierRoot (2 ^ (k + 1)) ^ j * radixTwoTransform k (fun i ↦ a (2 * i + 1)) l

/-- The radix-two recursion at length one returns the single input value. -/
theorem radixTwoTransform_zero (a : ℕ → ℂ) (j : ℕ) : radixTwoTransform 0 a j = a 0 := by
  rfl

/-- The radix-two butterfly: the transform of length `2 ^ (k + 1)` combines the even and
odd half-length transforms at the reduced frequency `j % 2 ^ k`. -/
theorem radixTwoTransform_succ (k : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    radixTwoTransform (k + 1) a j =
      radixTwoTransform k (fun i ↦ a (2 * i)) (j % 2 ^ k) +
        fourierRoot (2 ^ (k + 1)) ^ j * radixTwoTransform k (fun i ↦ a (2 * i + 1))
          (j % 2 ^ k) := by
  rfl

/-- The even powers of a double-length Fourier root are powers of the half-length root. -/
private theorem fourierRoot_double_pow (n m : ℕ) :
    fourierRoot (n * 2) ^ (2 * m) = fourierRoot n ^ m := by
  rw [fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  by_cases hn : (n : ℂ) = 0
  · simp [hn]
  · field_simp

/-- Exponents in a Fourier power depend only on their residue modulo the transform length. -/
private theorem fourierRoot_pow_mul_mod (n : ℕ) [NeZero n] (i j : ℕ) :
    fourierRoot n ^ (i * (j % n)) = fourierRoot n ^ (i * j) := by
  simp only [fourierRoot_pow, Nat.cast_mul, ZMod.natCast_mod]

/-- **Gap 13.4.** The radix-two butterfly recursion computes the discrete
Fourier sum at every frequency `j : ℕ` (the sum is `2 ^ k`-periodic in `j`). -/
theorem radixTwoTransform_eq_sum (k : ℕ) (a : ℕ → ℂ) (j : ℕ) :
    radixTwoTransform k a j =
      ∑ i : Fin (2 ^ k), a i.val * fourierRoot (2 ^ k) ^ (i.val * j) := by
  induction k generalizing a j with
  | zero => simp [radixTwoTransform_zero]
  | succ k ih =>
    let : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
    rw [radixTwoTransform_succ, ih, ih, pow_succ]
    rw [← (finProdFinEquiv : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ k * 2)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one,
      zero_add, fourierRoot_pow_mul_mod, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_mul, one_mul, Nat.mul_assoc 2, pow_add, fourierRoot_double_pow]
    rw [Nat.add_comm 1]
    exact congrArg (_ + ·) (mul_left_comm _ _ _)

/-- Evaluating a periodic Fourier mode at an equispaced node gives the cyclic character. -/
private theorem fourier_sample_eq_stdAddChar {n : ℕ} [NeZero n] (j : ℕ) (l : ℤ) :
    fourier l ((2 * Real.pi * j / n : ℝ) : AddCircle (2 * Real.pi)) =
      ZMod.stdAddChar ((j : ZMod n) * (l : ZMod n)) := by
  have hjl : (((j : ℤ) * l : ℤ) : ZMod n) = (j : ZMod n) * (l : ZMod n) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [fourier_coe_apply, ← hjl, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- At an equispaced node the inverse Fourier factor is the corresponding root power. -/
private theorem fourierRoot_zpow_sample (n j : ℕ) (k : ℤ) :
    fourierRoot n ^ ((j : ℤ) * k) =
      fourier (-k) ((2 * Real.pi * j / n : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [fourierRoot_def, ← Complex.exp_int_mul, fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The sample mean of a mode is one precisely for frequencies divisible by the sample count. -/
private theorem sample_mean_fourier {n : ℕ} (hn : 0 < n) (l : ℤ) :
    (n : ℂ)⁻¹ * (∑ j : Fin n, fourier l
      ((2 * Real.pi * j.val / n : ℝ) : AddCircle (2 * Real.pi))) =
      if (n : ℤ) ∣ l then 1 else 0 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  simp only [fourier_sample_eq_stdAddChar]
  have hsum : (∑ j : Fin n, ZMod.stdAddChar ((j.val : ZMod n) * (l : ZMod n))) =
      ∑ j : ZMod n, ZMod.stdAddChar (j * (l : ZMod n)) := by
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
    have hj : (j.val : ZMod n) = ZMod.finEquiv n j := by
      cases n with
      | zero => exact j.elim0
      | succ n => exact ZMod.natCast_zmod_val (n := n + 1) j
    rw [hj]
    rfl
  rw [hsum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  · simp

/-- Summing over the congruence class of a frequency amounts to summing over its
integer shifts by the sampling period. -/
private theorem tsum_ite_dvd_sub_eq (c : ℤ → ℂ) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (∑' l : ℤ, if (n : ℤ) ∣ l - k then c l else 0) = ∑' l : ℤ, c (k + l * n) := by
  classical
  let S : Set ℤ := {l | (n : ℤ) ∣ l - k}
  let g (l : ℤ) : S := ⟨k + l * n, by
    simp only [S, mem_ofPred_eq, add_sub_cancel_left]
    exact dvd_mul_left _ _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro l m h
      apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
      exact add_left_cancel (congrArg Subtype.val h)
    · rintro ⟨l, hl⟩
      obtain ⟨a, ha⟩ := hl
      exact ⟨a, Subtype.ext (by dsimp only [g]; linarith only [ha])⟩
  calc
    _ = ∑' l : ℤ, S.indicator c l := by
      apply tsum_congr
      intro l
      by_cases hl : (n : ℤ) ∣ l - k
      · rw [ite_eq_left hl, indicator_of_mem hl]
      · rw [ite_eq_right hl, indicator_of_notMem hl]
    _ = ∑' l : S, c l.val := (tsum_subtype S c).symm
    _ = _ := ((Equiv.ofBijective g hg).tsum_eq (fun l : S ↦ c l.val)).symm

/-- **Gap 13.5.** Fourier sampling aliases exactly the congruent frequencies
when the continuous Fourier coefficients on `[0, 2π]` (Mathlib's `fourierCoeffOn`) are
absolutely summable. -/
theorem fourierCoeffOn_aliasing (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hs : Summable fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos f k‖) {n : ℕ} (hn : 0 < n)
    (k : ℤ) :
    ((n : ℂ)⁻¹ * ∑ j : Fin n, f (2 * Real.pi * j.val / n) *
      fourierRoot n ^ ((j.val : ℤ) * k)) =
      ∑' l : ℤ, fourierCoeffOn Real.two_pi_pos f (k + l * n) := by
  classical
  let T := 2 * Real.pi
  let : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 f,
    AddCircle.liftIco_zero_continuous (by simpa [T] using (hper 0).symm) hf.continuousOn⟩
  let c : ℤ → ℂ := fourierCoeffOn Real.two_pi_pos f
  have hc (l : ℤ) : fourierCoeff F l = c l := by
    simpa [F, c, T] using fourierCoeff_liftIco_eq (T := 2 * Real.pi) (a := 0) f l
  have hsF : Summable (fourierCoeff F) := by
    rw [funext hc]
    exact hs.of_norm
  let x (j : Fin n) := 2 * Real.pi * j.val / n
  have hF (j : Fin n) : F (x j) = f (x j) := by
    apply AddCircle.liftIco_coe_apply
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hj : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
    refine ⟨by dsimp only [x]; positivity, ?_⟩
    simp only [zero_add, x, T, div_lt_iff₀ hn']
    exact mul_lt_mul_of_pos_left hj Real.two_pi_pos
  have hseries (j : Fin n) : Summable (fun l : ℤ ↦ c l * fourier l (x j : AddCircle T)) ∧
      (∑' l, c l * fourier l (x j : AddCircle T)) = f (x j) := by
    have h := has_pointwise_sum_fourier_series_of_summable hsF (x j : AddCircle T)
    simp only [hc, smul_eq_mul, hF] at h
    exact ⟨h.summable, h.tsum_eq⟩
  have hsample (j : Fin n) : f (2 * Real.pi * j.val / n) =
      ∑' l : ℤ, c l * fourier l (x j : AddCircle T) := (hseries j).2.symm
  simp_rw [hsample, ← tsum_mul_right, ← Summable.tsum_finsetSum
    (fun j _ ↦ (hseries j).1.mul_right _), ← tsum_mul_left]
  calc
    _ = ∑' l : ℤ, c l * ((n : ℂ)⁻¹ * ∑ j : Fin n, fourier (l - k) (x j : AddCircle T)) := by
      apply tsum_congr
      intro l
      rw [mul_left_comm (c l) ((n : ℂ)⁻¹)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourierRoot_zpow_sample, sub_eq_add_neg, fourier_add, mul_assoc]
    _ = _ := by
      dsimp only [x, T]
      simp_rw [sample_mean_fourier hn, mul_ite, mul_one, mul_zero]
      exact tsum_ite_dvd_sub_eq c hn k

/-- **Gap 13.6.** The $2n$ equispaced samples determine the $2n$ coefficients
in the half-open trigonometric frequency band. For `n = 0` both index types are empty. -/
theorem existsUnique_trigonometric_interpolant {n : ℕ} (y : Fin (2 * n) → ℂ) :
    ∃! c : Fin (2 * n) → ℂ, ∀ j : Fin (2 * n),
      (∑ k : Fin (2 * n), c k * Complex.exp
        (((k.val : ℝ) - n) * (Real.pi * j.val / n) * Complex.I)) = y j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun _ _ ↦ funext fun i ↦ i.elim0⟩
  let θ (j : Fin (2 * n)) : ℝ := Real.pi * j.val / n
  let z (j : Fin (2 * n)) : ℂ := Circle.exp (θ j)
  let b (j : Fin (2 * n)) : ℂ := Complex.exp (-(n : ℂ) * θ j * Complex.I)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hθ (j : Fin (2 * n)) : θ j ∈ Set.Ico 0 (2 * Real.pi) := by
    have hj : (j.val : ℝ) < 2 * (n : ℝ) := by exact_mod_cast j.isLt
    refine ⟨by dsimp only [θ]; positivity, (div_lt_iff₀ hnR).2 ?_⟩
    linarith only [mul_lt_mul_of_pos_left hj Real.pi_pos]
  have hz : Function.Injective z := by
    intro i j hij
    have he := Circle.exp_injOn_Ico (sub_zero (2 * Real.pi)).le (hθ i) (hθ j)
      (Subtype.coe_injective hij)
    dsimp only [θ] at he
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hnR.ne').mp he)
  let V := Matrix.vandermonde z
  let A := Matrix.diagonal b * V
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_mul,
      Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA y
  have hsample (d : Fin (2 * n) → ℂ) (j : Fin (2 * n)) :
      (A *ᵥ d) j = ∑ k : Fin (2 * n), d k * Complex.exp
        (((k.val : ℝ) - n) * (Real.pi * j.val / n) * Complex.I) := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.diagonal_mul, V, Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm _ (d k)]
    congr 1
    dsimp only [z, b]
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  refine ⟨c, fun j ↦ (hsample c j).symm.trans (congrFun hc j), fun d hd ↦ ?_⟩
  apply Matrix.mulVec_injective_of_isUnit hA
  funext j
  exact (hsample d j).trans ((hd j).trans (congrFun hc j).symm)

/-- Real periodicity extends to a holomorphic strip by the identity theorem. -/
private theorem eq_add_of_analyticOnNhd_strip_periodic {f : ℂ → ℂ} {a T : ℝ}
    (ha : 0 < a) (hf : AnalyticOnNhd ℂ f {z | |z.im| < a})
    (hper : Function.Periodic (fun x : ℝ ↦ f x) T) :
    ∀ z : ℂ, |z.im| < a → f (z + T) = f z := by
  let s : Set ℂ := {z | |z.im| < a}
  have hs : IsPreconnected s := by
    have h : s = Complex.imLm ⁻¹' Ioo (-a) a := by
      ext z
      exact (abs_lt : |z.im| < a ↔ -a < z.im ∧ z.im < a)
    rw [h]
    exact ((convex_Ioo (-a) a).linear_preimage Complex.imLm).isPreconnected
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (z + T)) s := by
    apply hf.comp (analyticOnNhd_id.add analyticOnNhd_const)
    intro z hz
    simp only [s, mem_ofPred_eq, Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero] at hz ⊢
    exact hz
  have hcoe : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ContinuousWithinAt, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) (x := 0)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using hx
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, f (z + T) = f z :=
    hcoe.frequently (Eventually.of_forall fun x : ℝ ↦ by
      simpa only [Complex.ofReal_add] using hper x).frequently
  exact hg.eqOn_of_preconnected_of_frequently_eq hf hs
    (by simpa only [s, mem_ofPred_eq, Complex.zero_im, abs_zero] using ha) hfreq

/-- Fourier coefficients of a periodic analytic restriction are bounded by the
exponential with the full open-strip width. -/
theorem norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip {f : ℂ → ℂ} {a M : ℝ}
    (ha : 0 < a) (hf : AnalyticOnNhd ℂ f {z | |z.im| < a})
    (hM : ∀ z, |z.im| < a → ‖f z‖ ≤ M)
    (hper : Function.Periodic (fun x : ℝ ↦ f x) (2 * Real.pi)) (k : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ f x) k‖ ≤ M * Real.exp (-(a * |(k : ℝ)|)) := by
  let T := 2 * Real.pi
  let : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let F : AddCircle T → ℂ := hper.lift
  have hF (x : ℝ) : F x = f x := hper.lift_coe x
  have hc : fourierCoeff F k = fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ f x) k := by
    simpa only [zero_add, hF] using TauCeti.fourierCoeff_eq_fourierCoeffOn 0 F k
  have hcont : Continuous (fun δ : ℝ ↦ M * Real.exp (-(δ * |(k : ℝ)|))) := by fun_prop
  apply ge_of_tendsto (hcont.continuousWithinAt (s := Iio a) (x := a))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with δ hδ hδpos
  have hsub : {z : ℂ | |z.im| ≤ δ} ⊆ {z : ℂ | |z.im| < a} :=
    fun z hz ↦ (show |z.im| ≤ δ from hz).trans_lt hδ
  have hd := TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip (f := F)
    (show 0 ≤ δ from hδpos.le) hF
    (fun z hz ↦ eq_add_of_analyticOnNhd_strip_periodic ha hf hper z (hsub hz))
    (hf.differentiableOn.mono hsub) (fun z hz ↦ hM z (hsub hz)) k
  rw [hc] at hd
  convert hd using 3
  dsimp only [T]
  field_simp [Real.pi_ne_zero]

/-- Parseval's identity polarized for two functions on a finite interval. -/
theorem hasSum_conj_fourierCoeffOn_mul {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    HasSum (fun k : ℤ ↦ star (fourierCoeffOn hab f k) * fourierCoeffOn hab g k)
      ((b - a)⁻¹ • ∫ t in a..b, star (f t) * g t) := by
  let T := b - a
  let : Fact (0 < T) := ⟨sub_pos.mpr hab⟩
  have hT : a + T = b := add_sub_cancel a b
  have hf' : MemLp (AddCircle.liftIoc T a f) 2 (AddCircle.haarAddCircle (T := T)) := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa only [hT] using hf
  have hg' : MemLp (AddCircle.liftIoc T a g) 2 (AddCircle.haarAddCircle (T := T)) := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa only [hT] using hg
  let F := hf'.toLp (AddCircle.liftIoc T a f)
  let G := hg'.toLp (AddCircle.liftIoc T a g)
  have hF (k : ℤ) : fourierBasis.repr F k = fourierCoeffOn hab f k := by
    rw [fourierBasis_repr, fourierCoeff_congr_ae hf'.coeFn_toLp, fourierCoeff_liftIoc_eq]
    simp only [hT]
  have hG (k : ℤ) : fourierBasis.repr G k = fourierCoeffOn hab g k := by
    rw [fourierBasis_repr, fourierCoeff_congr_ae hg'.coeFn_toLp, fourierCoeff_liftIoc_eq]
    simp only [hT]
  have hI : inner ℂ F G = T⁻¹ • ∫ t in a..b, star (f t) * g t := by
    rw [MeasureTheory.L2.inner_def, ← hT, ← AddCircle.integral_liftIoc_eq_intervalIntegral,
      ← AddCircle.integral_haarAddCircle]
    apply integral_congr_ae
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with t ht ht'
    rw [ht, ht']
    let r := AddCircle.equivIoc T a t
    have hrt : ((r : ℝ) : AddCircle T) = t := AddCircle.coe_equivIoc
    rw [← hrt, AddCircle.liftIoc_coe_apply r.2, AddCircle.liftIoc_coe_apply r.2,
      AddCircle.liftIoc_coe_apply r.2, RCLike.inner_apply']
    rfl
  -- Expand the L² inner product in Mathlib's Fourier Hilbert basis.
  rw [← hI]
  have he (k : ℤ) : inner ℂ F (fourierBasis k) * inner ℂ (fourierBasis k) G =
      star (fourierCoeffOn hab f k) * fourierCoeffOn hab g k := by
    rw [← inner_conj_symm, ← fourierBasis.repr_apply_apply, ← fourierBasis.repr_apply_apply, hF, hG]
    rfl
  simpa only [he] using fourierBasis.hasSum_inner_mul_inner F G

/-- On a symmetric interval, the oscillatory integral is a sinc factor times the
length of the interval. -/
private theorem integral_cexp_mul_I_symm {a : ℝ} (c : ℝ) :
    (∫ t in -a..a, Complex.exp ((t * c : ℝ) * Complex.I)) =
      (2 * a * Real.sinc (a * c) : ℝ) := by
  by_cases hc : c = 0
  · simp [hc, intervalIntegral.integral_const, two_mul, sub_neg_eq_add, Complex.real_smul]
  · rw [intervalIntegral.integral_comp_mul_right (f := fun t : ℝ ↦ Complex.exp (t * Complex.I))
      hc, neg_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hc]

/-- The Fourier coefficient of the frequency-domain plane wave on the symmetric
band is a sinc value. -/
private theorem fourierCoeffOn_planeWave_eq_sinc {a : ℝ} (ha : 0 < a) (x : ℝ) (k : ℤ) :
    fourierCoeffOn (neg_lt_self ha)
        (fun t : ℝ ↦ Complex.exp ((-(2 * Real.pi * t * x) : ℝ) * Complex.I)) (-k) =
      (Real.sinc (2 * Real.pi * a * x - k * Real.pi) : ℂ) := by
  let c := 2 * Real.pi * ((k : ℝ) / (a - -a) - x)
  have he (t : ℝ) :
      fourier (-(-k)) (t : AddCircle (a - -a)) • Complex.exp ((-(2 * Real.pi * t * x) : ℝ) *
        Complex.I) = Complex.exp ((t * c : ℝ) * Complex.I) := by
    rw [fourier_coe_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    dsimp only [c]
    push_cast
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [ha']
    ring
  rw [fourierCoeffOn_eq_integral]
  simp_rw [he]
  rw [integral_cexp_mul_I_symm, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  have hc : a * c = -(2 * Real.pi * a * x - (k : ℝ) * Real.pi) := by
    dsimp only [c]
    field_simp [ha.ne']
    ring
  rw [hc, Real.sinc_neg]
  field_simp [ha.ne']
  ring

/-- If the Fourier transform vanishes outside a compact band, inversion can be
evaluated by integrating just over that band. -/
private theorem inverseFourier_eq_symmetric_interval {f : ℝ → ℂ}
    (hf : Continuous f) (hL1 : Integrable f) {a : ℝ} (ha : 0 < a)
    (hz : ∀ t ∉ Icc (-a) a, 𝓕 f t = 0)
    (hint : Integrable (𝓕 f)) (x : ℝ) :
    (∫ t in -a..a, Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) • 𝓕 f t) = f x := by
  rw [intervalIntegral.integral_of_le (neg_le_self ha.le), ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
    rw [hz t ht, smul_zero])]
  -- The ordinary Fourier inversion theorem applies since the transform is integrable.
  simpa only [Real.fourierInv_eq', Real.inner_apply, mul_assoc] using
    congrFun (hf.fourierInv_fourier_eq hL1 hint) x

/-- Fourier inversion identifies the Fourier coefficients of a band with the
samples on its reciprocal grid. -/
private theorem fourierCoeffOn_band_eq_sample {f : ℝ → ℂ} {a M : ℝ}
    (ha : 0 < a) (hM : M = 2 * Real.pi * a)
    (hinv : ∀ x : ℝ,
      (∫ t in -a..a, Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) • 𝓕 f t) =
        f x) (k : ℤ) :
    fourierCoeffOn (neg_lt_self ha) (𝓕 f) (-k) =
      ((a - -a)⁻¹ : ℝ) • f (k * Real.pi / M) := by
  rw [fourierCoeffOn_eq_integral, ← hinv, one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_coe_apply]
  congr 2
  rw [hM]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [ha', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- Products of two square-summable scalar sequences have summable absolute values. -/
private theorem summable_norm_conj_mul_of_sq {f g : ℤ → ℂ}
    (hf : Summable (fun i ↦ ‖f i‖ ^ 2)) (hg : Summable (fun i ↦ ‖g i‖ ^ 2)) :
    Summable (fun i ↦ ‖star (f i) * g i‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ ((hf.add hg).div_const 2)
  intro i
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

/-- The Fourier transform of an integrable bandlimited function is continuous and has
compact support inside the specified symmetric band. -/
private theorem fourier_band_support {f : ℝ → ℂ} (hL1 : Integrable f)
    {a L : ℝ} (hLa : L ≤ 2 * Real.pi * a)
    (hband : ∀ t : ℝ, L < 2 * Real.pi * |t| → 𝓕 f t = 0) :
    Continuous (𝓕 f) ∧ HasCompactSupport (𝓕 f) ∧
      ∀ t ∉ Icc (-a) a, 𝓕 f t = 0 := by
  have hz (t : ℝ) (ht : t ∉ Icc (-a) a) : 𝓕 f t = 0 := by
    apply hband
    have ht' : a < |t| := lt_of_not_ge fun h ↦ ht (abs_le.mp h)
    exact hLa.trans_lt (mul_lt_mul_of_pos_left ht' Real.two_pi_pos)
  exact ⟨VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hL1,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun t ht ↦ not_not.mp fun h ↦ ht (hz t h)), hz⟩

/-- After multiplying by the band's length, the product of the plane-wave and signal
coefficients is the sinc interpolation term. -/
private theorem fourierCoeffOn_band_product_eq_sinc_sample {a M : ℝ}
    (ha : 0 < a) (hMa : M = 2 * Real.pi * a) {f : ℝ → ℂ}
    (hinv : ∀ x : ℝ,
      (∫ t in -a..a, Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) • 𝓕 f t) =
        f x) (x : ℝ) (k : ℤ) :
    ((a - -a : ℝ) : ℂ) *
      (star (fourierCoeffOn (neg_lt_self ha)
        (fun t : ℝ ↦ Complex.exp ((-(2 * Real.pi * t * x) : ℝ) * Complex.I)) (-k)) *
        fourierCoeffOn (neg_lt_self ha) (𝓕 f) (-k)) =
      Real.sinc (M * x - k * Real.pi) • f (k * Real.pi / M) := by
  rw [fourierCoeffOn_planeWave_eq_sinc ha x k, fourierCoeffOn_band_eq_sample ha hMa hinv k,
    ← hMa, Complex.star_def, Complex.conj_ofReal, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_inv]
  let T : ℂ := ((a - -a : ℝ) : ℂ)
  have hT : T ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (neg_lt_self ha)).ne'
  change T * (_ * (T⁻¹ * _)) = _
  rw [mul_left_comm T, ← mul_assoc T, mul_inv_cancel₀ hT, one_mul]

/-- **Gap 13.8.** A continuous integrable function whose Fourier transform vanishes at all
angular frequencies above `L` admits absolutely convergent cardinal reconstruction from its
samples with spacing `π / M`, `M ≥ L`. Mathlib's `𝓕` has `exp (-2πi x ξ)` in the integrand, so
angular frequency `2πξ` corresponds to `𝓕 f ξ`. -/
theorem tsum_sinc_smul_samples_eq {f : ℝ → ℂ} (hf : Continuous f) (hL1 : Integrable f)
    {L M : ℝ} (hL : 0 < L) (hM : L ≤ M)
    (hband : ∀ ξ : ℝ, L < 2 * Real.pi * |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ ‖Real.sinc (M * x - k * Real.pi) • f (k * Real.pi / M)‖) ∧
      (∑' k : ℤ, Real.sinc (M * x - k * Real.pi) • f (k * Real.pi / M)) = f x := by
  let a := M / (2 * Real.pi)
  have hMpos : 0 < M := hL.trans_le hM
  have ha : 0 < a := div_pos hMpos Real.two_pi_pos
  have hMa : M = 2 * Real.pi * a := by
    dsimp only [a]
    field_simp [Real.pi_ne_zero]
  obtain ⟨hcont, hc, hz⟩ := fourier_band_support hL1 (hMa ▸ hM) hband
  have hint : Integrable (𝓕 f) := hcont.integrable_of_hasCompactSupport hc
  have hinv := inverseFourier_eq_symmetric_interval hf hL1 ha hz hint
  let E (t : ℝ) := Complex.exp ((-(2 * Real.pi * t * x) : ℝ) * Complex.I)
  have hcontE : Continuous E := by dsimp only [E]; fun_prop
  have hE (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let U := volume.restrict (Ioc (-a) a)
  have : IsFiniteMeasure U := by dsimp only [U]; infer_instance
  have hEF : MemLp E 2 U := MemLp.of_bound hcontE.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ (hE t).le)
  have hFF : MemLp (𝓕 f) 2 U :=
    (hcont.memLp_of_hasCompactSupport (μ := volume) hc).mono_measure Measure.restrict_le_self
  let h := neg_lt_self ha
  have hstar (t : ℝ) : star (E t) =
      Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) := by
    simp only [E, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.ofReal_neg, map_neg,
      Complex.conj_ofReal, Complex.conj_I, neg_mul_neg]
  let T := a - -a
  have hT : T ≠ 0 := (sub_pos.mpr h).ne'
  have hsum := hasSum_conj_fourierCoeffOn_mul h hEF hFF
  have hI : (∫ t in -a..a, star (E t) * 𝓕 f t) = f x := by
    simp_rw [hstar, ← smul_eq_mul]
    exact hinv x
  rw [hI] at hsum
  have hsum' := (Equiv.neg ℤ).hasSum_iff.mpr hsum
  have hterm (k : ℤ) :
      (T : ℂ) * (star (fourierCoeffOn h E (-k)) * fourierCoeffOn h (𝓕 f) (-k)) =
        Real.sinc (M * x - k * Real.pi) • f (k * Real.pi / M) :=
    fourierCoeffOn_band_product_eq_sinc_sample ha hMa hinv x k
  refine ⟨?_, ?_⟩
  · have hAbs := summable_norm_conj_mul_of_sq
      (hasSum_sq_fourierCoeffOn h hEF).summable
      (hasSum_sq_fourierCoeffOn h hFF).summable
    have hAbs' := (hAbs.comp_injective (Equiv.neg ℤ).injective).mul_left ‖(T : ℂ)‖
    simpa only [Function.comp_def, Equiv.neg_apply, ← norm_mul, hterm] using hAbs'
  · have hcancel : (T : ℂ) * (a - -a)⁻¹ • f x = f x := by
      rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT), one_mul]
    have hscaled := hsum'.mul_left (T : ℂ)
    rw [hcancel] at hscaled
    exact (by
      simpa only [Function.comp_def, Equiv.neg_apply, hterm] using hscaled :
        HasSum (fun k : ℤ ↦ Real.sinc (M * x - k * Real.pi) • f (k * Real.pi / M))
          (f x)).tsum_eq

/-- The monic modal product decomposes into its leading term and lower coefficients
(`Polynomial.Monic.as_sum` at degree `n`). -/
private theorem prony_product_eq_X_pow_add_sum {n : ℕ} (z : Fin n → ℂ) :
    let P := ∏ j, (Polynomial.X - Polynomial.C (z j))
    Polynomial.X ^ n + ∑ k : Fin n, Polynomial.monomial k.val (P.coeff k.val) = P := by
  intro P
  have hmonic : P.Monic := Polynomial.monic_prod_X_sub_C z Finset.univ
  have hdegree : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _
      (fun j _ ↦ Polynomial.monic_X_sub_C (z j))]
    simp
  conv_rhs => rw [hmonic.as_sum, hdegree]
  simp only [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.monomial k (P.coeff k)),
    Polynomial.C_mul_X_pow_eq_monomial]

/-- The coefficients of the modal product satisfy the Hankel recurrence. -/
private theorem prony_product_solves {n : ℕ} (z c : Fin n → ℂ) (l : Fin n) :
    let P := ∏ j, (Polynomial.X - Polynomial.C (z j))
    let h := fun k : ℕ ↦ ∑ j, c j * z j ^ k
    (∑ k : Fin n, P.coeff k.val * h (k.val + l.val)) = -h (n + l.val) := by
  intro P h
  have hroot (j : Fin n) : P.eval (z j) = 0 := by
    dsimp only [P]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (z j))
  have hcoeff (j : Fin n) : (∑ k : Fin n, P.coeff k.val * z j ^ k.val) = -(z j ^ n) := by
    have heval :
        (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.monomial k.val (P.coeff k.val)).eval (z j) =
          P.eval (z j) :=
      congrArg (Polynomial.eval (z j)) (prony_product_eq_X_pow_add_sum z)
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial, hroot] at heval
    linear_combination heval
  calc
    _ = ∑ j, (c j * z j ^ l.val) * (∑ k : Fin n, P.coeff k.val * z j ^ k.val) := by
      simp only [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      ring
    _ = _ := by
      simp only [h, hcoeff, pow_add, ← Finset.sum_neg_distrib, mul_neg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- **Gap 13.10.** For distinct modes `z` and nonzero amplitudes `c`, the Hankel matrix of
the moments factors through the Vandermonde matrix and is nonsingular, the Prony annihilating
polynomial is uniquely determined by the Hankel equations and is the product of the modal
factors, and the amplitudes are the unique solution of the Vandermonde system. -/
theorem existsUnique_prony_annihilator {n : ℕ} (z c : Fin n → ℂ)
    (hz : Function.Injective z) (hc : ∀ j, c j ≠ 0) :
    let h := fun k : ℕ ↦ ∑ j, c j * z j ^ k
    let V : Matrix (Fin n) (Fin n) ℂ := fun k j ↦ z j ^ k.val
    let H : Matrix (Fin n) (Fin n) ℂ := fun k l ↦ h (k.val + l.val)
    let solves := fun p : Fin n → ℂ ↦ ∀ l : Fin n,
      (∑ k, p k * h (k.val + l.val)) = -h (n + l.val)
    H = V * Matrix.diagonal c * Vᵀ ∧ H.det ≠ 0 ∧ (∃! p, solves p) ∧
      (∀ p, solves p → (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.monomial k.val (p k)) =
        ∏ j, (Polynomial.X - Polynomial.C (z j))) ∧
      ∀ d : Fin n → ℂ, V *ᵥ d = (fun k : Fin n ↦ h k.val) ↔ d = c := by
  classical
  intro h V H solves
  have hV : V = (Matrix.vandermonde z)ᵀ := by rfl
  have hVdet : V.det ≠ 0 := by
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hfactor : H = V * Matrix.diagonal c * Vᵀ := by
    ext k l
    rw [Matrix.mul_apply]
    dsimp only [H, h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal c V k j, Matrix.transpose_apply, pow_add]
    dsimp only [V]
    ring
  have hHdet : H.det ≠ 0 := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hVdet (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i)) hVdet
  let P := ∏ j, (Polynomial.X - Polynomial.C (z j))
  let q : Fin n → ℂ := fun k ↦ P.coeff k.val
  have hq : solves q := prony_product_solves z c
  have hsol (p : Fin n → ℂ) (hp : solves p) : p = q := by
    apply Matrix.mulVec_injective_of_det_ne_zero hHdet
    funext l
    simpa only [Matrix.mulVec, dotProduct, H, Nat.add_comm, mul_comm] using (hp l).trans (hq l).symm
  refine ⟨hfactor, hHdet, ⟨q, hq, hsol⟩, fun p hp ↦ ?_, fun d ↦ ?_⟩
  · rw [hsol p hp]
    exact prony_product_eq_X_pow_add_sum z
  · have hcV : V *ᵥ c = fun k : Fin n ↦ h k.val := by
      funext k
      simp only [Matrix.mulVec, dotProduct, V, h, mul_comm]
    rw [← hcV]
    exact (Matrix.mulVec_injective_of_det_ne_zero hVdet).eq_iff

/-- **Gap 13.10.** Two exponential sums with nonzero coefficients and distinct exponents
in the same principal strip agree up to relabelling if their first `2 * n` samples agree. -/
theorem exists_perm_of_expSum_samples_eq {n : ℕ}
    (φ ψ c d : Fin n → ℂ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (hφim : ∀ j, (φ j).im ∈ Set.Ico (-Real.pi) Real.pi)
    (hψim : ∀ j, (ψ j).im ∈ Set.Ico (-Real.pi) Real.pi)
    (hsamples : ∀ k : Fin (2 * n),
      (∑ j, c j * Complex.exp (φ j * k.val)) = ∑ j, d j * Complex.exp (ψ j * k.val)) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, φ j = ψ (e j) ∧ c j = d (e j) := by
  classical
  let z : Fin n → ℂ := Complex.exp ∘ φ
  let w : Fin n → ℂ := Complex.exp ∘ ψ
  have hz : Function.Injective z := fun i j h ↦
    hφ (exp_injOn_im_mem_Ico (hφim i) (hφim j) h)
  have hw : Function.Injective w := fun i j h ↦
    hψ (exp_injOn_im_mem_Ico (hψim i) (hψim j) h)
  have hs (k : ℕ) (hk : k < 2 * n) : (∑ j, c j * z j ^ k) = ∑ j, d j * w j ^ k := by
    simpa only [z, w, Function.comp_apply, ← Complex.exp_nat_mul, mul_comm (k : ℂ)] using
      hsamples ⟨k, hk⟩
  obtain ⟨_, _, ⟨p, hp, _⟩, hpz, hcz⟩ := existsUnique_prony_annihilator z c hz hc
  obtain ⟨_, _, _, hpw, _⟩ := existsUnique_prony_annihilator w d hw hd
  have hp' (l : Fin n) :
      (∑ k : Fin n, p k * (∑ j, d j * w j ^ (k.val + l.val))) =
        -(∑ j, d j * w j ^ (n + l.val)) := by
    have hkl (k : Fin n) : k.val + l.val < 2 * n := by omega
    have hnl : n + l.val < 2 * n := by omega
    simpa only [← hs _ hnl, fun k : Fin n ↦ (hs _ (hkl k)).symm] using hp l
  obtain ⟨e, he⟩ := exists_perm_of_prod_X_sub_C_eq hz ((hpz p hp).symm.trans (hpw p hp'))
  have hcd : (fun i ↦ d (e i)) = c := by
    apply (hcz _).mp
    funext k
    calc
      _ = ∑ j, d j * w j ^ k.val := by
        dsimp only [Matrix.mulVec, dotProduct]
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        rw [he i, mul_comm]
      _ = _ := (hs k.val (by omega)).symm
  exact ⟨e, fun j ↦
    ⟨exp_injOn_im_mem_Ico (hφim j) (hψim (e j)) (he j), (congrFun hcd j).symm⟩⟩

end NASC
