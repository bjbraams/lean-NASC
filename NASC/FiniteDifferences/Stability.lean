/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import NASC.Support.LinearAlgebra

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Finite difference methods

Discrete Laplacians and maximum principles, power stability, CFL and theta-method bounds,
and positivity-preserving stepping. Viscosity solutions and the Barles–Souganidis theorem for
monotone schemes are in `NASC.ViscositySolutions`.
The Lax equivalence proof uses Mathlib's Banach–Steinhaus theorem, and the CFL proof uses
Mathlib's smooth bump functions. The periodic stability proof uses the discrete Fourier
equivalence `ZMod.dft` and the Euclidean operator norm of diagonal matrices
`Matrix.l2_opNorm_diagonal` from Mathlib. The heat stepping proof uses Mathlib's
Hermitian spectral theorem and identifies its spectrum using the discrete sine modes.

## Main definitions

* `NASC.tridiagonalToeplitz`: the symmetric tridiagonal Toeplitz matrix `tridiag(b, a, b)`.
* `NASC.fivePointLaplacian`, `NASC.GridBoundaryNonpos`: the five-point Laplacian on a square
  grid and nonpositive boundary data.
* `NASC.kreissConstant`: the Kreiss resolvent constant, valued in `ℝ≥0∞`.

## Main results

* `NASC.tridiagonalToeplitz_mulVec_sine`: discrete sine eigenvectors.
* `NASC.fivePoint_nonpos_of_boundary_nonpos`: the discrete maximum principle.
* `NASC.fivePointLaplacian_sub_barrier`, `NASC.fivePoint_error_le_of_defect`: the barrier
  identity and the `h² M / 96` error bound.
* `NASC.stable_iff_convergent_of_consistent` (Lax equivalence), `NASC.vonNeumann_power_bounded_iff`,
  `NASC.cfl_of_threePoint_convergence`, `NASC.norm_heatThetaMatrix_pow_le_one`,
  `NASC.kreissConstant_le_iSup_pow_and_le` (Kreiss matrix theorem), `NASC.shuOsher_nonneg`.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal Topology ContDiff

/-- The symmetric tridiagonal Toeplitz matrix with constant diagonal and off-diagonal. -/
def tridiagonalToeplitz (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  symmTridiagonal (fun _ ↦ a) (fun _ ↦ b) n

/-- The tridiagonal Toeplitz matrix is the symmetric tridiagonal matrix with constant
diagonal and off-diagonal. -/
theorem tridiagonalToeplitz_eq_symmTridiagonal (n : ℕ) (a b : ℝ) :
    tridiagonalToeplitz n a b = symmTridiagonal (fun _ ↦ a) (fun _ ↦ b) n := by
  unfold tridiagonalToeplitz
  rfl

/-- The entries of `tridiagonalToeplitz n a b`. -/
theorem tridiagonalToeplitz_apply (n : ℕ) (a b : ℝ) (i j : Fin n) :
    tridiagonalToeplitz n a b i j =
      if i = j then a else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0 := by
  rw [tridiagonalToeplitz_eq_symmTridiagonal, symmTridiagonal_apply]
  by_cases h₁ : i.val + 1 = j.val <;> by_cases h₂ : j.val + 1 = i.val <;> simp [h₁, h₂]

/-- A tridiagonal Toeplitz matrix acts by a three-point stencil on a sequence with zero
Dirichlet boundary values. -/
theorem tridiagonalToeplitz_mulVec_of_zero_boundary {n : ℕ} (a b : ℝ)
    (w : ℕ → ℝ) (h₀ : w 0 = 0) (hₙ : w (n + 1) = 0) (i : Fin n) :
    (tridiagonalToeplitz n a b *ᵥ (fun k : Fin n ↦ w (k.val + 1))) i =
      a * w (i.val + 1) + b * w i.val + b * w (i.val + 2) := by
  have hentries (k : Fin n) : tridiagonalToeplitz n a b i k * w (k.val + 1) =
      (if k = i then a * w (k.val + 1) else 0) +
      (if k.val + 1 = i.val then b * w (k.val + 1) else 0) +
      (if k.val = i.val + 1 then b * w (k.val + 1) else 0) := by
    rw [tridiagonalToeplitz_apply]
    by_cases hk : k = i
    · subst k
      simp
    · have hki := Ne.symm hk
      have he : i.val + 1 = k.val ↔ k.val = i.val + 1 := eq_comm
      by_cases hl : k.val + 1 = i.val <;> by_cases hr : k.val = i.val + 1
      · omega
      all_goals simp [hk, hki, he, hl, hr, show i.val + 1 + 1 ≠ i.val by omega]
  have hleft : (∑ k : Fin n, if k.val + 1 = i.val then b * w (k.val + 1) else 0) = b * w i.val := by
    by_cases hi : i.val = 0
    · simp [hi, h₀]
    · let k₀ : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk : k₀.val + 1 = i.val := by dsimp [k₀]; omega
        rw [ite_eq_left hk]
        rw [hk]
      · intro k _ hne
        exact ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [k₀]; omega))
      · simp
  have hright : (∑ k : Fin n, if k.val = i.val + 1 then b * w (k.val + 1) else 0) =
      b * w (i.val + 2) := by
    by_cases hi : i.val + 1 < n
    · let k₀ : Fin n := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        exact ite_eq_right fun h ↦ hk (Fin.ext h)
      · simp
    · have hi' : i.val + 1 = n := by have := i.isLt; omega
      have hr' (k : Fin n) : k.val ≠ i.val + 1 := by have := k.isLt; omega
      have hs : i.val + 2 = n + 1 := by omega
      simp [hr', hs, hₙ]
  simp only [mulVec, dotProduct, hentries, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hleft, hright]

/-- **Gap 16.2.** The discrete sine functions are the eigenvectors of
the tridiagonal Dirichlet matrix. -/
theorem tridiagonalToeplitz_mulVec_sine {n : ℕ} (a b : ℝ) (j : Fin n) :
    let θ := Real.pi * ((j.val : ℝ) + 1) / (n + 1)
    let v := fun i : Fin n ↦ Real.sin (θ * (i.val + 1))
    v ≠ 0 ∧ tridiagonalToeplitz n a b *ᵥ v = (a + 2 * b * Real.cos θ) • v := by
  let θ := Real.pi * ((j.val : ℝ) + 1) / (n + 1)
  let s (x : ℝ) := Real.sin (θ * x)
  let v (i : Fin n) := s (i.val + 1)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθπ : θ < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).2
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ j.isLt) Real.pi_pos
  have hs₀ : s 0 = 0 := by simp [s]
  have hsₙ : s ((n : ℝ) + 1) = 0 := by
    dsimp only [s, θ]
    rw [div_mul_cancel₀ _ (by positivity), mul_comm Real.pi]
    exact_mod_cast Real.sin_nat_mul_pi (j.val + 1)
  -- Use the local names for the angle and sampled sine in the matrix computation.
  change v ≠ 0 ∧ tridiagonalToeplitz n a b *ᵥ v = (a + 2 * b * Real.cos θ) • v
  refine ⟨?_, ?_⟩
  · intro hv
    let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have hz : v i₀ = 0 := congrFun hv i₀
    have hv₀ : v i₀ = Real.sin θ := by simp [v, i₀, s]
    exact (Real.sin_pos_of_pos_of_lt_pi hθ hθπ).ne' (hv₀ ▸ hz)
  funext i
  have hv := tridiagonalToeplitz_mulVec_of_zero_boundary a b (fun k ↦ s k)
    (by simpa only [Nat.cast_zero] using hs₀)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hsₙ) i
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hv
  rw [hv, Pi.smul_apply, smul_eq_mul]
  have hprev : θ * (i.val : ℝ) = θ * (i.val + 1) - θ := by ring
  have hnext : θ * ((i.val : ℝ) + 2) = θ * (i.val + 1) + θ := by ring
  dsimp only [v, s]
  rw [hprev, hnext, Real.sin_add, Real.sin_sub]
  ring

/-- Five-point discrete Laplacian with mesh spacing $h$. -/
def fivePointLaplacian (h : ℝ) (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (v (i + 1) j + v (i - 1) j + v i (j + 1) + v i (j - 1) - 4 * v i j) / h ^ 2

/-- The defining formula of `fivePointLaplacian` (with natural subtraction in `i - 1`,
`j - 1`). -/
theorem fivePointLaplacian_def (h : ℝ) (v : ℕ → ℕ → ℝ) (i j : ℕ) :
    fivePointLaplacian h v i j =
      (v (i + 1) j + v (i - 1) j + v i (j + 1) + v i (j - 1) - 4 * v i j) / h ^ 2 := by
  rfl

/-- Homogeneous boundary inequalities on a square finite difference grid. -/
def GridBoundaryNonpos (n : ℕ) (v : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ≤ n, v i 0 ≤ 0 ∧ v i n ≤ 0 ∧ v 0 i ≤ 0 ∧ v n i ≤ 0

/-- The defining property of `GridBoundaryNonpos`. -/
theorem gridBoundaryNonpos_iff (n : ℕ) (v : ℕ → ℕ → ℝ) :
    GridBoundaryNonpos n v ↔ ∀ i ≤ n, v i 0 ≤ 0 ∧ v i n ≤ 0 ∧ v 0 i ≤ 0 ∧ v n i ≤ 0 :=
  Iff.rfl

/-- **Gap 16.3.** The discrete Dirichlet maximum principle on the square. -/
theorem fivePoint_nonpos_of_boundary_nonpos {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    (v : ℕ → ℕ → ℝ) (hb : GridBoundaryNonpos n v)
    (hsub : ∀ i j, 0 < i → i < n → 0 < j → j < n → 0 ≤ fivePointLaplacian h v i j) :
    ∀ i j, i ≤ n → j ≤ n → v i j ≤ 0 := by
  let S := Finset.Iic n ×ˢ Finset.Iic n
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image S
    (fun p : ℕ × ℕ ↦ v p.1 p.2) ⟨(0, 0), by simp [S]⟩
  have hupper (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : v i j ≤ v a b :=
    hmax (i, j) (by simpa [S] using And.intro hi hj)
  obtain ⟨ha, hbmax⟩ : a ≤ n ∧ b ≤ n := by simpa [S] using hab
  have hleft : ∀ k ≤ n, v k b = v a b → v a b ≤ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkv
      by_cases hki : 0 < k ∧ k < n
      · by_cases hbi : 0 < b ∧ b < n
        · have hL := hupper (k - 1) b (by omega) hbmax
          have hR := hupper (k + 1) b (by omega) hbmax
          have hD := hupper k (b - 1) hk (by omega)
          have hU := hupper k (b + 1) hk (by omega)
          have hs := (le_div_iff₀ (by positivity : 0 < h ^ 2)).mp
            (hsub k b hki.1 hki.2 hbi.1 hbi.2)
          simp only [zero_mul] at hs
          have heq : v (k - 1) b = v a b := le_antisymm hL (by
            linarith only [hR, hD, hU, hs, hkv])
          exact ih (k - 1) (by omega) (by omega) heq
        · rcases (by omega : b = 0 ∨ b = n) with h | h
          · rw [← hkv, h]
            exact (hb k hk).1
          · rw [← hkv, h]
            exact (hb k hk).2.1
      · rcases (by omega : k = 0 ∨ k = n) with h | h
        · rw [← hkv, h]
          exact (hb b hbmax).2.2.1
        · rw [← hkv, h]
          exact (hb b hbmax).2.2.2
  exact fun i j hi hj ↦ (hupper i j hi hj).trans (hleft a ha rfl)

/-- Subtracting the quadratic barrier `K / 2 · (i h) (1 - i h)` in the first grid variable
raises the five-point Laplacian by exactly `K` at interior points. -/
theorem fivePointLaplacian_sub_barrier {h : ℝ} (hh : h ≠ 0) (K : ℝ) (w : ℕ → ℕ → ℝ)
    {i : ℕ} (hi : 0 < i) (j : ℕ) :
    fivePointLaplacian h (fun a b ↦ w a b - K / 2 * ((a : ℝ) * h) * (1 - (a : ℝ) * h)) i j =
      fivePointLaplacian h w i j + K := by
  have hpred : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub hi : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - ↑(1 : ℕ))
  simp only [fivePointLaplacian, Nat.cast_add, Nat.cast_one, hpred]
  field_simp
  ring

/-- **Gap 16.4.** A uniform truncation defect and exact boundary data give
the five-point error bound with the square barrier constant $1/8$. -/
theorem fivePoint_error_le_of_defect {n : ℕ} (hn : 0 < n)
    (u U : ℕ → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : GridBoundaryNonpos n (fun i j ↦ u i j - U i j))
    (hb' : GridBoundaryNonpos n (fun i j ↦ U i j - u i j))
    (hdef : ∀ i j, 0 < i → i < n → 0 < j → j < n →
      |fivePointLaplacian (n : ℝ)⁻¹ (fun i j ↦ u i j - U i j) i j| ≤
        (n : ℝ)⁻¹ ^ 2 * M / 12) :
    ∀ i j, i ≤ n → j ≤ n → |u i j - U i j| ≤ (n : ℝ)⁻¹ ^ 2 * M / 96 := by
  let h : ℝ := (n : ℝ)⁻¹
  let K := h ^ 2 * M / 12
  let B := fun i : ℕ ↦ K / 2 * ((i : ℝ) * h) * (1 - (i : ℝ) * h)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := inv_pos.mpr hn'
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hnh : (n : ℝ) * h = 1 := mul_inv_cancel₀ hn'.ne'
  have hB (i : ℕ) (hi : i ≤ n) : 0 ≤ B i := by
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ n) hh.le
    rw [hnh] at hle
    exact mul_nonneg (mul_nonneg (div_nonneg hK two_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) hh.le)) (sub_nonneg.mpr hle)
  have hBmax (i : ℕ) : B i ≤ K / 8 := by
    have hs := mul_nonneg hK (sq_nonneg ((i : ℝ) * h - 1 / 2))
    dsimp only [B]
    linarith only [hs]
  have hshift (w : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 0 < i) :
      fivePointLaplacian h (fun a b ↦ w a b - B a) i j = fivePointLaplacian h w i j + K :=
    fivePointLaplacian_sub_barrier hh.ne' K w hi j
  have hcmp (w : ℕ → ℕ → ℝ) (hw : GridBoundaryNonpos n w)
      (hL : ∀ i j, 0 < i → i < n → 0 < j → j < n → -K ≤ fivePointLaplacian h w i j)
      (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : w i j ≤ B i := by
    have hwB : GridBoundaryNonpos n (fun a b ↦ w a b - B a) := by
      intro a ha
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hw a ha
      exact ⟨sub_nonpos.mpr (h₁.trans (hB a ha)), sub_nonpos.mpr (h₂.trans (hB a ha)),
        sub_nonpos.mpr (h₃.trans (hB 0 (Nat.zero_le n))), sub_nonpos.mpr (h₄.trans (hB n le_rfl))⟩
    refine sub_nonpos.mp (fivePoint_nonpos_of_boundary_nonpos hh.ne' _ hwB
      (fun a b ha han hb hbn ↦ ?_) i j hi hj)
    rw [hshift w a b ha]
    linarith only [hL a b ha han hb hbn]
  intro i j hi hj
  have hf₂ : ∀ a b, 0 < a → a < n → 0 < b → b < n →
      -K ≤ fivePointLaplacian h (fun x y ↦ U x y - u x y) a b := by
    intro a b ha han hb hbn
    have heq : fivePointLaplacian h (fun x y ↦ U x y - u x y) a b =
        -fivePointLaplacian h (fun x y ↦ u x y - U x y) a b := by
      dsimp only [fivePointLaplacian]
      ring
    rw [heq]
    exact neg_le_neg (abs_le.mp (hdef a b ha han hb hbn)).2
  have h₁ := (hcmp _ hb
    (fun a b ha han hb hbn ↦ (abs_le.mp (hdef a b ha han hb hbn)).1) i j hi hj).trans (hBmax i)
  have h₂ := (hcmp _ hb' hf₂ i j hi hj).trans (hBmax i)
  dsimp only [K, h] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- A one-step consistency bound and a uniform bound on powers control the accumulated
error on a finite time interval. -/
theorem norm_pow_apply_sub_le_of_step_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : E →L[ℝ] E) (S : ℝ → E)
    {u : E} (hS : S 0 = u) {h T B ε : ℝ} (hh : 0 < h)
    (hpow : ∀ m : ℕ, (m : ℝ) * h ≤ T → ‖C ^ m‖ ≤ B)
    (hstep : ∀ t, 0 ≤ t → t + h ≤ T → ‖C (S t) - S (t + h)‖ ≤ h * ε)
    (m : ℕ) (hm : (m : ℝ) * h ≤ T) :
    ‖(C ^ m) u - S ((m : ℝ) * h)‖ ≤ B * ((m : ℝ) * h) * ε := by
  have hB : 0 ≤ B := (norm_nonneg (C ^ m)).trans (hpow m hm)
  have hacc (j k : ℕ) (hjk : ((j : ℝ) + k) * h ≤ T) :
      ‖(C ^ k) ((C ^ j) u - S ((j : ℝ) * h))‖ ≤ B * ((j : ℝ) * h) * ε := by
    induction j generalizing k with
    | zero =>
      simp [hS]
    | succ j ih =>
      simp only [Nat.cast_succ] at hjk ⊢
      have htime : (j : ℝ) * h + h ≤ T := by
        nlinarith only [hjk, mul_nonneg (Nat.cast_nonneg k) hh.le]
      have hindex : ((j : ℝ) + (k + 1 : ℕ)) * h ≤ T := by
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_comm (k : ℝ)] using hjk
      have hk_le : (k : ℝ) ≤ (j : ℝ) + 1 + k := by
        linarith only [Nat.cast_nonneg (α := ℝ) j]
      have hkm : (k : ℝ) * h ≤ T := (mul_le_mul_of_nonneg_right hk_le hh.le).trans hjk
      have hloc := hstep ((j : ℝ) * h) (by positivity) htime
      have hsplit :
          (C ^ k) ((C ^ (j + 1)) u - S (((j : ℝ) + 1) * h)) =
            (C ^ (k + 1)) ((C ^ j) u - S ((j : ℝ) * h)) +
              (C ^ k) (C (S ((j : ℝ) * h)) - S ((j : ℝ) * h + h)) := by
        rw [pow_succ' C j, pow_succ C k, add_mul, one_mul]
        simp only [mul_apply_eq_comp, map_sub]
        abel
      rw [hsplit]
      calc
        _ ≤ ‖(C ^ (k + 1)) ((C ^ j) u - S ((j : ℝ) * h))‖ +
            ‖(C ^ k) (C (S ((j : ℝ) * h)) - S ((j : ℝ) * h + h))‖ := norm_add_le _ _
        _ ≤ B * ((j : ℝ) * h) * ε + B * (h * ε) :=
          add_le_add (ih _ hindex) (((C ^ k).le_opNorm _).trans
            (mul_le_mul (hpow k hkm) hloc (norm_nonneg _) hB))
        _ = _ := by ring
  simpa only [Nat.cast_zero, add_zero, pow_zero, one_apply_eq_self] using
    hacc m 0 (by simpa only [Nat.cast_zero, add_zero] using hm)

/-- Uniform boundedness turns strong convergence on a bounded time interval into power
stability, provided the one-step operators are uniformly bounded there. -/
theorem power_stable_of_strong_convergence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C S : ℝ → E →L[ℝ] E) {T : ℝ}
    (hS : ∃ B, ∀ t ∈ Icc (0 : ℝ) T, ‖S t‖ ≤ B)
    (hC : ∃ B, ∀ h > (0 : ℝ), h ≤ T → ‖C h‖ ≤ B)
    (hconv : ∀ u : E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ h > (0 : ℝ), ∀ m : ℕ, h ≤ δ → (m : ℝ) * h ≤ T →
        ‖(C h ^ m) u - S ((m : ℝ) * h) u‖ ≤ ε) :
    ∃ B, ∀ h > (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T → ‖C h ^ m‖ ≤ B := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨M, hM⟩ := hC
  let M' := max 1 M
  let I := {p : ℝ × ℕ // 0 < p.1 ∧ (p.2 : ℝ) * p.1 ≤ T}
  let F (p : I) := C p.1.1 ^ p.1.2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ p, ‖F p‖ ≤ K := banach_steinhaus (g := F) (by
    intro u
    obtain ⟨δ, hδ, hu⟩ := hconv u 1 zero_lt_one
    obtain ⟨N, hN⟩ := exists_nat_ge (T / δ)
    refine ⟨max (1 + B * ‖u‖) (M' ^ N * ‖u‖), fun ⟨⟨h, m⟩, hh, hm⟩ ↦ ?_⟩
    by_cases hsmall : h ≤ δ
    · simp only [F]
      have hS' := (S ((m : ℝ) * h)).le_opNorm u
      have hu' := hu h hh m hsmall hm
      have htri := norm_le_norm_sub_add ((C h ^ m) u) (S ((m : ℝ) * h) u)
      have hB' := hB ((m : ℝ) * h) ⟨by positivity, hm⟩
      refine (le_max_left _ _).trans' ?_
      nlinarith only [htri, hS', hu', mul_le_mul_of_nonneg_right hB' (norm_nonneg u)]
    · refine le_max_right _ _ |>.trans' ?_
      refine (F _ |>.le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simp only [F]
      cases m with
      | zero =>
        rw [pow_zero]
        exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)).trans
          (one_le_pow₀ (le_max_left _ _))
      | succ m =>
        have hhm : h ≤ T := by
          have h₁ : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          exact (by simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right h₁ hh.le).trans hm)
        have hmN : m + 1 ≤ N := by
          apply (Nat.cast_le (α := ℝ)).mp
          have hδm := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall)
            (Nat.cast_nonneg (α := ℝ) (m + 1))
          exact ((le_div_iff₀ hδ).2 (hδm.trans hm)).trans hN
        calc
          _ ≤ ‖C h‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos _)
          _ ≤ M' ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _)
            ((hM h hh hhm).trans (le_max_right _ _)) _
          _ ≤ M' ^ N := pow_le_pow_right₀ (le_max_left _ _) hmN)
  exact ⟨K, fun h hh m hm ↦ hK ⟨(h, m), hh, hm⟩⟩

/-- **Gap 16.5.** Stability and strong convergence are equivalent for the
consistent linear approximation of bounded solution operators on a time interval. -/
theorem stable_iff_convergent_of_consistent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C S : ℝ → E →L[ℝ] E) (D : Set E) (hD : Dense D) {T : ℝ} (hT : 0 < T)
    (hS₀ : S 0 = 1) (hS : ∃ B, ∀ t ∈ Icc (0 : ℝ) T, ‖S t‖ ≤ B)
    (hC : ∃ B, ∀ h > (0 : ℝ), h ≤ T → ‖C h‖ ≤ B)
    (hcons : ∀ u ∈ D, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ h t : ℝ, 0 < h → h ≤ δ → 0 ≤ t → t + h ≤ T →
        ‖C h (S t u) - S (t + h) u‖ ≤ h * ε) :
    (∃ B, ∀ h > (0 : ℝ), ∀ m : ℕ, (m : ℝ) * h ≤ T → ‖C h ^ m‖ ≤ B) ↔
      (∀ u : E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ h > (0 : ℝ), ∀ m : ℕ, h ≤ δ → (m : ℝ) * h ≤ T →
          ‖(C h ^ m) u - S ((m : ℝ) * h) u‖ ≤ ε) := by
  classical
  obtain ⟨B, hB⟩ := hS
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT.le⟩)
  constructor
  · rintro ⟨K, hK⟩ u ε hε
    have hK₀ : 0 ≤ K :=
      (norm_nonneg _).trans (hK T hT 0 (by simpa only [Nat.cast_zero, zero_mul] using hT.le))
    let η := ε / (2 * (K + B + 1))
    have hη : 0 < η := by dsimp only [η]; positivity
    obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp (hD u) η hη
    have huv' : ‖u - v‖ ≤ η := (by simpa only [dist_eq_norm] using huv.le)
    let c := ε / (2 * (K * T + 1))
    have hc : 0 < c := by dsimp only [c]; positivity
    obtain ⟨δ, hδ, hstep⟩ := hcons v hv c hc
    refine ⟨δ, hδ, fun h hh m hhδ hm ↦ ?_⟩
    have h₀ : S 0 v = v := by rw [hS₀, one_apply_eq_self]
    have ht : (m : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hm⟩
    have hm' := norm_pow_apply_sub_le_of_step_bound (C h) (fun t ↦ S t v) h₀ hh
      (fun k hk ↦ hK h hh k hk) (fun t ht ht' ↦ hstep h t hh hhδ ht ht') m hm
    have hsplit : (C h ^ m) u - S ((m : ℝ) * h) u =
        (C h ^ m) (u - v) + ((C h ^ m) v - S ((m : ℝ) * h) v) -
          S ((m : ℝ) * h) (u - v) := by
      simp only [map_sub]
      abel
    have h₁ := ((C h ^ m).le_opNorm (u - v)).trans
      (mul_le_mul (hK h hh m hm) huv' (norm_nonneg _) hK₀)
    have h₂ := ((S ((m : ℝ) * h)).le_opNorm (u - v)).trans
      (mul_le_mul (hB _ ht) huv' (norm_nonneg _) hB₀)
    have h₃ := hm'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hK₀) hc.le)
    have hη' : (K + B + 1) * η = ε / 2 := by
      dsimp only [η]
      field_simp
    have hc' : (K * T + 1) * c = ε / 2 := by
      dsimp only [c]
      field_simp
    rw [hsplit]
    calc
      _ ≤ ‖(C h ^ m) (u - v) + ((C h ^ m) v - S ((m : ℝ) * h) v)‖ +
          ‖S ((m : ℝ) * h) (u - v)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have htri := norm_add_le ((C h ^ m) (u - v)) ((C h ^ m) v - S ((m : ℝ) * h) v)
        linarith only [htri, h₁, h₂, h₃, hη', hc', hη.le, hc.le]
  · exact power_stable_of_strong_convergence C S ⟨B, hB⟩ hC

/-- The matrix of the discrete Fourier transform intertwines a circulant matrix with
the diagonal matrix of its Fourier symbol. -/
theorem exists_unit_mul_circulant_eq_diagonal {n : ℕ} [NeZero n] :
    ∃ F : (Matrix (ZMod n) (ZMod n) ℂ)ˣ,
      ∀ v : ZMod n → ℂ, (F : Matrix _ _ _) * circulant v =
        diagonal (ZMod.dft v) * (F : Matrix _ _ _) := by
  let F : Matrix (ZMod n) (ZMod n) ℂ :=
    of fun i j ↦ ZMod.stdAddChar (-(j * i))
  have hmul (v : ZMod n → ℂ) : F *ᵥ v = ZMod.dft v := by
    funext i
    simp only [F, mulVec, dotProduct, of_apply, ZMod.dft_apply, smul_eq_mul]
  have hunit : IsUnit F :=
    mulVec_surjective_iff_isUnit.mp fun y ↦ ⟨(ZMod.dft (N := n)).symm y, by
      rw [hmul, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨U, hU⟩ := hunit
  refine ⟨U, fun v ↦ ?_⟩
  rw [hU]
  ext i j
  rw [diagonal_mul]
  simp only [Matrix.mul_apply, F, of_apply, circulant_apply, ZMod.dft_apply,
    smul_eq_mul, Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun k ↦ ?_)).symm
  rw [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

/-- **Gap 16.6.** Periodic von Neumann stability for a two-level finite stencil
with invertible implicit symbol. -/
theorem vonNeumann_power_bounded_iff {n : ℕ} [NeZero n] (b c : ZMod n → ℂ)
    (hb : ∀ j, ZMod.dft b j ≠ 0) :
    (∃ R : ℝ, ∀ k : ℕ, ‖((Matrix.circulant b)⁻¹ * Matrix.circulant c) ^ k‖ ≤ R) ↔
      ∀ j, ‖ZMod.dft c j / ZMod.dft b j‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := exists_unit_mul_circulant_eq_diagonal (n := n)
  let V : Matrix (ZMod n) (ZMod n) ℂ := U
  let W : Matrix (ZMod n) (ZMod n) ℂ := ↑(U⁻¹)
  let B := diagonal (ZMod.dft b)
  let C := diagonal (ZMod.dft c)
  let A := (circulant b)⁻¹ * circulant c
  let symbol (j : ZMod n) := ZMod.dft c j / ZMod.dft b j
  have hbU : V * circulant b = B * V := hU b
  have hcU : V * circulant c = C * V := hU c
  have hB : IsUnit B := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦
    isUnit_iff_ne_zero.mpr (hb j))
  have hdB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hb_eq : circulant b = W * (B * V) := by
    rw [← hbU, ← mul_assoc, U.inv_mul, one_mul]
  have hbu : IsUnit (circulant b) := hb_eq.symm ▸ (U⁻¹).isUnit.mul (hB.mul U.isUnit)
  have hdb := (Matrix.isUnit_iff_isUnit_det _).mp hbu
  have hi : V * (circulant b)⁻¹ = B⁻¹ * V := by
    calc
      _ = (B⁻¹ * B) * (V * (circulant b)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdB, one_mul]
      _ = B⁻¹ * ((B * V) * (circulant b)⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [← hbU, mul_assoc V (circulant b),
        Matrix.mul_nonsing_inv _ hdb, mul_one]
  have hD : B⁻¹ * C = diagonal symbol := by
    dsimp only [B, C]
    rw [inv_diagonal, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext j
    have h₁ : IsUnit (ZMod.dft b) := Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hb i)
    obtain ⟨w, hw⟩ := h₁
    dsimp only [symbol]
    rw [← hw, Ring.inverse_unit, div_eq_mul_inv, mul_comm _ (ZMod.dft c j)]
    congr 1
    exact (Units.val_inv_eq_inv_val (Units.map (Pi.evalMonoidHom (fun _ : ZMod n ↦ ℂ) j) w))
  have ha : V * A = diagonal symbol * V := by
    dsimp only [A]
    rw [← mul_assoc, hi, mul_assoc, hcU, ← mul_assoc, hD]
  have ha' : W * diagonal symbol = A * W := by
    calc
      _ = W * (diagonal symbol * V) * W := by
        rw [mul_assoc, mul_assoc, U.mul_inv, mul_one]
      _ = _ := by rw [← ha, ← mul_assoc, U.inv_mul, one_mul]
  constructor
  · intro h j
    obtain ⟨R, hR⟩ := exists_norm_pow_le_of_unit_mul_eq_mul U ha h
    by_contra! hj
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R hj
    specialize hR k
    rw [diagonal_pow, l2_opNorm_diagonal] at hR
    exact hk.not_ge ((norm_pow _ _).symm.trans_le
      ((norm_le_pi_norm (symbol ^ k) j).trans hR))
  · intro h
    apply exists_norm_pow_le_of_unit_mul_eq_mul U⁻¹ ha'
    refine ⟨1, fun k ↦ ?_⟩
    rw [diagonal_pow, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      rw [Pi.pow_apply, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (h j)

/-- **Gap 16.7.** Convergence for every smooth initial function forces the CFL
condition on a family of three-point local steps. -/
theorem cfl_of_threePoint_convergence (S : ℕ → (ℤ → ℝ) → (ℤ → ℝ))
    {a T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hloc : ∀ n (u v : ℤ → ℝ) (i : ℤ),
      (∀ j ∈ Icc (i - 1) (i + 1), u j = v j) → S n u i = S n v i)
    (hconv : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      Tendsto (fun n : ℕ ↦ (S n)^[n + 1] (fun j : ℤ ↦ f ((j : ℝ) * T / ((n + 1) * μ))) 0)
        atTop (𝓝 (f (-a * T)))) :
    |a * μ| ≤ 1 := by
  by_contra! h
  have hgap : T / μ < |-a * T| := by
    rw [abs_mul, abs_neg, abs_of_pos hT]
    apply (div_lt_iff₀ hμ).2
    rw [abs_mul, abs_of_pos hμ] at h
    nlinarith only [mul_lt_mul_of_pos_right h hT]
  let r := (|-a * T| - T / μ) / 2
  let f : ContDiffBump (-a * T) := ⟨r / 2, r, by dsimp only [r]; linarith,
    by dsimp only [r]; linarith⟩
  have hf₁ : f (-a * T) = 1 := f.one_of_mem_closedBall <|
    Metric.mem_closedBall_self f.rIn_pos.le
  have hiter (n k : ℕ) (u v : ℤ → ℝ) (i : ℤ)
      (hagree : ∀ j ∈ Icc (i - k) (i + k), u j = v j) :
      ((S n)^[k] u) i = ((S n)^[k] v) i := by
    induction k generalizing i with
    | zero =>
      exact hagree i (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply hloc
      intro j hj
      apply ih
      intro l hl
      obtain ⟨hj₁, hj₂⟩ := hj
      obtain ⟨hl₁, hl₂⟩ := hl
      exact hagree l ⟨by omega, by omega⟩
  have hz (n : ℕ) (j : ℤ) (hj : j ∈ Icc (-(n + 1 : ℤ)) (n + 1)) :
      f ((j : ℝ) * T / ((n + 1) * μ)) = 0 := by
    have hj' : |(j : ℝ)| ≤ (n : ℝ) + 1 := abs_le.mpr
      ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have harg : |(j : ℝ) * T / ((n + 1) * μ)| ≤ T / μ := by
      rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by positivity : 0 < (n + 1 : ℝ) * μ)]
      apply (div_le_iff₀ (by positivity)).2
      calc
        _ ≤ (n + 1) * T := mul_le_mul_of_nonneg_right hj' hT.le
        _ = (T / μ) * ((n + 1) * μ) := by field_simp
    apply f.zero_of_le_dist
    rw [Real.dist_eq, abs_sub_comm]
    have hd := abs_sub_abs_le_abs_sub (-a * T) ((j : ℝ) * T / ((n + 1) * μ))
    dsimp only [f, r]
    linarith only [hgap, harg, hd]
  have hseq (n : ℕ) :
      (S n)^[n + 1] (fun j : ℤ ↦ f ((j : ℝ) * T / ((n + 1) * μ))) 0 =
        (S n)^[n + 1] (fun _ : ℤ ↦ (0 : ℝ)) 0 := by
    apply hiter
    intro j hj
    exact hz n j (by simpa only [Int.natCast_add, Int.natCast_one, zero_sub, zero_add] using hj)
  have ha := hconv f f.contDiff
  simp only [hseq, hf₁] at ha
  have hb := hconv (fun _ ↦ 0) contDiff_const
  exact one_ne_zero (tendsto_nhds_unique ha hb)

/-- The unitary diagonalization of the centered Dirichlet stencil has eigenvalues in
`[-4, 0]`. The discrete sine eigenvalues exhaust the finite spectrum. -/
private theorem eigenvalues_tridiagonalToeplitz_neg_two_one_mem_Icc {n : ℕ}
    (hT : (tridiagonalToeplitz n (-2) 1).IsHermitian) (i : Fin n) :
    Matrix.IsHermitian.eigenvalues (A := tridiagonalToeplitz n (-2) 1) hT i ∈ Icc (-4 : ℝ) 0 := by
  let α (j : Fin n) : ℝ := Real.pi * (j.val + 1) / (n + 1)
  let lam (j : Fin n) : ℝ := -2 + 2 * Real.cos (α j)
  have hα (j : Fin n) : α j ∈ Icc (0 : ℝ) Real.pi := by
    refine ⟨by dsimp only [α]; positivity, ?_⟩
    apply (div_le_iff₀ (by positivity)).2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ j.isLt.le)
      Real.pi_pos.le
  have hα_inj : Function.Injective α := by
    intro i j h
    have he := (div_left_inj₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp h
    have he' := mul_left_cancel₀ Real.pi_ne_zero he
    apply Fin.ext
    exact_mod_cast (add_right_cancel he' : (i.val : ℝ) = j.val)
  have hlam_inj : Function.Injective lam := by
    intro i j h
    apply hα_inj
    apply Real.strictAntiOn_cos.injOn (hα i) (hα j)
    dsimp only [lam] at h
    linarith only [h]
  have hlam (j : Fin n) : lam j ∈ range hT.eigenvalues := by
    rw [← hT.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_toLpLin 2]
    apply Module.End.HasEigenvalue.mem_spectrum
    obtain ⟨hn, hv⟩ := tridiagonalToeplitz_mulVec_sine (-2) 1 j
    let w : Fin n → ℝ := fun i ↦ Real.sin (α j * (i.val + 1))
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 w) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLpLin_apply]
      apply WithLp.ofLp_injective
      simpa only [w, α, lam, mul_one, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hv
    · exact fun h ↦ hn (congrArg WithLp.ofLp h)
  choose p hp using hlam
  have hp_inj : Function.Injective p := by
    intro j k h
    exact hlam_inj ((hp j).symm.trans (h ▸ hp k))
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hp_inj i
  rw [hp]
  exact ⟨by dsimp only [lam]; linarith only [Real.neg_one_le_cos (α j)],
    by dsimp only [lam]; linarith only [Real.cos_le_one (α j)]⟩

/-- The scalar amplification factor lies in the unit interval in absolute value
under the theta-method condition for the centered heat stencil. -/
theorem abs_heatThetaFactor_le_one {θ μ s : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s)
    (hsμ : s ≤ 4 * μ) (hstep : 1 / 2 ≤ θ ∨ μ ≤ 1 / (2 - 4 * θ)) :
    |(1 - (1 - θ) * s) / (1 + θ * s)| ≤ 1 := by
  have hb : 0 < 1 + θ * s := by nlinarith only [mul_nonneg hθ.1 hs]
  have hh : (1 - 2 * θ) * s ≤ 2 := by
    by_cases ht : 1 / 2 ≤ θ
    · have he : 1 - 2 * θ ≤ 0 := by linarith only [ht]
      have le0 := mul_nonpos_of_nonpos_of_nonneg he hs
      linarith only [le0]
    · have he : 0 < 2 - 4 * θ := by linarith only [lt_of_not_ge ht]
      have hμ := (le_div_iff₀ he).mp (hstep.resolve_left ht)
      have hbound := mul_le_mul_of_nonneg_right hsμ he.le
      nlinarith only [hbound, hμ]
  rw [abs_div, abs_of_pos hb, div_le_one hb, abs_le]
  constructor <;> nlinarith only [hh, hs]

/-- **Gap 16.9.** Theta time stepping for the centered Dirichlet heat matrix
is Euclidean contractive under its step-size criterion. -/
theorem norm_heatThetaMatrix_pow_le_one {n : ℕ} {d h τ θ : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hτ : 0 < τ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hstep : 1 / 2 ≤ θ ∨ d * τ / h ^ 2 ≤ 1 / (2 - 4 * θ)) (k : ℕ) :
    let A := (d / h ^ 2) • tridiagonalToeplitz n (-2) 1
    ‖(((1 : Matrix (Fin n) (Fin n) ℝ) - (θ * τ) • A)⁻¹ *
      (1 + ((1 - θ) * τ) • A)) ^ k‖ ≤ 1 := by
  let T := tridiagonalToeplitz n (-2) 1
  have hT : T.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact symmTridiagonal_isSymm _ _ _
  let φ := Unitary.conjStarAlgAut ℝ _ hT.eigenvectorUnitary
  let a (j : Fin n) := (d / h ^ 2) * hT.eigenvalues j
  let b (j : Fin n) := 1 - (θ * τ) * a j
  let c (j : Fin n) := 1 + ((1 - θ) * τ) * a j
  let q (j : Fin n) := c j / b j
  let A := (d / h ^ 2) • T
  have ha : A = φ (diagonal a) := by
    change (d / h ^ 2) • T = _
    -- Diagonalize the Dirichlet stencil using Mathlib's Hermitian spectral theorem.
    rw [hT.spectral_theorem, ← map_smul, ← diagonal_smul]
    rfl
  have hb : 1 - (θ * τ) • A = φ (diagonal b) := by
    rw [ha, ← map_smul, ← map_one φ, ← map_sub, ← diagonal_smul, ← diagonal_one,
      ← diagonal_sub]
    rfl
  have hc : 1 + ((1 - θ) * τ) • A = φ (diagonal c) := by
    rw [ha, ← map_smul, ← map_one φ, ← map_add, ← diagonal_smul, ← diagonal_one,
      ← diagonal_add]
    rfl
  have hs (j : Fin n) : 0 ≤ -(τ * a j) ∧ -(τ * a j) ≤ 4 * (d * τ / h ^ 2) := by
    obtain ⟨hl, hu⟩ := eigenvalues_tridiagonalToeplitz_neg_two_one_mem_Icc hT j
    have hm : 0 ≤ τ * (d / h ^ 2) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hl hm
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hm hu
    dsimp only [a]
    have he : d * τ / h ^ 2 = τ * (d / h ^ 2) := by rw [mul_comm d τ, mul_div_assoc]
    rw [he]
    constructor <;> nlinarith only [h₁, h₂]
  have hbpos (j : Fin n) : 0 < b j := by
    have hnon := mul_nonneg hθ.1 (hs j).1
    dsimp only [b]
    nlinarith only [hnon]
  have hq (j : Fin n) : ‖q j‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    convert abs_heatThetaFactor_le_one hθ (hs j).1 (hs j).2 hstep using 2
    dsimp only [q, b, c]
    congr 1 <;> ring
  have hbu : IsUnit (diagonal b) := isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (hbpos j).ne')
  have hmul : diagonal b * diagonal q = diagonal c := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun j ↦ ?_)
    change b j * (c j / b j) = c j
    rw [mul_comm, div_mul_cancel₀ _ (hbpos j).ne']
  have hdiv : (diagonal b)⁻¹ * diagonal c = diagonal q := by
    rw [← hmul, ← mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hbu), one_mul]
  change ‖(((1 : Matrix (Fin n) (Fin n) ℝ) - (θ * τ) • A)⁻¹ *
    (1 + ((1 - θ) * τ) • A)) ^ k‖ ≤ 1
  rw [hb, hc, Matrix.nonsing_inv_eq_ringInverse, ← hbu.map_ringInverse φ,
    ← Matrix.nonsing_inv_eq_ringInverse, ← map_mul, hdiv, ← map_pow]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    l2_opNorm_unitary_mul_mul_conjTranspose hT.eigenvectorUnitary.property,
    diagonal_pow, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq j)

/-- Kreiss resolvent constant with infinite value at poles outside the disk. -/
def kreissConstant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ :=
  letI := Classical.propDecidable
  ⨆ z : {z : ℂ // 1 < ‖z‖},
    if z.val ∈ spectrum ℂ A then ⊤ else
      ENNReal.ofReal ((‖z.val‖ - 1) * ‖(z.val • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖)

/-- The defining formula of `kreissConstant`. -/
theorem kreissConstant_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    kreissConstant A = letI := Classical.propDecidable
      ⨆ z : {z : ℂ // 1 < ‖z‖}, if z.val ∈ spectrum ℂ A then ⊤ else
        ENNReal.ofReal ((‖z.val‖ - 1) * ‖(z.val • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹‖) := by
  rfl

/-- **Gap 16.10.** The Kreiss matrix bound relates resolvent growth to power
growth in both directions, including infinite values. -/
theorem kreissConstant_le_iSup_pow_and_le {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    kreissConstant A ≤ (⨆ k : ℕ, ENNReal.ofReal ‖A ^ k‖) ∧
      (⨆ k : ℕ, ENNReal.ofReal ‖A ^ k‖) ≤ ENNReal.ofReal (Real.exp 1 * n) * kreissConstant A := by
  sorry

/-- **Gap 16.14.** The explicit Shu--Osher stages inherit forward-Euler
positivity under the coefficient step restrictions. Positivity does not need the
consistency condition `∑ⱼ p i j = 1`. -/
theorem shuOsher_nonneg {n s : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (v : Fin (s + 1) → Fin n → ℝ) (t : Fin (s + 1) → ℝ)
    (p q : Fin (s + 1) → Fin (s + 1) → ℝ) {h H : ℝ}
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hv : 0 ≤ v 0)
    (hF : ∀ t (x : Fin n → ℝ) a, 0 ≤ x → a ∈ Icc 0 H → 0 ≤ x + a • F t x)
    (hpos : ∀ i j, j < i → 0 ≤ p i j ∧ 0 ≤ q i j ∧ h * q i j ≤ H * p i j)
    (hstage : ∀ i : Fin (s + 1), i ≠ 0 →
      v i = ∑ j ∈ Finset.univ.filter (· < i), (p i j • v j + (h * q i j) • F (t j) (v j))) :
    ∀ i, 0 ≤ v i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · simpa only [hi] using hv
    rw [hstage i hi]
    intro k
    simp only [Pi.zero_apply, Finset.sum_apply]
    apply Finset.sum_nonneg
    intro j hj
    have hji := (Finset.mem_filter.mp hj).2
    obtain ⟨hp, hq, hqle⟩ := hpos i j hji
    obtain ⟨a, ha, heq⟩ : ∃ a ∈ Icc (0 : ℝ) H, h * q i j = p i j * a := by
      by_cases hp₀ : p i j = 0
      · have hz : h * q i j = 0 := le_antisymm
          (by simpa only [hp₀, mul_zero] using hqle) (mul_nonneg hh hq)
        exact ⟨0, ⟨le_rfl, hH⟩, by simpa only [mul_zero] using hz⟩
      · have hp' := lt_of_le_of_ne hp (Ne.symm hp₀)
        refine ⟨h * q i j / p i j, ⟨div_nonneg (mul_nonneg hh hq) hp,
          (div_le_iff₀ hp').mpr hqle⟩, ?_⟩
        field_simp
    have hval := hF (t j) (v j) a (ih j hji) ha k
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [heq, mul_assoc, ← mul_add]
    exact mul_nonneg hp hval

end NASC
