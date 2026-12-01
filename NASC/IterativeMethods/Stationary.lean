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

/-!
# Stationary linear iterations

Spectral convergence criteria, M-matrices and regular matrix splittings.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace ComplexOrder
open Filter Matrix Polynomial

/-- **Gap 5.1.** The affine iteration `y ↦ G y + (x - G x)` with fixed point `x` has the error
`G ^ k (y - x)` after `k` steps. -/
theorem iterate_affine_sub_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    (fun y ↦ G.toEuclideanLin y + (x - G.toEuclideanLin x))^[k] y - x =
      (G ^ k).toEuclideanLin (y - x) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.toLpLin_one,
      LinearMap.id_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← ih, map_sub]
    abel

/-- **Gap 5.1.** The affine iteration `y ↦ G y + (x - G x)` converges to its fixed point `x`
from every starting vector exactly when `G` has spectral radius below one. -/
theorem tendsto_iterate_affine_iff_spectralRadius_lt_one {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    (∀ y, Tendsto (fun k ↦ (fun y ↦ G.toEuclideanLin y + (x - G.toEuclideanLin x))^[k] y)
      atTop (nhds x)) ↔ spectralRadius ℂ G < 1 := by
  let T := fun y ↦ G.toEuclideanLin y + (x - G.toEuclideanLin x)
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hL (A : Matrix (Fin n) (Fin n) ℂ) (y : EuclideanSpace ℂ (Fin n)) :
      A.toEuclideanLin y = L A y := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]
  have herr (y : EuclideanSpace ℂ (Fin n)) (k : ℕ) : T^[k] y - x = L (G ^ k) (y - x) :=
    (iterate_affine_sub_eq G x y k).trans (hL _ _)
  rw [← tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one]
  constructor
  · intro h
    refine tendsto_matrix_zero_of_tendsto_toEuclideanLin_single fun j ↦ ?_
    let v := EuclideanSpace.single (𝕜 := ℂ) j 1
    have he : Tendsto (fun k ↦ T^[k] (v + x) - x) atTop (nhds 0) := by
      simpa only [sub_self] using (h (v + x)).sub_const x
    refine he.congr fun k ↦ ?_
    rw [herr, add_sub_cancel_right, hL]
  · intro h y
    have hn := tendsto_zero_iff_norm_tendsto_zero.mp h
    have hlim : Tendsto (fun k ↦ ‖G ^ k‖ * ‖y - x‖) atTop (nhds 0) := by
      simpa only [zero_mul] using hn.mul_const ‖y - x‖
    have hp : Tendsto (fun k ↦ L (G ^ k) (y - x)) atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) (fun k ↦ by
          simpa only [L, Matrix.l2_opNorm_toEuclideanCLM] using (L (G ^ k)).le_opNorm (y - x))
    have ht := (hp.congr fun k ↦ (herr y k).symm).add_const x
    simpa only [sub_add_cancel, zero_add] using ht

/-- **Gap 5.1.** A splitting iteration has the power error formula and converges from
every starting vector exactly when the iteration matrix has spectral radius below one. -/
theorem splittingIteration_converges_iff {n : ℕ}
    (M : (Matrix (Fin n) (Fin n) ℂ)ˣ) (N : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    let G := (↑M⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N
    let T := fun y ↦ G.toEuclideanLin y + (x - G.toEuclideanLin x)
    (∀ y k, T^[k] y - x = (G ^ k).toEuclideanLin (y - x)) ∧
      ((∀ y, Tendsto (fun k ↦ T^[k] y) atTop (nhds x)) ↔ spectralRadius ℂ G < 1) :=
  ⟨iterate_affine_sub_eq _ x, tendsto_iterate_affine_iff_spectralRadius_lt_one _ x⟩

/-- Spectral radius of a real matrix computed after extending scalars to the complex field. -/
def realMatrixSpectralRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map Complex.ofReal)

/-- The spectral radius of a real matrix is that of its complexification. -/
theorem realMatrixSpectralRadius_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realMatrixSpectralRadius A = spectralRadius ℂ (A.map Complex.ofReal) := (rfl)

/-- A strictly positive supersolution for a nonnegative iteration matrix implies convergence. -/
theorem realMatrixSpectralRadius_lt_one_of_mulVec_lt {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (h : ∀ i, (G *ᵥ w) i < w i) :
    realMatrixSpectralRadius G < 1 := by
  by_cases hn : n = 0
  · subst n
    rw [Subsingleton.elim G 0, realMatrixSpectralRadius_def]
    change spectralRadius ℂ (Complex.ofRealHom.mapMatrix (0 : Matrix (Fin 0) (Fin 0) ℝ)) < 1
    rw [map_zero, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let ratio (i : Fin n) := (G *ᵥ w) i / w i
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  have hupper : G *ᵥ w ≤ ratio i • w := fun j ↦
    (div_le_iff₀ (hw j)).mp (hi j (Finset.mem_univ _))
  -- The nonnegative Perron eigenvector need not be strictly positive.
  obtain ⟨r, -, hr, v, hv, hv₀, he⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hG
  rw [realMatrixSpectralRadius_def, hr, ENNReal.ofReal_lt_one]
  exact (Matrix.le_of_smul_le_mulVec hG hw hupper hv hv₀ he.ge).trans_lt
    ((div_lt_one (hw i)).mpr (h i))

/-- Powers of a nonnegative matrix are entrywise nonnegative. -/
theorem matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> positivity
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (ih i a) (hA a j)

/-- If the spectral radius is less than one, the inverse of the identity minus a
nonnegative real matrix is nonnegative. -/
theorem inverse_one_sub_nonneg {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hr : realMatrixSpectralRadius G < 1) :
    (1 - G).det ≠ 0 ∧ ∀ i j, 0 ≤ (1 - G)⁻¹ i j := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hρ : spectralRadius ℂ (φ G) < 1 := hr
  have hunit : IsUnit (1 - φ G) := by
    rw [← one_smul ℂ (φ G)]
    apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius
    simpa only [nnNorm_one, ENNReal.coe_one, ENNReal.one_lt_inv] using hρ
  have hunit_det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hd : IsUnit (1 - G).det := by
    have hdet : Complex.ofRealHom (1 - G).det = (1 - φ G).det := by
      rw [Complex.ofRealHom.map_det]
      exact congrArg Matrix.det (map_sub φ 1 G |>.trans (congrArg (· - φ G) (map_one φ)))
    rw [isUnit_iff_ne_zero] at hunit_det ⊢
    intro h
    exact hunit_det (by rw [← hdet, h, map_zero])
  refine ⟨isUnit_iff_ne_zero.mp hd, fun i j ↦ ?_⟩
  -- Transfer Gelfand decay to the real matrix by reading the real part of each entry.
  have hdecay := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one (φ G)).mpr hρ
  have hT : Tendsto (fun k : ℕ ↦ G ^ k) atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ (A i j).re) :=
      Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
    have h := (hc.tendsto 0).comp hdecay
    have hpoint (k : ℕ) : (G ^ k) i j = ((φ G ^ k) i j).re := by
      rw [← map_pow]
      exact (Complex.ofReal_re _).symm
    exact (show Tendsto (fun k : ℕ ↦ ((φ G ^ k) i j).re) atTop (nhds 0) from h).congr
      (fun k ↦ (hpoint k).symm)
  let R := (1 - G)⁻¹
  have hlim : Tendsto (fun k : ℕ ↦ (1 - G ^ k) * R) atTop (nhds R) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ))).sub hT).mul_const R
  have hlim' := ((continuous_apply j).comp (continuous_apply i)).tendsto R |>.comp hlim
  apply ge_of_tendsto' hlim'
  intro k
  have hs : (∑ j ∈ Finset.range k, G ^ j) = (1 - G ^ k) * R := by
    rw [← geom_sum_mul_neg, mul_assoc, Matrix.mul_nonsing_inv _ hd, mul_one]
  change 0 ≤ ((1 - G ^ k) * R) i j
  rw [← hs, Matrix.sum_apply]
  exact Finset.sum_nonneg fun l _ ↦ matrix_pow_nonneg hG l i j

/-- Every row of an invertible nonnegative matrix has a positive sum. -/
theorem mulVec_one_pos_of_isUnit_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (h₀ : ∀ i j, 0 ≤ A i j) (i : n) :
    0 < (A *ᵥ (1 : n → ℝ)) i := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  refine Finset.sum_pos' (fun j _ ↦ h₀ i j) ?_
  by_contra! h
  have hz (j : n) : A i j = 0 := (h j (Finset.mem_univ j)).antisymm (h₀ i j)
  have hdiag := congrFun₂ (Matrix.mul_nonsing_inv A hA) i i
  simp only [Matrix.mul_apply, hz, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at hdiag
  exact zero_ne_one hdiag

/-- **Gap 5.5.** For a weakly regular splitting, inverse positivity is equivalent to
convergence of the stationary iteration. -/
theorem inverse_nonneg_iff_spectralRadius_lt_one {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (hMinv : ∀ i j, 0 ≤ M⁻¹ i j) (hN : ∀ i j, 0 ≤ (M⁻¹ * N) i j) :
    ((M - N).det ≠ 0 ∧ ∀ i j, 0 ≤ (M - N)⁻¹ i j) ↔
      realMatrixSpectralRadius (M⁻¹ * N) < 1 := by
  let G := M⁻¹ * N
  have hMunit := isUnit_iff_ne_zero.mpr hM
  have hfactor : M * (1 - G) = M - N := by
    simp only [G, mul_sub, mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hMunit]
  constructor
  · rintro ⟨hdet, hAinv⟩
    let e : Fin n → ℝ := 1
    let w := (M - N)⁻¹ *ᵥ e
    have hwnn : 0 ≤ w := Matrix.mulVec_nonneg hAinv (fun _ ↦ zero_le_one)
    have hu (i : Fin n) : 0 < (M⁻¹ *ᵥ e) i :=
      mulVec_one_pos_of_isUnit_nonneg (Matrix.isUnit_nonsing_inv_det _ hMunit) hMinv i
    have heq : w - G *ᵥ w = M⁻¹ *ᵥ e := by
      have hleft : 1 - G = M⁻¹ * (M - N) := by
        dsimp only [G]
        rw [mul_sub, Matrix.nonsing_inv_mul _ hMunit]
      calc
        _ = (1 - G) *ᵥ w := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ e := by
          rw [hleft, ← Matrix.mulVec_mulVec w M⁻¹ (M - N)]
          dsimp only [w]
          rw [Matrix.mulVec_mulVec e (M - N) (M - N)⁻¹,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec]
    have hlt (i : Fin n) : (G *ᵥ w) i < w i :=
      sub_pos.mp (by
        have hp := congrFun heq i
        change w i - (G *ᵥ w) i = (M⁻¹ *ᵥ e) i at hp
        rw [hp]
        exact hu i)
    exact realMatrixSpectralRadius_lt_one_of_mulVec_lt G hN w
      (fun i ↦ (Matrix.mulVec_nonneg hN hwnn i).trans_lt (hlt i)) hlt
  · intro h
    obtain ⟨hd, hi⟩ := inverse_one_sub_nonneg G hN h
    rw [← hfactor, Matrix.det_mul, Matrix.mul_inv_rev]
    refine ⟨mul_ne_zero hM hd, fun i j ↦ ?_⟩
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hi i k) (hMinv k j)

/-- Nonnegative real scalar multiplication scales the spectral radius. -/
theorem realMatrixSpectralRadius_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    realMatrixSpectralRadius (c • B) = ENNReal.ofReal c * realMatrixSpectralRadius B := by
  have hmap : (c • B).map Complex.ofReal = (c : ℂ) • B.map Complex.ofReal := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hmap,
    spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
    gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    ENNReal.ofReal_mul hc]

/-- **Gap 5.4.** A real matrix with nonpositive off-diagonal entries is a nonsingular
M-matrix exactly when it has a positive scalar shift representation. -/
theorem inverse_nonneg_iff_exists_smul_one_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    (A.det ≠ 0 ∧ ∀ i j, 0 ≤ A⁻¹ i j) ↔
      ∃ (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ), 0 < s ∧
        (∀ i j, 0 ≤ B i j) ∧ A = s • 1 - B ∧ realMatrixSpectralRadius B < ENNReal.ofReal s := by
  have splitting (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
      (hs : 0 < s) (hB : ∀ i j, 0 ≤ B i j) (hAB : A = s • 1 - B) :
      (A.det ≠ 0 ∧ ∀ i j, 0 ≤ A⁻¹ i j) ↔
        realMatrixSpectralRadius B < ENNReal.ofReal s := by
    let M : Matrix (Fin n) (Fin n) ℝ := s • 1
    have hmu : IsUnit M := by
      dsimp only [M]
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (isUnit_iff_ne_zero.mpr hs.ne').map _
    have hmd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hmu
    have hminv : M⁻¹ = s⁻¹ • 1 := by
      have hp : M * (s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
        dsimp only [M]
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', mul_one, one_smul]
      rw [← Matrix.nonsing_inv_mul_cancel_left _ (s⁻¹ • 1) hmd, hp, mul_one]
    have hinv : ∀ i j, 0 ≤ M⁻¹ i j := by
      intro i j
      rw [hminv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split <;> positivity
    have hprod : M⁻¹ * B = s⁻¹ • B := by rw [hminv, smul_mul_assoc, one_mul]
    have hb' : ∀ i j, 0 ≤ (M⁻¹ * B) i j := fun i j ↦ by
      rw [hprod, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (hB i j)
    rw [hAB]
    have he := inverse_nonneg_iff_spectralRadius_lt_one M B (isUnit_iff_ne_zero.mp hmd) hinv hb'
    rw [hprod, realMatrixSpectralRadius_smul (inv_nonneg.mpr hs.le)] at he
    rw [he, ENNReal.ofReal_inv_of_pos hs, mul_comm (ENNReal.ofReal s)⁻¹]
    change realMatrixSpectralRadius B / ENNReal.ofReal s < 1 ↔
      realMatrixSpectralRadius B < ENNReal.ofReal s
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hs).ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul]
  constructor
  · intro h
    let s : ℝ := 1 + ∑ i : Fin n, |A i i|
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    let B : Matrix (Fin n) (Fin n) ℝ := s • 1 - A
    have hAB : A = s • 1 - B := (sub_sub_cancel _ _).symm
    have hB (i j : Fin n) : 0 ≤ B i j := by
      change 0 ≤ ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) - A) i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs with hij
      · subst j
        rw [mul_one, sub_nonneg]
        exact (le_abs_self _).trans ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (A k k))
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      · simpa only [mul_zero, zero_sub, Left.nonneg_neg_iff] using hA i j hij
    exact ⟨s, B, hs, hB, hAB, (splitting s B hs hB hAB).mp h⟩
  · rintro ⟨s, B, hs, hB, hAB, hrad⟩
    exact (splitting s B hs hB hAB).mpr hrad

/-- Moving an eigenvector through the regular splitting identity transforms its eigenvalue
by `t ↦ t / (1 + t)`. -/
theorem mulVec_eq_div_one_add_smul_of_one_sub_mul {n : Type*} [Fintype n] [DecidableEq n]
    {G H : Matrix n n ℝ} (h : (1 - G) * H = G) {t : ℝ} (ht : 0 ≤ t)
    {v : n → ℝ} (hv : H *ᵥ v = t • v) :
    G *ᵥ v = (t / (1 + t)) • v := by
  have he := congrArg (fun A : Matrix n n ℝ ↦ A *ᵥ v) h
  change ((1 - G) * H) *ᵥ v = G *ᵥ v at he
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec] at he
  ext i
  have hi := congrFun he i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (show 1 + t ≠ 0 by positivity)).mpr (by nlinarith only [hi])

/-- The inverse eigenvalue transformation of a regular splitting uses `t / (1 - t)`. -/
theorem mulVec_eq_div_one_sub_smul_of_one_sub_mul {n : Type*} [Fintype n] [DecidableEq n]
    {G H : Matrix n n ℝ} (h : (1 - G) * H = G) (hu : IsUnit (1 - G))
    {t : ℝ} (ht : t < 1) {v : n → ℝ} (hv : G *ᵥ v = t • v) :
    H *ᵥ v = (t / (1 - t)) • v := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  rw [Matrix.mulVec_mulVec v (1 - G) H, h, hv,
    Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hv]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  field_simp [sub_ne_zero.mpr ht.ne']

/-- **Gap 5.5.** The spectral radius of a regular splitting expressed using
the nonnegative matrix of exact correction coefficients. -/
theorem spectralRadius_regularSplitting_eq {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) (hA : (M - N).det ≠ 0)
    (hMinv : ∀ i j, 0 ≤ M⁻¹ i j) (hAinv : ∀ i j, 0 ≤ (M - N)⁻¹ i j)
    (hN : ∀ i j, 0 ≤ N i j) :
    let ρ := realMatrixSpectralRadius ((M - N)⁻¹ * N)
    realMatrixSpectralRadius (M⁻¹ * N) = ρ / (1 + ρ) := by
  let G := M⁻¹ * N
  let H := (M - N)⁻¹ * N
  have hG (i j : Fin n) : 0 ≤ G i j := by
    change 0 ≤ (M⁻¹ * N) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hMinv i k) (hN k j)
  have hH (i j : Fin n) : 0 ≤ H i j := by
    change 0 ≤ ((M - N)⁻¹ * N) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hAinv i k) (hN k j)
  have hconv := (inverse_nonneg_iff_spectralRadius_lt_one M N hM hMinv hG).mp ⟨hA, hAinv⟩
  have he : (1 - G) * H = G := by
    have hleft : 1 - G = M⁻¹ * (M - N) := by
      dsimp only [G]
      rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)]
    rw [hleft]
    dsimp only [H, G]
    rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA)]
  change realMatrixSpectralRadius G = realMatrixSpectralRadius H / (1 + realMatrixSpectralRadius H)
  by_cases hzero : n = 0
  · subst n
    simp only [realMatrixSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton,
      add_zero, ENNReal.zero_div]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hzero⟩⟩
  have hu : IsUnit (1 - G) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr
      (inverse_one_sub_nonneg G hG hconv).1
  -- Use the nonnegative Perron eigenvectors of both iteration matrices.
  obtain ⟨q, hq, hρG, v, hv, hv₀, hvG⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hG
  obtain ⟨r, hr, hρH, w, hw, hw₀, hwH⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hH
  have hq₁ : q < 1 := ENNReal.ofReal_lt_one.mp (hρG ▸ hconv)
  have hqH := mulVec_eq_div_one_sub_smul_of_one_sub_mul he hu hq₁ hvG
  have hrG := mulVec_eq_div_one_add_smul_of_one_sub_mul he hr hwH
  have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hG hw hw₀ hrG.ge
  have hge := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hH hv hv₀ hqH.ge
  rw [hρG] at hle
  rw [hρH] at hge
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hq).mp hle
  have h₂ := (ENNReal.ofReal_le_ofReal_iff hr).mp hge
  have hqr : q = r / (1 + r) := by
    apply le_antisymm ?_ h₁
    apply (le_div_iff₀ (show 0 < 1 + r by positivity)).mpr
    have := (div_le_iff₀ (sub_pos.mpr hq₁)).mp h₂
    nlinarith only [this]
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hρG, hρH, hqr,
    ENNReal.ofReal_div_of_pos (show 0 < 1 + r by positivity), ENNReal.ofReal_add zero_le_one hr,
    ENNReal.ofReal_one]

end NASC
