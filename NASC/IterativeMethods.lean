module

public import NASC.EigenvalueMethods
public import NASC.IterativeMethods.SOR

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Iterative methods for linear systems

Stationary affine iterations and matrix splittings, M-matrices, weakly regular and regular
splittings, the Stein–Rosenberg theorem, SOR (Ostrowski–Reich) and Jacobi in the energy norm,
Chebyshev semi-iteration, conjugate gradients with and without preconditioning, and GMRES.
Convergence of Krylov methods is formulated in exact arithmetic. Gap numbers refer to section 5
of `GAPS.md`. The stationary iteration criterion uses Mathlib's Gelfand formula and geometric
bound on powers. For nonnegative splittings, the comparison of the spectral radius
with a positive vector and the spectral radius formulas use TauCeti’s Perron–Frobenius
theorem. Jacobi convergence uses the Ostrowski–Reich criterion, and the energy norm
identity uses Mathlib’s positive matrix square root and norm of a self-adjoint operator.
The minimax proof uses Mathlib's Chebyshev extremal theorem and its interval bound.

## Notation

* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`; positive definiteness of complex matrices uses `ComplexOrder`.
* The spectral radius of a real matrix is taken after extension of scalars to `ℂ`
  (`realMatrixSpectralRadius`).

## Main definitions

* `realMatrixSpectralRadius`, `energyNorm`, `IsConjugateGradient`, `IsGMRESIterate`.

## Main results

* `iterate_affine_sub_eq`, `tendsto_iterate_affine_iff_spectralRadius_lt_one`,
  `splittingIteration_converges_iff`: convergence of stationary iterations.
* `inverse_nonneg_iff_exists_smul_one_sub` (M-matrices),
  `inverse_nonneg_iff_spectralRadius_lt_one`, `spectralRadius_regularSplitting_eq`.
* `stein_rosenberg`, `spectralRadius_sor_lt_one_iff` (Ostrowski–Reich),
  `spectralRadius_pointSOR_lt_one_iff`, `spectralRadius_blockSOR_lt_one_iff`,
  `spectralRadius_jacobi_eq_energyNorm`.
* `isLeast_chebyshevSemiIteration`.
* `IsConjugateGradient.energyNorm_sub_le`, `IsConjugateGradient.eq_of_ambient_dimension`,
  `IsConjugateGradient.energyNorm_error_le`.
* `IsGMRESIterate.isLeast_residual_polynomial`, `exists_isGMRESIterate_norm_residual_eq`
  (Greenbaum–Pták–Strakoš), `IsGMRESIterate.norm_residual_le_of_fieldOfValues` (Elman).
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

/-- **Gap 5.7.** Stein--Rosenberg comparison of the Jacobi and Gauss--Seidel radii. -/
theorem stein_rosenberg {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j, i ≤ j → L i j = 0) (hU : ∀ i j, j ≤ i → U i j = 0)
    (hB : ∀ i j, 0 ≤ (L + U) i j) :
    let ρJ := realMatrixSpectralRadius (L + U)
    let ρGS := realMatrixSpectralRadius ((1 - L)⁻¹ * U)
    (ρGS = 0 ∧ ρJ = 0) ∨ (0 < ρGS ∧ ρGS < ρJ ∧ ρJ < 1) ∨
      (ρGS = 1 ∧ ρJ = 1) ∨ (1 < ρJ ∧ ρJ < ρGS) := by
  sorry

/-- Beyond either endpoint, a polynomial bounded by one on the unit interval is dominated
in absolute value by the Chebyshev polynomial of its degree bound. -/
private theorem abs_eval_le_abs_eval_chebyshev {m : ℕ} {p : ℝ[X]} {x : ℝ}
    (hp : p.natDegree ≤ m) (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1)
    (hx : 1 ≤ |x|) : |p.eval x| ≤ |(Chebyshev.T ℝ m).eval x| := by
  have bound {q : ℝ[X]} {y : ℝ} (hq : q.natDegree ≤ m)
      (hbq : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |q.eval z| ≤ 1) (hy : 1 ≤ y) :
      |q.eval y| ≤ |(Chebyshev.T ℝ m).eval y| := by
    have ext (r : ℝ[X]) (hr : r.natDegree ≤ m)
        (hbr : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r.eval z| ≤ 1) :
        r.eval y ≤ (Chebyshev.T ℝ m).eval y := by
      -- Mathlib's extremal derivative theorem includes the polynomial itself at order zero.
      simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy
        ((natDegree_le_iff_degree_le).mp hr) hbr
    have hn : (-q).natDegree ≤ m := by simpa using hq
    have hbn : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(-q).eval z| ≤ 1 := by simpa using hbq
    exact (abs_le.mpr ⟨by simpa using neg_le_neg (ext _ hn hbn), ext _ hq hbq⟩).trans
      (le_abs_self _)
  by_cases h : 0 ≤ x
  · exact bound hp hb (by simpa [abs_of_nonneg h] using hx)
  · have hx' : 1 ≤ -x := by simpa [abs_of_neg (lt_of_not_ge h)] using hx
    have hdeg : (p.comp (-X)).natDegree ≤ m :=
      natDegree_comp_le.trans (by simpa using hp)
    have hb' (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |(p.comp (-X)).eval y| ≤ 1 := by
      simpa using hb (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he : |(Chebyshev.T ℝ m).eval (-x)| = |(Chebyshev.T ℝ m).eval x| := by
      rw [Chebyshev.T_eval_neg, abs_mul]
      simp
    simpa only [eval_comp, eval_neg, eval_X, neg_neg, he] using bound hdeg hb' hx'

/-- An affine substitution preserves a polynomial degree bound. -/
private theorem natDegree_comp_affine_le {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m)
    {c d : ℝ} (hc : c ≠ 0) : (p.comp (C c * X + C d)).natDegree ≤ m := by
  exact natDegree_comp_le.trans (by rwa [natDegree_add_C, natDegree_C_mul_X _ hc, mul_one])

/-- The normalized affine transform of the Chebyshev polynomial attains its uniform bound
at the right endpoint. -/
private theorem exists_chebyshev_affine_attainer {a b c d t : ℝ} {m : ℕ}
    (hab : a < b) (hc : 0 < c) (hb : d + c = b) (ht_eval : c * t + d = 1)
    (hpair : ∀ y, y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b)
    (hTt : 0 < |(Chebyshev.T ℝ m).eval t|) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 1 = 1 ∧
      1 / |(Chebyshev.T ℝ m).eval t| = sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b) := by
  let T := Chebyshev.T ℝ m
  have hT : T.natDegree ≤ m := by simp [T, Chebyshev.natDegree_T]
  have ht : (1 - d) / c = t := by
    apply (div_eq_iff hc.ne').mpr
    linarith only [ht_eval, mul_comm c t]
  let p := C (T.eval t)⁻¹ * T.comp (C c⁻¹ * X + C (-d / c))
  have hpe (x : ℝ) : p.eval x = (T.eval t)⁻¹ * T.eval ((x - d) / c) := by
    dsimp only [p]
    rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
    congr 1
    field_simp [hc.ne']
    ring_nf
  refine ⟨p, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hT (inv_ne_zero hc.ne'))
  · rw [hpe, ht, inv_mul_cancel₀ (abs_pos.mp hTt)]
  · refine (IsGreatest.csSup_eq ?_).symm
    refine ⟨⟨b, ⟨hab.le, le_rfl⟩, ?_⟩, ?_⟩
    · have hbc : (b - d) / c = 1 := by rw [← hb, add_sub_cancel_left, div_self hc.ne']
      dsimp only
      rw [hpe, hbc, Chebyshev.T_eval_one, mul_one, abs_inv, one_div]
    · rintro _ ⟨x, hx, rfl⟩
      have hid : c * ((x - d) / c) + d = x := by
        rw [mul_comm c, div_mul_cancel₀ _ hc.ne', sub_add_cancel]
      have hy : (x - d) / c ∈ Set.Icc (-1 : ℝ) 1 := (hpair _).mpr (by rwa [hid])
      -- Mathlib bounds Chebyshev polynomials by one on the canonical interval.
      have he : |T.eval ((x - d) / c)| ≤ 1 :=
        abs_le.mpr (Chebyshev.eval_T_real_mem_Icc _ hy)
      dsimp only
      rw [hpe, abs_mul, abs_inv, one_div]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (abs_nonneg _))

/-- Normalizing the interval bound and changing variables gives a lower bound for
every polynomial with the prescribed normalization. -/
private theorem one_div_abs_eval_chebyshev_le_csSup {p : ℝ[X]} {a b c d t : ℝ} {m : ℕ}
    (hab : a < b) (hc : 0 < c) (ht : 1 ≤ |t|) (ht_eval : c * t + d = 1)
    (hpair : ∀ y, y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b)
    (hTt : 0 < |(Chebyshev.T ℝ m).eval t|) (hp : p.natDegree ≤ m) (hp₁ : p.eval 1 = 1) :
    1 / |(Chebyshev.T ℝ m).eval t| ≤ sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b) := by
  let M := sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)
  have hM (x : ℝ) (hx : x ∈ Set.Icc a b) : |p.eval x| ≤ M :=
    le_csSup (isCompact_Icc.image p.continuous.abs).bddAbove ⟨x, hx, rfl⟩
  have hMpos : 0 < M := by
    by_contra! hz
    have he : p = 0 := p.eq_zero_of_infinite_isRoot <| (Set.Ioo_infinite hab).mono
      fun x hx ↦ abs_eq_zero.mp (le_antisymm ((hM x (Set.Ioo_subset_Icc_self hx)).trans hz)
        (abs_nonneg _))
    simp [he] at hp₁
  let q := C M⁻¹ * p.comp (C c * X + C d)
  have hqd : q.natDegree ≤ m := (natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hp hc.ne')
  have hqe (x : ℝ) : q.eval x = M⁻¹ * p.eval (c * x + d) := by simp [q, eval_comp]
  have hqb (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |q.eval x| ≤ 1 := by
    rw [hqe, abs_mul, abs_of_nonneg (inv_nonneg.mpr hMpos.le), ← inv_mul_cancel₀ hMpos.ne']
    exact mul_le_mul_of_nonneg_left (hM _ ((hpair _).mp hx)) (inv_nonneg.mpr hMpos.le)
  have h := abs_eval_le_abs_eval_chebyshev hqd hqb ht
  rw [hqe, ht_eval, hp₁, mul_one, abs_of_nonneg (inv_nonneg.mpr hMpos.le)] at h
  exact (div_le_iff₀ hTt).mpr (by
    simpa [mul_comm] using (inv_le_iff_one_le_mul₀' hMpos).mp h)


/-- **Gap 5.11.** The rescaled Chebyshev polynomial attains the semi-iteration minimax
budget on a spectral interval `[a, b]` that does not contain `1`, on either side of it. -/
theorem isLeast_chebyshevSemiIteration {a b : ℝ} (hab : a < b) (h₁ : 1 ∉ Set.Icc a b)
    (m : ℕ) :
    IsLeast {t : ℝ | ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 1 = 1 ∧
      t = sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)}
      (1 / |(Polynomial.Chebyshev.T ℝ m).eval ((2 - a - b) / (b - a))|) := by
  let c : ℝ := (b - a) / 2
  let d : ℝ := (a + b) / 2
  let t : ℝ := (1 - d) / c
  let T := Chebyshev.T ℝ m
  have hc : 0 < c := by dsimp only [c]; linarith
  have ha : d - c = a := by dsimp only [c, d]; ring_nf
  have hb : d + c = b := by dsimp only [c, d]; ring_nf
  have hpair (y : ℝ) : y ∈ Set.Icc (-1 : ℝ) 1 ↔ c * y + d ∈ Set.Icc a b := by
    rw [← ha, ← hb]
    constructor
    · intro hy
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hy.1 hc.le],
        by nlinarith [mul_le_mul_of_nonneg_left hy.2 hc.le]⟩
    · intro hy
      refine ⟨(mul_le_mul_iff_left₀ hc).mp ?_, (mul_le_mul_iff_left₀ hc).mp ?_⟩
      · linarith [hy.1]
      · linarith [hy.2]
  have ht_eval : c * t + d = 1 := by
    dsimp only [t]
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
    ring_nf
  have ht : 1 ≤ |t| := by
    by_contra! h
    have hmem := (hpair t).mp ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    exact h₁ (ht_eval ▸ hmem)
  have ht_explicit : t = (2 - a - b) / (b - a) := by
    dsimp only [t, c, d]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring_nf
  rw [← ht_explicit]
  -- Folding `T` keeps the minimizing value and its witness in the same notation.
  change IsLeast _ (1 / |T.eval t|)
  have hTt : 0 < |T.eval t| := by
    have h := abs_eval_le_abs_eval_chebyshev (p := (1 : ℝ[X])) (m := m) (by simp)
      (by simp) ht
    simp only [eval_one, abs_one] at h
    exact zero_lt_one.trans_le h
  exact ⟨exists_chebyshev_affine_attainer hab hc hb ht_eval hpair hTt,
    fun _ ⟨p, hp, hp₁, ht'⟩ ↦ ht' ▸
      one_div_abs_eval_chebyshev_le_csSup hab hc ht ht_eval hpair hTt hp hp₁⟩

/-- Energy length `√(re ⟪x, A x⟫)` induced by a positive definite self-adjoint endomorphism.
For an indefinite `A` it is the junk value `0` wherever `re ⟪x, A x⟫ < 0`. -/
def energyNorm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (A : H →ₗ[𝕜] H) (x : H) : ℝ :=
  Real.sqrt (RCLike.re ⟪x, A x⟫_𝕜)

/-- The energy norm is the square root of the real part of `⟪x, A x⟫`. -/
theorem energyNorm_def {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A : H →ₗ[𝕜] H) (x : H) :
    energyNorm A x = Real.sqrt (RCLike.re ⟪x, A x⟫_𝕜) := (rfl)

/-- The Jacobi splitting can be viewed as an unrelaxed splitting with positive definite
reflected diagonal. -/
private theorem spectralRadius_jacobi_lt_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (hD : ((2 : ℂ) • Matrix.diagonal A.diag - A).PosDef) :
    spectralRadius ℂ (1 - (Matrix.diagonal A.diag)⁻¹ * A) < 1 := by
  let D := Matrix.diagonal A.diag
  let R := (2 : ℂ) • D - A
  let E := D - A
  have hDp : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ hA.diag_pos
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hDp.isUnit
  have he : Eᴴ = E := (hDp.isHermitian.sub hA.isHermitian).eq
  have hRD : R - E = D := by
    dsimp only [R, E]
    rw [two_smul]
    abel
  have hAR : R - E - Eᴴ = A := by
    rw [he, hRD]
    dsimp only [E]
    abel
  have hd' : (R - ((1 : ℝ) : ℂ) • E).det ≠ 0 := by
    simpa only [Complex.ofReal_one, one_smul, hRD] using isUnit_iff_ne_zero.mp hd
  have hs := (spectralRadius_sor_lt_one_iff R E (ω := 1) hD zero_lt_one (by norm_num)
    hd').mpr (hAR.symm ▸ hA)
  change spectralRadius ℂ (1 - D⁻¹ * A) < 1
  simpa only [Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero, zero_smul, add_zero,
    hRD, he, E, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hd] using hs

/-- The operator norm as a supremum of length ratios, including the value zero at zero. -/
private theorem norm_eq_sSup_norm_apply_div_norm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : F →L[ℂ] F) :
    ‖L‖ = sSup (Set.range fun x : F ↦ ‖L x‖ / ‖x‖) := by
  have hub (x : F) : ‖L x‖ / ‖x‖ ≤ ‖L‖ := by
    by_cases hx : x = 0
    · simp [hx]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (L.le_opNorm x)
  have hb : BddAbove (Set.range fun x : F ↦ ‖L x‖ / ‖x‖) := ⟨‖L‖,
    fun _ ⟨x, hx⟩ ↦ hx ▸ hub x⟩
  have hz : 0 ∈ Set.range (fun x : F ↦ ‖L x‖ / ‖x‖) := ⟨0, by simp⟩
  refine le_antisymm (L.opNorm_le_bound (le_csSup hb hz) fun x ↦ ?_) ?_
  · by_cases hx : x = 0
    · simp [hx]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp (le_csSup hb (Set.mem_range_self x))
  · exact csSup_le ⟨0, hz⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hub x

/-- The energy length induced by a Gram matrix equals the norm after applying its factor. -/
private theorem energyNorm_eq_norm_toEuclideanCLM {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    energyNorm (Sᴴ * S).toEuclideanLin x = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) S x‖ := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  change Real.sqrt (Complex.re ⟪x, F (Sᴴ * S) x⟫_ℂ) = _
  rw [map_mul, mul_apply_eq_comp, ← Matrix.star_eq_conjTranspose, map_star]
  change Real.sqrt (Complex.re ⟪x, (F S).adjoint (F S x)⟫_ℂ) = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change Real.sqrt (((‖F S x‖ : ℂ) ^ 2).re) = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg (F S x))]

/-- Conjugating by an invertible factor converts the energy norm ratio to the ordinary
operator norm ratio. -/
private theorem sSup_energyNorm_ratio_eq_norm_conj {n : ℕ}
    (S B : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S.det) :
    sSup (Set.range fun x : EuclideanSpace ℂ (Fin n) ↦
      energyNorm (Sᴴ * S).toEuclideanLin (B.toEuclideanLin x) /
        energyNorm (Sᴴ * S).toEuclideanLin x) = ‖S * B * S⁻¹‖ := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  let M := S * B * S⁻¹
  have hmul (x : EuclideanSpace ℂ (Fin n)) : F M (F S x) = F S (F B x) := by
    change (F M * F S) x = (F S * F B) x
    rw [← map_mul, ← map_mul]
    dsimp only [M]
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hS]
  have hsurj : Function.Surjective (F S) := by
    intro x
    refine ⟨F S⁻¹ x, ?_⟩
    change (F S * F S⁻¹) x = x
    rw [← map_mul, Matrix.mul_nonsing_inv _ hS, map_one, one_apply_eq_self]
  simp_rw [energyNorm_eq_norm_toEuclideanCLM]
  change sSup (Set.range fun x ↦ ‖F S (F B x)‖ / ‖F S x‖) = ‖M‖
  simp_rw [← hmul]
  rw [show (Set.range fun x ↦ ‖F M (F S x)‖ / ‖F S x‖) =
      Set.range (fun y ↦ ‖F M y‖ / ‖y‖) by exact hsurj.range_comp (fun y ↦ ‖F M y‖ / ‖y‖)]
  rw [← norm_eq_sSup_norm_apply_div_norm, Matrix.l2_opNorm_toEuclideanCLM]

/-- An operator similar to a Hermitian matrix has spectral radius equal to the norm
of that Hermitian representative. -/
private theorem spectralRadius_eq_nnNorm_of_hermitian_conj {n : ℕ}
    (S B : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    (hM : (S * B * S⁻¹).IsHermitian) :
    spectralRadius ℂ B = ‖S * B * S⁻¹‖₊ := by
  let u := hS.unit
  have hinv : S⁻¹ = ((u⁻¹ : Units _) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hS.unit_spec, Ring.inverse_unit]
  have he : spectrum ℂ (S * B * S⁻¹) = spectrum ℂ B := by
    rw [hinv, ← hS.unit_spec]
    exact spectrum.units_conjugate
  calc
    spectralRadius ℂ B = spectralRadius ℂ (S * B * S⁻¹) := by
      simp only [spectralRadius_eq_of_unital, he]
    _ = _ := IsSelfAdjoint.spectralRadius_eq_nnNorm (show IsSelfAdjoint (S * B * S⁻¹) from hM)

open scoped MatrixOrder in
/-- **Gap 5.9.** When both the matrix and the reflected diagonal splitting are positive
definite, the Jacobi spectral radius equals the induced energy norm and is below one. -/
theorem spectralRadius_jacobi_eq_energyNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (hD : ((2 : ℂ) • Matrix.diagonal A.diag - A).PosDef) :
    let B := 1 - (Matrix.diagonal A.diag)⁻¹ * A
    let s := spectralRadius ℂ B
    s < 1 ∧ s.toReal = sSup (Set.range fun x : EuclideanSpace ℂ (Fin n) ↦
      energyNorm A.toEuclideanLin (B.toEuclideanLin x) / energyNorm A.toEuclideanLin x) := by
  let D := Matrix.diagonal A.diag
  let B := 1 - D⁻¹ * A
  let S := CFC.sqrt A
  have hA₀ : 0 ≤ A := hA.posSemidef.nonneg
  have hSq : S * S = A := CFC.sqrt_mul_sqrt_self A hA₀
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hdetA := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hdetS : IsUnit S.det := by
    have h : IsUnit (S.det * S.det) := by rwa [← Matrix.det_mul, hSq]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp h))
  have hDp : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ hA.diag_pos
  have hAinv : A * S⁻¹ = S := by
    rw [← hSq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetS, Matrix.mul_one]
  have hM : (S * B * S⁻¹).IsHermitian := by
    have he : S * B * S⁻¹ = 1 - S * D⁻¹ * S := by
      dsimp only [B]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdetS]
      simp only [Matrix.mul_assoc, hAinv]
    rw [he]
    exact Matrix.isHermitian_one.sub (by simpa only [hS.eq] using
      Matrix.isHermitian_conjTranspose_mul_mul S hDp.isHermitian.inv)
  change spectralRadius ℂ B < 1 ∧ _
  refine ⟨spectralRadius_jacobi_lt_one A hA hD, ?_⟩
  rw [spectralRadius_eq_nnNorm_of_hermitian_conj S B ((Matrix.isUnit_iff_isUnit_det _).mpr hdetS)
    hM, ENNReal.coe_toReal]
  have hgram : Sᴴ * S = A := by rw [hS.eq, hSq]
  change ‖S * B * S⁻¹‖ = sSup (Set.range fun x : EuclideanSpace ℂ (Fin n) ↦
    energyNorm A.toEuclideanLin (B.toEuclideanLin x) / energyNorm A.toEuclideanLin x)
  rw [← sSup_energyNorm_ratio_eq_norm_conj S B hdetS, hgram]

/-- The exact preconditioned CG recurrence. Identity preconditioning gives ordinary CG.
After termination the residual is zero and the solution iterate is held fixed. -/
def IsConjugateGradient {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A C : H →ₗ[𝕜] H) (b x₀ : H) (x r p : ℕ → H) : Prop :=
  x 0 = x₀ ∧ r 0 = b - A x₀ ∧ p 0 = C (r 0) ∧ ∀ k,
    (r k = 0 → x (k + 1) = x k ∧ r (k + 1) = 0 ∧ p (k + 1) = 0) ∧
    (r k ≠ 0 →
      let a := ⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜
      let β := ⟪r (k + 1), C (r (k + 1))⟫_𝕜 / ⟪r k, C (r k)⟫_𝕜
      x (k + 1) = x k + a • p k ∧ r (k + 1) = r k - a • A (p k) ∧
        p (k + 1) = C (r (k + 1)) + β • p k)

/-- The preconditioned CG recurrence: initial residual and direction, a frozen state after a
zero residual, and otherwise the step, residual and direction updates. -/
theorem isConjugateGradient_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A C : H →ₗ[𝕜] H} {b x₀ : H} {x r p : ℕ → H} :
    IsConjugateGradient A C b x₀ x r p ↔
      x 0 = x₀ ∧ r 0 = b - A x₀ ∧ p 0 = C (r 0) ∧ ∀ k,
        (r k = 0 → x (k + 1) = x k ∧ r (k + 1) = 0 ∧ p (k + 1) = 0) ∧
        (r k ≠ 0 →
          x (k + 1) = x k + (⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜) • p k ∧
          r (k + 1) = r k - (⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜) • A (p k) ∧
          p (k + 1) = C (r (k + 1)) +
            (⟪r (k + 1), C (r (k + 1))⟫_𝕜 / ⟪r k, C (r k)⟫_𝕜) • p k) := Iff.rfl

/-- **Gap 5.12.** The CG iterates have the true residual, lie in the affine Krylov space and
minimize the energy norm of the error there. -/
theorem IsConjugateGradient.energyNorm_sub_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : A.IsHermitian) (hpos : ∀ x : EuclideanSpace 𝕜 (Fin n), x ≠ 0 →
      0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin LinearMap.id b x₀ x r p) (k : ℕ) :
    r k = b - A.toEuclideanLin (x k) ∧
      x k - x₀ ∈ krylovSubmodule A.toEuclideanLin (r 0) k ∧
      ∀ y, y - x₀ ∈ krylovSubmodule A.toEuclideanLin (r 0) k →
        energyNorm A.toEuclideanLin (x k - sol) ≤ energyNorm A.toEuclideanLin (y - sol) := by
  sorry

/-- **Gap 5.12.** Exact CG terminates with the solution by the ambient dimension. -/
theorem IsConjugateGradient.eq_of_ambient_dimension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : A.IsHermitian) (hpos : ∀ x : EuclideanSpace 𝕜 (Fin n), x ≠ 0 →
      0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin LinearMap.id b x₀ x r p) :
    x n = sol := by
  sorry

/-- **Gaps 5.13 and 5.17.** Condition-number bound for preconditioned CG in the
original energy norm. Take the preconditioner to be the identity for ordinary CG. -/
theorem IsConjugateGradient.energyNorm_error_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hMpos : ∀ v : EuclideanSpace 𝕜 (Fin n), v ≠ 0 → 0 < RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜)
    {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ v : EuclideanSpace 𝕜 (Fin n),
      γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ∧
      RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ≤ Γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin (M⁻¹).toEuclideanLin b x₀ x r p) (k : ℕ) :
    let q := (Real.sqrt (Γ / γ) - 1) / (Real.sqrt (Γ / γ) + 1)
    energyNorm A.toEuclideanLin (x k - sol) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * energyNorm A.toEuclideanLin (x₀ - sol) := by
  sorry

/-- A GMRES iterate is a residual minimizer in its affine Krylov space. -/
def IsGMRESIterate {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A : H →ₗ[𝕜] H) (b x₀ : H) (k : ℕ) (x : H) : Prop :=
  let K := krylovSubmodule A (b - A x₀) k
  x - x₀ ∈ K ∧ ∀ y, y - x₀ ∈ K → ‖b - A x‖ ≤ ‖b - A y‖

/-- A GMRES iterate lies in the affine Krylov space and minimizes the residual norm there. -/
theorem isGMRESIterate_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →ₗ[𝕜] H} {b x₀ : H} {k : ℕ} {x : H} :
    IsGMRESIterate A b x₀ k x ↔ x - x₀ ∈ krylovSubmodule A (b - A x₀) k ∧
      ∀ y, y - x₀ ∈ krylovSubmodule A (b - A x₀) k → ‖b - A x‖ ≤ ‖b - A y‖ := Iff.rfl

/-- **Gap 5.14.** GMRES residual minimization is equivalently a normalized polynomial
minimization. -/
theorem IsGMRESIterate.isLeast_residual_polynomial {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : H →ₗ[𝕜] H}
    {b x₀ x : H} {k : ℕ} (h : IsGMRESIterate A b x₀ k x) :
    IsLeast {t : ℝ | ∃ p : 𝕜[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      t = ‖(Polynomial.aeval A p) (b - A x₀)‖} ‖b - A x‖ := by
  let r := b - A x₀
  have hs (c : Fin k → 𝕜) :
      (Polynomial.aeval A (∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j))) r =
      A (∑ j : Fin k, c j • (A ^ j.val) r) := by
    simp only [map_sum, LinearMap.sum_apply, Polynomial.aeval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply, pow_succ', mul_apply_eq_comp, map_smul]
  obtain ⟨hx, hmin⟩ := isGMRESIterate_iff.mp h
  rw [krylovSubmodule_def] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  let p : 𝕜[X] := 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j)
  refine ⟨⟨p, ?_, ?_, ?_⟩, ?_⟩
  · apply (Polynomial.natDegree_sub_le _ _).trans
    rw [Polynomial.natDegree_one, zero_max]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.succ_le_of_lt i.isLt)
  · have hp : (Polynomial.evalRingHom (0 : 𝕜)) p = 1 := by
      have hp : p = 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j) := rfl
      rw [hp, map_sub, map_one, map_sum]
      simp
    exact hp
  · have hval : (Polynomial.aeval A p) r = b - A x := by
      have hp : p = 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j) := rfl
      have hap : (Polynomial.aeval A) p = (1 : H →ₗ[𝕜] H) -
          (Polynomial.aeval A) (∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j)) := by
        rw [hp, map_sub, map_one]
      rw [hap, LinearMap.sub_apply, one_apply_eq_self, hs, hc, map_sub]
      exact sub_sub_sub_cancel_right _ _ _
    exact congrArg norm hval.symm
  · rintro _ ⟨q, hq, hq0, rfl⟩
    let d (j : Fin k) := q.coeff (j.val + 1)
    have hqsum : q = 1 + ∑ j : Fin k, Polynomial.monomial (j.val + 1) (d j) := by
      have hqcoeff : q.coeff 0 = 1 := q.coeff_zero_eq_eval_zero.trans hq0
      rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), Finset.sum_range_succ',
        ← Fin.sum_univ_eq_sum_range, hqcoeff, pow_zero, mul_one, Polynomial.C_1, add_comm]
      simp only [d, Polynomial.C_mul_X_pow_eq_monomial]
    let y := x₀ - ∑ j : Fin k, d j • (A ^ j.val) r
    have hy : y - x₀ ∈ krylovSubmodule A r k := by
      dsimp only [y]
      rw [sub_sub_cancel_left, krylovSubmodule_def]
      exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun 𝕜).mpr ⟨d, rfl⟩)
    have hval : (Polynomial.aeval A q) r = b - A y := by
      rw [hqsum, map_add, LinearMap.add_apply, map_one, one_apply_eq_self, hs]
      dsimp only [r, y]
      rw [map_sub, sub_sub_eq_add_sub]
      abel
    rw [hval]
    exact hmin y hy

/-- **Gap 5.15.** Every positive nonincreasing residual curve can occur with any
prescribed nonzero characteristic roots. -/
theorem exists_isGMRESIterate_norm_residual_eq {n : ℕ} (f : Fin (n + 1) → ℝ)
    (eigs : Fin (n + 1) → ℂ) (hf : Antitone f) (hpos : ∀ k, 0 < f k) (he : ∀ j, eigs j ≠ 0) :
    ∃ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (b : EuclideanSpace ℂ (Fin (n + 1)))
      (x : ℕ → EuclideanSpace ℂ (Fin (n + 1))),
      A.charpoly.roots = Multiset.ofList (List.ofFn eigs) ∧
        (∀ k, IsGMRESIterate A.toEuclideanLin b 0 k (x k)) ∧
        (∀ k : Fin (n + 1), ‖b - A.toEuclideanLin (x k.val)‖ = f k) ∧
        A.toEuclideanLin (x (n + 1)) = b := by
  sorry

/-- A quadratic lower bound for the numerical range on unit vectors extends by
homogeneity to arbitrary vectors. -/
private theorem mul_sq_norm_le_norm_inner_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {ν : ℝ}
    (hfield : ∀ v, ‖v‖ = 1 → ν ≤ ‖⟪v, A v⟫_ℂ‖) (v : H) :
    ν * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let s : ℂ := (↑‖v‖ : ℂ)⁻¹
  have hsn : ‖s‖ = ‖v‖⁻¹ := by simp [s]
  have hs : ‖s • v‖ = 1 := by rw [norm_smul, hsn, inv_mul_cancel₀ hn.ne']
  have h := hfield (s • v) hs
  rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
    hsn, ← mul_assoc, ← pow_two, inv_pow] at h
  simpa only [mul_comm ν] using (le_inv_mul_iff₀ (pow_pos hn 2)).mp h

/-- Orthogonal one-dimensional minimization of a residual along its image gives
the field-of-values contraction estimate. -/
private theorem exists_norm_sub_smul_le_of_fieldOfValues {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {ν M : ℝ} (hν : 0 < ν) (hνM : ν ≤ M)
    (hA : ∀ v, ‖A v‖ ≤ M * ‖v‖)
    (hfield : ∀ v, ν * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖) (v : H) :
    ∃ β : ℂ, ‖v - β • A v‖ ≤ Real.sqrt (1 - ν ^ 2 / M ^ 2) * ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  have hm : 0 < M := hν.trans_le hνM
  have hw : A v ≠ 0 := by
    intro hz
    have hf := hfield v
    rw [hz, inner_zero_right, norm_zero] at hf
    exact (not_le_of_gt (mul_pos hν (pow_pos (norm_pos_iff.mpr hv) 2))) hf
  have hwn : 0 < ‖A v‖ := norm_pos_iff.mpr hw
  let β := ⟪A v, v⟫_ℂ / ((↑‖A v‖ : ℂ) ^ 2)
  have hden : (↑‖A v‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hwn.ne')
  have hβ : β * (↑‖A v‖ : ℂ) ^ 2 = ⟪A v, v⟫_ℂ := div_mul_cancel₀ _ hden
  have horth : ⟪β • A v, v - β • A v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    -- With the complex scalar field, the RCLike cast is Complex.ofReal.
    change (starRingEnd ℂ) β * (⟪A v, v⟫_ℂ - β * (↑‖A v‖ : ℂ) ^ 2) = 0
    rw [hβ, sub_self, mul_zero]
  have hpyth : ‖v‖ ^ 2 = ‖β • A v‖ ^ 2 + ‖v - β • A v‖ ^ 2 := by
    have hv' : β • A v + (v - β • A v) = v := by abel
    simpa only [hv', pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsize : ‖β • A v‖ = ‖⟪A v, v⟫_ℂ‖ / ‖A v‖ := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp [hwn.ne']
  have hratio : ν / M * ‖v‖ ≤ ‖β • A v‖ := by
    rw [hsize, norm_inner_symm]
    apply (le_div_iff₀ hwn).mpr
    calc
      ν / M * ‖v‖ * ‖A v‖ ≤ ν / M * ‖v‖ * (M * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hA v) (by positivity)
      _ = ν * ‖v‖ ^ 2 := by field_simp [hm.ne']
      _ ≤ _ := hfield v
  have hνsq : ν ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hν.le hνM _
  have hnon : 0 ≤ 1 - ν ^ 2 / M ^ 2 :=
    sub_nonneg.mpr ((div_le_one (pow_pos hm 2)).mpr hνsq)
  refine ⟨β, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [mul_pow, Real.sq_sqrt hnon]
  have hsq := pow_le_pow_left₀ (by positivity) hratio 2
  rw [mul_pow, div_pow] at hsq
  nlinarith only [hpyth, hsq]

/-- **Gap 5.18.** A uniform positive lower bound on the modulus of the field of values
yields the geometric GMRES residual factor. -/
theorem IsGMRESIterate.norm_residual_le_of_fieldOfValues {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {ν : ℝ} (hν : 0 < ν)
    (hfield : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 →
      ν ≤ ‖⟪v, A.toEuclideanLin v⟫_ℂ‖)
    {b x₀ x : EuclideanSpace ℂ (Fin (n + 1))} {k : ℕ}
    (h : IsGMRESIterate A.toEuclideanLin b x₀ k x) :
    A.det ≠ 0 ∧ ‖b - A.toEuclideanLin x‖ ≤
      (Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2)) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  let L := A.toEuclideanLin
  let r := b - L x₀
  let c := Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2)
  have hfield' := mul_sq_norm_le_norm_inner_of_unit L hfield
  have hA (v) : ‖L v‖ ≤ ‖A‖ * ‖v‖ := by
    have he : (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A) v = L v := by
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simpa only [he, Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A).le_opNorm v
  let u : EuclideanSpace ℂ (Fin (n + 1)) := PiLp.single 2 0 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hνA : ν ≤ ‖A‖ := by
    have hc := norm_inner_le_norm (𝕜 := ℂ) u (L u)
    rw [hu, one_mul] at hc
    have hAu := hA u
    rw [hu, mul_one] at hAu
    exact (hfield u hu).trans (hc.trans hAu)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv ↦ ?_
    have hf := hfield' v
    rw [hv, inner_zero_right, norm_zero] at hf
    by_contra! hne
    exact (not_le_of_gt (mul_pos hν (pow_pos (norm_pos_iff.mpr hne) 2))) hf
  have hM : Function.Injective A.mulVec := by
    intro u v huv
    exact congrArg (WithLp.ofLp : EuclideanSpace ℂ (Fin (n + 1)) → _)
      (hL (a₁ := WithLp.toLp 2 u) (a₂ := WithLp.toLp 2 v)
        (congrArg (WithLp.toLp 2) huv))
  refine ⟨isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hM)), ?_⟩
  suffices ∃ p : ℂ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ‖(Polynomial.aeval L p) r‖ ≤ c ^ k * ‖r‖ by
    obtain ⟨p, hp, hp₀, hpr⟩ := this
    exact (h.isLeast_residual_polynomial.2 ⟨p, hp, hp₀, rfl⟩).trans hpr
  clear h
  induction k with
  | zero => exact ⟨1, by simp, by simp, by simp [one_apply_eq_self]⟩
  | succ k ih =>
    obtain ⟨p, hp, hp₀, hpr⟩ := ih
    let v := (Polynomial.aeval L p) r
    obtain ⟨β, hβ⟩ := exists_norm_sub_smul_le_of_fieldOfValues L hν hνA hA hfield' v
    let q := (1 - C β * X) * p
    have hd : (1 - C β * X).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by
        simpa using (natDegree_C_mul_le β (X : ℂ[X])).trans natDegree_X_le)
    refine ⟨q, (natDegree_mul_le.trans (by omega)), by simp [q, hp₀], ?_⟩
    have hq : (Polynomial.aeval L q) r = v - β • L v := by
      simp [q, v, mul_apply_eq_comp, one_apply_eq_self, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one]
    rw [hq, pow_succ']
    exact hβ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpr (Real.sqrt_nonneg _))

end NASC
