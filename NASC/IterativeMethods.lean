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

* `realMatrixSpectralRadius`, `energyNorm`.
* Conjugate gradients and GMRES are in `NASC.IterativeMethods.Krylov`.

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
  `IsConjugateGradient.energyNorm_error_le`, `exists_isGMRESIterate_norm_residual_eq`,
  and `IsGMRESIterate.norm_residual_le_of_fieldOfValues`, in `NASC.IterativeMethods.Krylov`.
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


end NASC
