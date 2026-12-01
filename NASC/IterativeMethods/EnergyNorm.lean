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
# Energy norms and Jacobi iteration

The energy norm identity for Jacobi iteration and its spectral convergence criterion.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace ComplexOrder
open Filter Matrix Polynomial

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
