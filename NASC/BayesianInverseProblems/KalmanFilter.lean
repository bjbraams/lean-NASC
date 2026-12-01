/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum
public import NASC.BayesianInverseProblems.GaussianPosterior

/-!
# Kalman filtering

Gaussian prediction and conditioning with the Kalman mean and covariance.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix Topology

open TauCeti.Probability

/-- A congruent copy `M C Mᵀ` of a positive semidefinite matrix stays positive semidefinite. -/
private theorem posSemidef_mul_mul_transpose {n : ℕ} {M C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) : (M * C * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same M

/-- Process noise makes the predicted covariance positive definite, even if `C` is singular. -/
private theorem posDef_mul_transpose_add {n : ℕ} {M C Q : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hQ : Q.PosDef) : (M * C * Mᵀ + Q).PosDef :=
  PosDef.posSemidef_add (posSemidef_mul_mul_transpose hC) hQ

/-- The information matrix `S⁻¹ + Hᵀ Γ⁻¹ H` is positive definite. -/
private theorem posDef_inv_add_observation {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) : (S⁻¹ + Hᵀ * Γ⁻¹ * H).PosDef := by
  refine hS.inv.add_posSemidef ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.posSemidef.conjTranspose_mul_mul_same H

/-- The law of `M x + z` for independent `x ~ N(m, C)` and `z ~ N(0, Q)` is
`N(M m, M C Mᵀ + Q)`. The prior covariance may be singular. -/
private theorem map_prod_add_eq_multivariateGaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {C Q : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ (Fin n)) :
    ((multivariateGaussian m C).prod (multivariateGaussian 0 Q)).map
        (fun p ↦ M.toEuclideanLin p.1 + p.2) =
      multivariateGaussian (M.toEuclideanLin m) (M * C * Mᵀ + Q) := by
  have hMC : (M * C * Mᵀ).PosSemidef := posSemidef_mul_mul_transpose hC
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin x + 0) =
      fun x ↦ M.toEuclideanLin x := by
    funext x
    rw [add_zero]
  have hpush : (multivariateGaussian m C).map (fun x ↦ M.toEuclideanLin x) =
      multivariateGaussian (M.toEuclideanLin m) (M * C * Mᵀ) := by
    rw [← hzero, map_affine_multivariateGaussian m hC M 0]
    simp only [add_zero]
  have hadd : ((multivariateGaussian m C).prod (multivariateGaussian 0 Q)).map
      (fun p ↦ M.toEuclideanLin p.1 + p.2) =
      (multivariateGaussian m C).map (fun x ↦ M.toEuclideanLin x) ∗
        (multivariateGaussian 0 Q).map (fun z ↦ z) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hadd, Measure.map_id', hpush, multivariateGaussian_conv_multivariateGaussian _ _ hMC hQ,
    add_zero]

/-- A real symmetric quadratic form expands by polarization. -/
private theorem inner_sub_toEuclideanLin_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x m : EuclideanSpace ℝ ι) :
    inner ℝ (x - m) (A.toEuclideanLin (x - m)) =
      inner ℝ x (A.toEuclideanLin x) - 2 * inner ℝ x (A.toEuclideanLin m) +
        inner ℝ m (A.toEuclideanLin m) := by
  have hsym (u v : EuclideanSpace ℝ ι) :
      inner ℝ u (A.toEuclideanLin v) = inner ℝ (A.toEuclideanLin u) v := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [(A.toEuclideanLin).map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym m x,
    real_inner_comm x (A.toEuclideanLin m)]
  ring

/-- A Hermitian form tested on `B x` against `y` is the transposed congruence tested on `x`. -/
private theorem inner_hermitian_toEuclideanLin_comp {n p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y (A.toEuclideanLin (B.toEuclideanLin x)) =
      inner ℝ x ((Bᵀ * A).toEuclideanLin y) := by
  have hsym (u v : EuclideanSpace ℝ (Fin p)) :
      inner ℝ u (A.toEuclideanLin v) = inner ℝ (A.toEuclideanLin u) v := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [hsym, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    real_inner_comm x (B.conjTranspose.toEuclideanLin (A.toEuclideanLin y)),
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The quadratic form of `A` at `H x` is the quadratic form of `Hᵀ A H`. -/
private theorem inner_toEuclideanLin_congruence {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (H.toEuclideanLin x) (A.toEuclideanLin (H.toEuclideanLin x)) =
      inner ℝ x ((Hᵀ * A * H).toEuclideanLin x) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin H A x

/-- For positive reals, the ratio of the reciprocal square roots is the square root of the
reciprocal ratio. -/
private theorem rpow_neg_half_div_rpow_neg_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (-(1 : ℝ) / 2) / b ^ (-(1 : ℝ) / 2) = (b / a) ^ ((1 : ℝ) / 2) := by
  have hexp : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
  rw [hexp, Real.rpow_neg ha.le, Real.rpow_neg hb.le, inv_div_inv, ← Real.div_rpow hb.le ha.le]

/-- Completing the square in the Kalman information form. The prior quadratic form plus the
Gaussian observation form differs from the posterior quadratic form by a constant. -/
private theorem kalman_information_quadratic {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat)) +
        inner ℝ (y - H.toEuclideanLin x)
          ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) =
      inner ℝ (x - (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
          ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
        ((S⁻¹ + Hᵀ * Γ⁻¹ * H).toEuclideanLin
          (x - (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))) +
        (inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
          inner ℝ ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
            ((S⁻¹ + Hᵀ * Γ⁻¹ * H).toEuclideanLin
              ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
                ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)))) := by
  let P := S⁻¹ + Hᵀ * Γ⁻¹ * H
  have hP : P.PosDef := posDef_inv_add_observation hS hΓ H
  let v := (S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y
  let mnew := P⁻¹.toEuclideanLin v
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hPm : P.toEuclideanLin mnew = v := by
    unfold mnew
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hPmap : P.toEuclideanLin =
      (S⁻¹).toEuclideanLin + (Hᵀ * Γ⁻¹ * H).toEuclideanLin := by
    unfold P
    rw [map_add]
  have hqS := inner_sub_toEuclideanLin_sub hS.inv.isHermitian x mhat
  have hqO := inner_sub_toEuclideanLin_sub hΓ.inv.isHermitian y (H.toEuclideanLin x)
  have hqP := inner_sub_toEuclideanLin_sub hP.isHermitian x mnew
  have hcross := inner_hermitian_toEuclideanLin_comp hΓ.inv.isHermitian H y x
  have hcong := inner_toEuclideanLin_congruence H Γ⁻¹ x
  have hxsplit : inner ℝ x v = inner ℝ x ((S⁻¹).toEuclideanLin mhat) +
      inner ℝ x ((Hᵀ * Γ⁻¹).toEuclideanLin y) := by
    unfold v
    rw [inner_add_right]
  have hPx : inner ℝ x (P.toEuclideanLin x) =
      inner ℝ x ((S⁻¹).toEuclideanLin x) +
        inner ℝ x ((Hᵀ * Γ⁻¹ * H).toEuclideanLin x) := by
    rw [hPmap, LinearMap.add_apply, inner_add_right]
  have hL : inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat)) +
      inner ℝ (y - H.toEuclideanLin x)
        ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) =
      inner ℝ x (P.toEuclideanLin x) - 2 * inner ℝ x v +
        inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) +
          inner ℝ y ((Γ⁻¹).toEuclideanLin y) := by
    rw [hqS, hqO, hcross, hcong, hPx, hxsplit]
    ring
  have hR : inner ℝ (x - mnew) (P.toEuclideanLin (x - mnew)) +
      (inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
        inner ℝ mnew (P.toEuclideanLin mnew)) =
      inner ℝ x (P.toEuclideanLin x) - 2 * inner ℝ x v +
        inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) +
          inner ℝ y ((Γ⁻¹).toEuclideanLin y) := by
    rw [hqP, hPm]
    ring
  exact hL.trans hR.symm

/-- Reweighting a nondegenerate Gaussian density by a Gaussian observation multiplies it by a
positive constant independent of the state and produces the information-form posterior density. -/
private theorem exists_kalman_density_factor {n p : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF mhat S x * ENNReal.ofReal (Real.exp
        (-gaussianObservationPotential Γ (y - H.toEuclideanLin x))) =
        ENNReal.ofReal K * multivariateGaussianPDF
          ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
            ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
          (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹ x := by
  let P := S⁻¹ + Hᵀ * Γ⁻¹ * H
  have hP : P.PosDef := posDef_inv_add_observation hS hΓ H
  let _ := hP.isUnit.invertible
  let mnew := P⁻¹.toEuclideanLin ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)
  have hCnew : P⁻¹.PosDef := hP.inv
  have hprec : (P⁻¹)⁻¹ = P := inv_inv_of_invertible P
  let c := inner ℝ mhat ((S⁻¹).toEuclideanLin mhat) + inner ℝ y ((Γ⁻¹).toEuclideanLin y) -
    inner ℝ mnew (P.toEuclideanLin mnew)
  let K := (P⁻¹.det / S.det) ^ ((1 : ℝ) / 2) * Real.exp (-c / 2)
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (Real.rpow_pos_of_pos (div_pos hCnew.det_pos hS.det_pos) _) (Real.exp_pos _)
  refine ⟨K, hK, fun x ↦ ?_⟩
  have hquad := kalman_information_quadratic hS hΓ H mhat y x
  have hprior := congrFun (multivariateGaussianPDFReal_def mhat S) x
  have hpost := congrFun (multivariateGaussianPDFReal_def mnew P⁻¹) x
  rw [hprec] at hpost
  have hΦ : gaussianObservationPotential Γ (y - H.toEuclideanLin x) =
      inner ℝ (y - H.toEuclideanLin x)
        ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x)) / 2 :=
    gaussianObservationPotential_def Γ (y - H.toEuclideanLin x)
  let pref := (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2)
  let aS := S.det ^ (-(1 : ℝ) / 2)
  let aC := P⁻¹.det ^ (-(1 : ℝ) / 2)
  let qS := inner ℝ (x - mhat) ((S⁻¹).toEuclideanLin (x - mhat))
  let qO := inner ℝ (y - H.toEuclideanLin x)
    ((Γ⁻¹).toEuclideanLin (y - H.toEuclideanLin x))
  let qP := inner ℝ (x - mnew) (P.toEuclideanLin (x - mnew))
  have hsum : qS + qO = qP + c := hquad
  have hexp : Real.exp (-qS / 2) * Real.exp (-(qO / 2)) =
      Real.exp (-qP / 2) * Real.exp (-c / 2) := by
    have hneg : -(qO / 2) = -qO / 2 := by ring
    rw [hneg, ← Real.exp_add, ← Real.exp_add]
    have harg : -qS / 2 + -qO / 2 = -qP / 2 + -c / 2 := by
      calc
        -qS / 2 + -qO / 2 = -(qS + qO) / 2 := by ring
        _ = -(qP + c) / 2 := by rw [hsum]
        _ = -qP / 2 + -c / 2 := by ring
    rw [harg]
  have hratio : aS / aC = (P⁻¹.det / S.det) ^ ((1 : ℝ) / 2) := by
    dsimp only [aS, aC]
    exact rpow_neg_half_div_rpow_neg_half hS.det_pos hCnew.det_pos
  have hreal : multivariateGaussianPDFReal mhat S x *
      Real.exp (-gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      K * multivariateGaussianPDFReal mnew P⁻¹ x := by
    rw [hprior, hpost, hΦ]
    dsimp only [pref, aS, aC, qS, qO, qP, K]
    have haCne : aC ≠ 0 := (Real.rpow_pos_of_pos hCnew.det_pos _).ne'
    calc
      pref * aS * Real.exp (-qS / 2) * Real.exp (-(qO / 2)) =
          pref * aS * (Real.exp (-qS / 2) * Real.exp (-(qO / 2))) := by ring
      _ = pref * aS * (Real.exp (-qP / 2) * Real.exp (-c / 2)) := by rw [hexp]
      _ = (pref * aC * Real.exp (-qP / 2)) * ((aS / aC) * Real.exp (-c / 2)) := by
        field_simp [haCne]
      _ = _ := by rw [hratio]; ring
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _), hreal,
    ENNReal.ofReal_mul (le_of_lt hK)]

/-- The normalized reweighting of a nondegenerate Gaussian by a Gaussian observation potential
is the information-form Gaussian posterior. -/
private theorem posteriorMeasure_multivariateGaussian_eq {n p : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (H : Matrix (Fin p) (Fin n) ℝ) (mhat : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    posteriorMeasure (multivariateGaussian mhat S)
        (fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      multivariateGaussian
        ((S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹.toEuclideanLin
          ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y))
        (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹ := by
  obtain ⟨K, hK, hpoint⟩ := exists_kalman_density_factor hS hΓ H mhat y
  let Cnew := (S⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹
  let mnew := Cnew.toEuclideanLin
    ((S⁻¹).toEuclideanLin mhat + (Hᵀ * Γ⁻¹).toEuclideanLin y)
  let Φ := fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)
  have hpdf : Measurable (multivariateGaussianPDF mhat S) := measurable_multivariateGaussianPDF _ _
  have hpdfC : Measurable (multivariateGaussianPDF mnew Cnew) :=
    measurable_multivariateGaussianPDF _ _
  have hg : Measurable (gibbsLikelihood Φ) := by
    have hΦ : Measurable Φ := by
      simp only [Φ, gaussianObservationPotential_def]
      fun_prop
    have hform : gibbsLikelihood Φ = fun x ↦ ENNReal.ofReal (Real.exp (-Φ x)) :=
      funext (gibbsLikelihood_def Φ)
    rw [hform]
    simpa only [Pi.neg_apply] using hΦ.neg.exp.ennreal_ofReal
  have hμ : multivariateGaussian mhat S =
      volume.withDensity (multivariateGaussianPDF mhat S) :=
    multivariateGaussian_eq_withDensity hS mhat
  have hfun : multivariateGaussianPDF mhat S * gibbsLikelihood Φ =
      ENNReal.ofReal K • multivariateGaussianPDF mnew Cnew := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gibbsLikelihood_def]
    exact hpoint x
  have hwith : (multivariateGaussian mhat S).withDensity (gibbsLikelihood Φ) =
      ENNReal.ofReal K • multivariateGaussian mnew Cnew := by
    rw [hμ, ← withDensity_mul _ hpdf hg, hfun, withDensity_smul _ hpdfC,
      ← multivariateGaussian_eq_withDensity (posDef_inv_add_observation hS hΓ H).inv mnew]
  have hZ : ∫⁻ x, gibbsLikelihood Φ x ∂multivariateGaussian mhat S = ENNReal.ofReal K := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwith, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
  rw [posteriorMeasure_def, hZ, hwith, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top, one_smul]

/-- **Gap 22.15.** One prediction and observation step of the Kalman recursion,
including the posterior mean and covariance in information form. The prior covariance
may be singular: the process noise covariance `Q` makes the predicted covariance definite. -/
theorem kalman_posterior_eq_gaussian {n p : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin p) (Fin n) ℝ)
    (C Q : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (hC : C.PosSemidef) (hQ : Q.PosDef) (hΓ : Γ.PosDef)
    (m : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    let pred := (multivariateGaussian m C).prod (multivariateGaussian 0 Q)
    let μ := pred.map (fun p ↦ M.toEuclideanLin p.1 + p.2)
    let Ĉ := M * C * Mᵀ + Q
    let Cnew := (Ĉ⁻¹ + Hᵀ * Γ⁻¹ * H)⁻¹
    let mnew := Cnew.toEuclideanLin
      ((Ĉ⁻¹).toEuclideanLin (M.toEuclideanLin m) + (Hᵀ * Γ⁻¹).toEuclideanLin y)
    μ = multivariateGaussian (M.toEuclideanLin m) Ĉ ∧
    Cnew.PosDef ∧
    posteriorMeasure μ (fun x ↦ gaussianObservationPotential Γ (y - H.toEuclideanLin x)) =
      multivariateGaussian mnew Cnew := by
  intro pred μ Ĉ Cnew mnew
  have hμ : μ = multivariateGaussian (M.toEuclideanLin m) Ĉ := by
    simpa [pred, μ, Ĉ] using map_prod_add_eq_multivariateGaussian M hC hQ.posSemidef m
  have hĈ : Ĉ.PosDef := by
    simpa [Ĉ] using posDef_mul_transpose_add hC hQ
  refine ⟨hμ, ?_, ?_⟩
  · simpa [Cnew, Ĉ] using (posDef_inv_add_observation hĈ hΓ H).inv
  · rw [hμ]
    simpa [Ĉ, Cnew, mnew] using
      posteriorMeasure_multivariateGaussian_eq hĈ hΓ H (M.toEuclideanLin m) y

end NASC
