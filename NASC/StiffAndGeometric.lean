/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.StiffAndGeometric.Stability
public import NASC.StiffAndGeometric.StiffEquations
public import NASC.StiffAndGeometric.GeometricIntegration

/-!
# Stiff problems and geometric integration

Runge--Kutta and multistep stability, regular differential-algebraic pencils, exponential
Euler, quadratic invariants, modified equations and splitting. See section 15. The
B-stability proof uses Mathlib's square root of a positive semidefinite matrix. The
Weierstrass decomposition uses Mathlib's Fitting decomposition. The Strang expansion uses
Mathlib's Taylor remainder for analytic functions and the divisibility of polynomials with
vanishing low-order coefficients.

## Main definitions

* `NASC.RungeKuttaTableau.stabilityFunction`: `R(z) = 1 + z bᵀ (I - zA)⁻¹ 𝟙`.
* `NASC.expPadeNumerator`: the numerator of the `(k, j)` Padé approximant to `exp`.
* `NASC.IsAStable`: A-stability of a rational function `P / Q`.
* `NASC.IsMultistepAStable`: A-stability of a linear multistep method.

## Main results

* `NASC.RungeKuttaTableau.stabilityFunction_eq_detRatio`: `R(z) = det(I - zA + z𝟙bᵀ) /
  det(I - zA)`.
* `NASC.expPade_isAStable_iff` (Ehle), `NASC.multistep_order_le_two_of_isMultistepAStable`
  (second Dahlquist barrier).
* `NASC.RungeKuttaTableau.norm_update_sub_le_of_algebraicStability` (B-stability),
  `NASC.RungeKuttaTableau.quadratic_update_eq`.
* `NASC.exists_weierstrassDecomposition`, `NASC.exponentialEuler_error_le`.
* `NASC.modifiedField_firstCorrection_eq`, `NASC.energy_error_le_of_modifiedEnergy`,
  `NASC.strang_exp_sub_corrected_exp_isBigO`.
-/
