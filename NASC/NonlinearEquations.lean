/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.NonlinearEquations.Newton
public import NASC.NonlinearEquations.GaussNewtonAndContinuation
public import NASC.NonlinearEquations.AutomaticDifferentiation
public import NASC.NonlinearEquations.Scalar

/-!
# Nonlinear equations and algorithmic differentiation

Bisection, secant and Newton convergence (local quadratic convergence, Newton--Kantorovich,
damped and inexact Newton), Gauss--Newton, tangent predictors, and forward and reverse mode
algorithmic differentiation of register programs. See section 8 of the gap catalogue.
The local error estimates use Mathlib's integrated derivative bound and Neumann-series
invertibility criterion. Damped Newton convergence uses Mathlib's continuity of inversion
at units in a normed ring and the squared-norm derivative in a real inner product space.

## Main definitions

* `NASC.bisect`, `NASC.secantStep`, `NASC.newtonStep`: one step of each method.
* `NASC.ScalarInstruction 𝕜 ι`: one instruction of a register program, with its value
  `ScalarInstruction.eval` and tangent rule `ScalarInstruction.tangent`.
* `NASC.ScalarInstruction.evalProgram`, `forwardProgram`, `reverseProgram`: the run of a
  program, its forward (tangent) sweep and its reverse (adjoint) sweep.

## Main results

* `NASC.exists_bisection_root`: nested bisection intervals and the midpoint error.
* `NASC.secant_error_le_rpow`: the golden-ratio order of the secant method.
* `NASC.newtonStep_iterate_quadratic`: local quadratic convergence of Newton's method.
* `NASC.exists_newtonKantorovich_root`: the Newton--Kantorovich theorem.
* `NASC.eq_zero_of_mapClusterPt_dampedNewton`, `NASC.exists_inexactNewton_linear_bound`:
  damped and inexact Newton methods.
* `NASC.norm_gaussNewtonStep_sub_le`: the local Gauss--Newton error.
* `NASC.norm_sub_tangentPredictor_le`: the tangent predictor error.
* `NASC.ScalarInstruction.fderiv_evalProgram_apply`,
  `NASC.ScalarInstruction.sum_reverseProgram_mul_eq_sum_mul_fderiv`: forward and reverse mode.
* `NASC.ScalarInstruction.sum_reverseWork_le`: the reverse-mode cost bound in the unit-cost
  model.
-/
