/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.MatrixFunctions.FunctionalCalculusAndEquations

/-!
# Matrix functions and matrix equations

Hermite interpolation on Jordan blocks, contour and power-series calculus, and Sylvester
and Lyapunov equations. See gaps 6.1–6.7.
The Jordan block proofs use Mathlib's polynomial Taylor and Hasse derivative identities.
The Hermite interpolant uses TauCeti's ordinary-derivative jet bijection. The Sylvester
spectrum proof uses Mathlib's eigenvalue existence theorem over algebraically closed fields.
For the integral solutions, TauCeti supplies exponential decay from a stable annihilating
polynomial and Mathlib supplies the fundamental theorem of calculus on the half-line.

## Main definitions

* `NASC.jordanBlock n z`: the `n × n` Jordan block with eigenvalue `z`.
* `NASC.matrixFunctionOnCircle f c r A`: the Cauchy integral of `f` against the resolvent of
  `A` over the circle of center `c` and radius `r`.
* `NASC.sylvesterLinearMap A B`: the operator `X ↦ A * X - X * B`.

## Main results

* `NASC.aeval_jordanBlock_apply_hasseDeriv`, `NASC.aeval_jordanBlock_apply`: polynomials of a
  Jordan block are upper triangular Toeplitz matrices of (Hasse) derivatives.
* `NASC.pow_jordanBlock_apply`: the binomial formula for the powers of a Jordan block.
* `NASC.existsUnique_polynomial_iteratedDerivative`: Hermite interpolation.
* `NASC.summable_smul_pow_jordanBlock_iff`, `NASC.matrixFunctionOnCircle_jordanBlock_apply`:
  power-series and contour calculus on a Jordan block.
* `NASC.exists_hasFDerivAt_matrixFunctionOnCircle_fromBlocks`: the Fréchet derivative as an
  off-diagonal block.
* `NASC.spectrum_sylvesterLinearMap`, `NASC.sylvester_integral_spec`,
  `NASC.lyapunov_integral_spec`: Sylvester and Lyapunov equations.
-/
