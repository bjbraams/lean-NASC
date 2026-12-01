/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.IterativeMethods.Stationary
public import NASC.IterativeMethods.SteinRosenberg
public import NASC.IterativeMethods.Chebyshev
public import NASC.IterativeMethods.EnergyNorm
public import NASC.IterativeMethods.Krylov
public import NASC.IterativeMethods.SOR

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
