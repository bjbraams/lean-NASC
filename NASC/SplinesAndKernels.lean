/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.SplinesAndKernels.BSplines
public import NASC.SplinesAndKernels.CubicSplines
public import NASC.SplinesAndKernels.PositiveDefiniteKernels

/-!
# Splines and positive definite kernels

B-spline recursion and collocation, cubic spline estimates, and radial kernel positivity
and interpolation in the native Hilbert space. See gaps 11.2–11.13.
The kernel interpolation error proof uses Mathlib's self-adjointness identity for
orthogonal projection. Strict Fourier Gram positivity uses Mathlib’s finite union theorem
for proper subspaces and Vandermonde nonsingularity. The natural spline curvature
identity uses Mathlib's interval integration by parts and summation over adjacent intervals.

## Main definitions

* `NASC.bSpline`: the normalized B-spline `B_{m,i}` of order `m + 1` (Cox–de Boor recursion).
* `NASC.IsCubicSpline`: a `C²` function that is cubic on every mesh interval.
* `NASC.radialIntegral`: the Wendland integration operator `p ↦ ∫_r^1 t p(t) dt`.
* `NASC.ConditionallyPosSemidefRadial`: conditional positive semidefiniteness of order `m`.

## Main results

* `NASC.bSpline_nonneg`, `NASC.bSpline_eq_zero_of_notMem`, `NASC.sum_bSpline_eq_one`.
* `NASC.det_bSpline_collocation_ne_zero_iff` (Schoenberg–Whitney).
* `NASC.cubicSpline_curvature_identity`, `NASC.completeSpline_derivative_error_le`.
* `NASC.fourier_gram_pos_of_spectral_support`, `NASC.wendland_gram_pos`,
  `NASC.conditionallyPosSemidefRadial_iff_derivative_nonneg` (Micchelli).
* `NASC.abs_kernelInterpolation_error_le`: the power-function error bound.
-/
