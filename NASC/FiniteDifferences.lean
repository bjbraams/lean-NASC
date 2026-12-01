/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.FiniteDifferences.Stability

/-!
# Finite difference methods

Discrete Laplacians and maximum principles, power stability, CFL and theta-method bounds,
and positivity-preserving stepping. Viscosity solutions and the Barles–Souganidis theorem for
monotone schemes are in `NASC.ViscositySolutions`.
The Lax equivalence proof uses Mathlib's Banach–Steinhaus theorem, and the CFL proof uses
Mathlib's smooth bump functions. The periodic stability proof uses the discrete Fourier
equivalence `ZMod.dft` and the Euclidean operator norm of diagonal matrices
`Matrix.l2_opNorm_diagonal` from Mathlib. The heat stepping proof uses Mathlib's
Hermitian spectral theorem and identifies its spectrum using the discrete sine modes.

## Main definitions

* `NASC.tridiagonalToeplitz`: the symmetric tridiagonal Toeplitz matrix `tridiag(b, a, b)`.
* `NASC.fivePointLaplacian`, `NASC.GridBoundaryNonpos`: the five-point Laplacian on a square
  grid and nonpositive boundary data.
* `NASC.kreissConstant`: the Kreiss resolvent constant, valued in `ℝ≥0∞`.

## Main results

* `NASC.tridiagonalToeplitz_mulVec_sine`: discrete sine eigenvectors.
* `NASC.fivePoint_nonpos_of_boundary_nonpos`: the discrete maximum principle.
* `NASC.fivePointLaplacian_sub_barrier`, `NASC.fivePoint_error_le_of_defect`: the barrier
  identity and the `h² M / 96` error bound.
* `NASC.stable_iff_convergent_of_consistent` (Lax equivalence), `NASC.vonNeumann_power_bounded_iff`,
  `NASC.cfl_of_threePoint_convergence`, `NASC.norm_heatThetaMatrix_pow_le_one`,
  `NASC.kreissConstant_le_iSup_pow_and_le` (Kreiss matrix theorem), `NASC.shuOsher_nonneg`.
-/
