/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.EigenvalueMethods.DecompositionsAndIteration
public import NASC.EigenvalueMethods.QRIteration
public import NASC.EigenvalueMethods.Arnoldi
public import NASC.EigenvalueMethods.MatrixPolynomials
public import NASC.EigenvalueMethods.Hessenberg

/-!
# Eigenvalue and singular value computations

Schur and singular value factorizations, power and Rayleigh quotient iterations, the QR
algorithm, Hessenberg reduction and shifted QR steps, backward error of unitary reductions,
Arnoldi and Lanczos (Kaniel–Paige–Saad), Golub–Kahan bidiagonalization, Keldysh's theorem and
block companion linearizations of matrix polynomials. The singular value factorization uses
TauCeti’s rectangular operator decomposition. Shifted QR uses TauCeti’s diagonal formula
for the inverse of an upper triangular matrix. The Arnoldi frame uses Mathlib's
normalized Gram–Schmidt construction. Gap numbers refer to section 4 of `GAPS.md`.

## Notation

* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`.
* `hA.eigenvalues₀` lists the eigenvalues of a Hermitian matrix in decreasing order, from zero.

## Main definitions

* `powerStep`, `IsQRIteration`, `accumulatedQ`, `accumulatedR`, `IsUnreducedHessenberg`,
  `krylovSubmodule`, `blockCompanionPencil`.

## Main results

* `exists_schur_of_roots`, `exists_unitary_conjTranspose_mul_eq_singularValueDiagonal`.
* `exists_phase_norm_powerStep_iterate_sub_le` (power method),
  `exists_norm_rayleighQuotientStep_sub_le_cube` (Rayleigh quotient iteration).
* `IsQRIteration.eq_conjTranspose_mul_mul`, `IsQRIteration.pow_eq_mul_accumulatedR`,
  `IsQRIteration.exists_tendsto_conjTranspose_mul`: the QR algorithm.
* `exists_unitary_conjTranspose_mul_upperHessenberg` in
  `NASC.EigenvalueMethods.Hessenberg`, `IsUnreducedHessenberg.shifted_qr_step`.
* `norm_conjTranspose_mul_sub_le_of_reductions`, `exists_arnoldiFrame`, `kaniel_paige_saad`,
  `exists_unitary_conjTranspose_mul_bidiagonal` in `NASC.EigenvalueMethods.Hessenberg`.
* `exists_analyticOnNhd_sub_inv_pole_of_simple_eigenvalue` (Keldysh),
  `det_blockCompanionPencil`, `blockCompanionPencil_mulVec_eq_zero_iff`.
-/
