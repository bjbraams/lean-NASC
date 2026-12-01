/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Approximation.Polynomial
public import NASC.Approximation.Chebyshev
public import NASC.Approximation.RationalAndPade

/-!
# Polynomial and rational approximation

Haar spaces, alternation, interpolation estimates, Faber's divergence theorem, Jackson's
bound, Bernstein ellipses and Chebyshev coefficients, Chebyshev barycentric interpolation,
best rational approximation, and Padé approximation (de Montessus and Stieltjes series). See
section 10 of the gap catalogue.

The Chebyshev coefficient estimate pulls the Bernstein ellipse back to a strip and applies
TauCeti's strip decay theorem through the NASC Fourier bound.

## Main definitions

* `NASC.IsHaarSpace V n`: interpolation of arbitrary data at `n` distinct points by a unique
  element of `V`.
* `NASC.intervalError a b f`: the supremum of `|f|` over `[a, b]`.
* `NASC.bernsteinEllipse ρ`, `NASC.chebyshevNodes n`, `NASC.IsRationalPairOn`,
  `NASC.IsPadePair`.

## Main results

* `NASC.isHaarSpace_iff_forall_eq_zero`: unisolvence is equivalent to the zero-count property.
* `NASC.forall_intervalError_le_iff_exists_alternation`: Chebyshev's alternation theorem.
* `NASC.exists_lagrange_remainder`: the Lagrange interpolation remainder.
* `NASC.exists_not_tendsto_uniform_lagrange`: Faber's theorem.
* `NASC.exists_polynomial_uniform_error_le_jackson`: Jackson's theorem.
* `NASC.exists_analyticOnNhd_of_geometric_polyApprox`,
  `NASC.norm_chebyshevCoeff_le_of_analyticOnEllipse`: Bernstein's theorem in both directions.
* `NASC.eval_lagrange_chebyshevNodes_eq_barycentric`: the Chebyshev barycentric formula.
* `NASC.exists_best_rational_uniform`: existence and uniqueness of best rational approximation.
* `NASC.exists_padePair_and_eq_cross`, `NASC.exists_pade_row_tendstoUniformlyOn`,
  `NASC.exists_padePair_of_stieltjes`: Padé pairs, de Montessus, Stieltjes series.

The Haar-space proof uses Mathlib's finite-dimensional injectivity-surjectivity
criterion for evaluation. The interpolation remainder uses Mathlib's nodal
polynomial and the generalized Rolle theorem `NASC.exists_iteratedDeriv_eq_zero_of_strictMono`.
The Stieltjes Padé denominator is obtained by reversing a monic polynomial orthogonal
for the measure with density `x ^ (m + 1 - n)`, using `NASC.existsUnique_monicOrthogonal`.
The barycentric formula uses Mathlib's Lagrange weights and derivative identities
for the Chebyshev polynomials.
-/
