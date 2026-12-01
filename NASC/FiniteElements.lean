/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.FiniteElements.SobolevAndPolynomialSpaces
public import NASC.FiniteElements.QuasiInterpolator

/-!
# Sobolev estimates and finite element spaces

Fractional boundary traces, convex-domain regularity, polynomial approximation, and
interpolation and divergence properties of finite elements. The Sobolev spaces, weak
Dirichlet problem and bounded boundary trace use TauCeti's corresponding APIs
(`TauCeti.W1p`, `TauCeti.Wkp`, `TauCeti.PDE.IsWeakSolutionDirichlet` and
`TauCeti.W1p.frontierTrace`).

## Notation

Domains with a Lipschitz boundary live in `WithLp 2 (ℝ × E)`, the Euclidean product of a
vertical axis and a finite-dimensional inner-product space `E`, as in TauCeti's trace theory.

The polynomial exactness proof uses TauCeti's polynomial Poincaré lemma and homogeneous
component identities. The scaled interpolation estimate uses Mathlib’s Lagrange
unisolvence and affine derivative chain rule.

## Main definitions

* `NASC.frontierMeasure`: surface measure on the frontier of such a domain.
* `NASC.fractionalBoundaryEnergy`: the squared Slobodeckij seminorm of order one-half.

## Main results

* `NASC.range_frontierTrace_eq_setOf_fractionalBoundaryEnergy_lt_top` and
  `NASC.exists_frontierTrace_fractionalBound`: the trace space is `H^{1/2}` of the boundary.
* `NASC.exists_Wkp_two_of_convex_weakDirichlet`: `H²` regularity on convex domains.
* `NASC.exists_poly_sobolev_error_le_of_convex`: the Bramble--Hilbert lemma.
* `NASC.exists_scaled_lagrange_derivative_bound`: scaled Lagrange interpolation estimates.
* `NASC.FiniteElements.QuasiInterpolator`: a stable quasi-interpolant.
* `NASC.exists_raviartThomas_div_eq`: the divergence of the Raviart--Thomas space.
* `NASC.exists_divergence_test_of_meanZero`: the continuous Stokes inf-sup condition.
* `NASC.exists_gradient_of_curlFree_edgePolynomial`: exactness of the edge element sequence.
-/
