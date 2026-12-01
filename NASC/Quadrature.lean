/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Quadrature.Errors
public import NASC.Quadrature.OrthogonalPolynomials

/-!
# Quadrature errors

Gaussian and Peano remainder formulas, the composite trapezoidal expansion, and the analytic
trapezoidal rule. See section 12 of the gap catalogue. The Gaussian remainder uses TauCeti’s
Hermite interpolation and the generalized Rolle theorem in `NASC.Support.Analysis`. The Peano
kernel formula combines Mathlib's integral Taylor remainder with Fubini's theorem.
The composite expansion uses TauCeti's Euler–Maclaurin formula and Mathlib's Bernoulli Fourier
series and weighted integral mean value theorem. The analytic trapezoidal bound combines
Fourier aliasing and the strip Fourier coefficient estimate with TauCeti's exponential lattice sum.

## Main results

* `NASC.exists_gauss_remainder`: derivative remainder for Gaussian quadrature.
* `NASC.quadrature_error_eq_peanoKernel`: the Peano kernel error representation.
* `NASC.exists_compositeTrapezoid_eulerMaclaurin`: composite trapezoidal expansion.
* `NASC.norm_trapezoid_sub_integral_le_of_analyticOnStrip`: analytic trapezoidal error.
-/
