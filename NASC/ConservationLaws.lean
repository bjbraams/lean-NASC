/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.ConservationLaws.Basic
public import NASC.ConservationLaws.Rarefaction

/-!
# Conservation laws and finite volume methods

Weak and entropy formulations, scalar Riemann solvers, consistency and monotonicity of
finite volume schemes, and small-variation solutions of hyperbolic systems.
The moving-jump calculation uses Mathlib's translation invariance of Lebesgue
measure, Fubini theorem, and improper fundamental theorem of calculus.

## Main definitions

* `NASC.IsConservationTest`: a `C¹` compactly supported test function of `(t, x)`.
* `NASC.IsWeakConservationLaw`: a locally integrable weak solution of `u_t + f(u)_x = 0`,
  `u(0) = u₀`.
* `NASC.IsScalarEntropySolution`: the Kružkov entropy solution of a scalar law.
* `NASC.conservativeUpdate`, `NASC.finiteVolumeReconstruction`: three-point conservative
  schemes and their piecewise constant reconstruction.
* `NASC.IsHyperbolicOn`: strict hyperbolicity with genuinely nonlinear or linearly degenerate
  characteristic fields.

## Main results

* `NASC.isWeakConservationLaw_singleJump_iff` (Rankine–Hugoniot),
  `NASC.exists_scalarEntropySolution_and_contraction` (Kružkov),
  `NASC.ConservationLaws.Rarefaction`, `NASC.isScalarEntropySolution_riemann_shock`.
* `NASC.isWeakConservationLaw_of_finiteVolume_limit` (Lax–Wendroff),
  `NASC.monotoneUpdate_entropy_inequality`, `NASC.exists_int_eq_of_positive_stencil_secondMoment`,
  `NASC.upwind_L1_error_le_sqrt_mesh`, `NASC.tadmor_cell_entropy_le`.
* `NASC.exists_selfSimilar_riemann_solution` (Lax),
  `NASC.exists_smallVariation_conservation_semigroup`.
-/
