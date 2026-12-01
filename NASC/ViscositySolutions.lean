/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.ViscositySolutions.MonotoneSchemes

/-!
# Viscosity solutions and monotone schemes

Viscosity sub- and supersolutions of a second-order equation `F(x, u, Du, D²u) = 0` on a set
`K`, tested with smooth (`C^∞`) functions, and the Barles–Souganidis convergence theorem for
monotone, stable and consistent approximation schemes. See section 16 of `GAPS.md`.

## Notation

* `F x r p X`: the operator at the point `x`, value `r`, gradient `p` and Hessian `X`.
* `S h x r v`: a scheme with mesh parameter `h`, evaluated at `x` with the value `r` at `x`
  and the grid function `v` elsewhere.

## Main definitions

* `NASC.IsDegenerateElliptic F`: `F` is nonincreasing in the Hessian.
* `NASC.IsViscositySubsolution K F u`, `NASC.IsViscositySupersolution K F u`.

## Main results

* `NASC.exists_uniformLimit_of_monotoneScheme` (Barles–Souganidis): under comparison, a
  monotone, stable and consistent scheme converges uniformly on `K` to a continuous viscosity
  solution.
-/
