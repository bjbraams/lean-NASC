/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.InitialValueProblems.OneStep
public import NASC.InitialValueProblems.Multistep
public import NASC.InitialValueProblems.Order

/-!
# One-step methods for initial value problems

Euler polygons, variable-step convergence, Runge--Kutta stages and rooted trees, and collocation.
See section 14 of the gap catalogue. The Euler polygon limit uses Mathlib's Picard–Lindelöf
construction and mean-value estimate for Banach-valued curves. The multistep methods are
re-exported from `NASC.InitialValueProblems.Multistep`.

## Main definitions

* `NASC.RungeKuttaTableau`: the coefficients `(A, b, c)` of an `s`-stage method, with
  `RungeKuttaTableau.IsStageSolution` (the stage equations) and `RungeKuttaTableau.update`.
* `NASC.RungeKuttaTree`: rooted trees with ordered children, with `order`, `density`,
  `orderedWeight`, the elementary weights `stageWeight`, `weight` and the elementary
  differential `differential`.
* `NASC.RungeKuttaTableau.HasAutonomousOrder` in `NASC.InitialValueProblems.Order`:
  classical order on smooth autonomous problems.

## Main results

* `NASC.exists_eulerPolygon_uniform_limit`, `NASC.oneStep_final_error_le`.
* `NASC.RungeKuttaTableau.existsUnique_stages`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_simplifying`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_collocation`.
* `NASC.RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight` (Butcher) and
  `NASC.RungeKuttaTableau.exists_update_bSeries` in `NASC.InitialValueProblems.Order`.
-/
