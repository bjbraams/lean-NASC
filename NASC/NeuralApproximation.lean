/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.NeuralApproximation.ReLU

/-!
# Univariate approximation by deep ReLU networks

The fixed-width quantitative Lipschitz approximation theorem, using TauCeti's affine
multilayer perceptron evaluator and an identity output activation.

## Main definitions

* `NASC.reluScalarSpec`: scalar input and output, `L` hidden ReLU layers of width `W`.
* `NASC.reluScalarEval`: the real-valued output of such a network.

## Main results

* `NASC.exists_reluScalarEval_error_le`: width `11` and depth `16 n + 2` approximate the unit
  ball of `Lip 1` on `[0, 1]` uniformly to within `6 / n²` (DeVore–Hanin–Petrova).
-/
