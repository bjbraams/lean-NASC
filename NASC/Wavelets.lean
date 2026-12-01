/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Wavelets.ApproximationSpaces

/-!
# Wavelets and approximation spaces

Refinement filters, Daubechies wavelets, and the Jackson--Bernstein characterization of an
approximation space. See gaps 11.15–11.18.

## Main definitions

* `NASC.scaleTranslate`: `φ ↦ φ (2 x - j)`, dilation by two and shift (not normalized).

## Main results

* `NASC.exists_finite_refinementMask`: the finite refinement mask of an orthonormal compactly
  supported scaling function and the even-shift identities `∑ h_l h_{l+2k} = 2 δ_k`.
* `NASC.exists_daubechies_vanishingMoments`: the Daubechies scaling function and wavelet.
* `NASC.bddAbove_approximation_iff_bddAbove_KFunctional`: the Jackson–Bernstein
  characterization of the approximation space `A^α_∞` by the `K`-functional.

The characterization uses near-best approximants on dyadic scales and applies
the Bernstein inequality to their successive differences.
-/
