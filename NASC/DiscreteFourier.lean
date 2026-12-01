/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.DiscreteFourier.SamplingAndTransforms

/-!
# Discrete Fourier analysis and sampling

Fourier matrices, circulants, radix-two recursion, aliasing, trigonometric interpolation,
Shannon sampling and Prony reconstruction. The cyclic formulas use Mathlib's
unnormalized ZMod Fourier transform `ZMod.dft` and its standard additive character, circulants
are Mathlib's `Matrix.circulant`, periodic Fourier coefficients are Mathlib's `fourierCoeffOn`
on `[0, 2π]`, and the bandlimit condition uses Mathlib's Fourier transform `𝓕` (with the
`2π` in the exponent). Analytic strip decay uses TauCeti's shifted contour bound and Mathlib's
analytic identity theorem. Prony reconstruction uses Mathlib's Vandermonde nonsingularity criterion.

The sampling proof uses Mathlib's Fourier inversion, Fourier Hilbert basis, and Parseval
identity for Fourier coefficients on an interval.

## Main definitions

* `NASC.fourierMatrix`: the cyclic Fourier matrix `(ζ^{-ij})` on `ZMod n`.
* `NASC.cyclicConvolution`: cyclic convolution on `ZMod n`.
* `NASC.fourierRoot`: the root of unity `exp(-2πi/n)`.
* `NASC.radixTwoTransform`: the radix-two even/odd recursion.

## Main results

* `NASC.fourierMatrix_gram_mulVec`: `Fᴴ F = n I` and `F x = dft x`.
* `NASC.dft_cyclicConvolution_and_mul`: the convolution theorem in both directions.
* `NASC.fourierMatrix_mul_circulant`: the Fourier matrix diagonalizes circulants.
* `NASC.fourierRoot_pow`: the bridge from `fourierRoot` to `ZMod.stdAddChar`.
* `NASC.radixTwoTransform_eq_sum`: the radix-two recursion computes the DFT.
* `NASC.fourierCoeffOn_aliasing`: aliasing of sampled Fourier coefficients.
* `NASC.norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip`: analytic strip decay.
* `NASC.existsUnique_trigonometric_interpolant`: trigonometric interpolation.
* `NASC.tsum_sinc_smul_samples_eq`: Shannon's sampling theorem.
* `NASC.existsUnique_prony_annihilator`, `NASC.exists_perm_of_expSum_samples_eq`: Prony's method.
-/
