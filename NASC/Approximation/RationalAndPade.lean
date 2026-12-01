/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import NASC.DiscreteFourier
import NASC.Quadrature
import NASC.Support.Analysis
public import NASC.Approximation.Polynomial

/-!
# Rational and Padé approximation

Best uniform rational approximants, Padé pairs and convergence of Padé rows.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial MeasureTheory
open scoped Interval Topology

/-- On an interval a rational pair is admissible when it meets the degree bounds
and has no denominator zero. Uncancelled poles are therefore excluded. -/
def IsRationalPairOn (s : Set ℝ) (m n : ℕ) (p q : ℝ[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ ∀ x ∈ s, q.eval x ≠ 0

/-- The defining property of `IsRationalPairOn`. -/
theorem isRationalPairOn_iff {s : Set ℝ} {m n : ℕ} {p q : ℝ[X]} :
    IsRationalPairOn s m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ ∀ x ∈ s, q.eval x ≠ 0 := by
  unfold IsRationalPairOn
  exact Iff.rfl

/-- **Gap 10.13.** A best real rational approximant exists and its values are unique.
Polynomial representatives need not be unique. -/
theorem exists_best_rational_uniform {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (m n : ℕ) :
    ∃ p q : ℝ[X], IsRationalPairOn (Icc a b) m n p q ∧
      ∀ P Q : ℝ[X], IsRationalPairOn (Icc a b) m n P Q →
        let e := intervalError a b (fun x ↦ f x - p.eval x / q.eval x)
        let E := intervalError a b (fun x ↦ f x - P.eval x / Q.eval x)
        e ≤ E ∧ (E = e → ∀ x ∈ Icc a b, P.eval x / Q.eval x = p.eval x / q.eval x) := by
  sorry

/-- Degree and coefficient conditions for a formal Padé pair. Coefficients of the
product are written as finite convolution to include singular entries in the table. -/
def IsPadePair {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) (p q : K[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
    ∀ k ≤ m + n, p.coeff k = ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j)

/-- The defining property of `IsPadePair`. -/
theorem isPadePair_iff {K : Type*} [Field K] {c : ℕ → K} {m n : ℕ} {p q : K[X]} :
    IsPadePair c m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      ∀ k ≤ m + n, p.coeff k = ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j) := by
  unfold IsPadePair
  exact Iff.rfl

/-- A Padé pair specifies the truncation of the product with the formal series. -/
private theorem IsPadePair.trunc_eq {K : Type*} [Field K] {c : ℕ → K} {m n : ℕ}
    {p q : K[X]} (h : IsPadePair c m n p q) :
    PowerSeries.trunc (m + n + 1) ((q : PowerSeries K) * PowerSeries.mk c) = p := by
  ext k
  rw [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [h.2.2.2 k (by omega), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)).symm

/-- The homogeneous equations on the high coefficients of a Padé product
have a nonzero solution because there is one more denominator coefficient than equation. -/
private theorem exists_pade_denominator {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) :
    ∃ q : K[X], q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ k, m < k → k ≤ m + n →
      PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) = 0 := by
  let f : degreeLT K (n + 1) →ₗ[K] Fin n → K :=
    LinearMap.pi fun i ↦
      { toFun q := PowerSeries.coeff (m + 1 + i.val) ((q.val : PowerSeries K) * PowerSeries.mk c)
        map_add' q r := by simp [add_mul]
        map_smul' a q := by simp }
  have hker : LinearMap.ker f ≠ ⊥ := by
    rw [ne_eq, LinearMap.ker_eq_bot]
    intro hinj
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(Polynomial.degreeLTEquiv K (n + 1)).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hd
    omega
  obtain ⟨⟨q, hq⟩, hf, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hq' : q ≠ 0 := fun h ↦ hne (Subtype.ext h)
  refine ⟨q, ?_, hq', fun k hk hkn ↦ ?_⟩
  · rwa [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hq',
      Nat.lt_succ_iff] at hq
  · let i : Fin n := ⟨k - (m + 1), by omega⟩
    have hi : m + 1 + i.val = k := by dsimp only [i]; omega
    have hfi := congrFun (LinearMap.mem_ker.mp hf) i
    simpa only [f, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hi] using hfi

/-- Truncating a Padé denominator times the formal series gives a Padé numerator. -/
private theorem isPadePair_trunc {K : Type*} [Field K] (c : ℕ → K) {m n : ℕ}
    {q : K[X]} (hqdeg : q.natDegree ≤ n) (hq : q ≠ 0)
    (hhigh : ∀ k, m < k → k ≤ m + n →
      PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) = 0) :
    IsPadePair c m n (PowerSeries.trunc (m + 1) ((q : PowerSeries K) * PowerSeries.mk c)) q := by
  refine ⟨Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _), hqdeg, hq, fun k hk ↦ ?_⟩
  have hc : PowerSeries.coeff k ((q : PowerSeries K) * PowerSeries.mk c) =
      ∑ j ∈ Finset.range (k + 1), q.coeff j * c (k - j) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_trunc, ← hc]
  split_ifs with h
  · rfl
  · exact (hhigh k (by omega) hk).symm

/-- **Gap 10.14.** Formal Padé pairs exist, and their rational functions agree by
cross-multiplication. -/
theorem exists_padePair_and_eq_cross {K : Type*} [Field K] (c : ℕ → K) (m n : ℕ) :
    ∃ p q : K[X], IsPadePair c m n p q ∧
      ∀ P Q : K[X], IsPadePair c m n P Q → p * Q = P * q := by
  obtain ⟨q, hqdeg, hq, hhigh⟩ := exists_pade_denominator c m n
  let S := PowerSeries.mk c
  let T := PowerSeries.trunc (m + n + 1) (R := K)
  let p := PowerSeries.trunc (m + 1) ((q : PowerSeries K) * S)
  have hp : IsPadePair c m n p q := isPadePair_trunc c hqdeg hq hhigh
  refine ⟨p, q, hp, fun P Q hP ↦ ?_⟩
  have hL : T (↑(p * Q) : PowerSeries K) = p * Q :=
    PowerSeries.trunc_coe_eq_self
      ((natDegree_mul_le.trans (add_le_add hp.1 hP.2.1)).trans_lt (Nat.lt_succ_self _))
  have hR : T (↑(P * q) : PowerSeries K) = P * q :=
    PowerSeries.trunc_coe_eq_self
      ((natDegree_mul_le.trans (add_le_add hP.1 hp.2.1)).trans_lt (Nat.lt_succ_self _))
  calc
    p * Q = T ((p : PowerSeries K) * (Q : PowerSeries K)) := by
      simpa only [Polynomial.coe_mul] using hL.symm
    _ = T (((q : PowerSeries K) * S) * (Q : PowerSeries K)) := by
      rw [← hp.trunc_eq]
      exact PowerSeries.trunc_trunc_mul _ _
    _ = T (((Q : PowerSeries K) * S) * (q : PowerSeries K)) := by
      rw [mul_right_comm (q : PowerSeries K), mul_comm (q : PowerSeries K) (Q : PowerSeries K),
        mul_right_comm (Q : PowerSeries K)]
    _ = T ((P : PowerSeries K) * (q : PowerSeries K)) := by
      rw [← hP.trunc_eq]
      exact (PowerSeries.trunc_trunc_mul _ _).symm
    _ = P * q := by simpa only [Polynomial.coe_mul] using hR

/-- **Gap 10.15.** De Montessus convergence of the fixed-denominator-degree row.
The polynomial of actual poles is given explicitly and has no cancellation. -/
theorem exists_pade_row_tendstoUniformlyOn {f H : ℂ → ℂ} (Q : ℂ[X])
    {r : ℝ} (hr : 0 < r) (hQ : Q.eval 0 ≠ 0)
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < r ∧ H z ≠ 0)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 r))
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) r, Q.eval z ≠ 0 → f z = H z / Q.eval z) :
    ∃ P D : ℕ → ℂ[X],
      (∀ᶠ m in atTop, IsPadePair (fun k ↦ iteratedDeriv k f 0 / k.factorial) m Q.natDegree
          (P m) (D m) ∧ (D m).eval 0 = 1) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.closedBall 0 r → (∀ z ∈ K, Q.eval z ≠ 0) →
        TendstoUniformlyOn (fun m z ↦ (P m).eval z / (D m).eval z) f atTop K := by
  sorry

/-- Weighting a positive moment measure by a power preserves infinite moment support. -/
private theorem hasInfiniteMomentSupport_withDensity_pow {μ : Measure ℝ}
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : HasInfiniteMomentSupport μ) (d : ℕ) :
    HasInfiniteMomentSupport (μ.withDensity fun x : ℝ ↦ ENNReal.ofReal (x ^ d)) := by
  classical
  have hd : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ d)) := by fun_prop
  obtain ⟨hmom, hinf⟩ := (hasInfiniteMomentSupport_iff μ).mp hμ
  rw [hasInfiniteMomentSupport_iff]
  refine ⟨fun k ↦ ?_, fun s hs ↦ ?_⟩
  · apply (integrable_withDensity_iff_integrable_smul' hd (ae_of_all _ fun _ ↦
      ENNReal.ofReal_lt_top)).2
    apply (hmom (d + k)).congr
    filter_upwards [hnonneg] with x hx
    rw [ENNReal.toReal_ofReal (pow_nonneg hx _), smul_eq_mul, pow_add]
  · apply hinf (insert 0 s)
    filter_upwards [(ae_withDensity_iff hd).1 hs, hnonneg] with x hxs hx
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · exact Finset.mem_insert_of_mem (hxs (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos h _)))

/-- Signed reversal of the coefficients of a real polynomial, with a specified length. -/
private def stieltjesDenominator (u : ℝ[X]) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j ((-1 : ℂ) ^ j * (u.coeff (n - j) : ℂ))

private theorem coeff_stieltjesDenominator (u : ℝ[X]) (n j : ℕ) :
    (stieltjesDenominator u n).coeff j =
      if j ≤ n then (-1 : ℂ) ^ j * (u.coeff (n - j) : ℂ) else 0 := by
  simp only [stieltjesDenominator, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- The high coefficients of the Padé equations are integrals of the reversed
orthogonal polynomial against shifted monomials. -/
private theorem stieltjes_convolution_eq_integral {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {n k : ℕ} (hnk : n ≤ k) {u : ℝ[X]} (hu : u.natDegree = n) :
    ∑ j ∈ Finset.range (k + 1), (stieltjesDenominator u n).coeff j *
        ((-1 : ℂ) ^ (k - j) * (∫ x, x ^ (k - j) ∂μ : ℝ)) =
      (-1 : ℂ) ^ k * (∫ x, x ^ (k - n) * u.eval x ∂μ : ℝ) := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk))
    (fun j _ hj ↦ by
      rw [coeff_stieltjesDenominator, ite_eq_right (by simpa using hj), zero_mul])]
  calc
    _ = (-1 : ℂ) ^ k *
        ((∑ j ∈ Finset.range (n + 1), u.coeff (n - j) * (∫ x, x ^ (k - j) ∂μ)) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_stieltjesDenominator, ite_eq_left hjn, ← Nat.add_sub_of_le (hjn.trans hnk), pow_add]
      rw [Nat.add_sub_of_le (hjn.trans hnk)]
      ring
    _ = _ := by
      congr 2
      rw [← Finset.sum_range_reflect (fun j ↦ u.coeff (n - j) * ∫ x, x ^ (k - j) ∂μ)]
      simp only [Nat.add_sub_cancel]
      have he (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
          n - (n - j) = j ∧ k - (n - j) = k - n + j := by
        have := Finset.mem_range.mp hj
        omega
      have hsum : ∑ j ∈ Finset.range (n + 1), u.coeff (n - (n - j)) *
          (∫ x, x ^ (k - (n - j)) ∂μ) =
          ∑ j ∈ Finset.range (n + 1), ∫ x, u.coeff j * x ^ (k - n + j) ∂μ := by
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [(he j hj).1, (he j hj).2, integral_const_mul]
      rw [hsum, ← integral_finsetSum _ (fun j _ ↦ (hmom _).const_mul _)]
      congr 1 with x
      rw [eval_eq_sum_range, hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring

/-- **Gap 10.16.** A Stieltjes series with a nonnegative measure of infinite support
has normalized Padé approximants in the stated half of the table. Finiteness of `μ` is the
case `k = 0` of the moment hypothesis. -/
theorem exists_padePair_of_stieltjes {μ : Measure ℝ}
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x)
    (hinf : ∀ s : Finset ℝ, ¬(∀ᵐ x ∂μ, x ∈ s))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (m n : ℕ) (hmn : n ≤ m + 1) :
    ∃ p q : ℂ[X], IsPadePair (fun k ↦ (-1 : ℂ) ^ k * (∫ x, x ^ k ∂μ : ℝ)) m n p q ∧
      q.eval 0 = 1 := by
  -- The shift makes the first high coefficient correspond to the constant test polynomial.
  let d := m + 1 - n
  let ρ (x : ℝ) := ENNReal.ofReal (x ^ d)
  let ν := μ.withDensity ρ
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hν : HasInfiniteMomentSupport ν :=
    hasInfiniteMomentSupport_withDensity_pow hnonneg
      ((hasInfiniteMomentSupport_iff μ).mpr ⟨hmom, hinf⟩) d
  obtain ⟨u, hu, -⟩ := existsUnique_monicOrthogonal ν hν
  have hudeg := ((isMonicOrthogonalSeq_iff ν u).mp hu).1
  let q := stieltjesDenominator (u n) n
  have hq0 : q.eval 0 = 1 := by
    have hc : (u n).coeff n = 1 := by
      simpa only [(hudeg n).2] using (hudeg n).1.coeff_natDegree
    dsimp only [q]
    rw [← coeff_zero_eq_eval_zero, coeff_stieltjesDenominator, ite_eq_left (Nat.zero_le _),
      pow_zero, one_mul, Nat.sub_zero, hc]
    exact Complex.ofReal_one
  have hqdeg : q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [q, coeff_stieltjesDenominator, ite_eq_right hj.not_ge]
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hq0
  let c (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (∫ x, x ^ k ∂μ : ℝ)
  have hhigh (k : ℕ) (hk : m < k) (hkn : k ≤ m + n) :
      PowerSeries.coeff k ((q : PowerSeries ℂ) * PowerSeries.mk c) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, c, q]
    rw [stieltjes_convolution_eq_integral hmom (by omega) (hudeg n).2]
    have hdeg : (X ^ (k - (m + 1)) : ℝ[X]).degree < n := by
      rw [degree_X_pow, Nat.cast_lt]
      omega
    have hz := hu.polynomialMomentPair_eq_zero hν hdeg
    dsimp only [ν] at hz
    rw [polynomialMomentPair_def, integral_withDensity_eq_integral_toReal_smul hρ
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hz
    have hi : (∫ x, x ^ (k - n) * (u n).eval x ∂μ) = 0 := calc
      _ = ∫ x, (ρ x).toReal • (X ^ (k - (m + 1)) : ℝ[X]).eval x * (u n).eval x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hnonneg] with x hx
        dsimp only [ρ]
        rw [ENNReal.toReal_ofReal (pow_nonneg hx _), smul_eq_mul, eval_pow, eval_X,
          ← pow_add, show d + (k - (m + 1)) = k - n by dsimp only [d]; omega]
      _ = 0 := by simpa only [smul_eq_mul, mul_assoc] using hz
    simp [hi]
  exact ⟨_, q, isPadePair_trunc c hqdeg hq hhigh, hq0⟩

end NASC
