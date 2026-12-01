/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli
public import NASC.Quadrature.OrthogonalPolynomials

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.RingTheory.Polynomial.HermiteInterpolation
import NASC.DiscreteFourier
import NASC.Support.Analysis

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

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory Polynomial
open scoped Matrix Interval Topology

/-- Hermite interpolation matches prescribed values and first derivatives at distinct nodes. -/
private theorem exists_hermite_polynomial_two {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (f g : ℝ → ℝ) :
    ∃ H : ℝ[X], H.natDegree < 2 * n ∧
      (∀ i, H.eval (x i) = f (x i)) ∧ (∀ i, H.derivative.eval (x i) = g (x i)) := by
  -- Apply TauCeti's ordinary Hermite jet equivalence at multiplicity two.
  let m : Fin n → ℕ := fun _ ↦ 2
  let c (i : Fin n) (k : Fin (m i)) := if k.val = 0 then f (x i) else g (x i)
  obtain ⟨H, hH⟩ := (TauCeti.ordinaryHermiteJet_bijective hx m
    (fun _ _ _ ↦ isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).2 c
  have hdeg := (mem_degreeLT.mp H.2)
  have hsum : (∑ i : Fin n, m i) = 2 * n := by simp [m, mul_comm]
  have hdeg' : (H : ℝ[X]).degree < (2 * n : ℕ) :=
    hdeg.trans_le (le_of_eq (congrArg (fun k : ℕ ↦ (k : WithBot ℕ)) hsum))
  refine ⟨H, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases he : (H : ℝ[X]) = 0
    · simp [he, hn]
    · rwa [degree_eq_natDegree he, Nat.cast_lt] at hdeg'
  · simpa [c] using congrFun (congrFun hH i) (⟨0, by decide⟩ : Fin 2)
  · simpa [c, m] using congrFun (congrFun hH i) (⟨1, by decide⟩ : Fin 2)

/-- A zero between consecutive sorted nodes cannot coincide with any of the nodes. -/
private theorem notMem_of_mem_Ioo_orderEmbOfFin {S : Finset ℝ} {n : ℕ}
    (hS : S.card = n + 1) {i : Fin n} {y : ℝ}
    (hy : y ∈ Ioo (S.orderEmbOfFin hS i.castSucc) (S.orderEmbOfFin hS i.succ)) :
    y ∉ S := by
  intro hyS
  have hrange : y ∈ range (S.orderEmbOfFin hS) := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j, rfl⟩ := hrange
  have h₁ := (S.orderEmbOfFin hS).lt_iff_lt.mp hy.1
  have h₂ := (S.orderEmbOfFin hS).lt_iff_lt.mp hy.2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  omega

/-- The first Rolle step places one derivative zero in every gap between the given zeros. -/
private theorem exists_deriv_zeros_between_sorted {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Finset ℝ} (hS : S.card = n + 1)
    (hIn : ∀ s ∈ S, s ∈ Icc a b) (hzero : ∀ s ∈ S, f s = 0) :
    ∃ y : Fin n → ℝ, Function.Injective y ∧
      ∀ i, y i ∈ Ioo a b ∧ y i ∉ S ∧ deriv f (y i) = 0 := by
  let x := S.orderEmbOfFin hS
  have hmem (i : Fin (n + 1)) : x i ∈ S := Finset.orderEmbOfFin_mem S hS i
  have hr (i : Fin n) : ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
    apply exists_deriv_eq_zero (x.strictMono Fin.castSucc_lt_succ)
      (hf.mono (Icc_subset_Icc (hIn _ (hmem _)).1 (hIn _ (hmem _)).2))
    rw [hzero _ (hmem _), hzero _ (hmem _)]
  choose y hy hzy using hr
  have hm : StrictMono y := by
    intro i j hij
    exact (hy i).2.trans_le
      ((x.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)
  refine ⟨y, hm.injective, fun i ↦ ⟨?_, notMem_of_mem_Ioo_orderEmbOfFin hS (hy i), hzy i⟩⟩
  exact ⟨(hIn _ (hmem _)).1.trans_lt (hy i).1, (hy i).2.trans_le (hIn _ (hmem _)).2⟩

/-- Rolle's theorem with $n$ double zeros and one distinct simple zero. -/
private theorem exists_iteratedDeriv_zero_of_double_zeros {n : ℕ} (hn : 0 < n)
    {a b : ℝ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ (2 * n : ℕ) g (Icc a b))
    {x : Fin n → ℝ} (hx : Function.Injective x) (hxIn : ∀ i, x i ∈ Ioo a b)
    (hz : ∀ i, g (x i) = 0) (hzd : ∀ i, deriv g (x i) = 0)
    {t : ℝ} (ht : t ∈ Icc a b) (htx : ∀ i, t ≠ x i) (ht0 : g t = 0) :
    ∃ z ∈ Ioo a b, iteratedDeriv (2 * n) g z = 0 := by
  classical
  let X := Finset.univ.image x
  have hX (u : ℝ) : u ∈ X ↔ ∃ i, x i = u := by simp [X]
  have hXc : X.card = n := by rw [Finset.card_image_of_injective _ hx,
    Finset.card_univ, Fintype.card_fin]
  let S := insert t X
  have hSc : S.card = n + 1 := Finset.card_insert_of_notMem
    (fun h ↦ let ⟨i, hi⟩ := (hX _).mp h; htx i hi.symm) |>.trans (congrArg (· + 1) hXc)
  have hS (u : ℝ) (hu : u ∈ S) : u ∈ Icc a b ∧ g u = 0 := by
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact ⟨ht, ht0⟩
    · obtain ⟨i, rfl⟩ := (hX _).mp h
      exact ⟨Ioo_subset_Icc_self (hxIn i), hz i⟩
  obtain ⟨y, hYinj, hY⟩ := exists_deriv_zeros_between_sorted hg.continuousOn hSc
    (fun u hu ↦ (hS u hu).1) (fun u hu ↦ (hS u hu).2)
  let Y := Finset.univ.image y
  have hYm (u : ℝ) : u ∈ Y ↔ ∃ i, y i = u := by simp [Y]
  have hYc : Y.card = n := by rw [Finset.card_image_of_injective _ hYinj,
    Finset.card_univ, Fintype.card_fin]
  have hdis : Disjoint X Y := Finset.disjoint_left.mpr fun u hu hu' ↦ by
    obtain ⟨i, rfl⟩ := (hYm _).mp hu'
    exact (hY i).2.1 (Finset.mem_insert_of_mem hu)
  let Z := X ∪ Y
  let m := 2 * n - 1
  have hm : m + 1 = 2 * n := by dsimp [m]; omega
  have hZc : Z.card = m + 1 := by rw [Finset.card_union_of_disjoint hdis, hXc, hYc, hm, two_mul]
  let z := Z.orderEmbOfFin hZc
  have hZ (u : ℝ) (hu : u ∈ Z) : u ∈ Ioo a b ∧ deriv g u = 0 := by
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨i, rfl⟩ := (hX _).mp h
      exact ⟨hxIn i, hzd i⟩
    · obtain ⟨i, rfl⟩ := (hYm _).mp h
      exact ⟨(hY i).1, (hY i).2.2⟩
  have hI (i : Fin (m + 1)) := (hZ _ (Finset.orderEmbOfFin_mem Z hZc i)).1
  have hsub : Icc (z 0) (z (Fin.last m)) ⊆ Ioo a b := fun u hu ↦
    ⟨(hI 0).1.trans_le hu.1, hu.2.trans_lt (hI (Fin.last m)).2⟩
  have hD (u : ℝ) (hu : u ∈ Icc (z 0) (z (Fin.last m))) :
      ContDiffAt ℝ m (deriv g) u := by
    have hDiff := (hg.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds (hsub hu))
    refine hDiff.derivWithin ?_
    norm_cast
    omega
  -- The remaining Rolle steps start with both the original and intervening derivative zeros.
  obtain ⟨u, hu, hu0⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_of_contDiffAt
    (deriv g) hD z z.strictMono (fun i ↦ ⟨z.monotone (Fin.zero_le i), z.monotone (Fin.le_last i)⟩)
    (fun i ↦ (hZ _ (Finset.orderEmbOfFin_mem Z hZc i)).2)
  refine ⟨u, hsub hu, ?_⟩
  rwa [← hm, iteratedDeriv_succ']

/-- The square of a monic polynomial of degree $n$ has constant derivative of order $2n$. -/
private theorem iteratedDeriv_monic_eval_sq {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hpd : p.natDegree = n) (z : ℝ) :
    iteratedDeriv (2 * n) (fun u ↦ p.eval u ^ 2) z = (2 * n).factorial := by
  have hd : (p ^ 2).natDegree = 2 * n := by rw [hp.natDegree_pow, hpd]
  simpa only [eval_pow, ← hd, coeff_natDegree, (hp.pow 2).leadingCoeff, mul_one] using
    iteratedDeriv_polynomial_eval_of_natDegree_le (p ^ 2) hd.le z

/-- The pointwise Hermite remainder for matching values and first derivatives. -/
private theorem exists_hermite_remainder_two {n : ℕ} (hn : 0 < n) {a b : ℝ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (hxIn : ∀ i, x i ∈ Ioo a b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b))
    {H p : ℝ[X]} (hH : H.natDegree < 2 * n)
    (hHv : ∀ i, H.eval (x i) = f (x i)) (hHd : ∀ i, H.derivative.eval (x i) = deriv f (x i))
    (hp : p.Monic) (hpd : p.natDegree = n) (hpn : p = Lagrange.nodal Finset.univ x)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ z ∈ Ioo a b, f t - H.eval t =
      (iteratedDeriv (2 * n) f z / (2 * n).factorial) * p.eval t ^ 2 := by
  classical
  have hp0 (i : Fin n) : p.eval (x i) = 0 := by
    rw [hpn, Lagrange.eval_nodal_at_node (Finset.mem_univ i)]
  by_cases hnode : ∃ i, t = x i
  · obtain ⟨i, rfl⟩ := hnode
    exact ⟨x i, hxIn i, by simp only [hHv, sub_self, hp0, zero_pow (by decide : 2 ≠ 0), mul_zero]⟩
  have htne (i : Fin n) : t ≠ x i := fun h ↦ hnode ⟨i, h⟩
  have hpt : p.eval t ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hpn ▸ Lagrange.eval_nodal_not_at_node (fun i _ ↦ htne i))
  let c := (f t - H.eval t) / p.eval t ^ 2
  have hc : c * p.eval t ^ 2 = f t - H.eval t := div_mul_cancel₀ _ hpt
  let Q := fun u : ℝ ↦ p.eval u ^ 2
  let g := fun u : ℝ ↦ (f u - H.eval u) - c * Q u
  have hHdiff := contDiff_polynomial_eval (2 * n : ℕ) H
  have hQdiff : ContDiff ℝ (2 * n : ℕ) Q := (contDiff_polynomial_eval _ p).pow 2
  have hg : ContDiffOn ℝ (2 * n : ℕ) g (Icc a b) :=
    (hf.sub hHdiff.contDiffOn).sub (contDiffOn_const.mul hQdiff.contDiffOn)
  have hg0 (i : Fin n) : g (x i) = 0 := by simp [g, Q, hHv, hp0]
  have hwhole (u : ℝ) (hu : u ∈ Ioo a b) :
      ContDiffAt ℝ (2 * n : ℕ) f u :=
    (hf.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hu)
  have hz' (i : Fin n) : deriv g (x i) = 0 := by
    have hf' : DifferentiableAt ℝ f (x i) :=
      (hwhole _ (hxIn i)).differentiableAt (by norm_cast; omega)
    have hq' : HasDerivAt Q 0 (x i) := by
      have he : (fun u : ℝ ↦ (p ^ 2).eval u) = Q := funext fun _ ↦ eval_pow 2
      have hd : (p ^ 2).derivative.eval (x i) = 0 := by
        simp only [derivative_sq, eval_mul, hp0, mul_zero, zero_mul]
      have hq := (p ^ 2).hasDerivAt (x i)
      rwa [he, hd] at hq
    simpa only [g, Pi.sub_def, hHd, sub_self, mul_zero, sub_zero] using
      ((hf'.hasDerivAt.sub (H.hasDerivAt (x i))).sub (hq'.const_mul c)).deriv
  obtain ⟨z, hz, hz0⟩ := exists_iteratedDeriv_zero_of_double_zeros hn hg hx hxIn hg0 hz'
    ht htne (sub_eq_zero.mpr hc.symm)
  have hH0 : iteratedDeriv (2 * n) (fun u ↦ H.eval u) z = 0 := by
    rw [iteratedDeriv_polynomial_eval_of_natDegree_le H hH.le, coeff_eq_zero_of_natDegree_lt hH,
      mul_zero]
  have hcDiff : ContDiffAt ℝ (2 * n : ℕ) (fun u ↦ c * Q u) z :=
    contDiffAt_const.mul hQdiff.contDiffAt
  simp only [g, iteratedDeriv_fun_sub ((hwhole z hz).sub hHdiff.contDiffAt) hcDiff,
    iteratedDeriv_fun_sub (hwhole z hz) hHdiff.contDiffAt,
    iteratedDeriv_const_mul c hQdiff.contDiffAt, hH0, sub_zero,
    show iteratedDeriv (2 * n) Q z = (2 * n).factorial from
      iteratedDeriv_monic_eval_sq hp hpd z] at hz0
  refine ⟨z, hz, ?_⟩
  rw [← hc, sub_eq_zero.mp hz0, mul_div_cancel_right₀ c]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- A strict pointwise integral comparison off a finite exceptional set is strict
for a measure with infinite support. -/
private theorem integral_lt_integral_of_not_ae_finset {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {S : Finset ℝ} {s : Set ℝ}
    (hs : ∀ᵐ t ∂μ, t ∈ s) {u v : ℝ → ℝ} (hui : Integrable u μ) (hvi : Integrable v μ)
    (hle : ∀ t ∈ s, u t ≤ v t) (hlt : ∀ t ∈ s, t ∉ S → u t < v t) :
    (∫ t, u t ∂μ) < ∫ t, v t ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ] fun t ↦ v t - u t := hs.mono fun t ht ↦ sub_nonneg.mpr (hle t ht)
  by_contra! he
  have hsub := integral_sub hvi hui
  have hzero : (∫ t, v t - u t ∂μ) = 0 := by
    rw [hsub]
    exact le_antisymm (sub_nonpos.mpr he) (by rw [← hsub]; exact integral_nonneg_of_ae hnonneg)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hvi.sub hui)).mp hzero
  apply ((hasInfiniteMomentSupport_iff μ).mp hμ).2 S
  filter_upwards [hs, hz] with t ht hzero
  by_contra hnot
  exact (hlt t ht hnot).ne (sub_eq_zero.mp hzero).symm

/-- If each pointwise weighted value comes from a continuous function on an interval,
then the weighted integral comes from one value of that function. -/
private theorem exists_integral_eq_mul_of_pointwise_range {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {a b : ℝ} (hab : a < b)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc a b)
    {F W D : ℝ → ℝ} (hF : Integrable F μ) (hW : Integrable W μ)
    (hW0 : 0 ≤ W) {S : Finset ℝ} (hWp : ∀ t ∉ S, 0 < W t)
    (hWI : 0 < ∫ t, W t ∂μ) (hD : ContinuousOn D (Ioo a b))
    (hrep : ∀ t ∈ Icc a b, ∃ z ∈ Ioo a b, F t = D z * W t) :
    ∃ z ∈ Ioo a b, (∫ t, F t ∂μ) = D z * ∫ t, W t ∂μ := by
  let c := (∫ t, F t ∂μ) / (∫ t, W t ∂μ)
  have hc : c * (∫ t, W t ∂μ) = ∫ t, F t ∂μ := div_mul_cancel₀ _ hWI.ne'
  have hcI : (∫ t, c * W t ∂μ) = ∫ t, F t ∂μ := by rw [integral_const_mul, hc]
  suffices h : ∃ z ∈ Ioo a b, D z = c by
    obtain ⟨z, hz, he⟩ := h
    exact ⟨z, hz, by rw [he, hc]⟩
  by_contra hnone
  have hne (z : ℝ) (hz : z ∈ Ioo a b) : D z ≠ c := fun he ↦ hnone ⟨z, hz, he⟩
  obtain ⟨z₀, hz₀⟩ := nonempty_Ioo.mpr hab
  rcases lt_or_gt_of_ne (hne z₀ hz₀) with hlt | hgt
  · have hd (z : ℝ) (hz : z ∈ Ioo a b) : D z < c := by
      by_contra! h
      exact hnone (isPreconnected_Ioo.intermediate_value₂ hz₀ hz hD continuousOn_const hlt.le h)
    have hI : (∫ t, F t ∂μ) < ∫ t, c * W t ∂μ := by
      apply integral_lt_integral_of_not_ae_finset hμ (S := S) hs hF (hW.const_mul c)
      · intro t ht
        obtain ⟨z, hz, he⟩ := hrep t ht
        rw [he]
        exact mul_le_mul_of_nonneg_right (hd z hz).le (hW0 t)
      · intro t ht htS
        obtain ⟨z, hz, he⟩ := hrep t ht
        rw [he]
        exact mul_lt_mul_of_pos_right (hd z hz) (hWp t htS)
    exact hI.ne hcI.symm
  · have hd (z : ℝ) (hz : z ∈ Ioo a b) : c < D z := by
      by_contra! h
      exact hnone (isPreconnected_Ioo.intermediate_value₂ hz hz₀ hD continuousOn_const h hgt.le)
    have hI : (∫ t, c * W t ∂μ) < ∫ t, F t ∂μ := by
      apply integral_lt_integral_of_not_ae_finset hμ (S := S) hs (hW.const_mul c) hF
      · intro t ht
        obtain ⟨z, hz, he⟩ := hrep t ht
        rw [he]
        exact mul_le_mul_of_nonneg_right (hd z hz).le (hW0 t)
      · intro t ht htS
        obtain ⟨z, hz, he⟩ := hrep t ht
        rw [he]
        exact mul_lt_mul_of_pos_right (hd z hz) (hWp t htS)
    exact hI.ne hcI

/-- **Gap 12.8.** The Gaussian quadrature error is a derivative at an interior point
times the squared norm of the monic orthogonal polynomial. The interval `[a, b]` carrying `μ`
is nondegenerate because `μ` has infinite support. -/
theorem exists_gauss_remainder {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {a b : ℝ}
    (hs : ∀ᵐ t ∂μ, t ∈ Icc a b) {x w : Fin n → ℝ} (hG : IsGaussRule μ x w)
    (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ z ∈ Ioo a b, (∫ t, f t ∂μ) - (∑ i, w i * f (x i)) =
      (iteratedDeriv (2 * n) f z / (2 * n).factorial) * ∫ t, (p n).eval t ^ 2 ∂μ := by
  classical
  obtain ⟨hxinj, hexact⟩ := (isGaussRule_iff μ x w).mp hG
  have hpn := hG.eq_nodal hμ p hp
  have hp' := ((isMonicOrthogonalSeq_iff μ p).mp hp).1 n
  have hxIn (i : Fin n) : x i ∈ Ioo a b := by
    apply monicOrthogonal_roots_mem_Ioo μ hμ p hp hs n
    rw [Polynomial.mem_roots hp'.1.ne_zero, hpn]
    exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hab := (hxIn ⟨0, hn⟩).1.trans (hxIn ⟨0, hn⟩).2
  obtain ⟨H, hH, hHv, hHd⟩ := exists_hermite_polynomial_two hn hxinj f (deriv f)
  have hfi : Integrable f μ := by
    have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure
      (show (1 : ℝ) ≠ 0 from one_ne_zero)).mp
        (by simpa only [pow_zero] using ((hasInfiniteMomentSupport_iff μ).mp hμ).1 0)
    have hfi : IntegrableOn f (Icc a b) μ := hf.continuousOn.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hfi
  let F (t : ℝ) := f t - H.eval t
  let W (t : ℝ) := (p n).eval t ^ 2
  let D (z : ℝ) := iteratedDeriv (2 * n) f z / (2 * n).factorial
  have hF : Integrable F μ := hfi.sub (hμ.integrable_eval H)
  have hW : Integrable W μ := by
    simpa only [W, pow_two] using hμ.integrable_eval_mul (p n) (p n)
  have hWI : 0 < ∫ t, W t ∂μ := by
    simpa only [W, pow_two, polynomialMomentPair_def] using
      hμ.polynomialMomentPair_self_pos hp'.1.ne_zero
  have hD : ContinuousOn D (Ioo a b) := by
    have hf' := hf.mono Ioo_subset_Icc_self
    apply ContinuousOn.div_const
    refine (hf'.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr ?_
    intro z hz
    exact iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf'.contDiffAt (isOpen_Ioo.mem_nhds hz)) hz |>.symm
  have hWp (t : ℝ) (ht : t ∉ (p n).roots.toFinset) : 0 < W t := by
    change 0 < (p n).eval t ^ 2
    exact sq_pos_of_ne_zero fun h ↦ ht (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp'.1.ne_zero).mpr h))
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : ∃ z ∈ Ioo a b, F t = D z * W t :=
    exists_hermite_remainder_two hn hxinj hxIn hf hH hHv hHd hp'.1 hp'.2 hpn ht
  obtain ⟨z, hz, he⟩ := exists_integral_eq_mul_of_pointwise_range hμ hab hs hF hW
    (fun t ↦ sq_nonneg ((p n).eval t)) hWp hWI hD hpoint
  refine ⟨z, hz, ?_⟩
  rw [show (∑ i, w i * f (x i)) = ∫ t, H.eval t ∂μ from by
    rw [hexact H hH]; simp only [hHv], ← integral_sub hfi (hμ.integrable_eval H)]
  exact he


/-- The Taylor polynomial formed from the within derivatives has the required degree. -/
private theorem exists_polynomial_eval_taylorWithinEval (f : ℝ → ℝ) (n : ℕ)
    (s : Set ℝ) (a : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ y, P.eval y = taylorWithinEval f n s a y := by
  let Ck (k : ℕ) := (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f s a
  let P := ∑ k ∈ Finset.range (n + 1), C (Ck k) * (X - C a) ^ k
  refine ⟨P, ?_, fun y ↦ ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (natDegree_C_mul_le ..).trans (by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact hi')
  · rw [taylor_within_apply]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul, Ck]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Taylor's remainder based at the left endpoint, expressed with a truncated power
on the full interval. -/
private theorem taylorWithin_remainder_integral_truncated {n : ℕ} {a b : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b))
    {y : ℝ} (hy : y ∈ Icc a b) :
    f y - taylorWithinEval f n (Icc a b) a y =
      ∫ t in Icc a b, (if t ≤ y then (y - t) ^ n else 0) / n.factorial *
        iteratedDerivWithin (n + 1) f (Icc a b) t := by
  let D := iteratedDerivWithin (n + 1) f (Icc a b)
  let G (t : ℝ) := (y - t) ^ n / n.factorial * D t
  have hK (t : ℝ) : (if t ≤ y then (y - t) ^ n else 0) / n.factorial * D t =
      (Iic y).indicator G t := by
    by_cases ht : t ≤ y <;> simp [indicator, ht, G]
  change _ = ∫ t in Icc a b, (if t ≤ y then (y - t) ^ n else 0) / n.factorial * D t
  simp_rw [hK]
  rw [setIntegral_indicator measurableSet_Iic]
  have hI : Icc a b ∩ Iic y = Icc a y := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun ht ↦ ⟨ht.1.1, ht.2⟩, fun ht ↦ ⟨⟨ht.1, ht.2.trans hy.2⟩, ht.2⟩⟩
  rw [hI]
  obtain rfl | hay := hy.1.eq_or_lt
  · simp
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  have hf' := hf.mono hsub
  have he : taylorWithinEval f n (Icc a b) a y = taylorWithinEval f n (Icc a y) a y := by
    simp only [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦
      congrArg (fun u : ℝ ↦ ((k.factorial : ℝ)⁻¹ * (y - a) ^ k) • u) ?_
    -- Changing the right endpoint leaves the interval unchanged near the left endpoint.
    have hnear : Icc a b =ᶠ[𝓝 a] Icc a y := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [Iio_mem_nhds hay] with t ht
      exact ⟨fun h ↦ ⟨h.1, ht.le⟩, fun h ↦ hsub h⟩
    simp only [iteratedDerivWithin_eq_equiv_comp, Function.comp_apply,
      iteratedFDerivWithin_congr_set hnear k]
  rw [he]
  -- Apply Mathlib's Taylor theorem on the interval ending at the evaluation point.
  have htaylor := taylor_integral_remainder (by simpa only [uIcc_of_le hay.le] using hf' :
    ContDiffOn ℝ (n + 1 : ℕ) f (uIcc a y))
  rw [uIcc_of_le hay.le, intervalIntegral.integral_of_le hay.le,
    integral_Ioc_eq_integral_Ioo] at htaylor
  rw [htaylor, integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hy.2⟩
  have hd : ContDiffAt ℝ (n + 1 : ℕ) f t :=
    (hf.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds ht')
  dsimp only [G, D]
  rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hay)
    hd (Ioo_subset_Icc_self ht), iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (hay.trans_le hy.2)) hd (Ioo_subset_Icc_self ht')]

/-- The truncated Taylor kernel times the within derivative is integrable on
the square, including the order-zero step kernel. -/
private theorem integrable_prod_truncated_mul {n : ℕ} {a b : ℝ} {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a b)) :
    Integrable (Function.uncurry fun t y : ℝ ↦
      (if t ≤ y then (y - t) ^ n else 0) / n.factorial * D t)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  let B := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hB : MeasurableSet B := isClosed_le continuous_fst continuous_snd |>.measurableSet
  let G (p : ℝ × ℝ) := (p.2 - p.1) ^ n / n.factorial * D p.1
  have hG : ContinuousOn G (Icc a b ×ˢ Icc a b) := by
    apply ContinuousOn.mul
    · exact (((continuous_snd.sub continuous_fst).pow n).div_const _).continuousOn
    · exact hD.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hGi : Integrable G ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine (hGi.indicator hB).congr (.of_forall ?_)
  rintro ⟨t, y⟩
  by_cases h : t ≤ y <;> simp [B, G, indicator, h, Function.uncurry_apply_pair]

/-- A fixed truncated power times the derivative is integrable on the interval. -/
private theorem integrable_truncated_mul {n : ℕ} {a b : ℝ} {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a b)) (y : ℝ) :
    IntegrableOn (fun t ↦ (if t ≤ y then (y - t) ^ n else 0) / n.factorial * D t) (Icc a b) := by
  have h : ContinuousOn (fun t ↦ (y - t) ^ n / n.factorial * D t) (Icc a b) := by fun_prop
  refine (h.integrableOn_Icc.indicator (measurableSet_Iic (a := y))).congr (.of_forall fun t ↦ ?_)
  by_cases ht : t ≤ y <;> simp [indicator, ht]


/-- Finite quadrature sums commute with integrals and the integral term commutes
by Fubini. -/
private theorem integral_pointQuadrature_sub_swap {k : ℕ} (x w : Fin k → ℝ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ → ℝ → ℝ}
    (hK : Integrable (Function.uncurry K) (ν.prod ν)) (hfixed : ∀ i, Integrable (K · (x i)) ν) :
    (∑ i, w i * (∫ t, K t (x i) ∂ν)) - (∫ y, (∫ t, K t y ∂ν) ∂ν) =
      ∫ t, (∑ i, w i * K t (x i)) - (∫ y, K t y ∂ν) ∂ν := by
  have hi (i : Fin k) : Integrable (fun t ↦ w i * K t (x i)) ν := (hfixed i).const_mul (w i)
  have hleft : Integrable (fun t ↦ ∫ y, K t y ∂ν) ν := hK.integral_prod_left
  rw [integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hi i) hleft,
    integral_finsetSum _ (fun i _ ↦ hi i), integral_integral_swap hK]
  simp_rw [integral_const_mul]

/-- The residual's quadrature error can be written directly with a weighted
truncated kernel. -/
private theorem quadrature_error_taylor_residual {k : ℕ} {a b : ℝ}
    (x w : Fin k → ℝ) (hx : ∀ i, x i ∈ Icc a b) {f : ℝ → ℝ}
    {P : ℝ[X]} (hExact : (∫ y in Icc a b, P.eval y) = ∑ i, w i * P.eval (x i))
    {K : ℝ → ℝ → ℝ}
    (hK : Integrable (Function.uncurry K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))))
    (hfixed : ∀ i, IntegrableOn (K · (x i)) (Icc a b))
    (hrepr : ∀ y ∈ Icc a b, f y - P.eval y = ∫ t in Icc a b, K t y) :
    (∑ i, w i * f (x i)) - (∫ y in Icc a b, f y) =
      ∫ t in Icc a b, (∑ i, w i * K t (x i)) - (∫ y in Icc a b, K t y) := by
  let Q (y : ℝ) := ∫ t in Icc a b, K t y
  have hQ : IntegrableOn Q (Icc a b) := hK.integral_prod_right
  have hP : IntegrableOn (fun y ↦ P.eval y) (Icc a b) :=
    (contDiff_polynomial_eval 0 P).continuous.integrableOn_Icc
  have hfEq (y : ℝ) (hy : y ∈ Icc a b) : f y = P.eval y + Q y := by
    have ht := hrepr y hy
    change _ - _ = Q y at ht
    linarith
  have hI : (∫ y in Icc a b, f y) = (∫ y in Icc a b, P.eval y) + ∫ y in Icc a b, Q y := by
    rw [setIntegral_congr_fun measurableSet_Icc hfEq, integral_add hP hQ]
  have hsum : (∑ i, w i * f (x i)) =
      (∑ i, w i * P.eval (x i)) + ∑ i, w i * Q (x i) := by
    simp_rw [fun i ↦ hfEq (x i) (hx i), mul_add, Finset.sum_add_distrib]
  rw [hI, hsum, hExact, add_sub_add_left_eq_sub]
  exact integral_pointQuadrature_sub_swap x w hK hfixed

/-- **Gap 12.10.** Peano's integral error representation for a point-value quadrature
formula that is exact through degree $n$. Only `C^{n+1}` regularity on `[a, b]` is used; the
derivative in the integrand is evaluated at interior points, which carry the integral. -/
theorem quadrature_error_eq_peanoKernel {k n : ℕ} {a b : ℝ} (hab : a < b)
    (x w : Fin k → ℝ) (hx : ∀ i, x i ∈ Icc a b)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ n →
      (∑ i, w i * p.eval (x i)) = ∫ y in a..b, p.eval y)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b)) :
    let R := fun g : ℝ → ℝ ↦ (∑ i, w i * g (x i)) - ∫ y in a..b, g y
    R f = ∫ t in a..b, (R (fun y ↦ if t ≤ y then (y - t) ^ n else 0) / n.factorial) *
      iteratedDeriv (n + 1) f t := by
  dsimp only
  simp_rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hexact ⊢
  obtain ⟨P, hP, hPE⟩ := exists_polynomial_eval_taylorWithinEval f n (Icc a b) a
  let D := iteratedDerivWithin (n + 1) f (Icc a b)
  let K₀ (t y : ℝ) := if t ≤ y then (y - t) ^ n else 0
  let K (t y : ℝ) := (K₀ t y / n.factorial) * D t
  have hD : ContinuousOn D (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hK : Integrable (Function.uncurry K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    integrable_prod_truncated_mul hD
  have hrepr (y : ℝ) (hy : y ∈ Icc a b) : f y - P.eval y = ∫ t in Icc a b, K t y := by
    rw [hPE]
    exact taylorWithin_remainder_integral_truncated hf hy
  rw [quadrature_error_taylor_residual x w hx (hexact P hP).symm hK
    (fun i ↦ integrable_truncated_mul hD (x i)) hrepr]
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hDiff : ContDiffAt ℝ (n + 1 : ℕ) f t :=
    (hf.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hDeriv : D t = iteratedDeriv (n + 1) f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hDiff (Ioo_subset_Icc_self ht)
  have hfactor (y : ℝ) : K t y = K₀ t y * ((n.factorial : ℝ)⁻¹ * D t) := by
    dsimp only [K]
    rw [div_eq_mul_inv, mul_assoc]
  let c := (n.factorial : ℝ)⁻¹ * D t
  have hsum : (∑ i, w i * K t (x i)) = (∑ i, w i * K₀ t (x i)) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hfactor, mul_assoc]
  have hI : (∫ y in Icc a b, K t y) = (∫ y in Icc a b, K₀ t y) * c := by
    simp_rw [hfactor, integral_mul_const]
    rfl
  change (∑ i, w i * K t (x i)) - (∫ y in Icc a b, K t y) =
     (((∑ i, w i * K₀ t (x i)) - (∫ y in Icc a b, K₀ t y)) / n.factorial) *
       iteratedDeriv (n + 1) f t
  rw [hsum, hI, ← sub_mul, div_eq_mul_inv, mul_assoc]
  dsimp only [c]
  rw [hDeriv]

/-- Fourier coefficients of the even Bernoulli polynomial give the sign of the
Euler–Maclaurin remainder weight. -/
private theorem signed_bernoulliFun_sub_nonneg {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    0 ≤ (-1 : ℝ) ^ (k + 1) * ((bernoulli (2 * k) : ℝ) - bernoulliFun (2 * k) (Int.fract x)) := by
  have hz := hasSum_one_div_nat_pow_mul_cos hk (x := (0 : ℝ)) (by simp)
  have hx := hasSum_one_div_nat_pow_mul_cos hk
    (show Int.fract x ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
  have hle := hx.summable.tsum_le_tsum (fun n ↦ by
    simp only [mul_zero, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)) hz.summable
  rw [hx.tsum_eq, hz.tsum_eq, ← bernoulliFun, ← bernoulliFun, bernoulliFun_eval_zero] at hle
  have hc : 0 < (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) := by positivity
  apply nonneg_of_mul_nonneg_right ?_ hc
  convert sub_nonneg.mpr hle using 1; ring

/-- The even periodic Bernoulli polynomial has zero integral over a whole
number of periods. -/
private theorem integral_bernoulliFun_fract_natCast_eq_zero {k : ℕ} (hk : k ≠ 0) (N : ℕ) :
    (∫ x in (0 : ℝ)..(N : ℝ), bernoulliFun k (Int.fract x)) = 0 := by
  have hint (a b : ℝ) : IntervalIntegrable (fun x ↦ bernoulliFun k (Int.fract x)) volume a b := by
    simpa only [smul_eq_mul, mul_one] using
      (intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b)).bernoulliFun_fract_smul k
  have hper : Function.Periodic (fun x : ℝ ↦ bernoulliFun k (Int.fract x)) 1 :=
    fun x ↦ congrArg (bernoulliFun k) (Int.fract_add_one x)
  have hone : (∫ x in (0 : ℝ)..1, bernoulliFun k (Int.fract x)) = 0 := by
    calc
      _ = ∫ x in (0 : ℝ)..1, bernoulliFun k x := by
        apply intervalIntegral.integral_congr_uIoo
        simp only [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact fun x hx ↦ congrArg (bernoulliFun k) (Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩)
      _ = 0 := integral_bernoulliFun_eq_zero hk
  simpa only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one, hone, mul_zero] using
    hper.intervalIntegral_add_zsmul_eq (N : ℤ) 0 hint

/-- On a positive integer interval the Euler–Maclaurin remainder weight can
be integrated against a continuous function by evaluation at an interior point. -/
private theorem exists_integral_bernoulliRemainder_eq {g : ℝ → ℝ} {k N : ℕ}
    (hk : k ≠ 0) (hN : 0 < N) (hg : ContinuousOn g (Icc 0 (N : ℝ))) :
    ∃ z ∈ Ioo (0 : ℝ) (N : ℝ),
      (∫ x in (0 : ℝ)..(N : ℝ),
        ((bernoulli (2 * k) : ℝ) - bernoulliFun (2 * k) (Int.fract x)) / (2 * k).factorial * g x) =
        (bernoulli (2 * k) : ℝ) / (2 * k).factorial * N * g z := by
  let b : ℝ := bernoulli (2 * k)
  let B (x : ℝ) := bernoulliFun (2 * k) (Int.fract x)
  let q := (-1 : ℝ) ^ (k + 1)
  let W (x : ℝ) := q * (b - B x)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hI {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntervalIntegrable (fun x ↦ (b - B x) * u x) volume 0 N := by
    simpa only [sub_mul, B, smul_eq_mul] using
      (hu.const_mul b).sub (hu.bernoulliFun_fract_smul (2 * k))
  have hW : IntervalIntegrable W volume 0 N := by
    simpa only [W, mul_one] using (hI (intervalIntegrable_const (c := 1))).const_mul q
  have hWg : IntervalIntegrable (fun x ↦ g x * W x) volume 0 N := by
    simpa only [W, mul_assoc, mul_comm (g _), mul_left_comm (g _)] using
      (hI (hg.intervalIntegrable_of_Icc hN'.le)).const_mul q
  have hrestrict {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntegrableOn u (Ioo 0 (N : ℝ)) := by
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hu.1
  obtain ⟨z, hz, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg
    (isConnected_Ioo hN') measurableSet_Ioo (hg.mono Ioo_subset_Icc_self)
    (hrestrict hW) (hrestrict hWg) (fun x _ ↦ signed_bernoulliFun_sub_nonneg hk x)
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hN'.le] at hmean
  have hIB : IntervalIntegrable B volume 0 N := by
    simpa only [B, smul_eq_mul, mul_one] using
      (intervalIntegrable_const (c := (1 : ℝ))).bernoulliFun_fract_smul (2 * k)
  have hweight : (∫ x in (0 : ℝ)..(N : ℝ), b - B x) = N * b := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hIB, intervalIntegral.integral_const]
    change ((N : ℝ) - 0) * b - (∫ x in (0 : ℝ)..(N : ℝ), B x) = _
    rw [show (∫ x in (0 : ℝ)..(N : ℝ), B x) = 0 from
      integral_bernoulliFun_fract_natCast_eq_zero (by omega) N, sub_zero, sub_zero]
  have hraw : (∫ x in (0 : ℝ)..(N : ℝ), (b - B x) * g x) = N * b * g z := by
    apply mul_left_cancel₀ (a := q) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    simp only [W, mul_comm (g _), mul_assoc, intervalIntegral.integral_const_mul, hweight] at hmean
    simpa only [mul_assoc, mul_left_comm (g _)] using hmean
  refine ⟨z, hz, ?_⟩
  calc
    _ = ((↑(2 * k).factorial : ℝ)⁻¹) * ∫ x in (0 : ℝ)..(N : ℝ), (b - B x) * g x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [b, B]
      ring
    _ = _ := by rw [hraw]; dsimp only [b]; ring

/-- The interior mesh nodes can be summed over integers or over naturals. -/
private theorem sum_Icc_natCast_eq_endpoints_add_sum {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), g (j : ℝ)) =
      g 0 + (∑ j ∈ Finset.Ico 1 N, g (j : ℝ)) + g N := by
  have hI : (Finset.Ico 1 N).map (Nat.castEmbedding (R := ℤ)) =
      Finset.Ioo (0 : ℤ) (N : ℤ) := by
    ext j
    rw [Finset.mem_map, Finset.mem_Ioo]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa only [Nat.castEmbedding_apply, Int.natCast_pos, Int.ofNat_lt, ← Nat.succ_le_iff,
        Finset.mem_Ico] using hi
    · intro hj
      refine ⟨j.toNat, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · exact Int.toNat_of_nonneg hj.1.le
  rw [Finset.Icc_eq_cons_Ico (by positivity : (0 : ℤ) ≤ N), Finset.sum_cons,
    Finset.Ico_eq_cons_Ioo (by exact_mod_cast hN), Finset.sum_cons, ← hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast, Int.cast_zero]
  ac_rfl

/-- Euler–Maclaurin with a pointwise remainder on an integer mesh. -/
private theorem exists_trapezoid_natCast_eulerMaclaurin (g : ℝ → ℝ) (m N : ℕ) (hN : 0 < N)
    (hg : ContDiffOn ℝ (2 * m + 2 : ℕ) g (Icc 0 (N : ℝ))) :
    ∃ z ∈ Ioo (0 : ℝ) (N : ℝ),
      g 0 / 2 + (∑ i ∈ Finset.Ico 1 N, g (i : ℝ)) + g N / 2 =
        (∫ x in (0 : ℝ)..(N : ℝ), g x) +
        (∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
          (iteratedDerivWithin (2 * j - 1) g (Icc 0 (N : ℝ)) N -
            iteratedDerivWithin (2 * j - 1) g (Icc 0 (N : ℝ)) 0)) +
        (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial * N *
          iteratedDerivWithin (2 * m + 2) g (Icc 0 (N : ℝ)) z := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : ContinuousOn (iteratedDerivWithin (2 * m + 2) g (Icc 0 (N : ℝ))) (Icc 0 (N : ℝ)) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hN')
  obtain ⟨z, hz, hzR⟩ := exists_integral_bernoulliRemainder_eq (Nat.succ_ne_zero m) hN
    (by simpa only [Nat.mul_add, Nat.mul_one] using hC :
      ContinuousOn (iteratedDerivWithin (2 * (m + 1)) g (Icc 0 (N : ℝ))) (Icc 0 (N : ℝ)))
  have hem := TauCeti.sum_Icc_eq_eulerMaclaurin (f := g) (a := (0 : ℤ)) (n := (N : ℤ))
    (by positivity) (m := m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (by
      simpa only [Int.cast_zero, Int.cast_natCast, Nat.mul_add, Nat.mul_one] using hg)
  simp only [Int.cast_zero, Int.cast_natCast, Nat.mul_add, Nat.mul_one,
    Finset.Ico_add_one_right_eq_Icc, smul_eq_mul] at hem
  rw [sum_Icc_natCast_eq_endpoints_add_sum hN] at hem
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, hzR] at hem
  simp only [Nat.mul_add, Nat.mul_one] at hem
  refine ⟨z, hz, ?_⟩
  linear_combination hem

/-- **Gap 12.12.** Composite Euler--Maclaurin on a uniform mesh with the
pointwise derivative remainder, for `f` of class `C^{2m+2}` on `[a, b]`; the endpoint
derivatives are one-sided (derivatives within `[a, b]`). -/
theorem exists_compositeTrapezoid_eulerMaclaurin {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (m N : ℕ) (hN : 0 < N) (hf : ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc a b)) :
    let h := (b - a) / N
    let T := h * (f a / 2 + (∑ i ∈ Finset.Ico 1 N, f (a + i * h)) + f b / 2)
    ∃ z ∈ Ioo a b, T = (∫ x in a..b, f x) +
      (∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial * h ^ (2 * j) *
        (iteratedDerivWithin (2 * j - 1) f (Icc a b) b -
          iteratedDerivWithin (2 * j - 1) f (Icc a b) a)) +
      (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial * h ^ (2 * m + 2) *
        (b - a) * iteratedDeriv (2 * m + 2) f z := by
  dsimp only
  set h := (b - a) / (N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN'
  have hhN : h * N = b - a := div_mul_cancel₀ _ hN'.ne'
  have hend : a + h * N = b := by rw [hhN]; ring
  let g (t : ℝ) := f (a + h * t)
  have hmaps : MapsTo (fun t : ℝ ↦ a + h * t) (Icc 0 (N : ℝ)) (Icc a b) := by
    intro t ht
    rw [← hend]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hh.le ht.1),
      by change a + h * t ≤ a + h * N; gcongr; exact ht.2⟩
  have hg : ContDiffOn ℝ (2 * m + 2 : ℕ) g (Icc 0 (N : ℝ)) :=
    hf.comp (by fun_prop) hmaps
  obtain ⟨z, hz, hquad⟩ := exists_trapezoid_natCast_eulerMaclaurin g m N hN hg
  have hz' : a + h * z ∈ Ioo a b := by
    rw [← hend]
    exact ⟨lt_add_of_pos_right _ (mul_pos hh hz.1),
      by gcongr; exact hz.2⟩
  have hf' : ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc a (a + h * N)) := hend ▸ hf
  have hD (j : ℕ) (hj : j ≤ 2 * m + 2) (t : ℝ) (ht : t ∈ Icc 0 (N : ℝ)) :
      iteratedDerivWithin j g (Icc 0 (N : ℝ)) t =
        h ^ j * iteratedDerivWithin j f (Icc a b) (a + h * t) := by
    simpa only [hend, smul_eq_mul] using iteratedDerivWithin_comp_add_mul_Icc hh hN' hj hf' ht
  have h0 : a + h * 0 = a := by simp
  have hC : ContDiffAt ℝ (2 * m + 2 : ℕ) f (a + h * z) :=
    hf.contDiffAt (Icc_mem_nhds hz'.1 hz'.2)
  have hLoc := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hC
    (Ioo_subset_Icc_self hz')
  have hint : h * (∫ t in (0 : ℝ)..(N : ℝ), g t) = ∫ x in a..b, f x := by
    simpa only [smul_eq_mul, h0, hend] using
      intervalIntegral.smul_integral_comp_add_mul f (a := 0) (b := (N : ℝ)) h a
  refine ⟨a + h * z, hz', ?_⟩
  calc
    _ = h * (g 0 / 2 + (∑ i ∈ Finset.Ico 1 N, g (i : ℝ)) + g N / 2) := by
      simp only [g, h0, hend]
      simp only [mul_comm h]
    _ = _ := by
      rw [hquad, mul_add, mul_add, Finset.mul_sum, hint,
        hD _ le_rfl z (Ioo_subset_Icc_self hz), hLoc]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hjm := (Finset.mem_Icc.mp hj).2
        have hjpos := (Finset.mem_Icc.mp hj).1
        rw [hD _ (by omega) (N : ℝ) (right_mem_Icc.mpr hN'.le), hend,
          hD _ (by omega) 0 (left_mem_Icc.mpr hN'.le), h0]
        have hpow : h * h ^ (2 * j - 1) = h ^ (2 * j) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [← hpow]
        ring
      · rw [← hhN]
        ring


/-- The nonzero frequencies of a two-sided exponentially bounded sequence sum
to at most twice the corresponding geometric tail. -/
private theorem norm_tsum_sub_zero_le_of_exp_bound (c : ℤ → ℂ) {a M : ℝ}
    (ha : 0 < a) (hc : ∀ k, ‖c k‖ ≤ M * Real.exp (-(a * |(k : ℝ)|))) :
    ‖(∑' k, c k) - c 0‖ ≤ 2 * M / (Real.exp a - 1) := by
  let b (k : ℤ) := M * Real.exp (-(a * |(k : ℝ)|))
  have hb : Summable b := (TauCeti.summable_exp_neg_mul_abs_int ha).mul_left M
  have hs : Summable c := (Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (c k)) hc hb).of_norm
  let C : ℤ → ℂ := fun k ↦ c k - if k = 0 then c 0 else 0
  let B : ℤ → ℝ := fun k ↦ b k - if k = 0 then M else 0
  have hc₀ := hasSum_ite_eq (0 : ℤ) (c 0)
  have hb₀ := hasSum_ite_eq (0 : ℤ) M
  have hB : Summable B := hb.sub hb₀.summable
  have hbound (k : ℤ) : ‖C k‖ ≤ B k := by
    by_cases hk : k = 0
    · subst k
      simp only [B, C, b, ite_true, sub_self, norm_zero, Int.cast_zero, abs_zero,
        mul_zero, neg_zero, Real.exp_zero, mul_one, le_refl]
    · simp only [B, C, ite_eq_right hk, sub_zero]
      exact hc k
  have hC : Summable (fun k ↦ ‖C k‖) :=
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (C k)) hbound hB
  have hsumC : (∑' k, C k) = (∑' k, c k) - c 0 := by
    dsimp only [C]
    rw [hs.tsum_sub hc₀.summable, hc₀.tsum_eq]
  have hsumB : (∑' k, B k) = M * ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) - M := by
    dsimp only [B]
    rw [hb.tsum_sub hb₀.summable, hb₀.tsum_eq, ← TauCeti.tsum_int_exp_neg_mul_abs ha,
      ← tsum_mul_left]
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  calc
    _ = ‖∑' k, C k‖ := congrArg norm hsumC.symm
    _ ≤ ∑' k, ‖C k‖ := norm_tsum_le_tsum_norm hC
    _ ≤ ∑' k, B k := hC.tsum_le_tsum hbound hB
    _ = _ := by
      rw [hsumB, Real.exp_neg]
      have hE : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
      have hne : 1 - (Real.exp a)⁻¹ ≠ 0 := by
        simpa only [Real.exp_neg] using (sub_pos.mpr hq).ne'
      field_simp [hne, (sub_pos.mpr hE).ne']
      ring

/-- **Gap 12.14.** Bounded holomorphy on a strip gives the analytic periodic
trapezoidal error bound. -/
theorem norm_trapezoid_sub_integral_le_of_analyticOnStrip
    (f : ℂ → ℂ) {a M : ℝ} (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < a}) (hM : ∀ z, |z.im| < a → ‖f z‖ ≤ M)
    (hper : Function.Periodic (fun x : ℝ ↦ f x) (2 * Real.pi))
    (N : ℕ) (hN : 0 < N) :
    let h := 2 * Real.pi / N
    ‖h • (∑ j : Fin N, f ((j.val : ℝ) * h)) -
      ∫ x in (0 : ℝ)..(2 * Real.pi), f (x : ℂ)‖ ≤ 4 * Real.pi * M / (Real.exp (a * N) - 1) := by
  dsimp only
  let T := 2 * Real.pi
  let I : ℂ := ∫ x in (0 : ℝ)..T, f (x : ℂ)
  let r : ℝ → ℂ := fun x ↦ f (x : ℂ)
  let c : ℤ → ℂ := fourierCoeffOn Real.two_pi_pos r
  have hr : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hfx : AnalyticAt ℂ f x := hf _ (by
      simpa only [mem_ofPred_eq, Complex.ofReal_im, abs_zero] using ha)
    exact hfx.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hc (k : ℤ) : ‖c k‖ ≤ M * Real.exp (-(a * |(k : ℝ)|)) :=
    norm_fourierCoeffOn_le_exp_of_analyticOnNhd_strip ha hf hM hper k
  have hs : Summable (fun k : ℤ ↦ ‖c k‖) := Summable.of_nonneg_of_le
    (fun k ↦ norm_nonneg (c k)) hc ((TauCeti.summable_exp_neg_mul_abs_int ha).mul_left M)
  have halias := fourierCoeffOn_aliasing r hr hper hs hN 0
  simp only [mul_zero, zpow_zero, mul_one, zero_add] at halias
  have hnode (j : Fin N) : (j.val : ℝ) * (T / N) = T * j.val / N := by ring
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : 0 < T := Real.two_pi_pos
  have h0 : (T : ℂ) * c 0 = I := by
    dsimp only [c]
    rw [fourierCoeffOn_eq_integral, sub_zero, neg_zero]
    simp only [fourier_zero, one_smul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
    rw [← mul_assoc, mul_one_div_cancel (by exact_mod_cast hT.ne'), one_mul]
  have hscale : (T / N : ℝ) • (∑ j : Fin N, f (((j.val : ℝ) * (T / N) : ℝ) : ℂ)) =
      (T : ℂ) * ∑' k : ℤ, c (k * N) := by
    simp_rw [hnode]
    rw [← halias, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
      div_eq_mul_inv, mul_assoc]
  have htail : ‖(∑' k : ℤ, c (k * N)) - c 0‖ ≤ 2 * M / (Real.exp (a * N) - 1) := by
    simpa only [zero_mul] using
      norm_tsum_sub_zero_le_of_exp_bound (fun k ↦ c (k * N)) (mul_pos ha hN') (fun k ↦ by
        have he : a * |((k * (N : ℤ) : ℤ) : ℝ)| = (a * N) * |(k : ℝ)| := by
          rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hN']
          ring
        rw [← he]
        exact hc (k * N))
  simp only [← Complex.ofReal_mul]
  rw [hscale]
  -- Fold the integral to use the identity for the coefficient at frequency zero.
  change ‖(T : ℂ) * (∑' k : ℤ, c (k * N)) - I‖ ≤ _
  rw [← h0, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le]
  calc
    _ ≤ T * (2 * M / (Real.exp (a * N) - 1)) := mul_le_mul_of_nonneg_left htail hT.le
    _ = _ := by dsimp only [T]; ring


end NASC
