/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators

/-!
# Quasi-Monte Carlo quadrature

Star discrepancy, the Koksma–Hlawka bound and shifted lattice rules.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

open Classical in
/-- Star discrepancy of a finite list in the cube, using lower closed boxes. For `n = 0` the
empirical term is `0 / 0 = 0` and the discrepancy is `1`, attained at the corner `x = 1`. -/
def starDiscrepancy {s n : ℕ} (P : Fin n → Fin s → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin s → ℝ, x ∈ Icc (0 : Fin s → ℝ) 1 ∧
    r = |((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n -
      ∏ j, x j|}

open Classical in
/-- The defining formula of `NASC.starDiscrepancy`. -/
theorem starDiscrepancy_def {s n : ℕ} (P : Fin n → Fin s → ℝ) :
    starDiscrepancy P = sSup {r : ℝ | ∃ x : Fin s → ℝ, x ∈ Icc (0 : Fin s → ℝ) 1 ∧
      r = |((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n -
        ∏ j, x j|} :=
  (rfl)

/-- Mixed derivative along the coordinate directions indexed by a face. -/
def faceDerivative {s : ℕ} (f : (Fin s → ℝ) → ℝ) (A : Finset (Fin s))
    (x : Fin s → ℝ) : ℝ :=
  iteratedFDeriv ℝ A.card f x (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1)

/-- The defining formula of `NASC.faceDerivative`. -/
theorem faceDerivative_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (A : Finset (Fin s))
    (x : Fin s → ℝ) :
    faceDerivative f A x =
      iteratedFDeriv ℝ A.card f x (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1) :=
  (rfl)

private instance piCube_volume_lt_top {ι : Type*} [Fintype ι] :
    Fact (volume (Icc (0 : ι → ℝ) 1) < ∞) :=
  ⟨by rw [← pi_univ_Icc, volume_pi_pi]; simp [Real.volume_Icc]⟩

section KoksmaHlawka

open Classical

/-! ### Anchored expansion -/

/-- The corner value `1` on coordinates outside a face, and the face variable on the face. -/
private def facePoint {s : ℕ} (A : Finset (Fin s)) (u : (i : A) → ℝ) (j : Fin s) : ℝ :=
  if h : j ∈ A then u ⟨j, h⟩ else 1

/-- The product of indicators that the coordinates in `A` lie below the face variable. -/
private def faceIndicator {s : ℕ} (A : Finset (Fin s)) (x : Fin s → ℝ)
    (u : (i : A) → ℝ) : ℝ :=
  ∏ j : A, if x j.1 ≤ u j then (1 : ℝ) else 0

/-- One summand of the anchored inclusion-exclusion formula. -/
private def anchoredIntegrand {s : ℕ} (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ)
    (A : Finset (Fin s)) (u : (i : A) → ℝ) : ℝ :=
  faceIndicator A x u * faceDerivative f A (facePoint A u)

/-- Anchored inclusion-exclusion of `f` at `x`, with each face integrated at the corner `1`. -/
private def anchoredSum {s : ℕ} (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ A : Finset (Fin s), (-1 : ℝ) ^ A.card *
    ∫ u : (i : A) → ℝ in Icc (0 : (i : A) → ℝ) 1, anchoredIntegrand f x A u

/-- Fraction of sample points lying in the lower box with corner `x`. -/
private def boxFraction {s n : ℕ} (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ x j)).card : ℝ) / n

/-- Local discrepancy of a lower box, the summand inside `starDiscrepancy`. -/
private def localDiscrepancy {s n : ℕ} (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  boxFraction P x - ∏ j, x j

/-- Every lower box in the unit cube has discrepancy at most the star discrepancy. -/
private theorem abs_localDiscrepancy_le_starDiscrepancy {s n : ℕ}
    (P : Fin n → Fin s → ℝ) {x : Fin s → ℝ} (hx : x ∈ Icc (0 : Fin s → ℝ) 1) :
    |localDiscrepancy P x| ≤ starDiscrepancy P := by
  unfold localDiscrepancy boxFraction starDiscrepancy
  refine le_csSup ⟨1, fun r hr ↦ ?_⟩ ⟨x, hx, rfl⟩
  rcases hr with ⟨y, hy, rfl⟩
  have hy0 : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
    rw [mem_Icc, Pi.le_def, Pi.le_def] at hy
    exact fun j ↦ ⟨hy.1 j, hy.2 j⟩
  have hcard : 0 ≤ ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ y j)).card : ℝ) / n ∧
      ((Finset.univ.filter (fun i : Fin n ↦ ∀ j, P i j ≤ y j)).card : ℝ) / n ≤ 1 := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i ↦ ∀ j, P i j ≤ y j)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      constructor
      · positivity
      · exact (div_le_one hn).mpr (by exact_mod_cast hle)
  have hprod : 0 ≤ ∏ j, y j ∧ ∏ j, y j ≤ 1 := by
    constructor
    · exact Finset.prod_nonneg fun j _ ↦ (hy0 j).1
    · exact Finset.prod_le_one₀ (fun j _ ↦ (hy0 j).1) fun j _ ↦ (hy0 j).2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Continuity for the supremum metric transfers to the product topology on a finite cube. -/
private theorem continuous_fromPi {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : @Continuous (ι → ℝ) ℝ
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) f) :
    Continuous f := by
  rw [Metric.continuous_iff']
  intro a ε hε
  rw [Metric.continuous_iff'] at hf
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hf a ε hε)
  refine Filter.mem_of_superset ?_ hsub
  rw [ball_pi _ hδ, nhds_pi]
  exact Filter.pi_mem_pi (Set.toFinite _) fun i _ ↦ Metric.ball_mem_nhds _ hδ

/-- A face derivative of order at most `s` is continuous. -/
private theorem continuous_faceDerivative {s : ℕ} (f : (Fin s → ℝ) → ℝ) (hf : ContDiff ℝ s f)
    (A : Finset (Fin s)) : Continuous (faceDerivative f A) := by
  have hcard : A.card ≤ s := by simpa [Fintype.card_fin] using A.card_le_univ
  refine continuous_fromPi ?_
  convert (ContinuousMultilinearMap.apply ℝ (fun _ : Fin A.card ↦ Fin s → ℝ) ℝ
      (fun i ↦ Pi.single (A.orderEmbOfFin rfl i) 1)).continuous.comp
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hcard)) using 2
  ext x
  rfl

/-- The anchored integrand is integrable on the unit face. -/
private theorem integrableOn_anchoredIntegrand {s : ℕ} (f : (Fin s → ℝ) → ℝ)
    (hf : ContDiff ℝ s f) (x : Fin s → ℝ) (A : Finset (Fin s)) :
    IntegrableOn (anchoredIntegrand f x A) (Icc (0 : (i : A) → ℝ) 1) := by
  have hφ : Continuous fun u : (i : A) → ℝ ↦ faceDerivative f A (facePoint A u) := by
    refine (continuous_faceDerivative f hf A).comp ?_
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j ∈ A
    · have hcoord : Continuous (fun u : (i : A) → ℝ ↦ u ⟨j, hj⟩) := by
        fun_prop
      simpa [facePoint, hj] using hcoord
    · simpa [facePoint, hj] using continuous_const
  have hmaj : IntegrableOn (fun u : (i : A) → ℝ ↦ |faceDerivative f A (facePoint A u)|)
      (Icc (0 : (i : A) → ℝ) 1) volume := hφ.abs.integrableOn_Icc
  rw [IntegrableOn] at hmaj ⊢
  refine hmaj.mono ?_ (ae_of_all _ fun u ↦ ?_)
  · have hind : Measurable fun u : (i : A) → ℝ ↦ faceIndicator A x u := by
      unfold faceIndicator
      refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
      exact Measurable.ite
        (measurableSet_le measurable_const (measurable_pi_apply j))
        measurable_const measurable_const
    exact (hind.mul hφ.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, anchoredIntegrand, abs_mul, Real.norm_eq_abs, abs_abs]
    have hind : |faceIndicator A x u| ≤ 1 := by
      unfold faceIndicator
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
      by_cases hxu : x j.1 ≤ u j
      · simp [hxu]
      · simp [hxu]
    calc |faceIndicator A x u| * |faceDerivative f A (facePoint A u)|
        ≤ 1 * |faceDerivative f A (facePoint A u)| :=
          mul_le_mul_of_nonneg_right hind (abs_nonneg _)
      _ = |faceDerivative f A (facePoint A u)| := one_mul _

/-- Append a last coordinate to a point of the cube. -/
private def appendCoord {s : ℕ} (y : Fin s → ℝ) (t : ℝ) : Fin (s + 1) → ℝ :=
  fun i ↦ if h : i = Fin.last s then t else y (i.castPred h)

private theorem appendCoord_last {s : ℕ} (y : Fin s → ℝ) (t : ℝ) :
    appendCoord y t (Fin.last s) = t := by
  simp [appendCoord]

private theorem appendCoord_castSucc {s : ℕ} (y : Fin s → ℝ) (t : ℝ) (i : Fin s) :
    appendCoord y t i.castSucc = y i := by
  simp [appendCoord, Fin.castSucc_ne_last, Fin.castPred_castSucc]

/-- Appending a zero coordinate is a continuous linear map. -/
private def snocCLM (s : ℕ) : (Fin s → ℝ) →L[ℝ] Fin (s + 1) → ℝ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.pi fun i : Fin (s + 1) ↦
      if h : i = Fin.last s then 0 else LinearMap.proj (i.castPred h)

private theorem snocCLM_apply (s : ℕ) (y : Fin s → ℝ) : snocCLM s y = appendCoord y 0 := by
  ext i
  simp only [snocCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, appendCoord]
  split_ifs <;> simp [LinearMap.proj_apply]

/-- `appendCoord y t` is the affine image of `y` under `snocCLM`. -/
private theorem appendCoord_eq_add (s : ℕ) (y : Fin s → ℝ) (t : ℝ) :
    appendCoord y t = snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ) := by
  ext i
  rw [Pi.add_apply, Pi.smul_apply]
  by_cases h : i = Fin.last s
  · rw [h, appendCoord_last, Pi.single_eq_same, snocCLM_apply, appendCoord_last]
    ring
  · rw [appendCoord, dite_eq_right (fun hh ↦ h hh), Pi.single_eq_of_ne h, smul_zero, add_zero,
      snocCLM_apply, appendCoord, dite_eq_right (fun hh ↦ h hh)]

private theorem snocCLM_single (s : ℕ) (j : Fin s) :
    snocCLM s (Pi.single j (1 : ℝ)) = Pi.single j.castSucc 1 := by
  rw [snocCLM_apply]
  ext i
  by_cases h : i = Fin.last s
  · rw [h, appendCoord_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm]
  · rw [appendCoord, dite_eq_right (fun hh ↦ h hh), Pi.single_apply, Pi.single_apply]
    have hiff : i.castPred h = j ↔ i = j.castSucc := by
      constructor
      · intro hij
        simpa [hij] using (Fin.castSucc_castPred i h).symm
      · intro hij
        subst hij
        exact Fin.castPred_castSucc (i := j)
    by_cases hij : i.castPred h = j
    · simp [hiff.mp hij]
    · have hne : i ≠ j.castSucc := fun h' ↦ hij (hiff.mpr h')
      simp [hij, hne]

/-- Slicing in the last coordinate preserves the differentiability class. -/
private theorem contDiff_snocSlice {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (t : ℝ) :
    ContDiff ℝ s fun y : Fin s → ℝ ↦ f (appendCoord y t) := by
  have haff : ContDiff ℝ s fun y : Fin s → ℝ ↦ appendCoord y t := by
    simpa [appendCoord_eq_add] using
      ((snocCLM s).contDiff.add contDiff_const : ContDiff ℝ s fun y ↦
        snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ))
  exact (hf.of_le (by exact_mod_cast (Nat.le_succ s))).comp haff

/-- The last partial derivative, as a function of the first coordinates, stays `C^s`. -/
private theorem contDiff_lastPartial {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (t : ℝ) :
    ContDiff ℝ s fun y : Fin s → ℝ ↦
      (fderiv ℝ f (appendCoord y t)) (Pi.single (Fin.last s) (1 : ℝ)) := by
  have hfd : ContDiff ℝ s (fderiv ℝ f) := hf.fderiv_right (m := s) (by exact_mod_cast le_rfl)
  have hslice : ContDiff ℝ s fun y : Fin s → ℝ ↦ fderiv ℝ f (appendCoord y t) := by
    refine hfd.comp ?_
    simpa [appendCoord_eq_add] using
      ((snocCLM s).contDiff.add contDiff_const : ContDiff ℝ s fun y ↦
        snocCLM s y + t • Pi.single (Fin.last s) (1 : ℝ))
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (Fin.last s) (1 : ℝ))).contDiff.comp hslice

/-- The fundamental theorem along the last coordinate, written with an indicator on `[0, 1]`. -/
private theorem snoc_eq_sub_indicator_integral {s : ℕ} (f : (Fin (s + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ (s + 1) f) (y : Fin s → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    f (appendCoord y z) = f (appendCoord y 1) - ∫ t in Icc (0 : ℝ) 1,
      if z ≤ t then (fderiv ℝ f (appendCoord y t)) (Pi.single (Fin.last s) (1 : ℝ)) else 0 := by
  let path : ℝ → Fin (s + 1) → ℝ := appendCoord y
  let φ : ℝ → ℝ := f ∘ path
  let φ' : ℝ → ℝ := fun t ↦
    (fderiv ℝ f (path t)) (Pi.single (Fin.last s) (1 : ℝ))
  have hinner : ∀ t, HasDerivAt path
      (Pi.single (Fin.last s) (1 : ℝ)) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = Fin.last s
    · have hfun : (fun t : ℝ ↦ path t i) = id := by
        ext t
        simp [path, h, appendCoord_last]
      rw [hfun, h, Pi.single_eq_same]
      exact hasDerivAt_id t
    · have hfun : (fun t : ℝ ↦ path t i) = fun _ ↦ y (i.castPred h) := by
        ext t
        simp [path, appendCoord, dite_eq_right (fun hh ↦ h hh)]
      rw [hfun, Pi.single_eq_of_ne h]
      exact hasDerivAt_const t _
  have hpath : Continuous path := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hinner t).continuousAt
  have hderiv t :=
    HasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable (by exact_mod_cast Nat.succ_ne_zero s) (path t)).hasFDerivAt)
      (hinner t)
  have hcont : Continuous φ := hf.continuous.comp hpath
  have hcont' : Continuous φ' := by
    have happ := hf.continuous_fderiv_apply (by exact_mod_cast Nat.succ_ne_zero s)
    exact happ.comp (hpath.prodMk continuous_const)
  have hle : z ≤ (1 : ℝ) := hz.2
  have hint : IntervalIntegrable φ' volume z 1 := hcont'.intervalIntegrable z 1
  have hftc : ∫ t in z..1, φ' t = φ 1 - φ z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont.continuousOn
      (fun t _ ↦ hderiv t) hint
  have hinterval : ∫ t in z..1, φ' t = ∫ t in Icc z 1, φ' t := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  have hinter : Icc (0 : ℝ) 1 ∩ Icc z 1 = Icc z 1 := by
    ext t
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1.2⟩
    · exact fun h ↦ ⟨⟨hz.1.trans h.1, h.2⟩, h⟩
  have hagree : EqOn (fun t ↦ if z ≤ t then φ' t else 0) ((Icc z 1).indicator φ')
      (Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [mem_Icc] at ht
    by_cases hzt : z ≤ t
    · have htmem : t ∈ Icc z 1 := ⟨hzt, ht.2⟩
      simp [hzt, indicator, htmem]
    · have htmem : t ∉ Icc z 1 := fun h ↦ hzt h.1
      simp [hzt, indicator, htmem]
  have hset : ∫ t in Icc z 1, φ' t =
      ∫ t in Icc (0 : ℝ) 1, if z ≤ t then φ' t else 0 := by
    symm
    calc
      ∫ t in Icc (0 : ℝ) 1, (if z ≤ t then φ' t else 0)
          = ∫ t in Icc (0 : ℝ) 1, (Icc z 1).indicator φ' t :=
            setIntegral_congr_fun measurableSet_Icc hagree
      _ = ∫ t in Icc (0 : ℝ) 1 ∩ Icc z 1, φ' t := setIntegral_indicator measurableSet_Icc
      _ = ∫ t in Icc z 1, φ' t := by rw [hinter]
  have hsub : φ z = φ 1 - ∫ t in Icc (0 : ℝ) 1, if z ≤ t then φ' t else 0 := by
    rw [← hset, ← hinterval, hftc]
    ring
  simpa [φ, φ', path] using hsub

end KoksmaHlawka

/-- **Gap 23.5.** Smooth Koksma--Hlawka with the anchored mixed derivatives,
integrated over the faces where the remaining coordinates equal one. -/
theorem quadrature_error_le_starDiscrepancy {s n : ℕ} (hn : 0 < n)
    (P : Fin n → Fin s → ℝ) (hP : ∀ i, P i ∈ Icc (0 : Fin s → ℝ) 1)
    (f : (Fin s → ℝ) → ℝ) (hf : ContDiff ℝ s f) :
    let variation := ∑ A ∈ (Finset.univ : Finset (Fin s)).powerset.erase ∅,
      ∫ u : (i : A) → ℝ in Icc 0 1,
        |faceDerivative f A (fun j ↦ if h : j ∈ A then u ⟨j, h⟩ else 1)|
    |(∑ i, f (P i)) / n - ∫ x in Icc (0 : Fin s → ℝ) 1, f x| ≤ starDiscrepancy P * variation := by
  sorry

/-- Algebraic expression for the squared shifted lattice error, restricted to the first
$r$ coordinates, using the second Bernoulli polynomial. -/
def shiftedLatticeErrorSq {s : ℕ} (n r : ℕ) (γ : Finset (Fin s) → ℝ)
    (z : Fin s → ℕ) : ℝ :=
  ∑ A ∈ ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < r)).powerset.erase ∅, γ A *
    ((∑ k ∈ Finset.range n, ∏ j ∈ A,
      let x := Int.fract ((k : ℝ) * z j / n)
      x ^ 2 - x + 1 / 6) / n)

/-- The defining formula of `NASC.shiftedLatticeErrorSq`. -/
theorem shiftedLatticeErrorSq_def {s : ℕ} (n r : ℕ) (γ : Finset (Fin s) → ℝ)
    (z : Fin s → ℕ) :
    shiftedLatticeErrorSq n r γ z =
      ∑ A ∈ ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < r)).powerset.erase ∅, γ A *
        ((∑ k ∈ Finset.range n, ∏ j ∈ A,
          let x := Int.fract ((k : ℝ) * z j / n)
          x ^ 2 - x + 1 / 6) / n) :=
  (rfl)

/-- **Gap 23.7.** The component-by-component minimizers satisfy the fractional-moment
bound on the shift-averaged lattice error. -/
theorem shiftedLatticeErrorSq_le_of_cbc {s n : ℕ} (hn : 2 ≤ n)
    (γ : Finset (Fin (s + 1)) → ℝ) (hγ : ∀ A, 0 ≤ γ A)
    (z : Fin (s + 1) → ℕ) (hz₀ : z 0 = 1) (hz : ∀ i, z i < n ∧ Nat.Coprime (z i) n)
    (hgreedy : ∀ i ≠ 0, ∀ w : ℕ, w < n → Nat.Coprime w n →
      shiftedLatticeErrorSq n (i.val + 1) γ z ≤
        shiftedLatticeErrorSq n (i.val + 1) γ (Function.update z i w))
    {l : ℝ} (hl : l ∈ Ioc (1 / 2 : ℝ) 1) :
    let ζ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * l)
    let c := 2 * ζ / (2 * Real.pi ^ 2) ^ l
    shiftedLatticeErrorSq n (s + 1) γ z ≤
      ((∑ A ∈ (Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅,
        γ A ^ l * c ^ A.card) / n.totient) ^ l⁻¹ := by
  sorry

end NASC
