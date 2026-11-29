module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic


/-!
# Monte Carlo and quasi-Monte Carlo

Studentized estimation, importance sampling, detailed balance, discrepancy,
component-by-component lattice selection and multilevel work estimates. The importance
sampling bound uses Mathlib's Hölder inequality for extended nonnegative integrals.

## Main definitions

* `NASC.sampleMean`, `NASC.sampleVariance`: the empirical mean and bias-corrected variance.
* `NASC.metropolisHastings`: Metropolis--Hastings transition weights.
* `NASC.starDiscrepancy`: the star discrepancy of a point set in the unit cube.
* `NASC.faceDerivative`: mixed partial derivatives along the coordinates of a face.
* `NASC.shiftedLatticeErrorSq`: the shift-averaged squared error of a rank-one lattice rule.

## Main results

* `NASC.sampleVariance_tendsto_and_coverage`: consistency and asymptotic coverage of the
  studentized interval.
* `NASC.importanceSampling_optimal_secondMoment`: optimality of the absolute-integrand
  proposal.
* `NASC.metropolisHastings_detailedBalance`: reversibility of Metropolis--Hastings.
* `NASC.quadrature_error_le_starDiscrepancy`: the Koksma--Hlawka inequality.
* `NASC.shiftedLatticeErrorSq_le_of_cbc`: the component-by-component construction.
* `NASC.exists_multilevel_sample_budget`: the multilevel Monte Carlo complexity theorem.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Sample mean of the first $n$ observations. At `n = 0` it is `0` (division by zero). -/
def sampleMean {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, Z k ω) / n

/-- The defining formula of `NASC.sampleMean`. -/
theorem sampleMean_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean Z n ω = (∑ k ∈ Finset.range n, Z k ω) / n :=
  (rfl)

/-- Bias-corrected sample variance, used with at least two observations. At `n = 1` the
denominator is `0` and the value is `0`. -/
def sampleVariance {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, (Z k ω - sampleMean Z n ω) ^ 2) / (n - 1)

/-- The defining formula of `NASC.sampleVariance`. -/
theorem sampleVariance_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVariance Z n ω = (∑ k ∈ Finset.range n, (Z k ω - sampleMean Z n ω) ^ 2) / (n - 1) :=
  (rfl)

/-- **Gap 23.1.** The sample variance is strongly consistent, and the studentized
normal interval has asymptotically correct coverage for positive variance. The proof route
is Mathlib's strong law `ProbabilityTheory.strong_law_ae` and central limit theorem with
Slutsky's lemma. -/
theorem sampleVariance_tendsto_and_coverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z P)
    (hlaw : ∀ n, IdentDistrib (Z n) (Z 0) P P) (h₂ : Integrable (fun x ↦ Z 0 x ^ 2) P) :
    let μ := ∫ x, Z 0 x ∂P
    let v := ∫ x, (Z 0 x - μ) ^ 2 ∂P
    (∀ᵐ x ∂P, Tendsto (fun n ↦ sampleVariance Z (n + 2) x) atTop (𝓝 v)) ∧
    (0 < v → ∀ q : ℝ, 0 < q → Tendsto
      (fun n : ℕ ↦ P {x | |sampleMean Z (n + 2) x - μ| ≤
        q * Real.sqrt (sampleVariance Z (n + 2) x / ((n : ℝ) + 2))})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-q) q)))) := by
  sorry

/-- Change of measure preserves the first absolute moment of the weighted integrand,
which bounds its second moment by Cauchy–Schwarz. -/
private theorem importanceSampling_secondMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure Q] {Z L : Ω → ℝ}
    (hZ : Measurable Z) (hL : Measurable L) (hL₀ : ∀ x, 0 ≤ L x)
    {a : ℝ} (ha : 0 ≤ a) (hmass : ∫⁻ x, ENNReal.ofReal |Z x| ∂P = ENNReal.ofReal a)
    (hchange : P.restrict {x | Z x ≠ 0} =
      (Q.withDensity fun x ↦ ENNReal.ofReal (L x)).restrict {x | Z x ≠ 0}) :
    ENNReal.ofReal (a ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((Z x * L x) ^ 2) ∂Q := by
  let S := {x | Z x ≠ 0}
  let W := fun x ↦ ENNReal.ofReal |Z x|
  let l := fun x ↦ ENNReal.ofReal (L x)
  let F := fun x ↦ ENNReal.ofReal (|Z x| * L x)
  have hS : MeasurableSet S := (hZ (measurableSet_singleton 0)).compl
  have hZabs : Measurable (fun x ↦ |Z x|) := continuous_abs.measurable.comp hZ
  have hW : Measurable W := hZabs.ennreal_ofReal
  have hl : Measurable l := hL.ennreal_ofReal
  have hF : Measurable F := (hZabs.mul hL).ennreal_ofReal
  have hFl : l * W = F := by
    ext x
    exact (ENNReal.ofReal_mul (hL₀ x)).symm.trans (congrArg ENNReal.ofReal (mul_comm _ _))
  have hWsupp : Function.support W ⊆ S := by
    intro x hx hzero
    exact hx (by simp only [W, hzero, abs_zero, ENNReal.ofReal_zero])
  have hFsupp : Function.support F ⊆ S := by
    intro x hx hzero
    exact hx (by simp only [F, hzero, abs_zero, zero_mul, ENNReal.ofReal_zero])
  have hmean : ∫⁻ x, F x ∂Q = ENNReal.ofReal a := calc
    _ = ∫⁻ x in S, F x ∂Q := (setLIntegral_eq_of_support_subset hFsupp).symm
    _ = ∫⁻ x in S, W x ∂Q.withDensity l :=
      ((setLIntegral_withDensity_eq_setLIntegral_mul Q hl hW hS).trans
        (congrArg (fun g : Ω → ℝ≥0∞ ↦ ∫⁻ x in S, g x ∂Q) hFl)).symm
    _ = ∫⁻ x in S, W x ∂P := by rw [hchange]
    _ = _ := (setLIntegral_eq_of_support_subset hWsupp).trans hmass
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hconj
    (f := F) (g := fun _ ↦ 1) hF.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, hmean] at H
  have Hsq := ENNReal.rpow_le_rpow H (by norm_num : (0 : ℝ) ≤ 2)
  have hone : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [← ENNReal.rpow_mul, hone, ENNReal.rpow_one] at Hsq
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast _ 2]
  calc
    _ ≤ ∫⁻ x, F x ^ (2 : ℝ) ∂Q := Hsq
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [← Nat.cast_two, ENNReal.rpow_natCast]
      dsimp only [F]
      rw [← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) (hL₀ x)), mul_pow, mul_pow, sq_abs]

/-- **Gap 23.3.** The absolute-integrand proposal attains the least second
moment among admissible importance sampling laws, including infinite moments. -/
theorem importanceSampling_optimal_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z) (hI : Integrable Z P)
    (hpos : 0 < ∫ x, |Z x| ∂P) :
    let a := ∫ x, |Z x| ∂P
    let Q₀ := P.withDensity (fun x ↦ ENNReal.ofReal (|Z x| / a))
    let L₀ := fun x ↦ a / |Z x|
    let S := {x | Z x ≠ 0}
    Q₀ univ = 1 ∧ P.restrict S = (Q₀.withDensity (fun x ↦ ENNReal.ofReal (L₀ x))).restrict S ∧
    (∫⁻ x, ENNReal.ofReal ((Z x * L₀ x) ^ 2) ∂Q₀) = ENNReal.ofReal (a ^ 2) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (L : Ω → ℝ),
      Measurable L → (∀ x, 0 ≤ L x) →
      P.restrict S = (Q.withDensity fun x ↦ ENNReal.ofReal (L x)).restrict S →
      ENNReal.ofReal (a ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((Z x * L x) ^ 2) ∂Q := by
  intro a Q₀ L₀ S
  let ρ := fun x ↦ ENNReal.ofReal (|Z x| / a)
  let ℓ := fun x ↦ ENNReal.ofReal (L₀ x)
  have ha : 0 < a := hpos
  have hZabs : Measurable (fun x ↦ |Z x|) := continuous_abs.measurable.comp hZ
  have hρ : Measurable ρ := (hZabs.div_const a).ennreal_ofReal
  have hℓ : Measurable ℓ := (measurable_const.div hZabs).ennreal_ofReal
  have hS : MeasurableSet S := (hZ (measurableSet_singleton 0)).compl
  have hmass : ∫⁻ x, ENNReal.ofReal |Z x| ∂P = ENNReal.ofReal a :=
    (ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun x ↦ abs_nonneg (Z x))).symm
  have hnorm : Q₀ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [lintegral_mul_const _ hZabs.ennreal_ofReal, hmass, ← ENNReal.ofReal_mul ha.le,
      mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hrestore : P.restrict S = (Q₀.withDensity ℓ).restrict S := by
    have hQ : Q₀ = P.withDensity ρ := rfl
    rw [hQ, ← withDensity_mul P hρ hℓ, restrict_withDensity hS]
    symm
    refine (withDensity_congr_ae ((ae_restrict_mem hS).mono fun x hx ↦ ?_)).trans withDensity_one
    have hx₀ : |Z x| ≠ 0 := abs_ne_zero.mpr hx
    simp only [ρ, ℓ, L₀, Pi.one_apply, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) ha.le)]
    have he : |Z x| / a * (a / |Z x|) = 1 := by field_simp
    rw [he, ENNReal.ofReal_one]
  refine ⟨hnorm, hrestore, ?_, fun Q hQ L hL hL₀ hchange ↦ ?_⟩
  · have hQ : Q₀ = P.withDensity ρ := rfl
    have hSae : ∀ᵐ x ∂Q₀, x ∈ S := by
      rw [hQ, ae_withDensity_iff hρ]
      exact ae_of_all _ fun x hx hzero ↦ hx (by
        simp only [ρ, hzero, abs_zero, zero_div, ENNReal.ofReal_zero])
    have he : (fun x ↦ ENNReal.ofReal ((Z x * L₀ x) ^ 2)) =ᵐ[Q₀]
        fun _ ↦ ENNReal.ofReal (a ^ 2) := by
      filter_upwards [hSae] with x hx
      have habs : |Z x| ≠ 0 := abs_ne_zero.mpr hx
      simp only [L₀, mul_pow, ← sq_abs (Z x), div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 habs)]
    rw [lintegral_congr_ae he, lintegral_const, hnorm, mul_one]
  · exact importanceSampling_secondMoment_le P Q hZ hL hL₀ ha.le hmass hchange

/-- Metropolis--Hastings transition weights from a proposal and unnormalized target. The
target is used with positive weights; at `π x = 0` the junk division `/ 0` makes every
off-diagonal weight from `x` equal to `min (q x y) 0`. -/
def metropolisHastings {X : Type*} [DecidableEq X] (π : X → ℝ) (q : X → X → ℝ) (x y : X) :
    ℝ :=
  if x = y then 1 - ∑' z : X, if z = x then 0 else min (q x z) (π z * q z x / π x)
  else min (q x y) (π y * q y x / π x)

/-- The defining formula of `NASC.metropolisHastings`. -/
theorem metropolisHastings_def {X : Type*} [DecidableEq X] (π : X → ℝ) (q : X → X → ℝ)
    (x y : X) :
    metropolisHastings π q x y =
      if x = y then 1 - ∑' z : X, if z = x then 0 else min (q x z) (π z * q z x / π x)
      else min (q x y) (π y * q y x / π x) :=
  (rfl)

/-- **Gap 23.4.** Metropolis--Hastings gives a reversible stochastic transition
matrix and leaves the target weights invariant. The target need not be summable:
invariance follows pointwise from detailed balance and the row sums. -/
theorem metropolisHastings_detailedBalance {X : Type*} [Countable X] [DecidableEq X]
    (π : X → ℝ) (q : X → X → ℝ) (hπ : ∀ x, 0 < π x)
    (hq : ∀ x y, 0 ≤ q x y) (hqs : ∀ x, Summable (q x) ∧ (∑' y, q x y) = 1) :
    let p := metropolisHastings π q
    (∀ x y, 0 ≤ p x y ∧ π x * p x y = π y * p y x) ∧
      (∀ x, (∑' y, p x y) = 1) ∧ ∀ y, (∑' x, π x * p x y) = π y := by
  intro p
  let r : X → X → ℝ := fun x y ↦ if y = x then 0 else min (q x y) (π y * q y x / π x)
  have hr₀ (x y : X) : 0 ≤ r x y := by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact le_min (hq x y) (div_nonneg (mul_nonneg (hπ y).le (hq y x)) (hπ x).le)
  have hrq (x y : X) : r x y ≤ q x y := by
    dsimp only [r]
    split_ifs
    · exact hq x y
    · exact min_le_left _ _
  have hrs (x : X) : Summable (r x) :=
    Summable.of_nonneg_of_le (hr₀ x) (hrq x) (hqs x).1
  have hmass (x : X) : ∑' y, r x y ≤ 1 :=
    (hasSum_le (hrq x) (hrs x).hasSum (hqs x).1.hasSum).trans_eq (hqs x).2
  have hp (x y : X) : p x y = r x y + if y = x then 1 - ∑' z, r x z else 0 := by
    by_cases hxy : y = x
    · subst y
      simp only [p, metropolisHastings_def, r, eq_self, ite_true, zero_add]
    · simp only [p, metropolisHastings_def, r, hxy, Ne.symm hxy, ite_false, add_zero]
  have hbalance (x y : X) : π x * p x y = π y * p y x := by
    by_cases hxy : x = y
    · subst y
      rfl
    · simp only [p, metropolisHastings_def, hxy, Ne.symm hxy, ite_false,
        mul_min_of_nonneg _ _ (hπ _).le]
      rw [mul_div_cancel₀ _ (hπ x).ne', mul_div_cancel₀ _ (hπ y).ne', min_comm]
  have hrow (x : X) : HasSum (p x) 1 := by
    have hd : HasSum (fun y ↦ if y = x then 1 - ∑' z, r x z else 0) (1 - ∑' z, r x z) :=
      hasSum_ite_eq x _
    simpa only [← hp, add_sub_cancel] using (hrs x).hasSum.add hd
  refine ⟨fun x y ↦ ⟨?_, hbalance x y⟩, fun x ↦ (hrow x).tsum_eq, fun y ↦ ?_⟩
  · rw [hp]
    exact add_nonneg (hr₀ x y) (by split_ifs <;> linarith only [hmass x])
  · simp only [hbalance _ y, tsum_mul_left, (hrow y).tsum_eq, mul_one]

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

/-- **Gap 23.8.** Multilevel sample allocation under bias, variance and work
exponents, with the three standard work regimes. The variance terms are those
of independent level estimates. -/
theorem exists_multilevel_sample_budget (bias V W : ℕ → ℝ) {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K)
    (ha' : min b c / 2 ≤ a)
    (h : ∀ k, |bias k| ≤ K * (2 : ℝ) ^ (-a * k) ∧
      0 ≤ V k ∧ V k ≤ K * (2 : ℝ) ^ (-b * k) ∧ 0 ≤ W k ∧ W k ≤ K * (2 : ℝ) ^ (c * k)) :
    ∃ C > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ k, 0 < N k) ∧
        bias L ^ 2 + (∑ k, V k.val / N k) < ε ^ 2 ∧
        (∑ k, N k * W k.val) ≤
          C * (if c < b then ε⁻¹ ^ 2 else if c = b then ε⁻¹ ^ 2 * Real.log ε ^ 2
            else ε ^ (-2 - (c - b) / a)) := by
  sorry

end NASC
