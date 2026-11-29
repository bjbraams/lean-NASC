module

public import NASC.Support.BestApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

public section

noncomputable section

namespace NASC

open Set MeasureTheory
open scoped ENNReal

/-- The dilation by two followed by a shift, before $L^2$ normalization. -/
def scaleTranslate (φ : ℝ → ℝ) (j : ℤ) : ℝ → ℝ := fun x ↦ φ (2 * x - j)

/-- The defining formula of `scaleTranslate`. -/
theorem scaleTranslate_apply (φ : ℝ → ℝ) (j : ℤ) (x : ℝ) :
    scaleTranslate φ j x = φ (2 * x - j) := by
  rfl

/-- **Gap 11.15.** A compactly supported square-integrable scaling function whose integer
translates are orthonormal and which lies in the closed span of its half-scale translates
`φ (2 · - j)` has a finite refinement mask and the even-shift quadrature identities.
Orthonormality and the closed span are stated through integrals and `eLpNorm`, which carry
the same content as the corresponding statements in `L²`. -/
theorem exists_finite_refinementMask (φ : ℝ → ℝ) (hφ : HasCompactSupport φ)
    (hL : MemLp φ 2 (volume : Measure ℝ))
    (horth : ∀ j k : ℤ, (∫ x, φ (x - j) * φ (x - k)) = if j = k then 1 else 0)
    (hspan : ∀ ε > (0 : ℝ), ∃ a : ℤ →₀ ℝ,
      eLpNorm (fun x ↦ φ x - ∑ j ∈ a.support, a j * scaleTranslate φ j x) 2 volume <
        ENNReal.ofReal ε) :
    ∃ h : ℤ →₀ ℝ,
      (∀ᵐ x : ℝ ∂volume, φ x = ∑ j ∈ h.support, h j * scaleTranslate φ j x) ∧
      ∀ k : ℤ, ∑ j ∈ h.support, h j * h (j + 2 * k) = if k = 0 then 2 else 0 := by
  sorry

/-- **Gap 11.16.** The compactly supported Daubechies scaling mask produces a
unit-integral scaling function and a wavelet with the specified vanishing moments. -/
theorem exists_daubechies_vanishingMoments (n : ℕ) (hn : 0 < n) :
    ∃ (h : Fin (2 * n) → ℝ) (φ ψ : ℝ → ℝ),
      Integrable φ ∧ (∫ x, φ x) = 1 ∧
      Function.support φ ⊆ Icc (0 : ℝ) (2 * n - 1) ∧
      Function.support ψ ⊆ Icc (1 - (n : ℝ)) n ∧
      (∀ᵐ x : ℝ ∂volume, φ x = ∑ j, h j * φ (2 * x - j.val)) ∧
      (∀ᵐ x : ℝ ∂volume, ψ x = ∑ j : Fin (2 * n),
        (-1 : ℝ) ^ j.val * h j.rev * φ (2 * x - (j.val : ℝ) - 2 + 2 * n)) ∧
      (∀ j : ℤ, (∫ x : ℝ, φ x * φ (x - j)) = if j = 0 then 1 else 0) ∧
      ∀ k < n, Integrable (fun x : ℝ ↦ x ^ k * ψ x) ∧ (∫ x, x ^ k * ψ x) = 0 := by
  sorry

/-- The `K`-functional for the ambient norm and the sum of the
restricted ambient norm and the prescribed seminorm. -/
private def approximationKFunctional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) (p : Seminorm ℝ Y) (x : E) (t : ℝ) : ℝ :=
  sInf (range (fun y : Y ↦ ‖x - y.val‖ + t * (‖y.val‖ + p y)))

private theorem approximationKFunctional_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (x : E) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    approximationKFunctional Y p x t ≤ ‖x - y.val‖ + t * (‖y.val‖ + p y) := by
  apply csInf_le ?_ (mem_range_self y)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  positivity

/-- The approximation rate gives a sequence of near-best approximants at dyadic indices. -/
private theorem exists_dyadic_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (A : ℕ → Set E) (hA0 : ∀ n, (0 : E) ∈ A n)
    (hY : ∀ n > 0, A n ⊆ Y) {α M : ℝ} (x : E)
    (hM : ∀ n : ℕ, 0 < n → (n : ℝ) ^ α * bestApproximationError (A n) x ≤ M) :
    ∃ y : ℕ → Y, ∀ n, (y n).val ∈ A (2 ^ n) ∧ ‖x - (y n).val‖ ≤
      (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
  have h (n : ℕ) : ∃ y : Y, y.val ∈ A (2 ^ n) ∧ ‖x - y.val‖ ≤
      (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
    have hn : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have hn' : 0 < ((2 : ℝ) ^ n) ^ α := by positivity
    have hM' : ((2 : ℝ) ^ n) ^ α * bestApproximationError (A (2 ^ n)) x ≤ M := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hM (2 ^ n) hn
    have hlt : bestApproximationError (A (2 ^ n)) x < (M + 1) * ((2 : ℝ) ^ n) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ hn', mul_comm]
      exact hM'.trans_lt (lt_add_one _)
    rw [bestApproximationError_eq_infDist, Metric.infDist_lt_iff ⟨0, hA0 _⟩] at hlt
    obtain ⟨z, hz, hdist⟩ := hlt
    exact ⟨⟨z, hY _ hn hz⟩, hz, (by simpa only [dist_eq_norm] using hdist.le)⟩
  exact Classical.axiomOfChoice h

/-- The Bernstein bound controls the seminorm of the difference of adjacent approximants
at the scale of the finer approximant, with a fixed factor from closure under addition. -/
private theorem seminorm_sub_le_dyadic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (A : ℕ → Set E) (hA : Monotone A) (c : ℕ)
    (hadd : ∀ n x y, x ∈ A n → y ∈ A n → x + y ∈ A (c * n))
    (hneg : ∀ n x, x ∈ A n → -x ∈ A n)
    {r α C M : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hB : ∀ n, 0 < n → ∀ x ∈ A n, ∃ y : Y, y.val = x ∧ p y ≤ C * (n : ℝ) ^ r * ‖x‖)
    (x : E) (y : ℕ → Y) (hy : ∀ n, (y n).val ∈ A (2 ^ n) ∧
      ‖x - (y n).val‖ ≤ M * ((2 : ℝ) ^ n) ^ (-α)) (n : ℕ) :
    p (y (n + 1) - y n) ≤
      (C * ((c + 1 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ r * (2 * M)) * ((2 : ℝ) ^ (r - α)) ^ n := by
  let d := (c + 1) * (2 : ℕ) ^ (n + 1)
  have hpow : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (Nat.le_succ _)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hsub : ((y (n + 1) - y n).val : E) ∈ A d := by
    apply hA (show c * (2 : ℕ) ^ (n + 1) ≤ d from Nat.mul_le_mul_right _ (Nat.le_succ c))
    rw [Submodule.coe_sub, sub_eq_add_neg]
    exact hadd _ _ _ (hy (n + 1)).1 (hneg _ _ (hA hpow (hy n).1))
  obtain ⟨z, hz, hzp⟩ := hB d hd _ hsub
  have hza : z = y (n + 1) - y n := Subtype.ext hz
  have hpow' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hpow
  have herr := (hy (n + 1)).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hpow' (neg_nonpos.mpr hα.le)) hM)
  have hdist : ‖(y (n + 1) - y n).val‖ ≤ 2 * M * ((2 : ℝ) ^ n) ^ (-α) := calc
    _ ≤ ‖x - (y (n + 1)).val‖ + ‖x - (y n).val‖ := by
      rw [Submodule.coe_sub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
        dist_comm x (y (n + 1)).val]
      exact dist_triangle _ _ _
    _ ≤ _ := by linarith [add_le_add herr (hy n).2]
  rw [hza] at hzp
  refine hzp.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
  simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), sub_eq_add_neg,
    Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  ring

/-- A dyadic bound for the increments gives a geometric bound for the seminorm. -/
private theorem exists_seminorm_le_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) (y : ℕ → E) {q D : ℝ} (hq : 1 < q) (hD : 0 ≤ D)
    (hstep : ∀ n, p (y (n + 1) - y n) ≤ D * q ^ n) :
    ∃ L ≥ 0, ∀ n, p (y n) ≤ L * q ^ n := by
  let L := p (y 0) + D / (q - 1)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hdiff : D ≤ L * (q - 1) := by
    dsimp only [L]
    rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
    linarith [mul_nonneg (apply_nonneg p (y 0)) (sub_nonneg.mpr hq.le)]
  refine ⟨L, hL, fun n ↦ ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, L]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have hsum : p (y (n + 1)) ≤ p (y n) + p (y (n + 1) - y n) := by
      simpa only [add_comm (y n) (_ - _), sub_add_cancel] using
        map_add_le_add p (y n) (y (n + 1) - y n)
    calc
      _ ≤ L * q ^ n + D * q ^ n := hsum.trans (add_le_add ih (hstep n))
      _ ≤ L * q ^ n + (L * (q - 1)) * q ^ n := by gcongr
      _ = L * q ^ (n + 1) := by rw [pow_succ]; ring

/-- Passing from a geometric sequence of `K`-functional bounds to all
positive parameters. -/
private theorem approximationKFunctional_le_of_geometric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E) (p : Seminorm ℝ Y) (x : E)
    {q β M : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hβ : 0 < β) (hM : 0 ≤ M)
    (hd : ∀ n : ℕ, approximationKFunctional Y p x (q ^ n) ≤ M * (q ^ n) ^ β) :
    ∃ C, ∀ t > 0, t ^ (-β) * approximationKFunctional Y p x t ≤ C := by
  have hmono : MonotoneOn (approximationKFunctional Y p x) (Ici 0) := by
    intro s hs t _ hst
    apply le_csInf (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact (approximationKFunctional_le p x hs y).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hst (by positivity)))
  refine ⟨max ‖x‖ (M * q ^ (-β)), fun t ht ↦ ?_⟩
  by_cases ht₁ : 1 ≤ t
  · have h := approximationKFunctional_le p x ht.le 0
    simp only [Submodule.coe_zero, sub_zero, norm_zero, map_zero, add_zero, mul_zero] at h
    have hpow : t ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁ (neg_nonpos.mpr hβ.le)
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hpow)).trans (le_max_left _ _)
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℕ, q ^ (n + 1) < t ∧ t ≤ q ^ n := by
    have hex := exists_pow_lt_of_lt_one ht hq₁
    have hn₀ : Nat.find hex ≠ 0 := by
      intro hn
      have := Nat.find_spec hex
      rw [hn, pow_zero] at this
      linarith
    refine ⟨Nat.find hex - 1, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn₀)] using Nat.find_spec hex
    · exact le_of_not_gt (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀) (by decide)))
  have hK := (hmono ht.le (show 0 ≤ q ^ n by positivity) hn₂).trans (hd n)
  calc
    _ ≤ t ^ (-β) * (M * (q ^ n) ^ β) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ (q ^ (n + 1)) ^ (-β) * (M * (q ^ n) ^ β) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hn₁.le (by linarith)) (by positivity)
    _ = M * q ^ (-β) := by
      rw [pow_succ, Real.mul_rpow (by positivity) hq.le]
      calc
        _ = M * q ^ (-β) * ((q ^ n) ^ (-β) * (q ^ n) ^ β) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by positivity : 0 < q ^ n), neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := le_max_right _ _

/-- Evaluating the functional at the dyadic approximants gives the geometric parameter bound. -/
private theorem approximationKFunctional_dyadic_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : Submodule ℝ E} (p : Seminorm ℝ Y) (x : E) (y : ℕ → Y)
    {α r M L : ℝ} (hα : 0 < α) (hr : α < r) (hM : 0 ≤ M)
    (hy : ∀ n : ℕ, ‖x - (y n).val‖ ≤ M * ((2 : ℝ) ^ n) ^ (-α))
    (hp : ∀ n : ℕ, p (y n) ≤ L * ((2 : ℝ) ^ (r - α)) ^ n) (n : ℕ) :
    approximationKFunctional Y p x (((2 : ℝ) ^ (-r)) ^ n) ≤
      (M + (‖x‖ + M) + L) * (((2 : ℝ) ^ (-r)) ^ n) ^ (α / r) := by
  have hr₀ : 0 < r := hα.trans hr
  let t := ((2 : ℝ) ^ (-r)) ^ n
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hr₀.le))
  have hβ₁ : α / r ≤ 1 := (div_le_one₀ hr₀).mpr hr.le
  have htn : t ^ (α / r) = ((2 : ℝ) ^ n) ^ (-α) := by
    dsimp only [t]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity),
      show -r * (α / r) = -α by field_simp]
  have hpt : t * ((2 : ℝ) ^ (r - α)) ^ n = t ^ (α / r) := by
    rw [htn]
    dsimp only [t]
    rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -r + (r - α) = -α by ring, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖(y n).val‖ ≤ ‖x‖ + M := calc
    _ ≤ ‖x‖ + ‖x - (y n).val‖ := by
      rw [← dist_zero_right (y n).val, ← dist_eq_norm, ← dist_zero_right x]
      exact (dist_triangle _ _ _).trans_eq (by rw [dist_comm (y n).val, add_comm])
    _ ≤ _ := add_le_add (le_refl _) ((hy n).trans (mul_le_of_le_one_right hM
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith))))
  refine (approximationKFunctional_le p x ht.le (y n)).trans ?_
  rw [mul_add, ← add_assoc]
  calc
    _ ≤ M * t ^ (α / r) + (‖x‖ + M) * t ^ (α / r) + L * t ^ (α / r) := by
      have he := hy n
      rw [← htn] at he
      apply add_le_add (add_le_add he ?_) ?_
      · exact ((mul_le_mul_of_nonneg_left hnorm ht.le).trans
          (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one ht.le ht₁ hβ₁)
            (by positivity))).trans_eq (mul_comm _ _)
      · exact (mul_le_mul_of_nonneg_left (hp n) ht.le).trans_eq (by rw [← mul_left_comm, hpt])
    _ = _ := by ring

/-- **Gap 11.18.** Jackson and Bernstein inequalities characterize the approximation
space with summability exponent infinity by the real $K$-method. -/
theorem bddAbove_approximation_iff_bddAbove_KFunctional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E) (p : Seminorm ℝ Y)
    (A : ℕ → Set E) (hA : Monotone A) (h₀ : A 0 = {0}) (c : ℕ)
    (hadd : ∀ n x y, x ∈ A n → y ∈ A n → x + y ∈ A (c * n))
    (hscale : ∀ n (a : ℝ) x, x ∈ A n → a • x ∈ A n)
    {r α C : ℝ} (hα : 0 < α) (hr : α < r) (hC : 0 < C)
    (hJ : ∀ (y : Y) n, 0 < n →
      bestApproximationError (A n) y.val ≤ C * (n : ℝ) ^ (-r) * p y)
    (hB : ∀ n, 0 < n → ∀ x ∈ A n, ∃ y : Y, y.val = x ∧ p y ≤ C * (n : ℝ) ^ r * ‖x‖)
    (x : E) :
    BddAbove {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = (n : ℝ) ^ α * bestApproximationError (A n) x} ↔
      BddAbove {s : ℝ | ∃ t > (0 : ℝ),
        s = t ^ (-α / r) * sInf (range (fun y : Y ↦ ‖x - y.val‖ + t * (‖y.val‖ + p y)))} := by
  have hA0 (n : ℕ) : (0 : E) ∈ A n := hA (Nat.zero_le n) (by rw [h₀]; exact mem_singleton 0)
  have hr₀ : 0 < r := hα.trans hr
  constructor
  · rintro ⟨M, hM⟩
    have hM' (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ α * bestApproximationError (A n) x ≤ M :=
      hM ⟨n, hn, rfl⟩
    have hM0 : 0 ≤ M := by
      have hh := hM' 1 one_pos
      rw [bestApproximationError_eq_infDist] at hh
      exact (mul_nonneg (Real.rpow_nonneg (by positivity) _) Metric.infDist_nonneg).trans hh
    have hY (n : ℕ) (hn : 0 < n) : A n ⊆ (Y : Set E) := by
      intro z hz
      obtain ⟨y, rfl, -⟩ := hB n hn z hz
      exact y.property
    have hneg (n : ℕ) (z : E) (hz : z ∈ A n) : -z ∈ A n := by
      simpa only [neg_one_smul] using hscale n (-1) z hz
    obtain ⟨y, hy⟩ := exists_dyadic_approximation A hA0 hY x hM'
    have hstep := seminorm_sub_le_dyadic p A hA c hadd hneg hα hC.le
      (show 0 ≤ M + 1 by positivity) hB x y hy
    obtain ⟨L, hL, hp⟩ := exists_seminorm_le_mul_pow p y
      (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hr)) (by positivity) hstep
    obtain ⟨B, hBnd⟩ := approximationKFunctional_le_of_geometric Y p x
      (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr₀))
      (div_pos hα hr₀) (show 0 ≤ M + 1 + (‖x‖ + (M + 1)) + L by positivity)
      (approximationKFunctional_dyadic_le p x y hα hr (by positivity) (fun n ↦ (hy n).2) hp)
    refine ⟨B, fun s ⟨t, ht, hs⟩ ↦ hs ▸ ?_⟩
    simpa only [neg_div, approximationKFunctional] using hBnd t ht
  · rintro ⟨M, hM⟩
    let D := max 1 C
    have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨D * M, ?_⟩
    rintro s ⟨n, hn, rfl⟩
    let t := (n : ℝ) ^ (-r)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : 0 < t := Real.rpow_pos_of_pos hn' _
    have hK : bestApproximationError (A n) x ≤ D * approximationKFunctional Y p x t := by
      rw [mul_comm, ← div_le_iff₀ hD]
      apply le_csInf (range_nonempty _)
      rintro _ ⟨y, rfl⟩
      rw [div_le_iff₀ hD, mul_comm _ D]
      have htriangle : bestApproximationError (A n) x ≤
          ‖x - y.val‖ + bestApproximationError (A n) y.val := by
        rw [bestApproximationError_eq_infDist, bestApproximationError_eq_infDist,
          ← dist_eq_norm, add_comm]
        exact Metric.infDist_le_infDist_add_dist
      refine htriangle.trans ((add_le_add (le_refl _) (hJ y n hn)).trans ?_)
      have hC' : C ≤ D := le_max_right _ _
      have h₁ : 1 ≤ D := le_max_left _ _
      change ‖x - y.val‖ + C * t * p y ≤ D * (‖x - y.val‖ + t * (‖y.val‖ + p y))
      rw [mul_add, mul_assoc C, ← mul_assoc D t, mul_add (D * t)]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) h₁)
        ((mul_le_mul_of_nonneg_right hC' (by positivity : 0 ≤ t * p y)).trans
          (by rw [← mul_assoc]; exact le_add_of_nonneg_left (by positivity)))
    have hpow : t ^ (-α / r) = (n : ℝ) ^ α := by
      dsimp only [t]
      rw [← Real.rpow_mul hn'.le, show -r * (-α / r) = α by field_simp]
    calc
      _ ≤ (n : ℝ) ^ α * (D * approximationKFunctional Y p x t) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = D * (t ^ (-α / r) * approximationKFunctional Y p x t) := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM ⟨t, ht, rfl⟩) hD.le


end NASC
