module

public import NASC.FiniteElements.SobolevAndPolynomialSpaces

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A uniform piecewise-linear quasi-interpolant

Dual cell moments with weights `4 - 6s` and `6s - 2` define a mesh-uniform projector
on `H¹(0, 1)`.
-/

public section

noncomputable section

namespace NASC

open MeasureTheory Set MvPolynomial TopologicalSpace TauCeti
open scoped ENNReal NNReal Matrix Interval Matrix.Norms.L2Operator

section QuasiInterpolant

/-!
### Uniform piecewise-linear quasi-interpolant on `(0, 1)`

The nodal values are the dual cell moments with weights `4 - 6s` and `6s - 2`. Those weights
reproduce affine functions, so the hat expansion is a projector. The `L²` error and the mesh-uniform
`H¹` bound are scaled Poincaré estimates on the cells of the uniform partition.
-/

private def quasiNode (n k : ℕ) : ℝ := (k : ℝ) * (n : ℝ)⁻¹
private def quasiHat (n i : ℕ) (x : ℝ) : ℝ := max 0 (1 - |(n : ℝ) * x - i|)
private def quasiNodal (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), c i * quasiHat n i.1 x
private def quasiSlope (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin n, (Ioo (quasiNode n k.1) (quasiNode n (k.1 + 1))).indicator
    (fun _ ↦ (n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩)) x
private def coeffAt {n : ℕ} (c : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n + 1 then c ⟨j, hj⟩ else 0
private abbrev unitOpens : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
local instance : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioo]⟩
private theorem coeffAt_of_lt {n : ℕ} (c : Fin (n + 1) → ℝ) {j : ℕ} (hj : j < n + 1) :
    coeffAt c j = c ⟨j, hj⟩ := by
  simp [coeffAt, hj]
private theorem sum_coeff_telescope {n : ℕ} (c : Fin (n + 1) → ℝ) (m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.range m, (coeffAt c (j + 1) - coeffAt c j) =
      coeffAt c m - coeffAt c 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
    abel
private theorem integral_monomial (m : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ m = 1 / (m + 1 : ℝ) := by
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ t ^ (m + 1) / (m + 1 : ℝ)) (s ^ m) s := by
    intro s _
    have hpow := hasDerivAt_pow (m + 1) s
    simp only [Nat.add_sub_cancel] at hpow
    exact (hpow.div_const (m + 1 : ℝ)).congr_deriv <| by
      rw [mul_comm, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel_right₀ _ (by positivity)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (Icc 0 1) :=
    ((continuous_id.pow (m + 1)).div_const _).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hder
    ((continuous_id.pow m).intervalIntegrable 0 1)]
  have h0 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
  rw [h0, one_pow, zero_div, sub_zero]
private theorem integral_id_unitInterval :
    ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
  have h := integral_monomial 1
  simp only [pow_one] at h
  norm_num at h
  exact h
private theorem integral_leftWeight_const :
    ∫ s in (0 : ℝ)..1, (4 - 6 * s) = 1 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (4 : ℝ)) (g := fun s : ℝ ↦ 6 * s)
      intervalIntegrable_const
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id_unitInterval]
  norm_num
private theorem integral_leftWeight_id :
    ∫ s in (0 : ℝ)..1, (4 - 6 * s) * s = 0 := by
  have hpoly : ∀ s : ℝ, (4 - 6 * s) * s = 4 * s - 6 * s ^ 2 := by
    intro s
    ring
  rw [intervalIntegral.integral_congr (fun s _ ↦ hpoly s),
    intervalIntegral.integral_sub (f := fun s : ℝ ↦ 4 * s) (g := fun s : ℝ ↦ 6 * s ^ 2)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_unitInterval, integral_monomial 2]
  norm_num
private theorem integral_rightWeight_const :
    ∫ s in (0 : ℝ)..1, (6 * s - 2) = 1 := by
  rw [intervalIntegral.integral_sub (f := fun s : ℝ ↦ 6 * s) (g := fun _ : ℝ ↦ (2 : ℝ))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    integral_id_unitInterval]
  norm_num
private theorem integral_rightWeight_id :
    ∫ s in (0 : ℝ)..1, (6 * s - 2) * s = 1 := by
  have hpoly : ∀ s : ℝ, (6 * s - 2) * s = 6 * s ^ 2 - 2 * s := by
    intro s
    ring
  rw [intervalIntegral.integral_congr (fun s _ ↦ hpoly s),
    intervalIntegral.integral_sub (f := fun s : ℝ ↦ 6 * s ^ 2) (g := fun s : ℝ ↦ 2 * s)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_monomial 2, integral_id_unitInterval]
  norm_num
private theorem integral_affine_leftMoment (A B : ℝ) :
    ∫ s in (0 : ℝ)..1, (4 - 6 * s) * ((1 - s) * A + s * B) = A := by
  have hmul : ∀ s : ℝ, (4 - 6 * s) * ((1 - s) * A + s * B) =
      A * (4 - 6 * s) + (B - A) * ((4 - 6 * s) * s) := by
    intro s
    ring_nf
  have hL : Continuous fun s : ℝ ↦ A * (4 - 6 * s) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
  have hR : Continuous fun s : ℝ ↦ (B - A) * ((4 - 6 * s) * s) :=
    continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_id)
  rw [intervalIntegral.integral_congr (fun s _ ↦ hmul s),
    intervalIntegral.integral_add
      (f := fun s : ℝ ↦ A * (4 - 6 * s))
      (g := fun s : ℝ ↦ (B - A) * ((4 - 6 * s) * s))
      (hL.intervalIntegrable 0 1) (hR.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_leftWeight_const, integral_leftWeight_id]
  ring
private theorem integral_affine_rightMoment (A B : ℝ) :
    ∫ s in (0 : ℝ)..1, (6 * s - 2) * ((1 - s) * A + s * B) = B := by
  have hmul : ∀ s : ℝ, (6 * s - 2) * ((1 - s) * A + s * B) =
      A * (6 * s - 2) + (B - A) * ((6 * s - 2) * s) := by
    intro s
    ring_nf
  have hL : Continuous fun s : ℝ ↦ A * (6 * s - 2) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  have hR : Continuous fun s : ℝ ↦ (B - A) * ((6 * s - 2) * s) :=
    continuous_const.mul
      (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_id)
  rw [intervalIntegral.integral_congr (fun s _ ↦ hmul s),
    intervalIntegral.integral_add
      (f := fun s : ℝ ↦ A * (6 * s - 2))
      (g := fun s : ℝ ↦ (B - A) * ((6 * s - 2) * s))
      (hL.intervalIntegrable 0 1) (hR.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rightWeight_const, integral_rightWeight_id]
  ring
private theorem abs_leftWeight_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |4 - 6 * s| ≤ 4 := by
  rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
private theorem abs_rightWeight_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |6 * s - 2| ≤ 4 := by
  rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
private theorem quasiNode_succ (n k : ℕ) (hn : 0 < n) :
    quasiNode n (k + 1) - quasiNode n k = (n : ℝ)⁻¹ := by
  unfold quasiNode
  rw [Nat.cast_add, Nat.cast_one]
  have hsub : ((k : ℝ) + 1) * (n : ℝ)⁻¹ - (k : ℝ) * (n : ℝ)⁻¹ =
      (1 : ℝ) * (n : ℝ)⁻¹ := by ring
  rw [hsub, one_mul]
private theorem quasiHat_left (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    quasiHat n k (quasiNode n k + s * (n : ℝ)⁻¹) = 1 - s := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have harg : (n : ℝ) * (quasiNode n k + s * (n : ℝ)⁻¹) - k = s := by
    unfold quasiNode
    field_simp [hn0]
    ring
  have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
  rw [quasiHat, harg, abs_of_nonneg hs.1]
  exact max_eq_right hs0
private theorem quasiHat_right (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    quasiHat n (k + 1) (quasiNode n k + s * (n : ℝ)⁻¹) = s := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have harg : (n : ℝ) * (quasiNode n k + s * (n : ℝ)⁻¹) - (k + 1 : ℕ) = s - 1 := by
    unfold quasiNode
    rw [Nat.cast_add]
    field_simp [hn0]
    ring
  have hs0 : 0 ≤ s := hs.1
  have habs : |s - 1| = 1 - s := by
    rw [abs_of_nonpos (by linarith [hs.2])]
    ring
  rw [quasiHat, harg, habs, sub_sub_self]
  exact max_eq_right hs0
private theorem quasiHat_cell_zero (n : ℕ) (hn : 0 < n) (k i : ℕ) (hk : k < n)
    (hi : i ≠ k) (hi' : i ≠ k + 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    quasiHat n i (quasiNode n k + s * (n : ℝ)⁻¹) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : (n : ℝ) * (quasiNode n k + s * (n : ℝ)⁻¹) = k + s := by
    unfold quasiNode
    field_simp [hn0]
  have hmax : 1 - |(n : ℝ) * (quasiNode n k + s * (n : ℝ)⁻¹) - i| ≤ 0 := by
    rw [hx]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : (1 : ℝ) ≤ (k + s) - i := by nlinarith [hs.1, hik]
      rw [abs_of_nonneg (by nlinarith)]
      linarith
    · have _hne : k + 1 ≠ i := hi'.symm
      have hik : (k : ℝ) + 2 ≤ i := by
        exact_mod_cast (by omega : k + 2 ≤ i)
      have : (1 : ℝ) ≤ i - (k + s) := by nlinarith [hs.2, hik]
      rw [abs_of_nonpos (by nlinarith)]
      linarith
  rw [quasiHat]
  exact max_eq_left hmax
private theorem quasiNodal_cell (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) (k : ℕ)
    (hk : k < n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    quasiNodal n c (quasiNode n k + s * (n : ℝ)⁻¹) =
      (1 - s) * c ⟨k, by omega⟩ + s * c ⟨k + 1, by omega⟩ := by
  classical
  let x := quasiNode n k + s * (n : ℝ)⁻¹
  let a : Fin (n + 1) := ⟨k, by omega⟩
  let b : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hne : a ≠ b := by
    intro h
    simp [a, b, Fin.ext_iff] at h
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), i ∉ ({a, b} : Finset _) →
      c i * quasiHat n i.1 x = 0 := by
    intro i _ hi
    have hik : i.1 ≠ k := by
      intro h
      exact hi (Finset.mem_insert.2 (Or.inl (Fin.ext h)))
    have hik' : i.1 ≠ k + 1 := by
      intro h
      exact hi (Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext h)))
    rw [quasiHat_cell_zero n hn k i.1 hk hik hik' hs, mul_zero]
  have hpair : ∑ i ∈ ({a, b} : Finset (Fin (n + 1))), c i * quasiHat n i.1 x =
      (1 - s) * c a + s * c b := by
    rw [Finset.sum_pair hne, quasiHat_left n hn k hk hs, quasiHat_right n hn k hk hs]
    ring
  have hsum := (Finset.sum_subset (Finset.subset_univ ({a, b} : Finset _)) hzero).symm
  simpa [quasiNodal, x, hpair] using hsum
private theorem quasiNodal_zero (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    quasiNodal n c 0 = c ⟨0, by omega⟩ := by
  have h0 : (0 : ℝ) = quasiNode n 0 + (0 : ℝ) * (n : ℝ)⁻¹ := by simp [quasiNode]
  rw [h0, quasiNodal_cell n hn c 0 hn (by simp : (0 : ℝ) ∈ Icc 0 1)]
  simp
private theorem measurable_quasiSlope (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Measurable (quasiSlope n c) := by
  unfold quasiSlope
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioo
private theorem abs_quasiSlope_le (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    |quasiSlope n c x| ≤
      ∑ k : Fin n, |(n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩)| := by
  unfold quasiSlope
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le (Finset.univ : Finset (Fin n)) _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Ioo (quasiNode n k.1) (quasiNode n (k.1 + 1))
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, abs_zero]
    exact abs_nonneg _
private theorem memLp_quasiSlope (n : ℕ) (c : Fin (n + 1) → ℝ) :
    MemLp (quasiSlope n c) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let C : ℝ := ∑ k : Fin n, |(n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine MemLp.of_bound (measurable_quasiSlope n c).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_quasiSlope_le n c x
private theorem intervalIntegrable_quasiSlope (n : ℕ) (c : Fin (n + 1) → ℝ)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q) :
    IntervalIntegrable (quasiSlope n c) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  have hsub : Ioo p q ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_le_of_lt hp.1 hx.1, lt_of_lt_of_le hx.2 hq.2⟩
  have hI : IntegrableOn (quasiSlope n c) (Ioo (0 : ℝ) 1) volume :=
    (memLp_quasiSlope n c).integrable fact_one_le_two_ennreal.out
  exact (hI.mono_set hsub).congr_set_ae Ioo_ae_eq_Ioc.symm
private theorem quasiSlope_of_mem_cell (n : ℕ) (c : Fin (n + 1) → ℝ) (k : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (quasiNode n k.1) (quasiNode n (k.1 + 1))) :
    quasiSlope n c x =
      (n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) := by
  unfold quasiSlope
  rw [Finset.sum_eq_single k]
  · rw [indicator_of_mem hx]
  · intro j _ hj
    apply indicator_of_notMem
    intro hjx
    have hn : 0 < (n : ℝ) := by exact_mod_cast Fin.pos k
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn.le
    have hne : j.1 ≠ k.1 := by
      intro h
      exact hj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : quasiNode n (j.1 + 1) ≤ quasiNode n k.1 := by
        unfold quasiNode
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hinv
      exact lt_irrefl x (lt_of_lt_of_le hjx.2 (hle.trans hx.1.le))
    · have hle : quasiNode n (k.1 + 1) ≤ quasiNode n j.1 := by
        unfold quasiNode
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hinv
      exact lt_irrefl x (lt_of_lt_of_le hx.2 (hle.trans hjx.1.le))
  · intro hk
    exact absurd (Finset.mem_univ k) hk
private theorem integral_quasiSlope_cell (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ)
    (k : Fin n) :
    ∫ x in quasiNode n k.1..quasiNode n (k.1 + 1), quasiSlope n c x =
      c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
  have hab : quasiNode n k.1 ≤ quasiNode n (k.1 + 1) := by
    unfold quasiNode
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ k.1))
      (inv_nonneg.2 (by exact_mod_cast hn.le))
  have heq : ∫ x in quasiNode n k.1..quasiNode n (k.1 + 1), quasiSlope n c x =
      ∫ x in quasiNode n k.1..quasiNode n (k.1 + 1),
        (n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) :=
    intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hab
      (fun x hx ↦ quasiSlope_of_mem_cell n c k hx)
  rw [heq, intervalIntegral.integral_const, smul_eq_mul, quasiNode_succ n k.1 hn,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
private theorem exists_cell (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin n, quasiNode n k.1 ≤ x ∧ x ≤ quasiNode n (k.1 + 1) := by
  by_cases hx1 : x = 1
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · rw [hx1]
      simp only [quasiNode]
      rw [mul_inv_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul]
      exact_mod_cast (Nat.sub_le n 1)
    · rw [hx1]
      simp only [quasiNode]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hn0]
      exact le_rfl
  · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hfloor : Nat.floor ((n : ℝ) * x) < n := by
      rw [Nat.floor_lt (mul_nonneg (by exact_mod_cast hn.le) hx.1)]
      calc (n : ℝ) * x < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hxlt (by exact_mod_cast hn)
        _ = n := mul_one _
    refine ⟨⟨Nat.floor ((n : ℝ) * x), hfloor⟩, ?_, ?_⟩
    · simp only [quasiNode]
      have hfl : (Nat.floor ((n : ℝ) * x) : ℝ) ≤ (n : ℝ) * x :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast hn.le : (0 : ℝ) ≤ n) hx.1)
      rw [mul_inv_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
      exact hfl.trans_eq (mul_comm _ _)
    · simp only [quasiNode]
      rw [le_mul_inv_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm,
        Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one ((n : ℝ) * x)).le
private theorem quasiNode_mem (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    quasiNode n k ∈ Icc (0 : ℝ) 1 := by
  constructor
  · unfold quasiNode
    positivity
  · unfold quasiNode
    rw [mul_inv_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul]
    exact_mod_cast hk
private theorem quasiNode_mono (n : ℕ) (hn : 0 < n) (k : ℕ) :
    quasiNode n k ≤ quasiNode n (k + 1) := by
  unfold quasiNode
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ k))
    (inv_nonneg.2 (by exact_mod_cast hn.le))
private theorem quasiNodal_eq_integral (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ)
    (t : Icc (0 : ℝ) 1) :
    quasiNodal n c t = quasiNodal n c 0 + ∫ s in (0 : ℝ)..(t : ℝ), quasiSlope n c s := by
  obtain ⟨k, hkt, htk⟩ := exists_cell n hn t.2
  set a : ℕ → ℝ := fun j ↦ quasiNode n j
  have hint (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q) :
      IntervalIntegrable (quasiSlope n c) volume p q :=
    intervalIntegrable_quasiSlope n c hp hq hpq
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := k.1)
    (f := quasiSlope n c) fun j hj ↦
      hint _ _ (quasiNode_mem n hn (by omega)) (quasiNode_mem n hn (by omega))
        (quasiNode_mono n hn j)
  have hcell : ∀ j ∈ Finset.range k.1,
      (∫ s in a j..a (j + 1), quasiSlope n c s) =
        coeffAt c (j + 1) - coeffAt c j := by
    intro j hj
    have hjn : j < n := by
      have hjr : j < k.1 := Finset.mem_range.mp hj
      omega
    simpa [a, coeffAt_of_lt c (by omega : j + 1 < n + 1),
      coeffAt_of_lt c (by omega : j < n + 1)] using
      integral_quasiSlope_cell n hn c ⟨j, hjn⟩
  have htel : ∑ j ∈ Finset.range k.1, ∫ s in a j..a (j + 1), quasiSlope n c s =
      c ⟨k.1, by omega⟩ - c ⟨0, by omega⟩ := by
    rw [Finset.sum_congr rfl hcell, sum_coeff_telescope c k.1 (by omega),
      coeffAt_of_lt, coeffAt_of_lt]
  have hfrom0 : ∫ s in (0 : ℝ)..a k.1, quasiSlope n c s =
      c ⟨k.1, by omega⟩ - c ⟨0, by omega⟩ := by
    have h0 : a 0 = 0 := by simp [a, quasiNode]
    rw [← h0]
    exact hsum.symm.trans htel
  have hpart : ∫ s in a k.1..(t : ℝ), quasiSlope n c s =
      ((n : ℝ) * t - k.1) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) := by
    have heq : ∫ s in a k.1..(t : ℝ), quasiSlope n c s =
        ∫ s in a k.1..(t : ℝ),
          (n : ℝ) * (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) :=
      intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hkt
        (fun x hx ↦ by
          have hx' : x ∈ Ioo (quasiNode n k.1) (quasiNode n (k.1 + 1)) := by
            refine ⟨?_, lt_of_lt_of_le hx.2 htk⟩
            simpa [a] using hx.1
          exact quasiSlope_of_mem_cell n c k hx')
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [a, quasiNode]
    field_simp [hn0]
  have h0k : (0 : ℝ) ≤ a k.1 := (quasiNode_mem n hn (by omega)).1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (a k.1) (by simp) (quasiNode_mem n hn (by omega)) h0k)
    (hint (a k.1) t (quasiNode_mem n hn (by omega)) t.2 hkt)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (t : ℝ) = a k.1 + ((n : ℝ) * t - k.1) * (n : ℝ)⁻¹ := by
    simp only [a, quasiNode]
    field_simp [hn0]
    ring
  have hsI : (n : ℝ) * (t : ℝ) - k.1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hkt' : (k.1 : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
        simp only [quasiNode] at hkt
        rw [mul_inv_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm] at hkt
        exact hkt
      linarith
    · have htk' : (n : ℝ) * (t : ℝ) ≤ (k.1 : ℝ) + 1 := by
        simp only [quasiNode] at htk
        rw [le_mul_inv_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm,
          Nat.cast_add, Nat.cast_one] at htk
        exact htk
      linarith
  have hL : quasiNodal n c (t : ℝ) =
      (1 - ((n : ℝ) * (t : ℝ) - k.1)) * c ⟨k.1, by omega⟩ +
        ((n : ℝ) * (t : ℝ) - k.1) * c ⟨k.1 + 1, by omega⟩ :=
    (congrArg (quasiNodal n c) hs).trans
      (quasiNodal_cell n hn c k.1 (by omega) hsI)
  rw [hL, quasiNodal_zero n hn c, ← hadd, hfrom0, hpart]
  ring
/-!
The dual moments are taken on the continuous representative. On each mesh cell they reproduce
affine functions, and the resulting hat function is the primitive of its piecewise-constant slope.
-/
private def quasiRep (u : W1p volume unitOpens 2) (t : ℝ) : ℝ :=
  W1p.intervalRepresentativeL zero_lt_one u (projIcc (0 : ℝ) 1 zero_le_one t)
private theorem continuous_quasiRep (u : W1p volume unitOpens 2) : Continuous (quasiRep u) :=
  W1p.continuous_intervalRepresentativeL_projIcc zero_lt_one u
private theorem quasiRep_add (u v : W1p volume unitOpens 2) (t : ℝ) :
    quasiRep (u + v) t = quasiRep u t + quasiRep v t := by
  simp [quasiRep, map_add, ContinuousMap.add_apply]
private theorem quasiRep_smul (r : ℝ) (u : W1p volume unitOpens 2) (t : ℝ) :
    quasiRep (r • u) t = r * quasiRep u t := by
  simp [quasiRep, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
private theorem quasiRep_ae (u : W1p volume unitOpens 2) :
    W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quasiRep u :=
  W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u
private theorem nodalPack (n : ℕ) (_hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    ∃ u : W1p volume unitOpens 2,
      (∀ t : Icc (0 : ℝ) 1, W1p.intervalRepresentativeL zero_lt_one u t =
        quasiNodal n c 0 + ∫ s in (0 : ℝ)..(t : ℝ), quasiSlope n c s) ∧
      W1p.gradient u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quasiSlope n c :=
  W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq (a := 0) (b := 1) (p := 2)
    zero_lt_one (t₀ := 0) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (quasiNodal n c 0)
    (memLp_quasiSlope n c)
private def nodalToW1p (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    W1p volume unitOpens 2 :=
  (nodalPack n hn c).choose
private theorem nodalToW1p_rep (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ)
    (t : Icc (0 : ℝ) 1) :
    W1p.intervalRepresentativeL zero_lt_one (nodalToW1p n hn c) t = quasiNodal n c (t : ℝ) := by
  unfold nodalToW1p
  rw [(nodalPack n hn c).choose_spec.1 t]
  exact (quasiNodal_eq_integral n hn c t).symm
private theorem gradient_nodalToW1p_ae (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    W1p.gradient (nodalToW1p n hn c) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quasiSlope n c :=
  (nodalPack n hn c).choose_spec.2
private theorem quasiRep_nodal (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    quasiRep (nodalToW1p n hn c) t = quasiNodal n c t := by
  rw [quasiRep, projIcc_of_mem zero_le_one ht, nodalToW1p_rep n hn c ⟨t, ht⟩]
private theorem value_nodalToW1p_ae (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) :
    W1p.value (nodalToW1p n hn c) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quasiNodal n c := by
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (nodalToW1p n hn c),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI),
    nodalToW1p_rep n hn c ⟨t, Ioo_subset_Icc_self htI⟩]
private theorem quasiNodal_add (n : ℕ) (c d : Fin (n + 1) → ℝ) (x : ℝ) :
    quasiNodal n (c + d) x = quasiNodal n c x + quasiNodal n d x := by
  simp [quasiNodal, Pi.add_apply, add_mul, Finset.sum_add_distrib]
private theorem quasiNodal_smul (n : ℕ) (r : ℝ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    quasiNodal n (r • c) x = r * quasiNodal n c x := by
  simp [quasiNodal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
private theorem nodalToW1p_add (n : ℕ) (hn : 0 < n) (c d : Fin (n + 1) → ℝ) :
    nodalToW1p n hn (c + d) = nodalToW1p n hn c + nodalToW1p n hn d := by
  apply W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  rw [map_add, ContinuousMap.add_apply, nodalToW1p_rep, nodalToW1p_rep, nodalToW1p_rep,
    quasiNodal_add]
private theorem nodalToW1p_smul (n : ℕ) (hn : 0 < n) (r : ℝ) (c : Fin (n + 1) → ℝ) :
    nodalToW1p n hn (r • c) = r • nodalToW1p n hn c := by
  apply W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  rw [map_smul, ContinuousMap.smul_apply, nodalToW1p_rep, nodalToW1p_rep, quasiNodal_smul,
    smul_eq_mul]
private def nodalToW1pₗ (n : ℕ) (hn : 0 < n) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] W1p volume unitOpens 2 where
  toFun := nodalToW1p n hn
  map_add' := nodalToW1p_add n hn
  map_smul' := nodalToW1p_smul n hn
private def quasiMoment (n : ℕ) (u : W1p volume unitOpens 2) (i : Fin (n + 1)) : ℝ :=
  if i.1 < n then
    ∫ s in (0 : ℝ)..1, (4 - 6 * s) * quasiRep u (((i.1 : ℝ) + s) * (n : ℝ)⁻¹)
  else
    ∫ s in (0 : ℝ)..1, (6 * s - 2) * quasiRep u (((n - 1 : ℕ) + s) * (n : ℝ)⁻¹)
private theorem integral_weight_rep_add {w φ : ℝ → ℝ} (hw : Continuous w) (hφ : Continuous φ)
    (u v : W1p volume unitOpens 2) :
    ∫ s in (0 : ℝ)..1, w s * quasiRep (u + v) (φ s) =
      (∫ s in (0 : ℝ)..1, w s * quasiRep u (φ s)) +
        ∫ s in (0 : ℝ)..1, w s * quasiRep v (φ s) := by
  have hsplit : ∀ s, w s * quasiRep (u + v) (φ s) =
      w s * quasiRep u (φ s) + w s * quasiRep v (φ s) := by
    intro s; rw [quasiRep_add]; ring
  have hcu : Continuous fun s ↦ w s * quasiRep u (φ s) :=
    hw.mul ((continuous_quasiRep u).comp hφ)
  have hcv : Continuous fun s ↦ w s * quasiRep v (φ s) :=
    hw.mul ((continuous_quasiRep v).comp hφ)
  rw [intervalIntegral.integral_congr (fun s _ ↦ hsplit s),
    intervalIntegral.integral_add (hcu.intervalIntegrable 0 1) (hcv.intervalIntegrable 0 1)]
private theorem integral_weight_rep_smul {w φ : ℝ → ℝ} (hw : Continuous w) (hφ : Continuous φ)
    (r : ℝ) (u : W1p volume unitOpens 2) :
    ∫ s in (0 : ℝ)..1, w s * quasiRep (r • u) (φ s) =
      r * ∫ s in (0 : ℝ)..1, w s * quasiRep u (φ s) := by
  have hsplit : ∀ s, w s * quasiRep (r • u) (φ s) = r * (w s * quasiRep u (φ s)) := by
    intro s; rw [quasiRep_smul]; ring
  rw [intervalIntegral.integral_congr (fun s _ ↦ hsplit s), intervalIntegral.integral_const_mul]
private theorem quasiMoment_add (n : ℕ) (u v : W1p volume unitOpens 2) (i : Fin (n + 1)) :
    quasiMoment n (u + v) i = quasiMoment n u i + quasiMoment n v i := by
  unfold quasiMoment
  split_ifs with hi
  · exact integral_weight_rep_add
      (continuous_const.sub (continuous_const.mul continuous_id))
      (((continuous_const.add continuous_id).mul continuous_const)) u v
  · exact integral_weight_rep_add
      ((continuous_const.mul continuous_id).sub continuous_const)
      (((continuous_const.add continuous_id).mul continuous_const)) u v
private theorem quasiMoment_smul (n : ℕ) (r : ℝ) (u : W1p volume unitOpens 2)
    (i : Fin (n + 1)) :
    quasiMoment n (r • u) i = r * quasiMoment n u i := by
  unfold quasiMoment
  split_ifs with hi
  · exact integral_weight_rep_smul
      (continuous_const.sub (continuous_const.mul continuous_id))
      (((continuous_const.add continuous_id).mul continuous_const)) r u
  · exact integral_weight_rep_smul
      ((continuous_const.mul continuous_id).sub continuous_const)
      (((continuous_const.add continuous_id).mul continuous_const)) r u
private def quasiMomentₗ (n : ℕ) (_hn : 0 < n) :
    W1p volume unitOpens 2 →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun u i := quasiMoment n u i
  map_add' u v := by ext i; exact quasiMoment_add n u v i
  map_smul' r u := by ext i; exact quasiMoment_smul n r u i
private theorem affine_image_mem (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    quasiNode n k + s * (n : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hh : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (by exact_mod_cast hn.le)
  constructor
  · unfold quasiNode; nlinarith [hs.1, hh]
  · have hkn : (k : ℝ) + s ≤ n := by
      have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
      nlinarith [hs.2, hk1]
    have hfac : (k : ℝ) * (n : ℝ)⁻¹ + s * (n : ℝ)⁻¹ =
        ((k : ℝ) + s) * (n : ℝ)⁻¹ := by ring
    rw [quasiNode, hfac, mul_inv_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul]
    exact hkn
private theorem phi_eq_node (n k : ℕ) (s : ℝ) :
    ((k : ℝ) + s) * (n : ℝ)⁻¹ = quasiNode n k + s * (n : ℝ)⁻¹ := by
  unfold quasiNode; ring
private theorem sq_five_four (a b : ℝ) : (5 * a + 4 * b) ^ 2 ≤ 100 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (5 * a - 2 * b)]
private theorem sq_integral_abs_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    (∫ x in a..b, |f x|) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  have hconst : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc a b)) := by
    rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
    right
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hfR : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    simpa [ENNReal.ofReal_ofNat] using hf
  have hconstR : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict (Ioc a b)) := by
    simpa [ENNReal.ofReal_ofNat] using hconst
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioc a b))
    Real.HolderConjugate.two_two hfR hconstR
  have habs : 0 ≤ ∫ x in a..b, |f x| :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ abs_nonneg _
  have hsqnonneg : 0 ≤ ∫ x in a..b, f x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ sq_nonneg _
  have hrewrite :
      ∫ x in a..b, |f x| ≤
        (∫ x in a..b, f x ^ 2) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ) := by
    have hleft : ∫ x, ‖f x‖ * ‖(1 : ℝ)‖ ∂volume.restrict (Ioc a b) = ∫ x in Ioc a b, |f x| := by
      simp [Real.norm_eq_abs, abs_one]
    have hfsq : ∫ x, ‖f x‖ ^ (2 : ℝ) ∂volume.restrict (Ioc a b) = ∫ x in Ioc a b, f x ^ 2 := by
      simp [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    have hone : ∫ x, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂volume.restrict (Ioc a b) = b - a := by
      trans ∫ (_ : ℝ), (1 : ℝ) ∂volume.restrict (Ioc a b)
      · refine integral_congr_ae ?_
        filter_upwards with x
        simp [Real.norm_eq_abs]
      · rw [integral_const, smul_eq_mul, mul_one]
        unfold Measure.real
        rw [Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
    rw [hleft, hfsq, hone] at hH
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hH
    exact hH
  have hpow := pow_le_pow_left₀ habs hrewrite 2
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsqnonneg,
    Real.sq_sqrt (sub_nonneg.2 hab), mul_comm] at hpow
  exact hpow
private theorem memLp_gradient_cell (u : W1p volume unitOpens 2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    MemLp (W1p.gradient u) 2 (volume.restrict (Ioc a b)) := by
  have hg : MemLp (W1p.gradient u) 2
      ((volume.restrict (Ioo (0 : ℝ) 1)).restrict (Ioc a b)) :=
    (Lp.memLp (W1p.gradient u)).restrict _
  rw [Measure.restrict_restrict measurableSet_Ioc] at hg
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simpa using measure_singleton (1 : ℝ)
  have hset : Ioc a b ∩ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc a b := by
    filter_upwards [hne] with x hx
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, ⟨lt_of_le_of_lt ha.1 h.1, lt_of_le_of_ne (h.2.trans hb.2) hx⟩⟩
  rwa [Measure.restrict_congr_set hset] at hg
private theorem intervalIntegrable_gradSq (u : W1p volume unitOpens 2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IntervalIntegrable (fun x ↦ (W1p.gradient u x) ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (memLp_gradient_cell u ha hb).integrable_sq
private def cellEnergy (n : ℕ) (u : W1p volume unitOpens 2) (k : ℕ) : ℝ :=
  ∫ x in quasiNode n k..quasiNode n (k + 1), (W1p.gradient u x) ^ 2
private theorem cellEnergy_nonneg (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) (k : ℕ) :
    0 ≤ cellEnergy n u k := by
  unfold cellEnergy
  exact intervalIntegral.integral_nonneg (quasiNode_mono n hn k) fun _ _ ↦ sq_nonneg _
private theorem sum_cellEnergy (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) :
    ∑ k ∈ Finset.range n, cellEnergy n u k = ‖W1p.gradient u‖ ^ 2 := by
  have hint : ∀ k < n, IntervalIntegrable (fun x ↦ (W1p.gradient u x) ^ 2) volume
      (quasiNode n k) (quasiNode n (k + 1)) := by
    intro k hk
    exact intervalIntegrable_gradSq u (quasiNode_mem n hn (by omega))
      (quasiNode_mem n hn (by omega)) (quasiNode_mono n hn k)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ quasiNode n k) (n := n)
    (f := fun x ↦ (W1p.gradient u x) ^ 2) hint
  have h0 : quasiNode n 0 = 0 := by simp [quasiNode]
  have h1 : quasiNode n n = 1 := by
    unfold quasiNode
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  rw [h0, h1] at hsum
  unfold cellEnergy
  rw [hsum, intervalIntegral.integral_of_le zero_le_one,
    (setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))).symm]
  have hsq : ∫ x in Ioo (0 : ℝ) 1, (W1p.gradient u x) ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, ‖W1p.gradient u x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards with x
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
private theorem sum_two_cells_le {n : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.range (n - 1), (f k + f (k + 1)) ≤ 2 * ∑ k ∈ Finset.range n, f k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Finset.sum_add_distrib]
  have hsub : Finset.range (n - 1) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub fun k _ _ ↦ hf k
  have h2 : ∑ k ∈ Finset.range (n - 1), f (k + 1) ≤ ∑ k ∈ Finset.range n, f k := by
    have hs : ∑ k ∈ Finset.range n, f k =
        f 0 + ∑ k ∈ Finset.range (n - 1), f (k + 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hs' := Finset.sum_range_succ' f (n - 1)
      rw [← hn1, add_comm] at hs'
      exact hs'
    linarith [hf 0]
  linarith
private theorem integral_gradient_eq_rep_sub (u : W1p volume unitOpens 2) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∫ r in p..q, W1p.gradient u r = quasiRep u q - quasiRep u p := by
  simpa [quasiRep, projIcc_of_mem zero_le_one hp, projIcc_of_mem zero_le_one hq] using
    W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u ⟨p, hp⟩ ⟨q, hq⟩
private theorem abs_rep_sub_on_cell (u : W1p volume unitOpens 2) {a b x y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |quasiRep u x - quasiRep u y| ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2) := by
  have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
  have hy0 : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha.1 hy.1, le_trans hy.2 hb.2⟩
  rw [← integral_gradient_eq_rep_sub u hy0 hx0]
  have habs : |∫ t in y..x, W1p.gradient u t| ≤
      ∫ t in min y x..max y x, |W1p.gradient u t| := by
    rcases le_total y x with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
      exact intervalIntegral.abs_integral_le_integral_abs hxy
    · rw [min_eq_right hyx, max_eq_left hyx, intervalIntegral.integral_symm, abs_neg]
      exact intervalIntegral.abs_integral_le_integral_abs hyx
  have hmono : ∫ t in min y x..max y x, |W1p.gradient u t| ≤
      ∫ t in a..b, |W1p.gradient u t| :=
    intervalIntegral.integral_mono_interval (le_min hy.1 hx.1) min_le_max
      (max_le hy.2 hx.2)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((W1p.intervalIntegrable_gradient u ha hb).abs)
  have hcs := sq_integral_abs_le hab (memLp_gradient_cell u ha hb)
  have hnn : 0 ≤ ∫ t in a..b, |W1p.gradient u t| :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ abs_nonneg _
  refine habs.trans (hmono.trans ?_)
  calc ∫ t in a..b, |W1p.gradient u t| =
        Real.sqrt ((∫ t in a..b, |W1p.gradient u t|) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnn]
    _ ≤ Real.sqrt ((b - a) * ∫ t in a..b, (W1p.gradient u t) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2) :=
          Real.sqrt_mul (sub_nonneg.2 hab) _
private theorem integral_weight_value_eq_rep {w : ℝ → ℝ}
    (u : W1p volume unitOpens 2) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    ∫ s in (0 : ℝ)..1, w s * W1p.value u (((k : ℝ) + s) * (n : ℝ)⁻¹) =
      ∫ s in (0 : ℝ)..1, w s * quasiRep u (((k : ℝ) + s) * (n : ℝ)⁻¹) := by
  let φ : ℝ → ℝ := fun s ↦ ((k : ℝ) + s) * (n : ℝ)⁻¹
  have hφ : QuasiMeasurePreserving φ volume volume := by
    refine QuasiMeasurePreserving.congr
      ((measurePreserving_add_left volume (quasiNode n k)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume
          (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0))))
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Function.comp_apply, smul_eq_mul, mul_comm]
    exact (phi_eq_node n k s).symm
  have hbad : volume ({x | W1p.value u x ≠ quasiRep u x} ∩ Ioo (0 : ℝ) 1) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioo]
    exact ae_iff.mp (quasiRep_ae u)
  have hpre := hφ.preimage_null hbad
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    refine ⟨mul_pos (add_pos_of_nonneg_of_pos (by exact_mod_cast Nat.zero_le k) hs.1)
        (inv_pos.2 (by exact_mod_cast hn)), ?_⟩
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hlt : (k : ℝ) + s < n := by linarith [hs.2, hk1]
    calc φ s < (n : ℝ) * (n : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_right hlt (inv_pos.2 (by exact_mod_cast hn))
      _ = 1 := mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  have hsub : Ioc (0 : ℝ) 1 ∩ {s | W1p.value u (φ s) ≠ quasiRep u (φ s)} ⊆
      {(1 : ℝ)} ∪ φ ⁻¹' ({x | W1p.value u x ≠ quasiRep u x} ∩ Ioo (0 : ℝ) 1) := by
    intro s hs
    by_cases h1 : s = 1
    · exact Or.inl h1
    · exact Or.inr ⟨hs.2, hmem s ⟨hs.1.1, lt_of_le_of_ne hs.1.2 h1⟩⟩
  have hnull := measure_mono_null hsub (measure_union_null (by simp) hpre)
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  have hae : ∀ᵐ s, s ∈ Ioc (0 : ℝ) 1 → W1p.value u (φ s) = quasiRep u (φ s) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro s hs
    simp only [Set.mem_setOf_eq, not_imp] at hs
    exact ⟨hs.1, hs.2⟩
  filter_upwards [hae] with s hs
  intro hsI
  rw [hs hsI]
private theorem quasiMoment_value (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2)
    (i : Fin (n + 1)) :
    quasiMoment n u i =
      if i.1 < n then
        ∫ s in (0 : ℝ)..1, (4 - 6 * s) * W1p.value u (((i.1 : ℝ) + s) * (n : ℝ)⁻¹)
      else ∫ s in (0 : ℝ)..1,
        (6 * s - 2) * W1p.value u (((n - 1 : ℕ) + s) * (n : ℝ)⁻¹) := by
  unfold quasiMoment
  split_ifs with hi
  · exact (integral_weight_value_eq_rep u n hn i.1 hi).symm
  · exact (integral_weight_value_eq_rep u n hn (n - 1) (by omega)).symm
private theorem quasiMoment_nodal (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : quasiMoment n (nodalToW1p n hn c) i = c i := by
  unfold quasiMoment
  by_cases hi : i.1 < n
  · rw [if_pos hi]
    have hfun : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
        quasiRep (nodalToW1p n hn c) (((i.1 : ℝ) + s) * (n : ℝ)⁻¹) =
          (1 - s) * c ⟨i.1, by omega⟩ + s * c ⟨i.1 + 1, by omega⟩ := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hs
      rw [phi_eq_node, quasiRep_nodal n hn c (affine_image_mem n hn i.1 hi hs')]
      exact quasiNodal_cell n hn c i.1 hi hs'
    have hintegrand : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
        (4 - 6 * s) * quasiRep (nodalToW1p n hn c) (((i.1 : ℝ) + s) * (n : ℝ)⁻¹) =
          (4 - 6 * s) * ((1 - s) * c ⟨i.1, by omega⟩ + s * c ⟨i.1 + 1, by omega⟩) := by
      intro s hs
      rw [hfun s hs]
    rw [intervalIntegral.integral_congr hintegrand, integral_affine_leftMoment]
  · rw [if_neg hi]
    have hi' : i.1 = n := by have := i.2; omega
    have hk : n - 1 < n := by omega
    have hfun : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
        quasiRep (nodalToW1p n hn c) (((n - 1 : ℕ) + s) * (n : ℝ)⁻¹) =
          (1 - s) * c ⟨n - 1, by omega⟩ + s * c ⟨n, by omega⟩ := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hs
      rw [phi_eq_node, quasiRep_nodal n hn c (affine_image_mem n hn (n - 1) hk hs')]
      have hcell := quasiNodal_cell n hn c (n - 1) hk hs'
      have hc : c ⟨(n - 1) + 1, by omega⟩ = c ⟨n, by omega⟩ :=
        congrArg c (Fin.ext (Nat.sub_add_cancel (by omega)))
      rw [hc] at hcell
      exact hcell
    have hintegrand : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
        (6 * s - 2) * quasiRep (nodalToW1p n hn c) (((n - 1 : ℕ) + s) * (n : ℝ)⁻¹) =
          (6 * s - 2) * ((1 - s) * c ⟨n - 1, by omega⟩ + s * c ⟨n, by omega⟩) := by
      intro s hs
      rw [hfun s hs]
    rw [intervalIntegral.integral_congr hintegrand, integral_affine_rightMoment]
    exact congrArg c (Fin.ext hi'.symm)
private theorem continuous_quasiNodal (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Continuous (quasiNodal n c) := by
  unfold quasiNodal quasiHat
  refine continuous_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
    continuous_const.mul ?_
  have habs : Continuous fun x : ℝ ↦ |(n : ℝ) * x - (i.1 : ℝ)| :=
    (((continuous_const.mul continuous_id).sub continuous_const).abs)
  exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).max
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub habs)
private theorem quasiNodal_on_cell (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → ℝ) (k : ℕ)
    (hk : k < n) {x : ℝ} (hx : x ∈ Icc (quasiNode n k) (quasiNode n (k + 1))) :
    ∃ s ∈ Icc (0 : ℝ) 1, x = quasiNode n k + s * (n : ℝ)⁻¹ ∧
      quasiNodal n c x = (1 - s) * c ⟨k, by omega⟩ + s * c ⟨k + 1, by omega⟩ := by
  have hsI : (n : ℝ) * x - k ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hleft := hx.1
      unfold quasiNode at hleft
      rw [mul_inv_le_iff₀ (by exact_mod_cast hn), mul_comm] at hleft
      linarith
    · have hright := hx.2
      unfold quasiNode at hright
      rw [le_mul_inv_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm,
        Nat.cast_add, Nat.cast_one] at hright
      linarith
  have hxeq : x = quasiNode n k + ((n : ℝ) * x - k) * (n : ℝ)⁻¹ := by
    unfold quasiNode
    field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
    ring
  refine ⟨(n : ℝ) * x - k, hsI, hxeq, ?_⟩
  exact (congrArg (quasiNodal n c) hxeq).trans (quasiNodal_cell n hn c k hk hsI)
private theorem abs_weighted_osc (u : W1p volume unitOpens 2) {w : ℝ → ℝ} (hw : Continuous w)
    (hw1 : ∫ s in (0 : ℝ)..1, w s = 1) (hw4 : ∀ s ∈ Icc (0 : ℝ) 1, |w s| ≤ 4) {a b z : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hz : z ∈ Icc a b) :
    |(∫ s in (0 : ℝ)..1, w s * quasiRep u (a + s * (b - a))) - quasiRep u z| ≤
      4 * Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2) := by
  let φ : ℝ → ℝ := fun s ↦ a + s * (b - a)
  have hφ : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc a b := by
    intro s hs; constructor <;> nlinarith [hs.1, hs.2, hab]
  have hf : Continuous fun s ↦ w s * quasiRep u (φ s) :=
    hw.mul ((continuous_quasiRep u).comp hφ)
  have hwc : Continuous fun s ↦ w s * quasiRep u z := hw.mul continuous_const
  have hg : Continuous fun _ : ℝ ↦ quasiRep u z := continuous_const
  have hconstI : ∫ s in (0 : ℝ)..1, quasiRep u z = quasiRep u z := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hsub1 := intervalIntegral.integral_sub (μ := volume)
    (f := fun s : ℝ ↦ w s * quasiRep u (φ s))
    (g := fun _ : ℝ ↦ quasiRep u z)
    (hf.intervalIntegrable (μ := volume) 0 1)
    (hg.intervalIntegrable (μ := volume) 0 1)
  rw [← hconstI, ← hsub1]
  have hid : ∫ s in (0 : ℝ)..1, w s * quasiRep u (φ s) - quasiRep u z =
      ∫ s in (0 : ℝ)..1, w s * (quasiRep u (φ s) - quasiRep u z) := by
    have hmul : ∫ s in (0 : ℝ)..1, w s * quasiRep u z = quasiRep u z := by
      rw [intervalIntegral.integral_mul_const, hw1, one_mul]
    have hsub2 := intervalIntegral.integral_sub (μ := volume)
      (f := fun s : ℝ ↦ w s * quasiRep u (φ s))
      (g := fun s : ℝ ↦ w s * quasiRep u z)
      (hf.intervalIntegrable (μ := volume) 0 1)
      (hwc.intervalIntegrable (μ := volume) 0 1)
    have hpoint : ∀ s : ℝ, w s * quasiRep u (φ s) - w s * quasiRep u z =
        w s * (quasiRep u (φ s) - quasiRep u z) := by
      intro s
      ring
    have hL : ∫ s in (0 : ℝ)..1, w s * quasiRep u (φ s) - quasiRep u z =
        ∫ s in (0 : ℝ)..1, w s * quasiRep u (φ s) - w s * quasiRep u z := by
      rw [hsub1, hconstI]
      nth_rw 1 [← hmul]
      exact hsub2.symm
    rw [hL]
    exact intervalIntegral.integral_congr fun s _ ↦ hpoint s
  rw [hid]
  have hC : ∀ s ∈ Ι (0 : ℝ) 1,
      ‖w s * (quasiRep u (φ s) - quasiRep u z)‖ ≤
        4 * Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs
    have hrep := abs_rep_sub_on_cell u ha hb hab (hseg s hs') hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |w s| * |quasiRep u (φ s) - quasiRep u z|
        ≤ 4 * |quasiRep u (φ s) - quasiRep u z| :=
          mul_le_mul_of_nonneg_right (hw4 s hs') (abs_nonneg _)
      _ ≤ 4 * (Real.sqrt (b - a) *
          Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hrep (by norm_num)
      _ = 4 * Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (W1p.gradient u t) ^ 2) := by
          ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  exact hle
private theorem abs_leftMoment_sub (u : W1p volume unitOpens 2) (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k < n) {z : ℝ} (hz : z ∈ Icc (quasiNode n k) (quasiNode n (k + 1))) :
    |quasiMoment n u ⟨k, by omega⟩ - quasiRep u z| ≤
      4 * Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt (cellEnergy n u k) := by
  have hlen := quasiNode_succ n k hn
  unfold quasiMoment cellEnergy
  rw [if_pos hk]
  have hw : Continuous fun s : ℝ ↦ 4 - 6 * s := by
    fun_prop
  have hosc := abs_weighted_osc (w := fun s : ℝ ↦ 4 - 6 * s) u hw
    integral_leftWeight_const abs_leftWeight_le
    (quasiNode_mem n hn (by omega)) (quasiNode_mem n hn (by omega))
    (quasiNode_mono n hn k) hz
  rw [hlen] at hosc
  have hintegrand : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
      (4 - 6 * s) * quasiRep u (quasiNode n k + s * (n : ℝ)⁻¹) =
        (4 - 6 * s) * quasiRep u (((k : ℝ) + s) * (n : ℝ)⁻¹) := by
    intro s _
    exact congrArg (fun t ↦ (4 - 6 * s) * quasiRep u t) (phi_eq_node n k s).symm
  rw [intervalIntegral.integral_congr hintegrand] at hosc
  exact hosc
private theorem abs_rightMoment_sub (u : W1p volume unitOpens 2) (n : ℕ) (hn : 0 < n) {z : ℝ}
    (hz : z ∈ Icc (quasiNode n (n - 1)) (quasiNode n n)) :
    |quasiMoment n u ⟨n, by omega⟩ - quasiRep u z| ≤
      4 * Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt (cellEnergy n u (n - 1)) := by
  have hsucc : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  have hlen' : quasiNode n n - quasiNode n (n - 1) = (n : ℝ)⁻¹ := by
    simpa [hsucc] using quasiNode_succ n (n - 1) hn
  unfold quasiMoment cellEnergy
  rw [if_neg (by omega : ¬ n < n), hsucc]
  have hw : Continuous fun s : ℝ ↦ 6 * s - 2 := by
    fun_prop
  have hbnd : quasiNode n (n - 1) ≤ quasiNode n n := by
    simpa [hsucc] using quasiNode_mono n hn (n - 1)
  have hosc := abs_weighted_osc (w := fun s : ℝ ↦ 6 * s - 2) u hw
    integral_rightWeight_const abs_rightWeight_le
    (quasiNode_mem n hn (by omega)) (quasiNode_mem n hn (le_rfl : n ≤ n)) hbnd hz
  rw [hlen'] at hosc
  have hintegrand : ∀ s : ℝ, s ∈ [[(0 : ℝ), 1]] →
      (6 * s - 2) * quasiRep u (quasiNode n (n - 1) + s * (n : ℝ)⁻¹) =
        (6 * s - 2) * quasiRep u (((n - 1 : ℕ) + s) * (n : ℝ)⁻¹) := by
    intro s _
    exact congrArg (fun t ↦ (6 * s - 2) * quasiRep u t)
      (phi_eq_node n (n - 1) s).symm
  rw [intervalIntegral.integral_congr hintegrand] at hosc
  exact hosc
private def patchEnergy (n : ℕ) (u : W1p volume unitOpens 2) (k : ℕ) : ℝ :=
  cellEnergy n u k + if k + 1 < n then cellEnergy n u (k + 1) else 0
private def patchRoot (n : ℕ) (u : W1p volume unitOpens 2) (k : ℕ) : ℝ :=
  if k + 1 < n then
    5 * Real.sqrt (cellEnergy n u k) + 4 * Real.sqrt (cellEnergy n u (k + 1))
  else 8 * Real.sqrt (cellEnergy n u k)
private theorem patchRoot_sq (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) (k : ℕ) :
    patchRoot n u k ^ 2 ≤ 100 * patchEnergy n u k := by
  unfold patchRoot patchEnergy
  split_ifs with hk
  · have h5 := sq_five_four (Real.sqrt (cellEnergy n u k))
      (Real.sqrt (cellEnergy n u (k + 1)))
    rw [Real.sq_sqrt (cellEnergy_nonneg n hn u k),
      Real.sq_sqrt (cellEnergy_nonneg n hn u (k + 1))] at h5
    simpa [hk] using h5
  · have hnn := cellEnergy_nonneg n hn u k
    have h64 : (8 : ℝ) ^ 2 ≤ 100 := by norm_num
    have h8 : (8 * Real.sqrt (cellEnergy n u k)) ^ 2 ≤ 100 * cellEnergy n u k := by
      rw [mul_pow, Real.sq_sqrt hnn]
      exact mul_le_mul_of_nonneg_right h64 hnn
    simpa [add_zero] using h8
private theorem deviation_le (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) (k : ℕ)
    (hk : k < n) {x : ℝ} (hx : x ∈ Icc (quasiNode n k) (quasiNode n (k + 1))) :
    |quasiRep u x - quasiNodal n (fun i ↦ quasiMoment n u i) x| ≤
      Real.sqrt ((n : ℝ)⁻¹) * patchRoot n u k ∧
    |quasiMoment n u ⟨k + 1, by omega⟩ - quasiMoment n u ⟨k, by omega⟩| ≤
      Real.sqrt ((n : ℝ)⁻¹) * patchRoot n u k := by
  set c := fun i ↦ quasiMoment n u i
  set ρ := quasiRep u
  set h := (n : ℝ)⁻¹
  have hnode0 : quasiNode n k ∈ Icc (quasiNode n k) (quasiNode n (k + 1)) :=
    ⟨le_rfl, quasiNode_mono n hn k⟩
  have hnode1 : quasiNode n (k + 1) ∈ Icc (quasiNode n k) (quasiNode n (k + 1)) :=
    ⟨quasiNode_mono n hn k, le_rfl⟩
  have hoscx := abs_rep_sub_on_cell u (quasiNode_mem n hn (by omega))
    (quasiNode_mem n hn (by omega)) (quasiNode_mono n hn k) hx hnode1
  have hosc0 := abs_rep_sub_on_cell u (quasiNode_mem n hn (by omega))
    (quasiNode_mem n hn (by omega)) (quasiNode_mono n hn k) hnode0 hnode1
  have hlen := quasiNode_succ n k hn
  rw [hlen] at hoscx hosc0
  obtain ⟨s, hs, -, hQ⟩ := quasiNodal_on_cell n hn c k hk hx
  have hconv : |ρ x - quasiNodal n c x| ≤ |c ⟨k, by omega⟩ - ρ x| +
      |c ⟨k + 1, by omega⟩ - ρ x| := by
    rw [abs_sub_comm, hQ]
    have hlin : (1 - s) * c ⟨k, by omega⟩ + s * c ⟨k + 1, by omega⟩ - ρ x =
        (1 - s) * (c ⟨k, by omega⟩ - ρ x) + s * (c ⟨k + 1, by omega⟩ - ρ x) := by ring
    calc |(1 - s) * c ⟨k, by omega⟩ + s * c ⟨k + 1, by omega⟩ - ρ x|
        = |(1 - s) * (c ⟨k, by omega⟩ - ρ x) +
            s * (c ⟨k + 1, by omega⟩ - ρ x)| := by rw [hlin]
      _ ≤ |(1 - s) * (c ⟨k, by omega⟩ - ρ x)| +
            |s * (c ⟨k + 1, by omega⟩ - ρ x)| := abs_add_le _ _
      _ = (1 - s) * |c ⟨k, by omega⟩ - ρ x| + s * |c ⟨k + 1, by omega⟩ - ρ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
      _ ≤ |c ⟨k, by omega⟩ - ρ x| + |c ⟨k + 1, by omega⟩ - ρ x| := by
          nlinarith [abs_nonneg (c ⟨k, by omega⟩ - ρ x),
            abs_nonneg (c ⟨k + 1, by omega⟩ - ρ x), hs.1, hs.2]
  have hck := abs_leftMoment_sub u n hn k hk hx
  have hck0 := abs_leftMoment_sub u n hn k hk hnode0
  by_cases hk1 : k + 1 < n
  · have hnext : quasiNode n (k + 1) ∈
        Icc (quasiNode n (k + 1)) (quasiNode n (k + 2)) :=
      ⟨le_rfl, quasiNode_mono n hn (k + 1)⟩
    have hc1 := abs_leftMoment_sub u n hn (k + 1) hk1 hnext
    have hfar : |c ⟨k + 1, by omega⟩ - ρ x| ≤
        4 * Real.sqrt h * Real.sqrt (cellEnergy n u (k + 1)) +
          Real.sqrt h * Real.sqrt (cellEnergy n u k) := by
      calc |c ⟨k + 1, by omega⟩ - ρ x|
          ≤ |c ⟨k + 1, by omega⟩ - ρ (quasiNode n (k + 1))| +
              |ρ (quasiNode n (k + 1)) - ρ x| := abs_sub_le _ _ _
        _ ≤ 4 * Real.sqrt h * Real.sqrt (cellEnergy n u (k + 1)) +
              Real.sqrt h * Real.sqrt (cellEnergy n u k) := by
            rw [abs_sub_comm (ρ (quasiNode n (k + 1))) (ρ x)]
            exact add_le_add hc1 hoscx
    have herr : |ρ x - quasiNodal n c x| ≤ Real.sqrt h * patchRoot n u k := by
      unfold patchRoot
      rw [if_pos hk1]
      exact (hconv.trans (add_le_add hck hfar)).trans_eq (by ring)
    have hΔ : |c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩| ≤
        Real.sqrt h * patchRoot n u k := by
      unfold patchRoot
      rw [if_pos hk1]
      calc |c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩|
          ≤ |c ⟨k + 1, by omega⟩ - ρ (quasiNode n (k + 1))| +
              (|ρ (quasiNode n (k + 1)) - ρ (quasiNode n k)| +
                |ρ (quasiNode n k) - c ⟨k, by omega⟩|) := by
            have h1 := abs_sub_le (c ⟨k + 1, by omega⟩) (ρ (quasiNode n (k + 1)))
              (c ⟨k, by omega⟩)
            have h2 := abs_sub_le (ρ (quasiNode n (k + 1))) (ρ (quasiNode n k))
              (c ⟨k, by omega⟩)
            have hstep :
                |c ⟨k + 1, by omega⟩ - ρ (quasiNode n (k + 1))| +
                  |ρ (quasiNode n (k + 1)) - c ⟨k, by omega⟩| ≤
                |c ⟨k + 1, by omega⟩ - ρ (quasiNode n (k + 1))| +
                  (|ρ (quasiNode n (k + 1)) - ρ (quasiNode n k)| +
                    |ρ (quasiNode n k) - c ⟨k, by omega⟩|) :=
              add_le_add_right h2 (|c ⟨k + 1, by omega⟩ - ρ (quasiNode n (k + 1))|)
            exact h1.trans hstep
        _ ≤ 4 * Real.sqrt h * Real.sqrt (cellEnergy n u (k + 1)) +
              (Real.sqrt h * Real.sqrt (cellEnergy n u k) +
                4 * Real.sqrt h * Real.sqrt (cellEnergy n u k)) := by
            rw [abs_sub_comm (ρ (quasiNode n k)) (c ⟨k, by omega⟩)]
            exact add_le_add hc1 (add_le_add (by
              rw [abs_sub_comm]
              exact hosc0) hck0)
        _ = Real.sqrt h * (5 * Real.sqrt (cellEnergy n u k) +
              4 * Real.sqrt (cellEnergy n u (k + 1))) := by ring
    exact ⟨herr, hΔ⟩
  · have hlast : k = n - 1 := by omega
    have hk' : k + 1 = n := by omega
    have hx' : x ∈ Icc (quasiNode n (n - 1)) (quasiNode n n) := by
      have hL : quasiNode n k = quasiNode n (n - 1) := congrArg (quasiNode n) hlast
      have hR : quasiNode n (k + 1) = quasiNode n n := congrArg (quasiNode n) hk'
      rw [← hL, ← hR]
      exact hx
    have hcn := abs_rightMoment_sub u n hn hx'
    have hcell : cellEnergy n u k = cellEnergy n u (n - 1) := by rw [hlast]
    have hc : c ⟨k + 1, by omega⟩ = c ⟨n, by omega⟩ := congrArg c (Fin.ext hk')
    have hck' : |c ⟨k, by omega⟩ - ρ x| ≤
        4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) := by
      rw [← hcell]
      simpa only [c, ρ, h] using hck
    have hcn' : |c ⟨n, by omega⟩ - ρ x| ≤
        4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) := by
      simpa only [c, ρ, h] using hcn
    have hpatch : patchRoot n u k =
        8 * Real.sqrt (cellEnergy n u (n - 1)) := by
      unfold patchRoot
      rw [if_neg hk1, hcell]
    have herr : |ρ x - quasiNodal n c x| ≤ Real.sqrt h * patchRoot n u k := by
      rw [hc] at hconv
      calc |ρ x - quasiNodal n c x|
          ≤ |c ⟨k, by omega⟩ - ρ x| + |c ⟨n, by omega⟩ - ρ x| := hconv
        _ ≤ 4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) +
            4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) :=
            add_le_add hck' hcn'
        _ = Real.sqrt h * (8 * Real.sqrt (cellEnergy n u (n - 1))) := by ring
        _ = Real.sqrt h * patchRoot n u k := by rw [hpatch]
    have hΔ : |c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩| ≤
        Real.sqrt h * patchRoot n u k := by
      rw [hc]
      calc |c ⟨n, by omega⟩ - c ⟨k, by omega⟩|
          ≤ |c ⟨n, by omega⟩ - ρ x| + |ρ x - c ⟨k, by omega⟩| :=
            abs_sub_le _ (ρ x) _
        _ ≤ 4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) +
            4 * Real.sqrt h * Real.sqrt (cellEnergy n u (n - 1)) := by
            rw [abs_sub_comm (ρ x) (c ⟨k, by omega⟩)]
            exact add_le_add hcn' hck'
        _ = Real.sqrt h * (8 * Real.sqrt (cellEnergy n u (n - 1))) := by ring
        _ = Real.sqrt h * patchRoot n u k := by rw [hpatch]
    exact ⟨herr, hΔ⟩
private theorem integral_sq_le_const {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hpt : ∀ x ∈ Icc a b, |f x| ≤ C) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) * C ^ 2 := by
  have hint := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hf.pow 2).intervalIntegrable (μ := volume) a b)
    ((continuous_const : Continuous fun _ : ℝ ↦ C ^ 2).intervalIntegrable
      (μ := volume) a b) fun x hx ↦ by
      have hfx : f x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg (f x)) (hpt x hx) 2
      simpa [Pi.pow_apply] using hfx
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hint
private theorem integral_quasiSlope_sq_cell (n : ℕ) (hn : 0 < n)
    (c : Fin (n + 1) → ℝ) (k : ℕ) (hk : k < n) :
    ∫ x in quasiNode n k..quasiNode n (k + 1), quasiSlope n c x ^ 2 =
      (n : ℝ) * (c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩) ^ 2 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le (quasiNode_mono n hn k)
      (fun x hx ↦ by rw [quasiSlope_of_mem_cell n c ⟨k, hk⟩ hx]),
    intervalIntegral.integral_const, smul_eq_mul, quasiNode_succ n k hn]
  field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
private theorem intervalIntegrable_quasiSlope_sq (n : ℕ) (c : Fin (n + 1) → ℝ) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q) :
    IntervalIntegrable (fun x ↦ quasiSlope n c x ^ 2) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  have hsub : Ioo p q ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨lt_of_le_of_lt hp.1 hx.1, lt_of_lt_of_le hx.2 hq.2⟩
  have hI : IntegrableOn (fun x ↦ quasiSlope n c x ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (memLp_quasiSlope n c).integrable_sq
  exact (hI.mono_set hsub).congr_set_ae Ioo_ae_eq_Ioc.symm
private theorem patch_sum_le (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) :
    ∑ k ∈ Finset.range n, patchEnergy n u k ≤ 3 * ‖W1p.gradient u‖ ^ 2 := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hsplit := Finset.sum_range_succ (fun k ↦ patchEnergy n u k) (n - 1)
  rw [← hn1] at hsplit
  rw [hsplit]
  unfold patchEnergy
  have hinter : ∑ k ∈ Finset.range (n - 1),
      (cellEnergy n u k + if k + 1 < n then cellEnergy n u (k + 1) else 0) =
      ∑ k ∈ Finset.range (n - 1), (cellEnergy n u k + cellEnergy n u (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 := Finset.mem_range.mp hk
    rw [if_pos (by omega)]
  rw [hinter, if_neg (by omega : ¬ (n - 1) + 1 < n), add_zero]
  have htwo := sum_two_cells_le (n := n) (fun k ↦ cellEnergy_nonneg n hn u k)
  have hlast : cellEnergy n u (n - 1) ≤ ∑ k ∈ Finset.range n, cellEnergy n u k :=
    Finset.single_le_sum (fun k _ ↦ cellEnergy_nonneg n hn u k)
      (Finset.mem_range.mpr (by omega : n - 1 < n))
  rw [sum_cellEnergy n hn u] at htwo hlast
  linarith
private theorem cell_sq_bounds (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2)
    (k : ℕ) (hk : k < n) :
    (∫ x in quasiNode n k..quasiNode n (k + 1),
        (quasiRep u x - quasiNodal n (fun i ↦ quasiMoment n u i) x) ^ 2) ≤
      100 * (n : ℝ)⁻¹ ^ 2 * patchEnergy n u k ∧
    (∫ x in quasiNode n k..quasiNode n (k + 1),
        (quasiSlope n (fun i ↦ quasiMoment n u i) x) ^ 2) ≤
      100 * patchEnergy n u k := by
  set c := fun i ↦ quasiMoment n u i
  set h := (n : ℝ)⁻¹
  have hab := quasiNode_mono n hn k
  have hlen := quasiNode_succ n k hn
  have hdev {x : ℝ} (hx : x ∈ Icc (quasiNode n k) (quasiNode n (k + 1))) :=
    deviation_le n hn u k hk hx
  have herr := integral_sq_le_const hab
    ((continuous_quasiRep u).sub (continuous_quasiNodal n c)) fun x hx ↦ (hdev hx).1
  have hM := patchRoot_sq n hn u k
  refine ⟨?_, ?_⟩
  · refine herr.trans ?_
    rw [hlen]
    calc h * (Real.sqrt h * patchRoot n u k) ^ 2 = h ^ 2 * patchRoot n u k ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (by exact_mod_cast hn.le))]; ring
      _ ≤ h ^ 2 * (100 * patchEnergy n u k) := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
      _ = 100 * h ^ 2 * patchEnergy n u k := by ring
  · rw [integral_quasiSlope_sq_cell n hn c k hk]
    have hΔsq : (c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩) ^ 2 ≤
        h * patchRoot n u k ^ 2 := by
      have h0 : 0 ≤ h := inv_nonneg.2 (by exact_mod_cast hn.le : (0 : ℝ) ≤ n)
      rw [← sq_abs, ← Real.sq_sqrt h0, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdev ⟨le_rfl, hab⟩).2 2
    calc (n : ℝ) * (c ⟨k + 1, by omega⟩ - c ⟨k, by omega⟩) ^ 2
        ≤ (n : ℝ) * (h * patchRoot n u k ^ 2) :=
          mul_le_mul_of_nonneg_left hΔsq (by exact_mod_cast hn.le)
      _ = patchRoot n u k ^ 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
      _ ≤ 100 * patchEnergy n u k := hM
private theorem integral_01_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    (setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))).symm]
private theorem integral_01_le_patch (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2)
    {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k < n, IntervalIntegrable f volume (quasiNode n k) (quasiNode n (k + 1)))
    (hcell : ∀ k < n, ∫ x in quasiNode n k..quasiNode n (k + 1), f x ≤
      A * patchEnergy n u k) :
    ∫ x in (0 : ℝ)..1, f x ≤ A * (3 * ‖W1p.gradient u‖ ^ 2) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ quasiNode n k) (n := n) hf
  have h0 : quasiNode n 0 = 0 := by simp [quasiNode]
  have h1 : quasiNode n n = 1 := by
    unfold quasiNode; exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  rw [h0, h1] at hsum
  rw [← hsum]
  refine (Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_range.mp hk)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (patch_sum_le n hn u) hA
private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  simpa [abs_of_nonneg ha, abs_of_nonneg hb] using (sq_le_sq).mp h
private theorem norm_bounds (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) :
    ‖W1p.value (u - nodalToW1p n hn fun i ↦ quasiMoment n u i)‖ ≤
      20 * (n : ℝ)⁻¹ * ‖W1p.gradient u‖ ∧
    ‖W1p.gradient (nodalToW1p n hn fun i ↦ quasiMoment n u i)‖ ≤
      20 * ‖W1p.gradient u‖ := by
  set c := fun i ↦ quasiMoment n u i
  set v := nodalToW1p n hn c
  set h := (n : ℝ)⁻¹
  set g := ‖W1p.gradient u‖
  have herr : ‖W1p.value (u - v)‖ ^ 2 ≤ 300 * h ^ 2 * g ^ 2 := by
    have hI := integral_01_le_patch n hn u (A := 100 * h ^ 2) (by positivity)
      (fun k _ ↦ ((continuous_quasiRep u).sub (continuous_quasiNodal n c)).pow 2
        |>.intervalIntegrable (quasiNode n k) (quasiNode n (k + 1)))
      (fun k hk ↦ (cell_sq_bounds n hn u k hk).1)
    rw [integral_01_eq_Ioo] at hI
    have hpi : ((quasiRep u - quasiNodal n c) ^ 2) =
        fun x ↦ (quasiRep u x - quasiNodal n c x) ^ 2 := by
      funext x
      simp [Pi.sub_apply, Pi.pow_apply]
    rw [hpi] at hI
    have hid : ∫ x in Ioo (0 : ℝ) 1, (quasiRep u x - quasiNodal n c x) ^ 2 =
        ‖W1p.value (u - v)‖ ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      refine integral_congr_ae ?_
      filter_upwards [quasiRep_ae u, value_nodalToW1p_ae n hn c, W1p.value_sub_ae u v] with
        x hu hv hs
      rw [hs]
      simp only [Pi.sub_apply]
      rw [hu, hv]
    rw [hid] at hI
    exact hI.trans (le_of_eq (by ring))
  have hslope : ‖W1p.gradient v‖ ^ 2 ≤ 300 * g ^ 2 := by
    have hI := integral_01_le_patch n hn u (A := 100) (by positivity)
      (fun k _ ↦ intervalIntegrable_quasiSlope_sq n c (quasiNode_mem n hn (by omega))
        (quasiNode_mem n hn (by omega)) (quasiNode_mono n hn k))
      (fun k hk ↦ (cell_sq_bounds n hn u k hk).2)
    rw [integral_01_eq_Ioo] at hI
    have hid : ∫ x in Ioo (0 : ℝ) 1, quasiSlope n c x ^ 2 = ‖W1p.gradient v‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae ?_
      filter_upwards [gradient_nodalToW1p_ae n hn c] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hid] at hI
    exact hI.trans (le_of_eq (by ring))
  refine ⟨?_, ?_⟩
  · apply le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity)
    calc ‖W1p.value (u - v)‖ ^ 2 ≤ 300 * h ^ 2 * g ^ 2 := herr
      _ = 300 * (h ^ 2 * g ^ 2) := by ring
      _ ≤ 400 * (h ^ 2 * g ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (20 * h * g) ^ 2 := by ring
  · apply le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity)
    calc ‖W1p.gradient v‖ ^ 2 ≤ 300 * g ^ 2 := hslope
      _ ≤ 400 * g ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = (20 * g) ^ 2 := by ring
private theorem norm_quasiImage_le (n : ℕ) (hn : 0 < n) (u : W1p volume unitOpens 2) :
    ‖nodalToW1p n hn (fun i ↦ quasiMoment n u i)‖ ≤ 30 * ‖u‖ := by
  set v := nodalToW1p n hn fun i ↦ quasiMoment n u i
  have hb := norm_bounds n hn u
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hinv : (n : ℝ)⁻¹ ≤ 1 := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_le_mul_iff_of_pos_left hpos, mul_inv_cancel₀ hpos.ne', mul_one]
    exact h1n
  have hscale : 20 * (n : ℝ)⁻¹ ≤ 20 := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hinv h20
  have herr : ‖W1p.value (u - v)‖ ≤ 20 * ‖W1p.gradient u‖ :=
    hb.1.trans (mul_le_mul_of_nonneg_right hscale (norm_nonneg _))
  have hval : ‖W1p.value v‖ ≤ 21 * ‖u‖ := by
    calc ‖W1p.value v‖ = ‖W1p.value u + W1p.value (v - u)‖ := by
          rw [← W1p.value_add, add_sub_cancel]
      _ ≤ ‖W1p.value u‖ + ‖W1p.value (v - u)‖ := norm_add_le _ _
      _ = ‖W1p.value u‖ + ‖W1p.value (u - v)‖ := by rw [← neg_sub u v, W1p.value_neg, norm_neg]
      _ ≤ ‖u‖ + 20 * ‖W1p.gradient u‖ := add_le_add (W1p.norm_value_le u) herr
      _ ≤ 21 * ‖u‖ := by
          have hg := mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by norm_num : (0 : ℝ) ≤ 20)
          linarith
  have hgrad : ‖W1p.gradient v‖ ≤ 20 * ‖u‖ :=
    hb.2.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) h20)
  apply le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  calc ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2
      ≤ (21 * ‖u‖) ^ 2 + (20 * ‖u‖) ^ 2 := add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hval 2) (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)
    _ = 841 * ‖u‖ ^ 2 := by ring
    _ ≤ 900 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (30 * ‖u‖) ^ 2 := by ring

end QuasiInterpolant

/-- **Gap 18.11.** A uniform linear-element quasi-interpolant obtained by dual
cell moments. These moments are defined on weak Sobolev representatives. -/
theorem exists_uniform_interval_quasiInterpolator :
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 0 < n →
      ∃ I : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2,
      ∀ u : W1p volume Ω 2,
        let h := (n : ℝ)⁻¹
        let coeff := fun i : Fin (n + 1) ↦
          if i.val < n then (∫ s in (0 : ℝ)..1, (4 - 6 * s) * W1p.value u ((i.val + s) * h))
          else (∫ s in (0 : ℝ)..1, (6 * s - 2) * W1p.value u ((n - 1 + s) * h))
        (W1p.value (I u) =ᵐ[volume.restrict Ω] fun x ↦
          ∑ i : Fin (n + 1), coeff i * max 0 (1 - |(n : ℝ) * x - i.val|)) ∧
        I (I u) = I u ∧ ‖I u‖ ≤ C * ‖u‖ ∧
        ‖W1p.value (u - I u)‖ ≤ C * h * ‖W1p.gradient u‖ := by
  dsimp only
  refine ⟨30, by positivity, fun n hn ↦ ?_⟩
  have hL : ∀ u : W1p volume unitOpens 2,
      ‖((nodalToW1pₗ n hn).comp (quasiMomentₗ n hn)) u‖ ≤ 30 * ‖u‖ :=
    fun u ↦ by simpa [LinearMap.comp_apply, nodalToW1pₗ, quasiMomentₗ] using
      norm_quasiImage_le n hn u
  refine ⟨((nodalToW1pₗ n hn).comp (quasiMomentₗ n hn)).mkContinuous 30 hL, fun u ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [value_nodalToW1p_ae n hn (fun i ↦ quasiMoment n u i)] with x hx
    simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, nodalToW1pₗ,
      quasiMomentₗ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx]
    unfold quasiNodal quasiHat
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [quasiMoment_value n hn u i]
    split_ifs with hi
    · rfl
    · congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      apply congrArg (fun t ↦ (6 * s - 2) * W1p.value u t)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  · simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, nodalToW1pₗ, quasiMomentₗ]
    congr 1
    funext i
    exact quasiMoment_nodal n hn (fun j ↦ quasiMoment n u j) i
  · simpa [LinearMap.mkContinuous_apply] using hL u
  · have h20 := by simpa [LinearMap.mkContinuous_apply, LinearMap.comp_apply, nodalToW1pₗ,
        quasiMomentₗ] using (norm_bounds n hn u).1
    have hmul := mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 30)
      (mul_nonneg (inv_nonneg.2 (by exact_mod_cast hn.le : (0 : ℝ) ≤ n))
        (norm_nonneg (W1p.gradient u)))
    refine h20.trans ?_
    calc 20 * (n : ℝ)⁻¹ * ‖W1p.gradient u‖
        = 20 * ((n : ℝ)⁻¹ * ‖W1p.gradient u‖) := by rw [mul_assoc]
      _ ≤ 30 * ((n : ℝ)⁻¹ * ‖W1p.gradient u‖) := hmul
      _ = 30 * (n : ℝ)⁻¹ * ‖W1p.gradient u‖ := by rw [← mul_assoc]

end NASC
