module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import NASC.Support.Algebra
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Topology.Instances.Matrix

/-!
# Conditioning and matrix perturbations

The absolute condition number of a map, normwise and componentwise forward and backward
errors of linear systems, the distance to singularity, perturbation of singular values
(Mirsky, interlacing), of eigenvalues of normal matrices (Hoffman–Wielandt), Gershgorin discs,
Bauer–Fike, least-squares perturbation, pseudospectra and Wedin's bound for leading singular
subspaces. Gap numbers refer to section 2 of `GAPS.md`. The conditioning proofs use Mathlib's
converse local Lipschitz estimate for Fréchet derivatives and Hahn–Banach norming
functionals. TauCeti's singular-vector bounds give the least-singular-value estimates, and its
Cauchy interlacing theorem applies to the Gram matrices. Mirsky's inequality is stated with its
unitarily invariant seminorms. The normal Hoffman–Wielandt proof uses TauCeti's
unitary diagonalization and Frobenius trace identity, together with Mathlib's Birkhoff theorem.

## Notation

* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`.
* Singular values are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin`,
  indexed from zero in decreasing order and extended by zero.

## Main definitions

* `absoluteConditionNumber`, `normwiseBackwardError`, `componentwiseBackwardError`.
* `singularValueDiagonal`, `gershgorinDisc`, `MinimizesLeastSquares`, `pseudospectrum`,
  `IsLeadingSingularFrame`.

## Main results

* `HasFDerivAt.absoluteConditionNumber_eq`: the condition number of a differentiable map is
  the operator norm of its derivative.
* `norm_sub_le_of_perturbed_eq`, `tendsto_sSup_norm_sub_div_of_perturbation`: normwise forward
  error of a perturbed linear solve and its sharp first-order amplification.
* `isLeast_normwiseBackwardError` (Rigal–Gaches), `exists_componentwisePerturbation_iff` and
  `componentwiseBackwardError_eq` (Oettli–Prager).
* `exists_rank_one_isLeast_norm_det_add_eq_zero`: the distance to singularity is the least
  singular value.
* `seminorm_singularValueDiagonal_sub_le` (Mirsky), `singularValues_submatrix_interlace`,
  `exists_perm_sum_norm_sq_le_of_isStarNormal` (Hoffman–Wielandt).
* `card_roots_filter_mem_gershgorinDiscs` (Gershgorin),
  `exists_norm_sub_eigenvalue_le_of_diagonalization` (Bauer–Fike).
* `MinimizesLeastSquares.injective_and_norm_sub_div_le`: least-squares perturbation bounds.
* `mem_pseudospectrum_iff_exists_mem_spectrum_add`, `mem_pseudospectrum_iff_singularValues_lt`,
  `mem_pseudospectrum_iff_resolvent`,
  `connectedComponentIn_pseudospectrum_inter_spectrum_nonempty`.
* `max_norm_sub_projection_mul_le_of_singular_gap` (Wedin).
-/

public section

noncomputable section

namespace NASC

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Set Filter

section NormedSpaces

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Absolute local amplification over nonzero increments within the domain. -/
def absoluteConditionNumber (f : E → F) (s : Set E) (x : E) : ℝ≥0∞ :=
  ⨅ d : {r : ℝ // 0 < r}, ⨆ y : E, ⨆ (_ : y ∈ s ∧ y ≠ x ∧ ‖y - x‖ ≤ d.val),
    ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖)

/-- The condition number uses the infimum of the local upper amplifications. -/
theorem absoluteConditionNumber_def (f : E → F) (s : Set E) (x : E) :
    absoluteConditionNumber f s x =
      ⨅ d : {r : ℝ // 0 < r}, ⨆ y : E, ⨆ (_ : y ∈ s ∧ y ≠ x ∧ ‖y - x‖ ≤ d.val),
        ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖) := (rfl)

/-- **Gap 2.1.** The exact absolute amplification of a differentiable map is the operator norm
of the derivative. -/
theorem HasFDerivAt.absoluteConditionNumber_eq
    {f : E → F} {D : E →L[𝕜] F} {s : Set E} {x : E} (hf : HasFDerivAt f D x)
    (hs : s ∈ nhds x) :
    absoluteConditionNumber f s x = ENNReal.ofReal ‖D‖ := by
  rw [absoluteConditionNumber_def]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < ε := hε
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) hε'.le]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.isLittleO.bound hε')
    refine (iInf_le _ ⟨r / 2, half_pos hr⟩).trans ?_
    refine iSup_le fun y ↦ iSup_le fun hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hyball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hy.2.2 (half_lt_self hr)
    have hrem : ‖f y - f x - D (y - x)‖ ≤ ε * ‖y - x‖ := hball hyball
    refine (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2.1))).mpr ?_
    calc
      ‖f y - f x‖ ≤ ‖D (y - x)‖ + ‖f y - f x - D (y - x)‖ := by
        rw [norm_sub_rev (f y - f x)]
        exact norm_le_insert _ _
      _ ≤ ‖D‖ * ‖y - x‖ + ε * ‖y - x‖ := add_le_add (D.le_opNorm _) hrem
      _ = (‖D‖ + ε) * ‖y - x‖ := (add_mul ..).symm
  · refine le_iInf fun d ↦ ?_
    let M := ⨆ y : E, ⨆ (_ : y ∈ s ∧ y ≠ x ∧ ‖y - x‖ ≤ d.val),
      ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖)
    obtain htop | hfinite := eq_or_ne M ⊤
    · calc
        _ ≤ ⊤ := le_top
        _ = M := htop.symm
    refine (ENNReal.ofReal_le_iff_le_toReal hfinite).mpr (hf.le_of_lip' ENNReal.toReal_nonneg ?_)
    filter_upwards [hs, Metric.ball_mem_nhds x d.prop] with y hys hyball
    by_cases hy : y = x
    · simp only [hy, sub_self, norm_zero, mul_zero, le_refl]
    have hy' : y ∈ s ∧ y ≠ x ∧ ‖y - x‖ ≤ d := by
      refine ⟨hys, hy, ?_⟩
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hyball).le
    have hle : ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖) ≤ M :=
      le_iSup_of_le y (le_iSup_of_le hy' le_rfl)
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    rw [ENNReal.ofReal_le_iff_le_toReal hfinite, div_le_iff₀ hpos] at hle
    exact hle

end NormedSpaces

section LinearSystems

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Gap 2.4.** Normwise forward error when simultaneous perturbations affect the
operator and right-hand side of a linear solve. -/
theorem norm_sub_le_of_perturbed_eq (A : E ≃L[𝕜] E) {x y db : E} {dA : E →L[𝕜] E}
    {ε a b : ℝ} (hε : 0 ≤ ε) (hdA : ‖dA‖ ≤ ε * a) (hdb : ‖db‖ ≤ ε * b)
    (hx : x ≠ 0) (hy : A y + dA y = A x + db)
    (hsmall : ε * ‖(A.symm : E →L[𝕜] E)‖ * a < 1) :
    ‖x - y‖ / ‖x‖ ≤ ε / (1 - ε * ‖(A.symm : E →L[𝕜] E)‖ * a) *
      (‖(A.symm : E →L[𝕜] E)‖ * b / ‖x‖ + ‖(A.symm : E →L[𝕜] E)‖ * a) := by
  rcases hε.eq_or_lt with hzero | hpos
  · have hmap : dA = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa only [← hzero, zero_mul] using hdA) (norm_nonneg _))
    have hb : db = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa only [← hzero, zero_mul] using hdb) (norm_nonneg _))
    have hxy : y = x := A.injective (by simpa only [hmap, hb, zero_apply,
      add_zero] using hy)
    simp only [hxy, sub_self, norm_zero, zero_div, ← hzero, zero_mul, le_refl]
  let c := ‖(A.symm : E →L[𝕜] E)‖
  have hc : 0 ≤ c := norm_nonneg _
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right ((norm_nonneg dA).trans hdA) hpos
  have hdpos : 0 ≤ ε * a := mul_nonneg hpos.le ha
  have heq : A (y - x) = db - dA y := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm, add_left_comm, add_assoc] using hy
  have hcalc : ‖y - x‖ ≤ c * (ε * b + ε * a * (‖y - x‖ + ‖x‖)) := by
    calc
      ‖y - x‖ = ‖A.symm (db - dA y)‖ := by rw [← heq, A.symm_apply_apply]
      _ ≤ c * ‖db - dA y‖ := (A.symm : E →L[𝕜] E).le_opNorm _
      _ ≤ c * (‖db‖ + ‖dA y‖) := mul_le_mul_of_nonneg_left (norm_sub_le ..) hc
      _ ≤ c * (ε * b + ε * a * (‖y - x‖ + ‖x‖)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply add_le_add hdb
        calc
          ‖dA y‖ ≤ ‖dA‖ * ‖y‖ := dA.le_opNorm y
          _ ≤ (ε * a) * ‖y‖ := mul_le_mul_of_nonneg_right hdA (norm_nonneg _)
          _ ≤ (ε * a) * (‖y - x‖ + ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_le_norm_sub_add y x) hdpos
  have hden : 0 < 1 - ε * c * a := sub_pos.mpr hsmall
  rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ hden]
  field_simp [ne_of_gt hxpos]
  dsimp only [c] at hcalc ⊢
  nlinarith only [hcalc]

/-- The normwise backward error of an approximate solution `x` of `A x = b` with tolerances
`a` for the operator and `c` for the right-hand side: the infimum of the `ε ≥ 0` for which a
perturbation with `‖dA‖ ≤ ε a` and `‖db‖ ≤ ε c` makes `x` exact. When `a ‖x‖ + c = 0` and
`b ≠ A x` no perturbation is admissible and the value is the junk value `0`. -/
def normwiseBackwardError (A : E →L[𝕜] E) (x b : E) (a c : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ dA : E →L[𝕜] E, ∃ db : E,
    (A + dA) x = b + db ∧ ‖dA‖ ≤ ε * a ∧ ‖db‖ ≤ ε * c}

/-- The normwise backward error is the infimum of the admissible relative perturbation sizes. -/
theorem normwiseBackwardError_def (A : E →L[𝕜] E) (x b : E) (a c : ℝ) :
    normwiseBackwardError A x b a c = sInf {ε : ℝ | 0 ≤ ε ∧ ∃ dA : E →L[𝕜] E, ∃ db : E,
      (A + dA) x = b + db ∧ ‖dA‖ ≤ ε * a ∧ ‖db‖ ≤ ε * c} := (rfl)

/-- **Gap 2.5.** Rigal--Gaches sharp attained weighted normwise backward error. -/
theorem isLeast_normwiseBackwardError (A : E →L[𝕜] E) (x b : E) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a * ‖x‖ + c) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ dA : E →L[𝕜] E, ∃ db : E,
      (A + dA) x = b + db ∧ ‖dA‖ ≤ ε * a ∧ ‖db‖ ≤ ε * c}
      (‖b - A x‖ / (a * ‖x‖ + c)) := by
  let d := a * ‖x‖ + c
  have hd : 0 ≤ d := h.le
  let r := b - A x
  refine ⟨?_, ?_⟩
  · -- Mathlib supplies the norming functional by Hahn–Banach.
    obtain ⟨φ, hφn, hφx⟩ := exists_dual_vector'' 𝕜 x
    let D := φ.smulRight (((a / d : ℝ) : 𝕜) • r)
    let g := -(((c / d : ℝ) : 𝕜) • r)
    refine ⟨div_nonneg (norm_nonneg _) h.le, D, g, ?_, ?_, ?_⟩
    · have hcoeff : (‖x‖ : 𝕜) * ((a / d : ℝ) : 𝕜) + ((c / d : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← mul_div_assoc, ← add_div,
          mul_comm ‖x‖ a, div_self (ne_of_gt h), RCLike.ofReal_one]
      have hs : ((‖x‖ : 𝕜) * ((a / d : ℝ) : 𝕜)) • r + ((c / d : ℝ) : 𝕜) • r = r := by
        rw [← add_smul, hcoeff, one_smul]
      have hr : A x + r = b := by
        dsimp only [r]
        abel
      simp only [add_apply, D, ContinuousLinearMap.smulRight_apply, hφx, smul_smul, g]
      rw [← hr, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_assoc, hs]
    · dsimp only [D]
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg ha hd)]
      calc
        ‖φ‖ * ((a / d) * ‖r‖) ≤ 1 * ((a / d) * ‖r‖) :=
          mul_le_mul_of_nonneg_right hφn (mul_nonneg (div_nonneg ha hd) (norm_nonneg _))
        _ = ‖r‖ / d * a := by ring
    · dsimp only [g]
      rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hc hd)]
      exact (mul_comm _ _).trans_le (le_of_eq (by dsimp only [d, r]; ring))
  · rintro ε ⟨_, D, g, heq, hD, hg⟩
    have hr : b - A x = D x - g := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_apply, add_comm] using heq.symm
    apply (div_le_iff₀ h).mpr
    calc
      ‖b - A x‖ = ‖D x - g‖ := congrArg norm hr
      _ ≤ ‖D x‖ + ‖g‖ := norm_sub_le _ _
      _ ≤ ‖D‖ * ‖x‖ + ‖g‖ := add_le_add (D.le_opNorm x) le_rfl
      _ ≤ (ε * a) * ‖x‖ + ε * c := add_le_add (by gcongr) hg
      _ = _ := by ring

/-- **Gap 2.5.** The normwise backward error is the Rigal--Gaches quotient. -/
theorem normwiseBackwardError_eq (A : E →L[𝕜] E) (x b : E) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a * ‖x‖ + c) :
    normwiseBackwardError A x b a c = ‖b - A x‖ / (a * ‖x‖ + c) :=
  (isLeast_normwiseBackwardError A x b ha hc h).csInf_eq

/-- **Gap 2.4.** Sharp first-order amplification for simultaneous normwise perturbations.
Only the germ at `0⁺` matters: for large `ε` the set can be unbounded, and its `sSup` is then
the junk value `0`. -/
theorem tendsto_sSup_norm_sub_div_of_perturbation [FiniteDimensional 𝕜 E] (A : E ≃L[𝕜] E)
    {x : E} (hx : x ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun ε : ℝ ↦ sSup {r : ℝ |
      ∃ (D : E →L[𝕜] E) (g y : E),
        ‖D‖ ≤ ε * a ∧ ‖g‖ ≤ ε * b ∧ A y + D y = A x + g ∧
          r = ‖y - x‖ / (ε * ‖x‖)}) (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (‖(A.symm : E →L[𝕜] E)‖ * b / ‖x‖ + ‖(A.symm : E →L[𝕜] E)‖ * a)) := by
  sorry

end LinearSystems

/-- **Gap 2.6.** Componentwise backward-error feasibility is equivalent to the residual
being enclosed by the prescribed componentwise budget (Oettli–Prager). This also covers zero
budgets. -/
theorem exists_componentwisePerturbation_iff {m n : Type*} [Fintype n]
    (A W : Matrix m n ℝ) (b f : m → ℝ) (y : n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ i j, 0 ≤ W i j) (hf : ∀ i, 0 ≤ f i) :
    (∃ D : Matrix m n ℝ, ∃ g : m → ℝ,
      (A + D) *ᵥ y = b + g ∧ (∀ i j, |D i j| ≤ ε * W i j) ∧
        (∀ i, |g i| ≤ ε * f i)) ↔
    ∀ i, |b i - (A *ᵥ y) i| ≤ ε * ((W *ᵥ (fun j ↦ |y j|)) i + f i) := by
  have hB (i : m) : 0 ≤ (W *ᵥ (fun j ↦ |y j|)) i + f i :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (abs_nonneg _)) (hf i)
  constructor
  · rintro ⟨D, g, heq, hD, hg⟩ i
    have hi : (A *ᵥ y) i + (D *ᵥ y) i = b i + g i := by
      simpa only [Matrix.add_mulVec, Pi.add_apply] using congrFun heq i
    have hsum : |(D *ᵥ y) i| ≤ ε * (W *ᵥ (fun j ↦ |y j|)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hD i j) (abs_nonneg _)
    calc
      |b i - (A *ᵥ y) i| = |(D *ᵥ y) i - g i| := by congr 1; linarith
      _ ≤ |(D *ᵥ y) i| + |g i| := abs_sub _ _
      _ ≤ ε * ((W *ᵥ (fun j ↦ |y j|)) i + f i) := by
        rw [mul_add]
        exact add_le_add hsum (hg i)
  · intro h
    let B i := (W *ᵥ (fun j ↦ |y j|)) i + f i
    let c i := (b i - (A *ᵥ y) i) / B i
    have hmul (i : m) : c i * B i = b i - (A *ᵥ y) i := by
      by_cases hzero : B i = 0
      · have hi : |b i - (A *ᵥ y) i| ≤ ε * B i := h i
        rw [hzero, mul_zero, abs_nonpos_iff] at hi
        rw [hzero, mul_zero, hi]
      · exact div_mul_cancel₀ _ hzero
    have hc (i : m) : |c i| ≤ ε := by
      by_cases hzero : B i = 0
      · simpa only [c, hzero, div_zero, abs_zero] using hε
      · dsimp only [c]
        rw [abs_div, abs_of_nonneg (hB i), div_le_iff₀ (lt_of_le_of_ne (hB i) (Ne.symm hzero))]
        exact h i
    let D : Matrix m n ℝ := fun i j ↦ if y j < 0 then -(c i * W i j) else c i * W i j
    refine ⟨D, fun i ↦ -(c i * f i), ?_, ?_, ?_⟩
    · ext i
      simp only [Matrix.add_mulVec, Pi.add_apply]
      have hD (j : n) : D i j * y j = c i * (W i j * |y j|) := by
        by_cases hj : y j < 0
        · simp only [D, ite_eq_left hj, abs_of_neg hj]
          ring
        · simp only [D, ite_eq_right hj, abs_of_nonneg (le_of_not_gt hj), mul_assoc]
      have hsum : (D *ᵥ y) i = c i * (W *ᵥ (fun j ↦ |y j|)) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hD]
      rw [hsum]
      have hi := hmul i
      dsimp only [B] at hi
      rw [mul_add] at hi
      linarith
    · intro i j
      have hbound := mul_le_mul_of_nonneg_right (hc i) (hW i j)
      by_cases hj : y j < 0
      · simpa only [D, ite_eq_left hj, abs_neg, abs_mul, abs_of_nonneg (hW i j)] using hbound
      · simpa only [D, ite_eq_right hj, abs_mul, abs_of_nonneg (hW i j)] using hbound
    · intro i
      simpa only [abs_neg, abs_mul, abs_of_nonneg (hf i)] using
        mul_le_mul_of_nonneg_right (hc i) (hf i)

/-- The componentwise backward error of `y` for `A y = b` relative to nonnegative tolerances
`W` and `f`, in `ℝ≥0∞`: the infimum of the `ε` for which perturbations with `|D i j| ≤ ε W i j`
and `|g i| ≤ ε f i` make `y` exact. An empty feasible set gives `⊤`. -/
def componentwiseBackwardError {m n : Type*} [Fintype n] (A W : Matrix m n ℝ) (b f : m → ℝ)
    (y : n → ℝ) : ℝ≥0∞ :=
  sInf {ε : ℝ≥0∞ | ∃ D : Matrix m n ℝ, ∃ g : m → ℝ,
    (A + D) *ᵥ y = b + g ∧ (∀ i j, ENNReal.ofReal |D i j| ≤ ε * ENNReal.ofReal (W i j)) ∧
      (∀ i, ENNReal.ofReal |g i| ≤ ε * ENNReal.ofReal (f i))}

/-- The componentwise backward error is the infimum of the feasible perturbation sizes. -/
theorem componentwiseBackwardError_def {m n : Type*} [Fintype n] (A W : Matrix m n ℝ)
    (b f : m → ℝ) (y : n → ℝ) :
    componentwiseBackwardError A W b f y = sInf {ε : ℝ≥0∞ | ∃ D : Matrix m n ℝ, ∃ g : m → ℝ,
      (A + D) *ᵥ y = b + g ∧ (∀ i j, ENNReal.ofReal |D i j| ≤ ε * ENNReal.ofReal (W i j)) ∧
        (∀ i, ENNReal.ofReal |g i| ≤ ε * ENNReal.ofReal (f i))} := (rfl)

/-- **Gap 2.6.** The exact componentwise backward error (Oettli–Prager), with the empty feasible
set assigned infinite error and zero-over-zero components assigned zero. -/
theorem componentwiseBackwardError_eq {m n : Type*} [Fintype n]
    (A W : Matrix m n ℝ) (b f : m → ℝ) (y : n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hf : ∀ i, 0 ≤ f i) :
    componentwiseBackwardError A W b f y =
      ⨆ i, ENNReal.ofReal |b i - (A *ᵥ y) i| /
        ENNReal.ofReal ((W *ᵥ (fun j ↦ |y j|)) i + f i) := by
  let B i := (W *ᵥ (fun j ↦ |y j|)) i + f i
  let R i := |b i - (A *ᵥ y) i|
  have hB (i : m) : 0 ≤ B i :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (abs_nonneg _)) (hf i)
  have hconvert {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {a c : ℝ} (hc : 0 ≤ c) :
      ENNReal.ofReal a ≤ ε * ENNReal.ofReal c ↔ a ≤ ε.toReal * c := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hc),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hε]
  have hratio {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (i : m) :
      ENNReal.ofReal (R i) / ENNReal.ofReal (B i) ≤ ε ↔ R i ≤ ε.toReal * B i := by
    rw [ENNReal.div_le_iff_le_mul (.inr hε) (.inl ENNReal.ofReal_ne_top), hconvert hε (hB i)]
  rw [componentwiseBackwardError_def]
  refine le_antisymm ?_ ?_
  · let ε := ⨆ i, ENNReal.ofReal (R i) / ENNReal.ofReal (B i)
    by_cases hε : ε = ⊤
    · exact le_top.trans hε.ge
    have hres (i : m) : R i ≤ ε.toReal * B i := (hratio hε i).mp (le_iSup
      (fun i ↦ ENNReal.ofReal (R i) / ENNReal.ofReal (B i)) i)
    obtain ⟨D, g, heq, hD, hg⟩ :=
      (exists_componentwisePerturbation_iff A W b f y ENNReal.toReal_nonneg hW hf).mpr hres
    exact sInf_le ⟨D, g, heq, fun i j ↦ (hconvert hε (hW i j)).mpr (hD i j),
      fun i ↦ (hconvert hε (hf i)).mpr (hg i)⟩
  · refine le_sInf fun ε h ↦ ?_
    by_cases hε : ε = ⊤
    · rw [hε]
      exact le_top
    obtain ⟨D, g, heq, hD, hg⟩ := h
    have hres := (exists_componentwisePerturbation_iff A W b f y
      ENNReal.toReal_nonneg hW hf).mp
        ⟨D, g, heq, fun i j ↦ (hconvert hε (hW i j)).mp (hD i j),
          fun i ↦ (hconvert hε (hf i)).mp (hg i)⟩
    exact iSup_le fun i ↦ (hratio hε i).mpr (hres i)

/-- Every vector is stretched by at least the least singular value of its matrix. -/
private theorem singularValues_last_mul_norm_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (v : EuclideanSpace 𝕜 (Fin (n + 1))) :
    A.toEuclideanLin.singularValues n * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  -- The span in TauCeti's estimate is the whole space at the last index.
  apply A.toEuclideanLin.singularValues_mul_norm_le_norm_apply
  refine (A.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff).mpr fun i hi ↦ ?_
  exact (hi (Nat.le_of_lt_succ (by simpa only [finrank_euclideanSpace, Fintype.card_fin]
    using i.isLt))).elim

/-- The least singular value is attained on a right singular vector of unit norm. -/
private theorem exists_norm_toEuclideanLin_eq_singularValues_last {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    ∃ v : EuclideanSpace 𝕜 (Fin (n + 1)), ‖v‖ = 1 ∧
      ‖A.toEuclideanLin v‖ = A.toEuclideanLin.singularValues n := by
  -- TauCeti gives the norm of the image of a right singular vector at each index.
  let i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))) :=
    ⟨n, by simp [finrank_euclideanSpace]⟩
  exact ⟨A.toEuclideanLin.rightSingularBasis i, A.toEuclideanLin.rightSingularBasis.norm_eq_one i,
    A.toEuclideanLin.norm_apply_rightSingularBasis i⟩

/-- A square matrix is singular precisely when its Euclidean map kills a unit vector. -/
private theorem det_eq_zero_iff_exists_unit_kernel {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.det = 0 ↔ ∃ v : EuclideanSpace 𝕜 (Fin n), ‖v‖ = 1 ∧ A.toEuclideanLin v = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hAx⟩
    let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
    have hAv : A.toEuclideanLin v = 0 := by
      rw [Matrix.toLpLin_apply, hAx]
      rfl
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · rw [map_smul, hAv, smul_zero]
  · rintro ⟨v, hv, hAv⟩
    refine ⟨WithLp.ofLp v, fun h ↦ ?_, congrArg WithLp.ofLp hAv⟩
    have hzero : v = 0 := WithLp.ofLp_injective 2 h
    exact one_ne_zero (hv.symm.trans (by simp [hzero]))

/-- **Gap 2.3.** The Euclidean distance to a singular matrix is the last singular value,
attained by a rank-one perturbation. -/
theorem exists_rank_one_isLeast_norm_det_add_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hA : A.det ≠ 0) :
    ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, D.rank = 1 ∧
      (A + D).det = 0 ∧ ‖D‖ = A.toEuclideanLin.singularValues n ∧
      IsLeast {t : ℝ | ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
        (A + B).det = 0 ∧ ‖B‖ = t} ‖D‖ := by
  let clm := Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := 𝕜)
  obtain ⟨v, hv, hAv⟩ := exists_norm_toEuclideanLin_eq_singularValues_last A
  have hv₀ : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hAv₀ : A.toEuclideanLin v ≠ 0 :=
    fun hzero ↦ hA ((det_eq_zero_iff_exists_unit_kernel A).mpr ⟨v, hv, hzero⟩)
  let L := InnerProductSpace.rankOne 𝕜 (-A.toEuclideanLin v) v
  let D := clm.symm L
  have hD : clm D = L := clm.apply_symm_apply _
  have hDn : ‖D‖ = A.toEuclideanLin.singularValues n := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM D]
    exact (congrArg norm hD).trans (by simp only [L, InnerProductSpace.norm_rankOne, norm_neg,
      hv, mul_one, hAv])
  have hDv : D.toEuclideanLin v = -(A.toEuclideanLin v) := by
    have heq : D.toEuclideanLin v = (clm D) v := rfl
    rw [heq, hD]
    simp only [L, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv, one_pow,
      RCLike.ofReal_one, one_smul]
  have hAD : (A + D).det = 0 := (det_eq_zero_iff_exists_unit_kernel _).mpr
    ⟨v, hv, by rw [map_add, LinearMap.add_apply, hDv, add_neg_cancel]⟩
  refine ⟨D, ?_, hAD, hDn, ⟨⟨D, hAD, rfl⟩, ?_⟩⟩
  · let e := EuclideanSpace.basisFun (Fin (n + 1)) 𝕜
    have hlin : D.toEuclideanLin = L.toLinearMap := congrArg ContinuousLinearMap.toLinearMap hD
    rw [Matrix.rank_eq_finrank_range_toLin D e.toBasis e.toBasis,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, hlin, ← Module.rank_eq_one_iff_finrank_eq_one,
      ← LinearMap.rank]
    exact InnerProductSpace.rank_rankOne (neg_ne_zero.mpr hAv₀) hv₀
  · rintro _ ⟨B, hB, rfl⟩
    obtain ⟨w, hw, hABw⟩ := (det_eq_zero_iff_exists_unit_kernel _).mp hB
    rw [map_add, LinearMap.add_apply, add_eq_zero_iff_eq_neg] at hABw
    have hle := singularValues_last_mul_norm_le A w
    rw [hw, mul_one, hABw, norm_neg] at hle
    rw [hDn]
    have hBw : ‖B.toEuclideanLin w‖ ≤ ‖B‖ * ‖w‖ := B.l2_opNorm_mulVec w
    exact hle.trans (by simpa only [hw, mul_one] using hBw)

/-- Rectangular diagonal matrix given a real sequence, with each entry cast to the scalar
field of the ambient matrix. -/
def singularValueDiagonal {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  fun i j ↦ if i.val = j.val then (A.toEuclideanLin.singularValues i.val : 𝕜) else 0

/-- The entries of the singular-value diagonal use the zero-based singular values. -/
theorem singularValueDiagonal_apply {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    singularValueDiagonal A i j =
      (if i.val = j.val then (A.toEuclideanLin.singularValues i.val : 𝕜) else 0) := (rfl)

/-- **Gap 2.10.** Mirsky's inequality for a unitarily invariant seminorm on rectangular
matrices, acting on the Euclidean operators of the matrices. -/
theorem seminorm_singularValueDiagonal_sub_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin n))
      (EuclideanSpace 𝕜 (Fin m)))
    (A B : Matrix (Fin m) (Fin n) 𝕜) :
    N (singularValueDiagonal A - singularValueDiagonal B).toEuclideanLin ≤
      N (A - B).toEuclideanLin := by
  sorry

/-- The ordered eigenvalues of a Gram matrix are the squared singular values. -/
private theorem eigenvalues₀_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin (Fintype.card (Fin n))) :
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
      A.toEuclideanLin.singularValues i ^ 2 := by
  let T := A.toEuclideanLin
  have heq : (Aᴴ * A).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, T,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hval (S : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin n))) (hs : S.IsSymmetric)
      (hS : S = LinearMap.adjoint T ∘ₗ T) :
      hs.eigenvalues finrank_euclideanSpace i = T.singularValues i ^ 2 := by
    subst S
    exact (T.sq_singularValues_fin finrank_euclideanSpace i).symm
  exact hval _ _ heq

/-- **Gap 2.10.** Singular-value interlacing after deletion of one column, in the
zero-extended indexing of Mathlib. -/
theorem singularValues_submatrix_interlace {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (e : Fin n ↪ Fin (n + 1)) (i : ℕ) :
    A.toEuclideanLin.singularValues (i + 1) ≤ (A.submatrix id e).toEuclideanLin.singularValues i ∧
      (A.submatrix id e).toEuclideanLin.singularValues i ≤ A.toEuclideanLin.singularValues i := by
  by_cases hi : i < n
  · let G := Aᴴ * A
    let B := A.submatrix id e
    have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
    have hGB : G.submatrix e e = Bᴴ * B := by
      ext j k
      simp only [G, B, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
    have hσ (j : Fin (Fintype.card (Fin n))) :
        (hG.submatrix e).eigenvalues₀ j = B.toEuclideanLin.singularValues j ^ 2 := by
      have h (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) (he : M = Bᴴ * B) :
          hM.eigenvalues₀ j = B.toEuclideanLin.singularValues j ^ 2 := by
        subst M
        exact eigenvalues₀_conjTranspose_mul_self B j
      exact h _ _ hGB
    let j : Fin (Fintype.card (Fin n)) := ⟨i, by simpa only [Fintype.card_fin] using hi⟩
    -- Apply TauCeti's Cauchy interlacing to the compression of the Gram matrix.
    have hl := hG.eigenvalues₀_le_eigenvalues₀_submatrix e j
    have hu := hG.eigenvalues₀_submatrix_le e j
    simp only [eigenvalues₀_conjTranspose_mul_self, hσ, Fin.val_castLE, Fin.val_cast,
      Fin.val_addNat, Fintype.card_fin, Nat.add_sub_cancel_left] at hl hu
    refine ⟨(sq_le_sq₀ (A.toEuclideanLin.singularValues_nonneg _)
      (B.toEuclideanLin.singularValues_nonneg _)).mp ?_,
      (sq_le_sq₀ (B.toEuclideanLin.singularValues_nonneg _)
        (A.toEuclideanLin.singularValues_nonneg _)).mp hu⟩
    simpa only [j, Fin.val_mk] using hl
  · have hB := (A.submatrix id e).toEuclideanLin.singularValues_of_finrank_le
      (i := i) (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using le_of_not_gt hi)
    have hA := A.toEuclideanLin.singularValues_of_finrank_le (i := i + 1)
      (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using
        Nat.succ_le_succ (le_of_not_gt hi))
    rw [hA, hB]
    exact ⟨le_rfl, A.toEuclideanLin.singularValues_nonneg _⟩

/-- Equal root lists admit a bijection that matches equal entries, counting multiplicity. -/
theorem exists_perm_comp_eq_of_multiset_ofFn_eq {ι : Type*} {n : ℕ} {a b : Fin n → ι}
    (h : Multiset.ofList (List.ofFn a) = Multiset.ofList (List.ofFn b)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, b (e i) = a i := by
  classical
  have hcard (z : ι) : Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
    simpa only [Fintype.card_subtype, Multiset.coe_count, List.count_ofFn] using
      congrArg (Multiset.count z) h
  let e (z : ι) := Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Unitary diagonalization of a normal matrix enumerates its characteristic roots. -/
theorem exists_unitary_diagonal_of_normal_roots {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A] :
    ∃ Q ∈ unitary (Matrix (Fin n) (Fin n) ℂ), ∃ a : Fin n → ℂ,
      Qᴴ * A * Q = Matrix.diagonal a ∧
        Multiset.ofList (List.ofFn a) = A.charpoly.roots := by
  -- Use TauCeti's spectral theorem for complex normal matrices.
  obtain ⟨Q, hQ, a, ha⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  rw [Matrix.star_eq_conjTranspose] at ha
  have hu : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hp : (Matrix.diagonal a).charpoly = A.charpoly := by
    rw [← ha, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  refine ⟨Q, hQ, a, ha, ?_⟩
  rw [← hp, Matrix.charpoly_diagonal]
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (a i))) =
      ((Multiset.ofList (List.ofFn a)).map (fun z ↦ Polynomial.X - Polynomial.C z)).prod := by
    rw [← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- The squared moduli of the entries of a unitary matrix form a doubly stochastic matrix. -/
theorem sq_norm_matrix_mem_doublyStochastic_of_unitary {n : Type*}
    [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q ∈ unitary (Matrix n n ℂ)) :
    Matrix.of (fun i j ↦ ‖Q i j‖ ^ 2) ∈ doublyStochastic ℝ n := by
  have hl : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hr : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hsq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [RCLike.star_def, RCLike.mul_conj]
    norm_num [pow_two, Complex.mul_re]
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ sq_nonneg _, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Matrix n n ℂ ↦ (M i i).re) hl
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply,
      Complex.re_sum, hsq, Matrix.one_apply_eq, Complex.one_re, Matrix.of_apply] using h
  · intro j
    have h := congrArg (fun M : Matrix n n ℂ ↦ (M j j).re) hr
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply,
      mul_comm (star _), Complex.re_sum, hsq, Matrix.one_apply_eq, Complex.one_re, Matrix.of_apply]
      using h

/-- A linear assignment cost at a doubly stochastic matrix bounds the minimum
cost over permutations from above. -/
theorem exists_perm_sum_le_sum_mul_of_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n) (F : Matrix n n ℝ) :
    ∃ e : Equiv.Perm n, ∑ i, F i (e i) ≤ ∑ i, ∑ j, W i j * F i j := by
  classical
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ∑ i, ∑ j, W i j * F i j
      map_add' := fun A B ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let cost (σ : Equiv.Perm n) := ∑ i, F i (σ i)
  obtain ⟨e, -, he⟩ :=
    Finset.exists_min_image Finset.univ cost ⟨1, Finset.mem_univ _⟩
  -- Birkhoff's theorem writes the weights as a convex combination of assignment matrices.
  obtain ⟨w, hw, hsum, hm⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hW
  have hp (σ : Equiv.Perm n) : L (σ.permMatrix ℝ) = cost σ := by
    change (∑ i, ∑ j, (σ.permMatrix ℝ) i j * F i j) = ∑ i, F i (σ i)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ite_mul]
  refine ⟨e, ?_⟩
  change cost e ≤ L W
  calc
    cost e = (∑ σ, w σ) * cost e := by rw [hsum, one_mul]
    _ = ∑ σ, w σ * cost e := Finset.sum_mul ..
    _ ≤ ∑ σ, w σ * cost σ := Finset.sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (he σ (Finset.mem_univ _)) (hw σ)
    _ = L W := by rw [← hm, map_sum]; simp only [map_smul, hp, smul_eq_mul]

/-- Multiplication on the left and right by unitary matrices preserves the
sum of squared entry norms. -/
theorem sum_sq_norm_conjTranspose_mul_mul_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U X V : Matrix n n ℂ) (hU : U ∈ unitary (Matrix n n ℂ))
    (hV : V ∈ unitary (Matrix n n ℂ)) :
    ∑ i, ∑ j, ‖(Uᴴ * X * V) i j‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  have hu : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hv : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  -- Express the two squared Frobenius norms by traces.
  rw [← Matrix.re_trace_mul_conjTranspose_self, ← Matrix.re_trace_mul_conjTranspose_self,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hmul : Uᴴ * X * V * (Vᴴ * (Xᴴ * U)) = Uᴴ * (X * Xᴴ) * U := by
    calc
      _ = Uᴴ * X * (V * Vᴴ) * (Xᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- The Frobenius distance between normal matrices bounds an assignment cost
for their diagonal entries in unitary eigenbases. -/
theorem exists_perm_sum_norm_sq_le_of_unitary_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A B U V : Matrix n n ℂ} {a b : n → ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (ha : Uᴴ * A * U = Matrix.diagonal a) (hb : Vᴴ * B * V = Matrix.diagonal b) :
    ∃ e : Equiv.Perm n, ∑ i, ‖a i - b (e i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 := by
  let Q := Uᴴ * V
  have hQ : Q ∈ unitary (Matrix n n ℂ) := mul_mem (by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU) hV
  have hu : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hv : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hUa : Uᴴ * A = Matrix.diagonal a * Uᴴ := by
    rw [← ha, Matrix.mul_assoc (Uᴴ * A), hu, Matrix.mul_one]
  have hVb : B * V = V * Matrix.diagonal b := by
    rw [← hb, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hv, Matrix.one_mul]
  have hsub : Uᴴ * (A - B) * V = Matrix.diagonal a * Q - Q * Matrix.diagonal b := by
    rw [mul_sub, sub_mul, hUa, Matrix.mul_assoc (Matrix.diagonal a),
      Matrix.mul_assoc Uᴴ B, hVb, ← Matrix.mul_assoc Uᴴ V]
  obtain ⟨e, he⟩ := exists_perm_sum_le_sum_mul_of_doublyStochastic
    (sq_norm_matrix_mem_doublyStochastic_of_unitary hQ)
    (Matrix.of fun i j ↦ ‖a i - b j‖ ^ 2)
  refine ⟨e, he.trans_eq ?_⟩
  simp only [Matrix.of_apply, ← Matrix.sub_apply]
  rw [← sum_sq_norm_conjTranspose_mul_mul_of_unitary U (A - B) V hU hV, hsub]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (Q i j), ← sub_mul, norm_mul, mul_pow, mul_comm]

/-- **Gap 2.11.** Spectra of normal matrices admit a matching controlled in Frobenius
norm. The input lists enumerate characteristic roots with multiplicity. -/
theorem exists_perm_sum_norm_sq_le_of_isStarNormal {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsStarNormal A) (hB : IsStarNormal B)
    {α β : Fin n → ℂ} (hα : Multiset.ofList (List.ofFn α) = A.charpoly.roots)
    (hβ : Multiset.ofList (List.ofFn β) = B.charpoly.roots) :
    ∃ e : Equiv.Perm (Fin n),
      ∑ i, ‖α i - β (e i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 := by
  have : IsStarNormal A := hA
  have : IsStarNormal B := hB
  obtain ⟨U, hU, a, ha, ha'⟩ := exists_unitary_diagonal_of_normal_roots A
  obtain ⟨V, hV, b, hb, hb'⟩ := exists_unitary_diagonal_of_normal_roots B
  obtain ⟨p, hp⟩ := exists_perm_comp_eq_of_multiset_ofFn_eq (hα.trans ha'.symm)
  obtain ⟨q, hq⟩ := exists_perm_comp_eq_of_multiset_ofFn_eq (hβ.trans hb'.symm)
  obtain ⟨e, he⟩ := exists_perm_sum_norm_sq_le_of_unitary_diagonal hU hV ha hb
  refine ⟨p.trans (e.trans q.symm), ?_⟩
  have hmatch (i : Fin n) : β ((p.trans (e.trans q.symm)) i) = b (e (p i)) := by
    rw [← hq]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  simp_rw [← hp, hmatch]
  exact (Equiv.sum_comp p fun i ↦ ‖a i - b (e i)‖ ^ 2).le.trans he

/-- The straight-line homotopy from the diagonal of `A` to `A`, scaling each off-diagonal
entry by `t`. -/
def gershgorinHomotopy {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  fun i j ↦ if i = j then A i i else (t : ℂ) * A i j

/-- At time `0` the homotopy is the diagonal of `A`. -/
theorem gershgorinHomotopy_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    gershgorinHomotopy A 0 = Matrix.diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases hij : i = j
  · simp [gershgorinHomotopy, hij, Matrix.diagonal]
  · simp [gershgorinHomotopy, hij, Matrix.diagonal]

/-- At time `1` the homotopy has returned to `A`. -/
theorem gershgorinHomotopy_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    gershgorinHomotopy A 1 = A := by
  ext i j
  by_cases hij : i = j
  · simp [gershgorinHomotopy, hij]
  · simp [gershgorinHomotopy, hij]

/-- The homotopy depends continuously on the time parameter. -/
theorem continuous_gershgorinHomotopy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Continuous (gershgorinHomotopy A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · simpa [gershgorinHomotopy, hij] using continuous_const
  · simp only [gershgorinHomotopy, hij]
    refine ((continuous_mul_const (A i j)).comp Complex.continuous_ofReal).congr fun _ ↦ rfl

/-- The closed Gershgorin disc centered at a diagonal entry. -/
def gershgorinDisc {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i : n) :
    Set ℂ :=
  Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖)

/-- A point lies in the `i`-th Gershgorin disc when its distance to `A i i` is at most the
off-diagonal absolute row sum. -/
theorem mem_gershgorinDisc_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {i : n} {z : ℂ} :
    z ∈ gershgorinDisc A i ↔ ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  rw [gershgorinDisc, Metric.mem_closedBall, dist_eq_norm]

section GershgorinCount

variable {n : Type*} [Fintype n] [DecidableEq n]

open Classical Metric Polynomial
open scoped Topology

/-- For `t ∈ [0, 1]` each Gershgorin disc of the homotopy sits inside the corresponding disc
of `A`. -/
theorem gershgorinDisc_homotopy_subset (A : Matrix n n ℂ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (i : n) : gershgorinDisc (gershgorinHomotopy A t) i ⊆ gershgorinDisc A i := by
  intro z hz
  rw [mem_gershgorinDisc_iff] at hz ⊢
  simp only [gershgorinHomotopy, ite_true] at hz
  refine hz.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp only [ite_eq_right hji, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht₀]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₁

/-- A diagonal entry lies in its own Gershgorin disc. -/
theorem diagonal_mem_gershgorinDisc (A : Matrix n n ℂ) (i : n) : A i i ∈ gershgorinDisc A i := by
  rw [mem_gershgorinDisc_iff, sub_self, norm_zero]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every characteristic root lies in some Gershgorin disc. -/
theorem exists_gershgorinDisc_of_mem_roots (A : Matrix n n ℂ) {z : ℂ}
    (hz : z ∈ A.charpoly.roots) : ∃ i, z ∈ gershgorinDisc A i := by
  have hroot : A.charpoly.IsRoot z := (mem_roots (Matrix.charpoly_monic A).ne_zero).mp hz
  have hμ : Module.End.HasEigenvalue A.toLin' z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' z).mpr
      (Matrix.charpoly_toLin' A ▸ hroot)
  simpa [gershgorinDisc] using eigenvalue_mem_ball hμ

/-- On `[0, 1]` every characteristic root of the homotopy lies in a Gershgorin disc of `A`. -/
theorem exists_gershgorinDisc_of_mem_roots_homotopy (A : Matrix n n ℂ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) {z : ℂ} (hz : z ∈ (gershgorinHomotopy A t).charpoly.roots) :
    ∃ i, z ∈ gershgorinDisc A i := by
  obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots (gershgorinHomotopy A t) hz
  exact ⟨i, gershgorinDisc_homotopy_subset A ht₀ ht₁ i hi⟩

/-- Closed balls of a small common radius about finitely many centres lie in prescribed
neighbourhoods and are pairwise more than twice that radius apart. -/
theorem exists_pos_closedBall_subset_and_lt_dist {T : Finset ℂ} {U : ℂ → Set ℂ}
    (hU : ∀ w ∈ T, U w ∈ 𝓝 w) : ∃ r > 0, (∀ w ∈ T, closedBall w r ⊆ U w) ∧
      ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, closedBall w r ⊆ U w :=
    (Finset.eventually_all T).2 fun w hw ↦ eventually_closedBall_subset (hU w hw)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' :=
    (Finset.eventually_all T).2 fun w _ ↦ (Finset.eventually_all T).2 fun w' _ ↦
      eventually_imp_distrib_left.2 fun hww ↦
        (eventually_lt_nhds (half_pos (dist_pos.mpr hww))).mono fun _ hr ↦ by linarith
  have hnear := (h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))
  obtain ⟨r, hr, hsub, hsep⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  exact ⟨r, mem_Ioi.mp hr, hsub, hsep⟩

/-- Evaluation of the characteristic polynomial converges uniformly on a sphere when the matrix
depends continuously on a real parameter. -/
theorem tendstoUniformlyOn_charpoly_eval_sphere {A : ℝ → Matrix n n ℂ} (hA : Continuous A)
    (t₀ : ℝ) (c : ℂ) (r : ℝ) : TendstoUniformlyOn (fun t z ↦ (A t).charpoly.eval z)
      (fun z ↦ (A t₀).charpoly.eval z) (𝓝 t₀) (sphere c r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let N : ℕ := Fintype.card n + 1
  let B : ℝ := ‖c‖ + |r|
  have hN : 0 < N := Nat.succ_pos _
  have hcoeff : ∀ i ∈ Finset.range N, ∀ᶠ t in 𝓝 t₀,
      ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i < ε / N := by
    intro i _
    have hlim : Tendsto (fun t ↦ ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i)
        (𝓝 t₀) (𝓝 0) := by
      have hcoeff : Tendsto (fun t ↦ (A t).charpoly.coeff i) (𝓝 t₀)
          (𝓝 ((A t₀).charpoly.coeff i)) :=
        ((Matrix.continuous_charpoly_coeff i).comp hA).tendsto t₀
      have hconst : Tendsto (fun _ : ℝ ↦ (A t₀).charpoly.coeff i) (𝓝 t₀)
          (𝓝 ((A t₀).charpoly.coeff i)) := tendsto_const_nhds
      have hsub := hcoeff.sub hconst
      rw [sub_self ((A t₀).charpoly.coeff i)] at hsub
      have hnorm := (continuous_norm.tendsto (0 : ℂ)).comp hsub
      rw [norm_zero] at hnorm
      have hpow : Tendsto (fun _ : ℝ ↦ B ^ i) (𝓝 t₀) (𝓝 (B ^ i)) := tendsto_const_nhds
      have hmul := hnorm.mul hpow
      rw [zero_mul] at hmul
      exact hmul
    refine (Metric.tendsto_nhds.mp hlim (ε / N) (div_pos hε (Nat.cast_pos.mpr hN))).mono
      fun t ht ↦ ?_
    have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (abs_nonneg _)
    rw [dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hB _))] at ht
    exact ht
  rw [← Finset.eventually_all] at hcoeff
  filter_upwards [hcoeff] with t ht z hz
  have hdeg (s : ℝ) : (A s).charpoly.natDegree + 1 = N := by
    rw [Matrix.charpoly_natDegree_eq_dim]
  have hsum : (A t).charpoly.eval z - (A t₀).charpoly.eval z = ∑ i ∈ Finset.range N,
      ((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i := by
    rw [eval_eq_sum_range, eval_eq_sum_range, hdeg t, hdeg t₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← sub_mul]
  rw [dist_eq_norm, ← norm_neg, neg_sub, hsum]
  refine (norm_sum_le _ _).trans_lt ?_
  have hterm : ∀ i ∈ Finset.range N,
      ‖((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i‖ < ε / N := by
    intro i hi
    have hzB : ‖z‖ ≤ B := by
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = dist z c + ‖c‖ := by rw [← dist_eq_norm]
        _ = r + ‖c‖ := by rw [mem_sphere.mp hz]
        _ ≤ |r| + ‖c‖ := by gcongr; exact le_abs_self r
        _ = B := add_comm _ _
    calc ‖((A t).charpoly.coeff i - (A t₀).charpoly.coeff i) * z ^ i‖
        = ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * ‖z‖ ^ i := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖(A t).charpoly.coeff i - (A t₀).charpoly.coeff i‖ * B ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzB i) (norm_nonneg _)
      _ < ε / N := ht i hi
  refine (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne') hterm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hN.ne')

/-- The analytic order of a nonzero polynomial is its root multiplicity. -/
private theorem analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, analyticOrderAt_eval hp, ENat.toNat_natCast]

/-- Inside a disc, the sum of analytic orders of a polynomial is the sum of its root
multiplicities. -/
private theorem finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p : ℂ[X]) (hp : p ≠ 0)
    (c : ℂ)
    (r : ℝ) : ∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ p.eval w) z =
      ∑ z ∈ p.roots.toFinset.filter (· ∈ ball c r), p.rootMultiplicity z := by
  classical
  simp_rw [analyticOrderNatAt_eval_eq_rootMultiplicity hp]
  have hs : (ball c r ∩ Function.support fun z ↦ p.rootMultiplicity z).Finite :=
    p.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      have hroot : p.IsRoot z :=
        (rootMultiplicity_pos hp).mp (Nat.pos_of_ne_zero (Function.mem_support.mp hz.2))
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot)
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hs]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  simp only [Set.Finite.mem_toFinset, mem_inter_iff, Function.mem_support, Finset.mem_filter,
    Multiset.mem_toFinset, mem_roots hp]
  constructor
  · intro ⟨hz, hmul⟩
    exact ⟨(rootMultiplicity_pos hp).mp (Nat.pos_of_ne_zero hmul), hz⟩
  · intro ⟨hroot, hz⟩
    exact ⟨hz, ((rootMultiplicity_pos hp).mpr hroot).ne'⟩

/-- Filtering characteristic roots by a predicate sums their multiplicities. -/
theorem card_roots_filter_eq_sum_rootMultiplicity (p : ℂ[X]) (U : Set ℂ) :
    (p.roots.filter (· ∈ U)).card =
      ∑ z ∈ p.roots.toFinset.filter (· ∈ U), p.rootMultiplicity z := by
  classical
  rw [← Multiset.toFinset_sum_count_eq (p.roots.filter (· ∈ U))]
  refine Finset.sum_congr ?_ fun z hz ↦ ?_
  · ext z
    simp [Multiset.mem_toFinset, Finset.mem_filter]
  · rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2, count_roots]

/-- If the balls about `S` are disjoint and contain every root, their multiplicity sums add up
to the number of roots. -/
theorem sum_rootMultiplicity_ball_eq_roots_card (p : ℂ[X]) (_hp : p ≠ 0) (S : Finset ℂ) {r : ℝ}
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hcover : ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r) :
    ∑ w ∈ S, ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z =
      p.roots.card := by
  classical
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  have hdisjT : Set.PairwiseDisjoint (S : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun z hz hz' ↦
      Set.disjoint_left.mp (hdisj hw hw' hne) (Finset.mem_filter.mp hz).2
        (Finset.mem_filter.mp hz').2
  have hunion : S.biUnion T = p.roots.toFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, _, hzT⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzT).1
    · intro hz
      obtain ⟨w, hw, hball⟩ := hcover z (Multiset.mem_toFinset.mp hz)
      exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hz, hball⟩⟩
  rw [← Finset.sum_biUnion hdisjT, hunion, ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun z _ ↦ (count_roots (a := z) p).symm

/-- A multiplicity sum over separated balls that already equals the number of roots leaves no
root outside those balls. -/
theorem forall_mem_ball_of_sum_rootMultiplicity (p : ℂ[X]) (hp : p ≠ 0) (S : Finset ℂ) {r : ℝ}
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hsum : ∑ w ∈ S, ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z =
      p.roots.card) :
    ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r := by
  classical
  intro z hz
  by_contra hmiss
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  have hdisjT : Set.PairwiseDisjoint (S : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun x hx hx' ↦
      Set.disjoint_left.mp (hdisj hw hw' hne) (Finset.mem_filter.mp hx).2
        (Finset.mem_filter.mp hx').2
  have hsub : S.biUnion T ⊆ p.roots.toFinset.erase z := by
    intro x hx
    have hxroot : x ∈ p.roots.toFinset := by
      obtain ⟨w, -, hxT⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxT).1
    refine Finset.mem_erase.mpr ⟨?_, hxroot⟩
    intro hxz
    subst hxz
    obtain ⟨w, hw, hxT⟩ := Finset.mem_biUnion.mp hx
    exact hmiss ⟨w, hw, (Finset.mem_filter.mp hxT).2⟩
  have hzS : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr hz
  have hpos : 0 < p.rootMultiplicity z :=
    (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp hz)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ ↦ Nat.zero_le (p.rootMultiplicity i)
  have hsumT : ∑ x ∈ S.biUnion T, p.rootMultiplicity x = p.roots.card := by
    rw [Finset.sum_biUnion hdisjT]
    exact hsum
  have htotal : ∑ x ∈ p.roots.toFinset, p.rootMultiplicity x = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun z _ ↦ (count_roots (a := z) p).symm
  rw [← htotal,
    ← Finset.sum_erase_add (s := p.roots.toFinset) (f := fun x ↦ p.rootMultiplicity x) hzS]
    at hsumT
  have hlt := lt_add_of_pos_right
    (∑ x ∈ p.roots.toFinset.erase z, p.rootMultiplicity x) hpos
  exact (hle.trans_lt hlt).ne hsumT

/-- Roots in `U` are the roots in the balls centred in `U`, once those balls miss `V` and every
root lies in `U ∪ V`. -/
theorem card_roots_filter_eq_sum_ball (p : ℂ[X]) (_hp : p ≠ 0) (U V : Set ℂ) (S : Finset ℂ)
    {r : ℝ} (hUV : ∀ z ∈ p.roots, z ∈ U ∪ V)
    (hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r))
    (hU : ∀ w ∈ S, w ∈ U → Disjoint (ball w r) V)
    (hV : ∀ w ∈ S, w ∉ U → Disjoint (ball w r) U)
    (hcover : ∀ z ∈ p.roots, ∃ w ∈ S, z ∈ ball w r) :
    (p.roots.filter (· ∈ U)).card = ∑ w ∈ S.filter (· ∈ U),
      ∑ z ∈ p.roots.toFinset.filter (· ∈ ball w r), p.rootMultiplicity z := by
  classical
  let T : ℂ → Finset ℂ := fun w ↦ p.roots.toFinset.filter (· ∈ ball w r)
  let SU := S.filter (· ∈ U)
  have hdisjT : Set.PairwiseDisjoint (SU : Set ℂ) T := fun w hw w' hw' hne ↦
    Finset.disjoint_left.mpr fun z hz hz' ↦ Set.disjoint_left.mp
      (hdisj (Finset.mem_of_mem_filter w hw) (Finset.mem_of_mem_filter w' hw') hne)
      (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz').2
  have hunion : SU.biUnion T = p.roots.toFinset.filter (· ∈ U) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hzT⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hwS, hwU⟩ := Finset.mem_filter.mp hw
      obtain ⟨hzroot, hzball⟩ := Finset.mem_filter.mp hzT
      refine Finset.mem_filter.mpr ⟨hzroot, ?_⟩
      have hzV : z ∉ V := Set.disjoint_left.mp (hU w hwS hwU) hzball
      exact (hUV z (Multiset.mem_toFinset.mp hzroot)).resolve_right hzV
    · intro hz
      obtain ⟨hzroot, hzU⟩ := Finset.mem_filter.mp hz
      obtain ⟨w, hwS, hzball⟩ := hcover z (Multiset.mem_toFinset.mp hzroot)
      have hwU : w ∈ U := by
        by_contra hwU
        exact Set.disjoint_left.mp (hV w hwS hwU) hzball hzU
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hwU⟩,
        Finset.mem_filter.mpr ⟨hzroot, hzball⟩⟩
  rw [card_roots_filter_eq_sum_rootMultiplicity, ← hunion, Finset.sum_biUnion hdisjT]

/-- At time `0` the roots in the selected union are the diagonal entries indexed by `I`. -/
theorem card_roots_filter_gershgorinHomotopy_zero (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) :
    ((gershgorinHomotopy A 0).charpoly.roots.filter
      (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = I.card := by
  classical
  let U : Set ℂ := ⋃ i ∈ I, gershgorinDisc A i
  rw [gershgorinHomotopy_zero, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have hmap : Finset.univ.val.map (fun i ↦ X - C (A i i)) =
      (Finset.univ.val.map fun i ↦ A i i).map fun a ↦ X - C a := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ rfl
  rw [hmap, roots_multiset_prod_X_sub_C, Multiset.filter_map, Multiset.card_map]
  have hmem (i : n) : A i i ∈ U ↔ i ∈ I := by
    constructor
    · intro hi
      by_contra hnot
      exact h.notMem_of_mem_left hi
        (mem_iUnion₂_of_mem hnot (diagonal_mem_gershgorinDisc A i))
    · intro hi
      exact mem_iUnion₂_of_mem hi (diagonal_mem_gershgorinDisc A i)
  dsimp only [U] at hmem
  rw [← Finset.filter_val, ← Finset.card_def]
  refine congrArg Finset.card ?_
  ext i
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hi⟩
    exact (hmem i).mp (by simpa [Function.comp_apply] using hi)
  · intro hi
    exact ⟨Finset.mem_univ _, by simpa [Function.comp_apply] using (hmem i).mpr hi⟩

/-- Along the Gershgorin homotopy, the number of roots in the selected union is locally constant
on `[0, 1]`. -/
theorem card_roots_filter_gershgorinHomotopy_eventually_eq (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 →
      ((gershgorinHomotopy A t).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card =
      ((gershgorinHomotopy A t₀).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card := by
  classical
  let U : Set ℂ := ⋃ i ∈ I, gershgorinDisc A i
  let V : Set ℂ := ⋃ i ∉ I, gershgorinDisc A i
  by_cases hI : I = ∅
  · subst hI
    filter_upwards with t _
    have hzero (s : ℝ) : ((gershgorinHomotopy A s).charpoly.roots.filter
        (fun z ↦ z ∈ ⋃ i ∈ (∅ : Finset n), gershgorinDisc A i)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z _
      simp
    exact (hzero t).trans (hzero t₀).symm
  · by_cases hJ : Iᶜ = ∅
    · have hIu : I = Finset.univ := (Finset.compl_eq_empty_iff I).mp hJ
      have hcard (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ((gershgorinHomotopy A t).charpoly.roots.filter
            (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = Fintype.card n := by
        have hmem : ∀ z ∈ (gershgorinHomotopy A t).charpoly.roots,
            z ∈ ⋃ i ∈ I, gershgorinDisc A i := by
          intro z hz
          obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots_homotopy A ht.1 ht.2 hz
          exact mem_iUnion₂_of_mem (hIu ▸ Finset.mem_univ i) hi
        rw [Multiset.filter_eq_self.mpr hmem,
          ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
      filter_upwards with t ht
      rw [hcard t ht, hcard t₀ ht₀]
    · let p : ℝ → ℂ[X] := fun t ↦ (gershgorinHomotopy A t).charpoly
      let S := (p t₀).roots.toFinset
      have hp (t : ℝ) : p t ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have hroot (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ (p t).roots) :
          z ∈ U ∪ V := by
        obtain ⟨i, hi⟩ := exists_gershgorinDisc_of_mem_roots_homotopy A ht.1 ht.2 hz
        by_cases hiI : i ∈ I
        · exact Or.inl (mem_iUnion₂_of_mem hiI hi)
        · exact Or.inr (mem_iUnion₂_of_mem hiI hi)
      have hUcl : IsClosed U := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
      have hVcl : IsClosed V := by
        have hVeq : V = ⋃ i ∈ Finset.univ.filter (· ∉ I), gershgorinDisc A i := by
          ext z
          simp [V, mem_iUnion, Finset.mem_filter, Finset.mem_univ]
        rw [hVeq]
        exact isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
      have hS : ∀ w ∈ S, w ∈ U ∨ w ∈ V := fun w hw ↦
        hroot t₀ ht₀ (Multiset.mem_toFinset.mp hw)
      obtain ⟨r, hr, hsub, hsep⟩ := exists_pos_closedBall_subset_and_lt_dist (T := S)
          (U := fun w ↦ if w ∈ U then Vᶜ else Uᶜ) fun w hw ↦ by
        by_cases hwU : w ∈ U
        · simpa [hwU] using hVcl.isOpen_compl.mem_nhds (h.notMem_of_mem_left hwU)
        · have hwV : w ∈ V := (hS w hw).resolve_left hwU
          simpa [hwU] using hUcl.isOpen_compl.mem_nhds (h.notMem_of_mem_right hwV)
      have hdisj : (S : Set ℂ).Pairwise fun w w' ↦ Disjoint (ball w r) (ball w' r) :=
        fun w hw w' hw' hne ↦ ball_disjoint_ball <| by linarith [hsep w hw w' hw' hne]
      have hballU (w) (hw : w ∈ S) (hwU : w ∈ U) : Disjoint (ball w r) V := by
        rw [Set.disjoint_left]
        intro z hz hzV
        have hsubw := hsub w hw
        rw [ite_eq_left hwU] at hsubw
        exact hsubw (ball_subset_closedBall hz) hzV
      have hballV (w) (hw : w ∈ S) (hwU : w ∉ U) : Disjoint (ball w r) U := by
        rw [Set.disjoint_left]
        intro z hz hzU
        have hsubw := hsub w hw
        rw [ite_eq_right hwU] at hsubw
        exact hsubw (ball_subset_closedBall hz) hzU
      have hsphere (w) (hw : w ∈ S) {z : ℂ} (hz : z ∈ sphere w r) : (p t₀).eval z ≠ 0 := by
        intro hzero
        have hzS : z ∈ S := Multiset.mem_toFinset.mpr ((mem_roots (hp t₀)).mpr hzero)
        have hdist : dist z w = r := mem_sphere.mp hz
        by_cases hzw : z = w
        · exact hr.ne' <| by simpa [hzw, dist_self] using hdist.symm
        · linarith [hsep z hzS w hw hzw, hdist]
      have hH : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ S,
          ∑ᶠ z ∈ ball w r, analyticOrderNatAt (fun ξ ↦ (p t).eval ξ) z =
            ∑ᶠ z ∈ ball w r, analyticOrderNatAt (fun ξ ↦ (p t₀).eval ξ) z := by
        rw [Finset.eventually_all]
        intro w hw
        exact TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
          ((AnalyticOnNhd.eval_polynomial (p t₀)).mono (subset_univ _))
          (Eventually.of_forall fun t ↦
            (AnalyticOnNhd.eval_polynomial (p t)).mono (subset_univ _))
          (tendstoUniformlyOn_charpoly_eval_sphere (continuous_gershgorinHomotopy A) t₀ w r)
          fun z hz ↦ hsphere w hw hz
      filter_upwards [hH] with t ht htI
      have heq (w) (hw : w ∈ S) :
          (∑ z ∈ (p t).roots.toFinset.filter (· ∈ ball w r), (p t).rootMultiplicity z) =
            ∑ z ∈ (p t₀).roots.toFinset.filter (· ∈ ball w r), (p t₀).rootMultiplicity z := by
        rw [← finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p t) (hp t) w r,
          ← finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity (p t₀) (hp t₀) w r]
        exact ht w hw
      have hcover0 : ∀ z ∈ (p t₀).roots, ∃ w ∈ S, z ∈ ball w r :=
        fun z hz ↦ ⟨z, Multiset.mem_toFinset.mpr hz, mem_ball_self hr⟩
      have hsum0 :
          ∑ w ∈ S, ∑ z ∈ (p t₀).roots.toFinset.filter (· ∈ ball w r), (p t₀).rootMultiplicity z =
            (p t₀).roots.card :=
        sum_rootMultiplicity_ball_eq_roots_card (p t₀) (hp t₀) S hdisj hcover0
      have hsumt :
          ∑ w ∈ S, ∑ z ∈ (p t).roots.toFinset.filter (· ∈ ball w r), (p t).rootMultiplicity z =
            (p t).roots.card := by
        rw [Finset.sum_congr rfl fun w hw ↦ heq w hw, hsum0,
          ← (IsAlgClosed.splits (p t₀)).natDegree_eq_card_roots,
          ← (IsAlgClosed.splits (p t)).natDegree_eq_card_roots,
          Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
      have hcovert : ∀ z ∈ (p t).roots, ∃ w ∈ S, z ∈ ball w r :=
        forall_mem_ball_of_sum_rootMultiplicity (p t) (hp t) S hdisj hsumt
      rw [card_roots_filter_eq_sum_ball (p t) (hp t) U V S (fun z hz ↦ hroot t htI hz) hdisj
          hballU hballV hcovert,
        card_roots_filter_eq_sum_ball (p t₀) (hp t₀) U V S (fun z hz ↦ hroot t₀ ht₀ hz) hdisj
          hballU hballV hcover0]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      exact heq w (Finset.mem_of_mem_filter w hw)

end GershgorinCount

/-- The closed Gershgorin disc does not depend on the equality decision procedure. -/
private theorem gershgorinDisc_decidableEq {n : Type*} [Fintype n] (d₁ d₂ : DecidableEq n)
    (A : Matrix n n ℂ) (i : n) :
    @gershgorinDisc n _ d₁ A i = @gershgorinDisc n _ d₂ A i := by
  unfold gershgorinDisc
  refine congrArg (Metric.closedBall (A i i)) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext j
  simp [Finset.mem_erase]

/-- **Gap 2.12.** A union of Gershgorin discs disjoint from all the others contains
exactly as many characteristic roots, counted with multiplicity, as indices. -/
theorem card_roots_filter_mem_gershgorinDiscs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (I : Finset n)
    (h : Disjoint (⋃ i ∈ I, gershgorinDisc A i) (⋃ i ∉ I, gershgorinDisc A i)) :
    letI := Classical.propDecidable
    (A.charpoly.roots.filter (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card = I.card := by
  let instEq : DecidableEq n := inferInstance
  let d₀ : DecidableEq n := fun a b ↦ Classical.propDecidable (a = b)
  have hdisc (i : n) := gershgorinDisc_decidableEq instEq d₀ A i
  have h' : Disjoint (⋃ i ∈ I, @gershgorinDisc n _ d₀ A i)
      (⋃ i ∉ I, @gershgorinDisc n _ d₀ A i) := by
    simpa [hdisc] using h
  classical
  let : DecidableEq n := d₀
  let count : Icc (0 : ℝ) 1 → ℕ := fun t ↦
    ((gershgorinHomotopy A t.1).charpoly.roots.filter
      (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card
  have hloc : IsLocallyConstant count := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    refine (mem_nhds_subtype _ t₀ _).2 ⟨_,
      card_roots_filter_gershgorinHomotopy_eventually_eq A I h' t₀.2, fun t ht ↦ ?_⟩
    simpa [count] using ht t.2
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hconst := hloc.apply_eq_of_isPreconnected hpre.isPreconnected_univ
    (x := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (y := ⟨1, right_mem_Icc.mpr zero_le_one⟩) (mem_univ _) (mem_univ _)
  have hzero := card_roots_filter_gershgorinHomotopy_zero A I h'
  calc (A.charpoly.roots.filter (fun z ↦ z ∈ ⋃ i ∈ I, gershgorinDisc A i)).card
      = count ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by simp [count, gershgorinHomotopy_one]
    _ = count ⟨0, left_mem_Icc.mpr zero_le_one⟩ := hconst.symm
    _ = I.card := by simpa [count] using hzero

/-- **Gap 2.13.** Bauer--Fike in the Euclidean operator norm. -/
theorem exists_norm_sub_eigenvalue_le_of_diagonalization {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (S : (Matrix (Fin n) (Fin n) 𝕜)ˣ) (eigs : Fin n → 𝕜)
    (E : Matrix (Fin n) (Fin n) 𝕜) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 ((S : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal eigs *
      (↑S⁻¹ : Matrix (Fin n) (Fin n) 𝕜) + E)) :
    ∃ i, ‖μ - eigs i‖ ≤ ‖(S : Matrix (Fin n) (Fin n) 𝕜)‖ *
      ‖(↑S⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖ * ‖E‖ := by
  by_contra! hgap
  let M := Matrix (Fin n) (Fin n) 𝕜
  let T : M := ↑S⁻¹
  let K := ‖(S : M)‖ * ‖T‖ * ‖E‖
  let D : M := Matrix.diagonal fun i ↦ μ - eigs i
  let V : M := Matrix.diagonal fun i ↦ (μ - eigs i)⁻¹
  let F : M := T * E * (S : M)
  have hK : 0 ≤ K := by positivity
  have hne (i : Fin n) : μ - eigs i ≠ 0 := norm_pos_iff.mp (hK.trans_lt (hgap i))
  have hDV : D * V = 1 := by
    dsimp only [D, V, M]
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [mul_inv_cancel₀ (hne _)] using (Matrix.diagonal_one (n := Fin n) (α := 𝕜))
  have hnormF : ‖F‖ ≤ K :=
    (Matrix.l2_opNorm_mul ..).trans <| (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul ..)
      (norm_nonneg _)).trans_eq (by dsimp only [K]; ring)
  have hnormV : ‖V‖ * K < 1 := by
    have hK' : ‖(K : 𝕜)‖ = K := by rw [RCLike.norm_ofReal, abs_of_nonneg hK]
    dsimp only [V, M]
    rw [Matrix.l2_opNorm_diagonal, mul_comm, ← hK', ← norm_smul]
    refine (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hK', norm_inv, ← div_eq_mul_inv,
      div_lt_one (norm_pos_iff.mpr (hne i))]
    exact hgap i
  have hunit : IsUnit (1 - V * F) := isUnit_one_sub_of_norm_lt_one <|
    ((Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_left hnormF (norm_nonneg V))).trans_lt
      hnormV
  have hfactor : D - F = D * (1 - V * F) := by
    rw [Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, hDV, one_mul]
  have hD : D = μ • (1 : M) - Matrix.diagonal eigs := by
    dsimp only [D, M]
    rw [← Matrix.diagonal_sub, Matrix.smul_one_eq_diagonal]
  have hDF : IsUnit (D - F) := hfactor ▸ (isUnit_iff_exists_inv.mpr ⟨V, hDV⟩).mul hunit
  rw [hD] at hDF
  apply spectrum.mem_iff.mp hμ
  rw [Algebra.algebraMap_eq_smul_one,
    sub_units_conj_add_eq S (fun y ↦ by rw [smul_one_mul, mul_smul_one])]
  exact (S.isUnit.mul hDF).mul S⁻¹.isUnit

/-- Euclidean least-squares optimality, including rank-deficient designs. -/
def MinimizesLeastSquares {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : EuclideanSpace 𝕜 (Fin m)) (x : EuclideanSpace 𝕜 (Fin n)) : Prop :=
  ∀ y, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖

/-- Least-squares optimality is the pointwise comparison against all trial vectors. -/
theorem minimizesLeastSquares_iff {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin m))
    (x : EuclideanSpace 𝕜 (Fin n)) :
    MinimizesLeastSquares A b x ↔ ∀ y, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖ :=
  Iff.rfl

/-- **Gap 2.15.** Perturbation bounds for the solution and residual of a full-column-rank
least-squares problem. -/
theorem MinimizesLeastSquares.injective_and_norm_sub_div_le {m n : ℕ}
    {A D : Matrix (Fin m) (Fin (n + 1)) ℝ} {b d : EuclideanSpace ℝ (Fin m)}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} {ε : ℝ}
    (hA : Function.Injective A.toEuclideanLin) (hx₀ : x ≠ 0) (hb₀ : b ≠ 0)
    (hx : MinimizesLeastSquares A b x) (hy : MinimizesLeastSquares (A + D) (b + d) y)
    (hε : 0 ≤ ε) (hD : ‖D‖ ≤ ε * ‖A‖) (hd : ‖d‖ ≤ ε * ‖b‖)
    (hsmall : (‖A‖ / A.toEuclideanLin.singularValues n) * ε < 1) :
    let κ := ‖A‖ / A.toEuclideanLin.singularValues n
    let r := b - A.toEuclideanLin x
    let s := b + d - (A + D).toEuclideanLin y
    Function.Injective (A + D).toEuclideanLin ∧
      ‖x - y‖ / ‖x‖ ≤ κ * ε / (1 - κ * ε) * (2 + (κ + 1) * ‖r‖ / (‖A‖ * ‖x‖)) ∧
      ‖r - s‖ / ‖b‖ ≤ (1 + 2 * κ) * ε := by
  sorry

/-- Open Euclidean pseudospectrum, expressed by an approximate unit eigenvector. -/
def pseudospectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) : Set ℂ :=
  {z | ∃ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 ∧ ‖z • v - A.toEuclideanLin v‖ < ε}

/-- A point of the pseudospectrum has a unit vector with residual below `ε`. -/
theorem mem_pseudospectrum_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ pseudospectrum A ε ↔
      ∃ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 ∧ ‖z • v - A.toEuclideanLin v‖ < ε := Iff.rfl

/-- The pseudospectrum is empty for `ε ≤ 0`. -/
theorem pseudospectrum_eq_empty_of_nonpos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hε : ε ≤ 0) : pseudospectrum A ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hv⟩ ↦ (hε.trans (norm_nonneg _)).not_gt hv

/-- **Gap 2.16.** The residual description of the open pseudospectrum agrees with the
perturbation description. -/
theorem mem_pseudospectrum_iff_exists_mem_spectrum_add {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {ε : ℝ} (z : ℂ) :
    z ∈ pseudospectrum A ε ↔ ∃ E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E) := by
  let clm := Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
  have heig (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      z ∈ spectrum ℂ B ↔ ∃ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0 ∧
        B.toEuclideanLin v = z • v := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLpLinAlgEquiv (R := ℂ) 2) B,
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩
    · rintro ⟨v, hv, hB⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hB, hv⟩
  constructor
  · rintro ⟨v, hv, hres⟩
    let L := InnerProductSpace.rankOne ℂ (z • v - A.toEuclideanLin v) v
    let E := clm.symm L
    have hE : clm E = L := clm.apply_symm_apply _
    have hEv : clm E v = z • v - A.toEuclideanLin v := by
      rw [hE]
      simp only [L, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv,
        RCLike.ofReal_one, one_pow, one_smul]
    refine ⟨E, ?_, (heig _).mpr ⟨v, ?_, ?_⟩⟩
    · rwa [← Matrix.l2_opNorm_toEuclideanCLM, hE, InnerProductSpace.norm_rankOne, hv, mul_one]
    · exact fun hzero ↦ by simp [hzero] at hv
    · have hAdd : (A + E).toEuclideanLin v =
          A.toEuclideanLin v + clm E v := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_add]
        rfl
      rw [hAdd, hEv, add_sub_cancel]
  · rintro ⟨E, hE, hspec⟩
    obtain ⟨v, hv, hAv⟩ := (heig _).mp hspec
    let w := ((‖v‖ : ℂ)⁻¹) • v
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hAw : clm (A + E) w = z • w := by
      dsimp only [w]
      have hAv' : clm (A + E) v = z • v := hAv
      rw [map_smul, hAv', smul_comm]
    have hres : z • w - A.toEuclideanLin w = clm E w := by
      have hA' : clm A w = A.toEuclideanLin w := rfl
      rw [← hAw, map_add, add_apply, hA', add_sub_cancel_left]
    refine ⟨w, hw, ?_⟩
    rw [hres]
    exact ((clm E).le_opNorm w).trans_lt (by
      rwa [hw, mul_one, Matrix.l2_opNorm_toEuclideanCLM])

/-- **Gap 2.16.** The residual description of the open pseudospectrum agrees with the
least-singular-value description. -/
theorem mem_pseudospectrum_iff_singularValues_lt {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {ε : ℝ} (z : ℂ) :
    z ∈ pseudospectrum A ε ↔
      ((z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) - A).toEuclideanLin.singularValues n <
        ε := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := z • 1 - A
  have hB (v : EuclideanSpace ℂ (Fin (n + 1))) :
      B.toEuclideanLin v = z • v - A.toEuclideanLin v := by
    simp only [B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  constructor
  · rintro ⟨v, hv, hres⟩
    have hmin := singularValues_last_mul_norm_le B v
    rw [hv, mul_one, hB] at hmin
    exact hmin.trans_lt hres
  · intro h
    obtain ⟨v, hv, hBv⟩ := exists_norm_toEuclideanLin_eq_singularValues_last B
    rw [hB] at hBv
    exact ⟨v, hv, hBv.trans_lt h⟩

/-- **Gap 2.16.** Every connected component of the pseudospectrum contains an eigenvalue. -/
theorem connectedComponentIn_pseudospectrum_inter_spectrum_nonempty {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} {z : ℂ}
    (hz : z ∈ pseudospectrum A ε) :
    (connectedComponentIn (pseudospectrum A ε) z ∩ spectrum ℂ A).Nonempty := by
  sorry

/-- For an invertible square matrix, the Euclidean operator norm of the inverse is reciprocal
to the least singular value. -/
private theorem norm_inv_eq_inv_singularValues_last {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hB : IsUnit B) :
    ‖B⁻¹‖ = (B.toEuclideanLin.singularValues n)⁻¹ := by
  let clm := Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := 𝕜)
  let s := B.toEuclideanLin.singularValues n
  have hmul : clm B * clm B⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), map_one]
  have hinv : clm B⁻¹ * clm B = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), map_one]
  obtain ⟨v, hv, hBv⟩ := exists_norm_toEuclideanLin_eq_singularValues_last B
  have heq : clm B⁻¹ (B.toEuclideanLin v) = v :=
    congrArg (fun L : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] _ ↦ L v) hinv
  have hnorm : 1 ≤ ‖B⁻¹‖ * s := by
    have h := (clm B⁻¹).le_opNorm (B.toEuclideanLin v)
    rwa [heq, hv, hBv, Matrix.l2_opNorm_toEuclideanCLM] at h
  have hs : 0 < s := by
    refine lt_of_le_of_ne (B.toEuclideanLin.singularValues_nonneg n) (Ne.symm fun hzero ↦ ?_)
    rw [hzero, mul_zero] at hnorm
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hnorm
  refine le_antisymm ?_ ((inv_eq_one_div s).symm ▸ (div_le_iff₀ hs).mpr hnorm)
  rw [← Matrix.l2_opNorm_toEuclideanCLM B⁻¹]
  refine (clm B⁻¹).opNorm_le_bound (inv_nonneg.mpr hs.le) fun w ↦ ?_
  have heq' : B.toEuclideanLin (clm B⁻¹ w) = w :=
    congrArg (fun L : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] _ ↦ L w) hmul
  rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
  exact (singularValues_last_mul_norm_le B _).trans_eq (congrArg norm heq')

/-- **Gap 2.16.** The resolvent description has an explicit pole branch at eigenvalues. -/
theorem mem_pseudospectrum_iff_resolvent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    z ∈ pseudospectrum A ε ↔ z ∈ spectrum ℂ A ∨
      ε⁻¹ < ‖(z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A)⁻¹‖ := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := z • 1 - A
  by_cases hs : z ∈ spectrum ℂ A
  · have hmem := (mem_pseudospectrum_iff_exists_mem_spectrum_add A z).mpr
      ⟨0, by simpa only [norm_zero] using hε, by simpa only [add_zero] using hs⟩
    exact iff_of_true hmem (.inl hs)
  · have hB : IsUnit B := by
      refine not_not.mp ?_
      simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, B] using hs
    have hσ : 0 < B.toEuclideanLin.singularValues n := by
      have hinj : Function.Injective B.toEuclideanLin := by
        intro v w h
        apply WithLp.ofLp_injective 2
        have hdet := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
        exact Matrix.mulVec_injective_of_det_ne_zero hdet (congrArg WithLp.ofLp h)
      exact (B.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp hinj)
        n (by simp [finrank_euclideanSpace])
    rw [or_iff_right hs, mem_pseudospectrum_iff_singularValues_lt,
      norm_inv_eq_inv_singularValues_last B hB, inv_lt_inv₀ hε hσ]

/-- A leading singular frame is an orthonormal collection of paired singular vectors
corresponding to the first singular values. -/
def IsLeadingSingularFrame {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (U : Matrix (Fin m) (Fin r) ℂ) (V : Matrix (Fin n) (Fin r) ℂ) : Prop :=
  let S := Matrix.diagonal fun j : Fin r ↦ (A.toEuclideanLin.singularValues j.val : ℂ)
  Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ A * V = U * S ∧ Aᴴ * U = V * S

/-- A leading singular frame has orthonormal columns that map to each other under `A` and `Aᴴ`
with the leading singular values as weights. -/
theorem isLeadingSingularFrame_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin r) ℂ} {V : Matrix (Fin n) (Fin r) ℂ} :
    IsLeadingSingularFrame A U V ↔
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        A * V = U * Matrix.diagonal (fun j : Fin r ↦ (A.toEuclideanLin.singularValues j : ℂ)) ∧
        Aᴴ * U = V * Matrix.diagonal (fun j : Fin r ↦ (A.toEuclideanLin.singularValues j : ℂ)) :=
  Iff.rfl

/-- **Gap 2.18.** Wedin's bound on the maximum principal sine, expressed by the
directed residuals of the two orthogonal projectors. The case `a = 0` is the exact rank-`r`
case; for `r = 0` both sides are trivial. -/
theorem max_norm_sub_projection_mul_le_of_singular_gap {m n r : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℂ}
    {UA UB : Matrix (Fin m) (Fin r) ℂ} {VA VB : Matrix (Fin n) (Fin r) ℂ}
    (hA : IsLeadingSingularFrame A UA VA) (hB : IsLeadingSingularFrame B UB VB)
    (hr : r < min m n) {a δ : ℝ} (hδ : 0 < δ)
    (hgap₁ : A.toEuclideanLin.singularValues r ≤ a)
    (hgap₂ : a + δ ≤ B.toEuclideanLin.singularValues (r - 1)) :
    max ‖(1 - UA * UAᴴ) * UB‖ ‖(1 - VA * VAᴴ) * VB‖ ≤ ‖B - A‖ / δ := by
  sorry

end NASC
