module

public import NASC.Support.BestApproximation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.PSeries
import Mathlib.Data.Sym.Card
import NASC.LowRankApproximation
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Approximation complexity and reduced models

Sparse-grid dimension, tractability and greedy widths, holomorphic parametric solves,
POD, residual certification, empirical interpolation, and linear system reduction. Matrix
norms are the `L²` operator norms of the scope `Matrix.Norms.L2Operator`, and singular values
are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin`. TauCeti's range-projection
identity turns the POD subspace into a matrix with orthonormal columns. The tractability
criterion uses Mathlib’s inverse-square series and comparisons of finite and infinite sums.

## Main definitions

* `NASC.SparseGridIndex`: the index set of the hierarchical sparse-grid nodes.
* `NASC.kolmogorovWidth`: the Kolmogorov `n`-width of a set.
* `NASC.stateSpaceTransfer`: the transfer function of a linear state-space system.

## Main results

* `NASC.card_sparseGridIndex`: the number of sparse-grid nodes.
* `NASC.polynomial_tractability_iff_summable_tail`: polynomial tractability of linear problems.
* `NASC.weak_greedy_error_two_mul_le`: convergence of the weak greedy algorithm.
* `NASC.exists_analyticOnNhd_parametric_inverse`: holomorphy of parametric solution maps.
* `NASC.isLeast_pod_snapshot_error_sq`: optimality of proper orthogonal decomposition.
* `NASC.residual_dualNorm_error_bounds`: residual-based error certification.
* `NASC.exists_empiricalInterpolator`: empirical interpolation and its Lebesgue constant.
* `NASC.balancedTruncation_stable_transfer_error`: the balanced truncation error bound.
* `NASC.projection_transfer_right_interpolation`: tangential interpolation by projection.
-/

public section

noncomputable section

namespace NASC

open Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-- Sparse-grid hierarchical indices: level vectors `l` of total level below `n`, and for each
coordinate one of the $2^{l_j}$ odd nodes of the offset level $l_j$. -/
def SparseGridIndex (d n : ℕ) : Type :=
  Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n}, ∀ j : Fin d, Fin (2 ^ (l.val j).val)

/-- The concrete finite indexing of the sparse-grid hierarchical nodes. -/
instance instFintypeSparseGridIndex (d n : ℕ) : Fintype (SparseGridIndex d n) :=
  inferInstanceAs (Fintype (Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n},
    ∀ j : Fin d, Fin (2 ^ (l.val j).val)))

/-- The defining formula of `NASC.SparseGridIndex`. -/
theorem sparseGridIndex_def (d n : ℕ) :
    SparseGridIndex d n =
      Σ l : {l : Fin d → Fin n // ∑ j, (l j).val < n}, ∀ j : Fin d, Fin (2 ^ (l.val j).val) :=
  (rfl)

/-- Level vectors of fixed total level are equivalent to multisets of coordinate labels. -/
private def sparseGridLevelEquiv (d n : ℕ) (i : Fin n) :
    {l : {l : Fin d → Fin n // ∑ j, (l j).val < n} //
      ∑ j, (l.val j).val = i.val} ≃ Sym (Fin d) i.val := by
  let e : {l : {l : Fin d → Fin n // ∑ j, (l j).val < n} //
      ∑ j, (l.val j).val = i.val} ≃ {l : Fin d → ℕ // ∑ j, l j = i.val} :=
    { toFun := fun l ↦ ⟨fun j ↦ (l.val.val j).val, l.property⟩
      invFun := fun l ↦
        let x (j : Fin d) : Fin n := ⟨l.val j, by
          have hj : l.val j ≤ ∑ k, l.val k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          exact hj.trans_lt (l.property.symm ▸ i.isLt)⟩
        ⟨⟨x, l.property.symm ▸ i.isLt⟩, l.property⟩
      left_inv := fun l ↦ Subtype.ext (Subtype.ext (funext fun j ↦ Fin.ext rfl))
      right_inv := fun l ↦ Subtype.ext (funext fun _ ↦ rfl) }
  exact e.trans (Sym.equivNatSumOfFintype (Fin d) i.val).symm

/-- **Gap 24.2.** The sparse-grid node count is the weighted sum of the
numbers of level vectors at each total level. -/
theorem card_sparseGridIndex (d n : ℕ) (hd : 0 < d) :
    Fintype.card (SparseGridIndex d n) =
      ∑ i ∈ Finset.range n, 2 ^ i * (d - 1 + i).choose (d - 1) := by
  classical
  let L := {l : Fin d → Fin n // ∑ j, (l j).val < n}
  let level (l : L) : Fin n := ⟨∑ j, (l.val j).val, l.property⟩
  calc
    Fintype.card (SparseGridIndex d n) = ∑ l : L, 2 ^ (level l).val := by
      have h : Fintype.card (Σ l : L, ∀ j : Fin d, Fin (2 ^ (l.val j).val)) =
          ∑ l : L, Fintype.card (∀ j : Fin d, Fin (2 ^ (l.val j).val)) :=
        Fintype.card_sigma
      have he : Fintype.card (SparseGridIndex d n) = Fintype.card (Σ l : L,
          ∀ j : Fin d, Fin (2 ^ (l.val j).val)) :=
        Fintype.card_congr (Equiv.cast (sparseGridIndex_def d n))
      rw [he]
      simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, level] using h
    _ = ∑ p : Σ i : Fin n, {l : L // level l = i}, 2 ^ p.1.val :=
      Fintype.sum_equiv (Equiv.sigmaFiberEquiv level).symm _ _ (fun _ ↦ rfl)
    _ = ∑ i : Fin n, ∑ _ : {l : L // level l = i}, 2 ^ i.val :=
      Fintype.sum_sigma (fun p : Σ i : Fin n, {l : L // level l = i} ↦ 2 ^ p.1.val)
    _ = ∑ i : Fin n, 2 ^ i.val * (d - 1 + i.val).choose (d - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcard : Fintype.card {l : L // level l = i} = Fintype.card (Sym (Fin d) i.val) :=
        Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Fin.ext_iff).trans
          (sparseGridLevelEquiv d n i))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Sym.card_sym_eq_choose,
        Fintype.card_fin, mul_comm]
      have he : d + i.val - 1 = i.val + (d - 1) := by omega
      rw [he, Nat.choose_symm_add, add_comm]
      rfl
    _ = _ := Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i * (d - 1 + i).choose (d - 1)) n

/-- Substitute the accuracy that makes the information cost bound equal to the
chosen index. -/
private theorem rpow_le_sq_div_of_tractability {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hmono : Antitone u) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, u n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-p))
    {k : ℕ} (hk : a < k) : u k ^ p ≤ (a / (k : ℝ)) ^ 2 := by
  let b := a / (k : ℝ)
  have hk₀ : 0 < (k : ℝ) := ha.trans hk
  have hb : 0 < b := div_pos ha hk₀
  have hb₁ : b < 1 := (div_lt_one hk₀).mpr hk
  let ε := b ^ p⁻¹
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hb _, Real.rpow_lt_one hb.le hb₁ (inv_pos.mpr hp)⟩
  have hεp : ε ^ p = b := Real.rpow_inv_rpow hb.le hp.ne'
  obtain ⟨n, hn, hn'⟩ := h ε hε
  have heq : a * ε ^ (-p) = k := by
    rw [Real.rpow_neg hε.1.le, hεp]
    dsimp only [b]
    field_simp
  rw [heq] at hn'
  have hnk : n ≤ k := by exact_mod_cast hn'
  calc
    u k ^ p ≤ (ε ^ (2 : ℕ)) ^ p := Real.rpow_le_rpow (hu k) ((hmono hnk).trans hn) hp.le
    _ = (ε ^ p) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast_mul hε.1.le, ← Real.rpow_mul_natCast hε.1.le, mul_comm]
    _ = b ^ 2 := by rw [hεp]

/-- The inverse squares of the positive integers are summable. -/
private theorem summable_inv_nat_add_one_sq : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- A polynomial cost bound yields a summable tail by comparison with the
inverse squares. -/
private theorem summable_tail_of_tractability {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hmono : Antitone u) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, u n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-p)) :
    let m := Nat.ceil (2 * a)
    Summable (fun j : ℕ ↦ u (m + j) ^ p) ∧
      (∑' j : ℕ, u (m + j) ^ p) ≤ a ^ 2 * ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹ := by
  let m := Nat.ceil (2 * a)
  have ham : a < (m : ℝ) := (by linarith : a < 2 * a).trans_le (Nat.le_ceil _)
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (ha.trans ham))
  have hle (j : ℕ) : u (m + j) ^ p ≤ a ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hmj : a < ((m + j : ℕ) : ℝ) := ham.trans_le (by exact_mod_cast Nat.le_add_right m j)
    refine (rpow_le_sq_div_of_tractability hu hmono ha hp h hmj).trans ?_
    rw [div_pow, div_eq_mul_inv]
    gcongr
    exact_mod_cast (show j + 1 ≤ m + j by omega)
  have hs := summable_inv_nat_add_one_sq.mul_left (a ^ 2)
  have hsum := hs.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hu (m + j)) _) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left]

/-- An antitone sequence whose power tail is summable is bounded at any index by
the corresponding arithmetic mean of the tail. -/
private theorem le_of_tsum_rpow_le {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hmono : Antitone u)
    {m k : ℕ} {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hS : Summable (fun j : ℕ ↦ u (m + j) ^ t))
    (h : (∑' j : ℕ, u (m + j) ^ t) ≤ ((k : ℝ) + 1) * b ^ t) : u (m + k) ≤ b := by
  apply (Real.rpow_le_rpow_iff (hu _) hb ht).mp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  calc
    ((k : ℝ) + 1) * u (m + k) ^ t = ∑ j ∈ Finset.range (k + 1), u (m + k) ^ t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ j ∈ Finset.range (k + 1), u (m + j) ^ t := by
      refine Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow (hu _) (hmono ?_) ht.le
      exact Nat.add_le_add_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) m
    _ ≤ ∑' j : ℕ, u (m + j) ^ t := hS.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (hu _) _
    _ ≤ _ := h

/-- A polynomial tractability bound implies summability of a suitable power of
the dimension-scaled spectral tails. -/
private theorem summable_tail_of_polynomial_tractability (σ : ℕ → ℕ → ℝ)
    (hpos : ∀ d j, 0 ≤ σ d j) (hmono : ∀ d, Antitone (σ d)) :
    (∃ C p q : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ (d : ℕ), 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)) →
    (∃ D C p q t : ℝ, 0 < D ∧ 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < t ∧
      ∀ d : ℕ, 0 < d →
        let m := Nat.ceil (D * (d : ℝ) ^ p)
        Summable (fun j : ℕ ↦ σ d (m + j) ^ t) ∧
          (∑' j : ℕ, σ d (m + j) ^ t) ≤ C * (d : ℝ) ^ q) := by
  rintro ⟨C, p, q, hC, hp, hq, h⟩
  let K := ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹
  have hK : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 * C, C ^ 2 * K, q, q * 2, p + 1, by positivity, by positivity, hq,
    by positivity, by positivity, ?_⟩
  intro d hd
  let a := C * (d : ℝ) ^ q
  have ha : 0 < a := mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hd) _)
  have he (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ a * ε ^ (-(p + 1)) := by
    obtain ⟨n, hn, hn'⟩ := h d hd ε hε
    exact ⟨n, hn, hn'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by linarith)) ha.le)⟩
  have ht := summable_tail_of_tractability (hpos d) (hmono d) ha (by positivity) he
  rw [show 2 * a = 2 * C * (d : ℝ) ^ q by dsimp [a]; ring] at ht
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  change a ^ 2 * K = C ^ 2 * K * (d : ℝ) ^ (q * 2)
  dsimp only [a]
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _) q 2]
  norm_num
  ring

/-- **Gap 24.4.** Polynomial tractability is equivalent to a dimension-scaled
summability condition on the tail of the squared singular values. Each side forces
`σ d j → 0`, so decay is not assumed. -/
theorem polynomial_tractability_iff_summable_tail (σ : ℕ → ℕ → ℝ)
    (hpos : ∀ d j, 0 ≤ σ d j) (hmono : ∀ d, Antitone (σ d)) :
    (∃ C p q : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ (d : ℕ), 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∃ n : ℕ, σ d n ≤ ε ^ 2 ∧ (n : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)) ↔
    (∃ D C p q t : ℝ, 0 < D ∧ 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < t ∧
      ∀ d : ℕ, 0 < d →
        let m := Nat.ceil (D * (d : ℝ) ^ p)
        Summable (fun j : ℕ ↦ σ d (m + j) ^ t) ∧
          (∑' j : ℕ, σ d (m + j) ^ t) ≤ C * (d : ℝ) ^ q) := by
  constructor
  · exact summable_tail_of_polynomial_tractability σ hpos hmono
  · rintro ⟨D, C, p, q, t, hD, hC, hp, hq, ht, h⟩
    refine ⟨D + C + 2, 2 * t, max p q, by positivity, by positivity,
      hp.trans (le_max_left _ _), ?_⟩
    intro d hd ε hε
    let a := (d : ℝ) ^ max p q
    let e := ε ^ (2 * t)
    let m := Nat.ceil (D * (d : ℝ) ^ p)
    let k := Nat.ceil (C * (d : ℝ) ^ q / e)
    have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have ha : 1 ≤ a := Real.one_le_rpow hd₁ (hp.trans (le_max_left _ _))
    have he : 0 < e := Real.rpow_pos_of_pos hε.1 _
    have he₁ : 1 ≤ e⁻¹ := by
      apply (one_le_inv₀ he).mpr
      exact Real.rpow_le_one hε.1.le hε.2.le (by positivity)
    have hα := Real.rpow_le_rpow_of_exponent_le hd₁ (le_max_left p q)
    have hβ := Real.rpow_le_rpow_of_exponent_le hd₁ (le_max_right p q)
    have hk : C * (d : ℝ) ^ q ≤ (k : ℝ) * e := (div_le_iff₀ he).mp (Nat.le_ceil _)
    have hsq : (ε ^ (2 : ℕ)) ^ t = e := by
      dsimp only [e]
      rw [Real.rpow_mul hε.1.le, Real.rpow_ofNat]
    obtain ⟨hsum, hbound⟩ := h d hd
    refine ⟨m + k, le_of_tsum_rpow_le (hpos d) (hmono d) ht (by positivity) hsum ?_, ?_⟩
    · rw [hsq]
      exact hbound.trans (hk.trans (mul_le_mul_of_nonneg_right (by linarith) he.le))
    · rw [Nat.cast_add, Real.rpow_neg hε.1.le]
      have ha' : 1 ≤ a * e⁻¹ := one_le_mul_of_one_le_of_one_le ha he₁
      have hm₁ : (m : ℝ) ≤ D * a * e⁻¹ + a * e⁻¹ := by
        refine (Nat.ceil_lt_add_one (show 0 ≤ D * (d : ℝ) ^ p by positivity)).le.trans ?_
        have hx : D * (d : ℝ) ^ p ≤ D * a * e⁻¹ := by
          calc
            _ ≤ D * a := mul_le_mul_of_nonneg_left hα hD.le
            _ ≤ _ := le_mul_of_one_le_right (by positivity) he₁
        exact add_le_add hx ha'
      have hk₁ : (k : ℝ) ≤ C * a * e⁻¹ + a * e⁻¹ := by
        refine (Nat.ceil_lt_add_one (show 0 ≤ C * (d : ℝ) ^ q / e by positivity)).le.trans ?_
        rw [div_eq_mul_inv]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hC)
          (inv_nonneg.mpr he.le)) ha'
      exact (add_le_add hm₁ hk₁).trans_eq (by ring)

/-- Kolmogorov width over finite-dimensional linear subspaces. Nonempty compact
input sets give bounded errors for every candidate subspace. For a set with unbounded
errors the inner real `sSup` is the junk value `0`, so the definition is meant for bounded
sets. -/
def kolmogorovWidth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (n : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
    d = sSup ((bestApproximationError (V : Set H)) '' K)}

/-- The defining formula of `NASC.kolmogorovWidth`. -/
theorem kolmogorovWidth_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (n : ℕ) :
    kolmogorovWidth K n =
      sInf {d : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
        d = sSup ((bestApproximationError (V : Set H)) '' K)} :=
  (rfl)

/-- **Gap 24.6.** The Hilbert-space weak greedy error is bounded by the geometric
mean of the initial and optimal $n$-width errors after $2n$ selections. -/
theorem weak_greedy_error_two_mul_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (hK : IsCompact K)
    (g : ℕ → H) (hg : ∀ n, g n ∈ K) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    let V := fun n ↦ Submodule.span ℝ (range (fun j : Fin n ↦ g j.val))
    let err := fun n ↦ sSup ((bestApproximationError (V n : Set H)) '' K)
    (∀ n, γ * err n ≤ bestApproximationError (V n : Set H) (g n)) →
    ∀ n : ℕ, 0 < n → err (2 * n) ≤
      γ⁻¹ * Real.sqrt (2 * kolmogorovWidth K 0 * kolmogorovWidth K n) := by
  sorry

/-- **Gap 24.7.** Affine parametric solution maps are holomorphic on the
Neumann region, where the convergent operator series represents the solution. -/
theorem exists_analyticOnNhd_parametric_inverse {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E ≃L[ℂ] E) (B : X →L[ℂ] (E →L[ℂ] E)) (f : E) :
    let S := {x : X | ‖(A.symm : E →L[ℂ] E).comp (B x)‖ < 1}
    ∃ u : X → E, AnalyticOnNhd ℂ u S ∧ ∀ x ∈ S,
      A (u x) + B x (u x) = f ∧ (∀ v, A v + B x v = f → v = u x) ∧
      u x = ∑' j : ℕ, ((-(A.symm : E →L[ℂ] E).comp (B x)) ^ j) (A.symm f) := by
  let T : X →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E E E (A.symm : E →L[ℂ] E)).comp B
  let L : X → (E →L[ℂ] E) := fun x ↦ 1 - (-T x)
  let ev := ContinuousLinearMap.apply ℂ E (A.symm f)
  have hnorm (x : X) (hx : ‖(A.symm : E →L[ℂ] E).comp (B x)‖ < 1) : ‖-T x‖ < 1 := by
    simpa only [norm_neg, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
      using hx
  refine ⟨fun x ↦ ev (Ring.inverse (L x)), ?_, ?_⟩
  · intro x hx
    have hL : AnalyticAt ℂ L x := analyticAt_const.sub (T.analyticAt x).neg
    have hu : IsUnit (L x) := isUnit_one_sub_of_norm_lt_one (hnorm x hx)
    exact (ev.analyticAt _).comp ((analyticOnNhd_inverse (𝕜 := ℂ) (A := E →L[ℂ] E)
      _ hu).comp hL)
  · intro x hx
    have hs := hnorm x hx
    have hu : IsUnit (L x) := isUnit_one_sub_of_norm_lt_one hs
    have hL (v : E) : L x v = A.symm (A v + B x v) := by
      simp only [L, T, sub_neg_eq_add, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, map_add,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · apply A.symm.injective
      rw [← hL]
      exact congrArg (fun M : E →L[ℂ] E ↦ M (A.symm f)) (Ring.mul_inverse_cancel _ hu)
    · intro v hv
      have hv' : L x v = A.symm f := by rw [hL, hv]
      calc
        v = (Ring.inverse (L x)) (L x v) :=
          (congrArg (fun M : E →L[ℂ] E ↦ M v) (Ring.inverse_mul_cancel _ hu)).symm
        _ = _ := congrArg (fun w : E ↦ (Ring.inverse (L x) : E →L[ℂ] E) w) hv'
    · exact ((hasSum_geom_series_inverse (-T x) hs).mapL ev).tsum_eq.symm

/-- An orthogonal projector in Euclidean coordinates is the column Gram product of an
orthonormal frame for its range. -/
private theorem exists_toEuclideanLin_mul_transpose_eq_starProjection {m k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hV : Module.finrank ℝ V = k) :
    ∃ Q : Matrix (Fin m) (Fin k) ℝ, Qᵀ * Q = 1 ∧
      (Q * Qᵀ).toEuclideanLin = V.starProjection.toLinearMap := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let J := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let Q := Matrix.toEuclideanLin.symm J.toLinearMap
  have hQ : Q.toEuclideanLin = J.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hQT : Qᵀ.toEuclideanLin = J.toLinearMap.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ]
  refine ⟨Q, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    calc
      (Qᵀ * Q).toEuclideanLin = Qᵀ.toEuclideanLin ∘ₗ Q.toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 _ _
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin := by
        rw [hQT, hQ, J.adjoint_comp_self']
        exact (Matrix.toLpLin_one (R := ℝ) (n := Fin k) (p := 2)).symm
  · have hJ : J.toContinuousLinearMap.range = V := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (b.repr.symm y).property
      · intro hx
        refine ⟨b.repr ⟨x, hx⟩, ?_⟩
        simp [J]
    have hproj (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) [W.HasOrthogonalProjection]
        (hW : J.toContinuousLinearMap.range = W) :
        J.toContinuousLinearMap ∘L J.toContinuousLinearMap.adjoint = W.starProjection := by
      subst W
      exact ContinuousLinearMap.comp_adjoint_eq_starProjection_range
        (B := J.toContinuousLinearMap) J.isometry
    calc
      (Q * Qᵀ).toEuclideanLin = Q.toEuclideanLin ∘ₗ Qᵀ.toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 _ _
      _ = V.starProjection.toLinearMap := by
        rw [hQ, hQT]
        exact congrArg ContinuousLinearMap.toLinearMap (hproj V hJ)

/-- **Gap 24.8.** POD minimizes the sum of squared Euclidean snapshot projection defects
(the squared Frobenius norm of `S - V Vᵀ S`) over orthonormal bases `V` of rank `k`, and the
minimum is the tail of the squared singular values. An energy inner product is handled by
transforming the snapshots first. -/
theorem isLeast_pod_snapshot_error_sq {m n k : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ m) :
    IsLeast {e : ℝ | ∃ V : Matrix (Fin m) (Fin k) ℝ, Vᵀ * V = 1 ∧
      e = ∑ i, ∑ j, (S i j - (V * Vᵀ * S) i j) ^ 2}
      (∑ j ∈ Finset.Ico k (min m n), S.toEuclideanLin.singularValues j ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, htail⟩ := exists_finrank_eq_sum_sq_norm_sub_projection_eq Sᵀ k
    obtain ⟨Q, hQ, hQQ⟩ := exists_toEuclideanLin_mul_transpose_eq_starProjection V
      (hV.trans (min_eq_right hk))
    let B := Matrix.toEuclideanLin.symm
      (Sᵀ.toEuclideanLin.comp V.starProjection.toLinearMap)
    have hB : B = (Q * Qᵀ * S)ᵀ := by
      apply Matrix.toEuclideanLin.injective
      calc
        B.toEuclideanLin = Sᵀ.toEuclideanLin.comp V.starProjection.toLinearMap :=
          Matrix.toEuclideanLin.apply_symm_apply _
        _ = (Sᵀ * (Q * Qᵀ)).toEuclideanLin := by
          rw [← hQQ]
          exact (Matrix.toLpLin_mul_same 2 _ _).symm
        _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have ht : ∑ i, ∑ j, ‖Sᵀ i j - B i j‖ ^ 2 =
        ∑ i ∈ Finset.Ico k (min n m), Sᵀ.toEuclideanLin.singularValues i ^ 2 := htail
    have hσ : Sᵀ.toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [hB, hσ, min_comm n m] at ht
    simp only [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs] at ht
    rw [Finset.sum_comm] at ht
    exact ⟨Q, hQ, ht.symm⟩
  · rintro _ ⟨Q, _, rfl⟩
    have hr : (Q * Qᵀ * S).rank ≤ k :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width Q))
    have h := (isLeast_rankApproximation_frobenius_sq S k).2
      ⟨Q * Qᵀ * S, hr, rfl⟩
    simpa only [Real.norm_eq_abs, sq_abs] using h

/-- **Gap 24.9.** Continuity and inf-sup bound the reduced-model error
in terms of the residual dual norm. -/
theorem residual_dualNorm_error_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] StrongDual ℝ V) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hA : ‖A‖ ≤ γ) (hinf : ∀ v, β * ‖v‖ ≤ ‖A v‖)
    (u v : V) :
    ‖A u - A v‖ / γ ≤ ‖u - v‖ ∧ ‖u - v‖ ≤ ‖A u - A v‖ / β := by
  rw [← map_sub]
  exact ⟨(div_le_iff₀ hγ).2 (by
    calc
      ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm _
      _ ≤ ‖u - v‖ * γ := by
        rw [mul_comm ‖u - v‖ γ]
        exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)),
    (le_div_iff₀ hβ).2 (by simpa only [mul_comm] using hinf (u - v))⟩

/-- The partial empirical interpolant after the indicated number of nodal corrections. -/
private def empiricalInterpolationPartial {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X) :
    ℕ → (C(X, ℝ) →L[ℝ] C(X, ℝ)) :=
  Nat.rec 0 fun j P ↦ if hj : j < m then
    P + ((ContinuousMap.evalCLM ℝ (x ⟨j, hj⟩)).comp (ContinuousLinearMap.id ℝ _ - P)).smulRight
      (ρ ⟨j, hj⟩)
    else P

/-- Each successive empirical interpolation step corrects the residual at the next node. -/
private theorem empiricalInterpolationPartial_succ {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X) (hj : j < m)
    (f : C(X, ℝ)) :
    empiricalInterpolationPartial ρ x (j + 1) f =
      empiricalInterpolationPartial ρ x j f +
        (f (x ⟨j, hj⟩) - empiricalInterpolationPartial ρ x j f (x ⟨j, hj⟩)) • ρ ⟨j, hj⟩ := by
  simp only [empiricalInterpolationPartial, dite_eq_left hj]
  rfl

/-- The partial empirical interpolation operator has norm at most two to the number of
corrections, minus one. -/
private theorem norm_empiricalInterpolationPartial_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hnorm : ∀ i, ‖ρ i‖ ≤ 1) (hj : j ≤ m) :
    ‖empiricalInterpolationPartial ρ x j‖ ≤ (2 : ℝ) ^ j - 1 := by
  induction j with
  | zero =>
    have hzero : empiricalInterpolationPartial ρ x 0 = 0 := rfl
    rw [hzero, ContinuousLinearMap.opNorm_zero, pow_zero, sub_self]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    have hpow : 1 ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hpow) fun f ↦ ?_
    let P := empiricalInterpolationPartial ρ x j
    let u := x ⟨j, hj'⟩
    have hprev : ‖P f‖ ≤ ((2 : ℝ) ^ j - 1) * ‖f‖ :=
      (P.le_opNorm f).trans (mul_le_mul_of_nonneg_right (ih hj'.le) (norm_nonneg _))
    rw [empiricalInterpolationPartial_succ ρ x hj']
    calc
      _ ≤ ‖P f‖ + ‖f u - P f u‖ * ‖ρ ⟨j, hj'⟩‖ := by
        simpa only [norm_smul] using norm_add_le (P f) ((f u - P f u) • ρ ⟨j, hj'⟩)
      _ ≤ ‖P f‖ + (‖f‖ + ‖P f‖) := by
        refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _)).trans ?_)
        rw [mul_one]
        exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm u)
          ((P f).norm_coe_le_norm u))
      _ ≤ _ := by rw [pow_succ]; linarith only [hprev]

/-- The partial interpolant lies in the supplied span and is exact at the processed nodes. -/
private theorem empiricalInterpolationPartial_interpolates {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hdiag : ∀ i, ρ i (x i) = 1) (htri : ∀ i k, i < k → ρ k (x i) = 0)
    (hj : j ≤ m) (f : C(X, ℝ)) :
    empiricalInterpolationPartial ρ x j f ∈ Submodule.span ℝ (range ρ) ∧
      ∀ i : Fin m, i.val < j → empiricalInterpolationPartial ρ x j f (x i) = f (x i) := by
  induction j with
  | zero => exact ⟨Submodule.zero_mem _, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    have ⟨hspan, hexact⟩ := ih hj'.le
    constructor
    · rw [empiricalInterpolationPartial_succ ρ x hj']
      exact Submodule.add_mem _ hspan (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · intro i hi
      rw [empiricalInterpolationPartial_succ ρ x hj', ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | he
      · rw [hexact i hlt, htri i ⟨j, hj'⟩ hlt, mul_zero, add_zero]
      · have heq : i = (⟨j, hj'⟩ : Fin m) := Fin.ext he
        rw [heq, hdiag, mul_one, add_sub_cancel]

/-- The partial interpolant reproduces each basis function whose node has been processed.
On the remaining basis functions all the processed corrections are zero. -/
private theorem empiricalInterpolationPartial_apply_basis {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {m j : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hdiag : ∀ i, ρ i (x i) = 1) (htri : ∀ i k, i < k → ρ k (x i) = 0)
    (hj : j ≤ m) (i : Fin m) :
    empiricalInterpolationPartial ρ x j (ρ i) = if i.val < j then ρ i else 0 := by
  induction j with
  | zero =>
    have hzero : empiricalInterpolationPartial ρ x 0 = 0 := rfl
    rw [hzero, ite_eq_right (Nat.not_lt_zero i.val)]
    rfl
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_le hj
    rw [empiricalInterpolationPartial_succ ρ x hj', ih hj'.le]
    rcases lt_trichotomy i.val j with hlt | he | hgt
    · simp only [ite_eq_left hlt, ite_eq_left (hlt.trans (Nat.lt_succ_self j)), sub_self,
        zero_smul, add_zero]
    · rw [ite_eq_right (he.not_lt), ite_eq_left (Nat.lt_succ_of_le he.le)]
      have hi : i = (⟨j, hj'⟩ : Fin m) := Fin.ext he
      rw [← hi, hdiag, ContinuousMap.zero_apply, sub_zero, one_smul, zero_add]
    · simp only [ite_eq_right (not_lt.mpr hgt.le),
        ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hgt)), htri ⟨j, hj'⟩ i hgt,
        ContinuousMap.zero_apply, sub_zero, zero_smul, zero_add]

/-- **Gap 24.10.** Unit lower triangular empirical interpolation has operator norm
at most $2^m-1$, and reproduces the supplied empirical basis. -/
theorem exists_empiricalInterpolator {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (ρ : Fin m → C(X, ℝ)) (x : Fin m → X)
    (hnorm : ∀ j, ‖ρ j‖ ≤ 1) (hdiag : ∀ j, ρ j (x j) = 1)
    (htri : ∀ i j, i < j → ρ j (x i) = 0) :
    ∃ I : C(X, ℝ) →L[ℝ] C(X, ℝ), ‖I‖ ≤ (2 : ℝ) ^ m - 1 ∧
      (∀ j, I (ρ j) = ρ j) ∧
      ∀ f, (∀ j, I f (x j) = f (x j)) ∧ I f ∈ Submodule.span ℝ (range ρ) := by
  refine ⟨empiricalInterpolationPartial ρ x m,
    norm_empiricalInterpolationPartial_le ρ x hnorm le_rfl, ?_, ?_⟩
  · intro i
    rw [empiricalInterpolationPartial_apply_basis ρ x hdiag htri le_rfl,
      ite_eq_left i.isLt]
  · intro f
    obtain ⟨hs, he⟩ := empiricalInterpolationPartial_interpolates ρ x hdiag htri le_rfl f
    exact ⟨fun i ↦ he i i.isLt, hs⟩

/-- Transfer function `C (z - A)⁻¹ B` of real state-space matrices evaluated at a complex
argument. At an eigenvalue `z` of `A` the junk inverse is `0`, and so is the value. -/
def stateSpaceTransfer {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin p) (Fin m) ℂ :=
  C.map Complex.ofReal * (z • 1 - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal

/-- The defining formula of `NASC.stateSpaceTransfer`. -/
theorem stateSpaceTransfer_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    stateSpaceTransfer A B C z =
      C.map Complex.ofReal * (z • 1 - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal :=
  (rfl)

/-- **Gap 24.11.** The leading block of a stable balanced realization is stable
and has transfer error bounded by twice the discarded Hankel singular values. -/
theorem balancedTruncation_stable_transfer_error {r k m p : ℕ} (hk : 0 < k) (hr : 0 < r)
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (B : Matrix (Fin (r + k)) (Fin m) ℝ) (C : Matrix (Fin p) (Fin (r + k)) ℝ)
    (η : Fin (r + k) → ℝ) (hpos : ∀ i, 0 < η i) (hord : Antitone η)
    (hgap : η ⟨r, by omega⟩ < η ⟨r - 1, by omega⟩)
    (hstable : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0)
    (hP : A * Matrix.diagonal η + Matrix.diagonal η * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * Matrix.diagonal η + Matrix.diagonal η * A + Cᵀ * C = 0) :
    let ix : Fin r → Fin (r + k) := Fin.castLE (by omega)
    let Aᵣ := A.submatrix ix ix
    let Bᵣ := B.submatrix ix id
    let Cᵣ := C.submatrix id ix
    (∀ z ∈ spectrum ℂ (Aᵣ.map Complex.ofReal), z.re < 0) ∧ ∀ ω : ℝ,
      ‖stateSpaceTransfer A B C (ω * Complex.I) -
        stateSpaceTransfer Aᵣ Bᵣ Cᵣ (ω * Complex.I)‖ ≤
        2 * ∑ i : Fin k, η (Fin.natAdd r i) := by
  sorry

/-- **Gap 24.12.** A right tangential interpolation condition follows when the
full resolvent response lies in the trial range and the projected pencil is invertible.
This is linear algebra over any field. -/
theorem projection_transfer_right_interpolation {K : Type*} [Field K] {n r m p : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin p) (Fin n) K) (V W : Matrix (Fin n) (Fin r) K)
    (t : Fin m → K) (hM : M.det ≠ 0) (hMr : (Wᵀ * M * V).det ≠ 0)
    (hV : ∃ x : Fin r → K, V *ᵥ x = M⁻¹ *ᵥ (B *ᵥ t)) :
    (C * M⁻¹ * B) *ᵥ t = (C * V * (Wᵀ * M * V)⁻¹ * Wᵀ * B) *ᵥ t := by
  obtain ⟨x, hx⟩ := hV
  have hB : B *ᵥ t = M *ᵥ (V *ᵥ x) := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), one_mulVec]
  have hW : (Wᵀ * M * V)⁻¹ *ᵥ (Wᵀ *ᵥ (B *ᵥ t)) = x := by
    rw [hB, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ Wᵀ M,
      Matrix.mul_assoc _ (Wᵀ * M) V,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMr), one_mulVec]
  calc
    (C * M⁻¹ * B) *ᵥ t = C *ᵥ (V *ᵥ x) := by rw [hx, mulVec_mulVec, mulVec_mulVec]
    _ = C *ᵥ (V *ᵥ ((Wᵀ * M * V)⁻¹ *ᵥ (Wᵀ *ᵥ (B *ᵥ t)))) := by rw [hW]
    _ = _ := by simp only [mulVec_mulVec, Matrix.mul_assoc]

end NASC
