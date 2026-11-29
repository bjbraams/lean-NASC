module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Topology.MetricSpace.Contracting

/-!
# One-step and multistep methods for initial value problems

Euler polygons, variable-step convergence, Runge--Kutta stages and rooted trees, collocation,
linear multistep order and stability. See section 14 of the gap catalogue.

## Main definitions

* `NASC.RungeKuttaTableau`: the coefficients `(A, b, c)` of an `s`-stage method, with
  `RungeKuttaTableau.IsStageSolution` (the stage equations) and `RungeKuttaTableau.update`.
* `NASC.RungeKuttaTree`: rooted trees with ordered children, with `order`, `density`,
  `orderedWeight`, the elementary weights `stageWeight`, `weight` and the elementary
  differential `differential`.
* `NASC.RungeKuttaTableau.HasAutonomousOrder`: classical order on smooth autonomous problems.
* `NASC.multistepPolynomial`, `NASC.IsZeroStable`, `NASC.MultistepHasOrder`,
  `NASC.bdfPolynomial`: linear multistep methods.

## Main results

* `NASC.exists_eulerPolygon_uniform_limit`, `NASC.oneStep_final_error_le`.
* `NASC.RungeKuttaTableau.existsUnique_stages`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight` (Butcher),
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_simplifying`,
  `NASC.RungeKuttaTableau.hasAutonomousOrder_of_collocation`,
  `NASC.RungeKuttaTableau.exists_update_bSeries`.
* `NASC.multistepHasOrder_iff_defect_isBigO`, `NASC.isZeroStable_iff_bounded_recurrence`,
  `NASC.multistep_order_le_dahlquist` (first Dahlquist barrier),
  `NASC.isZeroStable_bdfPolynomial_iff`.
-/

public section

noncomputable section

namespace NASC

open Set Filter Polynomial Asymptotics
open scoped Matrix Topology Interval

/-- **Gap 14.1.** Euler polygons converge uniformly on the certified Picard rectangle.
An interpolant is described by its value at every point of each mesh interval. -/
theorem exists_eulerPolygon_uniform_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) {a b M L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hf : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2)
      (Icc t₀ (t₀ + a) ×ˢ Metric.closedBall y₀ b))
    (hbd : ∀ t ∈ Icc t₀ (t₀ + a), ∀ y ∈ Metric.closedBall y₀ b, ‖f t y‖ ≤ M)
    (hLip : ∀ t ∈ Icc t₀ (t₀ + a), ∀ x ∈ Metric.closedBall y₀ b,
      ∀ y ∈ Metric.closedBall y₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖) :
    let T := t₀ + min a (b / M)
    ∃ u : ℝ → E, u t₀ = y₀ ∧
      (∀ t ∈ Icc t₀ T, u t ∈ Metric.closedBall y₀ b ∧
        HasDerivWithinAt u (f t (u t)) (Icc t₀ T) t) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t : Fin (n + 1) → ℝ)
        (y : Fin (n + 1) → E), StrictMono t → t 0 = t₀ → t (Fin.last n) = T → y 0 = y₀ →
        (∀ i : Fin n, t i.succ - t i.castSucc ≤ δ ∧
          y i.succ = y i.castSucc + (t i.succ - t i.castSucc) • f (t i.castSucc) (y i.castSucc)) →
        ∀ (i : Fin n) (s : ℝ), s ∈ Icc (t i.castSucc) (t i.succ) →
          ‖u s - (y i.castSucc + (s - t i.castSucc) • f (t i.castSucc) (y i.castSucc))‖ ≤ ε := by
  sorry

/-- A one-step error bound propagates across one nonnegative increment of the exponential
comparison bound. The offset is the ratio of the local error coefficient to the growth rate. -/
theorem step_error_le_exponential {e e' B a d a' : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (he : e ≤ B * (Real.exp a - 1))
    (hstep : e' ≤ (1 + d) * e + d * B) (ha' : a' = a + d) :
    e' ≤ B * (Real.exp a' - 1) := by
  have hrec : e' + B ≤ (1 + d) * (e + B) := by linarith only [hstep]
  have hshift : e + B ≤ B * Real.exp a := by linarith only [he]
  have hbound : e' + B ≤ B * Real.exp a' := calc
    _ ≤ (1 + d) * (e + B) := hrec
    _ ≤ (1 + d) * (B * Real.exp a) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ ≤ Real.exp d * (B * Real.exp a) :=
      mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp d)
        (mul_nonneg hB (Real.exp_pos _).le)
    _ = _ := by rw [ha', Real.exp_add]; ring
  linarith only [hbound]

/-- **Gap 14.4.** An order-$p$ local defect and a Lipschitz increment function give the
variable-step one-step convergence bound. (For `n > 0` the step hypotheses force `0 < h` and
`0 ≤ C`; for `n = 0` both sides vanish.) -/
theorem oneStep_final_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (u : ℝ → E) (y : Fin (n + 1) → E)
    (Φ : ℝ → E → ℝ → E) (p : ℕ) {h C L : ℝ} (hL : 0 < L)
    (h₀ : y 0 = u (t 0))
    (hstep : ∀ i : Fin n,
      let d := t i.succ - t i.castSucc
      d ≤ h ∧ y i.succ = y i.castSucc + d • Φ (t i.castSucc) (y i.castSucc) d ∧
        ‖u (t i.succ) - u (t i.castSucc) - d • Φ (t i.castSucc) (u (t i.castSucc)) d‖ ≤
          C * d ^ (p + 1))
    (hLip : ∀ t x z d, ‖Φ t x d - Φ t z d‖ ≤ L * ‖x - z‖) :
    ‖u (t (Fin.last n)) - y (Fin.last n)‖ ≤
      h ^ p * (C / L) * (Real.exp (L * (t (Fin.last n) - t 0)) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp only [Fin.last_zero, h₀, sub_self, norm_zero, mul_zero, Real.exp_zero, le_refl]
  have hd (i : Fin n) : 0 < t i.succ - t i.castSucc :=
    sub_pos.mpr (ht Fin.castSucc_lt_succ)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hh : 0 < h := (hd i₀).trans_le (hstep i₀).1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hstep i₀).2.2) (pow_pos (hd i₀) _)
  let B := h ^ p * (C / L)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hh.le _) (div_nonneg hC hL.le)
  let e (i : Fin (n + 1)) := ‖u (t i) - y i‖
  have he : ∀ i, e i ≤ B * (Real.exp (L * (t i - t 0)) - 1) := by
    refine Fin.induction ?_ (fun i ih ↦ ?_)
    · simp only [e, h₀, sub_self, norm_zero, mul_zero, Real.exp_zero, sub_self, le_refl]
    let d := t i.succ - t i.castSucc
    have hdi : 0 < d := hd i
    obtain ⟨hdh, hy, hdef⟩ := hstep i
    let defect := u (t i.succ) - u (t i.castSucc) - d • Φ (t i.castSucc) (u (t i.castSucc)) d
    let inc := Φ (t i.castSucc) (u (t i.castSucc)) d - Φ (t i.castSucc) (y i.castSucc) d
    have hdecomp : u (t i.succ) - y i.succ =
        (u (t i.castSucc) - y i.castSucc) + d • inc + defect := by
      have hy' : y i.succ = y i.castSucc + d • Φ (t i.castSucc) (y i.castSucc) d := hy
      rw [hy']
      simp only [inc, defect, smul_sub]
      abel
    have hloc : C * d ^ (p + 1) ≤ L * d * B := by
      rw [pow_succ]
      calc
        C * (d ^ p * d) ≤ C * (h ^ p * d) := by gcongr
        _ = L * d * B := by dsimp only [B]; field_simp
    have hrec : e i.succ ≤ (1 + L * d) * e i.castSucc + L * d * B := by
      calc
        e i.succ ≤ e i.castSucc + ‖d • inc‖ + ‖defect‖ := by
          dsimp only [e]
          rw [hdecomp]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ e i.castSucc + d * (L * e i.castSucc) + C * d ^ (p + 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdi]
          have hinc := mul_le_mul_of_nonneg_left
            (hLip (t i.castSucc) (u (t i.castSucc)) (y i.castSucc) d) hdi.le
          exact add_le_add (add_le_add le_rfl hinc) hdef
        _ ≤ (1 + L * d) * e i.castSucc + L * d * B := by linarith only [hloc]
    exact step_error_le_exponential hB (mul_nonneg hL.le hdi.le) ih hrec
      (by dsimp only [d]; ring)
  exact he (Fin.last n)

/-- Coefficients of a Runge--Kutta tableau. -/
structure RungeKuttaTableau (s : ℕ) where
  /-- Stage matrix. -/
  A : Matrix (Fin s) (Fin s) ℝ
  /-- Final weights. -/
  b : Fin s → ℝ
  /-- Stage abscissas. -/
  c : Fin s → ℝ

namespace RungeKuttaTableau

variable {s : ℕ} (T : RungeKuttaTableau s)

/-- The implicit Runge--Kutta stage equations at time $t$. -/
def IsStageSolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) : Prop :=
  ∀ i, Y i = y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j)

/-- The defining property of `IsStageSolution`. -/
theorem isStageSolution_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) :
    T.IsStageSolution f t h y Y ↔ ∀ i, Y i = y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j) :=
  Iff.rfl

/-- The Runge--Kutta update from a specified solution of the stage equations. -/
def update {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) : E :=
  y + h • ∑ j, T.b j • f (t + T.c j * h) (Y j)

/-- The defining formula of `update`. -/
theorem update_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) (Y : Fin s → E) :
    T.update f t h y Y = y + h • ∑ j, T.b j • f (t + T.c j * h) (Y j) := by
  rfl

/-- **Gap 14.5.** The stage equations have a unique solution under the
maximum absolute row sum contraction criterion. -/
theorem existsUnique_stages {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t h : ℝ) (y : E) {L q : ℝ} (hL : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1)
    (hf : ∀ t x z, ‖f t x - f t z‖ ≤ L * ‖x - z‖)
    (hcontract : ∀ i, |h| * L * (∑ j, |T.A i j|) ≤ q) :
    ∃! Y : Fin s → E, T.IsStageSolution f t h y Y := by
  let Φ : (Fin s → E) → Fin s → E := fun Y i ↦ y + h • ∑ j, T.A i j • f (t + T.c j * h) (Y j)
  have hlip (Y Z : Fin s → E) : dist (Φ Y) (Φ Z) ≤ q * dist Y Z := by
    refine (dist_pi_le_iff (mul_nonneg hq dist_nonneg)).2 fun i ↦ ?_
    have heq : Φ Y i - Φ Z i =
        h • ∑ j, T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j)) := by
      simp only [Φ, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    have hterm (j : Fin s) : ‖T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j))‖ ≤
        |T.A i j| * (L * dist Y Z) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hf _ _ _).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using dist_le_pi_dist Y Z j) hL
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖∑ j, T.A i j • (f (t + T.c j * h) (Y j) - f (t + T.c j * h) (Z j))‖
        ≤ |h| * ∑ j, |T.A i j| * (L * dist Y Z) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
            (abs_nonneg h)
      _ = |h| * L * (∑ j, |T.A i j|) * dist Y Z := by rw [← Finset.sum_mul]; ring
      _ ≤ q * dist Y Z := mul_le_mul_of_nonneg_right (hcontract i) dist_nonneg
  have hK : ContractingWith (⟨q, hq⟩ : NNReal) Φ :=
    ⟨NNReal.coe_lt_coe.mp hq', LipschitzWith.of_dist_le_mul fun Y Z ↦ hlip Y Z⟩
  refine ⟨ContractingWith.fixedPoint Φ hK, fun i ↦ ?_, fun Y hY ↦ ?_⟩
  · exact (congrFun (ContractingWith.fixedPoint_isFixedPt (f := Φ) hK) i).symm
  · exact hK.fixedPoint_unique (funext fun i ↦ (hY i).symm)

end RungeKuttaTableau

/-- A finite rooted tree with ordered children. -/
inductive RungeKuttaTree
  /-- The tree with a root whose `m` ordered children are the given subtrees. -/
  | node (m : ℕ) (child : Fin m → RungeKuttaTree)

namespace RungeKuttaTree

/-- Number of vertices of a rooted tree. -/
def order : RungeKuttaTree → ℕ
  | .node _ f => 1 + ∑ i, order (f i)

/-- The order of a tree is one plus the orders of its children. -/
theorem order_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).order = 1 + ∑ i, (f i).order := by
  rw [order]

/-- Tree density, the product of the subtree orders at every vertex. -/
def density : RungeKuttaTree → ℕ
  | t@(.node _ f) => t.order * ∏ i, density (f i)

/-- The density of a tree is its order times the densities of its children. -/
theorem density_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).density = (node m f).order * ∏ i, (f i).density := by
  rw [density]

/-- Product of the factorials of the numbers of children. This denominator
works when summing over ordered rooted trees. -/
def orderedWeight : RungeKuttaTree → ℕ
  | .node m f => m.factorial * ∏ i, orderedWeight (f i)

/-- The ordered weight of a tree is `m!` times the ordered weights of its `m` children. -/
theorem orderedWeight_node (m : ℕ) (f : Fin m → RungeKuttaTree) :
    (node m f).orderedWeight = m.factorial * ∏ i, (f i).orderedWeight := by
  rw [orderedWeight]

/-- The elementary Runge--Kutta stage weight of a tree. -/
def stageWeight {s : ℕ} (T : RungeKuttaTableau s) : RungeKuttaTree → Fin s → ℝ
  | .node _ f, i => ∏ k, ∑ j, T.A i j * stageWeight T (f k) j

/-- The stage weight recursion `Φᵢ(t) = ∏ₖ ∑ⱼ aᵢⱼ Φⱼ(tₖ)` over the children `tₖ`. -/
theorem stageWeight_node {s : ℕ} (T : RungeKuttaTableau s) (m : ℕ)
    (f : Fin m → RungeKuttaTree) (i : Fin s) :
    (node m f).stageWeight T i = ∏ k, ∑ j, T.A i j * (f k).stageWeight T j := by
  rw [stageWeight]

/-- The elementary Runge--Kutta weight of a tree. -/
def weight {s : ℕ} (T : RungeKuttaTableau s) (t : RungeKuttaTree) : ℝ :=
  ∑ i, T.b i * t.stageWeight T i

/-- The defining formula of `weight`. -/
theorem weight_def {s : ℕ} (T : RungeKuttaTableau s) (t : RungeKuttaTree) :
    t.weight T = ∑ i, T.b i * t.stageWeight T i := by
  rfl

/-- The elementary differential of a rooted tree for an autonomous vector field. -/
def differential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (y : E) : RungeKuttaTree → E
  | .node m c => iteratedFDeriv ℝ m f y (fun i ↦ differential f y (c i))

/-- The elementary differential of a tree is the `m`-th derivative of `f` applied to the
elementary differentials of its `m` children. -/
theorem differential_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (y : E) (m : ℕ) (c : Fin m → RungeKuttaTree) :
    (node m c).differential f y = iteratedFDeriv ℝ m f y (fun i ↦ (c i).differential f y) := by
  rw [differential]

end RungeKuttaTree

/-- Autonomous order tested on smooth finite-dimensional initial value problems.
The stage family must follow the local branch through the initial value. -/
def RungeKuttaTableau.HasAutonomousOrder {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ (p + 1 : ℕ) f →
    (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
    (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
    (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
    (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1))

/-- The defining property of `RungeKuttaTableau.HasAutonomousOrder`. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (u : ℝ → EuclideanSpace ℝ (Fin n)) (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ (p + 1 : ℕ) f →
      (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
      (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
      (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
      (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) :=
  Iff.rfl

/-- **Gap 14.6.** The rooted-tree coefficient equations characterize the order
of a Runge--Kutta tableau. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight {s : ℕ}
    (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ t : RungeKuttaTree, t.order ≤ p →
      t.weight T = ((t.density : ℝ)⁻¹) := by
  sorry

/-- **Gap 14.8.** Butcher's simplifying assumptions imply the corresponding tree
order bound. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_simplifying {s : ℕ}
    (T : RungeKuttaTableau s) (p η ζ : ℕ)
    (hp : p ≤ η + ζ + 1) (hp' : p ≤ 2 * η + 2)
    (hB : ∀ q < p, (∑ i, T.b i * T.c i ^ q) = ((q + 1 : ℕ) : ℝ)⁻¹)
    (hC : ∀ q < η, ∀ i, (∑ j, T.A i j * T.c j ^ q) = T.c i ^ (q + 1) / (q + 1))
    (hD : ∀ q < ζ, ∀ j, (∑ i, T.b i * T.c i ^ q * T.A i j) =
      T.b j * (1 - T.c j ^ (q + 1)) / (q + 1)) :
    T.HasAutonomousOrder p := by
  sorry

/-- **Gap 14.9.** Orthogonality of the node polynomial gives the gain in
collocation order above the number of stages. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_collocation {s : ℕ}
    (T : RungeKuttaTableau s) (hc : Function.Injective T.c) (r : ℕ)
    (hA : ∀ i j, T.A i j = ∫ t in (0 : ℝ)..T.c i, (Lagrange.basis Finset.univ T.c j).eval t)
    (hb : ∀ j, T.b j = ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ T.c j).eval t)
    (hm : ∀ q < r, (∫ t in (0 : ℝ)..1, t ^ q * ∏ i, (t - T.c i)) = 0) :
    T.HasAutonomousOrder (s + r) := by
  sorry

/-- **Gap 14.16.** The Runge--Kutta update has the truncated B-series expansion,
summing over ordered rooted trees and dividing by their ordered weights. -/
theorem RungeKuttaTableau.exists_update_bSeries {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (y : E) (Y : ℝ → Fin s → E)
    (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hY : ∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 y))
    (hstep : ∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h y (Y h)) :
    ∃ S : Finset RungeKuttaTree, (∀ t, t ∈ S ↔ t.order ≤ p) ∧
      (fun h ↦ T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ S, (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y))
        =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  sorry

/-- Characteristic polynomial of a real multistep coefficient vector. -/
def multistepPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) : ℂ[X] :=
  ∑ j, monomial j.val (a j : ℂ)

/-- The defining formula of `multistepPolynomial`. -/
theorem multistepPolynomial_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    multistepPolynomial a = ∑ j, monomial j.val (a j : ℂ) := by
  rfl

/-- Classical algebraic root condition for zero stability. -/
def IsZeroStable (ρ : ℂ[X]) : Prop :=
  ρ ≠ 0 ∧ ∀ z : ℂ, ρ.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.derivative.eval z ≠ 0)

/-- The defining property of `IsZeroStable`. -/
theorem isZeroStable_iff (ρ : ℂ[X]) :
    IsZeroStable ρ ↔
      ρ ≠ 0 ∧ ∀ z : ℂ, ρ.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ρ.derivative.eval z ≠ 0) :=
  Iff.rfl

/-- Moment conditions for a linear multistep method of order at least $p$. -/
def MultistepHasOrder {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) : Prop :=
  (∑ j, a j) = 0 ∧ ∀ q < p, (∑ j, a j * (j.val : ℝ) ^ (q + 1)) =
    (q + 1) * ∑ j, b j * (j.val : ℝ) ^ q

/-- The defining property of `MultistepHasOrder`. -/
theorem multistepHasOrder_iff {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) :
    MultistepHasOrder a b p ↔ (∑ j, a j) = 0 ∧ ∀ q < p, (∑ j, a j * (j.val : ℝ) ^ (q + 1)) =
      (q + 1) * ∑ j, b j * (j.val : ℝ) ^ q :=
  Iff.rfl

/-- **Gap 14.10.** The multistep order conditions characterize vanishing
Taylor defect through the specified order for every smooth scalar trajectory. -/
theorem multistepHasOrder_iff_defect_isBigO {k : ℕ} (a b : Fin (k + 1) → ℝ) (p : ℕ) :
    MultistepHasOrder a b p ↔ ∀ f : ℝ → ℝ, ContDiff ℝ (p + 1 : ℕ) f →
      (fun h ↦ ∑ j, (a j * f (j.val * h) - h * b j * deriv f (j.val * h)))
        =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  sorry

/-- **Gap 14.11.** The root condition is equivalent to bounded propagation
for every initial history in the unforced multistep recurrence. -/
theorem isZeroStable_iff_bounded_recurrence {k : ℕ}
    (a : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0) :
    IsZeroStable (multistepPolynomial a) ↔
      ∃ C ≥ (0 : ℝ), ∀ u : ℕ → ℂ,
        (∀ j < k, ‖u j‖ ≤ 1) →
        (∀ n, (∑ j : Fin (k + 1), (a j : ℂ) * u (n + j.val)) = 0) →
        ∀ n, ‖u n‖ ≤ C := by
  sorry

/-- **Gap 14.12.** The first Dahlquist barrier, including the stronger bound
for explicit multistep methods. -/
theorem multistep_order_le_dahlquist {k p : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0)
    (hstab : IsZeroStable (multistepPolynomial a)) (hp : MultistepHasOrder a b p) :
    p ≤ k + (if Even k then 2 else 1) ∧ (b (Fin.last k) / a (Fin.last k) ≤ 0 → p ≤ k) := by
  sorry

/-- Characteristic polynomial of the backward differentiation formula of degree $k$. -/
def bdfPolynomial (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.Icc 1 k, C ((j : ℂ)⁻¹) * X ^ (k - j) * (X - 1) ^ j

/-- The defining formula of `bdfPolynomial`. -/
theorem bdfPolynomial_def (k : ℕ) :
    bdfPolynomial k = ∑ j ∈ Finset.Icc 1 k, C ((j : ℂ)⁻¹) * X ^ (k - j) * (X - 1) ^ j := by
  rfl

/-- **Gap 14.13.** Backward differentiation satisfies the root condition exactly
up to order six. -/
theorem isZeroStable_bdfPolynomial_iff {k : ℕ} (hk : 0 < k) :
    IsZeroStable (bdfPolynomial k) ↔ k ≤ 6 := by
  sorry

end NASC
