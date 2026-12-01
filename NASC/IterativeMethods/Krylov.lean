module

public import NASC.IterativeMethods.Stationary
public import NASC.IterativeMethods.SteinRosenberg
public import NASC.IterativeMethods.Chebyshev
public import NASC.IterativeMethods.EnergyNorm

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Krylov methods

Conjugate gradients and GMRES, moved out of `NASC.IterativeMethods` so the
Stein–Rosenberg argument can stay in that file. Gap numbers refer to section 5
of `GAPS.md`.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace ComplexOrder
open Filter Matrix Polynomial

/-- The exact preconditioned CG recurrence. Identity preconditioning gives ordinary CG.
After termination the residual is zero and the solution iterate is held fixed. -/
def IsConjugateGradient {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A C : H →ₗ[𝕜] H) (b x₀ : H) (x r p : ℕ → H) : Prop :=
  x 0 = x₀ ∧ r 0 = b - A x₀ ∧ p 0 = C (r 0) ∧ ∀ k,
    (r k = 0 → x (k + 1) = x k ∧ r (k + 1) = 0 ∧ p (k + 1) = 0) ∧
    (r k ≠ 0 →
      let a := ⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜
      let β := ⟪r (k + 1), C (r (k + 1))⟫_𝕜 / ⟪r k, C (r k)⟫_𝕜
      x (k + 1) = x k + a • p k ∧ r (k + 1) = r k - a • A (p k) ∧
        p (k + 1) = C (r (k + 1)) + β • p k)

/-- The preconditioned CG recurrence: initial residual and direction, a frozen state after a
zero residual, and otherwise the step, residual and direction updates. -/
theorem isConjugateGradient_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A C : H →ₗ[𝕜] H} {b x₀ : H} {x r p : ℕ → H} :
    IsConjugateGradient A C b x₀ x r p ↔
      x 0 = x₀ ∧ r 0 = b - A x₀ ∧ p 0 = C (r 0) ∧ ∀ k,
        (r k = 0 → x (k + 1) = x k ∧ r (k + 1) = 0 ∧ p (k + 1) = 0) ∧
        (r k ≠ 0 →
          x (k + 1) = x k + (⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜) • p k ∧
          r (k + 1) = r k - (⟪r k, C (r k)⟫_𝕜 / ⟪p k, A (p k)⟫_𝕜) • A (p k) ∧
          p (k + 1) = C (r (k + 1)) +
            (⟪r (k + 1), C (r (k + 1))⟫_𝕜 / ⟪r k, C (r k)⟫_𝕜) • p k) := Iff.rfl

section ConjugateGradient

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

local notation "E" => EuclideanSpace 𝕜 (Fin n)

variable {L Pc : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}

/-- A symmetric quadratic form is fixed by conjugation. -/
private theorem star_inner_self_of_isSymmetric {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (v : E) :
    star ⟪v, T v⟫_𝕜 = ⟪v, T v⟫_𝕜 :=
  (RCLike.conj_eq_iff_re).mpr (hT.coe_re_inner_self_apply v)

/-- Strict positivity of the real quadratic form keeps it from vanishing. -/
private theorem inner_self_ne_zero_of_pos {T : E →ₗ[𝕜] E}
    (hpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, T v⟫_𝕜) {v : E} (hv : v ≠ 0) :
    ⟪v, T v⟫_𝕜 ≠ 0 := by
  intro hz
  exact (hpos v hv).ne' (by rw [hz, RCLike.zero_re])

/-- A ratio of symmetric quadratic forms is real. -/
private theorem star_cg_coeff {T S : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (hS : S.IsSymmetric)
    (u v : E) : star (⟪u, T u⟫_𝕜 / ⟪v, S v⟫_𝕜) = ⟪u, T u⟫_𝕜 / ⟪v, S v⟫_𝕜 := by
  rw [star_div₀, star_inner_self_of_isSymmetric hT, star_inner_self_of_isSymmetric hS]

/-- The CG update while the residual is nonzero. -/
private theorem isConjugateGradient_step (h : IsConjugateGradient L Pc b x₀ x r p) {k : ℕ}
    (hk : r k ≠ 0) :
    x (k + 1) = x k + (⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜) • p k ∧
      r (k + 1) = r k - (⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜) • L (p k) ∧
        p (k + 1) = Pc (r (k + 1)) +
          (⟪r (k + 1), Pc (r (k + 1))⟫_𝕜 / ⟪r k, Pc (r k)⟫_𝕜) • p k := by
  rcases isConjugateGradient_iff.mp h with ⟨_, _, _, hkAll⟩
  exact (hkAll k).2 hk

/-- After a zero residual the CG sequences stay at the terminated state. -/
private theorem isConjugateGradient_freeze (h : IsConjugateGradient L Pc b x₀ x r p) {k : ℕ}
    (hk : r k = 0) : x (k + 1) = x k ∧ r (k + 1) = 0 ∧ p (k + 1) = 0 := by
  rcases isConjugateGradient_iff.mp h with ⟨_, _, _, hkAll⟩
  exact (hkAll k).1 hk

/-- Every CG residual is the linear residual of its iterate. -/
private theorem isConjugateGradient_residual_eq (h : IsConjugateGradient L Pc b x₀ x r p)
    (k : ℕ) : r k = b - L (x k) := by
  induction k with
  | zero =>
    rw [(isConjugateGradient_iff.mp h).1]
    exact (isConjugateGradient_iff.mp h).2.1
  | succ k ih =>
    by_cases hk : r k = 0
    · have hf := isConjugateGradient_freeze h hk
      rw [hf.2.1, hf.1, ← ih, hk]
    · have hs := isConjugateGradient_step h hk
      rw [hs.2.1, hs.1, ih, map_add, map_smul]
      abel

/-- A zero residual stays zero and the iterate is held fixed. -/
private theorem isConjugateGradient_stable (h : IsConjugateGradient L Pc b x₀ x r p) {k m : ℕ}
    (hk : r k = 0) (hkm : k ≤ m) : r m = 0 ∧ x m = x k := by
  induction hkm with
  | refl => exact ⟨hk, rfl⟩
  | step _ ih =>
    have hf := isConjugateGradient_freeze h ih.1
    exact ⟨hf.2.1, hf.1.trans ih.2⟩

/-- A positive definite real quadratic form forces the endomorphism to be injective. -/
private theorem injective_of_re_inner_pos {T : E →ₗ[𝕜] E}
    (hpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, T v⟫_𝕜) : Function.Injective T := by
  intro u v huv
  rw [← sub_eq_zero]
  by_contra hne
  have hT : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
  exact (hpos (u - v) hne).ne' (by rw [hT, inner_zero_right, RCLike.zero_re])

/-- A vanished linear residual means the iterate is the solution. -/
private theorem eq_of_residual_eq_zero {sol xk : E} {rk : E}
    (hL : Function.Injective L)
    (hsol : L sol = b) (hr : rk = b - L xk) (hz : rk = 0) : xk = sol := by
  apply hL
  rw [hsol, eq_comm, ← sub_eq_zero]
  exact hr.symm.trans hz

/-- A vector orthogonal to a spanning family is orthogonal to the span. -/
private theorem inner_eq_zero_of_mem_span {ι : Type*} {v : ι → E} {z y : E}
    (hv : ∀ i, ⟪z, v i⟫_𝕜 = 0) (hy : y ∈ Submodule.span 𝕜 (Set.range v)) : ⟪z, y⟫_𝕜 = 0 := by
  have hs : Submodule.span 𝕜 (Set.range v) ≤ LinearMap.ker (innerₛₗ 𝕜 z) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr ((innerₛₗ_apply_apply 𝕜 z (v i)).trans (hv i))
  rw [← innerₛₗ_apply_apply 𝕜 z y]
  exact LinearMap.mem_ker.mp (hs hy)

/-- An `A`-orthogonal increment cannot decrease the energy norm. -/
private theorem energyNorm_le_add_of_ortho (hL : L.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜) {e d : E}
    (h : ⟪d, L e⟫_𝕜 = 0) :
    energyNorm L e ≤ energyNorm L (e + d) := by
  have hcross : ⟪e, L d⟫_𝕜 = 0 := by
    rw [← inner_conj_symm e (L d), hL d e, h, starRingEnd_apply]
    apply star_zero
  have hsum : ⟪e + d, L (e + d)⟫_𝕜 = ⟪e, L e⟫_𝕜 + ⟪d, L d⟫_𝕜 := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h, hcross]
    abel
  have hd : 0 ≤ RCLike.re ⟪d, L d⟫_𝕜 := by
    rcases eq_or_ne d 0 with rfl | hd
    · rw [inner_zero_left, map_zero]
    · exact (hLpos d hd).le
  have hre : RCLike.re ⟪e, L e⟫_𝕜 ≤ RCLike.re ⟪e + d, L (e + d)⟫_𝕜 := by
    have hsum' : RCLike.reLm ⟪e + d, L (e + d)⟫_𝕜 =
        RCLike.reLm ⟪e, L e⟫_𝕜 + RCLike.reLm ⟪d, L d⟫_𝕜 := by
      rw [hsum, map_add]
    have hcoe (z : 𝕜) : RCLike.re z = RCLike.reLm z := congrFun RCLike.reLm_coe z
    rw [← hcoe, ← hcoe, ← hcoe] at hsum'
    rw [hsum']
    exact le_add_of_nonneg_right hd
  rw [energyNorm_def, energyNorm_def]
  exact Real.sqrt_le_sqrt hre

/-- Initial segments of a direction family have nested spans. -/
private theorem span_direction_le {j k : ℕ} (hjk : j ≤ k) :
    (Submodule.span 𝕜 (Set.range fun i : Fin j ↦ p i.val) : Submodule 𝕜 E) ≤
      (Submodule.span 𝕜 (Set.range fun i : Fin k ↦ p i.val) : Submodule 𝕜 E) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hjk⟩, rfl⟩

/-- Conjugacy and Krylov data for the first `m` preconditioned CG steps. -/
private structure CGPrefix (L Pc : E →ₗ[𝕜] E) (x₀ : E)
    (x r p : ℕ → E) (m : ℕ) : Prop where
  alive : ∀ i, i < m → r i ≠ 0
  p_ne : ∀ i, i < m → p i ≠ 0
  inner_rp : ∀ i, i < m → ⟪r i, p i⟫_𝕜 = ⟪r i, Pc (r i)⟫_𝕜
  orth_rp : ∀ i j, i < j → j ≤ m → ⟪r j, p i⟫_𝕜 = 0
  orth_pA : ∀ i j, i < j → j < m → ⟪p j, L (p i)⟫_𝕜 = 0
  x_mem : ∀ j, j ≤ m → x j - x₀ ∈ krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) j
  span_p : Submodule.span 𝕜 (Set.range fun i : Fin m ↦ p i.val) =
    krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) m

/-- The order-zero prefix is vacuous and the Krylov space is zero. -/
private theorem cgPrefix_zero (h : IsConjugateGradient L Pc b x₀ x r p) :
    CGPrefix L Pc x₀ x r p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact (Nat.not_lt_zero i hi).elim
  · intro i hi; exact (Nat.not_lt_zero i hi).elim
  · intro i hi; exact (Nat.not_lt_zero i hi).elim
  · intro i j hij hj; exact (Nat.not_lt_zero i (hij.trans_le hj)).elim
  · intro i j hij hj; exact (Nat.not_lt_zero j hj).elim
  · intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [(isConjugateGradient_iff.mp h).1, sub_self, krylovSubmodule_zero]
    exact Submodule.zero_mem _
  · rw [krylovSubmodule_zero]
    have hempty : (Set.range fun i : Fin 0 ↦ p i.val) = ∅ := by simp
    rw [hempty, Submodule.span_empty]

/-- The latest residual is orthogonal to `Pc` applied to every earlier residual. -/
private theorem CGPrefix.inner_pc_residual {m i j : ℕ} (h : IsConjugateGradient L Pc b x₀ x r p)
    (hP : CGPrefix L Pc x₀ x r p m) (hij : i < j) (hjm : j ≤ m) :
    ⟪r j, Pc (r i)⟫_𝕜 = 0 := by
  cases i with
  | zero =>
    rw [← (isConjugateGradient_iff.mp h).2.2.1]
    exact hP.orth_rp 0 j hij hjm
  | succ t =>
    have ht : t < m := Nat.lt_of_succ_lt (hij.trans_le hjm)
    have hs := isConjugateGradient_step h (hP.alive t ht)
    let β := ⟪r (t + 1), Pc (r (t + 1))⟫_𝕜 / ⟪r t, Pc (r t)⟫_𝕜
    have hpc : Pc (r (t + 1)) = p (t + 1) - β • p t :=
      eq_sub_iff_add_eq.mpr hs.2.2.symm
    rw [hpc, inner_sub_right, inner_smul_right, hP.orth_rp (t + 1) j hij hjm,
      hP.orth_rp t j (Nat.lt_of_succ_lt hij) hjm, mul_zero, sub_zero]

/-- `Pc rⱼ` lies in the span of the first `j + 1` directions while those steps ran. -/
private theorem pc_residual_mem_span (h : IsConjugateGradient L Pc b x₀ x r p) {j : ℕ}
    (halive : ∀ i, i < j → r i ≠ 0) :
    Pc (r j) ∈ Submodule.span 𝕜 (Set.range fun i : Fin (j + 1) ↦ p i.val) := by
  cases j with
  | zero =>
    rw [← (isConjugateGradient_iff.mp h).2.2.1]
    exact Submodule.subset_span ⟨0, rfl⟩
  | succ t =>
    have hs := isConjugateGradient_step h (halive t (Nat.lt_succ_self t))
    let β := ⟪r (t + 1), Pc (r (t + 1))⟫_𝕜 / ⟪r t, Pc (r t)⟫_𝕜
    have hpc : Pc (r (t + 1)) = p (t + 1) - β • p t :=
      eq_sub_iff_add_eq.mpr hs.2.2.symm
    rw [hpc]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨t + 1, Nat.lt_succ_self _⟩, rfl⟩)
      (Submodule.smul_mem _ β (Submodule.subset_span ⟨⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩,
        rfl⟩))

/-- While the residual is nonzero, `L pₖ` is a scalar multiple of `rₖ - rₖ₊₁`. -/
private theorem direction_update_inv (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) {k : ℕ} (hk : r k ≠ 0) (hpk : p k ≠ 0) :
    L (p k) = (⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜)⁻¹ • (r k - r (k + 1)) := by
  have hs := isConjugateGradient_step h hk
  let α := ⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜
  have hαne : α ≠ 0 := div_ne_zero (inner_self_ne_zero_of_pos hPcpos hk)
    (inner_self_ne_zero_of_pos hLpos hpk)
  have hsm : α • L (p k) = r k - r (k + 1) := by rw [hs.2.1]; abel
  calc
    L (p k) = α⁻¹ • (α • L (p k)) := by rw [smul_smul, inv_mul_cancel₀ hαne, one_smul]
    _ = α⁻¹ • (r k - r (k + 1)) := by rw [hsm]

/-- The step from a nonzero residual is orthogonal to the direction just used. -/
private theorem orth_residual_step (hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (_hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) {k : ℕ} (hk : r k ≠ 0) (hpk : p k ≠ 0)
    (hrp : ⟪r k, p k⟫_𝕜 = ⟪r k, Pc (r k)⟫_𝕜) : ⟪r (k + 1), p k⟫_𝕜 = 0 := by
  have hs := isConjugateGradient_step h hk
  have hstar : starRingEnd 𝕜 (⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜) =
      ⟪r k, Pc (r k)⟫_𝕜 / ⟪p k, L (p k)⟫_𝕜 := by
    rw [starRingEnd_apply]
    exact star_cg_coeff hPc hL (r k) (p k)
  rw [hs.2.1, inner_sub_left, inner_smul_left, hstar, hrp, hL (p k) (p k),
    div_mul_cancel₀ _ (inner_self_ne_zero_of_pos hLpos hpk), sub_self]

/-- The first CG step produces a prefix of length one. -/
private theorem cgPrefix_one (hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hr0 : r 0 ≠ 0) : CGPrefix L Pc x₀ x r p 1 := by
  have hp0 : p 0 = Pc (r 0) := (isConjugateGradient_iff.mp h).2.2.1
  have hx0 : x 0 = x₀ := (isConjugateGradient_iff.mp h).1
  have hp0ne : p 0 ≠ 0 := by
    intro hz
    exact inner_self_ne_zero_of_pos hPcpos hr0 (by rw [← hp0, hz, inner_zero_right])
  have hs := isConjugateGradient_step h hr0
  let α := ⟪r 0, Pc (r 0)⟫_𝕜 / ⟪p 0, L (p 0)⟫_𝕜
  have horth := orth_residual_step hL hPc hLpos hPcpos h hr0 hp0ne (by rw [hp0])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hr0
  · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hp0ne
  · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rw [hp0]
  · intro i j hij hj
    have hj1 : j = 1 :=
      Nat.le_antisymm hj (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hij))
    subst hj1
    have hi0 : i = 0 := Nat.lt_one_iff.mp hij
    subst hi0
    exact horth
  · intro i j hij hj; omega
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [hx0, sub_self, krylovSubmodule_zero]; exact Submodule.zero_mem _
    · rw [hs.1, hx0, add_sub_cancel_left, krylovSubmodule_def]
      exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, by decide⟩, by
        simp [hp0, pow_zero, one_apply_eq_self]⟩)
  · rw [krylovSubmodule_def]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hi' : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hi'
      exact Submodule.subset_span ⟨⟨0, by decide⟩, by
        simp [pow_zero, one_apply_eq_self, hp0]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hi' : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hi'
      dsimp
      rw [pow_zero, one_apply_eq_self, ← hp0]
      exact Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩

/-- The new direction is `A`-conjugate to the direction that produced it. -/
private theorem CGPrefix.conj_latest_prev {m : ℕ} (_hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1)) :
    ⟪p (m + 1), L (p m)⟫_𝕜 = 0 := by
  have hrm : r m ≠ 0 := hP.alive m (Nat.lt_succ_self m)
  have hpmne : p m ≠ 0 := hP.p_ne m (Nat.lt_succ_self m)
  have hs := isConjugateGradient_step h hrm
  let α := ⟪r m, Pc (r m)⟫_𝕜 / ⟪p m, L (p m)⟫_𝕜
  let β := ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪r m, Pc (r m)⟫_𝕜
  let Q := ⟪p m, L (p m)⟫_𝕜
  let D := ⟪r m, Pc (r m)⟫_𝕜
  let N := ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜
  have hD : D ≠ 0 := inner_self_ne_zero_of_pos hPcpos hrm
  have hLp := direction_update_inv hLpos hPcpos h hrm hpmne
  have hBp : (Pc ∘ₗ L) (p m) = α⁻¹ • (Pc (r m) - Pc (r (m + 1))) := by
    rw [LinearMap.comp_apply, hLp, map_smul, map_sub]
  have horth : ⟪r (m + 1), Pc (r m)⟫_𝕜 = 0 :=
    hP.inner_pc_residual h (Nat.lt_succ_self m) le_rfl
  have hfirst : ⟪Pc (r (m + 1)), L (p m)⟫_𝕜 = -(Q / D) * N := by
    rw [hPc (r (m + 1)) (L (p m)), ← LinearMap.comp_apply, hBp, inner_smul_right,
      inner_sub_right, horth, zero_sub, inv_div]
    dsimp [α, Q, D, N]
    rw [mul_neg, neg_mul]
  have hstar : starRingEnd 𝕜 β = β := by
    dsimp [β]
    rw [starRingEnd_apply]
    exact star_cg_coeff hPc hPc (r (m + 1)) (r m)
  rw [hs.2.2, inner_add_left, inner_smul_left, hstar, hfirst]
  dsimp [β, Q, D, N]
  rw [neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm N Q, neg_add_cancel]

/-- The new direction is `A`-conjugate to every direction already constructed. -/
private theorem CGPrefix.conj_latest {m i : ℕ} (hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1))
    (hi : i < m + 1) : ⟪p (m + 1), L (p i)⟫_𝕜 = 0 := by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · have hpi : p i ≠ 0 := hP.p_ne i (Nat.lt_succ_of_lt hi)
    have hri : r i ≠ 0 := hP.alive i (Nat.lt_succ_of_lt hi)
    have hrm : r m ≠ 0 := hP.alive m (Nat.lt_succ_self m)
    have hs := isConjugateGradient_step h hrm
    let β := ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪r m, Pc (r m)⟫_𝕜
    have hLp := direction_update_inv hLpos hPcpos h hri hpi
    have hBp : (Pc ∘ₗ L) (p i) = (⟪r i, Pc (r i)⟫_𝕜 / ⟪p i, L (p i)⟫_𝕜)⁻¹ •
        (Pc (r i) - Pc (r (i + 1))) := by
      rw [LinearMap.comp_apply]
      nth_rw 1 [hLp]
      rw [map_smul, map_sub]
    have h0i : ⟪r (m + 1), Pc (r i)⟫_𝕜 = 0 :=
      hP.inner_pc_residual h (Nat.lt_succ_of_lt hi) le_rfl
    have h0s : ⟪r (m + 1), Pc (r (i + 1))⟫_𝕜 = 0 :=
      hP.inner_pc_residual h (Nat.succ_lt_succ hi) le_rfl
    rw [hs.2.2, inner_add_left, inner_smul_left, hPc (r (m + 1)) (L (p i)),
      ← LinearMap.comp_apply, hBp, inner_smul_right, inner_sub_right, h0i, h0s, sub_zero,
      mul_zero, hP.orth_pA i m hi (Nat.lt_succ_self m), mul_zero, add_zero]
  · exact hP.conj_latest_prev hL hPc hLpos hPcpos h

/-- The direction produced by step `m` lies in the Krylov space of order `m + 2`. -/
private theorem CGPrefix.direction_mem_krylov_succ {m : ℕ}
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1)) :
    p (m + 1) ∈ krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) (m + 2) := by
  let B := Pc ∘ₗ L
  let K (k : ℕ) := krylovSubmodule B (Pc (r 0)) k
  have hrm : r m ≠ 0 := hP.alive m (Nat.lt_succ_self m)
  have hpmne : p m ≠ 0 := hP.p_ne m (Nat.lt_succ_self m)
  have hs := isConjugateGradient_step h hrm
  let α := ⟪r m, Pc (r m)⟫_𝕜 / ⟪p m, L (p m)⟫_𝕜
  let β := ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪r m, Pc (r m)⟫_𝕜
  have hpc : Pc (r (m + 1)) = Pc (r m) - α • B (p m) := by
    rw [hs.2.1, map_sub, map_smul]; rfl
  have hpmem : p m ∈ K (m + 1) := by
    dsimp only [K, B]
    rw [← hP.span_p]
    exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
  have hB : B (p m) ∈ K (m + 2) :=
    map_krylovSubmodule_le_succ B (Pc (r 0)) (m + 1) (Submodule.mem_map_of_mem hpmem)
  have hPcr : Pc (r m) ∈ K (m + 1) := by
    dsimp only [K, B]
    rw [← hP.span_p]
    exact pc_residual_mem_span h fun i hi => hP.alive i (hi.trans (Nat.lt_succ_self m))
  rw [hs.2.2]
  nth_rw 1 [hpc]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (krylovSubmodule_mono B (Pc (r 0)) (Nat.le_succ _) hPcr) (Submodule.smul_mem _ α hB))
    (Submodule.smul_mem _ β (krylovSubmodule_mono B (Pc (r 0)) (Nat.le_succ _) hpmem))

/-- `B pᵢ` lies in the span of the first `m + 2` directions. -/
private theorem CGPrefix.apply_direction_mem_span {m i : ℕ}
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1))
    (hi : i < m + 1) :
    (Pc ∘ₗ L) (p i) ∈ Submodule.span 𝕜 (Set.range fun j : Fin (m + 2) ↦ p j.val) := by
  have hpi : p i ≠ 0 := hP.p_ne i hi
  have hri : r i ≠ 0 := hP.alive i hi
  have hLp := direction_update_inv hLpos hPcpos h hri hpi
  rw [LinearMap.comp_apply, hLp, map_smul, map_sub]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · exact span_direction_le (Nat.le_succ_of_le (Nat.succ_le_of_lt hi))
      (pc_residual_mem_span h fun t ht => hP.alive t (ht.trans hi))
  · exact span_direction_le (Nat.succ_le_succ (Nat.le_of_lt_succ (Nat.succ_lt_succ hi)))
      (pc_residual_mem_span h fun t ht =>
        hP.alive t (ht.trans_le (Nat.le_of_lt_succ (Nat.succ_lt_succ hi))))

/-- One more nonzero residual enlarges the direction span to the next Krylov space. -/
private theorem CGPrefix.span_eq_succ {m : ℕ}
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1)) :
    Submodule.span 𝕜 (Set.range fun i : Fin (m + 2) ↦ p i.val) =
      krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) (m + 2) := by
  let B := Pc ∘ₗ L
  let v := Pc (r 0)
  let S (k : ℕ) := Submodule.span 𝕜 (Set.range fun i : Fin k ↦ p i.val)
  let K (k : ℕ) := krylovSubmodule B v k
  have hvK : v ∈ K (m + 1) := by
    have hv1 : v ∈ K 1 := by
      dsimp only [K, B, v]
      rw [krylovSubmodule_def]
      exact Submodule.subset_span ⟨⟨0, by decide⟩, by simp [pow_zero, one_apply_eq_self]⟩
    exact krylovSubmodule_mono B v (Nat.succ_le_succ (Nat.zero_le m)) hv1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · have hip : p i.val ∈ K (m + 1) := by
        dsimp only [K, B, v]
        rw [← hP.span_p]
        exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
      exact krylovSubmodule_mono B v (Nat.le_succ _) hip
    · have hi' : i = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext hi
      rw [hi']
      exact hP.direction_mem_krylov_succ h
  · have hsup : K (m + 2) ≤ K (m + 1) ⊔ (K (m + 1)).map B := by
      dsimp only [K, B, v]
      rw [krylovSubmodule_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases eq_or_ne j.val 0 with hj | hj
      · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj']
        dsimp
        rw [pow_zero, one_apply_eq_self]
        exact Submodule.mem_sup_left hvK
      · dsimp
        have hpred : j.val - 1 < m + 1 := by omega
        have hpow : (B ^ j.val) v = B ((B ^ (j.val - 1)) v) := by
          have hjs : j.val = j.val - 1 + 1 := by omega
          conv_lhs => rw [hjs]
          rw [pow_succ', mul_apply_eq_comp]
        rw [hpow]
        refine Submodule.mem_sup_right (Submodule.mem_map_of_mem ?_)
        rw [krylovSubmodule_def]
        refine Submodule.subset_span ⟨⟨j.val - 1, hpred⟩, ?_⟩
        dsimp only [B, v]
    have hKS : K (m + 1) ≤ S (m + 2) := by
      dsimp only [K, B, v, S]
      rw [← hP.span_p]
      exact span_direction_le (Nat.le_succ _)
    have hmap : (K (m + 1)).map B ≤ S (m + 2) := by
      dsimp only [K, B, v, S]
      rw [← hP.span_p, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hP.apply_direction_mem_span hLpos hPcpos h i.isLt
    exact hsup.trans (sup_le hKS hmap)

/-- The inner product of the newest residual against its direction is the preconditioned norm. -/
private theorem CGPrefix.inner_rp_succ {m : ℕ} (h : IsConjugateGradient L Pc b x₀ x r p)
    (hP : CGPrefix L Pc x₀ x r p (m + 1)) :
    ⟪r (m + 1), p (m + 1)⟫_𝕜 = ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 := by
  have hs := isConjugateGradient_step h (hP.alive m (Nat.lt_succ_self m))
  rw [hs.2.2, inner_add_right, inner_smul_right,
    hP.orth_rp m (m + 1) (Nat.lt_succ_self m) le_rfl, mul_zero, add_zero]

/-- A nonzero next residual extends the CG prefix by one step. -/
private theorem cgPrefix_succ {m : ℕ} (hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (hP : CGPrefix L Pc x₀ x r p (m + 1))
    (hr : r (m + 1) ≠ 0) : CGPrefix L Pc x₀ x r p (m + 2) := by
  have hrp := hP.inner_rp_succ h
  have hpne : p (m + 1) ≠ 0 := by
    intro hz
    exact inner_self_ne_zero_of_pos hPcpos hr (by rw [← hrp, hz, inner_zero_right])
  have hstep := orth_residual_step hL hPc hLpos hPcpos h hr hpne hrp
  have hs := isConjugateGradient_step h hr
  let α := ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪p (m + 1), L (p (m + 1))⟫_𝕜
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hP.alive i hi
    · exact hr
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hP.p_ne i hi
    · exact hpne
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hP.inner_rp i hi
    · exact hrp
  · intro i j hij hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hP.orth_rp i j hij (Nat.le_of_lt_succ hj)
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hi | rfl
      · have hstar : starRingEnd 𝕜
            (⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪p (m + 1), L (p (m + 1))⟫_𝕜) =
            ⟪r (m + 1), Pc (r (m + 1))⟫_𝕜 / ⟪p (m + 1), L (p (m + 1))⟫_𝕜 := by
          rw [starRingEnd_apply]
          exact star_cg_coeff hPc hL (r (m + 1)) (p (m + 1))
        rw [hs.2.1, inner_sub_left, inner_smul_left, hstar, hL (p (m + 1)) (p i),
          hP.orth_rp i (m + 1) hi le_rfl,
          hP.conj_latest hL hPc hLpos hPcpos h hi, mul_zero, sub_zero]
      · exact hstep
  · intro i j hij hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact hP.orth_pA i j hij hj
    · exact hP.conj_latest hL hPc hLpos hPcpos h hij
  · intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hP.x_mem j (Nat.le_of_lt_succ hj)
    · rw [hs.1]
      have hx := krylovSubmodule_mono (Pc ∘ₗ L) (Pc (r 0)) (Nat.le_succ (m + 1))
        (hP.x_mem (m + 1) le_rfl)
      have hp := Submodule.smul_mem _ α (hP.direction_mem_krylov_succ h)
      have hsum : x (m + 1) + α • p (m + 1) - x₀ =
          (x (m + 1) - x₀) + α • p (m + 1) := by abel
      rw [hsum]
      exact Submodule.add_mem _ hx hp
  · exact hP.span_eq_succ hLpos hPcpos h

/-- Every initial segment with nonzero residuals satisfies the CG prefix relations. -/
private theorem cgPrefix_of_alive {m : ℕ} (hL : L.IsSymmetric) (hPc : Pc.IsSymmetric)
    (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜)
    (h : IsConjugateGradient L Pc b x₀ x r p) (halive : ∀ i, i < m → r i ≠ 0) :
    CGPrefix L Pc x₀ x r p m := by
  induction m with
  | zero => exact cgPrefix_zero h
  | succ m ih =>
    cases m with
    | zero => exact cgPrefix_one hL hPc hLpos hPcpos h (halive 0 (Nat.zero_lt_one))
    | succ t =>
      exact cgPrefix_succ hL hPc hLpos hPcpos h
        (ih fun i hi => halive i (Nat.lt_succ_of_lt hi)) (halive (t + 1) (Nat.lt_succ_self _))

set_option allowUnsafeReducibility true in
attribute [irreducible] cgPrefix_of_alive

/-- Preconditioned CG minimizes the energy norm over the affine Krylov space. -/
private theorem isConjugateGradient_energyNorm_sub_le_precond (hL : L.IsSymmetric)
    (hPc : Pc.IsSymmetric) (hLpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜)
    (hPcpos : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, Pc v⟫_𝕜) {sol : E} (hsol : L sol = b)
    (h : IsConjugateGradient L Pc b x₀ x r p) (k : ℕ) :
    r k = b - L (x k) ∧ x k - x₀ ∈ krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) k ∧
      ∀ y, y - x₀ ∈ krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) k →
        energyNorm L (x k - sol) ≤ energyNorm L (y - sol) := by
  refine Nat.strong_induction_on k ?_
  intro k ih
  have hrk := isConjugateGradient_residual_eq h k
  refine ⟨hrk, ?_⟩
  by_cases halive : ∀ i, i < k → r i ≠ 0
  · have hP := cgPrefix_of_alive hL hPc hLpos hPcpos h halive
    refine ⟨hP.x_mem k le_rfl, ?_⟩
    intro y hy
    let e := x k - sol
    let d := y - x k
    have hd : d ∈ krylovSubmodule (Pc ∘ₗ L) (Pc (r 0)) k := by
      have hdiff : d = (y - x₀) - (x k - x₀) := by dsimp only [d]; abel
      rw [hdiff]
      exact Submodule.sub_mem _ hy (hP.x_mem k le_rfl)
    have horth : ⟪r k, d⟫_𝕜 = 0 := by
      have hdir : ∀ i : Fin k, ⟪r k, p i.val⟫_𝕜 = 0 :=
        fun i => hP.orth_rp i.val k i.isLt le_rfl
      have hmem : d ∈ Submodule.span 𝕜 (Set.range fun i : Fin k ↦ p i.val) :=
        (hP.span_p).symm ▸ hd
      exact inner_eq_zero_of_mem_span hdir hmem
    have hLe : L e = -r k := by dsimp only [e]; rw [map_sub, hsol, hrk]; abel
    have hinner : ⟪d, L e⟫_𝕜 = 0 := by
      rw [hLe, inner_neg_right, ← inner_conj_symm d (r k), horth, starRingEnd_apply,
        star_zero, neg_zero]
    have hsum : y - sol = e + d := by dsimp only [e, d]; abel
    rw [hsum]
    exact energyNorm_le_add_of_ortho hL hLpos hinner
  · push Not at halive
    obtain ⟨i, hi, hri⟩ := halive
    have hprev := ih i hi
    have hstab := isConjugateGradient_stable h hri (Nat.le_of_lt hi)
    have hx : x i = sol :=
      eq_of_residual_eq_zero (injective_of_re_inner_pos hLpos) hsol hprev.1 hri
    refine ⟨?_, ?_⟩
    · rw [hstab.2]
      exact krylovSubmodule_mono (Pc ∘ₗ L) (Pc (r 0)) (Nat.le_of_lt hi) hprev.2.1
    · intro y hy
      have hzero : energyNorm L (sol - sol) = 0 := by
        rw [sub_self, energyNorm_def, map_zero, inner_zero_right, RCLike.zero_re, Real.sqrt_zero]
      rw [hstab.2, hx, hzero, energyNorm_def]
      exact Real.sqrt_nonneg _

end ConjugateGradient

/-- **Gap 5.12.** The CG iterates have the true residual, lie in the affine Krylov space and
minimize the energy norm of the error there. -/
theorem IsConjugateGradient.energyNorm_sub_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : A.IsHermitian) (hpos : ∀ x : EuclideanSpace 𝕜 (Fin n), x ≠ 0 →
      0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin LinearMap.id b x₀ x r p) (k : ℕ) :
    r k = b - A.toEuclideanLin (x k) ∧
      x k - x₀ ∈ krylovSubmodule A.toEuclideanLin (r 0) k ∧
      ∀ y, y - x₀ ∈ krylovSubmodule A.toEuclideanLin (r 0) k →
        energyNorm A.toEuclideanLin (x k - sol) ≤ energyNorm A.toEuclideanLin (y - sol) := by
  simpa [LinearMap.id_comp, LinearMap.id_apply] using
    isConjugateGradient_energyNorm_sub_le_precond
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) LinearMap.IsSymmetric.id hpos
      (fun v hv => by rw [LinearMap.id_apply]; exact re_inner_self_pos.mpr hv) hsol h k

/-- **Gap 5.12.** Exact CG terminates with the solution by the ambient dimension. -/
theorem IsConjugateGradient.eq_of_ambient_dimension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : A.IsHermitian) (hpos : ∀ x : EuclideanSpace 𝕜 (Fin n), x ≠ 0 →
      0 < RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin LinearMap.id b x₀ x r p) :
    x n = sol := by
  let L := A.toEuclideanLin
  have hL : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hPc : (LinearMap.id : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)).IsSymmetric :=
    LinearMap.IsSymmetric.id
  have hPcpos : ∀ v : EuclideanSpace 𝕜 (Fin n), v ≠ 0 →
      0 < RCLike.re ⟪v,
        (LinearMap.id : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) v⟫_𝕜 := by
    intro v hv
    rw [LinearMap.id_apply]
    exact re_inner_self_pos.mpr hv
  by_cases halive : ∀ i, i < n → r i ≠ 0
  · have hP := cgPrefix_of_alive hL hPc hpos hPcpos h halive
    let v : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i => r i.val
    have hpair : Pairwise fun i j : Fin n => ⟪v i, v j⟫_𝕜 = 0 := by
      intro i j hij
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have h0 := hP.inner_pc_residual h hlt (Nat.le_of_lt j.isLt)
        rw [LinearMap.id_apply] at h0
        exact star_eq_zero.mp ((inner_conj_symm (v j) (v i)).trans h0)
      · simpa [v, LinearMap.id_apply] using hP.inner_pc_residual h hgt (Nat.le_of_lt i.isLt)
    have hlin : LinearIndependent 𝕜 v :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => halive i.val i.isLt) hpair
    have hspan : Submodule.span 𝕜 (Set.range v) = ⊤ :=
      hlin.span_eq_top_of_card_eq_finrank' (by simp)
    have hrn : r n = 0 := by
      apply ext_inner_right 𝕜
      intro y
      rw [inner_zero_left]
      have hy : y ∈ Submodule.span 𝕜 (Set.range v) := by rw [hspan]; exact Submodule.mem_top
      exact inner_eq_zero_of_mem_span
        (fun i => by simpa [v, LinearMap.id_apply] using hP.inner_pc_residual h i.isLt le_rfl) hy
    exact eq_of_residual_eq_zero (injective_of_re_inner_pos hpos) hsol
      (isConjugateGradient_residual_eq h n) hrn
  · push Not at halive
    obtain ⟨i, hi, hri⟩ := halive
    have hprev := isConjugateGradient_energyNorm_sub_le_precond hL hPc hpos hPcpos hsol h i
    have hstab := isConjugateGradient_stable h hri (Nat.le_of_lt hi)
    rw [hstab.2, eq_of_residual_eq_zero (injective_of_re_inner_pos hpos) hsol hprev.1 hri]

/-- The CG factor `2 q^k / (1 + q^{2k})` for `q = (√(Γ/γ) - 1) / (√(Γ/γ) + 1)`. -/
private def cgContraction (γ Γ : ℝ) (k : ℕ) : ℝ :=
  let q := (Real.sqrt (Γ / γ) - 1) / (Real.sqrt (Γ / γ) + 1)
  2 * q ^ k / (1 + q ^ (2 * k))

/-- Chebyshev polynomials reproduce the hyperbolic recurrence of `σ^k + σ^{-k}`. -/
private theorem chebyshev_eval_add_inv {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    (Chebyshev.T ℝ k).eval ((σ + σ⁻¹) / 2) = (σ ^ k + σ⁻¹ ^ k) / 2 := by
  let x : ℝ := (σ + σ⁻¹) / 2
  have hrec (k : ℕ) : (Chebyshev.T ℝ (k + 2)).eval x =
      2 * x * (Chebyshev.T ℝ (k + 1)).eval x - (Chebyshev.T ℝ k).eval x := by
    rw [Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
  suffices ∀ k : ℕ, (Chebyshev.T ℝ k).eval x = (σ ^ k + σ⁻¹ ^ k) / 2 ∧
      (Chebyshev.T ℝ (k + 1)).eval x =
        (σ ^ (k + 1) + σ⁻¹ ^ (k + 1)) / 2 by
    exact (this k).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp [Chebyshev.T_zero, x]
    · simp [Chebyshev.T_one, x]
  | succ k ih =>
    obtain ⟨hk, hk1⟩ := ih
    refine ⟨hk1, ?_⟩
    have h1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    have h2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by rw [Nat.cast_add, Nat.cast_ofNat]
    have hidx : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by
      rw [h1, h2]
      ring
    have hstep : k + 1 + 1 = k + 2 := by omega
    rw [hidx, h2, hrec k, hk, hk1, hstep]
    dsimp [x]
    have hσ1 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
    have hA : σ * σ⁻¹ ^ (k + 1) = σ⁻¹ ^ k := by
      rw [pow_succ, mul_comm (σ⁻¹ ^ k) σ⁻¹, ← mul_assoc, hσ1, one_mul]
    have hB : σ⁻¹ * σ ^ (k + 1) = σ ^ k := by
      rw [pow_succ', ← mul_assoc, mul_comm σ⁻¹ σ, hσ1, one_mul]
    have hC : σ * σ ^ (k + 1) = σ ^ (k + 2) := by
      rw [mul_comm, ← pow_succ]
    have hD : σ⁻¹ * σ⁻¹ ^ (k + 1) = σ⁻¹ ^ (k + 2) := by
      rw [mul_comm, ← pow_succ]
    have hnum : (σ + σ⁻¹) * (σ ^ (k + 1) + σ⁻¹ ^ (k + 1)) - (σ ^ k + σ⁻¹ ^ k) =
        σ ^ (k + 2) + σ⁻¹ ^ (k + 2) := by
      calc
        (σ + σ⁻¹) * (σ ^ (k + 1) + σ⁻¹ ^ (k + 1)) - (σ ^ k + σ⁻¹ ^ k) =
            σ * σ ^ (k + 1) + σ * σ⁻¹ ^ (k + 1) + σ⁻¹ * σ ^ (k + 1) +
              σ⁻¹ * σ⁻¹ ^ (k + 1) - (σ ^ k + σ⁻¹ ^ k) := by ring
        _ = σ ^ (k + 2) + σ⁻¹ ^ k + σ ^ k + σ⁻¹ ^ (k + 2) -
            (σ ^ k + σ⁻¹ ^ k) := by rw [hA, hB, hC, hD]
        _ = σ ^ (k + 2) + σ⁻¹ ^ (k + 2) := by ring
    rw [mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc, ← sub_div, hnum]

/-- At step zero the contraction factor is one, including the convention `0 ^ 0 = 1`. -/
private theorem cgContraction_zero (γ Γ : ℝ) : cgContraction γ Γ 0 = 1 := by
  dsimp [cgContraction]
  rw [pow_zero, mul_one, one_add_one_eq_two]
  exact div_self two_ne_zero

/-- Equal spectral endpoints make every positive step contract by zero. -/
private theorem cgContraction_of_eq {γ : ℝ} (hγ : γ ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    cgContraction γ γ k = 0 := by
  have hq : (Real.sqrt (γ / γ) - 1) / (Real.sqrt (γ / γ) + 1) = 0 := by
    rw [div_self hγ, Real.sqrt_one, sub_self, zero_div]
  dsimp [cgContraction]
  rw [hq, zero_pow hk, zero_pow (mul_ne_zero two_ne_zero hk), mul_zero, zero_div]

/-- The shifted Chebyshev value is the reciprocal of the CG contraction. -/
private theorem inv_chebyshev_eq_cgContraction {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ < Γ)
    (k : ℕ) :
    1 / (Chebyshev.T ℝ k).eval ((Γ + γ) / (Γ - γ)) = cgContraction γ Γ k := by
  let κ : ℝ := Γ / γ
  let s : ℝ := Real.sqrt κ
  have hκ : 1 < κ := (one_lt_div hγ).mpr hΓ
  have hs : 1 < s := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hs0 : 0 < s - 1 := sub_pos.mpr hs
  have hs1 : 0 < s + 1 := by linarith
  let σ : ℝ := (s + 1) / (s - 1)
  have hσ : 0 < σ := div_pos (by linarith) hs0
  let q : ℝ := (s - 1) / (s + 1)
  have hq0 : 0 < q := div_pos hs0 hs1
  have hσq : σ⁻¹ = q := by dsimp [σ, q]; field_simp [hs0.ne', hs1.ne']
  have hqdef : q = (Real.sqrt (Γ / γ) - 1) / (Real.sqrt (Γ / γ) + 1) := by
    dsimp [q, s, κ]
  have hs2 : s ^ 2 = κ := by
    dsimp [s]
    rw [pow_two]
    exact Real.mul_self_sqrt (zero_le_one.trans hκ.le)
  have hρ : (σ + σ⁻¹) / 2 = (Γ + γ) / (Γ - γ) := by
    rw [hσq]
    have hden : s ^ 2 - 1 ≠ 0 := (sub_pos.mpr (by nlinarith [hs])).ne'
    calc
      (σ + q) / 2 = ((s + 1) / (s - 1) + (s - 1) / (s + 1)) / 2 := by
        dsimp [σ, q]
      _ = (s ^ 2 + 1) / (s ^ 2 - 1) := by
        field_simp [hs0.ne', hs1.ne', hden]
        ring
      _ = (κ + 1) / (κ - 1) := by rw [hs2]
      _ = (Γ + γ) / (Γ - γ) := by
        have h1 : κ + 1 = (Γ + γ) / γ := by
          dsimp [κ]
          exact div_add_one hγ.ne'
        have h2 : κ - 1 = (Γ - γ) / γ := by
          dsimp [κ]
          exact div_sub_one hγ.ne'
        rw [h1, h2]
        field_simp [hγ.ne', (sub_pos.mpr hΓ).ne']
  have hT := chebyshev_eval_add_inv hσ.ne' k
  rw [hρ, hσq] at hT
  have hpos : 0 < (σ ^ k + q ^ k) / 2 := by
    exact div_pos (add_pos (pow_pos hσ k) (pow_pos hq0 k)) two_pos
  have hTpos : 0 < (Chebyshev.T ℝ k).eval ((Γ + γ) / (Γ - γ)) := by
    rw [hT]; exact hpos
  have hqσ : q * σ = 1 := by rw [← hσq, inv_mul_cancel₀ hσ.ne']
  have hmul : q ^ k * σ ^ k = 1 := by rw [← mul_pow, hqσ, one_pow]
  calc
    1 / (Chebyshev.T ℝ k).eval ((Γ + γ) / (Γ - γ))
        = 1 / ((σ ^ k + q ^ k) / 2) := by rw [hT]
    _ = 2 / (σ ^ k + q ^ k) := by rw [one_div, inv_div]
    _ = 2 * q ^ k / (1 + q ^ (2 * k)) := by
      have hqq : q ^ (2 * k) = q ^ k * q ^ k := by rw [two_mul, pow_add]
      rw [div_eq_div_iff (add_pos (pow_pos hσ k) (pow_pos hq0 k)).ne'
        (add_pos one_pos (pow_pos hq0 (2 * k))).ne']
      rw [← hmul, hqq]
      ring
    _ = cgContraction γ Γ k := by simp [cgContraction, hqdef]

/-- The CG contraction is positive when the spectral interval is nondegenerate. -/
private theorem cgContraction_pos {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ < Γ) (k : ℕ) :
    0 < cgContraction γ Γ k := by
  have hs : 1 < Real.sqrt (Γ / γ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hγ).mpr hΓ)
  have hq : 0 < (Real.sqrt (Γ / γ) - 1) / (Real.sqrt (Γ / γ) + 1) :=
    div_pos (sub_pos.mpr hs) (by linarith)
  dsimp [cgContraction]
  exact div_pos (mul_pos two_pos (pow_pos hq k))
    (add_pos one_pos (pow_pos hq (2 * k)))

/-- A real residual polynomial of degree at most `k`, normalized at `0`, stays below the
CG contraction on the spectral interval `[γ, Γ]`. -/
private theorem exists_cg_poly {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ∀ t ∈ Set.Icc γ Γ, |p.eval t| ≤ cgContraction γ Γ k := by
  by_cases hlt : γ < Γ
  · let δ : ℝ := Γ - γ
    have hδ : 0 < δ := sub_pos.mpr hlt
    let ρ : ℝ := (Γ + γ) / δ
    let c : ℝ := 2 / δ
    have hc : c ≠ 0 := div_ne_zero two_ne_zero hδ.ne'
    let T : ℝ[X] := Chebyshev.T ℝ k
    have hTpos : 0 < T.eval ρ := by
      have hC := cgContraction_pos hγ hlt k
      rw [← inv_chebyshev_eq_cgContraction hγ hlt k, one_div] at hC
      exact inv_pos.mp hC
    let aff : ℝ[X] := C ρ + C (-c) * X
    let p : ℝ[X] := C (T.eval ρ)⁻¹ * T.comp aff
    have hpe (t : ℝ) : p.eval t = (T.eval ρ)⁻¹ * T.eval (ρ - c * t) := by
      dsimp [p, aff]
      rw [eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
      ring
    have hTn : T.natDegree = k := by
      dsimp [T]
      simp [Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hAff : aff.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp [natDegree_C]
      · exact le_of_eq (natDegree_C_mul_X _ (neg_ne_zero.mpr hc))
    have hdeg : p.natDegree ≤ k := by
      refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      rw [hTn]
      exact (Nat.mul_le_mul_left k hAff).trans_eq (Nat.mul_one k)
    have hp0 : p.eval 0 = 1 := by
      rw [hpe, mul_zero, sub_zero, inv_mul_cancel₀ hTpos.ne']
    refine ⟨p, hdeg, hp0, ?_⟩
    intro t ht
    have hz : ρ - c * t ∈ Set.Icc (-1) 1 := by
      have hlin : ρ - c * t = (Γ + γ - 2 * t) / δ := by
        dsimp [ρ, c, δ]
        field_simp [hδ.ne']
      rw [hlin]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hδ]
        linarith [ht.2]
      · rw [div_le_iff₀ hδ]
        linarith [ht.1]
    have habs : |T.eval (ρ - c * t)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr hz)
    rw [hpe, abs_mul, abs_inv, abs_of_pos hTpos]
    refine (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hTpos.le)).trans ?_
    rw [mul_one, ← one_div]
    exact le_of_eq (inv_chebyshev_eq_cgContraction hγ hlt k)
  · have hΓeq : γ = Γ := (le_antisymm (not_lt.mp hlt) hΓ).symm
    subst hΓeq
    by_cases hk : k = 0
    · subst hk
      refine ⟨1, by simp, by simp, ?_⟩
      intro _t _ht
      simp [cgContraction_zero, abs_one]
    · let p : ℝ[X] := 1 - C γ⁻¹ * X
      have hdeg : p.natDegree ≤ k := by
        dsimp [p]
        refine (natDegree_sub_le _ _).trans ?_
        refine (max_le (by simp [natDegree_one]) ?_).trans
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
        rw [natDegree_C_mul_X _ (inv_ne_zero hγ.ne')]
      have hp0 : p.eval 0 = 1 := by
        dsimp [p]
        simp
      refine ⟨p, hdeg, hp0, ?_⟩
      intro t ht
      have htγ : t = γ := le_antisymm ht.2 ht.1
      rw [htγ, cgContraction_of_eq hγ.ne' hk]
      have he : p.eval γ = 0 := by
        dsimp [p]
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ hγ.ne', sub_self]
      rw [he, abs_zero]

section CGEnergy

open scoped MatrixOrder

/-- A Hermitian matrix with positive Euclidean quadratic form is positive definite. -/
private theorem matrix_posDef_of_re_inner {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian)
    (hpos : ∀ v : EuclideanSpace 𝕜 (Fin n), v ≠ 0 →
      0 < RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx => ?_
  let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h => hx <| by
    simpa [v, WithLp.ofLp_toLp] using congrArg WithLp.ofLp h
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hposv : 0 < ⟪v, M.toEuclideanLin v⟫_𝕜 :=
    RCLike.pos_iff.mpr ⟨hpos v hv, hsym.im_inner_self_apply v⟩
  have hdot : ⟪v, M.toEuclideanLin v⟫_𝕜 = star x ⬝ᵥ (M *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simp only [v]
    exact dotProduct_comm _ _
  exact hdot ▸ hposv

/-- The quadratic form of a symmetric operator is the weighted sum of its eigenvalues. -/
private theorem re_quadratic_eigen {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hT : T.IsSymmetric) (v : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ⟪v, T v⟫_𝕜 =
      ∑ i, hT.eigenvalues finrank_euclideanSpace_fin i *
        ‖(hT.eigenvectorBasis finrank_euclideanSpace_fin).repr v i‖ ^ 2 := by
  let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let μ : Fin n → ℝ := hT.eigenvalues hn
  have hcoord (i : Fin n) : b.repr (T v) i = (μ i : 𝕜) * b.repr v i := by
    simpa [RCLike.real_smul_eq_coe_mul] using hT.eigenvectorBasis_apply_self_apply hn v i
  have hsum : ⟪b.repr v, b.repr (T v)⟫_𝕜 =
      ∑ i, ((μ i * ‖b.repr v i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, hcoord, mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul]
  rw [← b.repr.inner_map_map v (T v), hsum, ← map_sum (algebraMap ℝ 𝕜)]
  exact RCLike.ofReal_re _

/-- Real polynomials act by their scalar values on an eigenbasis. -/
private theorem repr_aeval_eigen {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hT : T.IsSymmetric) (p : ℝ[X]) (v : EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).repr
        ((Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v) i =
      algebraMap ℝ 𝕜 (p.eval (hT.eigenvalues finrank_euclideanSpace_fin i)) *
        (hT.eigenvectorBasis finrank_euclideanSpace_fin).repr v i := by
  let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let μ : Fin n → ℝ := hT.eigenvalues hn
  have hE (j : Fin n) : (Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) (b j) =
      algebraMap ℝ 𝕜 (p.eval (μ j)) • b j := by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hT.apply_eigenvectorBasis hn j),
      Polynomial.eval_map_algebraMap]
    rw [← RCLike.algebraMap_eq_ofReal]
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have hlin : (Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v =
      ∑ j, (algebraMap ℝ 𝕜 (p.eval (μ j)) * b.repr v j) • b j := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hE, smul_smul, mul_comm]
  let f : EuclideanSpace 𝕜 (Fin n) :=
    WithLp.toLp 2 fun j => algebraMap ℝ 𝕜 (p.eval (μ j)) * b.repr v j
  have hsum : ∑ j, (algebraMap ℝ 𝕜 (p.eval (μ j)) * b.repr v j) • b j =
      b.repr.symm f := by
    rw [← b.sum_repr_symm]
  rw [hlin, hsum, LinearIsometryEquiv.apply_symm_apply]

/-- On a spectral interval in `[γ, Γ]`, a uniform polynomial bound controls the energy. -/
private theorem sqrt_re_inner_aeval_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hT : T.IsSymmetric) {γ : ℝ} (hγ : 0 ≤ γ) {Γ C : ℝ}
    (hμ : ∀ i, hT.eigenvalues finrank_euclideanSpace_fin i ∈ Set.Icc γ Γ)
    (p : ℝ[X]) (hC : 0 ≤ C) (habs : ∀ t ∈ Set.Icc γ Γ, |p.eval t| ≤ C)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    Real.sqrt (RCLike.re ⟪(Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v,
        T ((Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v)⟫_𝕜) ≤
      C * Real.sqrt (RCLike.re ⟪v, T v⟫_𝕜) := by
  let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let μ : Fin n → ℝ := hT.eigenvalues hn
  have hnorm (i : Fin n) : ‖b.repr ((Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v) i‖ ^ 2 =
      (p.eval (μ i)) ^ 2 * ‖b.repr v i‖ ^ 2 := by
    rw [repr_aeval_eigen hT p v i, norm_mul, RCLike.algebraMap_eq_ofReal,
      RCLike.norm_ofReal, mul_pow, sq_abs]
  have hle : ∑ i, μ i * ((p.eval (μ i)) ^ 2 * ‖b.repr v i‖ ^ 2) ≤
      C ^ 2 * ∑ i, μ i * ‖b.repr v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : (p.eval (μ i)) ^ 2 ≤ C ^ 2 := (sq_le_sq).mpr
      ((habs (μ i) (hμ i)).trans_eq (abs_of_nonneg hC).symm)
    calc
      μ i * ((p.eval (μ i)) ^ 2 * ‖b.repr v i‖ ^ 2) =
          (p.eval (μ i)) ^ 2 * (μ i * ‖b.repr v i‖ ^ 2) := mul_left_comm _ _ _
      _ ≤ C ^ 2 * (μ i * ‖b.repr v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq (mul_nonneg (hγ.trans (hμ i).1) (sq_nonneg _))
  have hL := re_quadratic_eigen hT ((Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) v)
  have hR := re_quadratic_eigen hT v
  dsimp only [hn, b, μ] at hnorm
  rw [hL]
  simp_rw [hnorm]
  calc
    Real.sqrt (∑ i, μ i * ((p.eval (μ i)) ^ 2 * ‖b.repr v i‖ ^ 2)) ≤
        Real.sqrt (C ^ 2 * ∑ i, μ i * ‖b.repr v i‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = C * Real.sqrt (∑ i, μ i * ‖b.repr v i‖ ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    _ = C * Real.sqrt (RCLike.re ⟪v, T v⟫_𝕜) := by rw [hR]

/-- Eigenvalues of `S⁻¹ A S⁻¹` lie between the generalized Rayleigh bounds. -/
private theorem cg_eigenvalue_Icc {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L Slin Sinv : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    {M : Matrix (Fin n) (Fin n) 𝕜} {T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hS : Slin.IsSymmetric) (hSid : Slin.comp Sinv = LinearMap.id)
    (hMlin : M.toEuclideanLin = Slin.comp Slin) (hT : T.IsSymmetric)
    (hTdef : T = Sinv.comp (L.comp Sinv)) {γ Γ : ℝ}
    (hbound : ∀ v : EuclideanSpace 𝕜 (Fin n),
      γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, L v⟫_𝕜 ∧
      RCLike.re ⟪v, L v⟫_𝕜 ≤ Γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜) (i : Fin n) :
    hT.eigenvalues finrank_euclideanSpace_fin i ∈ Set.Icc γ Γ := by
  let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let v := Sinv (b i)
  have hSv : Slin v = b i := by
    dsimp only [v]
    rw [← LinearMap.comp_apply, hSid, LinearMap.id_apply]
  have hinnerM : ⟪v, M.toEuclideanLin v⟫_𝕜 = 1 := by
    rw [hMlin, LinearMap.comp_apply, hSv, ← hS v (b i), hSv, inner_self_eq_norm_sq_to_K,
      b.norm_eq_one i]
    simp
  have hLT : L v = Slin (T (b i)) := by
    rw [hTdef, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply Slin Sinv,
      hSid, LinearMap.id_apply]
  have hinnerA : ⟪v, L v⟫_𝕜 = (hT.eigenvalues hn i : 𝕜) := by
    rw [hLT, hT.apply_eigenvectorBasis hn i, map_smul, inner_smul_right, ← hS v (b i), hSv,
      inner_self_eq_norm_sq_to_K, b.norm_eq_one i]
    simp
  have hbnd := hbound v
  rw [hinnerM, hinnerA, RCLike.one_re, RCLike.ofReal_re, mul_one, mul_one] at hbnd
  exact hbnd

/-- Conjugation by `S⁻¹` intertwines polynomial calculus for `B` and `S⁻¹ A S⁻¹`. -/
private theorem aeval_comp_sqrt_inv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {B T Sinv : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hBT : B.comp Sinv = Sinv.comp T) (q : 𝕜[X]) :
    (Polynomial.aeval B q).comp Sinv = Sinv.comp (Polynomial.aeval T q) := by
  have hpow (m : ℕ) : (B ^ m).comp Sinv = Sinv.comp (T ^ m) := by
    induction m with
    | zero => simp [pow_zero, Module.End.one_eq_id]
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, hBT, LinearMap.comp_assoc]
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hr]
  | monomial m a =>
    ext v
    simp only [LinearMap.comp_apply, Polynomial.aeval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply]
    rw [← LinearMap.comp_apply (B ^ m) Sinv, hpow m, LinearMap.comp_apply, ← map_smul]

/-- A normalized polynomial correction of the initial error lies in the preconditioned Krylov
space. -/
private theorem sub_aeval_mem_krylov {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L Pc : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)}
    {x r dir : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : L sol = b) (h : IsConjugateGradient L Pc b x₀ x r dir)
    {k : ℕ} {q : 𝕜[X]} (hdeg : q.natDegree ≤ k) (hq0 : q.eval 0 = 1) :
    (Polynomial.aeval (Pc.comp L) q) (x₀ - sol) - (x₀ - sol) ∈
      krylovSubmodule (Pc.comp L) (Pc (r 0)) k := by
  let B := Pc.comp L
  let e0 := x₀ - sol
  have hBr : Pc (r 0) = - B e0 := by
    have hx0 : x 0 = x₀ := (isConjugateGradient_iff.mp h).1
    rw [isConjugateGradient_residual_eq h 0, hx0, ← hsol, ← LinearMap.map_sub L,
      ← neg_sub x₀ sol, LinearMap.map_neg L, LinearMap.map_neg Pc]
    dsimp only [B, e0]
    rw [LinearMap.comp_apply]
  have hgen (j : Fin k) : (B ^ j.val) (Pc (r 0)) = - (B ^ (j.val + 1)) e0 := by
    rw [hBr, map_neg]
    have hpow : (B ^ (j.val + 1)) e0 = (B ^ j.val) (B e0) := by
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [← hpow]
  have hs (c : Fin k → 𝕜) :
      (Polynomial.aeval B (∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j))) e0 =
        ∑ j : Fin k, c j • (B ^ (j.val + 1)) e0 := by
    simp only [map_sum, LinearMap.sum_apply, Polynomial.aeval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply]
  let d (j : Fin k) := q.coeff (j.val + 1)
  have hdiff : (Polynomial.aeval B q) e0 - e0 =
      ∑ j : Fin k, d j • (B ^ (j.val + 1)) e0 := by
    have hqcoeff : q.coeff 0 = 1 := q.coeff_zero_eq_eval_zero.trans hq0
    have hqsum : q = 1 + ∑ j : Fin k, Polynomial.monomial (j.val + 1) (d j) := by
      rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ',
        ← Fin.sum_univ_eq_sum_range, hqcoeff, pow_zero, mul_one, Polynomial.C_1, add_comm]
      simp only [d, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hqsum, map_add, LinearMap.add_apply, map_one, one_apply_eq_self, hs d,
      add_sub_cancel_left]
  rw [krylovSubmodule_def]
  refine (Submodule.mem_span_range_iff_exists_fun 𝕜).mpr ⟨fun j => - d j, ?_⟩
  rw [hdiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hgen j, smul_neg, neg_smul, neg_neg]

/-- The polynomial energy bound transported back to the original inner product. -/
private theorem energyNorm_aeval_precond_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L Slin Sinv : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    {M : Matrix (Fin n) (Fin n) 𝕜}
    (hL : L.IsSymmetric) (hS : Slin.IsSymmetric) (hSinvSym : Sinv.IsSymmetric)
    (hSid : Slin.comp Sinv = LinearMap.id) (hSinvS : Sinv.comp Slin = LinearMap.id)
    (hMlin : M.toEuclideanLin = Slin.comp Slin)
    (hPc : (M⁻¹).toEuclideanLin = Sinv.comp Sinv) {γ Γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ v : EuclideanSpace 𝕜 (Fin n),
      γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, L v⟫_𝕜 ∧
      RCLike.re ⟪v, L v⟫_𝕜 ≤ Γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜)
    (p : ℝ[X]) {C : ℝ} (hC : 0 ≤ C) (habs : ∀ t ∈ Set.Icc γ Γ, |p.eval t| ≤ C)
    (e : EuclideanSpace 𝕜 (Fin n)) :
    energyNorm L ((Polynomial.aeval ((M⁻¹).toEuclideanLin.comp L) (p.map (algebraMap ℝ 𝕜))) e) ≤
      C * energyNorm L e := by
  let B := (M⁻¹).toEuclideanLin.comp L
  let T := Sinv.comp (L.comp Sinv)
  let q : 𝕜[X] := p.map (algebraMap ℝ 𝕜)
  have hT : T.IsSymmetric := by
    intro x y
    simp only [T, LinearMap.comp_apply]
    rw [hSinvSym, hL, hSinvSym]
  have hμ (i) := cg_eigenvalue_Icc hS hSid hMlin hT rfl hbound i
  have hBT : B.comp Sinv = Sinv.comp T := by
    ext v
    simp only [B, T, hPc, LinearMap.comp_apply]
  have hform (w) : RCLike.re ⟪Sinv w, L (Sinv w)⟫_𝕜 = RCLike.re ⟪w, T w⟫_𝕜 := by
    have hLsw : L (Sinv w) = Slin (T w) := by
      dsimp only [T]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply Slin Sinv, hSid,
        LinearMap.id_apply]
    rw [hLsw, ← hS (Sinv w) (T w), ← LinearMap.comp_apply, hSid, LinearMap.id_apply]
  have hinter := aeval_comp_sqrt_inv hBT q
  have he : e = Sinv (Slin e) := by rw [← LinearMap.comp_apply, hSinvS, LinearMap.id_apply]
  have htransport : (Polynomial.aeval B q) (Sinv (Slin e)) =
      Sinv ((Polynomial.aeval T q) (Slin e)) := by
    rw [← LinearMap.comp_apply, hinter, LinearMap.comp_apply]
  rw [energyNorm_def, energyNorm_def, he, htransport, hform, hform]
  exact sqrt_re_inner_aeval_le hT hγ.le hμ p hC habs (Slin e)

/-- **Gaps 5.13 and 5.17.** Condition-number bound for preconditioned CG in the
original energy norm. Take the preconditioner to be the identity for ordinary CG. -/
theorem IsConjugateGradient.energyNorm_error_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hMpos : ∀ v : EuclideanSpace 𝕜 (Fin n), v ≠ 0 → 0 < RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜)
    {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ v : EuclideanSpace 𝕜 (Fin n),
      γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ∧
      RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ≤ Γ * RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜)
    {b x₀ sol : EuclideanSpace 𝕜 (Fin n)} {x r p : ℕ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : A.toEuclideanLin sol = b)
    (h : IsConjugateGradient A.toEuclideanLin (M⁻¹).toEuclideanLin b x₀ x r p) (k : ℕ) :
    let q := (Real.sqrt (Γ / γ) - 1) / (Real.sqrt (Γ / γ) + 1)
    energyNorm A.toEuclideanLin (x k - sol) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * energyNorm A.toEuclideanLin (x₀ - sol) := by
  let L := A.toEuclideanLin
  have hL : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hMpd := matrix_posDef_of_re_inner hM hMpos
  let S := CFC.sqrt M
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg M
  have hSh : S.IsHermitian := hS0.posSemidef.isHermitian
  have hSq : S * S = M := CFC.sqrt_mul_sqrt_self M hMpd.posSemidef.nonneg
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMpd.isUnit
  have hdetS : IsUnit S.det := by
    have hdet : IsUnit (S.det * S.det) := by rwa [← Matrix.det_mul, hSq]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp hdet))
  let Slin := S.toEuclideanLin
  let Sinv := (S⁻¹).toEuclideanLin
  have hSsym : Slin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSh
  have hSinvSym : Sinv.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSh.inv
  have hSid : Slin.comp Sinv = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdetS, Matrix.toLpLin_one]
  have hSinvS : Sinv.comp Slin = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdetS, Matrix.toLpLin_one]
  have hPc : (M⁻¹).toEuclideanLin = Sinv.comp Sinv := by
    rw [← hSq, Matrix.mul_inv_rev, Matrix.toLpLin_mul_same]
  have hMlin : M.toEuclideanLin = Slin.comp Slin := by rw [← hSq, Matrix.toLpLin_mul_same]
  have hLpos : ∀ v, v ≠ 0 → 0 < RCLike.re ⟪v, L v⟫_𝕜 :=
    fun v hv => (mul_pos hγ (hMpos v hv)).trans_le (hbound v).1
  have hinj : Function.Injective Sinv := by
    intro a b hab
    apply_fun Slin at hab
    simpa [← LinearMap.comp_apply, hSid, LinearMap.id_apply] using hab
  have hPcpos : ∀ v, v ≠ 0 → 0 < RCLike.re ⟪v, (M⁻¹).toEuclideanLin v⟫_𝕜 := by
    intro v hv
    rw [hPc, LinearMap.comp_apply, ← hSinvSym v (Sinv v), inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    intro h0
    exact hv (hinj (by simpa using h0))
  have hmin := isConjugateGradient_energyNorm_sub_le_precond hL
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.inv) hLpos hPcpos hsol h k
  obtain ⟨pr, hdeg, hp0, hpI⟩ := exists_cg_poly hγ hΓ k
  have hC : 0 ≤ cgContraction γ Γ k := (abs_nonneg _).trans (hpI γ ⟨le_rfl, hΓ⟩)
  let q : 𝕜[X] := pr.map (algebraMap ℝ 𝕜)
  have hdegq : q.natDegree ≤ k := (natDegree_map_le (p := pr)).trans hdeg
  have hq0 : q.eval 0 = 1 := by
    rw [eval_map_algebraMap, ← map_zero (algebraMap ℝ 𝕜),
      aeval_algebraMap_apply_eq_algebraMap_eval, hp0, map_one]
  let B := (M⁻¹).toEuclideanLin.comp L
  have hmem := sub_aeval_mem_krylov hsol h hdegq hq0
  let y := x₀ + ((Polynomial.aeval B q) (x₀ - sol) - (x₀ - sol))
  have hy : y - x₀ ∈ krylovSubmodule B ((M⁻¹).toEuclideanLin (r 0)) k := by
    have hyd : y - x₀ = (Polynomial.aeval B q) (x₀ - sol) - (x₀ - sol) := by
      dsimp [y]; abel
    rw [hyd]
    exact hmem
  have hys : y - sol = (Polynomial.aeval B q) (x₀ - sol) := by
    dsimp [y]; abel
  have h1 := hmin.2.2 y hy
  rw [hys] at h1
  have h2 := energyNorm_aeval_precond_le hL hSsym hSinvSym hSid hSinvS hMlin hPc hγ hbound pr
    hC hpI (x₀ - sol)
  simpa [cgContraction, L] using h1.trans h2

end CGEnergy

/-- A GMRES iterate is a residual minimizer in its affine Krylov space. -/
def IsGMRESIterate {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A : H →ₗ[𝕜] H) (b x₀ : H) (k : ℕ) (x : H) : Prop :=
  let K := krylovSubmodule A (b - A x₀) k
  x - x₀ ∈ K ∧ ∀ y, y - x₀ ∈ K → ‖b - A x‖ ≤ ‖b - A y‖

/-- A GMRES iterate lies in the affine Krylov space and minimizes the residual norm there. -/
theorem isGMRESIterate_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →ₗ[𝕜] H} {b x₀ : H} {k : ℕ} {x : H} :
    IsGMRESIterate A b x₀ k x ↔ x - x₀ ∈ krylovSubmodule A (b - A x₀) k ∧
      ∀ y, y - x₀ ∈ krylovSubmodule A (b - A x₀) k → ‖b - A x‖ ≤ ‖b - A y‖ := Iff.rfl

/-- **Gap 5.14.** GMRES residual minimization is equivalently a normalized polynomial
minimization. -/
theorem IsGMRESIterate.isLeast_residual_polynomial {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : H →ₗ[𝕜] H}
    {b x₀ x : H} {k : ℕ} (h : IsGMRESIterate A b x₀ k x) :
    IsLeast {t : ℝ | ∃ p : 𝕜[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      t = ‖(Polynomial.aeval A p) (b - A x₀)‖} ‖b - A x‖ := by
  let r := b - A x₀
  have hs (c : Fin k → 𝕜) :
      (Polynomial.aeval A (∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j))) r =
      A (∑ j : Fin k, c j • (A ^ j.val) r) := by
    simp only [map_sum, LinearMap.sum_apply, Polynomial.aeval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply, pow_succ', mul_apply_eq_comp, map_smul]
  obtain ⟨hx, hmin⟩ := isGMRESIterate_iff.mp h
  rw [krylovSubmodule_def] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  let p : 𝕜[X] := 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j)
  refine ⟨⟨p, ?_, ?_, ?_⟩, ?_⟩
  · apply (Polynomial.natDegree_sub_le _ _).trans
    rw [Polynomial.natDegree_one, zero_max]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.succ_le_of_lt i.isLt)
  · have hp : (Polynomial.evalRingHom (0 : 𝕜)) p = 1 := by
      have hp : p = 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j) := rfl
      rw [hp, map_sub, map_one, map_sum]
      simp
    exact hp
  · have hval : (Polynomial.aeval A p) r = b - A x := by
      have hp : p = 1 - ∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j) := rfl
      have hap : (Polynomial.aeval A) p = (1 : H →ₗ[𝕜] H) -
          (Polynomial.aeval A) (∑ j : Fin k, Polynomial.monomial (j.val + 1) (c j)) := by
        rw [hp, map_sub, map_one]
      rw [hap, LinearMap.sub_apply, one_apply_eq_self, hs, hc, map_sub]
      exact sub_sub_sub_cancel_right _ _ _
    exact congrArg norm hval.symm
  · rintro _ ⟨q, hq, hq0, rfl⟩
    let d (j : Fin k) := q.coeff (j.val + 1)
    have hqsum : q = 1 + ∑ j : Fin k, Polynomial.monomial (j.val + 1) (d j) := by
      have hqcoeff : q.coeff 0 = 1 := q.coeff_zero_eq_eval_zero.trans hq0
      rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), Finset.sum_range_succ',
        ← Fin.sum_univ_eq_sum_range, hqcoeff, pow_zero, mul_one, Polynomial.C_1, add_comm]
      simp only [d, Polynomial.C_mul_X_pow_eq_monomial]
    let y := x₀ - ∑ j : Fin k, d j • (A ^ j.val) r
    have hy : y - x₀ ∈ krylovSubmodule A r k := by
      dsimp only [y]
      rw [sub_sub_cancel_left, krylovSubmodule_def]
      exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun 𝕜).mpr ⟨d, rfl⟩)
    have hval : (Polynomial.aeval A q) r = b - A y := by
      rw [hqsum, map_add, LinearMap.add_apply, map_one, one_apply_eq_self, hs]
      dsimp only [r, y]
      rw [map_sub, sub_sub_eq_add_sub]
      abel
    rw [hval]
    exact hmin y hy

/-- **Gap 5.15.** Every positive nonincreasing residual curve can occur with any
prescribed nonzero characteristic roots. -/
theorem exists_isGMRESIterate_norm_residual_eq {n : ℕ} (f : Fin (n + 1) → ℝ)
    (eigs : Fin (n + 1) → ℂ) (hf : Antitone f) (hpos : ∀ k, 0 < f k) (he : ∀ j, eigs j ≠ 0) :
    ∃ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (b : EuclideanSpace ℂ (Fin (n + 1)))
      (x : ℕ → EuclideanSpace ℂ (Fin (n + 1))),
      A.charpoly.roots = Multiset.ofList (List.ofFn eigs) ∧
        (∀ k, IsGMRESIterate A.toEuclideanLin b 0 k (x k)) ∧
        (∀ k : Fin (n + 1), ‖b - A.toEuclideanLin (x k.val)‖ = f k) ∧
        A.toEuclideanLin (x (n + 1)) = b := by
  sorry

/-- A quadratic lower bound for the numerical range on unit vectors extends by
homogeneity to arbitrary vectors. -/
private theorem mul_sq_norm_le_norm_inner_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {ν : ℝ}
    (hfield : ∀ v, ‖v‖ = 1 → ν ≤ ‖⟪v, A v⟫_ℂ‖) (v : H) :
    ν * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let s : ℂ := (↑‖v‖ : ℂ)⁻¹
  have hsn : ‖s‖ = ‖v‖⁻¹ := by simp [s]
  have hs : ‖s • v‖ = 1 := by rw [norm_smul, hsn, inv_mul_cancel₀ hn.ne']
  have h := hfield (s • v) hs
  rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
    hsn, ← mul_assoc, ← pow_two, inv_pow] at h
  simpa only [mul_comm ν] using (le_inv_mul_iff₀ (pow_pos hn 2)).mp h

/-- Orthogonal one-dimensional minimization of a residual along its image gives
the field-of-values contraction estimate. -/
private theorem exists_norm_sub_smul_le_of_fieldOfValues {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {ν M : ℝ} (hν : 0 < ν) (hνM : ν ≤ M)
    (hA : ∀ v, ‖A v‖ ≤ M * ‖v‖)
    (hfield : ∀ v, ν * ‖v‖ ^ 2 ≤ ‖⟪v, A v⟫_ℂ‖) (v : H) :
    ∃ β : ℂ, ‖v - β • A v‖ ≤ Real.sqrt (1 - ν ^ 2 / M ^ 2) * ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  have hm : 0 < M := hν.trans_le hνM
  have hw : A v ≠ 0 := by
    intro hz
    have hf := hfield v
    rw [hz, inner_zero_right, norm_zero] at hf
    exact (not_le_of_gt (mul_pos hν (pow_pos (norm_pos_iff.mpr hv) 2))) hf
  have hwn : 0 < ‖A v‖ := norm_pos_iff.mpr hw
  let β := ⟪A v, v⟫_ℂ / ((↑‖A v‖ : ℂ) ^ 2)
  have hden : (↑‖A v‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hwn.ne')
  have hβ : β * (↑‖A v‖ : ℂ) ^ 2 = ⟪A v, v⟫_ℂ := div_mul_cancel₀ _ hden
  have horth : ⟪β • A v, v - β • A v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    -- With the complex scalar field, the RCLike cast is Complex.ofReal.
    change (starRingEnd ℂ) β * (⟪A v, v⟫_ℂ - β * (↑‖A v‖ : ℂ) ^ 2) = 0
    rw [hβ, sub_self, mul_zero]
  have hpyth : ‖v‖ ^ 2 = ‖β • A v‖ ^ 2 + ‖v - β • A v‖ ^ 2 := by
    have hv' : β • A v + (v - β • A v) = v := by abel
    simpa only [hv', pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsize : ‖β • A v‖ = ‖⟪A v, v⟫_ℂ‖ / ‖A v‖ := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp [hwn.ne']
  have hratio : ν / M * ‖v‖ ≤ ‖β • A v‖ := by
    rw [hsize, norm_inner_symm]
    apply (le_div_iff₀ hwn).mpr
    calc
      ν / M * ‖v‖ * ‖A v‖ ≤ ν / M * ‖v‖ * (M * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hA v) (by positivity)
      _ = ν * ‖v‖ ^ 2 := by field_simp [hm.ne']
      _ ≤ _ := hfield v
  have hνsq : ν ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hν.le hνM _
  have hnon : 0 ≤ 1 - ν ^ 2 / M ^ 2 :=
    sub_nonneg.mpr ((div_le_one (pow_pos hm 2)).mpr hνsq)
  refine ⟨β, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [mul_pow, Real.sq_sqrt hnon]
  have hsq := pow_le_pow_left₀ (by positivity) hratio 2
  rw [mul_pow, div_pow] at hsq
  nlinarith only [hpyth, hsq]

/-- **Gap 5.18.** A uniform positive lower bound on the modulus of the field of values
yields the geometric GMRES residual factor. -/
theorem IsGMRESIterate.norm_residual_le_of_fieldOfValues {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {ν : ℝ} (hν : 0 < ν)
    (hfield : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 →
      ν ≤ ‖⟪v, A.toEuclideanLin v⟫_ℂ‖)
    {b x₀ x : EuclideanSpace ℂ (Fin (n + 1))} {k : ℕ}
    (h : IsGMRESIterate A.toEuclideanLin b x₀ k x) :
    A.det ≠ 0 ∧ ‖b - A.toEuclideanLin x‖ ≤
      (Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2)) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  let L := A.toEuclideanLin
  let r := b - L x₀
  let c := Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2)
  have hfield' := mul_sq_norm_le_norm_inner_of_unit L hfield
  have hA (v) : ‖L v‖ ≤ ‖A‖ * ‖v‖ := by
    have he : (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A) v = L v := by
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simpa only [he, Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A).le_opNorm v
  let u : EuclideanSpace ℂ (Fin (n + 1)) := PiLp.single 2 0 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hνA : ν ≤ ‖A‖ := by
    have hc := norm_inner_le_norm (𝕜 := ℂ) u (L u)
    rw [hu, one_mul] at hc
    have hAu := hA u
    rw [hu, mul_one] at hAu
    exact (hfield u hu).trans (hc.trans hAu)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv ↦ ?_
    have hf := hfield' v
    rw [hv, inner_zero_right, norm_zero] at hf
    by_contra! hne
    exact (not_le_of_gt (mul_pos hν (pow_pos (norm_pos_iff.mpr hne) 2))) hf
  have hM : Function.Injective A.mulVec := by
    intro u v huv
    exact congrArg (WithLp.ofLp : EuclideanSpace ℂ (Fin (n + 1)) → _)
      (hL (a₁ := WithLp.toLp 2 u) (a₂ := WithLp.toLp 2 v)
        (congrArg (WithLp.toLp 2) huv))
  refine ⟨isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hM)), ?_⟩
  suffices ∃ p : ℂ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ‖(Polynomial.aeval L p) r‖ ≤ c ^ k * ‖r‖ by
    obtain ⟨p, hp, hp₀, hpr⟩ := this
    exact (h.isLeast_residual_polynomial.2 ⟨p, hp, hp₀, rfl⟩).trans hpr
  clear h
  induction k with
  | zero => exact ⟨1, by simp, by simp, by simp [one_apply_eq_self]⟩
  | succ k ih =>
    obtain ⟨p, hp, hp₀, hpr⟩ := ih
    let v := (Polynomial.aeval L p) r
    obtain ⟨β, hβ⟩ := exists_norm_sub_smul_le_of_fieldOfValues L hν hνA hA hfield' v
    let q := (1 - C β * X) * p
    have hd : (1 - C β * X).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by
        simpa using (natDegree_C_mul_le β (X : ℂ[X])).trans natDegree_X_le)
    refine ⟨q, (natDegree_mul_le.trans (by omega)), by simp [q, hp₀], ?_⟩
    have hq : (Polynomial.aeval L q) r = v - β • L v := by
      simp [q, v, mul_apply_eq_comp, one_apply_eq_self, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one]
    rw [hq, pow_succ']
    exact hβ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpr (Real.sqrt_nonneg _))

end NASC
