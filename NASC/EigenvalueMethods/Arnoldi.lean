/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.Conditioning
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Arnoldi iteration and Ritz values

Krylov subspaces, Arnoldi frames and estimates for eigenvalue approximation.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter Matrix Polynomial

/-- The span of the first $k$ iterates of a vector under an endomorphism. -/
def krylovSubmodule {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A ^ j.val) b)

/-- The Krylov space of order `k` is spanned by `b, A b, …, A ^ (k - 1) b`. -/
theorem krylovSubmodule_def {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) :
    krylovSubmodule A b k = Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A ^ j.val) b) := (rfl)

/-- The Krylov space of order zero is trivial. -/
@[simp]
theorem krylovSubmodule_zero {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) : krylovSubmodule A b 0 = ⊥ := by
  rw [krylovSubmodule_def, Set.range_eq_empty, Submodule.span_empty]

/-- Krylov spaces increase with the order. -/
theorem krylovSubmodule_mono {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) {k l : ℕ} (hkl : k ≤ l) :
    krylovSubmodule A b k ≤ krylovSubmodule A b l := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hkl j, rfl⟩

/-- Applying an endomorphism raises the order of its Krylov space by at most one. -/
theorem map_krylovSubmodule_le_succ {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) :
    (krylovSubmodule A b k).map A ≤ krylovSubmodule A b (k + 1) := by
  rw [krylovSubmodule_def, krylovSubmodule_def, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨j.succ, by simp only [Fin.val_succ, pow_succ', mul_apply_eq_comp]⟩

/-- The span of any initial segment of a finite vector family is unchanged by
normalized Gram–Schmidt. -/
private theorem span_range_gramSchmidtNormed_krylov {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {k m : ℕ} (A : E →ₗ[𝕜] E) (b : E) (hk : k ≤ m) :
    Submodule.span 𝕜 (Set.range fun j : Fin k ↦
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun i : Fin m ↦ (A ^ i.val) b) (Fin.castLE hk j)) =
      krylovSubmodule A b k := by
  rw [krylovSubmodule_def]
  let f (i : Fin m) := (A ^ i.val) b
  -- The two indexings differ by the inclusion of the shorter finite type.
  change Submodule.span 𝕜 (Set.range fun j : Fin k ↦
    InnerProductSpace.gramSchmidtNormed 𝕜 f (Fin.castLE hk j)) =
    Submodule.span 𝕜 (Set.range fun j : Fin k ↦ f (Fin.castLE hk j))

  cases k with
  | zero => simp [Set.range_eq_empty]
  | succ k =>
    let j : Fin m := ⟨k, by omega⟩
    have him (g : Fin m → E) :
        Set.range (fun i : Fin (k + 1) ↦ g (Fin.castLE hk i)) = g '' Set.Iic j := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castLE hk i, by
          have := i.isLt
          change i.val ≤ k
          omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hle : i.val ≤ k := hi
        exact ⟨⟨i.val, by omega⟩, rfl⟩
    -- Mathlib's prefix-span theorem applies before normalizing the orthogonal vectors.
    rw [him, him, InnerProductSpace.span_gramSchmidtNormed,
      InnerProductSpace.span_gramSchmidt_Iic]

/-- A column of a matrix is the image of the corresponding Euclidean basis vector. -/
theorem toEuclideanLin_basisFun_eq_toLp_col {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι κ 𝕜) (j : κ) :
    Q.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 j) =
      WithLp.toLp 2 (Q.col j) := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  -- A single basis vector is the lift of its one-hot coordinate function.
  change WithLp.toLp 2 (Q *ᵥ Pi.single j 1) = WithLp.toLp 2 (Q.col j)
  rw [Matrix.mulVec_single_one]

/-- A Krylov prefix frame has zero compressed entries strictly below the subdiagonal,
because one application of the operator increases the Krylov order by at most one. -/
theorem inner_apply_eq_zero_of_orthonormal_krylov_prefix {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : ℕ}
    (L : E →ₗ[𝕜] E) (b : E) (q : Fin m → E) (ho : Orthonormal 𝕜 q)
    (hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ q (Fin.castLE hk j)) =
        krylovSubmodule L b k)
    {i j : Fin m} (hij : j.val + 1 < i.val) : ⟪q i, L (q j)⟫_𝕜 = 0 := by
  have hj : j.val + 1 ≤ m := j.isLt
  have hj' : j.val + 2 ≤ m := by omega
  have hqj : q j ∈ krylovSubmodule L b (j.val + 1) := by
    rw [← hprefix (j.val + 1) hj]
    exact Submodule.subset_span ⟨Fin.last _, rfl⟩
  have hAq := map_krylovSubmodule_le_succ L b (j.val + 1)
    (Submodule.mem_map_of_mem hqj)
  rw [← hprefix (j.val + 2) hj'] at hAq
  have hle : Submodule.span 𝕜
      (Set.range fun j' : Fin (j.val + 2) ↦ q (Fin.castLE hj' j')) ≤
      ((innerSL 𝕜 (q i)).toLinearMap).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j', rfl⟩
    apply LinearMap.mem_ker.mpr
    have horth := (orthonormal_iff_ite.mp ho i (Fin.castLE hj' j')).trans
      (ite_eq_right fun h ↦ by
        have hv : i.val = j'.val := Fin.val_eq_of_eq h
        have := j'.isLt
        omega)
    simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using horth
  exact hle hAq

/-- **Gap 4.13.** A full-dimensional Krylov space has a prefix-compatible orthonormal
Arnoldi frame whose compressed operator is upper Hessenberg. -/
theorem exists_arnoldiFrame {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (h : Module.finrank 𝕜 (krylovSubmodule A.toEuclideanLin b m) = m) :
    ∃ Q : Matrix (Fin n) (Fin m) 𝕜, Qᴴ * Q = 1 ∧
      (∀ (k : ℕ) (hk : k ≤ m),
        (Q.submatrix id (Fin.castLE hk)).toEuclideanLin.range =
          krylovSubmodule A.toEuclideanLin b k) ∧
      (Qᴴ * A * Q).IsUpperHessenberg := by
  classical
  let L := A.toEuclideanLin
  let f (j : Fin m) := (L ^ j.val) b
  let q := InnerProductSpace.gramSchmidtNormed 𝕜 f
  have hspan : Submodule.span 𝕜 (Set.range f) = krylovSubmodule A.toEuclideanLin b m := rfl
  have hf : LinearIndependent 𝕜 f := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank, Fintype.card_fin, hspan, h])
  have ho : Orthonormal 𝕜 q := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  let Q : Matrix (Fin n) (Fin m) 𝕜 := Matrix.of fun i j ↦ q j i
  have hq (i : Fin m) : Q.toEuclideanLin (EuclideanSpace.basisFun (Fin m) 𝕜 i) = q i := by
    rw [toEuclideanLin_basisFun_eq_toLp_col]
    rfl
  have he (M : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin m) :
      (Qᴴ * M * Q) i j = ⟪q i, M.toEuclideanLin (q j)⟫_𝕜 := by
    let e := EuclideanSpace.basisFun (Fin m) 𝕜
    calc
      _ = ⟪e i, (Qᴴ * M * Q).toEuclideanLin (e j)⟫_𝕜 := by
        rw [EuclideanSpace.basisFun_inner, toEuclideanLin_basisFun_eq_toLp_col]
        rfl
      _ = _ := by
        rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
          LinearMap.comp_apply, LinearMap.comp_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hq, hq]
  have hprefix (k : ℕ) (hk : k ≤ m) :
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ q (Fin.castLE hk j)) =
        krylovSubmodule L b k := span_range_gramSchmidtNormed_krylov L b hk
  refine ⟨Q, ?_, ?_, Matrix.isUpperHessenberg_fin_iff.mpr ?_⟩
  · ext i j
    rw [← Matrix.mul_one Qᴴ, he, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.one_apply, orthonormal_iff_ite.mp ho]
  · intro k hk
    let e := EuclideanSpace.basisFun (Fin k) 𝕜
    let T := (Q.submatrix id (Fin.castLE hk)).toEuclideanLin
    have hTe (j : Fin k) : T (e j) = q (Fin.castLE hk j) := by
      dsimp only [T]
      rw [toEuclideanLin_basisFun_eq_toLp_col]
      rfl
    calc
      T.range = (Submodule.span 𝕜 (Set.range e)).map T := by
        rw [← OrthonormalBasis.coe_toBasis, e.toBasis.span_eq, Submodule.map_top]
      _ = _ := by
        rw [Submodule.map_span, ← Set.range_comp]
        refine Eq.trans ?_ (hprefix k hk)
        exact congrArg (fun g ↦ Submodule.span 𝕜 (Set.range g)) (funext hTe)
  · intro i j hij
    rw [he]
    exact inner_apply_eq_zero_of_orthonormal_krylov_prefix L b q ho hprefix hij

/-- **Gap 4.14.** Kaniel–Paige–Saad: the upper Ritz value has the Chebyshev lower bound from
the leading spectral separation and the angle of the initial vector. -/
theorem kaniel_paige_saad {n m : ℕ}
    (A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hA : A.IsHermitian)
    (b q : EuclideanSpace ℝ (Fin (n + 3))) (hb : ‖b‖ = 1) (hq : ‖q‖ = 1)
    (hvec : A.toEuclideanLin q = hA.eigenvalues₀ 0 • q)
    (hc : ⟪q, b⟫_ℝ ≠ 0)
    (hgap : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm (Fin.last (n + 2))) <
      hA.eigenvalues₀ 1)
    (Q : Matrix (Fin (n + 3)) (Fin (m + 1)) ℝ) (hQ : Qᴴ * Q = 1)
    (hK : Q.toEuclideanLin.range = krylovSubmodule A.toEuclideanLin b (m + 1)) :
    let top := hA.eigenvalues₀ 0
    let second := hA.eigenvalues₀ 1
    let bottom := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm (Fin.last (n + 2)))
    let angle := (1 - ⟪q, b⟫_ℝ ^ 2) / ⟪q, b⟫_ℝ ^ 2
    let t := (Polynomial.Chebyshev.T ℝ m).eval (1 + 2 * (top - second) / (second - bottom))
    let ritz := (isHermitian_conjTranspose_mul_mul Q hA).eigenvalues₀ 0
    top - (top - bottom) * angle / t ^ 2 ≤ ritz ∧ ritz ≤ top := by
  sorry

end NASC
