module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Block
import NASC.Support.LinearAlgebra
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Successive overrelaxation

The Ostrowski–Reich criterion and the exact convergence interval of point and block SOR
are Gap 5.9. The proof uses the discrete Lyapunov identity for the splitting. Mathlib's
Gelfand formula supplies decay of stable powers, and its block triangular determinant
formula proves invertibility of the splitting matrix. TauCeti supplies the equivalence
between spectral membership and existence of a matrix eigenvector.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexOrder
open Filter Matrix

/-- The quadratic form of a matrix pulled back along a matrix product. -/
private theorem dotProduct_conjTranspose_mul_mul {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ ((Tᴴ * A * T) *ᵥ x) = star (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

/-- On an eigenvector, the discrete Lyapunov difference scales the original quadratic form
by `1 - ‖z‖²`. -/
private theorem re_dotProduct_discreteLyapunov_eq {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ)
    {x : Fin n → ℂ} {z : ℂ} (hx : T *ᵥ x = z • x) :
    (star x ⬝ᵥ ((A - Tᴴ * A * T) *ᵥ x)).re =
      (1 - ‖z‖ ^ 2) * (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_conjTranspose_mul_mul, hx,
    star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.sub_re]
  have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using Complex.conj_mul' z
  rw [← mul_assoc, hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sub_mul, one_mul]

/-- A positive definite discrete Lyapunov difference yields a stable iteration when the
original matrix is positive definite. -/
private theorem spectralRadius_lt_one_of_posDef_sub_conjTranspose_mul_mul {n : ℕ}
    {A T : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hQ : (A - Tᴴ * A * T).PosDef) :
    spectralRadius ℂ T < 1 := by
  by_cases hn : n = 0
  · subst n
    rw [Subsingleton.elim T 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h : spectralRadius ℂ T < (1 : ℝ≥0) := by
    refine spectrum.spectralRadius_lt_of_forall_lt T fun z hz ↦ ?_
    obtain ⟨x, hx, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    have ha := (Complex.lt_def.mp (hA.dotProduct_mulVec_pos hx)).1
    have hq := (Complex.lt_def.mp (hQ.dotProduct_mulVec_pos hx)).1
    rw [Complex.zero_re, re_dotProduct_discreteLyapunov_eq A T hTx] at hq
    have hz' : 0 < 1 - ‖z‖ ^ 2 := pos_of_mul_pos_left hq ha.le
    change ‖z‖ < 1
    nlinarith [norm_nonneg z]
  exact_mod_cast h

open scoped MatrixOrder in
/-- Semidefiniteness of a discrete Lyapunov difference of a stable iteration guarantees
semidefiniteness of the original matrix. -/
private theorem posSemidef_of_discreteLyapunov {n : ℕ}
    {A T : Matrix (Fin n) (Fin n) ℂ} (hT : spectralRadius ℂ T < 1)
    (hQ : (A - Tᴴ * A * T).PosSemidef) : A.PosSemidef := by
  have hp := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one T).mpr hT
  have hstar : Tendsto (fun k : ℕ ↦ (T ^ k)ᴴ) atTop (nhds 0) := by
    simpa only [Matrix.star_eq_conjTranspose, star_zero] using hp.star
  have ht : Tendsto (fun k : ℕ ↦ A - (T ^ k)ᴴ * A * T ^ k) atTop (nhds A) := by
    simpa only [Matrix.zero_mul, sub_zero] using
      tendsto_const_nhds (x := A) |>.sub ((hstar.mul_const A).mul hp)
  apply Matrix.nonneg_iff_posSemidef.mp
  apply ge_of_tendsto' ht
  intro k
  apply Matrix.nonneg_iff_posSemidef.mpr
  induction k with
  | zero => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
  | succ k ih =>
    have he : A - (T ^ (k + 1))ᴴ * A * T ^ (k + 1) =
        A - Tᴴ * A * T + Tᴴ * (A - (T ^ k)ᴴ * A * T ^ k) * T := by
      rw [pow_succ, Matrix.conjTranspose_mul]
      noncomm_ring
    rw [he]
    exact hQ.add (ih.conjTranspose_mul_mul_same T)

/-- A positive definite discrete Lyapunov difference of a stable iteration guarantees
positive definiteness of the original matrix. -/
private theorem posDef_of_discreteLyapunov {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℂ}
    (hT : spectralRadius ℂ T < 1) (hQ : (A - Tᴴ * A * T).PosDef) : A.PosDef := by
  have hA := posSemidef_of_discreteLyapunov hT hQ.posSemidef
  simpa only [sub_add_cancel] using hQ.add_posSemidef (hA.conjTranspose_mul_mul_same T)

/-- The SOR iteration is the identity minus the preconditioned coefficient matrix scaled
by the relaxation parameter. -/
private theorem sorIteration_eq_one_sub {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ)
    (hM : IsUnit (D - ω • E)) :
    (D - ω • E)⁻¹ * (ω • Eᴴ + (1 - ω) • D) =
      1 - ω • ((D - ω • E)⁻¹ * (D - E - Eᴴ)) := by
  let M := D - ω • E
  have he : ω • Eᴴ + (1 - ω) • D = M - ω • (D - E - Eᴴ) := by
    simp only [M, sub_smul, smul_sub, one_smul]
    abel
  rw [he, Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
    mul_smul_comm]

/-- The Lyapunov difference for SOR is a congruence of the diagonal part, scaled by
`ω * (2 - ω)`. -/
private theorem sor_discreteLyapunov_eq {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ)
    (hD : D.IsHermitian) (hM : IsUnit (D - ω • E)) :
    let A := D - E - Eᴴ
    let M := D - ω • E
    let K := M⁻¹ * A
    let T := M⁻¹ * (ω • Eᴴ + (1 - ω) • D)
    A - Tᴴ * A * T = (ω * (2 - ω)) • (Kᴴ * D * K) := by
  dsimp only
  let A := D - E - Eᴴ
  let M := D - ω • E
  let K := M⁻¹ * A
  have hA : A.IsHermitian := by
    unfold IsHermitian
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hD.eq]
    abel
  have hMK : M * K = A := by
    dsimp only [K]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
      Matrix.one_mul]
  have hKM : Kᴴ * Mᴴ = A := by
    rw [← Matrix.conjTranspose_mul, hMK, hA.eq]
  have hKmK : Kᴴ * (Mᴴ * K) = A * K := by rw [← Matrix.mul_assoc, hKM]
  have hs : M + Mᴴ - ω • A = (2 - ω) • D := by
    simp only [M, A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      hD.eq, sub_smul, two_smul, smul_sub]
    abel
  rw [sorIteration_eq_one_sub D E ω hM]
  change A - (1 - ω • K)ᴴ * A * (1 - ω • K) = _
  calc
    _ = ω • (Kᴴ * (M + Mᴴ - ω • A) * K) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc, hMK, hKmK, smul_sub, smul_add]
      abel
    _ = _ := by rw [hs, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- **Gap 5.9.** Ostrowski--Reich criterion at a relaxation parameter for which the
splitting is defined. -/
theorem spectralRadius_sor_lt_one_iff {n : ℕ}
    (D E : Matrix (Fin n) (Fin n) ℂ) {ω : ℝ} (hD : D.PosDef) (hω : 0 < ω) (hω' : ω < 2)
    (hM : (D - (ω : ℂ) • E).det ≠ 0) :
    spectralRadius ℂ ((D - (ω : ℂ) • E)⁻¹ * ((ω : ℂ) • Eᴴ + ((1 - ω : ℝ) : ℂ) • D)) <
      1 ↔ (D - E - Eᴴ).PosDef := by
  let A := D - E - Eᴴ
  let M := D - ω • E
  let K := M⁻¹ * A
  let T := M⁻¹ * (ω • Eᴴ + (1 - ω) • D)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
  have hQ := sor_discreteLyapunov_eq D E ω hD.isHermitian hunit
  have hK (hinj : Function.Injective K.mulVec) : (A - Tᴴ * A * T).PosDef :=
    hQ ▸ (hD.conjTranspose_mul_mul_same hinj).smul (mul_pos hω (sub_pos.mpr hω'))
  change spectralRadius ℂ T < 1 ↔ A.PosDef
  refine ⟨fun hT ↦ posDef_of_discreteLyapunov hT (hK ?_), fun hA ↦ ?_⟩
  · have hu : IsUnit (1 - T) := by
      rw [← one_smul ℂ T]
      apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius
      simpa only [nnNorm_one, ENNReal.coe_one, ENNReal.one_lt_inv] using hT
    have hsub : 1 - T = ω • K := by
      rw [show T = 1 - ω • K from sorIteration_eq_one_sub D E ω hunit, sub_sub_cancel]
    intro x y hxy
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [hsub, Matrix.smul_mulVec, Matrix.smul_mulVec, hxy]
  · apply spectralRadius_lt_one_of_posDef_sub_conjTranspose_mul_mul hA
    apply hK
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_nonsing_inv_iff.mpr hunit).mul
      hA.isUnit)

/-- In an SOR splitting, diagonal blocks of the coefficient matrix coincide with the
blocks of the diagonal part. -/
private theorem sor_sub_sub_conjTranspose_apply_eq_of_block_eq {n m : ℕ}
    (block : Fin n → Fin m) (D E : Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ i j, block i ≤ block j → E i j = 0) {i j : Fin n} (h : block i = block j) :
    (D - E - Eᴴ) i j = D i j := by
  simp [Matrix.sub_apply, Matrix.conjTranspose_apply, hE i j h.le, hE j i h.ge]

open scoped MatrixOrder in
/-- The block diagonal part of a positive definite matrix is positive definite. -/
private theorem posDef_blockDiagonal_part {n m : ℕ} (block : Fin n → Fin m)
    {A D : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (hD : ∀ i j, block i ≠ block j → D i j = 0)
    (hEq : ∀ i j, block i = block j → A i j = D i j) : D.PosDef := by
  let P (k : Fin m) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ if block i = k then 1 else 0)
  have hP (k : Fin m) : (P k)ᴴ = P k := by
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split <;> simp_all
  have he : D = ∑ k : Fin m, (P k)ᴴ * A * P k := by
    ext i j
    simp only [Matrix.sum_apply, hP]
    rw [Finset.sum_eq_single (block i)]
    · by_cases h : block i = block j
      · simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hEq i j h, h.symm]
      · simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hD i j h, Ne.symm h]
    · intro k _ hk
      simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hk]
    · simp
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [he]
    exact (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun k _ ↦
      Matrix.nonneg_iff_posSemidef.mpr (hA.posSemidef.conjTranspose_mul_mul_same (P k)))).1
  · obtain ⟨i, hi⟩ := not_forall.mp (fun h ↦ hx (funext h))
    have hPx : P (block i) *ᵥ x ≠ 0 := by
      intro h
      have hz := congrFun h i
      exact hi (by simpa [P, Matrix.mulVec_diagonal] using hz)
    rw [he, Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [dotProduct_conjTranspose_mul_mul]
    exact Finset.sum_pos' (fun k _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨block i, Finset.mem_univ _, hA.dotProduct_mulVec_pos hPx⟩

/-- The SOR splitting matrix is invertible when its block pivots are positive definite. -/
private theorem isUnit_blockSOR_splitting {n m : ℕ} (block : Fin n → Fin m)
    (D E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ) (hpos : D.PosDef)
    (hD : ∀ i j, block i ≠ block j → D i j = 0)
    (hE : ∀ i j, block i ≤ block j → E i j = 0) : IsUnit (D - ω • E) := by
  let b (i : Fin n) : (Fin m)ᵒᵈ := OrderDual.toDual (block i)
  let M := D - ω • E
  have hM : M.BlockTriangular b := by
    intro i j hij
    change block i < block j at hij
    simp [M, Matrix.sub_apply, Matrix.smul_apply, hD i j hij.ne, hE i j hij.le]
  have he (a : (Fin m)ᵒᵈ) : M.toSquareBlock b a = D.toSquareBlock b a := by
    ext i j
    have h : block i.val = block j.val := (i.property.trans j.property.symm)
    change D i.val j.val - ω • E i.val j.val = D i.val j.val
    rw [hE _ _ h.le, smul_zero, sub_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero, hM.det_fintype]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ by
    rw [he, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact (hpos.submatrix Subtype.val_injective).isUnit

/-- If SOR converges for a nonempty positive definite system, its relaxation parameter
lies in the open interval from zero to two. -/
private theorem sor_relaxationParameter_mem_Ioo_of_spectralRadius_lt_one {n : ℕ} [NeZero n]
    (D E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ) (hD : D.PosDef) (hA : (D - E - Eᴴ).PosDef)
    (hM : IsUnit (D - ω • E))
    (hT : spectralRadius ℂ ((D - ω • E)⁻¹ * (ω • Eᴴ + (1 - ω) • D)) < 1) :
    0 < ω ∧ ω < 2 := by
  let A := D - E - Eᴴ
  let K := (D - ω • E)⁻¹ * A
  let T := (D - ω • E)⁻¹ * (ω • Eᴴ + (1 - ω) • D)
  obtain ⟨z, hz, hρ⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  have hr : ‖z‖ < 1 := by
    change ‖z‖₊ < 1
    rw [← ENNReal.coe_lt_coe, hρ]
    exact hT
  obtain ⟨x, hx, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  have ha := (Complex.lt_def.mp (hA.dotProduct_mulVec_pos hx)).1
  have hQ : 0 < (star x ⬝ᵥ ((A - Tᴴ * A * T) *ᵥ x)).re := by
    rw [re_dotProduct_discreteLyapunov_eq A T hTx]
    exact mul_pos (by nlinarith [norm_nonneg z]) ha
  have hK : (Kᴴ * D * K).PosDef := hD.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_nonsing_inv_iff.mpr hM).mul hA.isUnit))
  have hb := (Complex.lt_def.mp (hK.dotProduct_mulVec_pos hx)).1
  have he := sor_discreteLyapunov_eq D E ω hD.isHermitian hM
  change A - Tᴴ * A * T = (ω * (2 - ω)) • (Kᴴ * D * K) at he
  rw [he, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re] at hQ
  have hp := pos_of_mul_pos_left hQ hb.le
  rcases mul_pos_iff.mp hp with h | h
  · exact ⟨h.1, sub_pos.mp h.2⟩
  · exfalso
    linarith [h.1, h.2]

/-- **Gap 5.9.** Block SOR has the same exact relaxation interval as point SOR.
The map `block` orders the blocks, and need not order the indices within each block. -/
theorem spectralRadius_blockSOR_lt_one_iff {n m : ℕ} [NeZero n]
    (block : Fin n → Fin m) (D E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ)
    (hD : ∀ i j, block i ≠ block j → D i j = 0)
    (hE : ∀ i j, block i ≤ block j → E i j = 0) (hA : (D - E - Eᴴ).PosDef) :
    spectralRadius ℂ ((D - (ω : ℂ) • E)⁻¹ * ((ω : ℂ) • Eᴴ + ((1 - ω : ℝ) : ℂ) • D)) <
      1 ↔ 0 < ω ∧ ω < 2 := by
  have hpos : D.PosDef := posDef_blockDiagonal_part block hA hD
    (fun _ _ ↦ sor_sub_sub_conjTranspose_apply_eq_of_block_eq block D E hE)
  have hM := isUnit_blockSOR_splitting block D E ω hpos hD hE
  change spectralRadius ℂ ((D - ω • E)⁻¹ * (ω • Eᴴ + (1 - ω) • D)) < 1 ↔ 0 < ω ∧ ω < 2
  refine ⟨sor_relaxationParameter_mem_Ioo_of_spectralRadius_lt_one D E ω hpos hA hM, ?_⟩
  rintro ⟨hω, hω'⟩
  exact (spectralRadius_sor_lt_one_iff D E hpos hω hω'
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM))).mpr hA

/-- **Gap 5.9.** For the point SOR splitting of a positive definite matrix, the exact
convergence interval is between zero and two. -/
theorem spectralRadius_pointSOR_lt_one_iff {n : ℕ} [NeZero n]
    (d : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) (ω : ℝ)
    (hE : ∀ i j, i ≤ j → E i j = 0) (hA : (Matrix.diagonal d - E - Eᴴ).PosDef) :
    spectralRadius ℂ ((Matrix.diagonal d - (ω : ℂ) • E)⁻¹ *
      ((ω : ℂ) • Eᴴ + ((1 - ω : ℝ) : ℂ) • Matrix.diagonal d)) < 1 ↔
      0 < ω ∧ ω < 2 := by
  exact spectralRadius_blockSOR_lt_one_iff id (Matrix.diagonal d) E ω
    (fun i j hij ↦ Matrix.diagonal_apply_ne _ hij) hE hA

end NASC
