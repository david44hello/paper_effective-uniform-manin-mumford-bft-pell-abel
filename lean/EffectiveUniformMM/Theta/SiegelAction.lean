/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.Theta
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The action of the symplectic group on the Siegel upper half-space

For `γ = (A, B; C, D) ∈ Sp_{2g}(ℤ)` and `τ ∈ ℍ_g` the matrix `C τ + D` is invertible and
`γ · τ = (A τ + B)(C τ + D)⁻¹` lies in `ℍ_g`. Mathlib's symplectic group is defined by
`γ J γᵀ = J` with `J = (0, -1; 1, 0)`; this is the usual group.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g : ℕ}

/-- The block `A` of `γ = (A, B; C, D)`, over `ℂ`. -/
def blockA (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)

/-- The block `B` of `γ = (A, B; C, D)`, over `ℂ`. -/
def blockB (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

/-- The block `C` of `γ = (A, B; C, D)`, over `ℂ`. -/
def blockC (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)

/-- The block `D` of `γ = (A, B; C, D)`, over `ℂ`. -/
def blockD (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

/-- The automorphy factor `C τ + D`. -/
def autFactor (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  blockC γ * τ + blockD γ

/-- The action `γ · τ = (A τ + B)(C τ + D)⁻¹`. -/
noncomputable def siegelAct (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (blockA γ * τ + blockB γ) * (autFactor γ τ)⁻¹

/-- The complex matrix of `γ` is made of the four blocks. -/
private lemma map_eq_fromBlocks (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    γ.map (Int.castRingHom ℂ) = fromBlocks (blockA γ) (blockB γ) (blockC γ) (blockD γ) := by
  ext (i | i) (j | j) <;> rfl

/-- The block relations of a symplectic matrix: `A Bᵀ` and `C Dᵀ` are symmetric and
`A Dᵀ - B Cᵀ = 1`. -/
theorem symplectic_block_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    blockA γ * (blockB γ)ᵀ = blockB γ * (blockA γ)ᵀ ∧
      blockC γ * (blockD γ)ᵀ = blockD γ * (blockC γ)ᵀ ∧
      blockA γ * (blockD γ)ᵀ - blockB γ * (blockC γ)ᵀ = 1 := by
  have key := SymplecticGroup.mem_iff.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
  rw [map_eq_fromBlocks, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at key
  obtain ⟨hAB, hAD, -, hCD⟩ := key
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add,
    add_zero] at hAB hAD hCD
  refine ⟨?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (by rw [← hAB]; abel)).symm
  · exact (sub_eq_zero.mp (by rw [← hCD]; abel)).symm
  · rw [← neg_inj, ← hAD]; abel

/-- The transposed block relations: `Aᵀ C` and `Bᵀ D` are symmetric and `Aᵀ D - Cᵀ B = 1`. -/
private lemma transpose_block_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (blockC γ)ᵀ * blockA γ = (blockA γ)ᵀ * blockC γ ∧
      (blockD γ)ᵀ * blockB γ = (blockB γ)ᵀ * blockD γ ∧
      (blockA γ)ᵀ * blockD γ = 1 + (blockC γ)ᵀ * blockB γ ∧
      (blockD γ)ᵀ * blockA γ = 1 + (blockB γ)ᵀ * blockC γ := by
  have key := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
  rw [map_eq_fromBlocks, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at key
  obtain ⟨hAC, hAD, hDA, hBD⟩ := key
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add,
    add_zero] at hAC hAD hDA hBD
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sub_eq_zero.mp (by rw [← hAC]; abel)
  · exact sub_eq_zero.mp (by rw [← hBD]; abel)
  · rw [← sub_eq_iff_eq_add, ← neg_inj, ← hAD]; abel
  · rw [← sub_eq_iff_eq_add, ← hDA]; abel

/-- The main identity: with `N = A τ + B` and `M = C τ + D`,
`(σ Cᵀ + Dᵀ) N - (σ Aᵀ + Bᵀ) M = τ - σ` for every matrix `σ`. -/
private lemma twisted_relation {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * (blockC γ)ᵀ + (blockD γ)ᵀ) * (blockA γ * τ + blockB γ) -
      (σ * (blockA γ)ᵀ + (blockB γ)ᵀ) * autFactor γ τ = τ - σ := by
  obtain ⟨hCA, hDB, hAD, hDA⟩ := transpose_block_relations hγ
  have expand : ∀ P Q R S : Matrix (Fin g) (Fin g) ℂ,
      (σ * P + Q) * (R * τ + S) = σ * (P * R) * τ + σ * (P * S) + Q * R * τ + Q * S := by
    intro P Q R S
    noncomm_ring
  rw [autFactor, expand, expand, hCA, hDB, hAD, hDA]
  noncomm_ring

/-- The blocks are real: the conjugate transpose is the transpose. -/
private lemma conjTranspose_map_intCast (P : Matrix (Fin g) (Fin g) ℤ) :
    (P.map (Int.cast : ℤ → ℂ))ᴴ = (P.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp

private lemma conjTranspose_autFactor (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (autFactor γ τ)ᴴ = τᴴ * (blockC γ)ᵀ + (blockD γ)ᵀ := by
  rw [autFactor, conjTranspose_add, conjTranspose_mul, blockC, blockD,
    conjTranspose_map_intCast, conjTranspose_map_intCast]

private lemma conjTranspose_numerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (blockA γ * τ + blockB γ)ᴴ = τᴴ * (blockA γ)ᵀ + (blockB γ)ᵀ := by
  rw [conjTranspose_add, conjTranspose_mul, blockA, blockB,
    conjTranspose_map_intCast, conjTranspose_map_intCast]

/-- The imaginary part of `τ`, seen as a complex matrix. -/
private noncomputable def imC (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (τ.map Complex.im).map (Complex.ofReal : ℝ → ℂ)

/-- For symmetric `τ`, `τ - τᴴ = 2 i Im τ`. -/
private lemma sub_conjTranspose {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * Complex.I) • imC τ := by
  ext i j
  rw [Matrix.sub_apply, conjTranspose_apply, hτ.apply i j, Matrix.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp [imC]
  ring

/-- The Hermitian form of `Im τ` at `v = a + i b` has real part `aᵀ (Im τ) a + bᵀ (Im τ) b`. -/
private lemma re_star_dotProduct_imC (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ imC τ *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, imC, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The Hermitian form of a positive-definite `Im τ` is positive on nonzero complex vectors. -/
private lemma re_star_dotProduct_imC_pos {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) {v : Fin g → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ imC τ *ᵥ v).re := by
  rw [re_star_dotProduct_imC]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := fun x => by
    simpa using hτ.posSemidef.dotProduct_mulVec_nonneg x
  have pos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ τ.map Complex.im *ᵥ x := fun x hx => by
    simpa using hτ.dotProduct_mulVec_pos hx
  by_cases hre : (fun i => (v i).re) = 0
  · have him : (fun i => (v i).im) ≠ 0 := fun him =>
      hv (funext fun i => Complex.ext (congrFun hre i) (congrFun him i))
    exact add_pos_of_nonneg_of_pos (nonneg _) (pos _ him)
  · exact add_pos_of_pos_of_nonneg (pos _ hre) (nonneg _)

/-- `Mᴴ N - Nᴴ M = 2 i Im τ` for `N = A τ + B` and `M = C τ + D`. -/
private lemma hermitian_relation {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (autFactor γ τ)ᴴ * (blockA γ * τ + blockB γ) -
      (blockA γ * τ + blockB γ)ᴴ * autFactor γ τ = (2 * Complex.I) • imC τ := by
  rw [conjTranspose_autFactor, conjTranspose_numerator, twisted_relation hγ,
    sub_conjTranspose hτ]

/-- `C τ + D` is invertible. -/
theorem isUnit_det_autFactor {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    IsUnit (autFactor γ τ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  -- The Hermitian form of `Mᴴ N - Nᴴ M` vanishes at a kernel vector `v` of `M`.
  have hzero : star v ⬝ᵥ ((2 * Complex.I) • imC τ) *ᵥ v = 0 := by
    rw [← hermitian_relation hγ hτ.1, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
      ← mulVec_mulVec, hMv, mulVec_zero, dotProduct_zero, sub_zero, dotProduct_mulVec,
      ← star_mulVec, hMv, star_zero, zero_dotProduct]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hzero
  have hform := (mul_eq_zero.mp hzero).resolve_left (by simp)
  have hpos := re_star_dotProduct_imC_pos hτ.2 hv
  rw [hform] at hpos
  exact lt_irrefl _ hpos

/-- `γ · τ` is symmetric. -/
private lemma isSymm_siegelAct {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    (siegelAct γ τ).IsSymm := by
  have hdet := isUnit_det_autFactor hγ hτ
  have hdetT : IsUnit ((autFactor γ τ)ᵀ).det := by rwa [det_transpose]
  -- `Mᵀ N = Nᵀ M`.
  have hMN : (autFactor γ τ)ᵀ * (blockA γ * τ + blockB γ) =
      (blockA γ * τ + blockB γ)ᵀ * autFactor γ τ := by
    have key := twisted_relation hγ τ τ
    rw [sub_self, sub_eq_zero] at key
    rw [transpose_add, transpose_mul, hτ.1.eq, ← key, autFactor, transpose_add, transpose_mul,
      hτ.1.eq]
  rw [IsSymm, siegelAct, transpose_mul, transpose_nonsing_inv]
  calc ((autFactor γ τ)ᵀ)⁻¹ * (blockA γ * τ + blockB γ)ᵀ
      = ((autFactor γ τ)ᵀ)⁻¹ * ((blockA γ * τ + blockB γ)ᵀ * autFactor γ τ) *
          (autFactor γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (blockA γ * τ + blockB γ) * (autFactor γ τ)⁻¹ := by
        rw [← hMN, nonsing_inv_mul_cancel_left _ _ hdetT]

/-- `Im (γ · τ) = M⁻ᴴ (Im τ) M⁻¹` for `M = C τ + D`. -/
private lemma imC_siegelAct {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    imC (siegelAct γ τ) = ((autFactor γ τ)⁻¹)ᴴ * imC τ * (autFactor γ τ)⁻¹ := by
  have hdet := isUnit_det_autFactor hγ hτ
  have hleft : ((autFactor γ τ)⁻¹)ᴴ * (autFactor γ τ)ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
  have hscaled : (2 * Complex.I) • imC (siegelAct γ τ) =
      (2 * Complex.I) • (((autFactor γ τ)⁻¹)ᴴ * imC τ * (autFactor γ τ)⁻¹) := by
    rw [← sub_conjTranspose (isSymm_siegelAct hγ hτ), ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← hermitian_relation hγ hτ.1, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hleft,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (autFactor γ τ),
      mul_nonsing_inv _ hdet, Matrix.mul_one, ← conjTranspose_mul, siegelAct]
  exact smul_right_injective _ (by simp : (2 * Complex.I) ≠ 0) hscaled

/-- `γ · τ` lies in the Siegel upper half-space. -/
theorem isSiegel_siegelAct {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    IsSiegel (siegelAct γ τ) := by
  have hsymm := isSymm_siegelAct hγ hτ
  have hdet := isUnit_det_autFactor hγ hτ
  refine ⟨hsymm, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp [hsymm.apply i j]
  -- For real `x ≠ 0` put `v = x` (complex) and `w = M⁻¹ v ≠ 0`.
  set v : Fin g → ℂ := fun i => (x i : ℂ) with hvdef
  have hv : v ≠ 0 := fun h => hx (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))
  have hw : (autFactor γ τ)⁻¹ *ᵥ v ≠ 0 := fun h => hv (by
    rw [← one_mulVec v, ← mul_nonsing_inv _ hdet, ← mulVec_mulVec, h, mulVec_zero])
  have hpos := re_star_dotProduct_imC_pos hτ.2 hw
  -- The form of `Im τ` at `w` is the form of `Im (γ · τ)` at `v`.
  have hform : star ((autFactor γ τ)⁻¹ *ᵥ v) ⬝ᵥ imC τ *ᵥ ((autFactor γ τ)⁻¹ *ᵥ v) =
      star v ⬝ᵥ imC (siegelAct γ τ) *ᵥ v := by
    rw [imC_siegelAct hγ hτ, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hform, re_star_dotProduct_imC] at hpos
  simpa [hvdef, dotProduct, mulVec] using hpos

end EffectiveUniformMM
