/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.Theta
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The affine action of `Sp_{2g}(ℤ)` on half-integer characteristics

A half-integer characteristic `(p/2, q/2)` is recorded as `x = (p, q) ∈ 𝔽₂^{2g}`. Its parity is
`p · q`. The matrix `γ = (A, B; C, D)` acts by
`γ · (p, q) = (D p + C q + diag(C Dᵀ), B p + A q + diag(A Bᵀ))` modulo `2`. This affine map
preserves the parity, and its linear part is bijective.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g : ℕ}

/-- The parity `p · q ∈ 𝔽₂` of the characteristic `(p/2, q/2)`. -/
def charParity (x : Fin g ⊕ Fin g → ZMod 2) : ZMod 2 :=
  ∑ i, x (Sum.inl i) * x (Sum.inr i)

/-- The linear part `(p, q) ↦ (D p + C q, B p + A q)` of the action on characteristics. -/
def charLinear (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (Fin g ⊕ Fin g → ZMod 2) →ₗ[ZMod 2] (Fin g ⊕ Fin g → ZMod 2) :=
  Matrix.mulVecLin ((fromBlocks γ.toBlocks₂₂ γ.toBlocks₂₁ γ.toBlocks₁₂ γ.toBlocks₁₁).map
    (Int.cast : ℤ → ZMod 2))

/-- The translation part `(diag(C Dᵀ), diag(A Bᵀ))` of the action on characteristics. -/
def charShift (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ZMod 2 :=
  Sum.elim (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ZMod 2))
    (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ZMod 2))

/-- The affine action of `γ` on half-integer characteristics. -/
def charAct (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (x : Fin g ⊕ Fin g → ZMod 2) :
    Fin g ⊕ Fin g → ZMod 2 :=
  charLinear γ x + charShift γ

/-! ### Linear algebra over `𝔽₂` -/

private theorem neg_eq_self_matrix {m n : Type*} (M : Matrix m n (ZMod 2)) : -M = M := by
  ext i j
  exact ZMod.neg_eq_self_mod_two _

private theorem add_self_matrix {m n : Type*} (M : Matrix m n (ZMod 2)) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- Over `𝔽₂` the off-diagonal terms of a symmetric double sum cancel in pairs. -/
private theorem sum_sum_of_symm (F : Fin g → Fin g → ZMod 2) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i := by
  have hoff : ∑ z ∈ (Finset.univ : Finset (Fin g)).offDiag, F z.1 z.2 = 0 := by
    refine Finset.sum_involution (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · intro z _
      rw [Prod.fst_swap, Prod.snd_swap, hF z.2 z.1]
      exact CharTwo.add_self_eq_zero _
    · intro z hz _ hswap
      exact (Finset.mem_offDiag.mp hz).2.2 (congrArg Prod.fst hswap).symm
    · intro z hz
      simpa [eq_comm] using hz
    · intro z _
      exact z.swap_swap
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), hoff, add_zero, Finset.sum_diag]

/-- For symmetric `S = a bᵀ` over `𝔽₂`, `y · diag(S) = yᵀ S y = (aᵀ y) · (bᵀ y)`. -/
private theorem dotProduct_diag {a b : Matrix (Fin g) (Fin g) (ZMod 2)}
    (hab : b * aᵀ = a * bᵀ) (y : Fin g → ZMod 2) :
    y ⬝ᵥ (a * bᵀ).diag = (aᵀ *ᵥ y) ⬝ᵥ (bᵀ *ᵥ y) := by
  have hsymm (i j : Fin g) : (a * bᵀ) i j = (a * bᵀ) j i := by
    rw [← transpose_apply (a * bᵀ) i j, transpose_mul, transpose_transpose, hab]
  have hsq (t : ZMod 2) : t * t = t := by revert t; decide
  have hquad : (aᵀ *ᵥ y) ⬝ᵥ (bᵀ *ᵥ y) = ∑ i, ∑ j, y i * ((a * bᵀ) i j * y j) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hquad, sum_sum_of_symm _ fun i j => by rw [hsymm i j]; ring]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_left_comm, hsq, mul_comm]

/-- The constant term: `diag(c dᵀ) · diag(a bᵀ) = tr(c dᵀ a bᵀ) = tr(N + N²) = 0`, `N = bᵀ c`. -/
private theorem diag_dotProduct_diag {a b c d : Matrix (Fin g) (Fin g) (ZMod 2)}
    (hab : b * aᵀ = a * bᵀ) (hcd : d * cᵀ = c * dᵀ) (hone : dᵀ * a = 1 + bᵀ * c) :
    (c * dᵀ).diag ⬝ᵥ (a * bᵀ).diag = 0 := by
  have hsymm₁ (i j : Fin g) : (a * bᵀ) i j = (a * bᵀ) j i := by
    rw [← transpose_apply (a * bᵀ) i j, transpose_mul, transpose_transpose, hab]
  have hsymm₂ (i j : Fin g) : (c * dᵀ) i j = (c * dᵀ) j i := by
    rw [← transpose_apply (c * dᵀ) i j, transpose_mul, transpose_transpose, hcd]
  have hsq (t : ZMod 2) : t * t = t := by revert t; decide
  -- the sum over the diagonal is a trace
  have htrace : (c * dᵀ).diag ⬝ᵥ (a * bᵀ).diag = trace (c * dᵀ * (a * bᵀ)) := by
    simp only [trace, diag_apply, dotProduct, mul_apply (M := c * dᵀ)]
    rw [sum_sum_of_symm _ fun i j => by rw [hsymm₁ j i, hsymm₂ i j]]
  -- `tr(N²) = tr N`
  have hfrob (N : Matrix (Fin g) (Fin g) (ZMod 2)) : trace (N * N) = trace N := by
    simp only [trace, diag_apply, mul_apply]
    rw [sum_sum_of_symm _ fun i j => mul_comm _ _]
    exact Finset.sum_congr rfl fun i _ => hsq _
  rw [htrace, show c * dᵀ * (a * bᵀ) = c * (dᵀ * a) * bᵀ by simp only [Matrix.mul_assoc],
    trace_mul_comm, ← Matrix.mul_assoc, hone, Matrix.mul_add, Matrix.mul_one, trace_add, hfrob]
  exact CharTwo.add_self_eq_zero _

/-! ### The block relations modulo `2` -/

/-- The relations from `γ J γᵀ = J`, modulo `2`. -/
private theorem row_relations {a b c d : Matrix (Fin g) (Fin g) (ZMod 2)}
    (h : fromBlocks a b c d ∈ symplecticGroup (Fin g) (ZMod 2)) :
    b * aᵀ = a * bᵀ ∧ d * cᵀ = c * dᵀ ∧ a * dᵀ + b * cᵀ = 1 := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, neg_eq_self_matrix] at h
  obtain ⟨h₁, h₂, -, h₄⟩ := h
  refine ⟨?_, ?_, by rw [add_comm, h₂]⟩
  · rw [eq_neg_of_add_eq_zero_left h₁, neg_eq_self_matrix]
  · rw [eq_neg_of_add_eq_zero_left h₄, neg_eq_self_matrix]

/-- The relations from `γᵀ J γ = J`, modulo `2`. -/
private theorem col_relations {a b c d : Matrix (Fin g) (Fin g) (ZMod 2)}
    (h : fromBlocks a b c d ∈ symplecticGroup (Fin g) (ZMod 2)) :
    cᵀ * a + aᵀ * c = 0 ∧ dᵀ * b + bᵀ * d = 0 ∧ cᵀ * b + aᵀ * d = 1 ∧ dᵀ * a + bᵀ * c = 1 := by
  rw [SymplecticGroup.mem_iff', J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, neg_eq_self_matrix] at h
  exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

/-- `(aᵀ, cᵀ; bᵀ, dᵀ)` is a left inverse of `(d, c; b, a)`. -/
private theorem left_inverse {a b c d : Matrix (Fin g) (Fin g) (ZMod 2)}
    (h : fromBlocks a b c d ∈ symplecticGroup (Fin g) (ZMod 2)) :
    fromBlocks aᵀ cᵀ bᵀ dᵀ * fromBlocks d c b a = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := col_relations h
  rw [fromBlocks_multiply, add_comm (aᵀ * d), h₃, add_comm (aᵀ * c), h₁, add_comm (bᵀ * d), h₂,
    add_comm (bᵀ * c), h₄, fromBlocks_one]

/-- The parity identity for the blocks `a, b, c, d` over `𝔽₂`. -/
private theorem dotProduct_affine {a b c d : Matrix (Fin g) (Fin g) (ZMod 2)}
    (h : fromBlocks a b c d ∈ symplecticGroup (Fin g) (ZMod 2)) (p q : Fin g → ZMod 2) :
    (d *ᵥ p + c *ᵥ q + (c * dᵀ).diag) ⬝ᵥ (b *ᵥ p + a *ᵥ q + (a * bᵀ).diag) = p ⬝ᵥ q := by
  obtain ⟨hab, hcd, hrow⟩ := row_relations h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := col_relations h
  -- recover `p, q` from `y = d p + c q` and `z = b p + a q`
  have hp : p = aᵀ *ᵥ (d *ᵥ p + c *ᵥ q) + cᵀ *ᵥ (b *ᵥ p + a *ᵥ q) := by
    simp only [mulVec_add, mulVec_mulVec]
    rw [add_add_add_comm, ← add_mulVec, ← add_mulVec, add_comm (aᵀ * d), h₃,
      add_comm (aᵀ * c), h₁, one_mulVec, zero_mulVec, add_zero]
  have hq : q = bᵀ *ᵥ (d *ᵥ p + c *ᵥ q) + dᵀ *ᵥ (b *ᵥ p + a *ᵥ q) := by
    simp only [mulVec_add, mulVec_mulVec]
    rw [add_add_add_comm, ← add_mulVec, ← add_mulVec, add_comm (bᵀ * d), h₂,
      add_comm (bᵀ * c), h₄, one_mulVec, zero_mulVec, zero_add]
  have hconst := diag_dotProduct_diag hab hcd
    (by rw [← h₄, add_assoc, add_self_matrix, add_zero])
  generalize d *ᵥ p + c *ᵥ q = y at *
  generalize b *ᵥ p + a *ᵥ q = z at *
  -- the cross terms of `p · q` add up to `y · z`
  have hcross : (aᵀ *ᵥ y) ⬝ᵥ (dᵀ *ᵥ z) + (cᵀ *ᵥ z) ⬝ᵥ (bᵀ *ᵥ y) = y ⬝ᵥ z := by
    rw [dotProduct_comm (cᵀ *ᵥ z), mulVec_transpose a, mulVec_transpose b, ← dotProduct_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec, hrow,
      one_mulVec]
  have hy := dotProduct_diag hab y
  have hz := dotProduct_diag hcd z
  rw [hp, hq]
  simp only [add_dotProduct, dotProduct_add]
  rw [hconst, hy, dotProduct_comm (c * dᵀ).diag z, hz, ← hcross]
  ring

/-- The reduction of `γ` modulo `2` is symplectic. -/
private theorem fromBlocks_map_mem {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    fromBlocks (γ.toBlocks₁₁.map (Int.cast : ℤ → ZMod 2)) (γ.toBlocks₁₂.map Int.cast)
      (γ.toBlocks₂₁.map Int.cast) (γ.toBlocks₂₂.map Int.cast) ∈
        symplecticGroup (Fin g) (ZMod 2) := by
  rw [← fromBlocks_map, fromBlocks_toBlocks]
  exact SymplecticGroup.map_mem hγ (Int.castRingHom (ZMod 2))

private theorem map_mul_transpose (M N : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) :
    (((M * Nᵀ) i i : ℤ) : ZMod 2) =
      (M.map (Int.cast : ℤ → ZMod 2) * (N.map (Int.cast : ℤ → ZMod 2))ᵀ).diag i := by
  simp [mul_apply]

/-! ### The two theorems -/

/-- The action preserves the parity of characteristics. -/
theorem charParity_charAct {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (x : Fin g ⊕ Fin g → ZMod 2) :
    charParity (charAct γ x) = charParity x := by
  have h := dotProduct_affine (fromBlocks_map_mem hγ) (x ∘ Sum.inl) (x ∘ Sum.inr)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp only [charAct, charLinear, charShift, mulVecLin_apply, fromBlocks_map, fromBlocks_mulVec,
    Pi.add_apply, Sum.elim_inl, Sum.elim_inr, map_mul_transpose]

/-- The linear part is bijective. -/
theorem charLinear_bijective {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : Function.Bijective (charLinear γ) := by
  -- the reduction of `(D, C; B, A)` has a left inverse
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2),
      N * (fromBlocks γ.toBlocks₂₂ γ.toBlocks₂₁ γ.toBlocks₁₂ γ.toBlocks₁₁).map
        (Int.cast : ℤ → ZMod 2) = 1 :=
    ⟨_, by rw [fromBlocks_map]; exact left_inverse (fromBlocks_map_mem hγ)⟩
  have hinj : Function.Injective (charLinear γ) := by
    refine Function.LeftInverse.injective (g := (N *ᵥ ·)) fun x => ?_
    change N *ᵥ (_ *ᵥ x) = x
    rw [mulVec_mulVec, hN, one_mulVec]
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- The theta-null `θ[p/2; q/2](0, τ)` of the characteristic `x = (p, q)`, with representatives
`0, 1`. -/
noncomputable def thetaNull (x : Fin g ⊕ Fin g → ZMod 2) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  theta (fun i => ((x (Sum.inl i)).val : ℝ) / 2) (fun i => ((x (Sum.inr i)).val : ℝ) / 2) 0 τ

end EffectiveUniformMM
