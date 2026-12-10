/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.CharAction
public import EffectiveUniformMM.Theta.SiegelAction
public import EffectiveUniformMM.Theta.Uniqueness

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NoncommRing

/-!
# The theta transformation formula for `Sp_{2g}(ℤ)`, up to a nonzero constant

For `γ = (A, B; C, D) ∈ Sp_{2g}(ℤ)`, `τ ∈ ℍ_g` and real characteristics `a, b`, put
`a' = D a - C b + ½ diag(C Dᵀ)` and `b' = -B a + A b + ½ diag(A Bᵀ)`. Then there is a constant
`c ≠ 0` with `θ[a'; b']((Cτ+D)^{-T} z, γτ) = c exp(πi zᵀ (Cτ+D)⁻¹ C z) θ[a; b](z, τ)` for all `z`.

The constant is not determined here. Proof: the left side times `exp(-πi zᵀ (Cτ+D)⁻¹ C z)` has the
quasi-periodicity of `θ[a; b](·, τ)`, so `exists_eq_const_mul_theta` applies. No generators of the
symplectic group and no Poisson summation are used.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

variable {g : ℕ}

/-- The upper characteristic `a' = D a - C b + ½ diag(C Dᵀ)`. -/
noncomputable def actUpper (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (a b : Fin g → ℝ) :
    Fin g → ℝ :=
  γ.toBlocks₂₂.map (Int.cast : ℤ → ℝ) *ᵥ a - γ.toBlocks₂₁.map (Int.cast : ℤ → ℝ) *ᵥ b +
    fun i => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℝ) / 2

/-- The lower characteristic `b' = -B a + A b + ½ diag(A Bᵀ)`. -/
noncomputable def actLower (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (a b : Fin g → ℝ) :
    Fin g → ℝ :=
  -(γ.toBlocks₁₂.map (Int.cast : ℤ → ℝ) *ᵥ a) + γ.toBlocks₁₁.map (Int.cast : ℤ → ℝ) *ᵥ b +
    fun i => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℝ) / 2

/-! ### Integral identities: the block relations and the parity of the quadratic exponent -/

/-- The row relations of `γ ∈ Sp_{2g}(ℤ)`: `A Bᵀ` and `C Dᵀ` are symmetric and `A Dᵀ - B Cᵀ = 1`. -/
private theorem row_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1 := by
  have h := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa only [transpose_transpose] using h

/-- The column relations of `γ ∈ Sp_{2g}(ℤ)`: `Aᵀ C` and `Bᵀ D` are symmetric and
`Aᵀ D - Cᵀ B = 1`. -/
private theorem column_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1 := by
  rwa [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ

/-- For a symmetric integral matrix `P`, `uᵀ P u ≡ ∑ P_ii u_i` modulo `2`. -/
private theorem two_dvd_quadratic_sub_diag {P : Matrix (Fin g) (Fin g) ℤ} (hP : Pᵀ = P)
    (u : Fin g → ℤ) : (2 : ℤ) ∣ u ⬝ᵥ P *ᵥ u - ∑ i, P i i * u i := by
  have hsq (x : ZMod 2) : x * x = x := by
    revert x
    decide
  -- The off-diagonal terms cancel in pairs modulo `2`.
  have hoff : ∑ x ∈ (Finset.univ : Finset (Fin g)).offDiag,
      ((u x.1 * (P x.1 x.2 * u x.2) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x hx _ => ?_)
      (fun x hx => ?_) fun x _ => Prod.swap_swap x
    · have hs : P x.2 x.1 = P x.1 x.2 := congrFun (congrFun hP x.1) x.2
      rw [Prod.fst_swap, Prod.snd_swap, hs, show u x.2 * (P x.1 x.2 * u x.1) =
        u x.1 * (P x.1 x.2 * u x.2) by ring]
      exact CharTwo.add_self_eq_zero _
    · intro h
      exact (Finset.mem_offDiag.mp hx).2.2 (congrArg Prod.snd h)
    · simpa [eq_comm] using hx
  have hsum : u ⬝ᵥ P *ᵥ u = ∑ i, u i * (P i i * u i) +
      ∑ x ∈ (Finset.univ : Finset (Fin g)).offDiag, u x.1 * (P x.1 x.2 * u x.2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
  rw [hsum, Int.cast_sub, Int.cast_add, Int.cast_sum _ fun x : Fin g × Fin g => _, hoff, add_zero,
    sub_eq_zero]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    linear_combination (P i i : ZMod 2) * hsq (u i : ZMod 2)

/-- **The parity computation.** With `m = Bᵀ v + Dᵀ u` and `n = Aᵀ v + Cᵀ u` the integer
`diag(C Dᵀ)·u - diag(A Bᵀ)·v - (m·n - u·v)` is even. -/
private theorem two_dvd_exponent {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {u v m n : Fin g → ℤ}
    (hm : m = γ.toBlocks₁₂ᵀ *ᵥ v + γ.toBlocks₂₂ᵀ *ᵥ u)
    (hn : n = γ.toBlocks₁₁ᵀ *ᵥ v + γ.toBlocks₂₁ᵀ *ᵥ u) :
    (2 : ℤ) ∣ ∑ i, (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i * u i -
      ∑ i, (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i * v i - (m ⬝ᵥ n - u ⬝ᵥ v) := by
  obtain ⟨hAB, hCD, hAD⟩ := row_relations hγ
  obtain ⟨k, hk⟩ := two_dvd_quadratic_sub_diag (P := γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ)
    (by rw [transpose_mul, transpose_transpose, hCD]) u
  obtain ⟨l, hl⟩ := two_dvd_quadratic_sub_diag (P := γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ)
    (by rw [transpose_mul, transpose_transpose, hAB]) v
  -- Move every transposed block to the other side of the dot product.
  have hmove (X Y : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
      (Xᵀ *ᵥ x) ⬝ᵥ (Yᵀ *ᵥ y) = x ⬝ᵥ (X * Yᵀ) *ᵥ y := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  have hcross : (γ.toBlocks₂₂ᵀ *ᵥ u) ⬝ᵥ (γ.toBlocks₁₁ᵀ *ᵥ v) =
      u ⬝ᵥ v + v ⬝ᵥ (γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ) *ᵥ u := by
    rw [dotProduct_comm, hmove, sub_eq_iff_eq_add.mp hAD, add_mulVec, dotProduct_add, one_mulVec,
      dotProduct_comm v u]
  have hmn : m ⬝ᵥ n = v ⬝ᵥ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) *ᵥ v +
      2 * (v ⬝ᵥ (γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ) *ᵥ u) + u ⬝ᵥ v +
      u ⬝ᵥ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) *ᵥ u := by
    rw [hm, hn, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hmove, hmove, hmove, ← hAB,
      ← hCD]
    ring
  refine ⟨-k + l - v ⬝ᵥ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) *ᵥ v -
    v ⬝ᵥ (γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ) *ᵥ u, ?_⟩
  rw [hmn]
  linear_combination -hk + hl

/-! ### Complex matrix identities for the automorphy factor -/

/-- The four identities for `M = C τ + D`, `τ' = γ · τ`, `P = M⁻ᵀ` and `S = M⁻¹ C`: `S` is
symmetric, `S Mᵀ = Cᵀ`, `P = A - τ' C` and `Mᵀ τ' = τ Aᵀ + Bᵀ`. -/
private theorem autFactor_identities {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    ((autFactor γ τ)⁻¹ * blockC γ)ᵀ = (autFactor γ τ)⁻¹ * blockC γ ∧
      (autFactor γ τ)⁻¹ * blockC γ * (autFactor γ τ)ᵀ = (blockC γ)ᵀ ∧
      ((autFactor γ τ)⁻¹)ᵀ = blockA γ - siegelAct γ τ * blockC γ ∧
      (autFactor γ τ)ᵀ * siegelAct γ τ = τ * (blockA γ)ᵀ + (blockB γ)ᵀ := by
  obtain ⟨-, hCD, hAD⟩ := symplectic_block_relations hγ
  have hdet := isUnit_det_autFactor hγ hτ
  have hMT : (autFactor γ τ)ᵀ = τ * (blockC γ)ᵀ + (blockD γ)ᵀ := by
    rw [autFactor, transpose_add, transpose_mul, hτ.1.eq]
  -- `C Mᵀ = M Cᵀ`, so `S Mᵀ = Cᵀ`.
  have hCM : blockC γ * (autFactor γ τ)ᵀ = autFactor γ τ * (blockC γ)ᵀ := by
    rw [hMT, autFactor, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have hSM : (autFactor γ τ)⁻¹ * blockC γ * (autFactor γ τ)ᵀ = (blockC γ)ᵀ := by
    rw [Matrix.mul_assoc, hCM, nonsing_inv_mul_cancel_left _ _ hdet]
  have hNM : siegelAct γ τ * autFactor γ τ = blockA γ * τ + blockB γ :=
    nonsing_inv_mul_cancel_right _ _ hdet
  have hdetT : IsUnit (autFactor γ τ)ᵀ.det := by rwa [det_transpose]
  refine ⟨?_, hSM, ?_, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, ← hSM, mul_nonsing_inv_cancel_right _ _ hdetT]
  · rw [transpose_nonsing_inv]
    refine inv_eq_left_inv ?_
    rw [Matrix.sub_mul, Matrix.mul_assoc, hCM, ← Matrix.mul_assoc, hNM, hMT, ← hAD]
    noncomm_ring
  · rw [← (isSiegel_siegelAct hγ hτ).1.eq, ← transpose_mul, hNM, transpose_add, transpose_mul,
      hτ.1.eq]

/-! ### The transported theta function -/

/-- Translation by `m + τ n` in one formula. -/
private theorem theta_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (a b : Fin g → ℝ)
    (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    theta a b (z + ((fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ))) τ =
      cexp (π * I * (2 * ((fun i => (a i : ℂ)) ⬝ᵥ fun i => (m i : ℂ)) -
        (fun i => (n i : ℂ)) ⬝ᵥ (τ *ᵥ fun i => (n i : ℂ)) -
          2 * ((fun i => (n i : ℂ)) ⬝ᵥ z + (fun i => (n i : ℂ)) ⬝ᵥ fun i => (b i : ℂ)))) *
        theta a b z τ := by
  have hm : theta a b (z + fun i => (m i : ℂ)) τ =
      cexp (2 * π * I * ∑ i, (a i : ℂ) * (m i : ℂ)) * theta a b z τ := by
    rw [theta_eq_theta_zero_add, theta_eq_theta_zero_add _ _ z, ← theta_add_int_arg]
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  rw [← add_assoc, theta_add_mulVec hτ, hm, ← mul_assoc, ← Complex.exp_add]
  congr 1
  -- The exponents differ by `2 π i` times the integer `-n·m`.
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hn : ((fun i => (n i : ℂ)) ⬝ᵥ fun i => (z + fun i => (m i : ℂ)) i + (b i : ℂ)) =
      (fun i => (n i : ℂ)) ⬝ᵥ z + ∑ i, (n i : ℂ) * (m i : ℂ) +
        (fun i => (n i : ℂ)) ⬝ᵥ fun i => (b i : ℂ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨-∑ i, n i * m i, ?_⟩
  rw [hn]
  simp only [dotProduct]
  push_cast
  ring

/-- The function `φ(z) = exp(-πi zᵀ S z) θ[a'; b'](M⁻ᵀ z, γτ)` with `M = C τ + D`, `S = M⁻¹ C`. -/
private noncomputable def transported (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (a b : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  cexp (-(π * I * (z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ z))) *
    theta (actUpper γ a b) (actLower γ a b) (((autFactor γ τ)⁻¹)ᵀ *ᵥ z) (siegelAct γ τ)

/-- The cast of an integral matrix-vector product. -/
private theorem cast_mulVec (X : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℤ) :
    (fun i => ((X *ᵥ x) i : ℂ)) = X.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (x i : ℂ) :=
  funext fun i => RingHom.map_mulVec (Int.castRingHom ℂ) X x i

/-- The characteristics `a', b'` paired with integer vectors: with `m = Bᵀ v + Dᵀ u` and
`n = Aᵀ v + Cᵀ u`, `a'·u - v·b' = a·m - n·b + ½ (diag(C Dᵀ)·u - diag(A Bᵀ)·v)`. -/
private theorem act_dotProduct (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (a b : Fin g → ℝ)
    (u v : Fin g → ℂ) :
    ((fun i => (actUpper γ a b i : ℂ)) ⬝ᵥ u) - (v ⬝ᵥ fun i => (actLower γ a b i : ℂ)) =
      ((fun i => (a i : ℂ)) ⬝ᵥ ((blockB γ)ᵀ *ᵥ v + (blockD γ)ᵀ *ᵥ u)) -
        (((blockA γ)ᵀ *ᵥ v + (blockC γ)ᵀ *ᵥ u) ⬝ᵥ fun i => (b i : ℂ)) +
          ((∑ i, ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℂ) * u i) -
            ∑ i, ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℂ) * v i) / 2 := by
  have hreal (X : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℝ) (i : Fin g) :
      (((X.map (Int.cast : ℤ → ℝ) *ᵥ x) i : ℝ) : ℂ) =
        (X.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (x j : ℂ)) i := by
    simp [mulVec, dotProduct]
  have hupper : (fun i => (actUpper γ a b i : ℂ)) = blockD γ *ᵥ (fun i => (a i : ℂ)) -
      blockC γ *ᵥ (fun i => (b i : ℂ)) +
        fun i => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℂ) / 2 := by
    funext i
    simp only [actUpper, Pi.add_apply, Pi.sub_apply, ofReal_add, ofReal_sub, hreal, blockC, blockD]
    push_cast
    rfl
  have hlower : (fun i => (actLower γ a b i : ℂ)) = -(blockB γ *ᵥ (fun i => (a i : ℂ))) +
      blockA γ *ᵥ (fun i => (b i : ℂ)) +
        fun i => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℂ) / 2 := by
    funext i
    simp only [actLower, Pi.add_apply, Pi.neg_apply, ofReal_add, ofReal_neg, hreal, blockA, blockB]
    push_cast
    rfl
  have hT (X : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ) :
      x ⬝ᵥ Xᵀ *ᵥ y = (X *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hT' (X : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ) :
      (Xᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ X *ᵥ x := by
    rw [dotProduct_comm, hT, dotProduct_comm]
  have hhalf (d x : Fin g → ℂ) : (fun i => d i / 2) ⬝ᵥ x = (∑ i, d i * x i) / 2 := by
    rw [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hupper, hlower]
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_neg, hT, hT', hhalf,
    dotProduct_comm v fun i => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℂ) / 2,
    dotProduct_comm v (blockB γ *ᵥ _), dotProduct_comm (blockC γ *ᵥ fun i => (b i : ℂ)) u]
  ring

/-- **Quasi-periodicity of the transported function.** For `u, v ∈ ℤ^g` put `m = Bᵀ v + Dᵀ u` and
`n = Aᵀ v + Cᵀ u`. Then `φ(z + m + τ n) = exp(πi (2 a·m - nᵀ τ n - 2 n·(z + b))) φ(z)`. -/
private theorem transported_add_lattice {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) (z : Fin g → ℂ) {u v m n : Fin g → ℤ}
    (hm : m = γ.toBlocks₁₂ᵀ *ᵥ v + γ.toBlocks₂₂ᵀ *ᵥ u)
    (hn : n = γ.toBlocks₁₁ᵀ *ᵥ v + γ.toBlocks₂₁ᵀ *ᵥ u) :
    transported γ a b τ (z + ((fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ))) =
      cexp (π * I * (2 * ((fun i => (a i : ℂ)) ⬝ᵥ fun i => (m i : ℂ)) -
        (fun i => (n i : ℂ)) ⬝ᵥ (τ *ᵥ fun i => (n i : ℂ)) -
          2 * ((fun i => (n i : ℂ)) ⬝ᵥ z + (fun i => (n i : ℂ)) ⬝ᵥ fun i => (b i : ℂ)))) *
        transported γ a b τ z := by
  obtain ⟨k, hk⟩ := two_dvd_exponent hγ hm hn
  obtain ⟨hSsymm, hSM, hP, hMT⟩ := autFactor_identities hγ hτ
  have hτ' := (isSiegel_siegelAct hγ hτ).1
  have hdetT : IsUnit (autFactor γ τ)ᵀ.det := by
    rw [det_transpose]
    exact isUnit_det_autFactor hγ hτ
  have hPM : ((autFactor γ τ)⁻¹)ᵀ * (autFactor γ τ)ᵀ = 1 := by
    rw [transpose_nonsing_inv, nonsing_inv_mul _ hdetT]
  -- Pass to complex vectors.
  have hmC : (fun i => (m i : ℂ)) =
      (blockB γ)ᵀ *ᵥ (fun i => (v i : ℂ)) + (blockD γ)ᵀ *ᵥ fun i => (u i : ℂ) := by
    rw [blockB, blockD, ← transpose_map, ← transpose_map, ← cast_mulVec, ← cast_mulVec, hm]
    funext i
    simp only [Pi.add_apply, Int.cast_add]
  have hnC : (fun i => (n i : ℂ)) =
      (blockA γ)ᵀ *ᵥ (fun i => (v i : ℂ)) + (blockC γ)ᵀ *ᵥ fun i => (u i : ℂ) := by
    rw [blockA, blockC, ← transpose_map, ← transpose_map, ← cast_mulVec, ← cast_mulVec, hn]
    funext i
    simp only [Pi.add_apply, Int.cast_add]
  have hkC : (∑ i, ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℂ) * (u i : ℂ)) -
      (∑ i, ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℂ) * (v i : ℂ)) -
        (((fun i => (m i : ℂ)) ⬝ᵥ fun i => (n i : ℂ)) -
          (fun i => (u i : ℂ)) ⬝ᵥ fun i => (v i : ℂ)) = 2 * (k : ℂ) := by
    simp only [dotProduct] at hk ⊢
    exact_mod_cast hk
  have hchar := act_dotProduct γ a b (fun i => (u i : ℂ)) fun i => (v i : ℂ)
  rw [← hmC, ← hnC] at hchar
  have hshift := theta_add_lattice hτ' (actUpper γ a b) (actLower γ a b)
    (((autFactor γ τ)⁻¹)ᵀ *ᵥ z) u v
  generalize (fun i => (m i : ℂ)) = mC at *
  generalize (fun i => (n i : ℂ)) = nC at *
  generalize (fun i => (u i : ℂ)) = uC at *
  generalize (fun i => (v i : ℂ)) = vC at *
  -- `m + τ n = Mᵀ (u + τ' v)`.
  have hω : mC + τ *ᵥ nC = (autFactor γ τ)ᵀ *ᵥ (uC + siegelAct γ τ *ᵥ vC) := by
    rw [mulVec_add, mulVec_mulVec, hMT, autFactor, transpose_add, transpose_mul, hτ.1.eq, hmC, hnC]
    simp only [add_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have hPω : ((autFactor γ τ)⁻¹)ᵀ *ᵥ (mC + τ *ᵥ nC) = uC + siegelAct γ τ *ᵥ vC := by
    rw [hω, mulVec_mulVec, hPM, one_mulVec]
  have hSω : ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (mC + τ *ᵥ nC) = nC - (autFactor γ τ)⁻¹ *ᵥ vC := by
    have hinv : (autFactor γ τ)⁻¹ = (blockA γ)ᵀ - (blockC γ)ᵀ * siegelAct γ τ := by
      rw [← transpose_transpose (autFactor γ τ)⁻¹, hP, transpose_sub, transpose_mul, hτ'.eq]
    rw [hω, mulVec_mulVec, hSM, hinv, hnC, mulVec_add, sub_mulVec, mulVec_mulVec]
    abel
  -- The quadratic exponent at `z + m + τ n`.
  have hmove (x : Fin g → ℂ) : x ⬝ᵥ (autFactor γ τ)⁻¹ *ᵥ vC =
      vC ⬝ᵥ ((autFactor γ τ)⁻¹)ᵀ *ᵥ x := by
    rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have hcross (x y : Fin g → ℂ) : x ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ y =
      y ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSsymm, dotProduct_comm]
  have hquad : (z + (mC + τ *ᵥ nC)) ⬝ᵥ
      ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (z + (mC + τ *ᵥ nC)) =
      z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ z +
        2 * (nC ⬝ᵥ z - vC ⬝ᵥ ((autFactor γ τ)⁻¹)ᵀ *ᵥ z) +
          (mC ⬝ᵥ nC + nC ⬝ᵥ τ *ᵥ nC - uC ⬝ᵥ vC - vC ⬝ᵥ siegelAct γ τ *ᵥ vC) := by
    have e1 : (z + (mC + τ *ᵥ nC)) ⬝ᵥ
        ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (z + (mC + τ *ᵥ nC)) =
        z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ z +
          2 * (z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (mC + τ *ᵥ nC)) +
            (mC + τ *ᵥ nC) ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (mC + τ *ᵥ nC) := by
      rw [mulVec_add, dotProduct_add, add_dotProduct z (mC + τ *ᵥ nC),
        add_dotProduct z (mC + τ *ᵥ nC), hcross (mC + τ *ᵥ nC) z]
      ring
    have e2 : z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (mC + τ *ᵥ nC) =
        nC ⬝ᵥ z - vC ⬝ᵥ ((autFactor γ τ)⁻¹)ᵀ *ᵥ z := by
      rw [hSω, dotProduct_sub, hmove, dotProduct_comm z nC]
    have e3 : (mC + τ *ᵥ nC) ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ (mC + τ *ᵥ nC) =
        mC ⬝ᵥ nC + nC ⬝ᵥ τ *ᵥ nC - uC ⬝ᵥ vC - vC ⬝ᵥ siegelAct γ τ *ᵥ vC := by
      rw [hSω, dotProduct_sub, hmove, hPω, dotProduct_add, add_dotProduct,
        dotProduct_comm (τ *ᵥ nC) nC, dotProduct_comm vC uC]
      ring
    rw [e1, e2, e3]
  rw [transported, transported, hquad, mulVec_add, hPω, hshift, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  -- The exponents differ by `2 π i k`.
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  linear_combination (2 * π * I) * hchar + (π * I) * hkC

/-- **Theta transformation formula, up to a nonzero constant.** -/
theorem exists_theta_siegelAct {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Fin g → ℂ,
      theta (actUpper γ a b) (actLower γ a b) (((autFactor γ τ)⁻¹)ᵀ *ᵥ z) (siegelAct γ τ) =
        c * cexp (π * I * (z ⬝ᵥ ((autFactor γ τ)⁻¹ * blockC γ) *ᵥ z)) * theta a b z τ := by
  obtain ⟨hAC, hBD, hAD⟩ := column_relations hγ
  have hτ' := isSiegel_siegelAct hγ hτ
  have hdetT : IsUnit (autFactor γ τ)ᵀ.det := by
    rw [det_transpose]
    exact isUnit_det_autFactor hγ hτ
  have hcont : Continuous (transported γ a b τ) := by
    have hP : Continuous fun z : Fin g → ℂ => ((autFactor γ τ)⁻¹)ᵀ *ᵥ z :=
      continuous_pi fun i => by
        simp only [mulVec, dotProduct]
        fun_prop
    refine Continuous.mul ?_
      ((continuous_theta hτ' (actUpper γ a b) (actLower γ a b)).comp hP)
    simp only [mulVec, dotProduct]
    fun_prop
  have hline (z w : Fin g → ℂ) : Differentiable ℂ fun t : ℂ => transported γ a b τ (z + t • w) := by
    refine Differentiable.mul ?_ ?_
    · simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [mulVec_add, mulVec_smul]
      exact differentiable_theta_line hτ' _ _ _ _
  -- Translation by `m ∈ ℤ^g`: take `u = A m`, `v = -C m`.
  have hint (z : Fin g → ℂ) (m : Fin g → ℤ) : transported γ a b τ (z + fun i => (m i : ℂ)) =
      cexp (2 * π * I * ∑ i, (a i : ℂ) * (m i : ℂ)) * transported γ a b τ z := by
    have h := transported_add_lattice hγ hτ a b z (u := γ.toBlocks₁₁ *ᵥ m)
      (v := -(γ.toBlocks₂₁ *ᵥ m)) (m := m) (n := 0) ?_ ?_
    · have h0 : (fun i => (((0 : Fin g → ℤ) i : ℤ) : ℂ)) = 0 := by
        funext i
        simp
      rw [h0, mulVec_zero, add_zero] at h
      rw [h]
      congr 2
      simp only [zero_dotProduct, mul_zero, sub_zero, add_zero]
      simp only [dotProduct]
      ring
    · have hDA := congrArg transpose hAD
      simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at hDA
      rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, neg_add_eq_sub, ← sub_mulVec, hDA, one_mulVec]
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, hAC, neg_add_cancel]
  -- Translation by `τ n`: take `u = -B n`, `v = D n`.
  have hquasi (z : Fin g → ℂ) (n : Fin g → ℤ) :
      transported γ a b τ (z + τ *ᵥ fun i => (n i : ℂ)) =
        cexp (-(π * I * ((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ))) -
          2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ fun i => z i + (b i : ℂ))) *
            transported γ a b τ z := by
    have h := transported_add_lattice hγ hτ a b z (u := -(γ.toBlocks₁₂ *ᵥ n))
      (v := γ.toBlocks₂₂ *ᵥ n) (m := 0) (n := n) ?_ ?_
    · have h0 : (fun i => (((0 : Fin g → ℤ) i : ℤ) : ℂ)) = 0 := by
        funext i
        simp
      rw [h0, zero_add] at h
      rw [h, show (fun i => z i + (b i : ℂ)) = z + fun i => (b i : ℂ) from rfl, dotProduct_add,
        dotProduct_zero]
      congr 2
      ring
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, hBD, add_neg_cancel]
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, ← sub_mulVec, hAD, one_mulVec]
  obtain ⟨c, hc⟩ := exists_eq_const_mul_theta hτ a b hcont hline hint hquasi
  refine ⟨c, ?_, fun z => ?_⟩
  · -- `φ` is not identically zero, because `M⁻ᵀ` is surjective.
    rintro rfl
    obtain ⟨w, hw⟩ := exists_theta_ne_zero hτ' (actUpper γ a b) (actLower γ a b)
    have hPw : ((autFactor γ τ)⁻¹)ᵀ *ᵥ ((autFactor γ τ)ᵀ *ᵥ w) = w := by
      rw [mulVec_mulVec, transpose_nonsing_inv, nonsing_inv_mul _ hdetT, one_mulVec]
    have h := hc ((autFactor γ τ)ᵀ *ᵥ w)
    rw [zero_mul, transported, hPw] at h
    exact mul_ne_zero (Complex.exp_ne_zero _) hw h
  · rw [mul_right_comm, ← hc z, transported, mul_right_comm, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]

/-- Theta-nulls of half-integer characteristics vanish or not depending only on the characteristic
modulo `ℤ^{2g}`. -/
theorem theta_half_null_eq_zero_iff {p q p' q' : Fin g → ℤ} (hp : ∀ i, p i ≡ p' i [ZMOD 2])
    (hq : ∀ i, q i ≡ q' i [ZMOD 2]) (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) 0 τ = 0 ↔
      theta (fun i => (p' i : ℝ) / 2) (fun i => (q' i : ℝ) / 2) 0 τ = 0 := by
  -- `p' = p + 2 r` and `q' = q + 2 s`.
  choose r hr using fun i => (hp i).dvd
  choose s hs using fun i => (hq i).dvd
  have hp' : (fun i => (p' i : ℝ) / 2) = fun i => (p i : ℝ) / 2 + (r i : ℝ) := by
    funext i
    have h : (p' i : ℝ) - p i = 2 * r i := by exact_mod_cast hr i
    linear_combination h / 2
  have hq' : (fun i => (0 : Fin g → ℂ) i + (((q' i : ℝ) / 2 : ℝ) : ℂ)) =
      fun i => ((0 : Fin g → ℂ) i + (((q i : ℝ) / 2 : ℝ) : ℂ)) + (s i : ℂ) := by
    funext i
    have h : (q' i : ℂ) - q i = 2 * s i := by exact_mod_cast hs i
    push_cast
    linear_combination h / 2
  rw [hp', theta_add_intCast, theta_eq_theta_zero_add _ (fun i => (q' i : ℝ) / 2), hq',
    theta_add_int_arg, theta_eq_theta_zero_add _ (fun i => (q i : ℝ) / 2), mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _)]

/-- **Vanishing of theta-nulls is equivariant.** The theta-null of `x` vanishes at `τ` if and only
if the theta-null of `γ · x` vanishes at `γ · τ`. -/
theorem thetaNull_siegelAct_eq_zero_iff {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (x : Fin g ⊕ Fin g → ZMod 2) :
    thetaNull (charAct γ x) (siegelAct γ τ) = 0 ↔ thetaNull x τ = 0 := by
  -- Integer representatives `p, q` of `x`, and the integer vectors `2 a'`, `2 b'`.
  let p : Fin g → ℤ := fun i => ((x (Sum.inl i)).val : ℤ)
  let q : Fin g → ℤ := fun i => ((x (Sum.inr i)).val : ℤ)
  let p' : Fin g → ℤ := γ.toBlocks₂₂ *ᵥ p - γ.toBlocks₂₁ *ᵥ q +
    fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i
  let q' : Fin g → ℤ := -(γ.toBlocks₁₂ *ᵥ p) + γ.toBlocks₁₁ *ᵥ q +
    fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i
  have hreal (X : Matrix (Fin g) (Fin g) ℤ) (y : Fin g → ℤ) (i : Fin g) :
      (X.map (Int.cast : ℤ → ℝ) *ᵥ fun j => (y j : ℝ) / 2) i = ((X *ᵥ y) i : ℝ) / 2 := by
    simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
      mul_div_assoc]
  have hupper : actUpper γ (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) =
      fun i => (p' i : ℝ) / 2 := by
    funext i
    simp only [actUpper, p', Pi.add_apply, Pi.sub_apply, hreal, Int.cast_add, Int.cast_sub]
    ring
  have hlower : actLower γ (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) =
      fun i => (q' i : ℝ) / 2 := by
    funext i
    simp only [actLower, q', Pi.add_apply, Pi.neg_apply, hreal, Int.cast_add, Int.cast_neg]
    ring
  -- Modulo `2` these are the coordinates of `γ · x`.
  have hmod (X : Matrix (Fin g) (Fin g) ℤ) (y : Fin g → ZMod 2) (i : Fin g) :
      (((X *ᵥ fun j => ((y j).val : ℤ)) i : ℤ) : ZMod 2) =
        (X.map (Int.cast : ℤ → ZMod 2) *ᵥ y) i := by
    simp [mulVec, dotProduct]
  have hp (i : Fin g) : p' i ≡ ((charAct γ x (Sum.inl i)).val : ℤ) [ZMOD 2] := by
    refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [p', p, q, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, hmod, charAct,
      charLinear, charShift, mulVecLin_apply, fromBlocks_map, fromBlocks_mulVec, Sum.elim_inl,
      CharTwo.sub_eq_add]
    rfl
  have hq (i : Fin g) : q' i ≡ ((charAct γ x (Sum.inr i)).val : ℤ) [ZMOD 2] := by
    refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [q', p, q, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, hmod, charAct,
      charLinear, charShift, mulVecLin_apply, fromBlocks_map, fromBlocks_mulVec, Sum.elim_inr,
      CharTwo.neg_eq]
    rfl
  -- The transformation formula at `z = 0`.
  obtain ⟨c, hc, h⟩ := exists_theta_siegelAct hγ hτ (fun i => (p i : ℝ) / 2) fun i => (q i : ℝ) / 2
  have h0 := h 0
  rw [hupper, hlower, mulVec_zero] at h0
  have hiff := theta_half_null_eq_zero_iff hp hq (siegelAct γ τ)
  rw [h0, mul_eq_zero, or_iff_right (mul_ne_zero hc (Complex.exp_ne_zero _))] at hiff
  simpa only [thetaNull, p, q, Int.cast_natCast] using hiff.symm

end EffectiveUniformMM
