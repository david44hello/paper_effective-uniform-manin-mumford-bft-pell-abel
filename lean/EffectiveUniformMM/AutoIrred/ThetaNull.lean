/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Series

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Theta-nulls on products

For a block-diagonal period matrix the theta series is a product, and a theta-null with an odd
half-integer characteristic vanishes. So a theta-null of a product vanishes as soon as the
characteristic is odd on one factor.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

/-- The block-diagonal period matrix `diag(τ₁, τ₂)` of size `g₁ + g₂`. -/
def blockDiag {g₁ g₂ : ℕ} (τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ) (τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ) :
    Matrix (Fin (g₁ + g₂)) (Fin (g₁ + g₂)) ℂ :=
  (fromBlocks τ₁ 0 0 τ₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- `diag(τ₁, τ₂)` lies in the Siegel upper half-space when both blocks do. -/
theorem isSiegel_blockDiag {g₁ g₂ : ℕ} {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ}
    {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ} (h₁ : IsSiegel τ₁) (h₂ : IsSiegel τ₂) :
    IsSiegel (blockDiag τ₁ τ₂) := by
  refine ⟨(h₁.1.fromBlocks (by simp) h₂.1).submatrix _, ?_⟩
  have him : (blockDiag τ₁ τ₂).map Complex.im =
      (fromBlocks (τ₁.map Complex.im) 0 0 (τ₂.map Complex.im)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    rw [blockDiag, ← submatrix_map, fromBlocks_map]
    simp
  rw [him]
  refine PosDef.submatrix ?_ finSumFinEquiv.symm.injective
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact IsHermitian.fromBlocks h₁.2.1 (by simp) h₂.2.1
  -- The form is the sum of the two forms; one of the two halves of `x` is nonzero.
  obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = Sum.elim x₁ x₂ :=
    ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
  have hform : star (Sum.elim x₁ x₂) ⬝ᵥ
      (fromBlocks (τ₁.map Complex.im) 0 0 (τ₂.map Complex.im) *ᵥ Sum.elim x₁ x₂) =
      star x₁ ⬝ᵥ (τ₁.map Complex.im *ᵥ x₁) + star x₂ ⬝ᵥ (τ₂.map Complex.im *ᵥ x₂) := by
    rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
    simp
  rw [hform]
  have hn₁ := h₁.2.posSemidef.dotProduct_mulVec_nonneg x₁
  have hn₂ := h₂.2.posSemidef.dotProduct_mulVec_nonneg x₂
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      rintro rfl
      exact hx (by rw [hx₁]; exact Sum.elim_zero_zero)
    exact add_pos_of_nonneg_of_pos hn₁ (h₂.2.dotProduct_mulVec_pos hx₂)
  · exact add_pos_of_pos_of_nonneg (h₁.2.dotProduct_mulVec_pos hx₁) hn₂

/-- The theta series of `diag(τ₁, τ₂)` is the product of the two theta series. -/
theorem theta_blockDiag {g₁ g₂ : ℕ} {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ}
    {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ} (h₁ : IsSiegel τ₁) (h₂ : IsSiegel τ₂)
    (a₁ b₁ : Fin g₁ → ℝ) (a₂ b₂ : Fin g₂ → ℝ) (z₁ : Fin g₁ → ℂ) (z₂ : Fin g₂ → ℂ) :
    theta (Fin.append a₁ a₂) (Fin.append b₁ b₂) (Fin.append z₁ z₂) (blockDiag τ₁ τ₂) =
      theta a₁ b₁ z₁ τ₁ * theta a₂ b₂ z₂ τ₂ := by
  -- Split the lattice `ℤ^{g₁+g₂} = ℤ^{g₁} × ℤ^{g₂}`; each term is a product.
  have hterm (n : (Fin g₁ → ℤ) × (Fin g₂ → ℤ)) :
      thetaTerm (Fin.append a₁ a₂) (Fin.append b₁ b₂) (Fin.append z₁ z₂) (blockDiag τ₁ τ₂)
          (Fin.appendEquiv g₁ g₂ n) =
        thetaTerm a₁ b₁ z₁ τ₁ n.1 * thetaTerm a₂ b₂ z₂ τ₂ n.2 := by
    rw [thetaTerm, thetaTerm, thetaTerm, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, mulVec, latticeShift, Fin.sum_univ_add, Fin.appendEquiv, blockDiag,
      Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    ring
  rw [theta_eq_tsum, theta_eq_tsum, theta_eq_tsum,
    tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm h₁ a₁ b₁ z₁)
      (summable_norm_thetaTerm h₂ a₂ b₂ z₂), ← (Fin.appendEquiv g₁ g₂).tsum_eq]
  exact tsum_congr hterm

/-- Parity of half-integer characteristics: `θ[p/2; q/2](-z, τ) = (-1)^{p·q} θ[p/2; q/2](z, τ)`. -/
theorem theta_half_neg {g : ℕ} (p q : Fin g → Fin 2) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) (-z) τ =
      (-1) ^ (∑ i, (p i : ℕ) * (q i : ℕ)) *
        theta (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) z τ := by
  -- Re-index by `n ↦ -p - n`, which sends `n + p/2` to `-(n + p/2)`.
  rw [theta_eq_tsum, theta_eq_tsum, ← tsum_mul_left,
    ← (Equiv.subLeft (fun i => -((p i).val : ℤ))).tsum_eq]
  refine tsum_congr fun n => ?_
  have hshift : latticeShift (fun i => ((p i).val : ℝ) / 2)
      (Equiv.subLeft (fun i => -((p i).val : ℤ)) n) =
      -latticeShift (fun i => ((p i).val : ℝ) / 2) n := by
    funext i
    simp only [latticeShift, Equiv.subLeft_apply, Pi.sub_apply, Pi.neg_apply]
    push_cast
    ring
  -- The sign is `exp(-2πi (n + p/2)·q) = (-1)^{p·q}`.
  have hsign : ((-1 : ℂ) ^ (∑ i, (p i).val * (q i).val)) =
      cexp (2 * π * I * -(latticeShift (fun i => ((p i).val : ℝ) / 2) n ⬝ᵥ
        fun i => ((q i).val : ℂ))) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨∑ i, (n i * ((q i).val : ℤ) + ((p i).val : ℤ) * ((q i).val : ℤ)), ?_⟩
    simp only [dotProduct, latticeShift]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [thetaTerm, thetaTerm, hshift, hsign, ← Complex.exp_add]
  congr 1
  simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hlin : -(latticeShift (fun i => ((p i).val : ℝ) / 2) n ⬝ᵥ
      fun i => (-z) i + (((q i).val : ℝ) / 2 : ℝ)) =
      -(latticeShift (fun i => ((p i).val : ℝ) / 2) n ⬝ᵥ fun i => ((q i).val : ℂ)) +
        (latticeShift (fun i => ((p i).val : ℝ) / 2) n ⬝ᵥ
          fun i => z i + (((q i).val : ℝ) / 2 : ℝ)) := by
    simp only [dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [hlin]
  ring

/-- The theta-null of an odd half-integer characteristic is `0`. -/
theorem thetaNull_eq_zero_of_odd {g : ℕ} (p q : Fin g → Fin 2) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hodd : Odd (∑ i, (p i : ℕ) * (q i : ℕ))) :
    theta (fun i => (p i : ℝ) / 2) (fun i => (q i : ℝ) / 2) 0 τ = 0 := by
  have h := theta_half_neg p q 0 τ
  rw [neg_zero, hodd.neg_one_pow, neg_one_mul] at h
  exact self_eq_neg.mp h

/-- On a product `diag(τ₁, τ₂)`, an even theta-null vanishes when its characteristic is odd on both
factors. -/
theorem thetaNull_blockDiag_eq_zero {g₁ g₂ : ℕ} {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ}
    {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ} (h₁ : IsSiegel τ₁) (h₂ : IsSiegel τ₂)
    (p₁ q₁ : Fin g₁ → Fin 2) (p₂ q₂ : Fin g₂ → Fin 2)
    (hodd₁ : Odd (∑ i, (p₁ i : ℕ) * (q₁ i : ℕ))) (hodd₂ : Odd (∑ i, (p₂ i : ℕ) * (q₂ i : ℕ))) :
    Even (∑ i, ((Fin.append p₁ p₂ i : Fin 2) : ℕ) * ((Fin.append q₁ q₂ i : Fin 2) : ℕ)) ∧
      theta (fun i => ((Fin.append p₁ p₂ i : Fin 2) : ℝ) / 2)
        (fun i => ((Fin.append q₁ q₂ i : Fin 2) : ℝ) / 2) 0 (blockDiag τ₁ τ₂) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    exact hodd₁.add_odd hodd₂
  have happ (r₁ : Fin g₁ → Fin 2) (r₂ : Fin g₂ → Fin 2) :
      (fun i => ((Fin.append r₁ r₂ i : Fin 2) : ℝ) / 2) =
        Fin.append (fun i => (r₁ i : ℝ) / 2) (fun i => (r₂ i : ℝ) / 2) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hz : (0 : Fin (g₁ + g₂) → ℂ) = Fin.append 0 0 := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [happ, happ, hz, theta_blockDiag h₁ h₂, thetaNull_eq_zero_of_odd p₁ q₁ τ₁ hodd₁, zero_mul]

end EffectiveUniformMM
