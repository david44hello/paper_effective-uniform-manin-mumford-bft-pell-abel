/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.AutoIrred.Reducible

/-!
# Nonvanishing admissible theta-nulls force irreducibility

The contrapositive of `exists_admissible_thetaNull_eq_zero`: if every admissible theta-null
`θ[χ_S](0, τ)`, `|S| = g+1`, is nonzero, then `τ` is not equivalent under `Sp_{2g}(ℤ)` to a
block-diagonal matrix with blocks of sizes `g₁, g₂ ≥ 1`. No condition on the other theta-nulls is
needed.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Finset

/-- **Automatic irreducibility, contrapositive form.** If all admissible theta-nulls of `τ` are
nonzero, then `γ · τ` is never `diag(τ₁, τ₂)` with `g₁, g₂ ≥ 1`. -/
theorem not_reducible_of_admissible_ne_zero {g₁ g₂ : ℕ} (h₁ : 1 ≤ g₁) (h₂ : 1 ≤ g₂)
    {τ : Matrix (Fin (g₁ + g₂)) (Fin (g₁ + g₂)) ℂ} (hτ : IsSiegel τ)
    (hne : ∀ S : Finset (Fin (2 * (g₁ + g₂) + 2)), #S = g₁ + g₂ + 1 →
      thetaNull (hyperChar S) τ ≠ 0) :
    ¬ ∃ γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ,
      ∃ (τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ) (τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ),
        siegelAct γ τ = blockDiag τ₁ τ₂ := by
  rintro ⟨γ, hγ, τ₁, τ₂, hred⟩
  obtain ⟨S, hS, -, h0⟩ := exists_admissible_thetaNull_eq_zero h₁ h₂ hτ hγ hred
  exact hne S hS h0

end EffectiveUniformMM
