/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Genus-`g` theta series with real characteristics

For `a, b ∈ ℝ^g`, `z ∈ ℂ^g` and `τ` in the Siegel upper half-space,
`θ[a; b](z, τ) = ∑_{n ∈ ℤ^g} exp(π i (n+a)ᵀ τ (n+a) + 2 π i (n+a)ᵀ (z+b))`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

/-- `τ` lies in the Siegel upper half-space: symmetric with positive-definite imaginary part. -/
def IsSiegel {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  τ.IsSymm ∧ (τ.map Complex.im).PosDef

/-- The theta series `θ[a; b](z, τ)` with characteristics `a, b ∈ ℝ^g`. -/
noncomputable def theta {g : ℕ} (a b : Fin g → ℝ) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp
    (Real.pi * Complex.I *
        ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ τ *ᵥ (fun i => ((n i : ℂ) + a i))) +
      2 * Real.pi * Complex.I * ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ (fun i => z i + b i)))

/-- The level-`N` theta function `θ[k/N; 0](N z, N τ)`, `k ∈ ℤ^g`. -/
noncomputable def levelTheta {g : ℕ} (N : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  theta (fun i => (k i : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)

end EffectiveUniformMM
