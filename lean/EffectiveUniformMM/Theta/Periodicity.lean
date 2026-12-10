/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Basepoint

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Elliptic quasi-periodicity of the theta functions

For `m, n ∈ ℤ^g` the translation `z ↦ z + m + τ n` multiplies every level-`N` theta function by the
same factor `exp(-π i N (nᵀ τ n + 2 nᵀ z))`. So the point `ι_N(z)` depends only on the class of `z`
in the complex torus `ℂ^g / (ℤ^g + τ ℤ^g)`. In the normalisation
`φ(z + m + τ n) = exp(-2 π i M (nᵀ τ n + 2 nᵀ z)) φ(z)` the index `M` is `N/2`: it is `2` at level
`4` and `4` at level `8`. The square of a half-integer theta function has index `1`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

variable {g : ℕ}

/-- Translation by `τ n` with `n ∈ ℤ^g`. -/
theorem theta_add_mulVec {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (a b : Fin g → ℝ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    theta a b (z + τ *ᵥ fun i => (n i : ℂ)) τ =
      cexp (-(π * I * ((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ))) -
          2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ fun i => z i + (b i : ℂ))) * theta a b z τ := by
  -- Completing the square shifts the summation index by `n`.
  rw [theta_eq_tsum, theta_eq_tsum, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq
    (fun k => cexp _ * thetaTerm a b z τ k)]
  refine tsum_congr fun k => ?_
  have hshift : latticeShift a (k + n) = latticeShift a k + fun i => (n i : ℂ) := by
    funext i
    simp only [latticeShift, Pi.add_apply]
    push_cast
    ring
  have hsymm : (fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ latticeShift a k =
      latticeShift a k ⬝ᵥ τ *ᵥ fun i => (n i : ℂ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  have hlin : (latticeShift a k ⬝ᵥ fun i => (z + τ *ᵥ fun i => (n i : ℂ)) i + (b i : ℂ)) =
      (latticeShift a k ⬝ᵥ fun i => z i + (b i : ℂ)) +
        latticeShift a k ⬝ᵥ τ *ᵥ fun i => (n i : ℂ) := by
    rw [← dotProduct_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  rw [Equiv.coe_addRight, thetaTerm, thetaTerm, ← Complex.exp_add, hshift, hlin]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hsymm]
  ring

/-- **Quasi-periodicity at level `N`.** For `m, n ∈ ℤ^g`,
`θ_{k/N}(z + m + τ n) = exp(-π i N (nᵀ τ n + 2 nᵀ z)) θ_{k/N}(z)`. The factor does not depend on
`k`. -/
theorem levelTheta_add_period {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {N : ℕ} (hN : N ≠ 0)
    (k : Fin g → ℤ) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    levelTheta N k (z + (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) τ =
      cexp (-(π * I * N * (((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ)) +
        2 * ((fun i => (n i : ℂ)) ⬝ᵥ z)))) * levelTheta N k z τ := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : (N : ℂ) • (z + (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) =
      (fun i => ((N : ℂ) • z) i + (((N : ℤ) * m i : ℤ) : ℂ)) +
        ((N : ℂ) • τ) *ᵥ fun i => (n i : ℂ) := by
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_mulVec, smul_eq_mul]
    push_cast
    ring
  rw [levelTheta, levelTheta, harg, theta_add_mulVec (hτ.smul _),
    theta_add_int_arg _ _ _ fun i => (N : ℤ) * m i, ← mul_assoc, ← Complex.exp_add]
  congr 1
  -- The two exponents differ by `2 π i` times the integer `k·m - N n·m`.
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hk : ∑ i, (((k i : ℝ) / N : ℝ) : ℂ) * (((N : ℤ) * m i : ℤ) : ℂ) =
      ∑ i, (k i : ℂ) * (m i : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  have hn : ((fun i => (n i : ℂ)) ⬝ᵥ
      fun i => ((N : ℂ) • z) i + (((N : ℤ) * m i : ℤ) : ℂ) + (((0 : Fin g → ℝ) i : ℝ) : ℂ)) =
      N * ((fun i => (n i : ℂ)) ⬝ᵥ z) + N * ∑ i, (n i : ℂ) * (m i : ℂ) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ofReal_zero]
    push_cast
    ring
  refine ⟨∑ i, k i * m i - N * ∑ i, n i * m i, ?_⟩
  rw [hk, hn, smul_mulVec, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

/-- **The point `ι_N(z)` depends only on `z` modulo `ℤ^g + τ ℤ^g`.** -/
theorem thetaPoint_add_period {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {N : ℕ} (hN : N ≠ 0)
    (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    SameProjPoint (thetaPoint N (z + (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) τ)
      (thetaPoint N z τ) :=
  ⟨_, Complex.exp_ne_zero _, funext fun _ => levelTheta_add_period hτ hN _ z m n⟩

/-- **Squares of half-integer theta functions have index `1`.** For `m, n ∈ ℤ^g`,
`θ[p/2; q/2](z + m + τ n)² = exp(-2 π i (nᵀ τ n + 2 nᵀ z)) θ[p/2; q/2](z)²`. -/
theorem theta_half_sq_add_period {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (p q : Fin g → Fin 2) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2)
        (z + (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) τ ^ 2 =
      cexp (-(2 * π * I * (((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ)) +
        2 * ((fun i => (n i : ℂ)) ⬝ᵥ z)))) *
        theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) z τ ^ 2 := by
  have hm : theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2)
      (z + fun i => (m i : ℂ)) τ =
      cexp (2 * π * I * ∑ i, ((((p i).val : ℝ) / 2 : ℝ) : ℂ) * (m i : ℂ)) *
        theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) z τ := by
    rw [theta_eq_theta_zero_add, theta_eq_theta_zero_add _ _ z, ← theta_add_int_arg]
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  rw [theta_add_mulVec hτ, hm, ← mul_assoc, ← Complex.exp_add, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  -- The exponents differ by `2 π i` times the integer `p·m - q·n - 2 n·m`.
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hp : ∑ i, ((((p i).val : ℝ) / 2 : ℝ) : ℂ) * (m i : ℂ) =
      (∑ i, ((p i).val : ℂ) * (m i : ℂ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hn : ((fun i => (n i : ℂ)) ⬝ᵥ
      fun i => (z + fun i => (m i : ℂ)) i + ((((q i).val : ℝ) / 2 : ℝ) : ℂ)) =
      ((fun i => (n i : ℂ)) ⬝ᵥ z) + ∑ i, (n i : ℂ) * (m i : ℂ) +
        (∑ i, ((q i).val : ℂ) * (n i : ℂ)) / 2 := by
    rw [Finset.sum_div]
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  refine ⟨∑ i, ((p i).val : ℤ) * m i - ∑ i, ((q i).val : ℤ) * n i - 2 * ∑ i, n i * m i, ?_⟩
  rw [hp, hn]
  push_cast
  ring

end EffectiveUniformMM
