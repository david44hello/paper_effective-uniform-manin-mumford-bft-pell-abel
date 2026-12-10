/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hermitian sum identity and the polarization-degree arithmetic

For a symmetric bilinear form `H` and vectors `v₁, …, v_k`,
`k ∑_i H(v_i, v_i) - H(∑ v_i, ∑ v_i) = ∑_{i<j} H(v_i - v_j, v_i - v_j)`. For a positive-semidefinite
`H` the right side is nonnegative. And the degree estimate behind
`χ(A', L') ≤ g^g (4^r d)^g`: if `k ≤ g' ≤ g`, `s₁ + ⋯ + s_k = g'`, and `1 ≤ D_i ≤ D`, then
`k^{g'} g'!/(s₁!⋯s_k!) ∏ D_i ≤ g^g g'! D^g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Finset

/-- One row of a square array splits into the part right of the diagonal, the part left of it, and
the diagonal entry. -/
private theorem sum_row_split {A : Type*} [AddCommGroup A] {k : ℕ} (g : Fin k → Fin k → A)
    (i : Fin k) :
    ∑ j, g i j = ∑ j with i < j, g i j + ∑ j with j < i, g i j + g i i := by
  have hsplit : ∀ j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) +
      (if i = j then g i j else 0) := by
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, lt_asymm h, h.ne]
    · simp
    · simp [h, lt_asymm h, h.ne']
  calc ∑ j, g i j = ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0) +
        (if i = j then g i j else 0)) := sum_congr rfl fun j _ => hsplit j
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_filter, sum_filter]
      simp

/-- Summing `g i j + g j i` over the pairs `i < j` gives the whole array minus its diagonal. -/
private theorem sum_lt_add_swap {A : Type*} [AddCommGroup A] {k : ℕ} (g : Fin k → Fin k → A) :
    ∑ i, ∑ j with i < j, (g i j + g j i) = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  -- renaming the indices turns the pairs `i < j` of `g j i` into the pairs `j < i` of `g i j`
  have hswap : ∑ i, ∑ j with i < j, g j i = ∑ i, ∑ j with j < i, g i j := by
    simp only [sum_filter]
    exact sum_comm
  simp only [sum_add_distrib]
  rw [hswap]
  simp only [sum_row_split g, sum_add_distrib]
  abel

/-- **The Hermitian sum identity.** -/
theorem smul_sum_sub_sum_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (H : LinearMap.BilinForm R M) (hH : LinearMap.IsSymm H) {k : ℕ} (v : Fin k → M) :
    (k : R) * ∑ i, H (v i) (v i) - H (∑ i, v i) (∑ i, v i) =
      ∑ i, ∑ j with i < j, H (v i - v j) (v i - v j) := by
  have hsym : ∀ x y, H y x = H x y := fun x y => (hH.eq x y).symm
  -- expand each square: `H (x - y) (x - y) = H x x + H y y - 2 H x y`
  have hexp : ∀ x y, H (x - y) (x - y) = H x x + H y y - 2 * H x y := by
    intro x y
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsym x y]
    ring
  -- the diagonal part: each `H (v i) (v i)` occurs `k - 1` times
  have hdiag := sum_lt_add_swap fun i j => H (v i) (v i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiag
  rw [← mul_sum] at hdiag
  -- the off-diagonal part: `2 ∑_{i<j} H (v i) (v j)` is `H (∑ v) (∑ v)` minus its diagonal
  have htwo : ∀ i j, H (v i) (v j) + H (v j) (v i) = 2 * H (v i) (v j) := fun i j => by
    rw [hsym (v i) (v j)]
    ring
  have hoff := sum_lt_add_swap fun i j => H (v i) (v j)
  simp only [htwo] at hoff
  have hfull : H (∑ i, v i) (∑ i, v i) = ∑ i, ∑ j, H (v i) (v j) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact sum_comm
  rw [hfull]
  simp only [hexp, sum_sub_distrib]
  rw [hdiag, hoff]
  ring

/-- For a positive-semidefinite form the difference is nonnegative. -/
theorem sum_le_smul_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (H : LinearMap.BilinForm ℝ M)
    (hH : LinearMap.IsSymm H) (hpos : ∀ x, 0 ≤ H x x) {k : ℕ} (v : Fin k → M) :
    H (∑ i, v i) (∑ i, v i) ≤ k * ∑ i, H (v i) (v i) := by
  have hid := smul_sum_sub_sum_eq H hH v
  have hnonneg : 0 ≤ ∑ i, ∑ j with i < j, H (v i - v j) (v i - v j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hpos _
  linarith

/-- The degree arithmetic under `1 ≤ D`: bound the three factors one at a time. -/
private theorem multinomial_bound_of_one_le {k g' g D : ℕ} (hk : k ≤ g') (hg : g' ≤ g)
    (s : Fin k → ℕ) (hDpos : 1 ≤ D) (Dv : Fin k → ℕ) (hD : ∀ i, Dv i ≤ D) :
    (k : ℚ) ^ g' * ((g'.factorial : ℚ) / ∏ i, ((s i).factorial : ℚ)) * ∏ i, (Dv i : ℚ) ≤
      (g : ℚ) ^ g * g'.factorial * (D : ℚ) ^ g := by
  -- `k ^ g' ≤ g ^ g'` (as `k ≤ g`) `≤ g ^ g` (as `g' ≤ g`; when `g = 0` both sides are `1`)
  have hpow : (k : ℚ) ^ g' ≤ (g : ℚ) ^ g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg0
    · obtain rfl : g' = 0 := by omega
      simp
    · calc (k : ℚ) ^ g' ≤ (g : ℚ) ^ g' :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk.trans hg) g'
        _ ≤ (g : ℚ) ^ g := pow_le_pow_right₀ (by exact_mod_cast hg0) hg
  -- the multinomial coefficient is at most `g'!`, its denominator being at least `1`
  have hden : (1 : ℚ) ≤ ∏ i, ((s i).factorial : ℚ) := by
    rw [← Nat.cast_prod, Nat.one_le_cast]
    exact prod_pos fun i _ => (s i).factorial_pos
  have hmult : (g'.factorial : ℚ) / ∏ i, ((s i).factorial : ℚ) ≤ g'.factorial :=
    div_le_self (by positivity) hden
  -- `∏ D_i ≤ D ^ k ≤ D ^ g`
  have hprod : ∏ i, (Dv i : ℚ) ≤ (D : ℚ) ^ g :=
    calc ∏ i, (Dv i : ℚ) ≤ ∏ _i : Fin k, (D : ℚ) :=
          prod_le_prod₀ (fun i _ => by positivity) fun i _ => by exact_mod_cast hD i
      _ = (D : ℚ) ^ k := by simp
      _ ≤ (D : ℚ) ^ g := pow_le_pow_right₀ (by exact_mod_cast hDpos) (hk.trans hg)
  exact mul_le_mul (mul_le_mul hpow hmult (by positivity) (by positivity)) hprod (by positivity)
    (by positivity)

/-- **The degree arithmetic.** If `k ≤ g' ≤ g`, `D ≥ 1` and `D_i ≤ D`, then for any `s_i` (in the
paper `∑ s_i = g'`)
`k^{g'} · (g'! / ∏ s_i!) · ∏ D_i ≤ g^g · g'! · D^g`. (`D ≥ 1` is needed: `k = g' = 0`, `g = 1`,
`D = 0` is a counterexample; in the paper `D = 4^r d ≥ 1`.) -/
theorem multinomial_bound {k g' g D : ℕ} (hk : k ≤ g') (hg : g' ≤ g) (hD1 : 1 ≤ D) (s : Fin k → ℕ)
    (Dv : Fin k → ℕ) (hD : ∀ i, Dv i ≤ D) :
    (k : ℚ) ^ g' * ((g'.factorial : ℚ) / ∏ i, ((s i).factorial : ℚ)) * ∏ i, (Dv i : ℚ) ≤
      (g : ℚ) ^ g * g'.factorial * (D : ℚ) ^ g :=
  multinomial_bound_of_one_le hk hg s hD1 Dv hD

end EffectiveUniformMM
