/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Field.Basic

/-!
# The arithmetic of the moduli-space section

Dimension counts used in the proof of the moduli-space theorem: the defect of the image of the
`m`-fold difference map, the hyperelliptic thresholds, the genus of the trigonal families, and the
defect of the bielliptic components. Also the cross-ratio formulas behind the root invariants.
-/

@[expose] public section

namespace EffectiveUniformMM

/-- The defect `g(g+1)/2 + (m-1) g - (3g - 3 + m)` of `V_m` exceeds `g(g+1)/2` (the defect of a
torsion point) exactly when `m (g - 1) > 4 g - 3`; this holds for `g = 2, m ≥ 6` and for
`g ≥ 3, m ≥ 5`. Written without subtraction: `(m - 1) g > 3 g - 3 + m`. -/
theorem defect_Vm_gt {g m : ℕ} (h : (g = 2 ∧ 6 ≤ m) ∨ (3 ≤ g ∧ 5 ≤ m)) :
    3 * g - 3 + m < (m - 1) * g := by
  rcases h with ⟨rfl, hm⟩ | ⟨hg, hm⟩
  · omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 5 := ⟨m - 5, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    rw [show m' + 5 - 1 = m' + 4 by omega, show 3 * (g' + 3) - 3 = 3 * g' + 6 by omega]
    nlinarith

/-- The thresholds are sharp: for `g = 2, m = 5` and `g ≥ 3, m = 4` the inequality fails. -/
theorem defect_Vm_threshold_sharp {g : ℕ} (hg : 2 ≤ g) :
    ¬ (3 * g - 3 + (if g = 2 then 5 else 4) < ((if g = 2 then 5 else 4) - 1) * g) := by
  split_ifs with h
  · subst h; omega
  · omega

/-- Hyperelliptic thresholds: `(2g - 1) - k (g - 1) < 0` first happens at `k = 4` for `g = 2`
(packet size `2g + 2 + 2k = 14`) and at `k = 3` for `g ≥ 3` (size `2g + 8`). -/
theorem hyperelliptic_threshold (g k : ℕ) (hg : 2 ≤ g) :
    2 * g - 1 < k * (g - 1) ↔ (g = 2 ∧ 4 ≤ k) ∨ (3 ≤ g ∧ 3 ≤ k) := by
  rcases Nat.lt_or_ge g 3 with h | h
  · obtain rfl : g = 2 := by omega
    omega
  · constructor
    · intro h1
      refine Or.inr ⟨h, ?_⟩
      by_contra hk
      push Not at hk
      interval_cases k <;> omega
    · rintro (⟨rfl, -⟩ | ⟨-, hk⟩)
      · omega
      · have := Nat.mul_le_mul_right (g - 1) hk
        omega

/-- The trigonal families `y³ = ∏ (x - aᵢ)`: the number of totally ramified points is `g + 2` in
each residue class of `g` mod `3`, and Riemann-Hurwitz gives genus `g`
(`2g - 2 = 3 · (-2) + 2 (g + 2)`). -/
theorem trigonal_branch_count (g : ℕ) :
    (g % 3 = 0 → (g + 1) % 3 ≠ 0 ∧ (g + 1) + 1 = g + 2) ∧
    (g % 3 = 1 → (g + 2) % 3 = 0) ∧
    (g % 3 = 2 → (g + 4) % 3 = 0 ∧ g + 2 = g + 2) ∧
    (2 * (g : ℤ) - 2 = 3 * (-2) + 2 * (g + 2)) := by
  refine ⟨fun h => ⟨by omega, rfl⟩, fun h => by omega, fun h => ⟨by omega, rfl⟩, by ring⟩

/-- Defect of the bielliptic components: for `g ≥ 3`,
`g(g-1)/2 < g(g+1)/2 + 2g² - 8g + 5`, the difference being `(2g - 5)(g - 1) > 0`; at `g = 3` the
two sides are `3` and `5`. -/
theorem bielliptic_defect (g : ℤ) (hg : 3 ≤ g) :
    g * (g - 1) / 2 < g * (g + 1) / 2 + 2 * g ^ 2 - 8 * g + 5 := by
  have e : g * (g + 1) / 2 = g * (g - 1) / 2 + g := by
    have : g * (g + 1) = g * (g - 1) + g * 2 := by ring
    rw [this, Int.add_mul_ediv_right _ _ two_ne_zero]
  rw [e]
  nlinarith

theorem bielliptic_defect_three : (3 : ℤ) * (3 - 1) / 2 = 3 ∧
    (3 : ℤ) * (3 + 1) / 2 + 2 * 3 ^ 2 - 8 * 3 + 5 = 5 := by norm_num

/-- The defect of `V_{2g-2}`: `g(g+1)/2 + (2g - 3) g - (3g - 3 + 2g - 2) = g(g+1)/2 + 2g² - 8g + 5`
and its difference with `g(g-1)/2` is `(2g - 5)(g - 1)`. -/
theorem bielliptic_defect_identity (g : ℤ) :
    (g * (g + 1) / 2 + (2 * g - 3) * g - (3 * g - 3 + (2 * g - 2))) - g * (g - 1) / 2 =
      (2 * g - 5) * (g - 1) ∧
    g * (g + 1) / 2 + (2 * g - 3) * g - (3 * g - 3 + (2 * g - 2)) =
      g * (g + 1) / 2 + 2 * g ^ 2 - 8 * g + 5 := by
  have e : g * (g + 1) / 2 = g * (g - 1) / 2 + g := by
    have : g * (g + 1) = g * (g - 1) + g * 2 := by ring
    rw [this, Int.add_mul_ediv_right _ _ two_ne_zero]
  constructor
  · rw [e]; ring
  · ring

/-- **Arithmetic of the Hurwitz count** (a step of Theorem 5(2), which is not formalized): a map
`C → ℙ¹` totally ramified over `0` and `∞` (degree `N`) has `2g` further ramification, so at most
`2g` further branch points; modulo the `1`-dimensional group fixing `0` and `∞` this leaves at most
`2g - 1 < 3g - 3` moduli for `g ≥ 3`. -/
theorem hurwitz_count (g N : ℕ) (hg : 3 ≤ g) :
    ((2 * g : ℤ) - 2 = (N : ℤ) * (-2) + 2 * ((N : ℤ) - 1) + 2 * g) ∧ 2 * g - 1 < 3 * g - 3 := by
  constructor
  · ring
  · omega

/-- Lemma 5.3: in the coordinate `w = 1/(x - α₀)` the roots `αᵢ, α, β` become `1/xᵢ, 1/y, 1/z` with
`xᵢ = αᵢ - α₀`, `y = α - α₀`, `z = β - α₀`. The cross-ratio
`((0 - 1/xᵢ)/(0 - 1/y)) / ((1/z - 1/xᵢ)/(1/z - 1/y))` equals `(β - α)/(β - αᵢ) = (z - y)/(z - xᵢ)`,
and for the root at infinity `(-1/(1/y)) / (1/(1/z - 1/y)) = (β - α)/(β - α₀) = (z - y)/z`. -/
theorem root_cross_ratio {F : Type*} [Field F] {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxz : z - x ≠ 0) (hyz : z - y ≠ 0) :
    ((0 - 1 / x) / (0 - 1 / y)) / ((1 / z - 1 / x) / (1 / z - 1 / y)) = (z - y) / (z - x) ∧
    (-1 / (1 / y)) / (1 / (1 / z - 1 / y)) = (z - y) / z := by
  have h1 : (0 - 1 / x) / (0 - 1 / y) = y / x := by field_simp; ring
  have h2 : 1 / z - 1 / x = -(z - x) / (z * x) := by field_simp; ring
  have h3 : 1 / z - 1 / y = -(z - y) / (z * y) := by field_simp; ring
  constructor
  · rw [h1, h2, h3]
    field_simp
  · rw [h3]
    field_simp

end EffectiveUniformMM
