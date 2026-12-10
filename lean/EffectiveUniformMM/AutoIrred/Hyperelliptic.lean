/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.AutoIrred.Core
public import EffectiveUniformMM.Theta.CharAction

/-!
# The standard hyperelliptic system of characteristics

Number the `2g+2` branch points `0, 1, …, 2g+1`, the last one being the base point. The standard
azygetic system is `η_{2i} = (e_i; e_0 + ⋯ + e_{i-1})`, `η_{2i+1} = (e_i; e_0 + ⋯ + e_i)` for
`0 ≤ i < g`, `η_{2g} = (0; e_0 + ⋯ + e_{g-1})` and `η_{2g+1} = 0`, as vectors `(p, q) ∈ 𝔽₂^{2g}`
(Mumford, *Tata Lectures on Theta II*, Ch. IIIa, §5). With `U = {0, 2, …, 2g}` the admissible
characteristics are `χ_S = ∑_{j ∈ S} η_j + ∑_{j ∈ U} η_j` for the subsets `S` with `g+1` elements.

The map `T ↦ ∑_{j ∈ T} η_j` identifies even subsets modulo the full set with `𝔽₂^{2g}`, and the
quadratic form `T ↦ |T|/2 + |T ∩ S|` with `x ↦ parity(χ_S + x)`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Finset

variable {g : ℕ}

/-- The standard azygetic system `η_0, …, η_{2g+1}` in `𝔽₂^{2g}`. -/
def hyperVec (g : ℕ) (j : Fin (2 * g + 2)) : Fin g ⊕ Fin g → ZMod 2 :=
  if j.val = 2 * g + 1 then 0
  else Sum.elim (fun l => if l.val = j.val / 2 then 1 else 0)
    (fun l => if l.val < (j.val + 1) / 2 then 1 else 0)

/-- The linear map `T ↦ ∑_{j ∈ T} η_j`. -/
def hyperSum (g : ℕ) : (Fin (2 * g + 2) → ZMod 2) →ₗ[ZMod 2] (Fin g ⊕ Fin g → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (hyperVec g)

/-- The characteristic `χ_S = ∑_{j ∈ S} η_j + ∑_{j ∈ U} η_j` with `U = {0, 2, …, 2g}`. -/
def hyperChar (S : Finset (Fin (2 * g + 2))) : Fin g ⊕ Fin g → ZMod 2 :=
  ∑ j ∈ S, hyperVec g j + ∑ j : Fin (2 * g + 2) with j.val % 2 = 0, hyperVec g j

/-! ### Linear algebra over `𝔽₂` -/

private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma z2_two : (2 : ZMod 2) = 0 := by decide

private lemma pi_add_eq_zero {α : Type*} {x y : α → ZMod 2} : x + y = 0 ↔ x = y := by
  constructor
  · intro h; funext i; exact CharTwo.add_eq_zero.1 (congrFun h i)
  · rintro rfl; funext i; exact CharTwo.add_self_eq_zero _

/-- The indicator vector of a set of indices. -/
private def ind (S : Finset (Fin (2 * g + 2))) (j : Fin (2 * g + 2)) : ZMod 2 :=
  if j ∈ S then 1 else 0

/-- The set `U = {0, 2, …, 2g}`. -/
private def evenIdx (g : ℕ) : Finset (Fin (2 * g + 2)) := {j | j.val % 2 = 0}

private lemma card_evenIdx (g : ℕ) : #(evenIdx g) = g + 1 := by
  have h : evenIdx g = univ.image fun i : Fin (g + 1) => (⟨2 * i.val, by omega⟩ : Fin _) := by
    ext j
    simp only [evenIdx, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    exact ⟨fun hj => ⟨⟨j.val / 2, by omega⟩, by dsimp only; omega⟩, fun ⟨i, hi⟩ => by omega⟩
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i i' hi
  simp only [Fin.ext_iff] at hi ⊢
  omega

private lemma sum_ind (S : Finset (Fin (2 * g + 2))) : ∑ j, ind S j = (#S : ZMod 2) := by
  simp [ind]

private lemma sum_ind_mul (S : Finset (Fin (2 * g + 2))) (T : Fin (2 * g + 2) → ZMod 2) :
    ∑ j, ind S j * T j = (#{j ∈ S | T j ≠ 0} : ZMod 2) := by
  rw [card_filter, Nat.cast_sum]
  simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  refine sum_congr rfl fun j _ => ?_
  rcases z2_cases (T j) with h | h <;> simp [h]

private lemma mem_even {T : Fin (2 * g + 2) → ZMod 2} : T ∈ evenSubsets g ↔ ∑ j, T j = 0 :=
  Iff.rfl

private lemma hyperSum_apply (T : Fin (2 * g + 2) → ZMod 2) :
    hyperSum g T = ∑ j, T j • hyperVec g j :=
  Fintype.linearCombination_apply (ZMod 2) (hyperVec g) T

private lemma hyperSum_ind (S : Finset (Fin (2 * g + 2))) :
    hyperSum g (ind S) = ∑ j ∈ S, hyperVec g j := by
  simp [hyperSum_apply, ind, ite_smul]

private lemma hyperSum_eq_sum_support (T : Fin (2 * g + 2) → ZMod 2) :
    hyperSum g T = ∑ j with T j ≠ 0, hyperVec g j := by
  rw [hyperSum_apply, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases z2_cases (T j) with h | h <;> simp [h]

private lemma hyperChar_eq (S : Finset (Fin (2 * g + 2))) :
    hyperChar S = hyperSum g (ind S + ind (evenIdx g)) := by
  rw [map_add, hyperSum_ind, hyperSum_ind, hyperChar, evenIdx]

private lemma ind_add_ind_mem {S S' : Finset (Fin (2 * g + 2))} (h : #S = #S') :
    ind S + ind S' ∈ evenSubsets g := by
  simp only [mem_even, Pi.add_apply, sum_add_distrib, sum_ind, h]
  exact CharTwo.add_self_eq_zero _

/-! ### The symplectic form on the system -/

/-- The symplectic form `e((p, q), (p', q')) = p · q' + q · p'`. -/
private def sympl (g : ℕ) :
    (Fin g ⊕ Fin g → ZMod 2) →ₗ[ZMod 2] (Fin g ⊕ Fin g → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y => ∑ i, (x (Sum.inl i) * y (Sum.inr i) + x (Sum.inr i) * y (Sum.inl i)))
    (fun x x' y => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma sympl_apply (x y : Fin g ⊕ Fin g → ZMod 2) :
    sympl g x y = ∑ i, (x (Sum.inl i) * y (Sum.inr i) + x (Sum.inr i) * y (Sum.inl i)) := rfl

/-- The parity is a quadratic form with polar form `e`. -/
private lemma charParity_add (x y : Fin g ⊕ Fin g → ZMod 2) :
    charParity (x + y) = charParity x + charParity y + sympl g x y := by
  rw [charParity, charParity, charParity, sympl_apply, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- The weight `1` on the finite indices `0, …, 2g` and `0` on the base index `2g+1`. -/
private def finWt (g : ℕ) (j : Fin (2 * g + 2)) : ZMod 2 := if j.val = 2 * g + 1 then 0 else 1

private lemma sum_mul_finWt (f : Fin (2 * g + 2) → ZMod 2) :
    ∑ j, f j * finWt g j = ∑ j, f j + f (Fin.last (2 * g + 1)) := by
  rw [Fin.sum_univ_castSucc (fun j => f j * finWt g j), Fin.sum_univ_castSucc f, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
  simp only [finWt, Fin.val_castSucc, Fin.val_last, ↓reduceIte, mul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have : i.val ≠ 2 * g + 1 := by omega
  simp [this]

private lemma sum_ite_val_mul (a : ℕ) (f : ℕ → ZMod 2) :
    ∑ i : Fin g, (if i.val = a then 1 else 0) * f i.val = if a < g then f a else 0 := by
  split_ifs with h
  · rw [sum_eq_single (⟨a, h⟩ : Fin g)]
    · simp
    · intro i _ hi
      have : i.val ≠ a := fun h' => hi (Fin.ext h')
      simp [this]
    · simp
  · refine sum_eq_zero fun i _ => ?_
    have : i.val ≠ a := by omega
    simp [this]

/-- The system is azygetic: `e(η_j, η_k) = 1` for distinct finite `j`, `k`. -/
private lemma sympl_hyperVec (j k : Fin (2 * g + 2)) :
    sympl g (hyperVec g j) (hyperVec g k) =
      finWt g j * finWt g k + if j = k then finWt g j else 0 := by
  by_cases hj : j.val = 2 * g + 1
  · simp [hyperVec, finWt, hj]
  by_cases hk : k.val = 2 * g + 1
  · have hjk : j ≠ k := fun h => hj (h ▸ hk)
    simp [hyperVec, finWt, hk, hjk]
  have hsum : sympl g (hyperVec g j) (hyperVec g k) =
      (if j.val / 2 < g then if j.val / 2 < (k.val + 1) / 2 then 1 else 0 else 0) +
        if k.val / 2 < g then if k.val / 2 < (j.val + 1) / 2 then 1 else 0 else 0 := by
    rw [← sum_ite_val_mul (j.val / 2) fun i => if i < (k.val + 1) / 2 then 1 else 0,
      ← sum_ite_val_mul (k.val / 2) fun i => if i < (j.val + 1) / 2 then 1 else 0,
      ← sum_add_distrib, sympl_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [hyperVec, hj, hk, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [hsum]
  simp only [finWt, hj, hk, ↓reduceIte, Fin.ext_iff]
  split_ifs <;> first | omega | decide

private lemma charParity_hyperVec (j : Fin (2 * g + 2)) :
    charParity (hyperVec g j) = if j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1 then 1 else 0 := by
  by_cases hj : j.val = 2 * g + 1
  · simp [hyperVec, charParity, hj]
  have hsum : charParity (hyperVec g j) =
      if j.val / 2 < g then if j.val / 2 < (j.val + 1) / 2 then 1 else 0 else 0 := by
    rw [← sum_ite_val_mul (j.val / 2) fun i => if i < (j.val + 1) / 2 then 1 else 0, charParity]
    simp only [hyperVec, hj, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
  rw [hsum]
  split_ifs <;> first | omega | rfl

private lemma sympl_hyperSum {T T' : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g)
    (hT' : T' ∈ evenSubsets g) : sympl g (hyperSum g T) (hyperSum g T') = ∑ j, T j * T' j := by
  have h : sympl g (hyperSum g T) (hyperSum g T') =
      ∑ j, ∑ k, T j * T' k * sympl g (hyperVec g j) (hyperVec g k) := by
    simp only [hyperSum_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have h2 : ∀ j k, T j * T' k * sympl g (hyperVec g j) (hyperVec g k) =
      T j * finWt g j * (T' k * finWt g k) + if j = k then T j * T' j * finWt g j else 0 := by
    intro j k
    rw [sympl_hyperVec]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; ring
    · simp only [hjk, ↓reduceIte]; ring
  simp only [h, h2, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← sum_mul_sum, sum_mul_finWt, sum_mul_finWt, sum_mul_finWt, mem_even.1 hT, mem_even.1 hT']
  linear_combination (T (Fin.last _) * T' (Fin.last _)) * z2_two

/-! ### The parity of a partial sum of the system -/

/-- `parity(∑_{j ∈ W} η_j)` counts the odd finite `j ∈ W` and the pairs of finite elements. -/
private lemma charParity_sum (W : Finset (Fin (2 * g + 2))) :
    charParity (∑ j ∈ W, hyperVec g j) =
      (#{j ∈ W | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} : ZMod 2) +
        ((#{j ∈ W | j.val ≠ 2 * g + 1}).choose 2 : ZMod 2) := by
  induction W using Finset.induction_on with
  | empty => simp [charParity]
  | insert a W ha ih =>
    have hpair : sympl g (hyperVec g a) (∑ j ∈ W, hyperVec g j) =
        finWt g a * (#{j ∈ W | j.val ≠ 2 * g + 1} : ZMod 2) := by
      rw [map_sum, card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      rw [sympl_hyperVec]
      by_cases hk' : k.val = 2 * g + 1 <;> simp [finWt, hak, hk']
    rw [sum_insert ha, charParity_add, ih, hpair, charParity_hyperVec]
    by_cases hl : a.val = 2 * g + 1
    · simp [filter_insert, finWt, hl]
    have hc : #{j ∈ insert a W | j.val ≠ 2 * g + 1} = #{j ∈ W | j.val ≠ 2 * g + 1} + 1 := by
      rw [filter_insert]
      simp [hl, ha]
    rw [hc, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    by_cases ho : a.val % 2 = 1
    · have ho' : #{j ∈ insert a W | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} =
          #{j ∈ W | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} + 1 := by
        rw [filter_insert]
        simp [hl, ho, ha]
      have hw : finWt g a = 1 := by simp [finWt, hl]
      have hp : (if a.val ≠ 2 * g + 1 ∧ a.val % 2 = 1 then (1 : ZMod 2) else 0) = 1 := by
        simp [hl, ho]
      rw [ho', hw, hp]
      push_cast
      ring
    · have ho' : #{j ∈ insert a W | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} =
          #{j ∈ W | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} := by
        rw [filter_insert]
        simp [ho]
      have hw : finWt g a = 1 := by simp [finWt, hl]
      have hp : (if a.val ≠ 2 * g + 1 ∧ a.val % 2 = 1 then (1 : ZMod 2) else 0) = 0 := by
        simp [ho]
      rw [ho', hw, hp]
      push_cast
      ring

private lemma choose_two_even (m : ℕ) : ((2 * m).choose 2 : ZMod 2) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ' _ 1,
      Nat.choose_succ_succ' (2 * m) 1, Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    rw [ih]
    linear_combination (2 * m : ZMod 2) * z2_two

/-- For even `T`, `parity(∑_{j ∈ T} η_j) = |T|/2 + |T ∩ U|`. -/
private lemma charParity_hyperSum {T : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) :
    charParity (hyperSum g T) =
      ((#{j | T j ≠ 0} / 2 : ℕ) : ZMod 2) + (#{j ∈ evenIdx g | T j ≠ 0} : ZMod 2) := by
  rw [hyperSum_eq_sum_support, charParity_sum]
  obtain ⟨m, hm⟩ : Even #{j | T j ≠ 0} := by
    have hsum : (#{j | T j ≠ 0} : ZMod 2) = ∑ j, T j := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases z2_cases (T j) with h | h <;> simp [h]
    rw [← ZMod.natCast_eq_zero_iff_even, hsum]
    exact mem_even.1 hT
  -- the finite part of the support consists of its odd finite elements and its even elements
  have hsplit : #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | j.val ≠ 2 * g + 1} =
      #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} +
        #{j ∈ evenIdx g | T j ≠ 0} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext j
      simp only [evenIdx, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases Nat.mod_two_eq_zero_or_one j.val with h | h
        · exact Or.inr ⟨h, h₁⟩
        · exact Or.inl ⟨h₁, h₂, h⟩
      · rintro (⟨h₁, h₂, -⟩ | ⟨h₁, h₂⟩)
        · exact ⟨h₁, h₂⟩
        · exact ⟨h₂, by omega⟩
    · rw [disjoint_left]
      intro j hj hj'
      simp only [evenIdx, mem_filter, mem_univ, true_and] at hj hj'
      omega
  -- the support has at most one element that is not finite
  have hfin : #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | j.val ≠ 2 * g + 1} = 2 * m ∨
      #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | j.val ≠ 2 * g + 1} + 1 = 2 * m := by
    have h₁ := card_filter_add_card_filter_not (s := ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))))
      (fun j => j.val ≠ 2 * g + 1)
    have h₂ : #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | ¬ j.val ≠ 2 * g + 1} ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => Fin.ext ?_
      have hi' := (mem_filter.1 hi).2
      have hj' := (mem_filter.1 hj).2
      omega
    omega
  rw [show #{j | T j ≠ 0} / 2 = m by omega]
  generalize #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) | j.val ≠ 2 * g + 1} = c at *
  generalize #{j ∈ ({j | T j ≠ 0} : Finset (Fin (2 * g + 2))) |
    j.val ≠ 2 * g + 1 ∧ j.val % 2 = 1} = a at *
  generalize #{j ∈ evenIdx g | T j ≠ 0} = b at *
  have hcast : (c : ZMod 2) = a + b := by rw [hsplit, Nat.cast_add]
  rcases hfin with h | h
  · rw [h, choose_two_even]
    rw [h] at hcast
    push_cast at hcast
    linear_combination -hcast + (m - b : ZMod 2) * z2_two
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain rfl : c = 2 * n + 1 := by omega
    rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    push_cast at hcast ⊢
    rw [choose_two_even]
    linear_combination -hcast + (2 * n - b : ZMod 2) * z2_two

/-! ### Main statements -/

/-- The characteristics `χ_S` with `|S| = g+1` are even. -/
theorem charParity_hyperChar {S : Finset (Fin (2 * g + 2))} (hS : #S = g + 1) :
    charParity (hyperChar S) = 0 := by
  have hSU : #S = #(evenIdx g) := hS.trans (card_evenIdx g).symm
  have hmem : ∀ j, (ind S + ind (evenIdx g)) j ≠ 0 ↔ j ∈ S \ evenIdx g ∪ evenIdx g \ S := by
    intro j
    by_cases h : j ∈ S <;> by_cases h' : j ∈ evenIdx g <;>
      simp [ind, h, h', z2_two, one_add_one_eq_two]
  have h₁ : #{j | (ind S + ind (evenIdx g)) j ≠ 0} = 2 * #(evenIdx g \ S) := by
    rw [filter_congr fun j _ => hmem j, filter_mem_eq_inter, univ_inter,
      card_union_of_disjoint disjoint_sdiff_sdiff, card_sdiff_comm hSU]
    ring
  have h₂ : {j ∈ evenIdx g | (ind S + ind (evenIdx g)) j ≠ 0} = evenIdx g \ S := by
    ext j
    rw [mem_filter, hmem, mem_union, mem_sdiff, mem_sdiff]
    tauto
  rw [hyperChar_eq, charParity_hyperSum (ind_add_ind_mem hSU), h₁, h₂,
    Nat.mul_div_cancel_left _ two_pos]
  exact CharTwo.add_self_eq_zero _

/-- For `|S| = g+1` and `T` even, `parity(χ_S + ∑_{j ∈ T} η_j) = |T|/2 + |T ∩ S|`. -/
theorem charParity_hyperChar_add {S : Finset (Fin (2 * g + 2))} (hS : #S = g + 1)
    {T : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) :
    charParity (hyperChar S + hyperSum g T) = (charForm S T : ZMod 2) := by
  have hSU : #S = #(evenIdx g) := hS.trans (card_evenIdx g).symm
  rw [charParity_add, charParity_hyperChar hS, charParity_hyperSum hT, hyperChar_eq,
    sympl_hyperSum (ind_add_ind_mem hSU) hT, charForm]
  simp only [Pi.add_apply, add_mul, sum_add_distrib, sum_ind_mul]
  push_cast
  linear_combination (#{j ∈ evenIdx g | T j ≠ 0} : ZMod 2) * z2_two

/-- The symplectic pairing of `∑_T η` and `∑_{T'} η` is `|T ∩ T'|`. -/
theorem hyperSum_pairing {T T' : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g)
    (hT' : T' ∈ evenSubsets g) :
    ∑ i, (hyperSum g T (Sum.inl i) * hyperSum g T' (Sum.inr i) +
      hyperSum g T (Sum.inr i) * hyperSum g T' (Sum.inl i)) = ∑ j, T j * T' j := by
  exact sympl_hyperSum hT hT'

private lemma hyperVec_mem_range (j : Fin (2 * g + 2)) :
    hyperVec g j ∈ LinearMap.range (hyperSum g) :=
  ⟨Pi.single j 1, by rw [hyperSum, Fintype.linearCombination_apply_single, one_smul]⟩

/-- Every vector of `𝔽₂^{2g}` is `∑_{j ∈ T} η_j` for an even `T`. -/
theorem exists_hyperSum_eq (x : Fin g ⊕ Fin g → ZMod 2) :
    ∃ T ∈ evenSubsets g, hyperSum g T = x := by
  -- the unit vectors of the second block: `η_{2i} + η_{2i+1} = (0; e_i)`
  have hinr : ∀ i : Fin g, Pi.single (Sum.inr i) 1 ∈ LinearMap.range (hyperSum g) := by
    intro i
    have h : (Pi.single (Sum.inr i) 1 : Fin g ⊕ Fin g → ZMod 2) =
        hyperVec g ⟨2 * i.val, by omega⟩ + hyperVec g ⟨2 * i.val + 1, by omega⟩ := by
      have h₁ : 2 * i.val ≠ 2 * g + 1 := by omega
      have h₂ : 2 * i.val + 1 ≠ 2 * g + 1 := by omega
      ext (l | l)
      · simp only [hyperVec, h₁, h₂, ↓reduceIte, Pi.add_apply, Sum.elim_inl, Pi.single_apply,
          reduceCtorEq]
        split_ifs <;> first | omega | decide
      · simp only [hyperVec, h₁, h₂, ↓reduceIte, Pi.add_apply, Sum.elim_inr, Pi.single_apply,
          Sum.inr.injEq, Fin.ext_iff]
        split_ifs <;> first | omega | decide
    rw [h]
    exact add_mem (hyperVec_mem_range _) (hyperVec_mem_range _)
  -- the unit vectors of the first block: `η_{2i} = (e_i; e_0 + ⋯ + e_{i-1})`
  have hinl : ∀ i : Fin g, Pi.single (Sum.inl i) 1 ∈ LinearMap.range (hyperSum g) := by
    intro i
    have h : (Pi.single (Sum.inl i) 1 : Fin g ⊕ Fin g → ZMod 2) =
        hyperVec g ⟨2 * i.val, by omega⟩ - ∑ l with l < i, Pi.single (Sum.inr l) 1 := by
      have h₁ : 2 * i.val ≠ 2 * g + 1 := by omega
      ext (l | l)
      · simp only [hyperVec, h₁, ↓reduceIte, Pi.sub_apply, Finset.sum_apply, Sum.elim_inl,
          Pi.single_apply, reduceCtorEq, sum_const_zero, sub_zero, Sum.inl.injEq, Fin.ext_iff]
        split_ifs <;> first | omega | rfl
      · simp only [hyperVec, h₁, ↓reduceIte, Pi.sub_apply, Finset.sum_apply, Sum.elim_inr,
          Pi.single_apply, reduceCtorEq, Sum.inr.injEq, sum_ite_eq, mem_filter, mem_univ, true_and,
          Fin.lt_def]
        split_ifs <;> first | omega | decide
    rw [h]
    exact sub_mem (hyperVec_mem_range _) (sum_mem fun l _ => hinr l)
  have hx : x ∈ LinearMap.range (hyperSum g) := by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    rcases i with i | i
    · exact hinl i
    · exact hinr i
  -- the base index has `η_{2g+1} = 0`, so it can be used to make `T` even
  obtain ⟨T, rfl⟩ := hx
  refine ⟨T + Pi.single (Fin.last _) (∑ j, T j), ?_, ?_⟩
  · simp only [mem_even, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte]
    exact CharTwo.add_self_eq_zero _
  · have h0 : hyperVec g (Fin.last _) = 0 := by simp [hyperVec]
    rw [map_add, hyperSum, Fintype.linearCombination_apply_single, h0, smul_zero, add_zero]

/-- The whole system sums to `0`: its sum is orthogonal to every vector. -/
private lemma hyperSum_one : hyperSum g 1 = 0 := by
  have h1 : (1 : Fin (2 * g + 2) → ZMod 2) ∈ evenSubsets g := by
    simp only [mem_even, Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination (g + 1 : ZMod 2) * z2_two
  have horth : ∀ y, sympl g (hyperSum g 1) y = 0 := by
    intro y
    obtain ⟨T, hT, rfl⟩ := exists_hyperSum_eq y
    rw [sympl_hyperSum h1 hT]
    simpa using mem_even.1 hT
  ext (i | i)
  · simpa [sympl_apply, Pi.single_apply] using horth (Pi.single (Sum.inr i) 1)
  · simpa [sympl_apply, Pi.single_apply] using horth (Pi.single (Sum.inl i) 1)

/-- For even `T`, `∑_{j ∈ T} η_j = 0` if and only if `T` is empty or the full set. -/
theorem hyperSum_eq_zero_iff {T : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) :
    hyperSum g T = 0 ↔ T ∈ Submodule.span (ZMod 2) {(1 : Fin (2 * g + 2) → ZMod 2)} := by
  constructor
  · intro h
    -- `T` is orthogonal to every pair `{0, j}`, so it is constant
    refine Submodule.mem_span_singleton.2 ⟨T 0, ?_⟩
    ext j
    have hpair : (Pi.single 0 1 + Pi.single j 1 : Fin (2 * g + 2) → ZMod 2) ∈ evenSubsets g := by
      simp [mem_even, sum_add_distrib, CharTwo.add_self_eq_zero]
    have hzero := sympl_hyperSum hT hpair
    rw [h, map_zero, LinearMap.zero_apply] at hzero
    simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte] at hzero
    simpa using CharTwo.add_eq_zero.1 hzero.symm
  · intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [map_smul, hyperSum_one, smul_zero]

/-- `χ_S` depends only on the partition `{S, Sᶜ}`. -/
theorem hyperChar_compl (S : Finset (Fin (2 * g + 2))) : hyperChar Sᶜ = hyperChar S := by
  have h : hyperSum g (ind Sᶜ) + hyperSum g (ind S) = 0 := by
    rw [← map_add, ← hyperSum_one]
    congr 1
    ext j
    by_cases hj : j ∈ S <;> simp [ind, hj]
  rw [hyperChar_eq, hyperChar_eq, map_add, map_add, pi_add_eq_zero.1 h]

/-- Two sets with `g+1` elements give the same characteristic exactly when they are equal or
complementary. -/
theorem hyperChar_eq_iff {S S' : Finset (Fin (2 * g + 2))} (hS : #S = g + 1) (hS' : #S' = g + 1) :
    hyperChar S = hyperChar S' ↔ S' = S ∨ S' = Sᶜ := by
  rw [hyperChar_eq, hyperChar_eq, map_add, map_add, add_left_inj, ← pi_add_eq_zero, ← map_add,
    hyperSum_eq_zero_iff (ind_add_ind_mem (hS.trans hS'.symm)), Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hj : ∀ j, c = ind S j + ind S' j := fun j => by simpa using congrFun hc j
    rcases z2_cases c with rfl | rfl
    · left
      ext j
      have h := hj j
      by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ S' <;>
        simp only [ind, h1, h2, ↓reduceIte] at h ⊢ <;> revert h <;> decide
    · right
      ext j
      have h := hj j
      by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ S' <;>
        simp only [ind, h1, h2, ↓reduceIte, mem_compl] at h ⊢ <;> revert h <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by ext j; simp [CharTwo.add_self_eq_zero]⟩
    · exact ⟨1, by ext j; by_cases hj : j ∈ S <;> simp [ind, hj]⟩

/-- There are `binomial(2g+1, g)` admissible characteristics. -/
theorem card_admissible (g : ℕ) :
    #((univ.powersetCard (g + 1) : Finset (Finset (Fin (2 * g + 2)))).image hyperChar) =
      (2 * g + 1).choose g := by
  set P : Finset (Finset (Fin (2 * g + 2))) := univ.powersetCard (g + 1) with hP
  have hmem : ∀ S, S ∈ P ↔ #S = g + 1 := fun S => by simp [hP]
  -- every fibre of `S ↦ χ_S` is a pair `{S, Sᶜ}`
  have hfib : ∀ x ∈ P.image hyperChar, #{S ∈ P | hyperChar S = x} = 2 := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hx
    rw [hmem] at hS
    have hSc : #Sᶜ = g + 1 := by rw [card_compl, Fintype.card_fin, hS]; omega
    have hne : S ≠ Sᶜ := fun h => by
      have h0 := congrArg (0 ∈ ·) h
      simp at h0
    refine (congrArg card ?_).trans (card_pair hne)
    ext S'
    rw [mem_filter, hmem, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hS', h⟩
      exact (hyperChar_eq_iff hS hS').1 h.symm
    · rintro (rfl | rfl)
      · exact ⟨hS, rfl⟩
      · exact ⟨hSc, hyperChar_compl S⟩
  have hcard : #P = #(P.image hyperChar) * 2 := by
    rw [card_eq_sum_card_image hyperChar P, sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hchoose : #P = (2 * g + 1).choose g * 2 := by
    rw [hP, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_succ_succ' (2 * g + 1) g,
      ← Nat.choose_symm_half, mul_two]
  omega

end EffectiveUniformMM
