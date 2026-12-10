/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.Theta
public import Mathlib.Data.ZMod.Basic

/-!
# The `𝔽₂`-symplectic core of automatic irreducibility

Let `E ⊂ 𝔽₂^{2g+2}` be the space of even subsets of `{1, …, 2g+2}`. With the pairing
`⟨T, T'⟩ = |T ∩ T'| mod 2` and the quotient by the full set, `E` is the symplectic space of
`2`-torsion points of a hyperelliptic Jacobian of genus `g`. A subset `S` with `|S| = g+1` is an
admissible even theta characteristic, with quadratic form `Q_S(T) = |T|/2 + |T ∩ S| mod 2`.

A product decomposition of the principally polarised abelian variety gives an orthogonal splitting
`E₁ + E₂ = E`, `E₁ ∩ E₂ = {∅, everything}`, and `S` restricts to theta characteristics on the two
factors, odd exactly when the Gauss sum of `Q_S` over `E_i` is negative. The theorem finds an
admissible `S` that is odd on both factors, so its theta-null vanishes.
-/

@[expose] public section

namespace EffectiveUniformMM

open Finset

/-- The even subsets of `{1, …, 2g+2}`, as vectors over `𝔽₂` with coordinate sum `0`. -/
def evenSubsets (g : ℕ) : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2) where
  carrier := {T | ∑ i, T i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro S T hS hT
    simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib] at *
    rw [hS, hT, add_zero]
  smul_mem' := by
    intro c T hT
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← mul_sum] at *
    rw [hT, mul_zero]

/-- The exponent `Q_S(T) = |T|/2 + |T ∩ S|` of the quadratic form of the characteristic `S`. -/
def charForm {g : ℕ} (S : Finset (Fin (2 * g + 2))) (T : Fin (2 * g + 2) → ZMod 2) : ℕ :=
  #{i | T i ≠ 0} / 2 + #{i ∈ S | T i ≠ 0}

open Classical in
/-- The Gauss sum `∑_{T ∈ V} (-1)^{Q_S(T)}`. It is negative exactly when the characteristic that `S`
induces on `V` is odd (Arf invariant `1`). -/
noncomputable def gaussSum {g : ℕ} (S : Finset (Fin (2 * g + 2)))
    (V : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)) : ℤ :=
  ∑ T with T ∈ V, (-1) ^ charForm S T

/-! ### Signs and the product formula for the quadratic form -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- The sign `(-1)^a` of `a ∈ 𝔽₂` turns sums into products. -/
private lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  have hadd : ∀ a b : ZMod 2, (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by decide
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, hadd, ih]

/-- A sign that is positive equals `1`. -/
private lemma sign_eq_one_of_mul_pos {n : ℕ} {x : ℤ} (hx : 0 < x) (h : 0 < (-1) ^ n * x) :
    (-1 : ℤ) ^ n = 1 := by
  rcases neg_one_pow_eq_or ℤ n with hn | hn
  · exact hn
  · rw [hn] at h; linarith

private lemma mem_evenSubsets {g : ℕ} {T : Fin (2 * g + 2) → ZMod 2} :
    T ∈ evenSubsets g ↔ ∑ i, T i = 0 := Iff.rfl

/-- An even vector has a support of even size. -/
private lemma even_card_support {g : ℕ} {T : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) :
    Even #{i | T i ≠ 0} := by
  have hsum : ∑ i, T i = (#{i | T i ≠ 0} : ZMod 2) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases zmod2_cases (T i) with h | h <;> simp [h]
  rw [mem_evenSubsets, hsum] at hT
  exact (ZMod.natCast_eq_zero_iff_even).1 hT

/-- On even vectors the sign `(-1)^{Q_S(T)}` is a product over the coordinates: each `i ∈ T`
contributes `√-1`, with a minus sign when `i ∈ S`. -/
private lemma sign_charForm {g : ℕ} (S : Finset (Fin (2 * g + 2))) {T : Fin (2 * g + 2) → ZMod 2}
    (hT : T ∈ evenSubsets g) :
    (((-1) ^ charForm S T : ℤ) : ℂ) =
      ∏ i, if T i = 0 then 1 else if i ∈ S then -Complex.I else Complex.I := by
  obtain ⟨k, hk⟩ := even_card_support hT
  have h₁ : ∏ i, (if T i ≠ 0 then Complex.I else 1) = (-1) ^ (#{i | T i ≠ 0} / 2) := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, hk, ← two_mul, pow_mul, Complex.I_sq,
      Nat.mul_div_cancel_left _ two_pos]
  have h₂ : ∏ i, (if i ∈ S ∧ T i ≠ 0 then (-1 : ℂ) else 1) = (-1) ^ #{i ∈ S | T i ≠ 0} := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2
    ext i; simp
  rw [charForm, pow_add]
  push_cast
  rw [← h₁, ← h₂, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : T i = 0 <;> by_cases hi : i ∈ S <;> simp [h, hi]

/-- **Polarisation**: `Q_S(T + T') = Q_S(T) + Q_S(T') + ⟨T, T'⟩` on even vectors. -/
private lemma sign_charForm_add {g : ℕ} (S : Finset (Fin (2 * g + 2)))
    {T T' : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) (hT' : T' ∈ evenSubsets g) :
    (-1 : ℤ) ^ charForm S (T + T') =
      (-1) ^ charForm S T * (-1) ^ charForm S T' * (-1) ^ (T ⬝ᵥ T').val := by
  rw [← Int.cast_inj (α := ℂ), Int.cast_mul, Int.cast_mul, sign_charForm S (add_mem hT hT'),
    sign_charForm S hT, sign_charForm S hT', dotProduct, sign_sum, Int.cast_prod,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hv : (1 : ZMod 2).val = 1 := by decide
  rw [Pi.add_apply]
  rcases zmod2_cases (T i) with h | h <;> rcases zmod2_cases (T' i) with h' | h' <;>
    by_cases hi : i ∈ S <;> simp [h, h', hi, h11, hv]

/-- **Change of characteristic**: if `S' = S + X`, then `Q_{S'}(T) = Q_S(T) + ⟨T, X⟩`. -/
private lemma sign_charForm_shift {g : ℕ} {S S' : Finset (Fin (2 * g + 2))}
    {T X : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g)
    (hX : ∀ i, (if i ∈ S' then 1 else 0 : ZMod 2) = (if i ∈ S then 1 else 0) + X i) :
    (-1 : ℤ) ^ charForm S' T = (-1) ^ charForm S T * (-1) ^ (T ⬝ᵥ X).val := by
  rw [← Int.cast_inj (α := ℂ), Int.cast_mul, sign_charForm S' hT, sign_charForm S hT, dotProduct,
    sign_sum, Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hv : (1 : ZMod 2).val = 1 := by decide
  have hXi := hX i
  rcases zmod2_cases (T i) with h | h <;> rcases zmod2_cases (X i) with h' | h' <;>
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all

/-! ### Gauss sums -/

/-- Changing `S` by `X₁ + X₂`, with `X₁ ∈ E` and `X₂` orthogonal to `E`, multiplies the Gauss sum
over `E` by the sign `(-1)^{Q_S(X₁)}`. -/
private lemma gaussSum_shift {g : ℕ} {E : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)}
    (hE : E ≤ evenSubsets g) {S S' : Finset (Fin (2 * g + 2))} {X₁ X₂ : Fin (2 * g + 2) → ZMod 2}
    (hX₁ : X₁ ∈ E) (hX₂ : ∀ T ∈ E, T ⬝ᵥ X₂ = 0)
    (hX : ∀ i, (if i ∈ S' then 1 else 0 : ZMod 2) = (if i ∈ S then 1 else 0) + (X₁ + X₂) i) :
    gaussSum S' E = (-1) ^ charForm S X₁ * gaussSum S E := by
  classical
  have hre : gaussSum S E = ∑ T with T ∈ E, (-1) ^ charForm S (T + X₁) := by
    refine (sum_equiv (Equiv.addRight X₁) (fun T => ?_) fun T _ => ?_).symm
    · simp [E.add_mem_iff_left hX₁]
    · simp
  rw [hre, mul_sum, gaussSum]
  refine sum_congr rfl fun T hT => ?_
  have hTE : T ∈ E := (mem_filter.1 hT).2
  have hsq : (-1 : ℤ) ^ charForm S X₁ * (-1) ^ charForm S X₁ = 1 := by
    rw [← mul_pow]; simp
  rw [sign_charForm_shift (hE hTE) hX, dotProduct_add, hX₂ T hTE, add_zero,
    sign_charForm_add S (hE hTE) (hE hX₁)]
  linear_combination (-(-1 : ℤ) ^ charForm S T * (-1) ^ (T ⬝ᵥ X₁).val) * hsq

/-- **Total Gauss sum**: for `|S| = g + 1` the Gauss sum over all even vectors is `2^{g+1}`. -/
private lemma gaussSum_evenSubsets {g : ℕ} {S : Finset (Fin (2 * g + 2))} (hS : #S = g + 1) :
    gaussSum S (evenSubsets g) = 2 ^ (g + 1) := by
  classical
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hSc : #{i | i ∉ S} = g + 1 := by
    have h := card_compl S
    rw [hS, Fintype.card_fin, compl_eq_univ_sdiff, ← filter_notMem_eq_sdiff] at h
    omega
  -- the local factor, twisted by the sign `c = ±1`
  have hprod : ∀ c : ℂ, c * c = 1 →
      ∏ i, ∑ a : ZMod 2, (if a = 0 then 1 else if i ∈ S then -(c * Complex.I) else c * Complex.I)
        = (2 : ℂ) ^ (g + 1) := by
    intro c hc
    have hfac : ∀ i, ∑ a : ZMod 2,
        (if a = 0 then 1 else if i ∈ S then -(c * Complex.I) else c * Complex.I)
          = if i ∈ S then 1 - c * Complex.I else 1 + c * Complex.I := by
      intro i
      rw [huniv, sum_pair (by decide)]
      by_cases hi : i ∈ S <;> simp [hi, sub_eq_add_neg]
    rw [prod_congr rfl fun i _ => hfac i, prod_ite, prod_const, prod_const, hSc,
      filter_mem_eq_inter, univ_inter, hS, ← mul_pow]
    congr 1
    linear_combination (-Complex.I ^ 2) * hc - Complex.I_sq
  -- detect even vectors by the sign of the coordinate sum
  have hdetect : ∀ T : Fin (2 * g + 2) → ZMod 2,
      (∏ i, if T i = 0 then 1 else if i ∈ S then -((1 : ℂ) * Complex.I) else 1 * Complex.I) +
      (∏ i, if T i = 0 then 1 else if i ∈ S then -((-1 : ℂ) * Complex.I) else (-1) * Complex.I)
        = if T ∈ evenSubsets g then 2 * (((-1) ^ charForm S T : ℤ) : ℂ) else 0 := by
    intro T
    have htwist : (∏ i, if T i = 0 then 1 else
        if i ∈ S then -((-1 : ℂ) * Complex.I) else (-1) * Complex.I) =
        (((-1) ^ (∑ i, T i).val : ℤ) : ℂ) *
          ∏ i, if T i = 0 then 1 else if i ∈ S then -((1 : ℂ) * Complex.I) else 1 * Complex.I := by
      rw [sign_sum, Int.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hv : (1 : ZMod 2).val = 1 := by decide
      rcases zmod2_cases (T i) with h | h <;> by_cases hi : i ∈ S <;> simp [h, hi, hv]
    rw [htwist]
    split_ifs with hT
    · rw [mem_evenSubsets.1 hT, sign_charForm S hT]
      simp [two_mul]
    · have h1 : ∑ i, T i = 1 := (zmod2_cases _).resolve_left hT
      have hv : (1 : ZMod 2).val = 1 := by decide
      rw [h1, hv]
      simp
  have key : (2 : ℂ) * (gaussSum S (evenSubsets g) : ℂ) = 2 * 2 ^ (g + 1) := by
    have hplus := hprod 1 (by norm_num)
    have hminus := hprod (-1) (by norm_num)
    rw [prod_univ_sum, Fintype.piFinset_univ] at hplus hminus
    rw [gaussSum, Int.cast_sum, mul_sum, sum_filter, ← sum_congr rfl fun T _ => hdetect T,
      sum_add_distrib, hplus, hminus]
    ring
  have key' := mul_left_cancel₀ two_ne_zero key
  exact_mod_cast key'

/-- **Product**: for `|S| = g + 1` the two partial Gauss sums have the same sign. -/
private lemma gaussSum_mul_pos {g : ℕ} {E₁ E₂ : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)}
    (hsup : E₁ ⊔ E₂ = evenSubsets g) (horth : ∀ T₁ ∈ E₁, ∀ T₂ ∈ E₂, T₁ ⬝ᵥ T₂ = 0)
    {S : Finset (Fin (2 * g + 2))} (hS : #S = g + 1) :
    0 < gaussSum S E₁ * gaussSum S E₂ := by
  classical
  have hE₁ : E₁ ≤ evenSubsets g := hsup ▸ le_sup_left
  have hE₂ : E₂ ≤ evenSubsets g := hsup ▸ le_sup_right
  set A : Finset (Fin (2 * g + 2) → ZMod 2) := {T | T ∈ E₁} with hA
  set B : Finset (Fin (2 * g + 2) → ZMod 2) := {T | T ∈ E₂} with hB
  have hmem : ∀ p : (Fin (2 * g + 2) → ZMod 2) × (Fin (2 * g + 2) → ZMod 2),
      p ∈ A ×ˢ B ↔ p.1 ∈ E₁ ∧ p.2 ∈ E₂ := fun p => by simp [hA, hB]
  -- all fibres of the addition map `E₁ × E₂ → E` have the same size
  have hfib : ∀ T ∈ evenSubsets g,
      #{p ∈ A ×ˢ B | p.1 + p.2 = T} = #{p ∈ A ×ˢ B | p.1 + p.2 = 0} := by
    intro T hT
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ hT)
    refine card_nbij' (fun p => p - (t₁, t₂)) (fun p => p + (t₁, t₂)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, hmem, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at hp ⊢
      refine ⟨⟨sub_mem hp.1.1 ht₁, sub_mem hp.1.2 ht₂⟩, ?_⟩
      rw [sub_add_sub_comm, hp.2, sub_self]
    · intro p hp
      simp only [coe_filter, hmem, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp ⊢
      refine ⟨⟨add_mem hp.1.1 ht₁, add_mem hp.1.2 ht₂⟩, ?_⟩
      rw [add_add_add_comm, hp.2, zero_add]
    · intro p _; simp
    · intro p _; simp
  have hprod : gaussSum S E₁ * gaussSum S E₂ =
      #{p ∈ A ×ˢ B | p.1 + p.2 = 0} * gaussSum S (evenSubsets g) := by
    have h1 : gaussSum S E₁ * gaussSum S E₂ = ∑ p ∈ A ×ˢ B, (-1) ^ charForm S (p.1 + p.2) := by
      rw [gaussSum, gaussSum, sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp₁, hp₂⟩ := (hmem p).1 hp
      rw [sign_charForm_add S (hE₁ hp₁) (hE₂ hp₂), horth _ hp₁ _ hp₂]
      simp
    have hmaps : ∀ p ∈ A ×ˢ B,
        p.1 + p.2 ∈ ({T | T ∈ evenSubsets g} : Finset (Fin (2 * g + 2) → ZMod 2)) := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := (hmem p).1 hp
      exact mem_filter.2 ⟨mem_univ _, add_mem (hE₁ hp₁) (hE₂ hp₂)⟩
    rw [h1, ← sum_fiberwise_of_maps_to hmaps, gaussSum, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [← hfib T (mem_filter.1 hT).2, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  rw [hprod, gaussSum_evenSubsets hS]
  have hpos : 0 < #{p ∈ A ×ˢ B | p.1 + p.2 = 0} :=
    card_pos.2 ⟨0, mem_filter.2 ⟨(hmem 0).2 ⟨E₁.zero_mem, E₂.zero_mem⟩, by simp⟩⟩
  positivity

/-! ### The combinatorial argument -/

/-- The two-element subset `{a, b}`, as a vector. -/
local notation "pair" a:max b:max => (Pi.single a 1 + Pi.single b 1 : Fin _ → ZMod 2)

/-- Adding two new elements `p ≠ q` to `R` adds the vector of `{p, q}` to its indicator. -/
private lemma indicator_insert_insert {g : ℕ} {R : Finset (Fin (2 * g + 2))}
    {p q : Fin (2 * g + 2)} (hpq : p ≠ q) (hp : p ∉ R) (hq : q ∉ R) (i : Fin (2 * g + 2)) :
    (if i ∈ insert p (insert q R) then 1 else 0 : ZMod 2) =
      (if i ∈ R then 1 else 0) + (pair p q) i := by
  by_cases hip : i = p
  · subst hip; simp [hp, hpq]
  by_cases hiq : i = q
  · subst hiq; simp [hq, hip]
  simp [hip, hiq]

/-- If all Gauss sums over `E₁` are positive, then the `E₁`-components `x`, `y` of two disjoint
pairs `{b, c}`, `{a, d}` are orthogonal. -/
private lemma dotProduct_components_eq_zero {g : ℕ} (hg : 2 ≤ g)
    {E₁ E₂ : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)} (hE₁ : E₁ ≤ evenSubsets g)
    (horth : ∀ T₁ ∈ E₁, ∀ T₂ ∈ E₂, T₁ ⬝ᵥ T₂ = 0)
    (hpos : ∀ S : Finset (Fin (2 * g + 2)), #S = g + 1 → 0 < gaussSum S E₁)
    {a b c d : Fin (2 * g + 2)} (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {x x' y y' : Fin (2 * g + 2) → ZMod 2}
    (hx : x ∈ E₁) (hx' : x' ∈ E₂) (hy : y ∈ E₁) (hy' : y' ∈ E₂)
    (hxx : x + x' = pair b c) (hyy : y + y' = pair a d) : x ⬝ᵥ y = 0 := by
  classical
  -- a set `R` of size `g - 1` avoiding `a, b, c, d`
  obtain ⟨R, hR, hRcard⟩ : ∃ R ⊆ ({a, b, c, d} : Finset (Fin (2 * g + 2)))ᶜ, #R = g - 1 := by
    refine exists_subset_card_eq ?_
    have h4 : #({a, b, c, d} : Finset (Fin (2 * g + 2))) ≤ 4 := card_le_four
    rw [card_compl, Fintype.card_fin]
    omega
  have hnot : ∀ i ∈ ({a, b, c, d} : Finset (Fin (2 * g + 2))), i ∉ R := fun i hi hiR =>
    (mem_compl.1 (hR hiR)) hi
  have ha := hnot a (by simp)
  have hb := hnot b (by simp)
  have hc := hnot c (by simp)
  have hd := hnot d (by simp)
  have hcard : ∀ i j, i ≠ j → i ∉ R → j ∉ R → #(insert i (insert j R)) = g + 1 := by
    intro i j hij hi hj
    rw [card_insert_of_notMem (by simp [hij, hi]), card_insert_of_notMem hj, hRcard]
    omega
  -- shifting `S₀ = R ∪ {a, b}` to a set of the same size gives a positive sign
  have hshift : ∀ S' : Finset (Fin (2 * g + 2)), #S' = g + 1 → ∀ z ∈ E₁, ∀ z' ∈ E₂,
      (∀ i, (if i ∈ S' then 1 else 0 : ZMod 2) =
        (if i ∈ insert a (insert b R) then 1 else 0) + (z + z') i) →
      (-1 : ℤ) ^ charForm (insert a (insert b R)) z = 1 := by
    intro S' hS' z hz z' hz' h
    have hG := gaussSum_shift hE₁ hz (fun T hT => horth T hT z' hz') h
    exact sign_eq_one_of_mul_pos (hpos _ (hcard a b hab ha hb)) (hG ▸ hpos S' hS')
  have htwo (p i : Fin (2 * g + 2)) :=
    zmod2_add_self ((Pi.single p 1 : Fin (2 * g + 2) → ZMod 2) i)
  have hqx := hshift _ (hcard a c hac ha hc) x hx x' hx' (by
    intro i
    rw [hxx, indicator_insert_insert hac ha hc, indicator_insert_insert hab ha hb]
    simp only [Pi.add_apply]
    linear_combination -htwo b i)
  have hqy := hshift _ (hcard b d hbd hb hd) y hy y' hy' (by
    intro i
    rw [hyy, indicator_insert_insert hbd hb hd, indicator_insert_insert hab ha hb]
    simp only [Pi.add_apply]
    linear_combination -htwo a i)
  have hqxy := hshift _ (hcard c d hcd hc hd) (x + y) (add_mem hx hy) (x' + y')
    (add_mem hx' hy') (by
    intro i
    rw [add_add_add_comm, hxx, hyy, indicator_insert_insert hcd hc hd,
      indicator_insert_insert hab ha hb]
    simp only [Pi.add_apply]
    linear_combination -htwo a i - htwo b i)
  rw [sign_charForm_add _ (hE₁ hx) (hE₁ hy), hqx, hqy, one_mul, one_mul] at hqxy
  refine (zmod2_cases _).resolve_right fun h => ?_
  rw [h] at hqxy
  exact absurd hqxy (by decide)

/-- If the `E₁`-components `w b` of the pairs `{0, b}` are pairwise orthogonal, then `E₁` is spanned
by the all-ones vector. -/
private lemma le_span_one {g : ℕ} {E₁ E₂ : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)}
    (hE₁ : E₁ ≤ evenSubsets g) (horth : ∀ T₁ ∈ E₁, ∀ T₂ ∈ E₂, T₁ ⬝ᵥ T₂ = 0)
    {w w' : Fin (2 * g + 2) → Fin (2 * g + 2) → ZMod 2} (hw : ∀ j, w j ∈ E₁) (hw' : ∀ j, w' j ∈ E₂)
    (hww : ∀ j, w j + w' j = pair 0 j)
    (hzero : ∀ b c, b ≠ 0 → c ≠ 0 → b ≠ c → w b ⬝ᵥ w c = 0) :
    E₁ ≤ Submodule.span (ZMod 2) {1} := by
  -- every `w c` is also orthogonal to itself
  have hself : ∀ c, w c ⬝ᵥ w c = 0 := by
    intro c
    have hsq : ∀ a : ZMod 2, a * a = a := by decide
    rw [dotProduct, sum_congr rfl fun i _ => hsq (w c i)]
    exact mem_evenSubsets.1 (hE₁ (hw c))
  intro v hv
  -- an even `v` is the sum of the pairs `{0, j}` over `j ∈ v`
  have hexp : v = ∑ j ∈ univ.erase 0, v j • (w j + w' j) := by
    have hsum : v 0 + ∑ j ∈ univ.erase 0, v j = 0 :=
      (add_sum_erase univ v (mem_univ 0)).trans (mem_evenSubsets.1 (hE₁ hv))
    ext i
    simp only [hww, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
    by_cases hi : i = 0
    · simpa [hi] using CharTwo.add_eq_zero.1 hsum
    · simp [hi]
  have hconst : ∀ c, v c = v 0 := by
    intro c
    by_cases hc : c = 0
    · rw [hc]
    have h1 : v ⬝ᵥ w c = 0 := by
      rw [hexp, sum_dotProduct]
      refine sum_eq_zero fun j hj => ?_
      have hj0 : j ≠ 0 := (mem_erase.1 hj).1
      have hjc : w j ⬝ᵥ w c = 0 := by
        by_cases h : j = c
        · rw [h, hself]
        · exact hzero j c hj0 hc h
      rw [smul_dotProduct, add_dotProduct, hjc, dotProduct_comm, horth _ (hw c) _ (hw' j), add_zero,
        smul_zero]
    have h2 : v ⬝ᵥ (w c + w' c) = 0 := by rw [dotProduct_add, h1, horth v hv _ (hw' c), add_zero]
    rw [hww, dotProduct_add, dotProduct_single_one, dotProduct_single_one] at h2
    exact (CharTwo.add_eq_zero.1 h2).symm
  refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
  ext i
  simp [hconst i]

/-- **Automatic irreducibility, `𝔽₂` core.** Let `g ≥ 2`, and let `E₁, E₂` be an orthogonal
splitting of the even subsets of `{1, …, 2g+2}` modulo the full set, with both parts nontrivial.
Then some `S` with `|S| = g+1` is odd on both parts. -/
theorem exists_balanced_odd_odd {g : ℕ} (hg : 2 ≤ g)
    (E₁ E₂ : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2))
    (hsup : E₁ ⊔ E₂ = evenSubsets g) (hinf : E₁ ⊓ E₂ = Submodule.span (ZMod 2) {1})
    (horth : ∀ T₁ ∈ E₁, ∀ T₂ ∈ E₂, ∑ i, T₁ i * T₂ i = 0)
    (h₁ : E₁ ≠ Submodule.span (ZMod 2) {1}) (h₂ : E₂ ≠ Submodule.span (ZMod 2) {1}) :
    ∃ S : Finset (Fin (2 * g + 2)), #S = g + 1 ∧ gaussSum S E₁ < 0 ∧ gaussSum S E₂ < 0 := by
  have hE₁ : E₁ ≤ evenSubsets g := hsup ▸ le_sup_left
  have hE₂ : E₂ ≤ evenSubsets g := hsup ▸ le_sup_right
  replace horth : ∀ T₁ ∈ E₁, ∀ T₂ ∈ E₂, T₁ ⬝ᵥ T₂ = 0 := horth
  have horth' : ∀ T₂ ∈ E₂, ∀ T₁ ∈ E₁, T₂ ⬝ᵥ T₁ = 0 := fun T₂ h₂ T₁ h₁ => by
    rw [dotProduct_comm]; exact horth T₁ h₁ T₂ h₂
  by_contra! hcon
  -- if no `S` works, then all Gauss sums over `E₁` are positive
  have hpos : ∀ S : Finset (Fin (2 * g + 2)), #S = g + 1 → 0 < gaussSum S E₁ := by
    intro S hS
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (gaussSum_mul_pos hsup horth hS) with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 (hcon S hS h.1))
  -- split each pair `{0, j}` as `w j + w' j`
  have hsplit : ∀ j : Fin (2 * g + 2), ∃ x ∈ E₁, ∃ x' ∈ E₂, x + x' = pair 0 j := by
    intro j
    refine Submodule.mem_sup.1 (hsup ▸ mem_evenSubsets.2 ?_)
    simp [sum_add_distrib, zmod2_add_self]
  choose w hw w' hw' hww using hsplit
  -- the products `⟨w b, w d⟩` do not depend on `b`
  have hindep : ∀ b c d, b ≠ 0 → c ≠ 0 → b ≠ d → c ≠ d → w b ⬝ᵥ w d = w c ⬝ᵥ w d := by
    intro b c d hb hc hbd hcd
    have h := dotProduct_components_eq_zero hg hE₁ horth hpos hb.symm hc.symm hbd hcd
      (add_mem (hw b) (hw c)) (add_mem (hw' b) (hw' c)) (hw d) (hw' d)
      (by rw [add_add_add_comm, hww, hww, add_add_add_comm, ← Pi.single_add, zmod2_add_self,
            Pi.single_zero, zero_add]) (hww d)
    rw [add_dotProduct] at h
    exact CharTwo.add_eq_zero.1 h
  -- hence they are all equal to one constant `l`
  obtain ⟨l, hl⟩ : ∃ l, ∀ b c, b ≠ 0 → c ≠ 0 → b ≠ c → w b ⬝ᵥ w c = l := by
    have h10 : (⟨1, by omega⟩ : Fin (2 * g + 2)) ≠ 0 := by simp
    have h20 : (⟨2, by omega⟩ : Fin (2 * g + 2)) ≠ 0 := by simp
    have h12 : (⟨1, by omega⟩ : Fin (2 * g + 2)) ≠ ⟨2, by omega⟩ := by simp
    generalize (⟨1, by omega⟩ : Fin (2 * g + 2)) = p at h10 h12
    generalize (⟨2, by omega⟩ : Fin (2 * g + 2)) = q at h20 h12
    have hq : ∀ b, b ≠ 0 → b ≠ q → w b ⬝ᵥ w q = w p ⬝ᵥ w q := fun b hb hbq =>
      hindep b p q hb h10 hbq h12
    refine ⟨w p ⬝ᵥ w q, fun b c hb hc hbc => ?_⟩
    by_cases hcq : c = q
    · rw [hcq]; exact hq b hb (hcq ▸ hbc)
    · rw [hindep b q c hb h20 hbc (Ne.symm hcq), dotProduct_comm]; exact hq c hc hcq
  have hone : Submodule.span (ZMod 2) {1} ≤ E₁ ∧ Submodule.span (ZMod 2) {1} ≤ E₂ :=
    ⟨hinf ▸ inf_le_left, hinf ▸ inf_le_right⟩
  rcases zmod2_cases l with rfl | rfl
  · -- the components in `E₁` are pairwise orthogonal, so `E₁` is trivial
    exact h₁ (le_antisymm (le_span_one hE₁ horth hw hw' hww hl) hone.1)
  · -- the components in `E₂` are pairwise orthogonal, so `E₂` is trivial
    refine h₂ (le_antisymm (le_span_one hE₂ horth' hw' hw
      (fun j => (add_comm _ _).trans (hww j)) fun b c hb hc hbc => ?_) hone.2)
    have hbc1 : (w b + w' b) ⬝ᵥ (w c + w' c) = 1 := by
      rw [hww, hww]
      simp [dotProduct_add, hb, hc, hbc]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hl b c hb hc hbc, horth _ (hw b) _ (hw' c),
      horth' _ (hw' b) _ (hw c), add_zero, zero_add] at hbc1
    exact left_eq_add.1 hbc1.symm

end EffectiveUniformMM
