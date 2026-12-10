/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.AutoIrred.Hyperelliptic
public import EffectiveUniformMM.AutoIrred.ThetaNull
public import EffectiveUniformMM.Theta.Transformation

/-!
# Reducible period matrices have a vanishing admissible theta-null

If `τ ∈ ℍ_g` is equivalent under `Sp_{2g}(ℤ)` to a block-diagonal matrix `diag(τ₁, τ₂)` with blocks
of positive size, then `θ[χ_S](0, τ) = 0` for some admissible even characteristic `χ_S`,
`|S| = g+1`, of the standard hyperelliptic system. So a period matrix at which all admissible
theta-nulls are nonzero is irreducible.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Finset

variable {g₁ g₂ : ℕ}

/-- The component of a characteristic of genus `g₁ + g₂` on the first factor. -/
def firstBlock (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) : Fin g₁ ⊕ Fin g₁ → ZMod 2 :=
  Sum.elim (fun i => x (Sum.inl (Fin.castAdd g₂ i))) (fun i => x (Sum.inr (Fin.castAdd g₂ i)))

/-- The component of a characteristic of genus `g₁ + g₂` on the second factor. -/
def secondBlock (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) : Fin g₂ ⊕ Fin g₂ → ZMod 2 :=
  Sum.elim (fun i => x (Sum.inl (Fin.natAdd g₁ i))) (fun i => x (Sum.inr (Fin.natAdd g₁ i)))

private lemma firstBlock_add (x y : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    firstBlock (x + y) = firstBlock x + firstBlock y := by
  funext i
  cases i <;> rfl

private lemma firstBlock_smul (c : ZMod 2) (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    firstBlock (c • x) = c • firstBlock x := by
  funext i
  cases i <;> rfl

private lemma secondBlock_add (x y : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    secondBlock (x + y) = secondBlock x + secondBlock y := by
  funext i
  cases i <;> rfl

private lemma secondBlock_smul (c : ZMod 2) (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    secondBlock (c • x) = c • secondBlock x := by
  funext i
  cases i <;> rfl

/-- The even sets `T` for which the linear image of `∑_{j ∈ T} η_j` under `γ` lies in the first
factor. -/
def splitFirst (γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ) :
    Submodule (ZMod 2) (Fin (2 * (g₁ + g₂) + 2) → ZMod 2) where
  carrier := {T | T ∈ evenSubsets (g₁ + g₂) ∧
    secondBlock (charLinear γ (hyperSum (g₁ + g₂) T)) = 0}
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    rw [map_zero, map_zero]
    funext i
    cases i <;> rfl
  add_mem' := by
    rintro T T' ⟨hT, hT₀⟩ ⟨hT', hT₀'⟩
    refine ⟨add_mem hT hT', ?_⟩
    rw [map_add, map_add, secondBlock_add, hT₀, hT₀', add_zero]
  smul_mem' := by
    rintro c T ⟨hT, hT₀⟩
    refine ⟨Submodule.smul_mem _ c hT, ?_⟩
    rw [map_smul, map_smul, secondBlock_smul, hT₀, smul_zero]

/-- The even sets `T` for which the linear image of `∑_{j ∈ T} η_j` under `γ` lies in the second
factor. -/
def splitSecond (γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ) :
    Submodule (ZMod 2) (Fin (2 * (g₁ + g₂) + 2) → ZMod 2) where
  carrier := {T | T ∈ evenSubsets (g₁ + g₂) ∧
    firstBlock (charLinear γ (hyperSum (g₁ + g₂) T)) = 0}
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    rw [map_zero, map_zero]
    funext i
    cases i <;> rfl
  add_mem' := by
    rintro T T' ⟨hT, hT₀⟩ ⟨hT', hT₀'⟩
    refine ⟨add_mem hT hT', ?_⟩
    rw [map_add, map_add, firstBlock_add, hT₀, hT₀', add_zero]
  smul_mem' := by
    rintro c T ⟨hT, hT₀⟩
    refine ⟨Submodule.smul_mem _ c hT, ?_⟩
    rw [map_smul, map_smul, firstBlock_smul, hT₀, smul_zero]

/-! ### The two blocks of a characteristic -/

/-- A characteristic is determined by its two blocks. -/
private lemma blocks_ext {x y : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2}
    (h₁ : firstBlock x = firstBlock y) (h₂ : secondBlock x = secondBlock y) : x = y := by
  funext i
  rcases i with i | i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h₁ (Sum.inl j)
    · exact congrFun h₂ (Sum.inl j)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h₁ (Sum.inr j)
    · exact congrFun h₂ (Sum.inr j)

/-- Any two blocks occur together. -/
private lemma exists_blocks (u : Fin g₁ ⊕ Fin g₁ → ZMod 2) (v : Fin g₂ ⊕ Fin g₂ → ZMod 2) :
    ∃ x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2, firstBlock x = u ∧ secondBlock x = v := by
  refine ⟨Sum.elim (Fin.append (u ∘ Sum.inl) (v ∘ Sum.inl))
    (Fin.append (u ∘ Sum.inr) (v ∘ Sum.inr)), ?_, ?_⟩ <;>
  · funext i
    cases i <;> simp [firstBlock, secondBlock]

/-- The parity is the sum of the parities of the blocks. -/
private lemma charParity_blocks (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    charParity x = charParity (firstBlock x) + charParity (secondBlock x) := by
  simp only [charParity, Fin.sum_univ_add, firstBlock, secondBlock, Sum.elim_inl, Sum.elim_inr]

/-! ### The symplectic pairing -/

/-- The symplectic pairing `p · q' + q · p'` on `𝔽₂^{2g}`. -/
private def charPair {g : ℕ} (x y : Fin g ⊕ Fin g → ZMod 2) : ZMod 2 :=
  ∑ i, (x (Sum.inl i) * y (Sum.inr i) + x (Sum.inr i) * y (Sum.inl i))

/-- The pairing is the polarisation of the parity. -/
private lemma charParity_add {g : ℕ} (x y : Fin g ⊕ Fin g → ZMod 2) :
    charParity (x + y) = charParity x + charParity y + charPair x y := by
  simp only [charParity, charPair, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun i _ => ?_
  ring

private lemma charPair_add_left {g : ℕ} (x y z : Fin g ⊕ Fin g → ZMod 2) :
    charPair (x + y) z = charPair x z + charPair y z := by
  simp only [charPair, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The linear part of the action preserves the pairing: polarise the invariance of the parity. -/
private lemma charPair_charLinear {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (x y : Fin g ⊕ Fin g → ZMod 2) :
    charPair (charLinear γ x) (charLinear γ y) = charPair x y := by
  have hx := charParity_charAct hγ x
  have hy := charParity_charAct hγ y
  have hxy := charParity_charAct hγ (x + y)
  have h0 := charParity_charAct hγ 0
  have hz : charParity (0 : Fin g ⊕ Fin g → ZMod 2) = 0 := by simp [charParity]
  simp only [charAct, map_add, map_zero, zero_add, hz] at hx hy hxy h0
  simp only [charParity_add, charPair_add_left, h0] at hx hy hxy
  linear_combination hxy - hx - hy

/-- Vectors supported on different blocks are orthogonal. -/
private lemma charPair_eq_zero {x y : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2}
    (hx : secondBlock x = 0) (hy : firstBlock y = 0) : charPair x y = 0 := by
  have hx₁ (i : Fin g₂) : x (Sum.inl (Fin.natAdd g₁ i)) = 0 := congrFun hx (Sum.inl i)
  have hx₂ (i : Fin g₂) : x (Sum.inr (Fin.natAdd g₁ i)) = 0 := congrFun hx (Sum.inr i)
  have hy₁ (i : Fin g₁) : y (Sum.inl (Fin.castAdd g₂ i)) = 0 := congrFun hy (Sum.inl i)
  have hy₂ (i : Fin g₁) : y (Sum.inr (Fin.castAdd g₂ i)) = 0 := congrFun hy (Sum.inr i)
  simp [charPair, Fin.sum_univ_add, hx₁, hx₂, hy₁, hy₂]

/-! ### Gauss sums of the parity -/

private lemma sign_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  revert a b
  decide

private lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sign_add, ih]

private lemma sign_natCast (n : ℕ) : (-1 : ℤ) ^ n = (-1) ^ (n : ZMod 2).val := by
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- `∑_u (-1)^{parity u} = 2^h` over `𝔽₂^{2h}`. -/
private lemma sum_sign_charParity (h : ℕ) :
    ∑ u : Fin h ⊕ Fin h → ZMod 2, (-1 : ℤ) ^ (charParity u).val = 2 ^ h := by
  have hprod :
      ∑ u : Fin h → ZMod 2 × ZMod 2, ∏ i, (-1 : ℤ) ^ ((u i).1 * (u i).2).val = 2 ^ h := by
    have hone : ∑ a : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (a.1 * a.2).val = 2 := by decide
    rw [← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ : Fin h => (univ : Finset (ZMod 2 × ZMod 2)))
        (fun _ a => (-1 : ℤ) ^ (a.1 * a.2).val)]
    simp [hone]
  rw [← hprod]
  refine Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow (Fin h) (Fin h) (ZMod 2)).trans
      (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => ZMod 2) (fun _ => ZMod 2)).symm) _ _
    fun u => ?_
  rw [charParity, sign_sum]
  rfl

/-- Suppose that a linear map `φ` sends `V` onto `𝔽₂^{2h}` and that on `V` the quadratic form of `S`
is `T ↦ parity(c + φ T) + parity(c)`. Then the Gauss sum of `S` on `V` is negative exactly when `c`
is odd. -/
private lemma gaussSum_neg_iff {g h : ℕ} {S : Finset (Fin (2 * g + 2))}
    {V : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2)}
    (φ : (Fin (2 * g + 2) → ZMod 2) →+ (Fin h ⊕ Fin h → ZMod 2)) (c : Fin h ⊕ Fin h → ZMod 2)
    (hsurj : ∀ u, ∃ T ∈ V, φ T = u)
    (hform : ∀ T ∈ V, (charForm S T : ZMod 2) = charParity (c + φ T) + charParity c) :
    gaussSum S V < 0 ↔ charParity c = 1 := by
  classical
  set N : ℕ := #{T | T ∈ V ∧ φ T = 0} with hN
  have hNpos : 0 < N := card_pos.2 ⟨0, by simp⟩
  -- all fibres of `φ` on `V` have `N` elements
  have hfib (u : Fin h ⊕ Fin h → ZMod 2) : #{T | T ∈ V ∧ φ T = u} = N := by
    obtain ⟨T₀, hT₀, rfl⟩ := hsurj u
    refine card_bij' (fun T _ => T - T₀) (fun T _ => T + T₀) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      exact ⟨sub_mem hT.1 hT₀, by rw [map_sub, hT.2, sub_self]⟩
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      exact ⟨add_mem hT.1 hT₀, by rw [map_add, hT.2, zero_add]⟩
    · intro T _
      exact sub_add_cancel T T₀
    · intro T _
      exact add_sub_cancel_right T T₀
  -- sum over the fibres, then translate by `c`
  have hsum : gaussSum S V = (-1) ^ (charParity c).val * (N * 2 ^ h) := by
    calc gaussSum S V
        = ∑ T with T ∈ V, (-1 : ℤ) ^ (charParity c).val * (-1) ^ (charParity (c + φ T)).val := by
          rw [gaussSum]
          refine sum_congr (by ext; simp) fun T hT => ?_
          rw [sign_natCast, hform T (by simpa using hT), sign_add, mul_comm]
      _ = (-1 : ℤ) ^ (charParity c).val *
            ∑ u, ∑ T with T ∈ V ∧ φ T = u, (-1 : ℤ) ^ (charParity (c + φ T)).val := by
          rw [← mul_sum, ← sum_fiberwise _ φ]
          simp only [filter_filter]
      _ = (-1 : ℤ) ^ (charParity c).val * ∑ u, (N : ℤ) * (-1) ^ (charParity (c + u)).val := by
          congr 1
          refine sum_congr rfl fun u _ => ?_
          rw [← hfib u, ← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun T hT => ?_
          rw [(mem_filter.1 hT).2.2]
      _ = (-1 : ℤ) ^ (charParity c).val * (N * 2 ^ h) := by
          rw [← mul_sum, ← sum_sign_charParity h]
          congr 2
          exact Fintype.sum_equiv (Equiv.addLeft c) _ _ fun _ => rfl
  have hpos : (0 : ℤ) < N * 2 ^ h := by positivity
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (charParity c) with hc | hc
  · simp [hsum, hc, hpos.le]
  · simp [hsum, hc, hpos, ZMod.val_one]

/-! ### The splitting of the even sets -/

/-- For even `T` the quadratic form of `S` is the parity of `γ · χ_S + γ(∑_{j ∈ T} η_j)`. -/
private lemma charForm_eq_charParity {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {S : Finset (Fin (2 * g + 2))} (hS : #S = g + 1)
    {T : Fin (2 * g + 2) → ZMod 2} (hT : T ∈ evenSubsets g) :
    (charForm S T : ZMod 2) =
      charParity (charAct γ (hyperChar S) + charLinear γ (hyperSum g T)) := by
  rw [← charParity_hyperChar_add hS hT, ← charParity_charAct hγ]
  congr 1
  simp only [charAct, map_add]
  abel

/-- `γ · χ_S` is even, so its two blocks have the same parity. -/
private lemma charParity_blocks_eq
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) {S : Finset (Fin (2 * (g₁ + g₂) + 2))}
    (hS : #S = g₁ + g₂ + 1) :
    charParity (firstBlock (charAct γ (hyperChar S))) =
      charParity (secondBlock (charAct γ (hyperChar S))) := by
  have h := charParity_charAct hγ (hyperChar S)
  rw [charParity_hyperChar hS, charParity_blocks] at h
  exact CharTwo.add_eq_zero.1 h

/-- Any two blocks are the blocks of `γ(∑_{j ∈ T} η_j)` for an even `T`. -/
private lemma exists_even_blocks
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) (u : Fin g₁ ⊕ Fin g₁ → ZMod 2)
    (v : Fin g₂ ⊕ Fin g₂ → ZMod 2) :
    ∃ T ∈ evenSubsets (g₁ + g₂), firstBlock (charLinear γ (hyperSum (g₁ + g₂) T)) = u ∧
      secondBlock (charLinear γ (hyperSum (g₁ + g₂) T)) = v := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_blocks u v
  obtain ⟨y, rfl⟩ := (charLinear_bijective hγ).2 x
  obtain ⟨T, hT, rfl⟩ := exists_hyperSum_eq y
  exact ⟨T, hT, hx₁, hx₂⟩

/-- **Gauss sums detect parity, first factor.** The Gauss sum of `S` on `splitFirst γ` is negative
exactly when the first component of `γ · χ_S` is an odd characteristic. -/
theorem gaussSum_splitFirst_neg_iff
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) {S : Finset (Fin (2 * (g₁ + g₂) + 2))}
    (hS : #S = g₁ + g₂ + 1) :
    gaussSum S (splitFirst γ) < 0 ↔ charParity (firstBlock (charAct γ (hyperChar S))) = 1 := by
  refine gaussSum_neg_iff
    (AddMonoidHom.mk' (fun T => firstBlock (charLinear γ (hyperSum (g₁ + g₂) T))) fun T T' => by
      rw [map_add, map_add, firstBlock_add]) _ (fun u => ?_) fun T hT => ?_
  · obtain ⟨T, hT, hu, hv⟩ := exists_even_blocks hγ u 0
    exact ⟨T, ⟨hT, hv⟩, hu⟩
  · rw [charForm_eq_charParity hγ hS hT.1, charParity_blocks, firstBlock_add, secondBlock_add,
      show secondBlock _ = 0 from hT.2, add_zero, charParity_blocks_eq hγ hS]
    rfl

/-- **Gauss sums detect parity, second factor.** The Gauss sum of `S` on `splitSecond γ` is negative
exactly when the second component of `γ · χ_S` is an odd characteristic. -/
theorem gaussSum_splitSecond_neg_iff
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) {S : Finset (Fin (2 * (g₁ + g₂) + 2))}
    (hS : #S = g₁ + g₂ + 1) :
    gaussSum S (splitSecond γ) < 0 ↔ charParity (secondBlock (charAct γ (hyperChar S))) = 1 := by
  refine gaussSum_neg_iff
    (AddMonoidHom.mk' (fun T => secondBlock (charLinear γ (hyperSum (g₁ + g₂) T))) fun T T' => by
      rw [map_add, map_add, secondBlock_add]) _ (fun v => ?_) fun T hT => ?_
  · obtain ⟨T, hT, hu, hv⟩ := exists_even_blocks hγ 0 v
    exact ⟨T, ⟨hT, hu⟩, hv⟩
  · rw [charForm_eq_charParity hγ hS hT.1, charParity_blocks, firstBlock_add, secondBlock_add,
      show firstBlock _ = 0 from hT.2, add_zero, charParity_blocks_eq hγ hS, add_comm]
    rfl

/-! ### The hypotheses of the `𝔽₂`-symplectic core -/

private lemma splitFirst_sup_splitSecond
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) :
    splitFirst γ ⊔ splitSecond γ = evenSubsets (g₁ + g₂) := by
  refine le_antisymm (sup_le (fun T hT => hT.1) fun T hT => hT.1) fun T hT => ?_
  -- `T₁` has the first block of `T` and second block `0`; the rest `T - T₁` lies in `splitSecond`
  obtain ⟨T₁, hT₁, hu, hv⟩ :=
    exists_even_blocks hγ (firstBlock (charLinear γ (hyperSum (g₁ + g₂) T))) 0
  refine Submodule.mem_sup.2 ⟨T₁, ⟨hT₁, hv⟩, T - T₁, ⟨sub_mem hT hT₁, ?_⟩, add_sub_cancel _ _⟩
  have h := firstBlock_add (charLinear γ (hyperSum (g₁ + g₂) T₁))
    (charLinear γ (hyperSum (g₁ + g₂) (T - T₁)))
  rw [← map_add, ← map_add, add_sub_cancel, hu] at h
  exact left_eq_add.1 h

private lemma one_mem_evenSubsets (g : ℕ) : (1 : Fin (2 * g + 2) → ZMod 2) ∈ evenSubsets g := by
  change ∑ _i : Fin (2 * g + 2), (1 : ZMod 2) = 0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_one, ZMod.natCast_eq_zero_iff_even]
  exact ⟨g + 1, by ring⟩

private lemma splitFirst_inf_splitSecond
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) :
    splitFirst γ ⊓ splitSecond γ = Submodule.span (ZMod 2) {1} := by
  refine le_antisymm (fun T hT => ?_) fun T hT => ?_
  · obtain ⟨⟨heven, hsecond⟩, -, hfirst⟩ := hT
    refine (hyperSum_eq_zero_iff heven).1 ((charLinear_bijective hγ).1 ?_)
    rw [map_zero]
    refine blocks_ext (hfirst.trans ?_) (hsecond.trans ?_) <;>
    · funext i
      cases i <;> rfl
  · have heven : T ∈ evenSubsets (g₁ + g₂) :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_evenSubsets _) hT
    have hzero : charLinear γ (hyperSum (g₁ + g₂) T) = 0 := by
      rw [(hyperSum_eq_zero_iff heven).2 hT, map_zero]
    refine ⟨⟨heven, ?_⟩, heven, ?_⟩ <;>
    · rw [hzero]
      funext i
      cases i <;> rfl

private lemma splitFirst_orthogonal_splitSecond
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) :
    ∀ T₁ ∈ splitFirst γ, ∀ T₂ ∈ splitSecond γ, ∑ i, T₁ i * T₂ i = 0 := by
  intro T₁ hT₁ T₂ hT₂
  rw [← hyperSum_pairing hT₁.1 hT₂.1]
  exact (charPair_charLinear hγ _ _).symm.trans (charPair_eq_zero hT₁.2 hT₂.2)

/-- A vector with a nonzero image under `γ ∘ hyperSum` does not lie in the line of the full set. -/
private lemma notMem_span_one
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    {T : Fin (2 * (g₁ + g₂) + 2) → ZMod 2} (hT : T ∈ evenSubsets (g₁ + g₂))
    (hne : charLinear γ (hyperSum (g₁ + g₂) T) ≠ 0) :
    T ∉ Submodule.span (ZMod 2) {(1 : Fin (2 * (g₁ + g₂) + 2) → ZMod 2)} := fun hmem =>
  hne (by rw [(hyperSum_eq_zero_iff hT).2 hmem, map_zero])

private lemma splitFirst_ne_span
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) (h₁ : 1 ≤ g₁) :
    splitFirst γ ≠ Submodule.span (ZMod 2) {1} := by
  obtain ⟨T, hT, hu, hv⟩ := exists_even_blocks (g₂ := g₂) hγ 1 0
  intro heq
  have hmem : T ∈ splitFirst γ := ⟨hT, hv⟩
  rw [heq] at hmem
  refine notMem_span_one (γ := γ) hT (fun hzero => ?_) hmem
  rw [hzero] at hu
  exact zero_ne_one (congrFun hu (Sum.inl ⟨0, h₁⟩))

private lemma splitSecond_ne_span
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ) (h₂ : 1 ≤ g₂) :
    splitSecond γ ≠ Submodule.span (ZMod 2) {1} := by
  obtain ⟨T, hT, hu, hv⟩ := exists_even_blocks (g₁ := g₁) hγ 0 1
  intro heq
  have hmem : T ∈ splitSecond γ := ⟨hT, hu⟩
  rw [heq] at hmem
  refine notMem_span_one (γ := γ) hT (fun hzero => ?_) hmem
  rw [hzero] at hv
  exact zero_ne_one (congrFun hv (Sum.inl ⟨0, h₂⟩))

/-! ### Theta-nulls of a product -/

/-- The diagonal blocks of a block-diagonal point of `ℍ_g` are points of `ℍ_{g₁}` and `ℍ_{g₂}`. -/
private lemma isSiegel_of_blockDiag {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ}
    {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ} (h : IsSiegel (blockDiag τ₁ τ₂)) :
    IsSiegel τ₁ ∧ IsSiegel τ₂ := by
  have e₁ : (blockDiag τ₁ τ₂).submatrix (Fin.castAdd g₂) (Fin.castAdd g₂) = τ₁ := by
    ext i j
    simp [blockDiag]
  have e₂ : (blockDiag τ₁ τ₂).submatrix (Fin.natAdd g₁) (Fin.natAdd g₁) = τ₂ := by
    ext i j
    simp [blockDiag]
  constructor
  · rw [← e₁]
    exact ⟨h.1.submatrix _, h.2.submatrix (Fin.castAdd_injective g₁ g₂)⟩
  · rw [← e₂]
    exact ⟨h.1.submatrix _, h.2.submatrix (Fin.natAdd_injective g₂ g₁)⟩

/-- The theta-null of an odd characteristic vanishes. -/
private lemma thetaNull_of_charParity_eq_one {g : ℕ} {x : Fin g ⊕ Fin g → ZMod 2}
    (hx : charParity x = 1) (τ : Matrix (Fin g) (Fin g) ℂ) : thetaNull x τ = 0 := by
  refine thetaNull_eq_zero_of_odd (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) τ ?_
  change Odd (∑ i, (x (Sum.inl i)).val * (x (Sum.inr i)).val)
  rw [← ZMod.natCast_eq_one_iff_odd, ← hx, charParity]
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- The theta-null of a product is the product of the theta-nulls of the blocks. -/
private lemma thetaNull_blockDiag {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ}
    {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ} (h₁ : IsSiegel τ₁) (h₂ : IsSiegel τ₂)
    (x : Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) → ZMod 2) :
    thetaNull x (blockDiag τ₁ τ₂) =
      thetaNull (firstBlock x) τ₁ * thetaNull (secondBlock x) τ₂ := by
  simp only [thetaNull]
  rw [← theta_blockDiag h₁ h₂]
  congr 1 <;>
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [firstBlock, secondBlock]

/-- **Automatic irreducibility.** Let `g = g₁ + g₂` with `g₁, g₂ ≥ 1` and let `τ ∈ ℍ_g` be
reducible: `γ · τ = diag(τ₁, τ₂)` for some `γ ∈ Sp_{2g}(ℤ)`. Then `θ[χ_S](0, τ) = 0` for some `S`
with `|S| = g + 1`. -/
theorem exists_admissible_thetaNull_eq_zero (h₁ : 1 ≤ g₁) (h₂ : 1 ≤ g₂)
    {τ : Matrix (Fin (g₁ + g₂)) (Fin (g₁ + g₂)) ℂ} (hτ : IsSiegel τ)
    {γ : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin (g₁ + g₂)) ℤ)
    {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ} {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ}
    (hred : siegelAct γ τ = blockDiag τ₁ τ₂) :
    ∃ S : Finset (Fin (2 * (g₁ + g₂) + 2)), #S = g₁ + g₂ + 1 ∧
      charParity (hyperChar S) = 0 ∧ thetaNull (hyperChar S) τ = 0 := by
  obtain ⟨S, hS, hneg, -⟩ := exists_balanced_odd_odd (by lia) (splitFirst γ) (splitSecond γ)
    (splitFirst_sup_splitSecond hγ) (splitFirst_inf_splitSecond hγ)
    (splitFirst_orthogonal_splitSecond hγ) (splitFirst_ne_span hγ h₁) (splitSecond_ne_span hγ h₂)
  refine ⟨S, hS, charParity_hyperChar hS, ?_⟩
  -- `γ · χ_S` is odd on the first factor, so its theta-null vanishes at `diag(τ₁, τ₂)`
  have hsiegel := isSiegel_siegelAct hγ hτ
  rw [hred] at hsiegel
  obtain ⟨hτ₁, hτ₂⟩ := isSiegel_of_blockDiag hsiegel
  rw [← thetaNull_siegelAct_eq_zero_iff hγ hτ, hred, thetaNull_blockDiag hτ₁ hτ₂,
    thetaNull_of_charParity_eq_one ((gaussSum_splitFirst_neg_iff hγ hS).1 hneg), zero_mul]

end EffectiveUniformMM
