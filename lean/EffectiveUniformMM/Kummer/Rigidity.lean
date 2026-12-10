/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.Kummer
public import Mathlib.Tactic.Abel

/-!
# Rigidity of cosets in a Kummer correspondence

Let `π₁ : A₁ → X₁`, `π₂ : A₂ → X₂` be Kummer maps of products of abelian groups and let
`γ : X₁ → X₂` be injective. A coset `(a₁, a₂) + B` of a `2`-divisible subgroup `B ⊆ A₁ × A₂` lies
in `{(x₁, x₂) | γ (π₁ x₁) = π₂ x₂}` if and only if `B` is the graph of an isomorphism `ψ` between
subgroups of `A₁` and `A₂` that intertwines the two translated Kummer maps. This is the
group-theoretic content of the classification of the special locus of a Kummer correspondence;
the statement that `ψ` respects the polarizations is not part of it.
-/

@[expose] public section

namespace EffectiveUniformMM

section

variable {ι₁ ι₂ : Type*} {C₁ : ι₁ → Type*} {C₂ : ι₂ → Type*}
  [∀ i, AddCommGroup (C₁ i)] [∀ i, AddCommGroup (C₂ i)] {X₁ X₂ : Type*}
  {π₁ : (∀ i, C₁ i) → X₁} {π₂ : (∀ i, C₂ i) → X₂} {γ : X₁ → X₂}

/-- A translation by an element of a `2`-divisible group that fixes the Kummer map on a coset of
the group is trivial. -/
theorem kummer_stabilizer {ι : Type*} {C : ι → Type*} [∀ i, AddCommGroup (C i)] {X : Type*}
    {π : (∀ i, C i) → X} (hπ : IsKummer π) {T : Type*} [AddCommGroup T] (p : T →+ ∀ i, C i)
    (B : AddSubgroup T) (hB : TwoDivisible B) (a : ∀ i, C i) (t : T) (ht : t ∈ B)
    (h : ∀ b ∈ B, π (a + p (b + t)) = π (a + p b)) : p t = 0 := by
  funext i
  by_contra hne
  have key : ∀ b ∈ B, p b i + p b i = -(a i + a i) - p t i := by
    intro b hb
    rcases (hπ _ _).1 (h b hb).symm i with h1 | h1
    · exfalso
      apply hne
      simp only [Pi.add_apply, map_add] at h1
      simpa using h1
    · simp only [Pi.add_apply, map_add] at h1
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
      rw [eq_neg_iff_add_eq_zero] at h1
      rw [← h1]; abel
  have h0 := key 0 B.zero_mem
  simp only [map_zero, Pi.zero_apply, add_zero] at h0
  obtain ⟨c, hc, hct⟩ := hB t ht
  apply hne
  rw [hct, map_add, Pi.add_apply, key c hc, ← h0, Pi.zero_apply]

/-- **Kummer rigidity, general cosets.** A coset of a `2`-divisible subgroup lies in the Kummer
correspondence of `γ` if and only if the subgroup is the graph of an isomorphism between subgroups
of the two factors that intertwines the translated Kummer maps. -/
theorem kummer_coset_iff (hπ₁ : IsKummer π₁) (hπ₂ : IsKummer π₂) (hγ : Function.Injective γ)
    (a₁ : ∀ i, C₁ i) (a₂ : ∀ i, C₂ i) (B : AddSubgroup ((∀ i, C₁ i) × (∀ i, C₂ i)))
    (hB : TwoDivisible B) :
    (∀ b ∈ B, γ (π₁ (a₁ + b.1)) = π₂ (a₂ + b.2)) ↔
      ∃ (B₁ : AddSubgroup (∀ i, C₁ i)) (B₂ : AddSubgroup (∀ i, C₂ i)) (ψ : B₁ ≃+ B₂),
        (∀ x, x ∈ B ↔ ∃ h : x.1 ∈ B₁, (ψ ⟨x.1, h⟩ : ∀ i, C₂ i) = x.2) ∧
        ∀ x : B₁, γ (π₁ (a₁ + x)) = π₂ (a₂ + ψ x) := by
  constructor
  · intro h
    let f₁ : B →+ ∀ i, C₁ i := (AddMonoidHom.fst _ _).comp B.subtype
    let f₂ : B →+ ∀ i, C₂ i := (AddMonoidHom.snd _ _).comp B.subtype
    have i₁ : Function.Injective f₁ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨t₁, t₂⟩, ht⟩ h0
      have e₁ : t₁ = 0 := h0
      subst e₁
      have : t₂ = 0 := by
        refine kummer_stabilizer hπ₂ (AddMonoidHom.snd _ _) B hB a₂ (0, t₂) ht ?_
        intro b hb
        have h3 := h _ (B.add_mem hb ht)
        have h4 := h _ hb
        simp only [Prod.fst_add, add_zero] at h3
        rw [h4] at h3
        exact h3.symm
      subst this
      rfl
    have i₂ : Function.Injective f₂ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨t₁, t₂⟩, ht⟩ h0
      have e₂ : t₂ = 0 := h0
      subst e₂
      have : t₁ = 0 := by
        refine kummer_stabilizer hπ₁ (AddMonoidHom.fst _ _) B hB a₁ (t₁, 0) ht ?_
        intro b hb
        have h3 := h _ (B.add_mem hb ht)
        have h4 := h _ hb
        simp only [Prod.snd_add, add_zero] at h3
        rw [← h4] at h3
        exact hγ h3
      subst this
      rfl
    let e₁ := AddMonoidHom.ofInjective i₁
    let e₂ := AddMonoidHom.ofInjective i₂
    have hψ : ∀ b : B, e₁.symm.trans e₂ ⟨f₁ b, ⟨b, rfl⟩⟩ = ⟨f₂ b, ⟨b, rfl⟩⟩ := by
      intro b
      have : (⟨f₁ b, ⟨b, rfl⟩⟩ : f₁.range) = e₁ b := rfl
      rw [AddEquiv.trans_apply, this, AddEquiv.symm_apply_apply]
      rfl
    refine ⟨f₁.range, f₂.range, e₁.symm.trans e₂, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        refine ⟨⟨⟨x, hx⟩, rfl⟩, ?_⟩
        exact congrArg Subtype.val (hψ ⟨x, hx⟩)
      · rintro ⟨⟨b, hb⟩, h3⟩
        have h4 := congrArg Subtype.val (hψ b)
        have h5 : (⟨x.1, ⟨b, hb⟩⟩ : f₁.range) = ⟨f₁ b, ⟨b, rfl⟩⟩ := Subtype.ext hb.symm
        rw [h5, h4] at h3
        have h6 : (b : (∀ i, C₁ i) × (∀ i, C₂ i)) = x := Prod.ext hb h3
        rw [← h6]
        exact b.2
    · rintro ⟨_, ⟨b, rfl⟩⟩
      rw [hψ b]
      exact h b b.2
  · rintro ⟨B₁, B₂, ψ, hgr, h⟩ b hb
    obtain ⟨h1, h3⟩ := (hgr b).1 hb
    have := h ⟨b.1, h1⟩
    rw [h3] at this
    exact this

/-- **Kummer rigidity, full cosets.** If the isomorphism `ψ` is defined on all of `A₁` and `A₂`
is `2`-divisible, then `t₀ = a₂ - ψ a₁` is a `2`-torsion point and
`γ ∘ π₁ = π₂ ∘ (translation by t₀) ∘ ψ`. -/
theorem kummer_full (hπ₁ : IsKummer π₁) (hπ₂ : IsKummer π₂)
    (hdiv : TwoDivisible (⊤ : AddSubgroup (∀ i, C₂ i)))
    (a₁ : ∀ i, C₁ i) (a₂ : ∀ i, C₂ i) (ψ : (∀ i, C₁ i) ≃+ (∀ i, C₂ i))
    (h : ∀ x, γ (π₁ (a₁ + x)) = π₂ (a₂ + ψ x)) :
    (a₂ - ψ a₁) + (a₂ - ψ a₁) = 0 ∧ ∀ x, γ (π₁ x) = π₂ (ψ x + (a₂ - ψ a₁)) := by
  have h1 : ∀ x, γ (π₁ x) = π₂ (ψ x + (a₂ - ψ a₁)) := by
    intro x
    have := h (x - a₁)
    rw [add_sub_cancel, map_sub] at this
    rw [this]; congr 1; abel
  refine ⟨?_, h1⟩
  set t := a₂ - ψ a₁
  have h3 : ∀ (y : ∀ i, C₂ i) (i : ι₂), t i - y i = y i + t i ∨ t i - y i = -(y i + t i) := by
    intro y i
    have e : π₁ (ψ.symm y) = π₁ (-ψ.symm y) := (hπ₁ _ _).2 fun i => Or.inr rfl
    have h4 := h1 (ψ.symm y)
    have h5 := h1 (-ψ.symm y)
    rw [← e, h4, map_neg, AddEquiv.apply_symm_apply] at h5
    rcases (hπ₂ _ _).1 h5 i with h6 | h6
    · left; rw [← Pi.add_apply, ← h6, Pi.add_apply, Pi.neg_apply]; abel
    · right; rw [← Pi.add_apply, ← h6, Pi.add_apply, Pi.neg_apply]; abel
  funext i
  rw [Pi.add_apply, Pi.zero_apply]
  by_contra hne
  have h4 : ∀ y : ∀ i, C₂ i, y i + y i = 0 := by
    intro y
    rcases h3 y i with h5 | h5
    · rw [sub_eq_iff_eq_add] at h5
      have : y i + y i + t i = 0 + t i := by rw [zero_add]; nth_rw 2 [h5]; abel
      exact add_right_cancel this
    · exfalso
      apply hne
      rw [sub_eq_iff_eq_add] at h5
      nth_rw 1 [h5]; abel
  obtain ⟨c, -, hc⟩ := hdiv t trivial
  apply hne
  rw [hc, Pi.add_apply, h4 c, add_zero]

end

section

variable {A₁ A₂ X₁ X₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
  {π₁ : A₁ → X₁} {π₂ : A₂ → X₂}

theorem kummer_parity_aux (hπ₁ : ∀ x y, π₁ x = π₁ y ↔ y = x ∨ y = -x)
    (hπ₂ : ∀ x y, π₂ x = π₂ y ↔ y = x ∨ y = -x) (a₁ : A₁) (a₂ : A₂)
    {B₁ : AddSubgroup A₁} {B₂ : AddSubgroup A₂} (ψ : B₁ ≃+ B₂) (hdiv : TwoDivisible B₁)
    (hne : B₁ ≠ ⊥)
    (h : ∀ x y : B₁, π₁ (a₁ + x) = π₁ (a₁ + y) → π₂ (a₂ + ψ x) = π₂ (a₂ + ψ y))
    (ha : a₁ + a₁ ∈ B₁) : (ψ ⟨a₁ + a₁, ha⟩ : A₂) = a₂ + a₂ := by
  by_contra hc
  have key : ∀ x : B₁, (x : A₁) + x = -(a₁ + a₁) := by
    intro x
    let y : B₁ := -x - ⟨a₁ + a₁, ha⟩
    have h1 : π₁ (a₁ + x) = π₁ (a₁ + y) := by
      rw [hπ₁]; right
      simp only [y, AddSubgroup.coe_sub, AddSubgroup.coe_neg]; abel
    rcases (hπ₂ _ _).1 (h x y h1) with h3 | h3
    · have h4 : ψ y = ψ x := Subtype.ext (add_left_cancel h3)
      have h5 : y = x := ψ.injective h4
      have h6 : -(x : A₁) - (a₁ + a₁) = x := congrArg Subtype.val h5
      nth_rw 1 [← h6]; abel
    · exfalso
      apply hc
      have h4 : (ψ y : A₂) = -(ψ x : A₂) - ψ ⟨a₁ + a₁, ha⟩ := by
        simp only [y, map_sub, map_neg, AddSubgroup.coe_sub, AddSubgroup.coe_neg]
      rw [h4] at h3
      have h5 : a₂ + a₂ = (ψ ⟨a₁ + a₁, ha⟩ : A₂) := by
        have := congrArg (fun w => w + a₂ + ψ x + ψ ⟨a₁ + a₁, ha⟩) h3
        have l : a₂ + (-(ψ x : A₂) - ψ ⟨a₁ + a₁, ha⟩) + a₂ + ψ x + ψ ⟨a₁ + a₁, ha⟩ = a₂ + a₂ := by
          abel
        have r : -(a₂ + (ψ x : A₂)) + a₂ + ψ x + ψ ⟨a₁ + a₁, ha⟩ = ψ ⟨a₁ + a₁, ha⟩ := by abel
        rw [l, r] at this
        exact this
      exact h5.symm
  have h0 := key 0
  simp only [AddSubgroup.coe_zero, add_zero] at h0
  apply hne
  rw [eq_bot_iff]
  intro b hb
  obtain ⟨c, hcB, rfl⟩ := hdiv b hb
  rw [AddSubgroup.mem_bot, key ⟨c, hcB⟩, ← h0]

/-- **Kummer rigidity, parity.** For single (indecomposable) factors and a nonzero `2`-divisible
`B₁`: `2 a₁ ∈ B₁` if and only if `2 a₂ ∈ B₂`, and then `ψ (2 a₁) = 2 a₂`; otherwise the translated
Kummer maps are injective on `B₁` and on `B₂`. -/
theorem kummer_parity {γ : X₁ → X₂} (hγ : Function.Injective γ)
    (hπ₁ : ∀ x y, π₁ x = π₁ y ↔ y = x ∨ y = -x)
    (hπ₂ : ∀ x y, π₂ x = π₂ y ↔ y = x ∨ y = -x) (a₁ : A₁) (a₂ : A₂)
    {B₁ : AddSubgroup A₁} {B₂ : AddSubgroup A₂} (ψ : B₁ ≃+ B₂) (hdiv : TwoDivisible B₁)
    (hne : B₁ ≠ ⊥) (h : ∀ x : B₁, γ (π₁ (a₁ + x)) = π₂ (a₂ + ψ x)) :
    (a₁ + a₁ ∈ B₁ ↔ a₂ + a₂ ∈ B₂) ∧
      (∀ ha : a₁ + a₁ ∈ B₁, (ψ ⟨a₁ + a₁, ha⟩ : A₂) = a₂ + a₂) ∧
      (a₁ + a₁ ∉ B₁ → (∀ x y : B₁, π₁ (a₁ + x) = π₁ (a₁ + y) → x = y) ∧
        ∀ x y : B₂, π₂ (a₂ + x) = π₂ (a₂ + y) → x = y) := by
  have h1 : ∀ ha : a₁ + a₁ ∈ B₁, (ψ ⟨a₁ + a₁, ha⟩ : A₂) = a₂ + a₂ := fun ha =>
    kummer_parity_aux hπ₁ hπ₂ a₁ a₂ ψ hdiv hne
      (fun x y hxy => by rw [← h x, ← h y, hxy]) ha
  have hdiv₂ : TwoDivisible B₂ := by
    intro b hb
    obtain ⟨c, hc, hbc⟩ := hdiv (ψ.symm ⟨b, hb⟩) (ψ.symm ⟨b, hb⟩).2
    refine ⟨ψ ⟨c, hc⟩, (ψ ⟨c, hc⟩).2, ?_⟩
    rw [← AddSubgroup.coe_add, ← map_add]
    have : (⟨c, hc⟩ + ⟨c, hc⟩ : B₁) = ψ.symm ⟨b, hb⟩ := Subtype.ext hbc.symm
    rw [this, AddEquiv.apply_symm_apply]
  have hne₂ : B₂ ≠ ⊥ := by
    intro hb
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have h3 : (ψ ⟨x, hx⟩ : A₂) = 0 := AddSubgroup.mem_bot.1 (hb.le (ψ ⟨x, hx⟩).2)
    have h4 : ψ ⟨x, hx⟩ = 0 := Subtype.ext h3
    have h5 := (AddEquiv.map_eq_zero_iff ψ).1 h4
    exact congrArg Subtype.val h5
  have h3 : ∀ ha : a₂ + a₂ ∈ B₂, (ψ.symm ⟨a₂ + a₂, ha⟩ : A₁) = a₁ + a₁ := fun ha =>
    kummer_parity_aux hπ₂ hπ₁ a₂ a₁ ψ.symm hdiv₂ hne₂
      (fun x y hxy => by
        apply hγ
        rw [h, h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hxy]) ha
  have hiff : a₁ + a₁ ∈ B₁ ↔ a₂ + a₂ ∈ B₂ :=
    ⟨fun ha => by rw [← h1 ha]; exact (ψ _).2, fun ha => by rw [← h3 ha]; exact (ψ.symm _).2⟩
  refine ⟨hiff, h1, fun hna => ⟨?_, ?_⟩⟩
  · intro x y hxy
    rcases (hπ₁ _ _).1 hxy with h4 | h4
    · exact Subtype.ext (add_left_cancel h4).symm
    · exfalso
      apply hna
      have : a₁ + a₁ = ((-x - y : B₁) : A₁) := by
        simp only [AddSubgroup.coe_sub, AddSubgroup.coe_neg]
        rw [eq_sub_iff_add_eq, add_assoc, h4]; abel
      rw [this]; exact (-x - y).2
  · intro x y hxy
    rcases (hπ₂ _ _).1 hxy with h4 | h4
    · exact Subtype.ext (add_left_cancel h4).symm
    · exfalso
      apply hna
      rw [hiff]
      have : a₂ + a₂ = ((-x - y : B₂) : A₂) := by
        simp only [AddSubgroup.coe_sub, AddSubgroup.coe_neg]
        rw [eq_sub_iff_add_eq, add_assoc, h4]; abel
      rw [this]; exact (-x - y).2

end

end EffectiveUniformMM
