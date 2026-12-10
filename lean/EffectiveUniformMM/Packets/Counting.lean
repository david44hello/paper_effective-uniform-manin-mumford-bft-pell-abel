/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-!
# Counting torsion packets

Torsion packets are the classes of an equivalence relation on the points of a curve. If there are
only finitely many `k`-tuples of distinct equivalent points, say at most `M`, then the classes
`T` with at least `k` elements satisfy `∑ |T| (|T| - 1) ⋯ (|T| - k + 1) ≤ M`, and their number is
at most `M / k!`.
-/

@[expose] public section

namespace EffectiveUniformMM

variable {C : Type*}

/-- The `k`-tuples of distinct, pairwise equivalent points. -/
def packetTuples (r : Setoid C) (k : ℕ) : Set (Fin k ↪ C) := {f | ∀ i j, r (f i) (f j)}

/-- The classes with at least `k` elements. -/
def bigPackets (r : Setoid C) (k : ℕ) : Set (Set C) := {T | T ∈ r.classes ∧ (k : ℕ∞) ≤ T.encard}

theorem mem_class_of_rel {r : Setoid C} {T : Set C} (hT : T ∈ r.classes) {x y : C} (hx : x ∈ T)
    (hxy : r y x) : y ∈ T := by
  obtain ⟨z, rfl⟩ := hT
  exact r.trans hxy hx

theorem rel_of_mem_class {r : Setoid C} {T : Set C} (hT : T ∈ r.classes) {x y : C} (hx : x ∈ T)
    (hy : y ∈ T) : r x y := by
  obtain ⟨z, rfl⟩ := hT
  exact r.trans hx (r.symm hy)

/-- A tuple inside one class, as a tuple of points. -/
def packetTupleMap (r : Setoid C) (k : ℕ) (x : Σ T : bigPackets r k, (Fin k ↪ (T : Set C))) :
    packetTuples r k :=
  ⟨x.2.trans (Function.Embedding.subtype _), fun i j =>
    rel_of_mem_class x.1.2.1 (x.2 i).2 (x.2 j).2⟩

theorem packetTupleMap_injective (r : Setoid C) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (packetTupleMap r k) := by
  rintro ⟨⟨T, hT⟩, f⟩ ⟨⟨T', hT'⟩, f'⟩ h
  have h1 : ∀ i, (f i : C) = f' i := fun i =>
    congrArg (fun g : packetTuples r k => g.1 i) h
  have hTT : T = T' := by
    ext x
    constructor
    · intro hx
      exact mem_class_of_rel hT'.1 (h1 ⟨0, hk⟩ ▸ (f' ⟨0, hk⟩).2)
        (rel_of_mem_class hT.1 hx (f ⟨0, hk⟩).2)
    · intro hx
      exact mem_class_of_rel hT.1 ((h1 ⟨0, hk⟩).symm ▸ (f ⟨0, hk⟩).2)
        (rel_of_mem_class hT'.1 hx (f' ⟨0, hk⟩).2)
  subst hTT
  congr 1
  ext i
  exact h1 i

/-- Every point of a class with at least `k` elements is the first entry of a tuple. -/
theorem exists_tuple {T : Set C} {k : ℕ} (hk : 1 ≤ k) (hT : (k : ℕ∞) ≤ T.encard) {x : C}
    (hx : x ∈ T) : ∃ f : Fin k ↪ T, (f ⟨0, hk⟩ : C) = x := by
  classical
  obtain ⟨S, hST, hS⟩ := Set.exists_subset_encard_eq hT
  have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
  have : Finite S := hfin
  have hcard : Nat.card S = k := by
    rw [Nat.card_coe_set_eq, Set.ncard, hS]; rfl
  let g : Fin k ↪ T := (Finite.equivFinOfCardEq hcard).symm.toEmbedding.trans
    (Set.embeddingOfSubset S T hST)
  refine ⟨g.trans (Equiv.swap (g ⟨0, hk⟩) ⟨x, hx⟩).toEmbedding, ?_⟩
  simp

/-- **Counting packets.** If there are at most `M` tuples of `k` distinct equivalent points, then
there are finitely many classes with at least `k` elements, all finite, with
`∑ |T| (|T| - 1) ⋯ (|T| - k + 1) ≤ M` and `k! · #classes ≤ M`. -/
theorem packet_count (r : Setoid C) {k M : ℕ} (hk : 1 ≤ k) (hfin : (packetTuples r k).Finite)
    (hM : (packetTuples r k).ncard ≤ M) :
    (∀ T ∈ bigPackets r k, T.Finite) ∧ ∃ hf : (bigPackets r k).Finite,
      ∑ T ∈ hf.toFinset, T.ncard.descFactorial k ≤ M ∧
      k.factorial * (bigPackets r k).ncard ≤ M := by
  have hT : ∀ T ∈ bigPackets r k, T.Finite := by
    intro T hT
    refine (hfin.image fun f => f ⟨0, hk⟩).subset fun x hx => ?_
    obtain ⟨f, hf⟩ := exists_tuple hk hT.2 hx
    exact ⟨_, (packetTupleMap r k ⟨⟨T, hT⟩, f⟩).2, hf⟩
  have hbig : (bigPackets r k).Finite := by
    refine (hfin.image fun f => {x | r x (f ⟨0, hk⟩)}).subset fun T hTk => ?_
    obtain ⟨x, hx⟩ : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      have := hTk.2
      rw [Set.encard_empty] at this
      have h1 : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 this
      omega
    obtain ⟨f, hf⟩ := exists_tuple hk hTk.2 hx
    refine ⟨_, (packetTupleMap r k ⟨⟨T, hTk⟩, f⟩).2, ?_⟩
    ext y
    exact ⟨fun h => mem_class_of_rel hTk.1 (f ⟨0, hk⟩).2 h,
      fun h => rel_of_mem_class hTk.1 h (f ⟨0, hk⟩).2⟩
  have : Finite (packetTuples r k) := hfin
  have : Fintype (bigPackets r k) := hbig.fintype
  have hTf : ∀ T : bigPackets r k, Finite (T : Set C) := fun T => hT T T.2
  have hcard : ∀ T : bigPackets r k,
      Nat.card (Fin k ↪ (T : Set C)) = (T : Set C).ncard.descFactorial k := by
    intro T
    classical
    have : Fintype (T : Set C) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum : ∑ T ∈ hbig.toFinset, T.ncard.descFactorial k ≤ M := by
    calc ∑ T ∈ hbig.toFinset, T.ncard.descFactorial k
        = ∑ T : bigPackets r k, (T : Set C).ncard.descFactorial k :=
          Finset.sum_subtype _ (fun T => by simp) _
      _ = Nat.card (Σ T : bigPackets r k, (Fin k ↪ (T : Set C))) := by
          rw [Nat.card_sigma]; exact Finset.sum_congr rfl fun T _ => (hcard T).symm
      _ ≤ Nat.card (packetTuples r k) :=
          Nat.card_le_card_of_injective _ (packetTupleMap_injective r hk)
      _ ≤ M := by rw [Nat.card_coe_set_eq]; exact hM
  refine ⟨hT, hbig, hsum, le_trans ?_ hsum⟩
  rw [Set.ncard_eq_toFinset_card _ hbig, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun T hTk => ?_
  rw [Set.Finite.mem_toFinset] at hTk
  rw [← Nat.descFactorial_self]
  apply Nat.descFactorial_le
  have h1 := hTk.2
  rw [← (hT T hTk).cast_ncard_eq] at h1
  exact_mod_cast h1

/-! ### The difference maps of a curve in its Jacobian

`j : C → J` is an injective map to an abelian group, `i : C → C` is injective, and two pairs of
points have the same sum in `J` only if they agree up to order or are both of the form
`(P, i P)`. For a curve of genus at least two and `j` an Abel-Jacobi map this is the uniqueness
of the `g¹₂` (with `i` the hyperelliptic involution, or any injective map if the curve is not
hyperelliptic). -/

variable {J : Type*} [AddCommGroup J]

/-- The condition on sums of two points. For an Abel–Jacobi map `j` of a curve of genus at least two, with `i`
the hyperelliptic involution when the curve is hyperelliptic (any injective `i` otherwise), it is the uniqueness
of the `g¹₂` (Hartshorne, *Algebraic Geometry*, Ch. IV, Prop. 5.3; refereed), which is not proved here: the
theorems below take it as an explicit hypothesis. -/
def SumsOfPairs (j : C → J) (i : C → C) : Prop :=
  ∀ P Q R S, j P + j Q = j R + j S →
    (P = R ∧ Q = S) ∨ (P = S ∧ Q = R) ∨ (Q = i P ∧ S = i R)

/-- The difference map `(P₁, P₂, P₃) ↦ (P₂ - P₁, P₃ - P₁)` is injective on triples of distinct
points. -/
theorem delta_three_injOn {j : C → J} {i : C → C} (hi : Function.Injective i)
    (hj : Function.Injective j) (h : SumsOfPairs j i) :
    Function.Injective fun f : Fin 3 ↪ C => (j (f 1) - j (f 0), j (f 2) - j (f 0)) := by
  intro f f' hff
  simp only [Prod.mk.injEq] at hff
  obtain ⟨h1, h2⟩ := hff
  have ne : ∀ (f : Fin 3 ↪ C) {a b : Fin 3}, a ≠ b → f a ≠ f b := fun f _ _ hab hc =>
    hab (f.injective hc)
  have e1 : j (f 1) + j (f' 0) = j (f' 1) + j (f 0) := by
    rw [sub_eq_sub_iff_add_eq_add] at h1; exact h1
  have e2 : j (f 2) + j (f' 0) = j (f' 2) + j (f 0) := by
    rw [sub_eq_sub_iff_add_eq_add] at h2; exact h2
  have key : f 0 = f' 0 := by
    rcases h _ _ _ _ e1 with ⟨-, h0⟩ | ⟨h0, -⟩ | ⟨h3, h4⟩
    · exact h0.symm
    · exact absurd h0 (ne f (by decide))
    · rcases h _ _ _ _ e2 with ⟨-, h0⟩ | ⟨h0, -⟩ | ⟨h5, -⟩
      · exact h0.symm
      · exact absurd h0 (ne f (by decide))
      · exact absurd (hi (h3.symm.trans h5)) (ne f (by decide))
  rw [key] at h1 h2
  have k1 := hj (sub_left_injective h1)
  have k2 := hj (sub_left_injective h2)
  ext a
  fin_cases a
  · exact key
  · exact k1
  · exact k2

/-- Torsion equivalence: `P ∼ Q` when `j P - j Q` has finite order. -/
def torsionSetoid (j : C → J) : Setoid C where
  r P Q := IsOfFinAddOrder (j P - j Q)
  iseqv :=
    { refl := fun P => by rw [sub_self]; exact IsOfFinAddOrder.zero
      symm := fun {P Q} h => by rw [← neg_sub]; exact h.neg
      trans := fun {P Q R} h h' => by
        have := h.add h'
        rwa [sub_add_sub_cancel] at this }

/-- **Counting step for packets with at least three points.** If the difference image of the
triples of distinct points contains at most `M` torsion points, then
`∑ |T| (|T| - 1) (|T| - 2) ≤ M` over the torsion packets with at least three points, and there are
at most `M / 6` of them. -/
theorem torsion_packets_three {j : C → J} {i : C → C} (hi : Function.Injective i)
    (hj : Function.Injective j) (h : SumsOfPairs j i) {M : ℕ}
    (hfin : {x : J × J | IsOfFinAddOrder x.1 ∧ IsOfFinAddOrder x.2 ∧
      ∃ f : Fin 3 ↪ C, x = (j (f 1) - j (f 0), j (f 2) - j (f 0))}.Finite)
    (hM : {x : J × J | IsOfFinAddOrder x.1 ∧ IsOfFinAddOrder x.2 ∧
      ∃ f : Fin 3 ↪ C, x = (j (f 1) - j (f 0), j (f 2) - j (f 0))}.ncard ≤ M) :
    ∃ hf : (bigPackets (torsionSetoid j) 3).Finite,
      ∑ T ∈ hf.toFinset, T.ncard * (T.ncard - 1) * (T.ncard - 2) ≤ M ∧
      6 * (bigPackets (torsionSetoid j) 3).ncard ≤ M := by
  set S := {x : J × J | IsOfFinAddOrder x.1 ∧ IsOfFinAddOrder x.2 ∧
    ∃ f : Fin 3 ↪ C, x = (j (f 1) - j (f 0), j (f 2) - j (f 0))}
  have hinj := (delta_three_injOn hi hj h).injOn (s := packetTuples (torsionSetoid j) 3)
  have hmaps : (fun f : Fin 3 ↪ C => (j (f 1) - j (f 0), j (f 2) - j (f 0))) ''
      packetTuples (torsionSetoid j) 3 ⊆ S := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hf 1 0, hf 2 0, f, rfl⟩
  have hfin' : (packetTuples (torsionSetoid j) 3).Finite :=
    Set.Finite.of_finite_image (hfin.subset hmaps) hinj
  have hcard : (packetTuples (torsionSetoid j) 3).ncard ≤ M := by
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard hmaps hfin).trans hM
  obtain ⟨-, hf, h1, h2⟩ := packet_count (torsionSetoid j) (by norm_num) hfin' hcard
  refine ⟨hf, ?_, h2⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_)) h1
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  ac_rfl

/-- The fibres of the difference map `(P₁, P₂) ↦ P₂ - P₁` on pairs of distinct points have at most
two elements. -/
theorem delta_two_fibre {j : C → J} {i : C → C} (hi : Function.Injective i)
    (h : SumsOfPairs j i) (f f' f'' : Fin 2 ↪ C)
    (h1 : j (f 1) - j (f 0) = j (f' 1) - j (f' 0))
    (h2 : j (f 1) - j (f 0) = j (f'' 1) - j (f'' 0)) : f = f' ∨ f = f'' ∨ f' = f'' := by
  have ne : f 1 ≠ f 0 := fun hc => absurd (f.injective hc) (by decide)
  have key : ∀ f' : Fin 2 ↪ C, j (f 1) - j (f 0) = j (f' 1) - j (f' 0) →
      f = f' ∨ (f' 0 = i (f 1) ∧ f 0 = i (f' 1)) := by
    intro f' h1
    have e1 : j (f 1) + j (f' 0) = j (f' 1) + j (f 0) := by
      rw [sub_eq_sub_iff_add_eq_add] at h1; exact h1
    rcases h _ _ _ _ e1 with ⟨h3, h4⟩ | ⟨h3, -⟩ | h3
    · left; ext a; fin_cases a
      · exact h4.symm
      · exact h3
    · exact absurd h3 ne
    · exact Or.inr h3
  rcases key f' h1 with h3 | ⟨h3, h4⟩
  · exact Or.inl h3
  rcases key f'' h2 with h5 | ⟨h5, h6⟩
  · exact Or.inr (Or.inl h5)
  right; right
  ext a; fin_cases a
  · exact h3.trans h5.symm
  · exact hi (h4.symm.trans h6)

/-- **Counting step for packets with at least two points.** If the difference image of the pairs
of distinct points contains at most `M` torsion points, then `∑ |T| (|T| - 1) ≤ 2 M` over the
torsion packets with at least two points, and there are at most `M` of them. -/
theorem torsion_packets_two {j : C → J} {i : C → C} (hi : Function.Injective i)
    (h : SumsOfPairs j i) {M : ℕ}
    (hfin : {x : J | IsOfFinAddOrder x ∧ ∃ f : Fin 2 ↪ C, x = j (f 1) - j (f 0)}.Finite)
    (hM : {x : J | IsOfFinAddOrder x ∧ ∃ f : Fin 2 ↪ C, x = j (f 1) - j (f 0)}.ncard ≤ M) :
    ∃ hf : (bigPackets (torsionSetoid j) 2).Finite,
      ∑ T ∈ hf.toFinset, T.ncard * (T.ncard - 1) ≤ 2 * M ∧
      (bigPackets (torsionSetoid j) 2).ncard ≤ M := by
  classical
  set S := {x : J | IsOfFinAddOrder x ∧ ∃ f : Fin 2 ↪ C, x = j (f 1) - j (f 0)}
  set φ : (Fin 2 ↪ C) → J := fun f => j (f 1) - j (f 0)
  have hmaps : ∀ f ∈ packetTuples (torsionSetoid j) 2, φ f ∈ S := fun f hf => ⟨hf 1 0, f, rfl⟩
  have hfin' : (packetTuples (torsionSetoid j) 2).Finite := by
    refine Set.Finite.subset (hfin.preimage' (f := φ) fun x _ => ?_) hmaps
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htc
    have ha : φ a = x := ht (by simp)
    have hb : φ b = x := ht (by simp)
    have hc : φ c = x := ht (by simp)
    rcases delta_two_fibre hi h a b c (ha.trans hb.symm) (ha.trans hc.symm) with e | e | e
    · exact hab e
    · exact hac e
    · exact hbc e
  have hcard : (packetTuples (torsionSetoid j) 2).ncard ≤ 2 * M := by
    rw [Set.ncard_eq_toFinset_card _ hfin']
    have h1 := Finset.card_le_mul_card_image (f := φ) hfin'.toFinset 2 fun x _ => by
      by_contra hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
      rw [Finset.mem_filter] at ha hb hc'
      rcases delta_two_fibre hi h a b c (ha.2.trans hb.2.symm) (ha.2.trans hc'.2.symm)
        with e | e | e
      · exact hab e
      · exact hac e
      · exact hbc e
    refine h1.trans (Nat.mul_le_mul_left 2 (le_trans ?_ hM))
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    rw [Set.Finite.mem_toFinset] at hf ⊢
    exact hmaps f hf
  obtain ⟨-, hf, h1, h2⟩ := packet_count (torsionSetoid j) (by norm_num) hfin' hcard
  refine ⟨hf, ?_, by
    have : Nat.factorial 2 = 2 := rfl
    rw [this] at h2
    omega⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_)) h1
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  ac_rfl

end EffectiveUniformMM
