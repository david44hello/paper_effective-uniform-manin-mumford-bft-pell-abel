/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Orders of finite symplectic groups and the congruence subgroups of level `192`

The bound `|Sp_{2g}(ℤ/N)| ≤ N^{g(2g+1)}`, the size bound `s(g, m) = 2^{16g² + 8g + 2m}`, and the two
conjugations that carry the principal congruence subgroup of level `192` into levels `48` and `24`.
Mathlib's symplectic group is defined by `A J Aᵀ = J` with `J = (0, -1; 1, 0)`, the same group as
for `Ω = -J`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ}

/-! ### The order of a finite symplectic group -/

section Order

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- If column `i` of a symplectic matrix `A` is the unit vector `e_i`, then row `i` of `J A` is row
`i` of `J`. -/
private lemma J_mul_apply_of_col {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : A ∈ symplecticGroup l R)
    {i : l ⊕ l} (hi : ∀ j, A j i = (1 : Matrix (l ⊕ l) (l ⊕ l) R) j i) (k : l ⊕ l) :
    (J l R * A) i k = J l R i k := by
  have key := congrFun (congrFun (SymplecticGroup.mem_iff'.1 hA) i) k
  rw [Matrix.mul_assoc, Matrix.mul_apply] at key
  simpa [hi, Matrix.one_apply] using key

/-- Multiplication by `J` permutes the rows up to sign, so row `i` of `J A` determines the row of
`A` at the partner index `i.swap`. -/
private lemma apply_swap_eq {A B : Matrix (l ⊕ l) (l ⊕ l) R} {i k : l ⊕ l}
    (h : (J l R * A) i k = (J l R * B) i k) : A i.swap k = B i.swap k := by
  rcases i with i | i <;>
    simpa [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h

/-- The symplectic matrices whose columns with index in `T` are the unit vectors. -/
private noncomputable def fixing [Finite R] (T : Finset (l ⊕ l)) :
    Finset (symplecticGroup l R) := by
  classical
  exact letI := Fintype.ofFinite (symplecticGroup l R)
    Finset.univ.filter fun M => ∀ i ∈ T, ∀ j, M.1 j i = (1 : Matrix (l ⊕ l) (l ⊕ l) R) j i

private lemma mem_fixing [Finite R] {T : Finset (l ⊕ l)} {M : symplecticGroup l R} :
    M ∈ fixing T ↔ ∀ i ∈ T, ∀ j, M.1 j i = (1 : Matrix (l ⊕ l) (l ⊕ l) R) j i := by
  simp [fixing]

/-- One step of the stabiliser chain: column `k` of an element of `fixing T` has at most
`|R| ^ |Tᶜ|` values, and the elements with a given column `k` inject into `fixing (insert k T)`. -/
private lemma card_fixing_le_mul [Finite R] (T : Finset (l ⊕ l)) (k : l ⊕ l) :
    (fixing (R := R) T).card ≤ (fixing (R := R) (insert k T)).card * Nat.card R ^ Tᶜ.card := by
  classical
  let := Fintype.ofFinite R
  let col : symplecticGroup l R → (l ⊕ l → R) := fun M j => M.1 j k
  refine (Finset.card_le_mul_card_image (f := col) _ (fixing (R := R) (insert k T)).card
    fun b hb => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · -- the fibre over `b = M₀ e_k` is carried into `fixing (insert k T)` by `M ↦ M₀⁻¹ M`
    obtain ⟨M₀, hM₀, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.card_le_card_of_injOn (fun M => M₀⁻¹ * M) (fun M hM => ?_)
      fun M _ M' _ h => mul_left_cancel h
    obtain ⟨hMT, hMk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hM)
    refine Finset.mem_coe.2 (mem_fixing.2 fun i hi j => ?_)
    have hcol : ∀ a, M.1 a i = M₀.1 a i := by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact fun a => congrFun hMk a
      · exact fun a => (mem_fixing.1 hMT i hi a).trans (mem_fixing.1 hM₀ i hi a).symm
    have hone : (M₀⁻¹ * M₀).1 j i = (1 : Matrix (l ⊕ l) (l ⊕ l) R) j i := by
      rw [inv_mul_cancel]; rfl
    rw [← hone, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [hcol a]
  · -- a column is determined by its coordinates at the partners of the indices outside `T`
    have hcard : (Finset.univ : Finset ({i // i ∈ Tᶜ} → R)).card = Nat.card R ^ Tᶜ.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Nat.card_eq_fintype_card]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun c i => c i.1.swap) (fun _ _ => by simp) ?_
    intro c hc c' hc' h
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    obtain ⟨M', hM', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
    funext j
    obtain ⟨i, rfl⟩ : ∃ i : l ⊕ l, j = i.swap := ⟨j.swap, (Sum.swap_swap j).symm⟩
    by_cases hi : i ∈ T
    · exact apply_swap_eq ((J_mul_apply_of_col M.2 (mem_fixing.1 hM i hi) k).trans
        (J_mul_apply_of_col M'.2 (mem_fixing.1 hM' i hi) k).symm)
    · exact congrFun h ⟨i, Finset.mem_compl.2 hi⟩

/-- The stabiliser chain: `|fixing T| ≤ |R| ^ (1 + 2 + ⋯ + |Tᶜ|)`. -/
private lemma card_fixing_le [Finite R] (r : ℕ) (T : Finset (l ⊕ l)) (hT : Tᶜ.card = r) :
    (fixing (R := R) T).card ≤ Nat.card R ^ ∑ i ∈ Finset.range (r + 1), i := by
  induction r generalizing T with
  | zero =>
    have hT' : ∀ i, i ∈ T := fun i => by
      by_contra hi
      exact Finset.notMem_empty i (Finset.card_eq_zero.1 hT ▸ Finset.mem_compl.2 hi)
    have h1 : (fixing (R := R) T).card ≤ 1 := by
      refine Finset.card_le_one.2 fun M hM M' hM' => Subtype.ext (Matrix.ext fun j i => ?_)
      rw [mem_fixing.1 hM i (hT' i) j, mem_fixing.1 hM' i (hT' i) j]
    simpa using h1
  | succ r ih =>
    obtain ⟨k, hk⟩ : Tᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hins : (insert k T)ᶜ.card = r := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem hk, hT, Nat.add_sub_cancel]
    calc (fixing (R := R) T).card
        ≤ (fixing (R := R) (insert k T)).card * Nat.card R ^ Tᶜ.card := card_fixing_le_mul T k
      _ ≤ Nat.card R ^ (∑ i ∈ Finset.range (r + 1), i) * Nat.card R ^ (r + 1) := by
          rw [hT]; exact Nat.mul_le_mul_right _ (ih _ hins)
      _ = Nat.card R ^ ∑ i ∈ Finset.range (r + 1 + 1), i := by
          rw [← pow_add, Finset.sum_range_succ _ (r + 1)]

end Order

/-- The size bound `s(g, m) = 2^{16g² + 8g + 2m}`. -/
def datumBound (g m : ℕ) : ℕ := 2 ^ (16 * g ^ 2 + 8 * g + 2 * m)

/-- **Order bound.** `|Sp_{2g}(ℤ/N)| ≤ N^{g(2g+1)}`. -/
theorem card_symplecticGroup_le (g N : ℕ) [NeZero N] :
    Nat.card (symplecticGroup (Fin g) (ZMod N)) ≤ N ^ (g * (2 * g + 1)) := by
  have hcard : (∅ : Finset (Fin g ⊕ Fin g))ᶜ.card = 2 * g := by simp [two_mul]
  have hsum : ∑ i ∈ Finset.range (2 * g + 1), i = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    rw [Nat.add_sub_cancel] at h
    nlinarith
  have hall : ∀ M : symplecticGroup (Fin g) (ZMod N), M ∈ fixing ∅ :=
    fun M => mem_fixing.2 fun i hi => absurd hi (Finset.notMem_empty i)
  have h := card_fixing_le (R := ZMod N) (2 * g) ∅ hcard
  rw [Nat.card_zmod, hsum] at h
  rwa [Nat.card_congr (Equiv.subtypeUnivEquiv hall).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The index estimate at level `64`: `|Sp_{2g}(ℤ/64)| < 2^{16g² + 8g}` for `g ≥ 1`. -/
theorem card_symplecticGroup_sixtyFour_lt (hg : 1 ≤ g) :
    Nat.card (symplecticGroup (Fin g) (ZMod 64)) < 2 ^ (16 * g ^ 2 + 8 * g) := by
  refine (card_symplecticGroup_le g 64).trans_lt ?_
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- **Index bound at level `192`.** For `g, m ≥ 1`,
`|Sp_{2g}(ℤ/192)| · 2^{m-1} · 2^m < 2^{16g² + 8g + 2m - 1} < s(g, m)`. -/
theorem card_mul_lt_datumBound (hg : 1 ≤ g) (hm : 1 ≤ m) :
    Nat.card (symplecticGroup (Fin g) (ZMod 192)) * 2 ^ (m - 1) * 2 ^ m <
        2 ^ (16 * g ^ 2 + 8 * g + 2 * m - 1) ∧
      2 ^ (16 * g ^ 2 + 8 * g + 2 * m - 1) < datumBound g m := by
  refine ⟨?_, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  -- `192 < 2 ^ 8` and the exponent `g (2g + 1)` is positive
  have hgroup : Nat.card (symplecticGroup (Fin g) (ZMod 192)) < 2 ^ (16 * g ^ 2 + 8 * g) := by
    refine (card_symplecticGroup_le g 192).trans_lt ?_
    have hexp : 16 * g ^ 2 + 8 * g = 8 * (g * (2 * g + 1)) := by ring
    rw [hexp, pow_mul 2 8]
    exact Nat.pow_lt_pow_left (by norm_num : 192 < 2 ^ 8) (by positivity)
  have hsplit : 16 * g ^ 2 + 8 * g + 2 * m - 1 = 16 * g ^ 2 + 8 * g + (m - 1) + m := by omega
  rw [hsplit, pow_add, pow_add]
  gcongr

/-- The rank `n(g, m) = 2g² + (2m+1)g + m + 1` and the level `192` are at most `s(g, m)`. -/
theorem rank_le_datumBound (hg : 1 ≤ g) (hm : 1 ≤ m) :
    2 * g ^ 2 + (2 * m + 1) * g + m + 1 ≤ datumBound g m ∧ 192 ≤ datumBound g m := by
  have hg2 : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg
  constructor
  · -- compare with the product `(16g² + 8g) (2m + 1)`, using `x < 2 ^ x`
    have h1 : 16 * g ^ 2 + 8 * g < 2 ^ (16 * g ^ 2 + 8 * g) := Nat.lt_two_pow_self
    have h2 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
    calc 2 * g ^ 2 + (2 * m + 1) * g + m + 1
        ≤ (16 * g ^ 2 + 8 * g) * (2 * m + 1) := by nlinarith
      _ ≤ 2 ^ (16 * g ^ 2 + 8 * g) * 2 ^ (2 * m) := Nat.mul_le_mul h1.le h2
      _ = datumBound g m := (pow_add _ _ _).symm
  · calc 192 ≤ 2 ^ 8 := by norm_num
      _ ≤ datumBound g m := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `γ` lies in the principal congruence subgroup `Γ(N)` of `Sp_{2g}(ℤ)`. -/
def IsPrincipal (N : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ γ.map (Int.castRingHom (ZMod N)) = 1

/-- The congruence `γ ≡ 1 mod N`, entry by entry. -/
private lemma map_eq_one_iff {n : Type*} [DecidableEq n] {N : ℕ} {M : Matrix n n ℤ} :
    M.map (Int.castRingHom (ZMod N)) = 1 ↔ ∀ i j, (N : ℤ) ∣ M i j - (1 : Matrix n n ℤ) i j := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Matrix.map_apply]
  simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ZMod N)]

/-- `γ` lies in Igusa's subgroup `Γ(4, 8)`: `γ ≡ 1 mod 4`, and the diagonals of `Aᵀ C` and `Bᵀ D`
vanish modulo `8`. -/
def IsIgusaFourEight (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  IsPrincipal 4 γ ∧
    (∀ i, (8 : ℤ) ∣ (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁) i i) ∧
    ∀ i, (8 : ℤ) ∣ (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂) i i

/-- The matrix `S_c = diag(c 1_g, 1_g)`. -/
def scalingMatrix (g : ℕ) (c : ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (c • 1) 0 0 1

/-- Conjugation by `S_c` carries `Γ(c K)` into `Γ(K)`:
`S_c (A, B; C, D) S_c⁻¹ = (A, c B; C / c, D)`. -/
private lemma exists_conj {c : ℤ} (hc : c ≠ 0) {K N : ℕ} (hN : (N : ℤ) = c * K)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : IsPrincipal N γ) :
    ∃ γ', IsPrincipal K γ' ∧ scalingMatrix g c * γ = γ' * scalingMatrix g c := by
  obtain ⟨hsymp, hmod⟩ := hγ
  rw [map_eq_one_iff] at hmod
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  have hKN : (K : ℤ) ∣ N := hN ▸ dvd_mul_left _ _
  -- `C = c C'` with `K ∣ C'`
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin g) (Fin g) ℤ, C = c • (K : ℤ) • X := by
    have h : ∀ i j, (N : ℤ) ∣ C i j := fun i j => by simpa using hmod (.inr i) (.inl j)
    choose X hX using h
    refine ⟨Matrix.of X, Matrix.ext fun i j => ?_⟩
    rw [hX, hN, mul_assoc]; rfl
  generalize hC' : (K : ℤ) • X = C' at hX
  subst hX
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 hsymp
  refine ⟨fromBlocks A (c • B) C' D, ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩,
    map_eq_one_iff.2 ?_⟩, ?_⟩
  · refine smul_right_injective _ hc ?_
    simpa only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul] using h1
  · simpa only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul] using congrArg (c • ·) h2
  · simpa only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul] using h3
  · rintro (i | i) (j | j)
    · simpa [Matrix.one_apply] using hKN.trans (hmod (.inl i) (.inl j))
    · have h : (K : ℤ) ∣ B i j := hKN.trans (by simpa using hmod (.inl i) (.inr j))
      rw [fromBlocks_apply₁₂, Matrix.one_apply_ne Sum.inl_ne_inr, sub_zero, Matrix.smul_apply]
      exact h.mul_left c
    · rw [fromBlocks_apply₂₁, Matrix.one_apply_ne Sum.inr_ne_inl, sub_zero, ← hC',
        Matrix.smul_apply]
      exact dvd_mul_right _ _
    · simpa [Matrix.one_apply] using hKN.trans (hmod (.inr i) (.inr j))
  · simp only [scalingMatrix, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      mul_one, zero_mul, mul_zero, add_zero, zero_add]

/-- **Conjugation to level `48`.** For `γ ∈ Γ(192)`, `S₄ γ S₄⁻¹` is integral and lies in `Γ(48)`. -/
theorem exists_conj_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : IsPrincipal 192 γ) :
    ∃ γ', IsPrincipal 48 γ' ∧ scalingMatrix g 4 * γ = γ' * scalingMatrix g 4 :=
  exists_conj (by norm_num) (by norm_num) hγ

/-- **Conjugation to level `24`.** For `γ ∈ Γ(192)`, `S₈ γ S₈⁻¹` is integral and lies in `Γ(24)`. -/
theorem exists_conj_eight {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : IsPrincipal 192 γ) :
    ∃ γ', IsPrincipal 24 γ' ∧ scalingMatrix g 8 * γ = γ' * scalingMatrix g 8 :=
  exists_conj (by norm_num) (by norm_num) hγ

/-- If `8 ∣ N` then `Γ(N)` is contained in `Γ(4, 8)`, and `det D ≡ 1 mod 8`. -/
theorem IsPrincipal.isIgusaFourEight {N : ℕ} (hN : 8 ∣ N)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : IsPrincipal N γ) :
    IsIgusaFourEight γ ∧ γ.toBlocks₂₂.det ≡ 1 [ZMOD 8] := by
  obtain ⟨hsymp, hmod⟩ := hγ
  rw [map_eq_one_iff] at hmod
  have h8 : ∀ i j, (8 : ℤ) ∣ γ i j - (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j :=
    fun i j => (Int.natCast_dvd_natCast.2 hN).trans (hmod i j)
  refine ⟨⟨⟨hsymp, map_eq_one_iff.2 fun i j => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact (by norm_num : ((4 : ℕ) : ℤ) ∣ 8).trans (h8 i j)
  · -- `C ≡ 0 mod 8`
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    simpa [toBlocks₂₁] using h8 (.inr j) (.inl i)
  · -- `B ≡ 0 mod 8`
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_right ?_ _
    simpa [toBlocks₁₂] using h8 (.inl j) (.inr i)
  · -- `D ≡ 1 mod 8`
    have hD : γ.toBlocks₂₂.map (Int.castRingHom (ZMod 8)) = 1 :=
      map_eq_one_iff.2 fun i j => by
        simpa [Matrix.one_apply, toBlocks₂₂] using h8 (.inr i) (.inr j)
    refine (ZMod.intCast_eq_intCast_iff _ _ 8).1 ?_
    have hdet := (Int.castRingHom (ZMod 8)).map_det γ.toBlocks₂₂
    rw [RingHom.mapMatrix_apply, hD, det_one] at hdet
    simpa using hdet

end EffectiveUniformMM
