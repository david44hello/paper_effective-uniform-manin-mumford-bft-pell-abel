/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Counting the theta-nulls that vanish along a boundary ray

Let `R ≠ 0` be an integral positive-semidefinite `g × g` matrix. A half-integer vector `m' = p/2`
with `p ∈ 𝔽₂^g` lies in `V_R` if `R(n + m') = 0` for some `n ∈ ℤ^g`. Then `V_R` is a proper
subspace, so at least `2^{2g-2}` even characteristics `(m', m'')` have `m' ∉ V_R`, and for each of
them `½ (n+m')ᵀ R (n+m') ≥ 1/8` for all `n`. This is the vanishing order behind the slope
`2^{g-2}(2^g+1) / 2^{2g-2} = 1 + 2^{-g}`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Finset

variable {g : ℕ}

/-- The subspace `V_R ⊆ 𝔽₂^g` of those `p` for which `R v = 0` for some integral `v ≡ p mod 2`; with
`v = 2(n + m')` this is the condition `R(n + m') = 0`, `m' = p/2`. -/
def kernelParity (R : Matrix (Fin g) (Fin g) ℤ) : Submodule (ZMod 2) (Fin g → ZMod 2) where
  carrier := {p | ∃ v : Fin g → ℤ, R *ᵥ v = 0 ∧ ∀ i, ((v i : ℤ) : ZMod 2) = p i}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨v, hv, hvp⟩ ⟨u, hu, huq⟩
    exact ⟨v + u, by rw [mulVec_add, hv, hu, add_zero], fun i => by simp [hvp i, huq i]⟩
  smul_mem' := by
    rintro c p ⟨v, hv, hvp⟩
    refine ⟨(c.val : ℤ) • v, by rw [mulVec_smul, hv, smul_zero], fun i => ?_⟩
    simp [hvp i]

/-- The even half-integer characteristics `(p/2, q/2)`: those with `p · q = 0` in `𝔽₂`. -/
def evenCharacteristics (g : ℕ) : Finset ((Fin g → ZMod 2) × (Fin g → ZMod 2)) :=
  {x | x.1 ⬝ᵥ x.2 = 0}

/-- For `R ≠ 0` the subspace `V_R` is proper. -/
theorem kernelParity_ne_top {R : Matrix (Fin g) (Fin g) ℤ} (hR : R ≠ 0) : kernelParity R ≠ ⊤ := by
  intro htop
  -- lift each basis vector `e_j` to an integral kernel vector `V j`
  have key : ∀ j : Fin g, ∃ v : Fin g → ℤ, R *ᵥ v = 0 ∧
      ∀ i, ((v i : ℤ) : ZMod 2) = (Pi.single j 1 : Fin g → ZMod 2) i := fun j => by
    have hj : (Pi.single j 1 : Fin g → ZMod 2) ∈ kernelParity R := htop ▸ Submodule.mem_top
    exact hj
  choose V hV hVp using key
  -- the matrix `M` with these columns satisfies `R M = 0` and `M ≡ 1 mod 2`
  let M : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => V j i
  have hRM : R * M = 0 := by
    ext i j
    exact congrFun (hV j) i
  have hM : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
    ext i j
    simp [M, hVp, Matrix.one_apply, Pi.single_apply]
  -- so `det M` is odd, hence nonzero
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := RingHom.map_det (Int.castRingHom (ZMod 2)) M
    rw [hM, det_one, h0, map_zero] at h1
    exact zero_ne_one h1
  -- multiply `R M = 0` by the adjugate
  have hsmul : M.det • R = 0 := by
    have h2 : R * (M * M.adjugate) = 0 := by rw [← Matrix.mul_assoc, hRM, Matrix.zero_mul]
    rwa [mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h2
  exact hR ((smul_eq_zero.mp hsmul).resolve_left hdet)

/-- For `R ≠ 0`, `|V_R| ≤ 2^{g-1}`. -/
theorem card_kernelParity_le {R : Matrix (Fin g) (Fin g) ℤ} (hR : R ≠ 0) :
    Nat.card (kernelParity R) ≤ 2 ^ (g - 1) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hlt := Submodule.finrank_lt (kernelParity_ne_top hR)
  rw [Module.finrank_fin_fun] at hlt
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- Every nonzero `p` has exactly `2^{g-1}` partners `q` with `(p, q)` even. -/
theorem card_even_partners {p : Fin g → ZMod 2} (hp : p ≠ 0) :
    #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} = 2 ^ (g - 1) := by
  -- the partners are the kernel of the nonzero functional `q ↦ p · q`
  let f : Module.Dual (ZMod 2) (Fin g → ZMod 2) := dotProductBilin (ZMod 2) (ZMod 2) p
  have hf : f ≠ 0 := fun h => hp (dotProduct_eq_zero p fun w => LinearMap.congr_fun h w)
  have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [Module.finrank_fin_fun] at hrank
  have hcard : Nat.card (LinearMap.ker f) = #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} :=
    Nat.subtype_card _ fun q => by simp [f]
  rw [← hcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    Nat.eq_sub_of_add_eq hrank]

/-- Counting even characteristics `(p, q)` with a condition on `p`, fibre by fibre over `p`. -/
private lemma card_even_filter (P : (Fin g → ZMod 2) → Prop) [DecidablePred P] :
    #{x ∈ evenCharacteristics g | P x.1} =
      ∑ p : Fin g → ZMod 2 with P p, #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} := by
  simp only [evenCharacteristics, filter_filter, card_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : P p <;> simp [h]

/-- The space `𝔽₂^g` has `2^g` elements. -/
private lemma card_parity (g : ℕ) : #(univ : Finset (Fin g → ZMod 2)) = 2 ^ g := by
  simp [ZMod.card]

/-- There are `2^{g-1}(2^g + 1)` even characteristics, for `g ≥ 1`. -/
theorem card_evenCharacteristics (hg : 1 ≤ g) :
    #(evenCharacteristics g) = 2 ^ (g - 1) * (2 ^ g + 1) := by
  have hsum : #(evenCharacteristics g) =
      ∑ p : Fin g → ZMod 2, #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} := by
    simpa using card_even_filter (g := g) fun _ => True
  -- the fibre over `p = 0` is everything, every other fibre has `2^{g-1}` elements
  have hzero : #{q : Fin g → ZMod 2 | (0 : Fin g → ZMod 2) ⬝ᵥ q = 0} = 2 ^ g := by
    simp [ZMod.card]
  have hrest : ∑ p ∈ univ.erase (0 : Fin g → ZMod 2), #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} =
      (2 ^ g - 1) * 2 ^ (g - 1) := by
    rw [sum_congr rfl fun p hp => card_even_partners (ne_of_mem_erase hp), sum_const,
      card_erase_of_mem (mem_univ _), card_parity, smul_eq_mul]
  rw [hsum, ← add_sum_erase univ _ (mem_univ (0 : Fin g → ZMod 2)), hzero, hrest]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := k))
  have hsub : 2 ^ (k + 1) - 1 = 2 * b + 1 := by rw [pow_succ, hb]; omega
  rw [hsub, Nat.add_sub_cancel, pow_succ, hb]
  ring

open Classical in
/-- **The count.** For `R ≠ 0` at least `2^{2g-2}` even characteristics `(p, q)` have `p ∉ V_R`. -/
theorem two_pow_le_card_even_not_mem {R : Matrix (Fin g) (Fin g) ℤ} (hR : R ≠ 0) :
    2 ^ (2 * g - 2) ≤ #{x ∈ evenCharacteristics g | x.1 ∉ kernelParity R} := by
  -- `R ≠ 0` forces `g ≥ 1`
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · exact absurd (Subsingleton.elim R 0) hR
    · exact h
  -- at least `2^{g-1}` vectors `p` lie outside `V_R`
  have hin : #{p : Fin g → ZMod 2 | p ∈ kernelParity R} ≤ 2 ^ (g - 1) := by
    rw [← Nat.subtype_card (p := (· ∈ kernelParity R)) _ fun p => by simp]
    exact card_kernelParity_le hR
  have hout : 2 ^ (g - 1) ≤ #{p : Fin g → ZMod 2 | p ∉ kernelParity R} := by
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin g → ZMod 2)))
      (· ∈ kernelParity R)
    rw [card_parity] at hadd
    have hpow : 2 ^ g = 2 ^ (g - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hg]
    omega
  -- each of them is nonzero, so it has `2^{g-1}` partners
  have hfib : ∀ p ∈ ({p : Fin g → ZMod 2 | p ∉ kernelParity R} : Finset _),
      #{q : Fin g → ZMod 2 | p ⬝ᵥ q = 0} = 2 ^ (g - 1) := fun p hp =>
    card_even_partners fun h0 => (mem_filter.mp hp).2 (h0 ▸ (kernelParity R).zero_mem)
  rw [card_even_filter fun p => p ∉ kernelParity R, sum_congr rfl hfib, sum_const, smul_eq_mul]
  calc 2 ^ (2 * g - 2) = 2 ^ (g - 1) * 2 ^ (g - 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hout

/-- **The order of vanishing.** If `R` is positive semidefinite and `p ∉ V_R`, then
`½ (n + p/2)ᵀ R (n + p/2) ≥ 1/8` for every `n ∈ ℤ^g`. -/
theorem one_eighth_le_form {R : Matrix (Fin g) (Fin g) ℤ}
    (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) {p : Fin g → ZMod 2} (hp : p ∉ kernelParity R)
    (n : Fin g → ℤ) :
    (1 : ℝ) / 8 ≤ 1 / 2 * ((fun i => (n i : ℝ) + ((p i).val : ℝ) / 2) ⬝ᵥ
      R.map ((↑) : ℤ → ℝ) *ᵥ fun i => (n i : ℝ) + ((p i).val : ℝ) / 2) := by
  -- the integral vector `v = 2n + p` is congruent to `p` mod 2, so `R v ≠ 0`
  let v : Fin g → ℤ := fun i => 2 * n i + ((p i).val : ℤ)
  let w : Fin g → ℝ := fun i => (v i : ℝ)
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hv : R *ᵥ v ≠ 0 := fun h => hp ⟨v, h, fun i => by simp [v, htwo]⟩
  have hmul : ∀ i, (R.map ((↑) : ℤ → ℝ) *ᵥ w) i = (((R *ᵥ v) i : ℤ) : ℝ) := fun i => by
    simp [mulVec, dotProduct, w]
  have hform : w ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ w = ((v ⬝ᵥ R *ᵥ v : ℤ) : ℝ) := by
    simp [dotProduct, hmul, w]
  -- the integer `vᵀ R v` is nonnegative and nonzero, hence at least `1`
  have hnonneg : 0 ≤ w ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ w := by
    simpa using hR.dotProduct_mulVec_nonneg w
  have hne : w ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ w ≠ 0 := fun h0 => hv <| by
    have hzero := (hR.dotProduct_mulVec_zero_iff (x := w)).mp (by simpa using h0)
    funext i
    have hi := congrFun hzero i
    rw [hmul i] at hi
    simpa using hi
  have hone : (1 : ℝ) ≤ w ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ w := by
    rw [hform] at hnonneg hne ⊢
    have h0 : 0 ≤ v ⬝ᵥ R *ᵥ v := by exact_mod_cast hnonneg
    have h1 : v ⬝ᵥ R *ᵥ v ≠ 0 := by exact_mod_cast hne
    exact_mod_cast (by omega : 1 ≤ v ⬝ᵥ R *ᵥ v)
  -- the form at `n + p/2 = v/2` is a quarter of the form at `v`
  have hhalf : (fun i => (n i : ℝ) + ((p i).val : ℝ) / 2) = (1 / 2 : ℝ) • w := by
    funext i
    simp only [w, v, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hhalf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linarith

/-- **The slope.** `2^{g-2}(2^g+1) / 2^{2g-2} = 1 + 2^{-g} ≤ 3/2 < g + 1` for `g ≥ 1`. -/
theorem slope_eq_and_lt (hg : 1 ≤ g) :
    (2 : ℝ) ^ ((g : ℤ) - 2) * (2 ^ g + 1) / 2 ^ (2 * g - 2) = 1 + (2 ^ g)⁻¹ ∧
      1 + ((2 : ℝ) ^ g)⁻¹ ≤ 3 / 2 ∧ (3 : ℝ) / 2 < g + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : (2 : ℝ) ^ (2 * g - 2) = (2 ^ g) ^ 2 / 4 := by
      rw [eq_div_iff (by norm_num), ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    rw [hsq, zpow_sub₀ two_ne_zero, zpow_natCast]
    have hne : (2 : ℝ) ^ g ≠ 0 := by positivity
    field_simp
    norm_num
  · have htwo : (2 : ℝ) ≤ 2 ^ g := le_self_pow₀ one_le_two (by omega)
    have hinv : ((2 : ℝ) ^ g)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos htwo
    linarith
  · have hcast : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith

end EffectiveUniformMM
