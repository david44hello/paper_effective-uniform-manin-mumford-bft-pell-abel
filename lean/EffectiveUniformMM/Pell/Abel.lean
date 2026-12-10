/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.Convergents

/-!
# Abel's theorem: the polynomial Pell equation and periodic continued fractions

For `D` monic, squarefree, of degree `2g + 2` over a field of characteristic `≠ 2`, the equation
`A² - D B² = 1` has a solution with `B ≠ 0` if and only if the continued fraction of `√D` in
`K((1/X))` is eventually periodic. Every solution with `deg A = N` gives a period of length at
most `2 (N - g)`, starting at the first partial quotient after the integral part.

The period bound comes from a reflection of the expansion: if `Q_r` is constant, then
`(P_(r-j+1), Q_(r-j)) = (P_(r+j), Q_(r+j))` for `0 ≤ j ≤ r`, so the expansion repeats after
`2 r` steps, whatever the constant `Q_r` and the parity of `r` are.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K] {D : K[X]} {s : LaurentSeries K}

theorem cfPQ_zero : cfPQ D s 0 = (0, 1) := rfl

theorem partialQuot_eq_polyPart_div (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    partialQuot s n = polyPart ((toInf K (cfPQ D s n).1 + s) / toInf K (cfPQ D s n).2) := by
  rw [← cfPQ_alpha hs hr n, mul_div_cancel_left₀ _ (toInf_ne_zero (cfQ_ne_zero hs hr n)),
    partialQuot]

/-- For `n ≥ 1` the partial quotient `aₙ` can be read off from `(Pₙ₊₁, Qₙ)`. -/
theorem partialQuot_eq_polyPart_reflect (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree)
    (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    partialQuot s (n + 1) =
      polyPart ((toInf K (cfPQ D s (n + 2)).1 + s) / toInf K (cfPQ D s (n + 1)).2) := by
  symm
  apply polyPart_eq
  have hQ := toInf_ne_zero (cfQ_ne_zero hs hr (n + 1))
  have : (toInf K (cfPQ D s (n + 2)).1 + s) / toInf K (cfPQ D s (n + 1)).2 -
      toInf K (partialQuot s (n + 1)) =
      -((toInf K (cfPQ D s (n + 1)).1 - s) / toInf K (cfPQ D s (n + 1)).2) := by
    rw [cfPQ_succ_fst (n + 1), map_sub, map_mul]
    field_simp
    ring
  rw [this]
  exact (small_conj h2 hD0 hs hr n).neg

theorem Small.mul_C {f : LaurentSeries K} (hf : Small f) (c : K) :
    Small (f * toInf K (Polynomial.C c)) := by
  intro j hj
  have : toInf K (Polynomial.C c) = HahnSeries.C c := by simp [toInf]
  rw [this, mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hf j hj, smul_zero]

theorem eq_of_small_sub {p q : K[X]} {f : LaurentSeries K} (hp : Small (toInf K p - f))
    (hq : Small (toInf K q - f)) : p = q := by
  have h1 : polyPart f = p := polyPart_eq (by simpa using hp.neg)
  have h2 : polyPart f = q := polyPart_eq (by simpa using hq.neg)
  rw [← h1, h2]

/-- The reflection of the expansion about an index `r` with `Q_r` constant. -/
theorem cfPQ_reflect (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree) (hs : s ^ 2 = toInf K D)
    (hr : NoRel s) {m : ℕ} {κ : K} (hκ : (cfPQ D s (m + 1)).2 = Polynomial.C κ) (j i : ℕ)
    (hij : i + j = m + 1) :
    (cfPQ D s (i + 1)).1 = (cfPQ D s (m + 1 + j)).1 ∧
      (cfPQ D s i).2 = (cfPQ D s (m + 1 + j)).2 := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = m + 1 := by omega
    refine ⟨?_, rfl⟩
    have hκ0 : κ ≠ 0 := by
      intro h; exact cfQ_ne_zero hs hr (m + 1) (by rw [hκ, h, Polynomial.C_0])
    have hκ0' : toInf K (Polynomial.C κ) ≠ 0 := toInf_ne_zero (Polynomial.C_ne_zero.2 hκ0)
    have s1 := (small_conj h2 hD0 hs hr m).mul_C κ
    rw [hκ, div_mul_cancel₀ _ hκ0'] at s1
    have s2 := (small_sub_polyPart (completeQuot s (m + 1))).neg.mul_C κ
    have e2 : -(completeQuot s (m + 1) - toInf K (polyPart (completeQuot s (m + 1)))) *
        toInf K (Polynomial.C κ) = toInf K (cfPQ D s (m + 1 + 1)).1 - s := by
      have := cfPQ_alpha hs hr (m + 1)
      rw [cfPQ_succ_fst (m + 1), map_sub, map_mul]
      rw [hκ] at this ⊢
      rw [partialQuot]
      linear_combination -this
    rw [e2] at s2
    exact eq_of_small_sub s2 s1
  | succ j ih =>
    obtain ⟨h3, h4⟩ := ih (i + 1) (by omega)
    have ha : partialQuot s (i + 1) = partialQuot s (m + 1 + j) := by
      rw [partialQuot_eq_polyPart_reflect h2 hD0 hs hr i,
        partialQuot_eq_polyPart_div hs hr (m + 1 + j), h3, h4]
    have e1 := cfPQ_succ_fst (D := D) (s := s) (i + 1)
    have e2 := cfPQ_succ_fst (D := D) (s := s) (m + 1 + j)
    have hP : (cfPQ D s (i + 1)).1 = (cfPQ D s (m + 1 + (j + 1))).1 := by
      rw [← add_assoc, e2, ← ha, ← h4, ← h3, e1]; ring
    refine ⟨hP, ?_⟩
    have n1 := cfPQ_norm hs hr i
    have n2 := cfPQ_norm hs hr (m + 1 + j)
    rw [add_assoc (m + 1) j 1] at n2
    rw [← hP, ← h4] at n2
    apply mul_right_cancel₀ (cfQ_ne_zero hs hr (i + 1))
    linear_combination n1 - n2

/-- If `Q_r` is constant, `r ≥ 1`, the expansion has period `2 r` from the index `1` on. -/
theorem cfPQ_period_of_const (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree)
    (hs : s ^ 2 = toInf K D) (hr : NoRel s) {m : ℕ} {κ : K}
    (hκ : (cfPQ D s (m + 1)).2 = Polynomial.C κ) :
    cfPQ D s (1 + 2 * (m + 1)) = cfPQ D s 1 := by
  obtain ⟨h3, h4⟩ := cfPQ_reflect h2 hD0 hs hr hκ (m + 1) 0 (by omega)
  have hP1 : (cfPQ D s (0 + 1)).1 = partialQuot s 0 := by simp [cfPQ]
  have hQ0 : (cfPQ D s 0).2 = 1 := rfl
  rw [hP1] at h3
  rw [hQ0] at h4
  have hidx : 1 + 2 * (m + 1) = m + 1 + (m + 1) + 1 := by ring
  have ha : partialQuot s (m + 1 + (m + 1)) = Polynomial.C 2 * partialQuot s 0 := by
    rw [partialQuot_eq_polyPart_div hs hr, ← h3, ← h4, map_one, div_one]
    apply polyPart_eq
    have : toInf K (partialQuot s 0) + s - toInf K (Polynomial.C 2 * partialQuot s 0) =
        s - toInf K (polyPart s) := by
      rw [map_mul, toInf_C_two]; simp only [partialQuot, completeQuot]; ring
    rw [this]
    exact small_sub_polyPart s
  have hP : (cfPQ D s (1 + 2 * (m + 1))).1 = (cfPQ D s 1).1 := by
    have hP1' : (cfPQ D s 1).1 = partialQuot s 0 := hP1
    rw [hidx, cfPQ_succ_fst, ← h3, ← h4, ha, hP1',
      show Polynomial.C (2 : K) = (2 : K[X]) from map_ofNat Polynomial.C 2]
    ring
  refine Prod.ext hP ?_
  have n1 := cfPQ_norm hs hr 0
  have n2 := cfPQ_norm hs hr (m + 1 + (m + 1))
  rw [← hidx, hP, ← h4] at n2
  rw [hQ0, zero_add] at n1
  linear_combination n2 - n1

/-- Two complete quotients with the same partial quotients are equal. -/
theorem completeQuot_eq_of_partialQuot (hs : s ^ 2 = toInf K D) (hr : NoRel s) {m n : ℕ}
    (h : ∀ j, partialQuot s (m + j) = partialQuot s (n + j)) :
    completeQuot s m = completeQuot s n := by
  have hmul : ∀ {a b : ℤ} {f h : LaurentSeries K}, (∀ i ≤ a, f.coeff i = 0) →
      (∀ i ≤ b, h.coeff i = 0) → ∀ i ≤ a + b + 1, (f * h).coeff i = 0 := by
    intro a b f h hf hh i hi
    by_cases hf0 : f = 0
    · simp [hf0]
    by_cases hh0 : h = 0
    · simp [hh0]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul hf0 hh0]
    have h1 : a < f.order := by
      by_contra hc; exact hf0 (coeff_order_eq_zero.1 (hf _ (not_lt.1 hc)))
    have h3 : b < h.order := by
      by_contra hc; exact hh0 (coeff_order_eq_zero.1 (hh _ (not_lt.1 hc)))
    omega
  have key : ∀ k : ℕ, ∀ j, ∀ i : ℤ, i ≤ k →
      (completeQuot s (m + j) - completeQuot s (n + j)).coeff i = 0 := by
    intro k
    induction k with
    | zero =>
      intro j i hi
      have h1 := (small_sub_polyPart (completeQuot s (m + j))).add
        (small_sub_polyPart (completeQuot s (n + j))).neg
      have h3 : polyPart (completeQuot s (m + j)) = polyPart (completeQuot s (n + j)) := h j
      have := h1 i (by simpa using hi)
      rw [h3] at this
      rw [← this]; congr 1; ring
    | succ k ih =>
      intro j i hi
      have hm0 := completeQuot_sub_ne_zero hs hr (m + j)
      have hn0 := completeQuot_sub_ne_zero hs hr (n + j)
      have e : completeQuot s (m + j) - completeQuot s (n + j) =
          ((completeQuot s (m + (j + 1)) - completeQuot s (n + (j + 1))) *
            -(completeQuot s (m + j) - toInf K (partialQuot s (m + j)))) *
            (completeQuot s (n + j) - toInf K (partialQuot s (n + j))) := by
        rw [← add_assoc, ← add_assoc, completeQuot_succ, completeQuot_succ, h j]
        rw [h j] at hm0
        field_simp
        ring
      rw [e]
      exact hmul (hmul (ih (j + 1)) (small_sub_polyPart _).neg) (small_sub_polyPart _) i
        (by push_cast at hi ⊢; omega)
  apply sub_eq_zero.1
  ext i
  exact key i.toNat 0 i (Int.self_le_toNat i)

/-- The pair `(Pₙ₊₁, Qₙ₊₁)` determines `(Pₙ, Qₙ)` for `n ≥ 1`. -/
theorem cfPQ_back (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree) (hs : s ^ 2 = toInf K D)
    (hr : NoRel s) {m n : ℕ} (h : cfPQ D s (m + 2) = cfPQ D s (n + 2)) :
    cfPQ D s (m + 1) = cfPQ D s (n + 1) := by
  have n1 := cfPQ_norm hs hr (m + 1)
  have n2 := cfPQ_norm hs hr (n + 1)
  have hQ : (cfPQ D s (m + 1)).2 = (cfPQ D s (n + 1)).2 := by
    apply mul_right_cancel₀ (cfQ_ne_zero hs hr (n + 2))
    rw [show m + 1 + 1 = m + 2 from rfl, h] at n1
    linear_combination n1 - n2
  have ha : partialQuot s (m + 1) = partialQuot s (n + 1) := by
    rw [partialQuot_eq_polyPart_reflect h2 hD0 hs hr m,
      partialQuot_eq_polyPart_reflect h2 hD0 hs hr n, h, hQ]
  have e1 := cfPQ_succ_fst (D := D) (s := s) (m + 1)
  have e2 := cfPQ_succ_fst (D := D) (s := s) (n + 1)
  rw [show m + 1 + 1 = m + 2 from rfl, h, ha, hQ] at e1
  exact Prod.ext (by linear_combination e1 - e2) hQ

/-- An eventually periodic expansion has `Q_L = 1` at every period length `L`. -/
theorem cfQ_eq_one_of_periodic (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree)
    (hs : s ^ 2 = toInf K D) (hr : NoRel s) {L n₀ : ℕ}
    (h : ∀ n ≥ n₀, partialQuot s (n + L) = partialQuot s n) : (cfPQ D s L).2 = 1 := by
  have h1 : cfPQ D s (n₀ + L + 1) = cfPQ D s (n₀ + 1) := by
    apply cfPQ_eq_of_completeQuot hs hr
    apply completeQuot_eq_of_partialQuot hs hr
    intro j
    rw [show n₀ + L + 1 + j = n₀ + 1 + j + L by ring]
    exact h _ (by omega)
  have h3 : ∀ j, j ≤ n₀ → cfPQ D s (n₀ - j + L + 1) = cfPQ D s (n₀ - j + 1) := by
    intro j
    induction j with
    | zero => intro _; exact h1
    | succ j ih =>
      intro hj
      have := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, n₀ - j = t + 1 := ⟨n₀ - j - 1, by omega⟩
      rw [ht] at this
      rw [show n₀ - (j + 1) = t by omega]
      exact cfPQ_back h2 hD0 hs hr (by
        rw [show t + L + 2 = t + 1 + L + 1 by ring]; exact this)
  have h4 := h3 n₀ le_rfl
  rw [Nat.sub_self, zero_add, zero_add] at h4
  have n1 := cfPQ_norm hs hr L
  have n2 := cfPQ_norm hs hr 0
  rw [h4] at n1
  rw [zero_add] at n2
  have hQ0 : (cfPQ D s 0).2 = 1 := rfl
  rw [hQ0] at n2
  apply mul_right_cancel₀ (cfQ_ne_zero hs hr 1)
  linear_combination n1 - n2

/-- **Abel's theorem** with an explicit period bound. -/
theorem abel_pell_periodic (h2 : (2 : K) ≠ 0) {g : ℕ} (hsq : Squarefree D)
    (hdeg : D.natDegree = 2 * g + 2) (hs : s ^ 2 = toInf K D) :
    ((∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1) ↔
      ∃ L ≥ 1, ∃ n₀, ∀ n ≥ n₀, partialQuot s (n + L) = partialQuot s n) ∧
    ∀ A B : K[X], B ≠ 0 → A ^ 2 - D * B ^ 2 = 1 →
      g + 1 ≤ A.natDegree ∧ ∃ L, 1 ≤ L ∧ L ≤ 2 * (A.natDegree - g) ∧
        ∀ n ≥ 1, partialQuot s (n + L) = partialQuot s n := by
  have hD0 : 0 < D.natDegree := by omega
  have hr : NoRel s := noRel_of_not_isSquare hs (not_isSquare_of_squarefree hsq hD0)
  have main : ∀ A B : K[X], B ≠ 0 → A ^ 2 - D * B ^ 2 = 1 →
      g + 1 ≤ A.natDegree ∧ ∃ L, 1 ≤ L ∧ L ≤ 2 * (A.natDegree - g) ∧
        ∀ n ≥ 1, partialQuot s (n + L) = partialQuot s n := by
    intro A B hB hAB
    have hAB' : A ^ 2 - D * B ^ 2 = Polynomial.C (1 : K) := by rw [hAB, Polynomial.C_1]
    obtain ⟨-, hAd, -⟩ := pell_order h2 hdeg hs one_ne_zero hB hAB'
    obtain ⟨n, u, hu, hA, hBB⟩ := exists_convergent h2 hdeg hs hr one_ne_zero hB hAB'
    have hBd : B.natDegree = (convK s (n + 1)).natDegree := by
      rcases hBB with h | h
      · rw [h, natDegree_C_mul hu]
      · rw [h, natDegree_neg, natDegree_C_mul hu]
    have hle := le_natDegree_convK hs hr n
    have hB2 : B ^ 2 = Polynomial.C u ^ 2 * convK s (n + 1) ^ 2 := by
      rcases hBB with h | h <;> rw [h] <;> ring
    have hnorm := conv_norm hs hr (n + 1)
    have hQ : (cfPQ D s (n + 1)).2 = Polynomial.C ((-1) ^ (n + 1) * (u ^ 2)⁻¹) := by
      have e1 : Polynomial.C u ^ 2 * ((-1) ^ (n + 1) * (cfPQ D s (n + 1)).2) = 1 := by
        rw [← hnorm, ← hAB, hA, hB2]; ring
      have e2 : Polynomial.C (u ^ 2) * Polynomial.C ((u ^ 2)⁻¹) = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero 2 hu), Polynomial.C_1]
      have e3 : ((-1 : K[X]) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
      rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
      rw [Polynomial.C_pow] at e2
      linear_combination (-(cfPQ D s (n + 1)).2) * e3 +
        (-1) ^ (n + 1) * Polynomial.C ((u ^ 2)⁻¹) * e1 -
        (-1) ^ (n + 1) * ((-1) ^ (n + 1) * (cfPQ D s (n + 1)).2) * e2
    have hper := cfPQ_period_of_const h2 hD0 hs hr hQ
    refine ⟨by omega, 2 * (n + 1), by omega, by omega, ?_⟩
    intro j hj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    apply partialQuot_eq_of_cfPQ hs hr
    have := cfPQ_add_of_eq hs hr hper t
    rw [← this]; congr 1; ring
  refine ⟨⟨?_, ?_⟩, main⟩
  · rintro ⟨A, B, hB, hAB⟩
    obtain ⟨-, L, hL, -, h⟩ := main A B hB hAB
    exact ⟨L, hL, 1, h⟩
  · rintro ⟨L, hL, n₀, h⟩
    have hQ := cfQ_eq_one_of_periodic h2 hD0 hs hr h
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    have hk := (convK_degree hs hr m).1
    have hnorm := conv_norm hs hr (m + 1)
    rw [hQ, mul_one] at hnorm
    have hc : ((-1 : K) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have hnorm' : convH s (m + 1) ^ 2 - D * convK s (m + 1) ^ 2 =
        Polynomial.C ((-1) ^ (m + 1)) := by
      rw [hnorm]; simp
    have hh := (pell_order h2 hdeg hs hc hk hnorm').1
    refine ⟨convH s (m + 1) ^ 2 + D * convK s (m + 1) ^ 2,
      Polynomial.C 2 * (convH s (m + 1) * convK s (m + 1)), ?_, ?_⟩
    · exact mul_ne_zero (Polynomial.C_ne_zero.2 h2) (mul_ne_zero hh hk)
    · have e3 : ((-1 : K[X]) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
      rw [← e3, ← hnorm, show Polynomial.C (2 : K) = (2 : K[X]) from map_ofNat Polynomial.C 2]
      ring

end EffectiveUniformMM
