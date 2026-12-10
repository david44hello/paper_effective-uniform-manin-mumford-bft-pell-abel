/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.Laurent
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.Ring

/-!
# The continued fraction of `√D`: complete quotients `(Pₙ + √D) / Qₙ`

`s` is a square root of `D` in `K((1/X))`, and `NoRel s` says that `1, s` are linearly
independent over `K[X]` (true when `D` is not a square). The polynomials `Pₙ, Qₙ` satisfy
`Qₙ αₙ = Pₙ + s` and `Pₙ₊₁² + Qₙ Qₙ₊₁ = D`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

/-- `1, s` are linearly independent over `K[X]`. -/
def NoRel (s : LaurentSeries K) : Prop :=
  ∀ p q : K[X], toInf K p + toInf K q * s = 0 → p = 0 ∧ q = 0

theorem NoRel.eq {s : LaurentSeries K} (hs : NoRel s) {p q p' q' : K[X]}
    (h : toInf K p + toInf K q * s = toInf K p' + toInf K q' * s) : p = p' ∧ q = q' := by
  have := hs (p - p') (q - q') (by rw [map_sub, map_sub]; linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- A square root of a polynomial that is not a square is irrational. -/
theorem noRel_of_not_isSquare {D : K[X]} {s : LaurentSeries K} (hs : s ^ 2 = toInf K D)
    (hD : ¬ IsSquare D) : NoRel s := by
  intro p q h
  have h1 : p ^ 2 = D * q ^ 2 := by
    apply toInf_injective
    rw [map_pow, map_mul, map_pow, ← hs]
    linear_combination (toInf K p - toInf K q * s) * h
  by_cases hq : q = 0
  · subst hq
    refine ⟨?_, rfl⟩
    simpa using h1
  · exfalso
    have hdvd : q ^ 2 ∣ p ^ 2 := ⟨D, by rw [h1]; ring⟩
    obtain ⟨r, hr⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 hdvd
    apply hD
    refine ⟨r, ?_⟩
    have h2 : q ^ 2 * D = q ^ 2 * (r * r) := by
      rw [mul_comm, ← h1, hr]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hq) h2

theorem not_isSquare_of_squarefree {D : K[X]} (hsq : Squarefree D) (hdeg : 0 < D.natDegree) :
    ¬ IsSquare D := by
  rintro ⟨r, rfl⟩
  have hu : IsUnit r := hsq r dvd_rfl
  have := natDegree_eq_zero_of_isUnit (hu.mul hu)
  omega

/-- The polynomials `(Pₙ, Qₙ)` with `Qₙ αₙ = Pₙ + s`. -/
noncomputable def cfPQ (D : K[X]) (s : LaurentSeries K) : ℕ → K[X] × K[X]
  | 0 => (0, 1)
  | n + 1 =>
    let P' := partialQuot s n * (cfPQ D s n).2 - (cfPQ D s n).1
    (P', (D - P' ^ 2) / (cfPQ D s n).2)

section

variable {D : K[X]} {s : LaurentSeries K}

theorem cfPQ_succ_fst (n : ℕ) :
    (cfPQ D s (n + 1)).1 = partialQuot s n * (cfPQ D s n).2 - (cfPQ D s n).1 := rfl

theorem completeQuot_succ (f : LaurentSeries K) (n : ℕ) :
    completeQuot f (n + 1) = (completeQuot f n - toInf K (partialQuot f n))⁻¹ := rfl

/-- The invariants of the recursion. -/
theorem cfPQ_spec (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    (cfPQ D s n).2 ≠ 0 ∧ (cfPQ D s n).2 ∣ D - (cfPQ D s n).1 ^ 2 ∧
      toInf K (cfPQ D s n).2 * completeQuot s n = toInf K (cfPQ D s n).1 + s ∧
      (cfPQ D s (n + 1)).1 ^ 2 + (cfPQ D s n).2 * (cfPQ D s (n + 1)).2 = D := by
  have step : ∀ n, (cfPQ D s n).2 ≠ 0 → (cfPQ D s n).2 ∣ D - (cfPQ D s n).1 ^ 2 →
      (cfPQ D s (n + 1)).1 ^ 2 + (cfPQ D s n).2 * (cfPQ D s (n + 1)).2 = D := by
    intro n h0 hd
    have hd' : (cfPQ D s n).2 ∣ D - (cfPQ D s (n + 1)).1 ^ 2 := by
      rw [cfPQ_succ_fst]
      obtain ⟨c, hc⟩ := hd
      refine ⟨c - partialQuot s n ^ 2 * (cfPQ D s n).2 + 2 * partialQuot s n * (cfPQ D s n).1, ?_⟩
      linear_combination hc
    have : (cfPQ D s n).2 * (cfPQ D s (n + 1)).2 = D - (cfPQ D s (n + 1)).1 ^ 2 :=
      EuclideanDomain.mul_div_cancel' h0 hd'
    rw [this]; ring
  induction n with
  | zero =>
    have h0 : (cfPQ D s 0).2 ≠ 0 := one_ne_zero
    have hd : (cfPQ D s 0).2 ∣ D - (cfPQ D s 0).1 ^ 2 := one_dvd _
    exact ⟨h0, hd, by simp [cfPQ, completeQuot], step 0 h0 hd⟩
  | succ n ih =>
    obtain ⟨h0, hd, ha, hm⟩ := ih
    have hD : D - (cfPQ D s (n + 1)).1 ^ 2 ≠ 0 := by
      intro h
      have h1 : (s - toInf K (cfPQ D s (n + 1)).1) * (s + toInf K (cfPQ D s (n + 1)).1) = 0 := by
        have h2 := congrArg (toInf K) h
        rw [map_sub, map_pow, map_zero, ← hs] at h2
        linear_combination h2
      rcases mul_eq_zero.1 h1 with h2 | h2
      · have := (hr (-(cfPQ D s (n + 1)).1) 1 (by rw [map_neg, map_one]; linear_combination h2)).2
        exact one_ne_zero this
      · have := (hr (cfPQ D s (n + 1)).1 1 (by rw [map_one]; linear_combination h2)).2
        exact one_ne_zero this
    have h0' : (cfPQ D s (n + 1)).2 ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at hm
      exact hD (by rw [hm, sub_self])
    have hd' : (cfPQ D s (n + 1)).2 ∣ D - (cfPQ D s (n + 1)).1 ^ 2 :=
      ⟨(cfPQ D s n).2, by linear_combination -hm⟩
    refine ⟨h0', hd', ?_, step (n + 1) h0' hd'⟩
    set Q := toInf K (cfPQ D s n).2 with hQ
    set P := toInf K (cfPQ D s n).1 with hP
    set Q' := toInf K (cfPQ D s (n + 1)).2 with hQ'
    set P' := toInf K (cfPQ D s (n + 1)).1 with hP'
    have hPP : P' = toInf K (partialQuot s n) * Q - P := by
      rw [hP', cfPQ_succ_fst, map_sub, map_mul]
    have hm' : P' ^ 2 + Q * Q' = s ^ 2 := by
      rw [hs, ← hm, map_add, map_pow, map_mul]
    have hQ0 : Q ≠ 0 := toInf_ne_zero h0
    have hQ0' : Q' ≠ 0 := toInf_ne_zero h0'
    have hfr : Q * (completeQuot s n - toInf K (partialQuot s n)) = s - P' := by
      rw [hPP]; linear_combination ha
    have hne : completeQuot s n - toInf K (partialQuot s n) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hfr
      have h3 : Q * Q' = 0 := by linear_combination hm' - (s + P') * hfr
      exact (mul_ne_zero hQ0 hQ0') h3
    rw [completeQuot_succ, ← div_eq_mul_inv, div_eq_iff hne]
    apply mul_left_cancel₀ hQ0
    linear_combination hm' - (P' + s) * hfr

theorem cfQ_ne_zero (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) : (cfPQ D s n).2 ≠ 0 :=
  (cfPQ_spec hs hr n).1

theorem cfPQ_alpha (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    toInf K (cfPQ D s n).2 * completeQuot s n = toInf K (cfPQ D s n).1 + s :=
  (cfPQ_spec hs hr n).2.2.1

theorem cfPQ_norm (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    (cfPQ D s (n + 1)).1 ^ 2 + (cfPQ D s n).2 * (cfPQ D s (n + 1)).2 = D :=
  (cfPQ_spec hs hr n).2.2.2

/-- No complete quotient is a polynomial. -/
theorem completeQuot_sub_ne_zero (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    completeQuot s n - toInf K (partialQuot s n) ≠ 0 := by
  intro h
  have ha := cfPQ_alpha hs hr n
  have := (hr ((cfPQ D s n).1 - (cfPQ D s n).2 * partialQuot s n) 1 (by
    rw [map_one, map_sub, map_mul]
    linear_combination toInf K (cfPQ D s n).2 * h - ha)).2
  exact one_ne_zero this

theorem completeQuot_ne_zero (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    completeQuot s n ≠ 0 := by
  intro h
  have ha := cfPQ_alpha hs hr n
  rw [h, mul_zero] at ha
  exact one_ne_zero (hr (cfPQ D s n).1 1 (by rw [map_one]; linear_combination -ha)).2

theorem order_completeQuot_neg (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    (completeQuot s (n + 1)).order < 0 := by
  have hne := completeQuot_sub_ne_zero hs hr n
  rw [completeQuot_succ, order_inv' hne]
  have h : 0 < (completeQuot s n - toInf K (partialQuot s n)).order :=
    (small_sub_polyPart (completeQuot s n)).order_pos hne
  omega

/-- The partial quotients `a₁, a₂, …` have positive degree. -/
theorem natDegree_partialQuot_pos (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    0 < (partialQuot s (n + 1)).natDegree := by
  have h := order_completeQuot_neg hs hr n
  have := (natDegree_polyPart h.le (completeQuot_ne_zero hs hr (n + 1))).2
  rw [partialQuot]
  omega

/-- `αₙ` is determined by `(Pₙ, Qₙ)`. -/
theorem completeQuot_eq_of_cfPQ (hs : s ^ 2 = toInf K D) (hr : NoRel s) {m n : ℕ}
    (h : cfPQ D s m = cfPQ D s n) : completeQuot s m = completeQuot s n := by
  have h1 := cfPQ_alpha hs hr m
  have h2 := cfPQ_alpha hs hr n
  rw [h, ← h2] at h1
  exact mul_left_cancel₀ (toInf_ne_zero (cfQ_ne_zero hs hr n)) h1

theorem cfPQ_eq_of_completeQuot (hs : s ^ 2 = toInf K D) (hr : NoRel s) {m n : ℕ}
    (h : completeQuot s m = completeQuot s n) : cfPQ D s m = cfPQ D s n := by
  have h1 := cfPQ_alpha hs hr m
  have h2 := cfPQ_alpha hs hr n
  rw [h] at h1
  have h3 := hr.eq (p := (cfPQ D s n).2 * (cfPQ D s m).1) (q := (cfPQ D s n).2)
    (p' := (cfPQ D s m).2 * (cfPQ D s n).1) (q' := (cfPQ D s m).2) (by
      rw [map_mul, map_mul]
      linear_combination toInf K (cfPQ D s m).2 * h2 - toInf K (cfPQ D s n).2 * h1)
  have h4 := h3.1
  rw [h3.2] at h4
  exact Prod.ext (mul_left_cancel₀ (cfQ_ne_zero hs hr m) h4) h3.2.symm

theorem cfPQ_add_of_eq {m n : ℕ} (hs : s ^ 2 = toInf K D) (hr : NoRel s)
    (h : cfPQ D s m = cfPQ D s n) (j : ℕ) : cfPQ D s (m + j) = cfPQ D s (n + j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have ha : partialQuot s (m + j) = partialQuot s (n + j) := by
      rw [partialQuot, partialQuot, completeQuot_eq_of_cfPQ hs hr ih]
    rw [← add_assoc, ← add_assoc, cfPQ, cfPQ, ih, ha]

theorem partialQuot_eq_of_cfPQ (hs : s ^ 2 = toInf K D) (hr : NoRel s) {m n : ℕ}
    (h : cfPQ D s m = cfPQ D s n) : partialQuot s m = partialQuot s n := by
  rw [partialQuot, partialQuot, completeQuot_eq_of_cfPQ hs hr h]

/-- Reducedness: `(Pₙ - s) / Qₙ` is small for `n ≥ 1`. -/
theorem small_conj (h2 : (2 : K) ≠ 0) (hD0 : 0 < D.natDegree) (hs : s ^ 2 = toInf K D)
    (hr : NoRel s) (n : ℕ) :
    Small ((toInf K (cfPQ D s (n + 1)).1 - s) / toInf K (cfPQ D s (n + 1)).2) := by
  have key : ∀ n, (∃ p : K[X], p ≠ 0 ∧ 0 < p.natDegree ∧ ∃ r, Small r ∧
      (toInf K (cfPQ D s (n + 1)).1 + s) / toInf K (cfPQ D s n).2 = toInf K p + r) →
      Small ((toInf K (cfPQ D s (n + 1)).1 - s) / toInf K (cfPQ D s (n + 1)).2) := by
    rintro n ⟨p, hp, hpd, r, hsm, he⟩
    obtain ⟨h0, ho⟩ := order_toInf_add_small hp hsm
    have hQ := toInf_ne_zero (cfQ_ne_zero hs hr n)
    have hQ' := toInf_ne_zero (cfQ_ne_zero hs hr (n + 1))
    have hm := congrArg (toInf K) (cfPQ_norm hs hr n)
    rw [map_add, map_pow, map_mul, ← hs] at hm
    have hne : toInf K (cfPQ D s (n + 1)).1 + s ≠ 0 := by
      intro h; rw [← he, h, zero_div] at h0; exact h0 rfl
    have : (toInf K (cfPQ D s (n + 1)).1 - s) / toInf K (cfPQ D s (n + 1)).2 =
        -(toInf K p + r)⁻¹ := by
      rw [← he, inv_div, div_eq_iff hQ', ← neg_div, div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination hm
    rw [this]
    apply Small.neg
    apply small_of_order_pos
    rw [order_inv' h0, ho]
    omega
  induction n with
  | zero =>
    apply key
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero] at hs
      have := toInf_eq_zero.1 hs.symm
      rw [this, natDegree_zero] at hD0
      exact lt_irrefl _ hD0
    have hos : s.order < 0 := by
      have h1 := congrArg HahnSeries.order hs
      have hD' : D ≠ 0 := fun h => by simp [h] at hD0
      rw [order_toInf hD', pow_two, order_mul hs0 hs0] at h1
      omega
    obtain ⟨hp0, hpd⟩ := natDegree_polyPart hos.le hs0
    refine ⟨C 2 * polyPart s, mul_ne_zero (C_ne_zero.2 h2) hp0, ?_, s - toInf K (polyPart s),
      small_sub_polyPart s, ?_⟩
    · rw [natDegree_C_mul h2]; omega
    · rw [cfPQ_succ_fst]
      simp only [cfPQ, partialQuot, completeQuot, mul_one, sub_zero, map_one, div_one, map_mul,
        toInf_C_two]
      ring
  | succ n ih =>
    apply key
    refine ⟨partialQuot s (n + 1), ?_, natDegree_partialQuot_pos hs hr n, _, ih.neg, ?_⟩
    · intro h
      have := natDegree_partialQuot_pos hs hr n
      simp [h] at this
    · have hQ := toInf_ne_zero (cfQ_ne_zero hs hr (n + 1))
      rw [cfPQ_succ_fst (n + 1), map_sub, map_mul]
      field_simp
      ring

end

end EffectiveUniformMM
