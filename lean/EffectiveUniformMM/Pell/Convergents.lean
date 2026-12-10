/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.Quotients

/-!
# Convergents of the continued fraction of `√D`

`convH s (n + 1) / convK s (n + 1)` is the `n`-th convergent of `s`. The norm of
`hₙ - kₙ s` is `(-1)ⁿ Qₙ`, and every solution of `A² - D B² = c` with a nonzero constant `c`
is a constant multiple of a convergent.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

/-- Numerators of the convergents, shifted by one: `h₀ = 1`, `h₁ = a₀`. -/
noncomputable def convH (s : LaurentSeries K) : ℕ → K[X]
  | 0 => 1
  | 1 => partialQuot s 0
  | n + 2 => partialQuot s (n + 1) * convH s (n + 1) + convH s n

/-- Denominators of the convergents, shifted by one: `k₀ = 0`, `k₁ = 1`. -/
noncomputable def convK (s : LaurentSeries K) : ℕ → K[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => partialQuot s (n + 1) * convK s (n + 1) + convK s n

section

variable {D : K[X]} {s : LaurentSeries K}

theorem theta_succ (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    completeQuot s (n + 1) * (toInf K (convH s (n + 1)) - toInf K (convK s (n + 1)) * s) +
      (toInf K (convH s n) - toInf K (convK s n) * s) = 0 := by
  induction n with
  | zero =>
    have hne := completeQuot_sub_ne_zero hs hr 0
    rw [completeQuot_succ]
    simp only [convH, convK, map_one, map_zero, zero_mul, sub_zero, one_mul]
    have : toInf K (partialQuot s 0) - s = -(completeQuot s 0 - toInf K (partialQuot s 0)) := by
      simp [completeQuot]
    rw [this, mul_neg, inv_mul_cancel₀ hne]; ring
  | succ n ih =>
    have hne := completeQuot_sub_ne_zero hs hr (n + 1)
    rw [completeQuot_succ s (n + 1)]
    simp only [convH, convK, map_add, map_mul]
    rw [inv_mul_eq_div, div_add' _ _ _ hne, div_eq_zero_iff]
    left
    linear_combination ih

theorem theta_ne_zero (hr : NoRel s) (n : ℕ) (hn : convK s n ≠ 0) :
    toInf K (convH s n) - toInf K (convK s n) * s ≠ 0 := by
  intro h
  exact hn (neg_eq_zero.1 (hr (convH s n) (-convK s n) (by rw [map_neg]; linear_combination h)).2)

theorem conv_rel (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    convH s (n + 1) = (cfPQ D s (n + 1)).1 * convK s (n + 1) + (cfPQ D s (n + 1)).2 * convK s n ∧
      D * convK s (n + 1) =
        (cfPQ D s (n + 1)).1 * convH s (n + 1) + (cfPQ D s (n + 1)).2 * convH s n := by
  have h1 := theta_succ hs hr n
  have h2 := cfPQ_alpha hs hr (n + 1)
  have h3 := hr
    ((cfPQ D s (n + 1)).1 * convH s (n + 1) + (cfPQ D s (n + 1)).2 * convH s n -
      D * convK s (n + 1))
    (convH s (n + 1) - ((cfPQ D s (n + 1)).1 * convK s (n + 1) +
      (cfPQ D s (n + 1)).2 * convK s n)) (by
      simp only [map_sub, map_add, map_mul, ← hs]
      linear_combination toInf K (cfPQ D s (n + 1)).2 * h1 -
        (toInf K (convH s (n + 1)) - toInf K (convK s (n + 1)) * s) * h2)
  exact ⟨sub_eq_zero.1 h3.2, (sub_eq_zero.1 h3.1).symm⟩

theorem conv_det (s : LaurentSeries K) (n : ℕ) :
    convH s (n + 1) * convK s n - convH s n * convK s (n + 1) = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [convH, convK]
  | succ n ih =>
    simp only [convH, convK]
    rw [pow_succ, ← ih]; ring

/-- The norm of `hₙ - kₙ √D` is `(-1)ⁿ Qₙ`. -/
theorem conv_norm (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    convH s n ^ 2 - D * convK s n ^ 2 = (-1) ^ n * (cfPQ D s n).2 := by
  cases n with
  | zero => simp [convH, convK, cfPQ]
  | succ n =>
    obtain ⟨h1, h2⟩ := conv_rel hs hr n
    rw [← conv_det s n]
    linear_combination convH s (n + 1) * h1 - convK s (n + 1) * h2

theorem convK_degree (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    convK s (n + 1) ≠ 0 ∧ (convK s n).natDegree ≤ (convK s (n + 1)).natDegree ∧
      (convK s (n + 2)).natDegree =
        (partialQuot s (n + 1)).natDegree + (convK s (n + 1)).natDegree := by
  have step : ∀ n, convK s (n + 1) ≠ 0 →
      (convK s n).natDegree ≤ (convK s (n + 1)).natDegree →
      (convK s (n + 2)).natDegree =
        (partialQuot s (n + 1)).natDegree + (convK s (n + 1)).natDegree := by
    intro n h0 hle
    have ha := natDegree_partialQuot_pos hs hr n
    have ha0 : partialQuot s (n + 1) ≠ 0 := fun h => by simp [h] at ha
    rw [convK, natDegree_add_eq_left_of_natDegree_lt, natDegree_mul ha0 h0]
    rw [natDegree_mul ha0 h0]; omega
  induction n with
  | zero =>
    have h0 : convK s 1 ≠ 0 := one_ne_zero
    have hle : (convK s 0).natDegree ≤ (convK s 1).natDegree := by simp [convK]
    exact ⟨h0, hle, step 0 h0 hle⟩
  | succ n ih =>
    obtain ⟨h0, hle, hst⟩ := ih
    have ha := natDegree_partialQuot_pos hs hr n
    have h0' : convK s (n + 2) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hst
      omega
    have hle' : (convK s (n + 1)).natDegree ≤ (convK s (n + 2)).natDegree := by omega
    exact ⟨h0', hle', step (n + 1) h0' hle'⟩

theorem le_natDegree_convK (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    n ≤ (convK s (n + 1)).natDegree := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := (convK_degree hs hr n).2.2
    have h2 := natDegree_partialQuot_pos hs hr n
    rw [h1]; omega

theorem order_theta (hs : s ^ 2 = toInf K D) (hr : NoRel s) (n : ℕ) :
    toInf K (convH s n) - toInf K (convK s n) * s ≠ 0 ∧
    (toInf K (convH s n) - toInf K (convK s n) * s).order = (convK s (n + 1)).natDegree := by
  induction n with
  | zero => simp [convH, convK]
  | succ n ih =>
    obtain ⟨h0, ho⟩ := ih
    have h1 := theta_succ hs hr n
    have hα := completeQuot_ne_zero hs hr (n + 1)
    have hne : toInf K (convH s (n + 1)) - toInf K (convK s (n + 1)) * s ≠ 0 :=
      theta_ne_zero hr _ (convK_degree hs hr n).1
    refine ⟨hne, ?_⟩
    have h2 := order_mul hα hne
    rw [eq_neg_of_add_eq_zero_left h1, order_neg, ho] at h2
    have h3 := (convK_degree hs hr n).2.2
    have h4 := (natDegree_polyPart (order_completeQuot_neg hs hr n).le hα).2
    rw [h3]
    rw [partialQuot] at *
    push_cast
    omega

/-- Size of a solution of `A² - D B² = c`, `c ≠ 0` constant. -/
theorem pell_order (h2 : (2 : K) ≠ 0) {g : ℕ} (hD : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) {A B : K[X]} {c : K} (hc : c ≠ 0) (hB : B ≠ 0)
    (h : A ^ 2 - D * B ^ 2 = C c) :
    A ≠ 0 ∧ A.natDegree = B.natDegree + (g + 1) ∧ ∃ B' : K[X], (B' = B ∨ B' = -B) ∧
      (toInf K A - toInf K B' * s).order = A.natDegree := by
  have hD0 : D ≠ 0 := fun h => by simp [h] at hD
  have hDB : (D * B ^ 2).natDegree = 2 * g + 2 + 2 * B.natDegree := by
    rw [natDegree_mul hD0 (pow_ne_zero 2 hB), natDegree_pow, hD]
  have hA2 : (A ^ 2).natDegree = 2 * g + 2 + 2 * B.natDegree := by
    rw [sub_eq_iff_eq_add.1 h, natDegree_add_eq_right_of_natDegree_lt, hDB]
    rw [hDB, natDegree_C]; omega
  have hAd : A.natDegree = B.natDegree + (g + 1) := by
    rw [natDegree_pow] at hA2; omega
  have hA0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hAd; omega
  refine ⟨hA0, hAd, ?_⟩
  have key : ∀ B' : K[X], A ^ 2 - D * B' ^ 2 = C c →
      (toInf K A + toInf K B' * s).order < 0 →
      (toInf K A - toInf K B' * s).order = A.natDegree := by
    intro B' hB' hneg
    have hxy : (toInf K A - toInf K B' * s) * (toInf K A + toInf K B' * s) = toInf K (C c) := by
      rw [← hB', map_sub, map_mul, map_pow, map_pow, ← hs]; ring
    have hc0 : toInf K (C c) ≠ 0 := toInf_ne_zero (C_ne_zero.2 hc)
    have hx : toInf K A - toInf K B' * s ≠ 0 := fun h => by rw [h, zero_mul] at hxy; exact hc0 hxy.symm
    have hy : toInf K A + toInf K B' * s ≠ 0 := fun h => by rw [h, mul_zero] at hxy; exact hc0 hxy.symm
    have ho := order_mul hx hy
    rw [hxy, order_toInf (C_ne_zero.2 hc), natDegree_C] at ho
    have hsm : Small (toInf K A - toInf K B' * s) := small_of_order_pos (by omega)
    have h3 := (order_toInf_add_small (mul_ne_zero (C_ne_zero.2 h2) hA0) hsm.neg).2
    have h4 : toInf K (C 2 * A) + -(toInf K A - toInf K B' * s) = toInf K A + toInf K B' * s := by
      rw [map_mul, toInf_C_two]; ring
    rw [h4, natDegree_C_mul h2] at h3
    omega
  by_cases hneg : (toInf K A + toInf K B * s).order < 0
  · exact ⟨B, Or.inl rfl, key B h hneg⟩
  · refine ⟨-B, Or.inr rfl, key (-B) (by rw [neg_sq]; exact h) ?_⟩
    by_contra hneg'
    have e1 : ∀ j : ℤ, j < 0 → (toInf K A + toInf K B * s).coeff j = 0 := fun j hj =>
      coeff_eq_zero_of_lt_order (by omega)
    have e2 : ∀ j : ℤ, j < 0 → (toInf K A + toInf K (-B) * s).coeff j = 0 := fun j hj =>
      coeff_eq_zero_of_lt_order (by omega)
    have e3 := e1 (-(A.natDegree : ℤ)) (by omega)
    have e4 := e2 (-(A.natDegree : ℤ)) (by omega)
    have e5 : (toInf K A + toInf K B * s) + (toInf K A + toInf K (-B) * s) = toInf K (C 2 * A) := by
      rw [map_mul, toInf_C_two, map_neg]; ring
    have e6 := congrArg (fun f => HahnSeries.coeff f (-(A.natDegree : ℤ))) e5
    simp only [HahnSeries.coeff_add, e3, e4, add_zero] at e6
    rw [coeff_toInf, coeff_C_mul] at e6
    exact mul_ne_zero h2 (leadingCoeff_ne_zero.2 hA0) e6.symm

/-- **Legendre's criterion.** A solution of `A² - D B² = c` is a constant multiple of a
convergent, up to the sign of `B`. -/
theorem exists_convergent (h2 : (2 : K) ≠ 0) {g : ℕ} (hD : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) (hr : NoRel s) {A B : K[X]} {c : K} (hc : c ≠ 0) (hB : B ≠ 0)
    (h : A ^ 2 - D * B ^ 2 = C c) :
    ∃ (n : ℕ) (u : K), u ≠ 0 ∧ A = C u * convH s (n + 1) ∧
      (B = C u * convK s (n + 1) ∨ B = -(C u * convK s (n + 1))) := by
  obtain ⟨hA0, hAd, B', hBB, ho⟩ := pell_order h2 hD hs hc hB h
  have hB0 : B' ≠ 0 := by rcases hBB with h | h <;> simpa [h] using hB
  have hdB : B'.natDegree = B.natDegree := by rcases hBB with h | h <;> simp [h]
  have hN : A ^ 2 - D * B' ^ 2 = C c := by
    rcases hBB with h' | h' <;> rw [h', ← h]
    rw [neg_sq]
  -- choose `n` with `deg k (n+1) ≤ deg B' < deg k (n+2)`
  have hex : ∃ n, B'.natDegree < (convK s (n + 2)).natDegree :=
    ⟨B'.natDegree, lt_of_lt_of_le (Nat.lt_succ_self _) (le_natDegree_convK hs hr _)⟩
  classical
  let n := Nat.find hex
  have hn1 : B'.natDegree < (convK s (n + 2)).natDegree := Nat.find_spec hex
  have hn2 : (convK s (n + 1)).natDegree ≤ B'.natDegree := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simp [convK]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h0
      have := Nat.find_min hex (m := m) (by omega)
      rw [hm]
      simpa [add_comm, add_left_comm] using not_lt.1 this
  have hdet := conv_det s (n + 1)
  set e : K[X] := (-1) ^ (n + 1 + 1) with he
  have hee : e * e = 1 := by rw [he, ← mul_pow]; simp
  set h1 := convH s (n + 1)
  set k1 := convK s (n + 1) with hk1
  set h3 := convH s (n + 1 + 1)
  set k3 := convK s (n + 1 + 1) with hk3
  set u : K[X] := -e * (A * k3 - B' * h3) with hu
  set v : K[X] := e * (A * k1 - B' * h1) with hv
  have hA : A = u * h1 + v * h3 := by
    rw [hu, hv]; linear_combination (-A) * hee - A * e * hdet
  have hB2 : B' = u * k1 + v * k3 := by
    rw [hu, hv]; linear_combination (-B') * hee - B' * e * hdet
  have hk10 : k1 ≠ 0 := (convK_degree hs hr n).1
  have hk30 : k3 ≠ 0 := (convK_degree hs hr (n + 1)).1
  have hv0 : v = 0 := by
    by_contra hv0
    have hu1 : u * k1 = B' - v * k3 := by rw [hB2]; ring
    have hd1 : (u * k1).natDegree = v.natDegree + k3.natDegree := by
      rw [hu1, sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt, natDegree_neg,
        natDegree_mul hv0 hk30]
      rw [natDegree_neg, natDegree_mul hv0 hk30]
      exact lt_of_lt_of_le hn1 (Nat.le_add_left _ _)
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_mul, natDegree_zero] at hd1
      have : k3.natDegree ≤ 0 := by omega
      omega
    rw [natDegree_mul hu0 hk10] at hd1
    obtain ⟨t1, o1⟩ := order_theta hs hr (n + 1)
    obtain ⟨t3, o3⟩ := order_theta hs hr (n + 1 + 1)
    have hx : toInf K A - toInf K B' * s = toInf K u * (toInf K h1 - toInf K k1 * s) +
        toInf K v * (toInf K h3 - toInf K k3 * s) := by
      rw [hA, hB2]; simp only [map_add, map_mul]; ring
    have hk4 := (convK_degree hs hr (n + 1)).2.2
    have hk4' := natDegree_partialQuot_pos hs hr (n + 1)
    have p1 := order_mul (toInf_ne_zero hu0) t1
    have p3 := order_mul (toInf_ne_zero hv0) t3
    rw [order_toInf hu0, o1] at p1
    rw [order_toInf hv0, o3] at p3
    have hlt : (toInf K u * (toInf K h1 - toInf K k1 * s)).order <
        (toInf K v * (toInf K h3 - toInf K k3 * s)).order := by
      rw [p1, p3]
      have e1 : (convK s (n + 1 + 1)).natDegree = k3.natDegree := rfl
      have e2 : (convK s (n + 1 + 1 + 1)).natDegree =
        (partialQuot s (n + 1 + 1)).natDegree + k3.natDegree := hk4
      rw [e1, e2]; push_cast; omega
    have hco : (toInf K A - toInf K B' * s).coeff
        (toInf K u * (toInf K h1 - toInf K k1 * s)).order ≠ 0 := by
      rw [hx, HahnSeries.coeff_add, coeff_eq_zero_of_lt_order hlt, add_zero]
      exact fun h => mul_ne_zero (toInf_ne_zero hu0) t1 (coeff_order_eq_zero.1 h)
    have := order_le_of_coeff_ne_zero hco
    rw [ho, p1] at this
    have e1 : (convK s (n + 1 + 1)).natDegree = k3.natDegree := rfl
    rw [e1] at this
    omega
  rw [hv0, zero_mul, add_zero] at hA hB2
  have hun : IsUnit (u ^ 2) := by
    have hdvd : u ^ 2 ∣ Polynomial.C c := ⟨h1 ^ 2 - D * k1 ^ 2, by rw [← hN, hA, hB2]; ring⟩
    exact isUnit_of_dvd_unit hdvd (isUnit_C.2 (isUnit_iff_ne_zero.2 hc))
  have hu' : IsUnit u := isUnit_pow_iff two_ne_zero |>.1 hun
  obtain ⟨w, hw, hwu⟩ := Polynomial.isUnit_iff.1 hu'
  refine ⟨n, w, hw.ne_zero, by rw [hwu]; exact hA, ?_⟩
  rw [hwu]
  rcases hBB with h' | h'
  · left; rw [← h']; exact hB2
  · right; rw [← hB2, h', neg_neg]

end

end EffectiveUniformMM
