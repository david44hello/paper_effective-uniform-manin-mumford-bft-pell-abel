/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.SquareRoot
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Degrees of the solutions of the Pell equation, and a finite test

A solution up to constants is a pair `(A, B)`, `B ≠ 0`, with `A² - D B²` a nonzero constant. The
degrees of `A` are exactly the positive multiples of one number `N`; norm one is reached in
degree `2 N` over every field and in degree `N` over an algebraically closed field. Solutions are
found by running the continued fraction until `Qᵣ` is constant: then
`deg A = deg a₀ + ⋯ + deg aᵣ₋₁`, so `r ≤ deg A - g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

/-- `A² - D B²` is a nonzero constant and `B ≠ 0`. -/
def IsQuasiPell (D A B : K[X]) : Prop :=
  B ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ A ^ 2 - D * B ^ 2 = Polynomial.C c

section

variable {D : K[X]} {s : LaurentSeries K}

theorem quasi_order_neg (hs : s ^ 2 = toInf K D) {A B : K[X]} {c : K} (hc : c ≠ 0)
    (h : A ^ 2 - D * B ^ 2 = Polynomial.C c) :
    toInf K A - toInf K B * s ≠ 0 ∧ toInf K A + toInf K B * s ≠ 0 ∧
      (toInf K A + toInf K B * s).order = -(toInf K A - toInf K B * s).order := by
  have hxy : (toInf K A - toInf K B * s) * (toInf K A + toInf K B * s) =
      toInf K (Polynomial.C c) := by
    rw [← h, map_sub, map_mul, map_pow, map_pow, ← hs]; ring
  have hc0 : toInf K (Polynomial.C c) ≠ 0 := toInf_ne_zero (Polynomial.C_ne_zero.2 hc)
  have hx : toInf K A - toInf K B * s ≠ 0 := fun h => by
    rw [h, zero_mul] at hxy; exact hc0 hxy.symm
  have hy : toInf K A + toInf K B * s ≠ 0 := fun h => by
    rw [h, mul_zero] at hxy; exact hc0 hxy.symm
  have ho := order_mul hx hy
  rw [hxy, order_toInf (Polynomial.C_ne_zero.2 hc), natDegree_C] at ho
  exact ⟨hx, hy, by omega⟩

/-- The orders at infinity of the units `A - B s` form a group. -/
def unitOrders (D : K[X]) (s : LaurentSeries K) (hs : s ^ 2 = toInf K D) : AddSubgroup ℤ where
  carrier := {n | ∃ A B : K[X], ∃ c : K, c ≠ 0 ∧ A ^ 2 - D * B ^ 2 = Polynomial.C c ∧
    (toInf K A - toInf K B * s).order = n}
  zero_mem' := ⟨1, 0, 1, one_ne_zero, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, B, c, hc, h, rfl⟩ ⟨A', B', c', hc', h', rfl⟩
    refine ⟨A * A' + D * B * B', A * B' + B * A', c * c', mul_ne_zero hc hc', ?_, ?_⟩
    · rw [Polynomial.C_mul, ← h, ← h']; ring
    · rw [← order_mul (quasi_order_neg hs hc h).1 (quasi_order_neg hs hc' h').1]
      congr 1
      simp only [map_add, map_mul, ← hs]; ring
  neg_mem' := by
    rintro _ ⟨A, B, c, hc, h, rfl⟩
    refine ⟨A, -B, c, hc, by rw [neg_sq]; exact h, ?_⟩
    rw [← (quasi_order_neg hs hc h).2.2]
    congr 1
    rw [map_neg]; ring

theorem mem_unitOrders_iff (h2 : (2 : K) ≠ 0) {g : ℕ} (hdeg : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∈ unitOrders D s hs ↔ ∃ A B, IsQuasiPell D A B ∧ A.natDegree = n := by
  constructor
  · rintro ⟨A, B, c, hc, h, ho⟩
    have hB : B ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, sub_zero] at ho
      have hA : A ≠ 0 := by
        rintro rfl
        rw [map_zero, order_zero] at ho; omega
      rw [order_toInf hA] at ho; omega
    refine ⟨A, B, ⟨hB, c, hc, h⟩, ?_⟩
    obtain ⟨-, -, B', hBB, ho'⟩ := pell_order h2 hdeg hs hc hB h
    have h3 := (quasi_order_neg hs hc h).2.2
    rcases hBB with rfl | rfl
    · omega
    · rw [map_neg, neg_mul, sub_neg_eq_add] at ho'
      omega
  · rintro ⟨A, B, ⟨hB, c, hc, h⟩, rfl⟩
    obtain ⟨-, -, B', hBB, ho'⟩ := pell_order h2 hdeg hs hc hB h
    refine ⟨A, B', c, hc, ?_, ho'⟩
    rcases hBB with rfl | rfl
    · exact h
    · rw [neg_sq]; exact h

end

/-- **Degrees of the solutions.** If the Pell equation is solvable up to constants, the degrees of
`A` over all such solutions are the positive multiples of one number `N ≥ g + 1`. Norm one is
reached in degree `2 N`, and in degree `N` if the base field is algebraically closed. -/
theorem pell_degrees (h2 : (2 : K) ≠ 0) {g : ℕ} {D : K[X]} (hD : D.Monic)
    (hdeg : D.natDegree = 2 * g + 2) (hex : ∃ A B, IsQuasiPell D A B) :
    ∃ N, g + 1 ≤ N ∧
      (∀ n, (∃ A B, IsQuasiPell D A B ∧ A.natDegree = n) ↔ ∃ k ≥ 1, n = k * N) ∧
      (∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1 ∧ A.natDegree = 2 * N) ∧
      (IsAlgClosed K → ∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1 ∧ A.natDegree = N) := by
  obtain ⟨s, hs⟩ := exists_sq_eq_toInf h2 hD (n := g + 1) (by omega)
  have hpos : ∀ A B, IsQuasiPell D A B → g + 1 ≤ A.natDegree := by
    rintro A B ⟨hB, c, hc, h⟩
    have := (pell_order h2 hdeg hs hc hB h).2.1
    omega
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top (unitOrders D s hs)).1
    (AddSubgroup.isAddCyclic _)
  have hmem : ∀ n : ℕ, 0 < n → ((∃ A B, IsQuasiPell D A B ∧ A.natDegree = n) ↔ a ∣ (n : ℤ)) := by
    intro n hn
    rw [← mem_unitOrders_iff h2 hdeg hs hn, ← ha, Int.mem_zmultiples_iff]
  obtain ⟨A₀, B₀, h₀⟩ := hex
  have h₀d := hpos A₀ B₀ h₀
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := (hmem _ (by omega)).1 ⟨A₀, B₀, h₀, rfl⟩
    rw [zero_dvd_iff] at this; omega
  have hN0 : 0 < a.natAbs := Int.natAbs_pos.2 ha0
  obtain ⟨A, B, hAB, hA⟩ := (hmem a.natAbs hN0).2 (Int.dvd_natAbs_self)
  obtain ⟨hB, c, hc, h⟩ := hAB
  have hC2 : Polynomial.C (2 : K) = (2 : K[X]) := map_ofNat Polynomial.C 2
  have hA0 := (pell_order h2 hdeg hs hc hB h).1
  have hcC : Polynomial.C c * Polynomial.C c⁻¹ = (1 : K[X]) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
  refine ⟨a.natAbs, hA ▸ hpos A B ⟨hB, c, hc, h⟩, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro hn
      have hn0 : 0 < n := by
        obtain ⟨A', B', h', rfl⟩ := hn
        have := hpos A' B' h'; omega
      obtain ⟨k, hk⟩ := Int.natAbs_dvd_natAbs.2 ((hmem n hn0).1 hn)
      rw [Int.natAbs_natCast] at hk
      refine ⟨k, ?_, by rw [hk]; ring⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    · rintro ⟨k, hk, rfl⟩
      refine (hmem _ (Nat.mul_pos hk hN0)).2 ?_
      rw [Nat.cast_mul]
      exact Dvd.dvd.mul_left Int.dvd_natAbs_self _
  · refine ⟨Polynomial.C c⁻¹ * (A ^ 2 + D * B ^ 2), Polynomial.C (2 * c⁻¹) * (A * B), ?_, ?_, ?_⟩
    · exact mul_ne_zero (Polynomial.C_ne_zero.2 (mul_ne_zero h2 (inv_ne_zero hc)))
        (mul_ne_zero hA0 hB)
    · rw [Polynomial.C_mul, hC2]
      have : (Polynomial.C c⁻¹ * (A ^ 2 + D * B ^ 2)) ^ 2 -
          D * (2 * Polynomial.C c⁻¹ * (A * B)) ^ 2 =
          (Polynomial.C c⁻¹ * (A ^ 2 - D * B ^ 2)) ^ 2 := by ring
      rw [this, h, mul_comm, hcC, one_pow]
    · have e : A ^ 2 + D * B ^ 2 = Polynomial.C 2 * A ^ 2 - Polynomial.C c := by
        rw [← h, hC2]; ring
      rw [natDegree_C_mul (inv_ne_zero hc), e, natDegree_sub_C, natDegree_C_mul h2,
        natDegree_pow, hA]
  · intro hK
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hd
      exact inv_ne_zero hc hd.symm
    refine ⟨Polynomial.C d * A, Polynomial.C d * B,
      mul_ne_zero (Polynomial.C_ne_zero.2 hd0) hB, ?_, by rw [natDegree_C_mul hd0, hA]⟩
    have : (Polynomial.C d * A) ^ 2 - D * (Polynomial.C d * B) ^ 2 =
        Polynomial.C d ^ 2 * (A ^ 2 - D * B ^ 2) := by ring
    rw [this, h, ← Polynomial.C_pow, hd, mul_comm, hcC]

section

variable {D : K[X]} {s : LaurentSeries K}

/-- `deg hᵣ = deg a₀ + ⋯ + deg aᵣ₋₁`. -/
theorem natDegree_convH {g : ℕ} (hdeg : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) (hr : NoRel s) (r : ℕ) :
    (convH s (r + 1)).natDegree = ∑ j ∈ Finset.range (r + 1), (partialQuot s j).natDegree ∧
      (convH s (r + 1)).natDegree = (convK s (r + 1)).natDegree + (g + 1) := by
  have hD0 : D ≠ 0 := fun h => by simp [h] at hdeg
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hs; exact toInf_ne_zero hD0 hs.symm
  have hos : s.order = -((g : ℤ) + 1) := by
    have h1 := congrArg HahnSeries.order hs
    rw [order_toInf hD0, pow_two, order_mul hs0 hs0, hdeg] at h1
    push_cast at h1; omega
  have ha0 : (partialQuot s 0).natDegree = g + 1 := by
    have := (natDegree_polyPart (f := s) (by omega) hs0).2
    rw [partialQuot, completeQuot]; omega
  have ha00 : partialQuot s 0 ≠ 0 := fun h => by rw [h, natDegree_zero] at ha0; omega
  have key : ∀ r, convH s (r + 1) ≠ 0 ∧
      (convH s r).natDegree < (convH s (r + 1)).natDegree ∧
      (convH s (r + 1)).natDegree = (convK s (r + 1)).natDegree + (g + 1) ∧
      (convH s (r + 1)).natDegree =
        ∑ j ∈ Finset.range (r + 1), (partialQuot s j).natDegree := by
    intro r
    induction r with
    | zero => simp [convH, convK, ha0, ha00]
    | succ r ih =>
      obtain ⟨h0, hlt, hk, hsum⟩ := ih
      have hp := natDegree_partialQuot_pos hs hr r
      have hp0 : partialQuot s (r + 1) ≠ 0 := fun h => by simp [h] at hp
      have hd : (convH s (r + 1 + 1)).natDegree =
          (partialQuot s (r + 1)).natDegree + (convH s (r + 1)).natDegree := by
        rw [convH, natDegree_add_eq_left_of_natDegree_lt, natDegree_mul hp0 h0]
        rw [natDegree_mul hp0 h0]; omega
      have hkd : (convK s (r + 1 + 1)).natDegree = _ := (convK_degree hs hr r).2.2
      refine ⟨fun h => by rw [h, natDegree_zero] at hd; omega, by omega, by omega, ?_⟩
      rw [Finset.sum_range_succ, ← hsum, hd]; ring
  exact ⟨(key r).2.2.2, (key r).2.2.1⟩

/-- **The finite test.** The Pell equation has a solution up to constants with `deg A ≤ M` if and
only if some `Qᵣ`, `1 ≤ r ≤ M - g`, is constant and `deg a₀ + ⋯ + deg aᵣ₋₁ ≤ M`. -/
theorem pell_finite_test (h2 : (2 : K) ≠ 0) {g : ℕ} (hsq : Squarefree D)
    (hdeg : D.natDegree = 2 * g + 2) (hs : s ^ 2 = toInf K D) (M : ℕ) :
    (∃ A B, IsQuasiPell D A B ∧ A.natDegree ≤ M) ↔
      ∃ r, 1 ≤ r ∧ r + g ≤ M ∧ (∃ κ, (cfPQ D s r).2 = Polynomial.C κ) ∧
        ∑ j ∈ Finset.range r, (partialQuot s j).natDegree ≤ M := by
  have hr : NoRel s := noRel_of_not_isSquare hs (not_isSquare_of_squarefree hsq (by omega))
  have e3 : ∀ n, ((-1 : K[X]) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
  constructor
  · rintro ⟨A, B, ⟨hB, c, hc, h⟩, hA⟩
    obtain ⟨n, u, hu, hA', hBB⟩ := exists_convergent h2 hdeg hs hr hc hB h
    obtain ⟨d1, d2⟩ := natDegree_convH hdeg hs hr n
    have hAd : A.natDegree = (convH s (n + 1)).natDegree := by rw [hA', natDegree_C_mul hu]
    have hle := le_natDegree_convK hs hr n
    refine ⟨n + 1, by omega, by omega, ⟨(-1) ^ (n + 1) * ((u ^ 2)⁻¹ * c), ?_⟩, by omega⟩
    have hB2 : B ^ 2 = Polynomial.C u ^ 2 * convK s (n + 1) ^ 2 := by
      rcases hBB with h | h <;> rw [h] <;> ring
    have hnorm := conv_norm hs hr (n + 1)
    have e1 : Polynomial.C u ^ 2 * ((-1) ^ (n + 1) * (cfPQ D s (n + 1)).2) = Polynomial.C c := by
      rw [← hnorm, ← h, hA', hB2]; ring
    have e2 : Polynomial.C u ^ 2 * Polynomial.C ((u ^ 2)⁻¹) = 1 := by
      rw [← Polynomial.C_pow, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero 2 hu),
        Polynomial.C_1]
    rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    linear_combination (-(cfPQ D s (n + 1)).2) * e3 (n + 1) +
      (-1) ^ (n + 1) * Polynomial.C ((u ^ 2)⁻¹) * e1 -
      (-1) ^ (n + 1) * ((-1) ^ (n + 1) * (cfPQ D s (n + 1)).2) * e2
  · rintro ⟨r, hr1, -, ⟨κ, hκ⟩, hsum⟩
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    refine ⟨convH s (n + 1), convK s (n + 1), ⟨(convK_degree hs hr n).1, (-1) ^ (n + 1) * κ, ?_, ?_⟩,
      by rw [(natDegree_convH hdeg hs hr n).1]; exact hsum⟩
    · refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      rintro rfl
      exact cfQ_ne_zero hs hr (n + 1) (by rw [hκ, Polynomial.C_0])
    · rw [conv_norm hs hr (n + 1), hκ]
      simp

end

end EffectiveUniformMM
