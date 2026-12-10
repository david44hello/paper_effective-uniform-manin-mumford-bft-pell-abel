/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.Abel
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# The square root of a monic polynomial of even degree in `K((1/X))`

Over a field of characteristic `≠ 2`, a monic polynomial of even degree has a square root in
`K((1/X))`. With this, Abel's theorem is stated without a hypothesis on the root.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

/-- A power series with constant term `1` is a square when `2 ≠ 0`. -/
theorem exists_sq_eq_powerSeries (h2 : (2 : K) ≠ 0) (u : PowerSeries K)
    (hu : PowerSeries.constantCoeff u = 1) : ∃ r : PowerSeries K, r ^ 2 = u := by
  have hmem : ∀ v : PowerSeries K, v ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries K)) ↔
      PowerSeries.constantCoeff v = 0 := fun v => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  obtain ⟨r, hr, -⟩ := HenselianRing.is_henselian (R := PowerSeries K)
    (I := Ideal.span {PowerSeries.X}) (X ^ 2 - Polynomial.C u)
    (monic_X_pow_sub_C u two_ne_zero) 1 (by simp [hmem, hu]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa [one_add_one_eq_two, map_ofNat] using h2)
  exact ⟨r, by simpa [sub_eq_zero] using hr⟩

/-- `toInf D = X^n · D.reverse (1/X)` for `n = deg D`. -/
theorem toInf_eq_single_mul_reverse (D : K[X]) :
    toInf K D = single (-(D.natDegree : ℤ)) (1 : K) *
      HahnSeries.ofPowerSeries ℤ K (D.reverse : PowerSeries K) := by
  ext j
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  rcases lt_or_ge (j + D.natDegree) 0 with h | h
  · rw [coeff_eq_zero_of_lt_order, ofPowerSeries_apply, embDomain_of_notMem_range]
    · rintro ⟨n, hn⟩
      simp at hn
      omega
    · by_cases hD : D = 0
      · subst hD; simp at h ⊢; exact h
      · rw [order_toInf hD]; omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, ofPowerSeries_apply_coeff, Polynomial.coeff_coe, coeff_reverse]
    by_cases hnD : n ≤ D.natDegree
    · rw [revAt_le hnD, show j = -((D.natDegree - n : ℕ) : ℤ) by omega, coeff_toInf]
    · rw [revAt_eq_self_of_lt (by omega), coeff_toInf_pos D (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]

/-- A monic polynomial of even degree has a square root in `K((1/X))`. -/
theorem exists_sq_eq_toInf (h2 : (2 : K) ≠ 0) {D : K[X]} (hD : D.Monic) {n : ℕ}
    (hdeg : D.natDegree = 2 * n) : ∃ s : LaurentSeries K, s ^ 2 = toInf K D := by
  obtain ⟨r, hr⟩ := exists_sq_eq_powerSeries h2 (D.reverse : PowerSeries K) (by
    rw [Polynomial.constantCoeff_coe, coeff_zero_reverse]; exact hD)
  refine ⟨single (-(n : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K r, ?_⟩
  have hn : -(n : ℤ) + -(n : ℤ) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
  rw [toInf_eq_single_mul_reverse, ← hr, mul_pow, map_pow, pow_two (single _ _),
    single_mul_single, hdeg, hn, one_mul]

/-- **Abel's theorem.** Let `D` be monic and squarefree of degree `2g + 2` over a field with
`2 ≠ 0`. Then `D` has a square root `s` in `K((1/X))`, and for either root: the Pell equation
`A² - D B² = 1` has a solution with `B ≠ 0` if and only if the continued fraction of `s` is
eventually periodic. Every solution has `deg A ≥ g + 1` and gives a period of length at most
`2 (deg A - g)`, valid from the first partial quotient after the integral part. -/
theorem abel_pell (h2 : (2 : K) ≠ 0) {g : ℕ} {D : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (hdeg : D.natDegree = 2 * g + 2) :
    (∃ s : LaurentSeries K, s ^ 2 = toInf K D) ∧
    ∀ s : LaurentSeries K, s ^ 2 = toInf K D →
      ((∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1) ↔
        ∃ L ≥ 1, ∃ n₀, ∀ n ≥ n₀, partialQuot s (n + L) = partialQuot s n) ∧
      ∀ A B : K[X], B ≠ 0 → A ^ 2 - D * B ^ 2 = 1 →
        g + 1 ≤ A.natDegree ∧ ∃ L, 1 ≤ L ∧ L ≤ 2 * (A.natDegree - g) ∧
          ∀ n ≥ 1, partialQuot s (n + L) = partialQuot s n :=
  ⟨exists_sq_eq_toInf h2 hD (n := g + 1) (by omega),
    fun _ hs => abel_pell_periodic h2 hsq hdeg hs⟩

end EffectiveUniformMM
