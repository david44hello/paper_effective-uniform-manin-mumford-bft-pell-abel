/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.ElementaryIntegral
public import EffectiveUniformMM.Pell.Convergents
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The derivation `d/dx` on `K((1/X))` and the logarithmic derivative of a Pell solution
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

@[simp] theorem coeff_euler (f : LaurentSeries K) (n : ℤ) :
    (euler f).coeff n = (n : K) * f.coeff n := rfl

theorem euler_add (f h : LaurentSeries K) : euler (f + h) = euler f + euler h := by
  ext n; simp [mul_add]

theorem euler_mul (f h : LaurentSeries K) : euler (f * h) = euler f * h + f * euler h := by
  ext n
  have hs1 : (euler f).support ⊆ f.support := fun n hn hn' => hn (by simp [hn'])
  have hs2 : (euler h).support ⊆ h.support := fun n hn hn' => hn (by simp [hn'])
  rw [HahnSeries.coeff_add, coeff_euler, HahnSeries.coeff_mul,
    coeff_mul_left' f.isPWO_support hs1, coeff_mul_right' h.isPWO_support hs2,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have : n = ij.1 + ij.2 := (Finset.mem_antidiagonal.1 hij).2.2.symm
  rw [coeff_euler, coeff_euler, this]
  push_cast; ring

theorem ddx_add (f h : LaurentSeries K) : ddx (f + h) = ddx f + ddx h := by
  simp only [ddx, euler_add]; ring

theorem ddx_mul (f h : LaurentSeries K) : ddx (f * h) = ddx f * h + f * ddx h := by
  simp only [ddx, euler_mul]; ring

theorem ddx_toInf (p : K[X]) : ddx (toInf K p) = toInf K (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, ddx_add, hp, hq, derivative_add, map_add]
  | monomial n a =>
    rw [derivative_monomial, toInf_monomial, toInf_monomial]
    have : euler (single (-(n : ℤ)) a) = single (-(n : ℤ)) (-(n : K) * a) := by
      ext j
      rw [coeff_euler, coeff_single, coeff_single]
      split_ifs with h
      · rw [h]; push_cast; ring
      · simp
    rw [ddx, this, single_mul_single, one_mul]
    cases n with
    | zero => simp
    | succ n =>
      have e : (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -((n + 1 - 1 : ℕ) : ℤ) := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      ext j
      rw [e, HahnSeries.coeff_neg, coeff_single, coeff_single]
      split_ifs
      · push_cast; ring
      · simp

theorem ddx_zero : ddx (0 : LaurentSeries K) = 0 := by
  have := ddx_toInf (0 : K[X]); simpa using this

/-- `2 s s' = D'`. -/
theorem two_mul_ddx_root {D : K[X]} {s : LaurentSeries K} (hs : s ^ 2 = toInf K D) :
    2 * s * ddx s = toInf K (derivative D) := by
  rw [← ddx_toInf, ← hs, pow_two, ddx_mul]; ring

/-- **The logarithmic derivative of a Pell solution.** If `A² - D B² = 1` with `B ≠ 0` and
`deg D = 2g + 2`, then `B` divides `A'`, the quotient `h` has degree exactly `g`, and
`d/dx (A + B s) = (h / s) (A + B s)`. -/
theorem pell_logDeriv [CharZero K] {g : ℕ} {D : K[X]} {s : LaurentSeries K}
    (hdeg : D.natDegree = 2 * g + 2) (hs : s ^ 2 = toInf K D) {A B : K[X]} (hB : B ≠ 0)
    (h : A ^ 2 - D * B ^ 2 = 1) :
    ∃ H : K[X], derivative A = B * H ∧ H ≠ 0 ∧ H.natDegree = g ∧
      ddx (toInf K A + toInf K B * s) =
        toInf K H / s * (toInf K A + toInf K B * s) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hC2 : Polynomial.C (2 : K) = (2 : K[X]) := map_ofNat Polynomial.C 2
  have hD0 : D ≠ 0 := fun h => by simp [h] at hdeg
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hs; exact toInf_ne_zero hD0 hs.symm
  obtain ⟨hA0, hAd, -⟩ := pell_order h2 hdeg hs one_ne_zero hB (by rw [h, Polynomial.C_1])
  have hd := congrArg derivative h
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_one, Nat.cast_ofNat,
    hC2, Nat.add_one_sub_one, pow_one] at hd
  have hcop : IsCoprime B A := ⟨-(D * B), A, by linear_combination h⟩
  have hdvd : B ∣ derivative A := by
    have h3 : B ∣ A * (Polynomial.C 2 * derivative A) := by
      refine ⟨derivative D * B + D * 2 * derivative B, ?_⟩
      rw [hC2]; linear_combination hd
    have h4 := hcop.dvd_of_dvd_mul_left h3
    exact (isUnit_C.2 (isUnit_iff_ne_zero.2 h2)).dvd_mul_left.1 h4
  obtain ⟨H, hH⟩ := hdvd
  have hdA : (derivative A).natDegree = A.natDegree - 1 := natDegree_derivative A
  have hdA0 : derivative A ≠ 0 := by
    intro h0
    have := derivative_eq_zero.1 h0
    omega
  have hH0 : H ≠ 0 := fun h0 => hdA0 (by rw [hH, h0, mul_zero])
  have hHd : H.natDegree = g := by
    rw [hH, natDegree_mul hB hH0] at hdA; omega
  have hB2 : D * H = derivative D * B * Polynomial.C (1 / 2) + D * derivative B + (D * H -
      (derivative D * B * Polynomial.C (1 / 2) + D * derivative B)) := by ring
  -- `A H = D B' + D' B / 2`
  have hAH : 2 * (A * H) = 2 * (D * derivative B) + derivative D * B := by
    apply mul_left_cancel₀ hB
    rw [hH] at hd
    linear_combination hd
  refine ⟨H, hH, hH0, hHd, ?_⟩
  have hAH' := congrArg (toInf K) hAH
  simp only [map_mul, map_add, map_ofNat] at hAH'
  rw [ddx_add, ddx_mul, ddx_toInf, ddx_toInf, hH, map_mul, div_mul_eq_mul_div, eq_div_iff hs0]
  have hss := two_mul_ddx_root hs
  have h2' : (2 : LaurentSeries K) ≠ 0 := by
    rw [← map_ofNat (toInf K) 2, ← hC2]; exact toInf_ne_zero (Polynomial.C_ne_zero.2 h2)
  apply mul_left_cancel₀ h2'
  linear_combination toInf K B * hss - hAH' + 2 * toInf K (derivative B) * hs

end EffectiveUniformMM
