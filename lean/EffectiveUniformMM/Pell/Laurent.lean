/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.ContinuedFraction
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Laurent series at infinity: polynomial part and order
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

theorem toInf_monomial (n : ℕ) (a : K) :
    toInf K (monomial n a) = single (-(n : ℤ)) a := by
  rw [toInf, coe_eval₂RingHom, eval₂_monomial, single_pow, C_apply, single_mul_single]
  simp

theorem coeff_toInf (p : K[X]) (n : ℕ) : (toInf K p).coeff (-(n : ℤ)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [toInf_monomial, coeff_single, Polynomial.coeff_monomial]
    by_cases h : n = m
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem coeff_toInf_pos (p : K[X]) {j : ℤ} (hj : 0 < j) : (toInf K p).coeff j = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [toInf_monomial, coeff_single, ite_eq_right (by omega)]

theorem toInf_injective : Function.Injective (toInf K) := by
  intro p q h
  ext n
  rw [← coeff_toInf, ← coeff_toInf, h]

theorem toInf_eq_zero {p : K[X]} : toInf K p = 0 ↔ p = 0 := by
  rw [← map_zero (toInf K)]; exact toInf_injective.eq_iff

theorem toInf_ne_zero {p : K[X]} (hp : p ≠ 0) : toInf K p ≠ 0 := fun h => hp (toInf_eq_zero.1 h)

theorem order_toInf {p : K[X]} (hp : p ≠ 0) : (toInf K p).order = -(p.natDegree : ℤ) := by
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    rw [coeff_toInf]
    exact leadingCoeff_ne_zero.2 hp
  · rw [le_order_iff_forall (toInf_ne_zero hp)]
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    rw [hn, coeff_toInf]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem toInf_C_two : toInf K (Polynomial.C 2) = 2 := by
  rw [show Polynomial.C (2 : K) = (2 : K[X]) from map_ofNat Polynomial.C 2, map_ofNat]

/-- `Small f`: the series `f` has only terms of negative degree in `X`. -/
def Small (f : LaurentSeries K) : Prop := ∀ j : ℤ, j ≤ 0 → f.coeff j = 0

theorem small_zero : Small (0 : LaurentSeries K) := fun _ _ => by simp

theorem Small.neg {f : LaurentSeries K} (hf : Small f) : Small (-f) := fun j hj => by
  simp [hf j hj]

theorem Small.add {f h : LaurentSeries K} (hf : Small f) (hh : Small h) : Small (f + h) :=
  fun j hj => by simp [hf j hj, hh j hj]

theorem small_of_order_pos {f : LaurentSeries K} (hf : 0 < f.order) : Small f := fun _ hj =>
  coeff_eq_zero_of_lt_order (lt_of_le_of_lt hj hf)

theorem Small.order_pos {f : LaurentSeries K} (hf : Small f) (h0 : f ≠ 0) : 0 < f.order := by
  by_contra h
  exact h0 (coeff_order_eq_zero.1 (hf f.order (not_lt.1 h)))

theorem coeff_polyPart (f : LaurentSeries K) (n : ℕ) :
    (polyPart f).coeff n = f.coeff (-(n : ℤ)) := by
  rw [polyPart, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range _) n]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    exact (coeff_eq_zero_of_lt_order (by omega)).symm

theorem small_sub_polyPart (f : LaurentSeries K) : Small (f - toInf K (polyPart f)) := by
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
  rw [HahnSeries.coeff_sub, coeff_toInf, coeff_polyPart, sub_self]

theorem polyPart_eq {f : LaurentSeries K} {p : K[X]} (h : Small (f - toInf K p)) :
    polyPart f = p := by
  ext n
  have := h (-(n : ℤ)) (by omega)
  rw [HahnSeries.coeff_sub, coeff_toInf, sub_eq_zero] at this
  rw [coeff_polyPart, this]

theorem order_inv' {f : LaurentSeries K} (hf : f ≠ 0) : f⁻¹.order = -f.order := by
  have h := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

/-- A small perturbation of a polynomial of positive degree keeps the order. -/
theorem order_toInf_add_small {p : K[X]} {r : LaurentSeries K} (hp : p ≠ 0) (hr : Small r) :
    toInf K p + r ≠ 0 ∧ (toInf K p + r).order = -(p.natDegree : ℤ) := by
  have hc : (toInf K p + r).coeff (-(p.natDegree : ℤ)) ≠ 0 := by
    rw [HahnSeries.coeff_add, coeff_toInf, hr _ (by omega), add_zero]
    exact leadingCoeff_ne_zero.2 hp
  have h0 : toInf K p + r ≠ 0 := ne_zero_of_coeff_ne_zero hc
  refine ⟨h0, le_antisymm (order_le_of_coeff_ne_zero hc) ?_⟩
  rw [le_order_iff_forall h0]
  intro j hj
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
  rw [HahnSeries.coeff_add, hr _ (by omega), add_zero, hn, coeff_toInf]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A series of negative order has a nonconstant polynomial part of that degree. -/
theorem natDegree_polyPart {f : LaurentSeries K} (hf : f.order ≤ 0) (h0 : f ≠ 0) :
    polyPart f ≠ 0 ∧ ((polyPart f).natDegree : ℤ) = -f.order := by
  have hp : polyPart f ≠ 0 := by
    intro h
    have h1 := coeff_polyPart f (-f.order).toNat
    rw [h, Polynomial.coeff_zero] at h1
    have h2 : (-(((-f.order).toNat : ℕ) : ℤ)) = f.order := by omega
    rw [h2] at h1
    exact h0 (coeff_order_eq_zero.1 h1.symm)
  refine ⟨hp, ?_⟩
  have h := (order_toInf_add_small hp (small_sub_polyPart f)).2
  rw [add_sub_cancel] at h
  omega

end EffectiveUniformMM
