/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Residues of logarithmic derivatives on `y² = D(x)`

For `u = a + b y` the rational function `logQ D a b = W / n`, with norm `n = a² - D b²` and
`W = 2 D (a b' - a' b) + a b D'`, is (up to the factor `y / (2D)`) the part of the logarithmic
derivative of `u` that is odd under `y ↦ -y`. It is additive in `u`. At a point `t` with
`D(t) ≠ 0` it has at most a simple pole, with residue an integer multiple of a square root of
`D(t)`; at a simple root of `D` it is regular.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial

variable {K : Type*} [Field K]

/-- The norm `a² - D b²`. -/
noncomputable def nrm (D a b : K[X]) : K[X] := a ^ 2 - D * b ^ 2

/-- The numerator `2 D (a b' - a' b) + a b D'`. -/
noncomputable def wrn (D a b : K[X]) : K[X] :=
  2 * D * (a * derivative b - derivative a * b) + a * b * derivative D

/-- The odd part of the logarithmic derivative of `a + b y`, as a rational function. -/
noncomputable def logQ (D a b : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (wrn D a b) / algebraMap K[X] (RatFunc K) (nrm D a b)

/-- The rational function `f` is regular at `t`. -/
def Reg (t : K) (f : RatFunc K) : Prop :=
  ∃ p q : K[X], q.eval t ≠ 0 ∧ f * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p

local notation "ι" => algebraMap K[X] (RatFunc K)

theorem iota_ne_zero {p : K[X]} (hp : p ≠ 0) : ι p ≠ 0 := by
  simpa using hp

theorem ne_zero_of_eval {p : K[X]} {t : K} (h : p.eval t ≠ 0) : p ≠ 0 := by
  rintro rfl; simp at h

theorem reg_poly (t : K) (p : K[X]) : Reg t (ι p) := ⟨p, 1, by simp, by simp⟩

theorem reg_div {t : K} (p : K[X]) {q : K[X]} (hq : q.eval t ≠ 0) : Reg t (ι p / ι q) :=
  ⟨p, q, hq, div_mul_cancel₀ _ (iota_ne_zero (ne_zero_of_eval hq))⟩

theorem Reg.add {t : K} {f h : RatFunc K} (hf : Reg t f) (hh : Reg t h) : Reg t (f + h) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨p', q', hq', hp'⟩ := hh
  refine ⟨p * q' + p' * q, q * q', by simpa using ⟨hq, hq'⟩, ?_⟩
  simp only [map_add, map_mul]
  linear_combination ι q' * hp + ι q * hp'

theorem Reg.mul {t : K} {f h : RatFunc K} (hf : Reg t f) (hh : Reg t h) : Reg t (f * h) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨p', q', hq', hp'⟩ := hh
  refine ⟨p * p', q * q', by simpa using ⟨hq, hq'⟩, ?_⟩
  simp only [map_mul]
  linear_combination h * ι q' * hp + ι p * hp'

theorem Reg.sub {t : K} {f h : RatFunc K} (hf : Reg t f) (hh : Reg t h) : Reg t (f - h) := by
  have := hf.add ((reg_poly t (-1)).mul hh)
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact this

theorem reg_sum {t : K} {α : Type*} (s : Finset α) (f : α → RatFunc K) (h : ∀ i ∈ s, Reg t (f i)) :
    Reg t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_poly t 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A polynomial that is a regular function times a polynomial vanishing at `t` vanishes at `t`. -/
theorem Reg.eval_eq_zero {t : K} {f : RatFunc K} (hf : Reg t f) {G H : K[X]}
    (h : ι G = f * ι H) (hH : H.eval t = 0) : G.eval t = 0 := by
  obtain ⟨p, q, hq, hp⟩ := hf
  have h1 : G * q = p * H := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, map_mul, h]; linear_combination ι H * hp
  have h2 := congrArg (Polynomial.eval t) h1
  rw [eval_mul, eval_mul, hH, mul_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right hq

/-! ### Algebra of `nrm`, `wrn`, `logQ` -/

theorem nrm_mul (D a b c d : K[X]) :
    nrm D (a * c + D * b * d) (a * d + b * c) = nrm D a b * nrm D c d := by
  simp only [nrm]; ring

theorem wrn_mul (D a b c d : K[X]) :
    wrn D (a * c + D * b * d) (a * d + b * c) =
      wrn D a b * nrm D c d + nrm D a b * wrn D c d := by
  simp only [nrm, wrn, derivative_add, derivative_mul]; ring

theorem logQ_mul {D a b c d : K[X]} (h1 : nrm D a b ≠ 0) (h2 : nrm D c d ≠ 0) :
    logQ D (a * c + D * b * d) (a * d + b * c) = logQ D a b + logQ D c d := by
  have e1 := iota_ne_zero h1
  have e2 := iota_ne_zero h2
  rw [logQ, logQ, logQ, nrm_mul, wrn_mul, map_add, map_mul, map_mul, map_mul]
  field_simp

theorem logQ_conj (D a b : K[X]) : logQ D a (-b) = -logQ D a b := by
  have h1 : nrm D a (-b) = nrm D a b := by simp only [nrm]; ring
  have h2 : wrn D a (-b) = -wrn D a b := by simp only [wrn, derivative_neg]; ring
  rw [logQ, logQ, h1, h2, map_neg, neg_div]

theorem nrm_scale (D c a b : K[X]) : nrm D (c * a) (c * b) = c ^ 2 * nrm D a b := by
  simp only [nrm]; ring

theorem logQ_scale {D c : K[X]} (hc : c ≠ 0) (a b : K[X]) :
    logQ D (c * a) (c * b) = logQ D a b := by
  have h2 : wrn D (c * a) (c * b) = c ^ 2 * wrn D a b := by
    simp only [wrn, derivative_mul]; ring
  rw [logQ, logQ, nrm_scale, h2, map_mul, map_mul]
  exact mul_div_mul_left _ _ (iota_ne_zero (pow_ne_zero 2 hc))

/-- The values of `logQ` on pairs of nonzero norm form a group. -/
noncomputable def logGroup (D : K[X]) : AddSubgroup (RatFunc K) where
  carrier := {f | ∃ a b, nrm D a b ≠ 0 ∧ logQ D a b = f}
  zero_mem' := ⟨1, 0, by simp [nrm], by simp [logQ, wrn]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, h1, rfl⟩ ⟨c, d, h2, rfl⟩
    exact ⟨_, _, by rw [nrm_mul]; exact mul_ne_zero h1 h2, logQ_mul h1 h2⟩
  neg_mem' := by
    rintro _ ⟨a, b, h1, rfl⟩
    refine ⟨a, -b, ?_, logQ_conj D a b⟩
    simpa [nrm] using h1

/-- Common factors can be removed. -/
theorem exists_coprime_pair (a b : K[X]) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c a₁ b₁, c ≠ 0 ∧ a = c * a₁ ∧ b = c * b₁ ∧ IsCoprime a₁ b₁ := by
  classical
  have hg : EuclideanDomain.gcd a b ≠ 0 := by
    intro h0
    rw [EuclideanDomain.gcd_eq_zero_iff] at h0
    tauto
  obtain ⟨a₁, ha⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b₁, hb⟩ := EuclideanDomain.gcd_dvd_right a b
  refine ⟨_, a₁, b₁, hg, ha, hb, EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
  have h1 := EuclideanDomain.gcd_eq_gcd_ab a b
  apply mul_left_cancel₀ hg
  linear_combination -h1 - EuclideanDomain.gcdA a b * ha - EuclideanDomain.gcdB a b * hb

theorem eval_ne_zero_of_coprime {a b : K[X]} (h : IsCoprime a b) (t : K) :
    a.eval t ≠ 0 ∨ b.eval t ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h
  by_contra hc
  push Not at hc
  have := congrArg (Polynomial.eval t) huv
  simp [hc.1, hc.2] at this

theorem exists_factor {p : K[X]} {t : K} (h : p.eval t = 0) : ∃ q, p = (X - C t) * q :=
  dvd_iff_isRoot.2 h

/-- The identity `a W = -D b n' + n (2 D b' + b D')`. -/
theorem wrn_identity (D a b : K[X]) :
    a * wrn D a b = -(D * b) * derivative (nrm D a b) +
      nrm D a b * (2 * D * derivative b + b * derivative D) := by
  simp only [nrm, wrn, derivative_sub, derivative_mul, pow_two]; ring

/-- At a point with `D(t) ≠ 0` the residue is an integer multiple of `ρ`, `ρ² = D(t)`. -/
theorem residue_logQ {D a b : K[X]} {t ρ : K} (hD : D.eval t ≠ 0) (hρ : ρ ^ 2 = D.eval t)
    (hn : nrm D a b ≠ 0) :
    ∃ m : ℤ, Reg t (logQ D a b - ι (C (ρ * m)) / ι (X - C t)) := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hn (by simp [nrm, hc.1, hc.2])
  obtain ⟨c, a₁, b₁, hc, rfl, rfl, hcop⟩ := exists_coprime_pair a b hab
  rw [logQ_scale hc]
  rw [nrm_scale] at hn
  have hn₁ := right_ne_zero_of_mul hn
  by_cases hnt : (nrm D a₁ b₁).eval t = 0
  · have he : a₁.eval t ^ 2 = D.eval t * b₁.eval t ^ 2 := by
      simpa [nrm, sub_eq_zero] using hnt
    have hb : b₁.eval t ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at he
      rcases eval_ne_zero_of_coprime hcop t with h | h
      · exact h (pow_eq_zero_iff two_ne_zero |>.1 he)
      · exact h h0
    have ha : a₁.eval t ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at he
      exact mul_ne_zero hD (pow_ne_zero 2 hb) he.symm
    set k := rootMultiplicity t (nrm D a₁ b₁) with hk
    obtain ⟨n₂, hn₂, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hn₁ t
    rw [← hk] at hn₂
    have hn₂t : n₂.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
    have hkpos : 0 < k := (rootMultiplicity_pos hn₁).2 hnt
    set r := D.eval t * b₁.eval t / a₁.eval t with hr
    have hr2 : r ^ 2 = ρ ^ 2 := by
      rw [hr, hρ, div_pow, mul_pow, he]; field_simp
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ρ * m = -(r * k) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr2 with h | h
      · exact ⟨-k, by rw [h]; push_cast; ring⟩
      · exact ⟨k, by rw [h]; push_cast; ring⟩
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, D * b₁ - C r * a₁ = (X - C t) * c₁ := by
      apply exists_factor
      rw [eval_sub, eval_mul, eval_mul, eval_C, hr]; field_simp; ring
    have hder : derivative (nrm D a₁ b₁) * (X - C t) =
        C (k : K) * nrm D a₁ b₁ + (X - C t) * ((X - C t) ^ k * derivative n₂) := by
      obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [hn₂, hl, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
    refine ⟨m, ?_⟩
    have hy : (X - C t : K[X]) ≠ 0 := X_sub_C_ne_zero t
    have hden : (a₁ * n₂).eval t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero ha hn₂t
    have key : logQ D a₁ b₁ - ι (C (ρ * m)) / ι (X - C t) =
        ι (-(c₁ * C (k : K)) * n₂ - D * b₁ * derivative n₂ +
          (2 * D * derivative b₁ + b₁ * derivative D) * n₂) / ι (a₁ * n₂) := by
      rw [logQ, div_sub_div _ _ (iota_ne_zero hn₁) (iota_ne_zero hy),
        div_eq_div_iff (mul_ne_zero (iota_ne_zero hn₁) (iota_ne_zero hy))
          (iota_ne_zero (ne_zero_of_eval hden)), hm]
      simp only [← map_mul, ← map_sub]
      congr 1
      have hW := wrn_identity D a₁ b₁
      simp only [map_neg, map_mul]
      linear_combination (X - C t) * n₂ * hW - D * b₁ * n₂ * hder -
        C (k : K) * nrm D a₁ b₁ * n₂ * hc₁ +
        D * b₁ * (X - C t) * derivative n₂ * hn₂
    rw [key]
    exact reg_div _ hden
  · exact ⟨0, by simpa [logQ] using reg_div (wrn D a₁ b₁) hnt⟩

/-- At a simple root of `D` the function `logQ` is regular. -/
theorem reg_logQ_of_root {D a b : K[X]} {t : K} (hD : D.eval t = 0)
    (hD' : (derivative D).eval t ≠ 0) (hn : nrm D a b ≠ 0) : Reg t (logQ D a b) := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hn (by simp [nrm, hc.1, hc.2])
  obtain ⟨c, a₁, b₁, hc, rfl, rfl, hcop⟩ := exists_coprime_pair a b hab
  rw [logQ_scale hc]
  by_cases ha : a₁.eval t = 0
  · have hb : b₁.eval t ≠ 0 := (eval_ne_zero_of_coprime hcop t).resolve_left (by simpa using ha)
    obtain ⟨a₂, ha₂⟩ := exists_factor ha
    obtain ⟨D₁, hD₁⟩ := exists_factor hD
    have hD₁t : D₁.eval t ≠ 0 := by
      rw [hD₁] at hD'
      simpa [derivative_mul] using hD'
    have hden : ((X - C t) * a₂ ^ 2 - D₁ * b₁ ^ 2).eval t ≠ 0 := by
      simpa using ⟨hD₁t, hb⟩
    have h1 : nrm D a₁ b₁ = (X - C t) * ((X - C t) * a₂ ^ 2 - D₁ * b₁ ^ 2) := by
      rw [nrm, ha₂]; nth_rw 1 [hD₁]; ring
    have h2 : wrn D a₁ b₁ = (X - C t) *
        (2 * D₁ * (a₁ * derivative b₁ - derivative a₁ * b₁) + a₂ * b₁ * derivative D) := by
      rw [wrn]
      linear_combination 2 * (a₁ * derivative b₁ - derivative a₁ * b₁) * hD₁ +
        b₁ * derivative D * ha₂
    rw [logQ, h1, h2, map_mul, map_mul,
      mul_div_mul_left _ _ (iota_ne_zero (X_sub_C_ne_zero t))]
    exact reg_div _ hden
  · apply reg_div
    simpa [nrm, hD] using ha

/-- The contribution `2 D q' + q D'` of an exact form, for `q = b / e`. -/
noncomputable def exactQ (D b e : K[X]) : RatFunc K :=
  ι (2 * D * (derivative b * e - b * derivative e) + b * e * derivative D) / ι (e ^ 2)

/-- No pole of `q` at a point with `D(t) ≠ 0`. -/
theorem exactQ_no_pole [CharZero K] {D b e : K[X]} {t : K} (hD : D.eval t ≠ 0) (he : e ≠ 0)
    (hcop : IsCoprime b e) (h : Reg t (exactQ D b e * ι (X - C t))) : e.eval t ≠ 0 := by
  intro h0
  have hb : b.eval t ≠ 0 := (eval_ne_zero_of_coprime hcop t).resolve_right (by simpa using h0)
  obtain ⟨e₁, he₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ he t
  have hm : 0 < rootMultiplicity t e := (rootMultiplicity_pos he).2 h0
  obtain ⟨l, hl⟩ : ∃ l, rootMultiplicity t e = l + 1 := ⟨rootMultiplicity t e - 1, by omega⟩
  rw [hl] at he₁
  have he₁t : e₁.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have hde : derivative e = (X - C t) ^ l * (C ((l : K) + 1) * e₁ + (X - C t) * derivative e₁) := by
    rw [he₁, derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  set G : K[X] := 2 * D * ((X - C t) * derivative b * e₁ -
    b * (C ((l : K) + 1) * e₁ + (X - C t) * derivative e₁)) + (X - C t) * b * e₁ * derivative D
  have h1 : 2 * D * (derivative b * e - b * derivative e) + b * e * derivative D =
      (X - C t) ^ l * G := by
    rw [hde]; nth_rw 1 2 [he₁]; simp only [G]; ring
  have hy := iota_ne_zero (X_sub_C_ne_zero t)
  have hG : ι G = exactQ D b e * ι (X - C t) * ι ((X - C t) ^ (l + 1) * e₁ ^ 2) := by
    rw [exactQ, h1]
    have h2 : e ^ 2 = (X - C t) ^ l * ((X - C t) ^ (l + 2) * e₁ ^ 2) := by rw [he₁]; ring
    rw [h2]
    have h3 := iota_ne_zero (ne_zero_of_eval he₁t)
    simp only [map_mul, map_pow]
    field_simp
    ring
  have := h.eval_eq_zero hG (by simp)
  simp only [G, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_sub,
    add_zero, mul_neg, neg_eq_zero, eval_ofNat] at this
  have hl1 : (l : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  exact mul_ne_zero (mul_ne_zero two_ne_zero hD) (mul_ne_zero hb (mul_ne_zero hl1 he₁t)) this

/-- No pole of `q` at a simple root of `D`. -/
theorem exactQ_no_pole_of_root [CharZero K] {D b e : K[X]} {t : K} (hD : D.eval t = 0)
    (hD' : (derivative D).eval t ≠ 0) (he : e ≠ 0) (hcop : IsCoprime b e)
    (h : Reg t (exactQ D b e)) : e.eval t ≠ 0 := by
  intro h0
  have hb : b.eval t ≠ 0 := (eval_ne_zero_of_coprime hcop t).resolve_right (by simpa using h0)
  obtain ⟨e₁, he₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ he t
  have hm : 0 < rootMultiplicity t e := (rootMultiplicity_pos he).2 h0
  obtain ⟨l, hl⟩ : ∃ l, rootMultiplicity t e = l + 1 := ⟨rootMultiplicity t e - 1, by omega⟩
  rw [hl] at he₁
  have he₁t : e₁.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨D₁, hD₁⟩ := exists_factor hD
  have hD₁t : (derivative D).eval t = D₁.eval t := by rw [hD₁]; simp [derivative_mul]
  have hde : derivative e = (X - C t) ^ l * (C ((l : K) + 1) * e₁ + (X - C t) * derivative e₁) := by
    rw [he₁, derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  set G : K[X] := 2 * D₁ * ((X - C t) * derivative b * e₁ -
    b * (C ((l : K) + 1) * e₁ + (X - C t) * derivative e₁)) + b * e₁ * derivative D
  have h1 : 2 * D * (derivative b * e - b * derivative e) + b * e * derivative D =
      (X - C t) ^ (l + 1) * G := by
    rw [hde]; nth_rw 1 2 [he₁]; nth_rw 1 [hD₁]; simp only [G]; ring
  have hy := iota_ne_zero (X_sub_C_ne_zero t)
  have hG : ι G = exactQ D b e * ι ((X - C t) ^ (l + 1) * e₁ ^ 2) := by
    rw [exactQ, h1]
    have h2 : e ^ 2 = (X - C t) ^ (l + 1) * ((X - C t) ^ (l + 1) * e₁ ^ 2) := by rw [he₁]; ring
    rw [h2]
    have h3 := iota_ne_zero (ne_zero_of_eval he₁t)
    simp only [map_mul, map_pow]
    field_simp
  have h4 := h.eval_eq_zero hG (by simp)
  have h5 : (b.eval t * e₁.eval t * D₁.eval t) * (2 * (l : K) + 1) = 0 := by
    simp only [G, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_sub,
      add_zero, eval_ofNat, hD₁t] at h4
    linear_combination -h4
  have hl1 : 2 * (l : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * l)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb he₁t) (hD₁t ▸ hD')) hl1 h5

end EffectiveUniformMM
