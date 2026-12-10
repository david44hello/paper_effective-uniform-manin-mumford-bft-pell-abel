/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Siegel–Cholesky bound for semidefinite reduced forms

Let `R = Uᵀ D U` with `U` upper unitriangular, `|u_{pq}| ≤ 1/2` for `p < q`, and `D = diag(d)` with
`d_{p+1} ≥ (3/4) d_p ≥ 0`; zero entries `d_p` are allowed. If `r` is the number of nonzero `d_p`
(the rank of `R`), then `R ⪰ (r² 4^r)⁻¹ diag(R₁₁, …, R_gg) ⪰ 4^{-2g²} diag(R₁₁, …, R_gg)`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Finset

variable {g : ℕ}

/-- `(U, d)` is Siegel-reduced Cholesky data: `U` is upper unitriangular with entries of absolute
value at most `1/2` above the diagonal, `d ≥ 0` and `d_{p+1} ≥ (3/4) d_p`. -/
structure IsSiegelReduced (U : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) : Prop where
  diag : ∀ p, U p p = 1
  lower : ∀ p q, q < p → U p q = 0
  upper : ∀ p q, p < q → |U p q| ≤ 1 / 2
  nonneg : ∀ p, 0 ≤ d p
  growth : ∀ p q : Fin g, (q : ℕ) = p + 1 → 3 / 4 * d p ≤ d q

/-- The quadratic form `R = Uᵀ diag(d) U` of Cholesky data. -/
def choleskyForm (U : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Uᵀ * diagonal d * U

/-! ### Growth of `d` and the support of `d` -/

section Growth

variable {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}

/-- The growth condition iterated `k` times. -/
private lemma growth_iterate (h : IsSiegelReduced U d) (p : Fin g) (k : ℕ) :
    ∀ q : Fin g, (q : ℕ) = p + k → d p ≤ (4 / 3) ^ k * d q := by
  induction k with
  | zero =>
    intro q hq
    have hqp : q = p := Fin.ext (by simpa using hq)
    simp [hqp]
  | succ k ih =>
    intro q hq
    have hk : (p : ℕ) + k < g := by have := q.isLt; omega
    have hstep := h.growth ⟨p + k, hk⟩ q (by simp only [hq]; omega)
    calc d p ≤ (4 / 3) ^ k * d ⟨p + k, hk⟩ := ih _ rfl
      _ ≤ (4 / 3) ^ k * (4 / 3 * d q) := by gcongr; linarith
      _ = (4 / 3) ^ (k + 1) * d q := by ring

/-- `d_p ≤ (4/3)^(q-p) d_q` for `p ≤ q`. -/
private lemma le_pow_mul (h : IsSiegelReduced U d) {p q : Fin g} (hpq : p ≤ q) :
    d p ≤ (4 / 3) ^ ((q : ℕ) - p) * d q :=
  growth_iterate h p _ q (by have : (p : ℕ) ≤ q := hpq; omega)

/-- The nonzero entries of `d` form a final segment. -/
private lemma ne_zero_of_le (h : IsSiegelReduced U d) {p q : Fin g} (hpq : p ≤ q)
    (hp : d p ≠ 0) : d q ≠ 0 := by
  intro hq
  have hle := le_pow_mul h hpq
  rw [hq, mul_zero] at hle
  exact hp (le_antisymm hle (h.nonneg p))

/-- If `d_p ≠ 0` and `p ≤ q`, then `q - p < r`, the number of nonzero entries of `d`. -/
private lemma sub_lt_card (h : IsSiegelReduced U d) {p q : Fin g} (hpq : p ≤ q)
    (hp : d p ≠ 0) : (q : ℕ) - p < #{l | d l ≠ 0} := by
  have hsub : Finset.Icc p q ⊆ ({l | d l ≠ 0} : Finset (Fin g)) := fun l hl ↦ by
    simpa using ne_zero_of_le h (Finset.mem_Icc.mp hl).1 hp
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Icc] at hcard
  have hle : (p : ℕ) ≤ q := hpq
  omega

end Growth

/-! ### The diagonal of `R` -/

section Diagonal

variable {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}

/-- `R_pp = ∑_l d_l u_lp²`. -/
private lemma choleskyForm_diag (U : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (p : Fin g) :
    choleskyForm U d p p = ∑ l, d l * U l p ^ 2 := by
  rw [choleskyForm, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  exact sum_congr rfl fun l _ ↦ by ring

private lemma choleskyForm_diag_nonneg (h : IsSiegelReduced U d) (p : Fin g) :
    0 ≤ choleskyForm U d p p := by
  rw [choleskyForm_diag]
  exact sum_nonneg fun l _ ↦ mul_nonneg (h.nonneg l) (sq_nonneg _)

/-- The geometric sum `∑_{j=1}^{r} (4/3)^j = 4 ((4/3)^r - 1)`. -/
private lemma geom_four_thirds (r : ℕ) :
    ∑ j ∈ range r, (4 / 3 : ℝ) ^ (j + 1) = 4 * ((4 / 3) ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; ring

/-- The powers `(4/3)^(p-l)` over `l < p` with `d_l ≠ 0` are part of a geometric sum. -/
private lemma sum_pow_sub_le (h : IsSiegelReduced U d) (p : Fin g) :
    ∑ l with l < p ∧ d l ≠ 0, (4 / 3 : ℝ) ^ ((p : ℕ) - l) ≤
      4 * ((4 / 3) ^ #{l | d l ≠ 0} - 1) := by
  rw [← geom_four_thirds]
  have hinj : Set.InjOn (fun l : Fin g ↦ (p : ℕ) - l - 1)
      (({l | l < p ∧ d l ≠ 0} : Finset (Fin g)) : Set (Fin g)) := by
    intro l hl m hm hlm
    have h1 : (l : ℕ) < p := (Finset.mem_filter.mp hl).2.1
    have h2 : (m : ℕ) < p := (Finset.mem_filter.mp hm).2.1
    have h3 : (p : ℕ) - l - 1 = p - m - 1 := hlm
    exact Fin.ext (by omega)
  calc ∑ l with l < p ∧ d l ≠ 0, (4 / 3 : ℝ) ^ ((p : ℕ) - l)
      = ∑ l with l < p ∧ d l ≠ 0, (4 / 3 : ℝ) ^ ((p : ℕ) - l - 1 + 1) := by
        refine sum_congr rfl fun l hl ↦ ?_
        have hlp : (l : ℕ) < p := (Finset.mem_filter.mp hl).2.1
        congr 1
        omega
    _ = ∑ j ∈ image (fun l : Fin g ↦ (p : ℕ) - l - 1) {l | l < p ∧ d l ≠ 0},
          (4 / 3 : ℝ) ^ (j + 1) := (sum_image (f := fun j ↦ (4 / 3 : ℝ) ^ (j + 1)) hinj).symm
    _ ≤ ∑ j ∈ range #{l | d l ≠ 0}, (4 / 3 : ℝ) ^ (j + 1) := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ by positivity
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hlp, hdl⟩ := (Finset.mem_filter.mp hl).2
        have := sub_lt_card h hlp.le hdl
        exact Finset.mem_range.mpr (by omega)

/-- Each term of `R_pp = ∑_l d_l u_lp²`: the diagonal term is `d_p`, the terms `l < p` are at most
`(1/4) (4/3)^(p-l) d_p`, and the others vanish. -/
private lemma diag_term_le (h : IsSiegelReduced U d) (p l : Fin g) :
    d l * U l p ^ 2 ≤ (if l = p then d p else 0) +
      (if l < p ∧ d l ≠ 0 then 1 / 4 * d p * (4 / 3 : ℝ) ^ ((p : ℕ) - l) else 0) := by
  rcases lt_trichotomy l p with hlp | rfl | hlp
  · rcases eq_or_ne (d l) 0 with hl | hl
    · simp [hl, hlp.ne]
    · have hU : U l p ^ 2 ≤ 1 / 4 := by
        have := sq_le_sq' (by linarith [abs_nonneg (U l p)]) (h.upper l p hlp)
        rw [sq_abs] at this
        linarith
      simp only [hlp.ne, hlp, hl, ne_eq, not_false_eq_true, and_self, ite_true, ite_false, zero_add]
      calc d l * U l p ^ 2 ≤ ((4 / 3) ^ ((p : ℕ) - l) * d p) * (1 / 4) :=
            mul_le_mul (le_pow_mul h hlp.le) hU (sq_nonneg _)
              (mul_nonneg (by positivity) (h.nonneg p))
        _ = 1 / 4 * d p * (4 / 3 : ℝ) ^ ((p : ℕ) - l) := by ring
  · simp [h.diag l]
  · simp [h.lower l p hlp, hlp.ne', hlp.not_gt]

/-- `R_pp ≤ (4/3)^r d_p`, where `r` is the number of nonzero entries of `d`. -/
private lemma choleskyForm_diag_le (h : IsSiegelReduced U d) (p : Fin g) :
    choleskyForm U d p p ≤ (4 / 3) ^ #{l | d l ≠ 0} * d p := by
  rw [choleskyForm_diag]
  calc ∑ l, d l * U l p ^ 2
      ≤ ∑ l, ((if l = p then d p else 0) +
          (if l < p ∧ d l ≠ 0 then 1 / 4 * d p * (4 / 3 : ℝ) ^ ((p : ℕ) - l) else 0)) :=
        sum_le_sum fun l _ ↦ diag_term_le h p l
    _ = d p + 1 / 4 * d p * ∑ l with l < p ∧ d l ≠ 0, (4 / 3 : ℝ) ^ ((p : ℕ) - l) := by
        rw [sum_add_distrib, ← sum_filter (fun l ↦ l < p ∧ d l ≠ 0), ← mul_sum]
        simp
    _ ≤ d p + 1 / 4 * d p * (4 * ((4 / 3) ^ #{l | d l ≠ 0} - 1)) := by
        have hd := h.nonneg p
        gcongr
        exact sum_pow_sub_le h p
    _ = (4 / 3) ^ #{l | d l ≠ 0} * d p := by ring

end Diagonal

/-! ### Back-substitution -/

section BackSubstitution

variable {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}

/-- `xᵀ R x = ∑_p d_p y_p²` with `y = U x`. -/
private lemma choleskyForm_quad (U : Matrix (Fin g) (Fin g) ℝ) (d x : Fin g → ℝ) :
    x ⬝ᵥ choleskyForm U d *ᵥ x = ∑ p, d p * (U *ᵥ x) p ^ 2 := by
  rw [choleskyForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun p _ ↦ by ring

private lemma choleskyForm_quad_nonneg (h : IsSiegelReduced U d) (x : Fin g → ℝ) :
    0 ≤ x ⬝ᵥ choleskyForm U d *ᵥ x := by
  rw [choleskyForm_quad]
  exact sum_nonneg fun p _ ↦ mul_nonneg (h.nonneg p) (sq_nonneg _)

/-- Split off the first term of a tail sum. -/
private lemma tail_split (f : Fin g → ℝ) {n : ℕ} (hn : n < g) :
    ∑ q with n ≤ Fin.val q, f q = f ⟨n, hn⟩ + ∑ q with n + 1 ≤ Fin.val q, f q := by
  have hset : ({q : Fin g | n ≤ (q : ℕ)} : Finset (Fin g)) =
      insert ⟨n, hn⟩ ({q : Fin g | n + 1 ≤ (q : ℕ)} : Finset (Fin g)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, sum_insert (by simp)]

/-- One step of back-substitution: `|x_n| ≤ |y_n| + (1/2) ∑_{q > n} |x_q|` with `y = U x`. -/
private lemma abs_le_step (h : IsSiegelReduced U d) (x : Fin g → ℝ) {n : ℕ} (hn : n < g) :
    |x ⟨n, hn⟩| ≤ |(U *ᵥ x) ⟨n, hn⟩| + 1 / 2 * ∑ q with n + 1 ≤ Fin.val q, |x q| := by
  have hy : (U *ᵥ x) ⟨n, hn⟩ =
      x ⟨n, hn⟩ + ∑ q with n + 1 ≤ Fin.val q, U ⟨n, hn⟩ q * x q := by
    have hzero : ∀ q ∈ (univ : Finset (Fin g)), U ⟨n, hn⟩ q * x q ≠ 0 → n ≤ (q : ℕ) := by
      intro q _ hq
      by_contra hlt
      exact hq (by rw [h.lower ⟨n, hn⟩ q (Fin.lt_def.mpr (not_le.mp hlt)), zero_mul])
    rw [mulVec, dotProduct, ← sum_filter_of_ne hzero, tail_split _ hn, h.diag, one_mul]
  have htail : |∑ q with n + 1 ≤ Fin.val q, U ⟨n, hn⟩ q * x q| ≤
      1 / 2 * ∑ q with n + 1 ≤ Fin.val q, |x q| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦ ?_)
    rw [abs_mul]
    have hnq : n + 1 ≤ (q : ℕ) := (Finset.mem_filter.mp hq).2
    exact mul_le_mul_of_nonneg_right (h.upper ⟨n, hn⟩ q (Fin.lt_def.mpr hnq)) (abs_nonneg _)
  have hx : x ⟨n, hn⟩ = (U *ᵥ x) ⟨n, hn⟩ -
      ∑ q with n + 1 ≤ Fin.val q, U ⟨n, hn⟩ q * x q := by rw [hy]; ring
  calc |x ⟨n, hn⟩| ≤ |(U *ᵥ x) ⟨n, hn⟩| +
        |∑ q with n + 1 ≤ Fin.val q, U ⟨n, hn⟩ q * x q| := by
        conv_lhs => rw [hx]
        exact abs_sub _ _
    _ ≤ _ := by gcongr

/-- Back-substitution, by downward induction on `n`:
`∑_{q ≥ n} |x_q| ≤ ∑_{q ≥ n} (3/2)^(q-n) |y_q|` with `y = U x`. -/
private lemma tail_le (h : IsSiegelReduced U d) (x : Fin g → ℝ) (n : ℕ) (hn : n ≤ g) :
    ∑ q with n ≤ Fin.val q, |x q| ≤
      ∑ q with n ≤ Fin.val q, (3 / 2 : ℝ) ^ ((q : ℕ) - n) * |(U *ᵥ x) q| := by
  induction hn using Nat.decreasingInduction with
  | self =>
    have hempty : ({q : Fin g | g ≤ (q : ℕ)} : Finset (Fin g)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun q _ ↦ not_le.mpr q.isLt
    simp [hempty]
  | of_succ n hn ih =>
    have hshift : ∑ q with n + 1 ≤ Fin.val q,
          (3 / 2 : ℝ) ^ ((q : ℕ) - n) * |(U *ᵥ x) q| =
        3 / 2 * ∑ q with n + 1 ≤ Fin.val q,
          (3 / 2 : ℝ) ^ ((q : ℕ) - (n + 1)) * |(U *ᵥ x) q| := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq ↦ ?_
      have hnq : n + 1 ≤ (q : ℕ) := (Finset.mem_filter.mp hq).2
      rw [show (q : ℕ) - n = (q - (n + 1)) + 1 by omega, pow_succ]
      ring
    rw [tail_split _ hn, tail_split _ hn, hshift]
    have hstep := abs_le_step h x hn
    simp only [Nat.sub_self, pow_zero, one_mul]
    linarith

/-- For `d_p ≠ 0`: `d_p x_p² ≤ r 3^r xᵀ R x`, by back-substitution and Cauchy–Schwarz. -/
private lemma mul_sq_le (h : IsSiegelReduced U d) (x : Fin g → ℝ) {p : Fin g} (hp : d p ≠ 0) :
    d p * x p ^ 2 ≤
      #{l | d l ≠ 0} * 3 ^ #{l | d l ≠ 0} * (x ⬝ᵥ choleskyForm U d *ᵥ x) := by
  set r := #{l | d l ≠ 0}
  set y := U *ᵥ x with hy
  set S : Finset (Fin g) := {q | (p : ℕ) ≤ (q : ℕ)}
  have hdp := h.nonneg p
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩
  have hmem : ∀ q ∈ S, p ≤ q := fun q hq ↦ (Finset.mem_filter.mp hq).2
  -- The tail `{q ≥ p}` lies in the support of `d`, so it has at most `r` elements.
  have hcard : (#S : ℝ) ≤ r := by
    exact_mod_cast Finset.card_le_card fun q hq ↦ by simpa using ne_zero_of_le h (hmem q hq) hp
  have hxp : |x p| ≤ ∑ q ∈ S, (3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q| :=
    (single_le_sum (f := fun q ↦ |x q|) (fun q _ ↦ abs_nonneg _) hpS).trans
      (tail_le h x p p.isLt.le)
  -- Each term: `(9/4)^(q-p) d_p ≤ 3^(q-p) d_q ≤ 3^r d_q`.
  have hterm : ∀ q ∈ S, d p * ((3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2 ≤
      3 ^ r * (d q * y q ^ 2) := by
    intro q hq
    have hdq := h.nonneg q
    have hlt := sub_lt_card h (hmem q hq) hp
    calc d p * ((3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2
        ≤ ((4 / 3) ^ ((q : ℕ) - p) * d q) * ((3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2 := by
          gcongr
          exact le_pow_mul h (hmem q hq)
      _ = (4 / 3 * (3 / 2) ^ 2) ^ ((q : ℕ) - p) * (d q * y q ^ 2) := by
          rw [mul_pow _ |y q|, sq_abs, mul_pow (4 / 3 : ℝ), pow_right_comm]
          ring
      _ = 3 ^ ((q : ℕ) - p) * (d q * y q ^ 2) := by norm_num
      _ ≤ 3 ^ r * (d q * y q ^ 2) := by
          gcongr
          norm_num
  calc d p * x p ^ 2 = d p * |x p| ^ 2 := by rw [sq_abs]
    _ ≤ d p * (∑ q ∈ S, (3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2 := by gcongr
    _ ≤ d p * (#S * ∑ q ∈ S, ((3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2) := by
        gcongr
        exact sq_sum_le_card_mul_sum_sq
    _ = #S * ∑ q ∈ S, d p * ((3 / 2 : ℝ) ^ ((q : ℕ) - p) * |y q|) ^ 2 := by
        rw [← mul_sum]; ring
    _ ≤ r * ∑ q ∈ S, 3 ^ r * (d q * y q ^ 2) :=
        mul_le_mul hcard (sum_le_sum hterm) (sum_nonneg fun q _ ↦ by positivity) (by positivity)
    _ ≤ r * ∑ q, 3 ^ r * (d q * y q ^ 2) := by
        gcongr
        · intro q _ _
          have := h.nonneg q
          positivity
        · exact subset_univ S
    _ = r * 3 ^ r * (x ⬝ᵥ choleskyForm U d *ᵥ x) := by
        rw [choleskyForm_quad, ← mul_sum, hy]; ring

end BackSubstitution

/-! ### The main results -/

/-- The number of nonzero `d_p` is the rank of `R`. -/
theorem rank_choleskyForm {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}
    (h : IsSiegelReduced U d) : (choleskyForm U d).rank = #{p | d p ≠ 0} := by
  -- `U` is unitriangular, hence invertible.
  have hdet : U.det = 1 := by
    rw [det_of_isUpperTriangular fun p q hpq ↦ h.lower p q hpq]
    simp [h.diag]
  rw [choleskyForm, rank_mul_eq_left_of_isUnit_det _ _ (by simp [hdet]),
    rank_mul_eq_right_of_isUnit_det _ _ (by simp [hdet]), rank_diagonal, Fintype.card_subtype]

/-- **Siegel–Cholesky bound, rank form.** `r² 4^r xᵀ R x ≥ ∑ R_{pp} x_p²` with `r = rank R`. -/
theorem diag_le_rank_mul_choleskyForm {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}
    (h : IsSiegelReduced U d) (x : Fin g → ℝ) :
    ∑ p, choleskyForm U d p p * x p ^ 2 ≤
      ((choleskyForm U d).rank : ℝ) ^ 2 * 4 ^ (choleskyForm U d).rank *
        (x ⬝ᵥ choleskyForm U d *ᵥ x) := by
  rw [rank_choleskyForm h]
  set r := #{p | d p ≠ 0} with hr
  set Q := x ⬝ᵥ choleskyForm U d *ᵥ x
  calc ∑ p, choleskyForm U d p p * x p ^ 2
      ≤ ∑ p, (4 / 3) ^ r * (d p * x p ^ 2) := by
        refine sum_le_sum fun p _ ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (choleskyForm_diag_le h p) (sq_nonneg _)
    _ = (4 / 3) ^ r * ∑ p with d p ≠ 0, d p * x p ^ 2 := by
        rw [← mul_sum, sum_filter_of_ne fun p _ hp ↦ left_ne_zero_of_mul hp]
    _ ≤ (4 / 3) ^ r * ∑ p with d p ≠ 0, (r * 3 ^ r * Q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp ↦ ?_) (by positivity)
        exact mul_sq_le h x (Finset.mem_filter.mp hp).2
    _ = r ^ 2 * (4 / 3 * 3) ^ r * Q := by
        rw [sum_const, nsmul_eq_mul, ← hr, mul_pow (4 / 3 : ℝ)]; ring
    _ = r ^ 2 * 4 ^ r * Q := by norm_num

/-- `r² 4^r ≤ 4^(2g²)` for `r ≤ g`. -/
private lemma sq_mul_four_pow_le {r : ℕ} (hr : r ≤ g) :
    (r : ℝ) ^ 2 * 4 ^ r ≤ 4 ^ (2 * g ^ 2) := by
  have hsq : (r : ℝ) ^ 2 ≤ 4 ^ r := by
    have hlt : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (r : ℝ) ^ 2 ≤ (2 ^ r) ^ 2 := by gcongr
      _ = (2 ^ 2) ^ r := by rw [pow_right_comm]
      _ = 4 ^ r := by norm_num
  calc (r : ℝ) ^ 2 * 4 ^ r ≤ 4 ^ r * 4 ^ r := by gcongr
    _ = 4 ^ (r + r) := (pow_add _ _ _).symm
    _ ≤ 4 ^ (2 * g ^ 2) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hg : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
        omega

/-- **Siegel–Cholesky bound, uniform form.** `xᵀ R x ≥ 4^{-2g²} ∑ R_{pp} x_p²`. -/
theorem inv_four_pow_mul_diag_le_choleskyForm {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}
    (h : IsSiegelReduced U d) (x : Fin g → ℝ) :
    ((4 : ℝ) ^ (2 * g ^ 2))⁻¹ * ∑ p, choleskyForm U d p p * x p ^ 2 ≤
      x ⬝ᵥ choleskyForm U d *ᵥ x := by
  rw [inv_mul_le_iff₀ (by positivity)]
  have hrank : (choleskyForm U d).rank ≤ g := by simpa using (choleskyForm U d).rank_le_width
  exact (diag_le_rank_mul_choleskyForm h x).trans
    (mul_le_mul_of_nonneg_right (sq_mul_four_pow_le hrank) (choleskyForm_quad_nonneg h x))

/-- **Decay exponent.** If `T` is positive semidefinite with all `T_{jj} ≥ c`, then
`tr(T R) ≥ c 4^{-2g²} tr R`. It is used with `c = 1/192`. -/
theorem trace_mul_choleskyForm_ge {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}
    (h : IsSiegelReduced U d) {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosSemidef) {c : ℝ}
    (hdiag : ∀ j, c ≤ T j j) :
    c * ((4 : ℝ) ^ (2 * g ^ 2))⁻¹ * (choleskyForm U d).trace ≤ (T * choleskyForm U d).trace := by
  set R := choleskyForm U d
  set c₀ := ((4 : ℝ) ^ (2 * g ^ 2))⁻¹
  -- Write `T = ∑ᵢ vᵢ vᵢᵀ`; then `tr(T R) = ∑ᵢ vᵢᵀ R vᵢ` and `T_pp = ∑ᵢ (vᵢ)_p²`.
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hT
  have htrace : (T * R).trace = ∑ i, v i ⬝ᵥ R *ᵥ v i := by
    rw [hv, Matrix.sum_mul, trace_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [vecMulVec_mul, trace_vecMulVec, star_trivial, dotProduct_comm, dotProduct_mulVec]
  have hTdiag : ∀ p, T p p = ∑ i, v i p ^ 2 := fun p ↦ by
    rw [hv, Matrix.sum_apply]
    exact sum_congr rfl fun i _ ↦ by simp [vecMulVec_apply, sq]
  calc c * c₀ * R.trace = c₀ * ∑ p, R p p * c := by
        rw [Matrix.trace, ← sum_mul]; simp only [diag_apply]; ring
    _ ≤ c₀ * ∑ p, R p p * T p p := by
        gcongr with p
        · exact choleskyForm_diag_nonneg h p
        · exact hdiag p
    _ = ∑ i, c₀ * ∑ p, R p p * v i p ^ 2 := by
        simp only [hTdiag, mul_sum]
        exact sum_comm
    _ ≤ ∑ i, v i ⬝ᵥ R *ᵥ v i :=
        sum_le_sum fun i _ ↦ inv_four_pow_mul_diag_le_choleskyForm h (v i)
    _ = (T * R).trace := htrace.symm

end EffectiveUniformMM
