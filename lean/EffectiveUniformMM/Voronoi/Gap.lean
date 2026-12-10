/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `3/4`-Voronoi gap on the quarter lattice

For a positive-semidefinite `R` and `c ∈ ℝ^g` put `Q(k) = (k - c)ᵀ R (k - c)`. A minimiser `k` of
`Q` on `(1/4)ℤ^g` satisfies `Q(k) ≤ (g/64) tr R` and `Q(k+ℓ) - Q(k) ≥ (3/4) ℓᵀ R ℓ` for all
`ℓ ∈ ℤ^g`. For integral `R` and rational `c` a minimiser exists, also when `R` is singular.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g : ℕ}

/-- The shifted quadratic form `Q(x) = (x - c)ᵀ R (x - c)`. -/
def shiftedForm (R : Matrix (Fin g) (Fin g) ℝ) (c x : Fin g → ℝ) : ℝ :=
  (x - c) ⬝ᵥ R *ᵥ (x - c)

/-- The point `m/4` of the quarter lattice `(1/4)ℤ^g`. -/
noncomputable def quarterPoint (m : Fin g → ℤ) : Fin g → ℝ := fun i => (m i : ℝ) / 4

/-- `m/4` minimises `Q` on the quarter lattice. -/
def IsVoronoiMin (R : Matrix (Fin g) (Fin g) ℝ) (c : Fin g → ℝ) (m : Fin g → ℤ) : Prop :=
  ∀ m' : Fin g → ℤ, shiftedForm R c (quarterPoint m) ≤ shiftedForm R c (quarterPoint m')

/-- The `2 × 2` minor inequality of a semidefinite form, in arithmetic-mean form. -/
private lemma two_mul_entry_le {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.PosSemidef)
    (x : Fin g → ℝ) (i j : Fin g) :
    2 * (x i * R i j * x j) ≤ R i i * x i ^ 2 + R j j * x j ^ 2 := by
  -- evaluate the form at `x i • e i - x j • e j`
  have hpos := hR.dotProduct_mulVec_nonneg (Pi.single i (x i) - Pi.single j (x j))
  have hsymm : R j i = R i j := by simpa using hR.isHermitian.apply i j
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct,
    mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    hsymm] at hpos
  linarith

/-- A semidefinite form is at most `g` times its diagonal part. -/
private lemma form_le_card_mul_diag {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.PosSemidef)
    (x : Fin g → ℝ) : x ⬝ᵥ R *ᵥ x ≤ (g : ℝ) * ∑ i, R i i * x i ^ 2 := by
  have hsum : ∑ j, ∑ i, 2 * (x i * R i j * x j) ≤
      ∑ j, ∑ i, (R i i * x i ^ 2 + R j j * x j ^ 2) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => two_mul_entry_le hR x i j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  simp only [← Finset.mul_sum, ← dot_mulVec_eq_sum_sum] at hsum
  linarith

/-- **Voronoi upper bound.** `Q(k) ≤ (g/64) tr R` at a minimiser. -/
theorem shiftedForm_min_le_trace {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.PosSemidef)
    {c : Fin g → ℝ} {m : Fin g → ℤ} (hm : IsVoronoiMin R c m) :
    shiftedForm R c (quarterPoint m) ≤ (g : ℝ) / 64 * R.trace := by
  -- compare with the coordinatewise rounding of `4 c`
  refine (hm fun i => round (4 * c i)).trans ?_
  set d : Fin g → ℝ := quarterPoint (fun i => round (4 * c i)) - c with hd
  have hsq (i : Fin g) : d i ^ 2 ≤ 1 / 64 := by
    have hround := abs_le.mp (abs_sub_round (4 * c i))
    have hdi : d i = (round (4 * c i) : ℝ) / 4 - c i := rfl
    rw [hdi]
    nlinarith [hround.1, hround.2]
  calc d ⬝ᵥ R *ᵥ d ≤ (g : ℝ) * ∑ i, R i i * d i ^ 2 := form_le_card_mul_diag hR d
    _ ≤ (g : ℝ) * ∑ i, R i i * (1 / 64) := by
        gcongr with i
        · exact hR.diag_nonneg
        · exact hsq i
    _ = (g : ℝ) / 64 * R.trace := by
        rw [← Finset.sum_mul, trace]
        simp only [diag_apply]
        ring

/-- Expansion of `Q` along a line, for symmetric `R`. -/
private lemma shiftedForm_add_smul {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.IsSymm)
    (c k v : Fin g → ℝ) (t : ℝ) :
    shiftedForm R c (k + t • v) =
      shiftedForm R c k + t * (2 * ((k - c) ⬝ᵥ R *ᵥ v)) + t ^ 2 * (v ⬝ᵥ R *ᵥ v) := by
  have hcross : v ⬝ᵥ R *ᵥ (k - c) = (k - c) ⬝ᵥ R *ᵥ v := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hR.eq]
  have hshift : k + t • v - c = (k - c) + t • v := by abel
  simp only [shiftedForm, hshift, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
  ring

/-- At a minimiser the linear term is small: `|2 (k - c)ᵀ R ℓ| ≤ (1/4) ℓᵀ R ℓ`. -/
theorem abs_linear_le_quarter {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.IsSymm)
    {c : Fin g → ℝ} {m : Fin g → ℤ} (hm : IsVoronoiMin R c m) (l : Fin g → ℤ) :
    |2 * ((quarterPoint m - c) ⬝ᵥ R *ᵥ fun i => (l i : ℝ))| ≤
      1 / 4 * ((fun i => (l i : ℝ)) ⬝ᵥ R *ᵥ fun i => (l i : ℝ)) := by
  -- minimality at the two neighbours `m + l` and `m - l`
  have hadd : quarterPoint (m + l) = quarterPoint m + (1 / 4 : ℝ) • fun i => (l i : ℝ) := by
    ext i
    simp only [quarterPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
    ring
  have hsub : quarterPoint (m - l) = quarterPoint m + (-1 / 4 : ℝ) • fun i => (l i : ℝ) := by
    ext i
    simp only [quarterPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
    ring
  have hplus := hm (m + l)
  have hminus := hm (m - l)
  rw [hadd, shiftedForm_add_smul hR] at hplus
  rw [hsub, shiftedForm_add_smul hR] at hminus
  rw [abs_le]
  constructor <;> linarith

/-- **Global `3/4`-Voronoi gap.** `Q(k+ℓ) - Q(k) ≥ (3/4) ℓᵀ R ℓ` for every `ℓ ∈ ℤ^g`. -/
theorem voronoi_gap {R : Matrix (Fin g) (Fin g) ℝ} (hR : R.IsSymm)
    {c : Fin g → ℝ} {m : Fin g → ℤ} (hm : IsVoronoiMin R c m) (l : Fin g → ℤ) :
    3 / 4 * ((fun i => (l i : ℝ)) ⬝ᵥ R *ᵥ fun i => (l i : ℝ)) ≤
      shiftedForm R c (quarterPoint m + fun i => (l i : ℝ)) -
        shiftedForm R c (quarterPoint m) := by
  have hexp := shiftedForm_add_smul hR c (quarterPoint m) (fun i => (l i : ℝ)) 1
  have hlin := (abs_le.mp (abs_linear_le_quarter hR hm l)).1
  rw [one_smul] at hexp
  linarith

/-- Finitely many rational numbers have a common positive denominator. -/
private lemma exists_common_denominator (c : Fin g → ℚ) :
    ∃ (N : ℤ) (a : Fin g → ℤ), 0 < N ∧ ∀ i, (N : ℝ) * (c i : ℝ) = a i := by
  refine ⟨∏ i, ((c i).den : ℤ), fun i => (∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)) * (c i).num,
    Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hden : ((c i).den : ℚ) * c i = (c i).num := Rat.den_mul_eq_num (c i)
  have hden' : ((c i).den : ℝ) * (c i : ℝ) = (c i).num := by exact_mod_cast hden
  push_cast
  rw [mul_assoc, hden']

/-- **A minimiser exists** for integral positive-semidefinite `R` and rational `c`, also when `R` is
singular. -/
theorem exists_isVoronoiMin (R : Matrix (Fin g) (Fin g) ℤ)
    (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) (c : Fin g → ℚ) :
    ∃ m : Fin g → ℤ, IsVoronoiMin (R.map ((↑) : ℤ → ℝ)) (fun i => (c i : ℝ)) m := by
  obtain ⟨N, a, hN, ha⟩ := exists_common_denominator c
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- `z m = 4N (m/4 - c)` is an integral vector, and `q m = (4N)² Q(m/4)` is an integer
  let z : (Fin g → ℤ) → Fin g → ℤ := fun m i => N * m i - 4 * a i
  let q : (Fin g → ℤ) → ℤ := fun m => z m ⬝ᵥ R *ᵥ z m
  have hcast (m : Fin g → ℤ) : (q m : ℝ) =
      (fun i => (z m i : ℝ)) ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ fun i => (z m i : ℝ) := by
    simp [q, dotProduct, mulVec]
  have hform (m : Fin g → ℤ) : shiftedForm (R.map ((↑) : ℤ → ℝ)) (fun i => (c i : ℝ))
      (quarterPoint m) = (1 / (4 * N) : ℝ) ^ 2 * q m := by
    have hz : quarterPoint m - (fun i => (c i : ℝ)) =
        (1 / (4 * N) : ℝ) • fun i => (z m i : ℝ) := by
      ext i
      simp only [quarterPoint, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, ← ha]
      field_simp
    rw [shiftedForm, hz, mulVec_smul, smul_dotProduct, dotProduct_smul, hcast]
    simp only [smul_eq_mul]
    ring
  have hnonneg (m : Fin g → ℤ) : 0 ≤ q m := by
    have hpos := hR.dotProduct_mulVec_nonneg fun i => (z m i : ℝ)
    rw [star_trivial, ← hcast] at hpos
    exact_mod_cast hpos
  -- the natural number `q m` has a least value
  let f : (Fin g → ℤ) → ℕ := fun m => (q m).toNat
  refine ⟨Function.argmin f, fun m' => ?_⟩
  have hmin : f (Function.argmin f) ≤ f m' := Function.argmin_le f m'
  have hq : q (Function.argmin f) ≤ q m' := by
    have h1 := Int.toNat_of_nonneg (hnonneg (Function.argmin f))
    have h2 := Int.toNat_of_nonneg (hnonneg m')
    simp only [f] at hmin h1 ⊢
    omega
  rw [hform, hform]
  gcongr

end EffectiveUniformMM
