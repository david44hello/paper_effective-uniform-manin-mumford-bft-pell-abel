/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Datum.Basis
public import Mathlib.Algebra.Lie.Killing

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The grading and the Killing form

The grading vector `w` acts with weights `0, 1, 2` on `𝔤₀, 𝔤₁, 𝔤₂`. The Killing form satisfies
`B(x, w) = 2m(g+2) λ` for `x` with `w`-coefficient `λ`, and `B(X, Y) = (2g+2+m) tr(XY)` on
`𝔰𝔭_{2g}`. So the Killing complement of `w` in `𝔤₀` is `𝔰𝔭_{2g}`, which centralises `𝔤₂`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ} {R : Type*} [CommRing R]

/-! ### Entries of `𝔰𝔭_{2g}` -/

/-- The block relations of `X ∈ 𝔰𝔭_{2g}`: `X = (A, B; C, -Aᵀ)` with `B`, `C` symmetric. -/
private theorem sp_entries (X : LieAlgebra.Symplectic.sp (Fin g) R) (p q : Fin g) :
    X.1 (Sum.inr p) (Sum.inr q) = -X.1 (Sum.inl q) (Sum.inl p) ∧
      X.1 (Sum.inl p) (Sum.inr q) = X.1 (Sum.inl q) (Sum.inr p) ∧
      X.1 (Sum.inr p) (Sum.inl q) = X.1 (Sum.inr q) (Sum.inl p) := by
  have hX : X.1ᵀ * Matrix.J (Fin g) R = Matrix.J (Fin g) R * -X.1 := by
    have h := X.2
    simpa [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using h
  have key (i j : SympIndex g) := congrFun (congrFun hX i) j
  refine ⟨?_, ?_, ?_⟩
  · have h := key (Sum.inl p) (Sum.inr q)
    rw [eq_comm]
    simpa [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply] using h
  · have h := key (Sum.inr q) (Sum.inr p)
    simpa [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply] using h
  · have h := key (Sum.inl q) (Sum.inl p)
    simpa [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply] using h

/-- The entry `(i, j)` as a linear functional on `𝔰𝔭_{2g}`. -/
private def spEntry (i j : SympIndex g) : LieAlgebra.Symplectic.sp (Fin g) R →ₗ[R] R where
  toFun X := X.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Trace

variable (b : Module.Basis (SpBasisIndex g) R (LieAlgebra.Symplectic.sp (Fin g) R))
  (hb : ∀ i, b i = spBasisVec R i)

include hb

/-- The coordinate of `X` at `H_{pq}` is the entry `(p, q)`. -/
private theorem repr_H (X : LieAlgebra.Symplectic.sp (Fin g) R) (x : Fin g × Fin g) :
    b.repr X (Sum.inl x) = X.1 (Sum.inl x.1) (Sum.inl x.2) := by
  suffices h : b.coord (Sum.inl x) = spEntry (Sum.inl x.1) (Sum.inl x.2) from
    LinearMap.congr_fun h X
  refine b.ext fun j => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, hb]
  rcases j with y | y | y
  · change _ = matH R y.1 y.2 _ _
    simp [matH, single_apply, Finsupp.single_apply, Prod.ext_iff]
  · change _ = matU R y.1.1 y.1.2 _ _
    unfold matU
    split_ifs <;> simp
  · change _ = matL R y.1.1 y.1.2 _ _
    unfold matL
    split_ifs <;> simp

/-- The coordinate of `X` at `U_{pq}` is the entry `(p, g+q)`. -/
private theorem repr_U (X : LieAlgebra.Symplectic.sp (Fin g) R)
    (x : {x : Fin g × Fin g // x.1 ≤ x.2}) :
    b.repr X (Sum.inr (Sum.inl x)) = X.1 (Sum.inl x.1.1) (Sum.inr x.1.2) := by
  suffices h : b.coord (Sum.inr (Sum.inl x)) = spEntry (Sum.inl x.1.1) (Sum.inr x.1.2) from
    LinearMap.congr_fun h X
  refine b.ext fun j => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, hb]
  rcases j with y | y | y
  · change _ = matH R y.1 y.2 _ _
    simp [matH]
  · change _ = matU R y.1.1 y.1.2 _ _
    obtain ⟨⟨p, q⟩, hpq⟩ := x
    obtain ⟨⟨p', q'⟩, hpq'⟩ := y
    simp only at hpq hpq'
    by_cases h : p' = q'
    · subst h
      simp [matU, single_apply, Finsupp.single_apply]
    · have h' : ¬(q' = p ∧ p' = q) := by omega
      simp [matU, h, h', single_apply, Finsupp.single_apply]
  · change _ = matL R y.1.1 y.1.2 _ _
    unfold matL
    split_ifs <;> simp

/-- The coordinate of `X` at `L_{pq}` is the entry `(g+p, q)`. -/
private theorem repr_L (X : LieAlgebra.Symplectic.sp (Fin g) R)
    (x : {x : Fin g × Fin g // x.1 ≤ x.2}) :
    b.repr X (Sum.inr (Sum.inr x)) = X.1 (Sum.inr x.1.1) (Sum.inl x.1.2) := by
  suffices h : b.coord (Sum.inr (Sum.inr x)) = spEntry (Sum.inr x.1.1) (Sum.inl x.1.2) from
    LinearMap.congr_fun h X
  refine b.ext fun j => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, hb]
  rcases j with y | y | y
  · change _ = matH R y.1 y.2 _ _
    simp [matH]
  · change _ = matU R y.1.1 y.1.2 _ _
    unfold matU
    split_ifs <;> simp
  · change _ = matL R y.1.1 y.1.2 _ _
    obtain ⟨⟨p, q⟩, hpq⟩ := x
    obtain ⟨⟨p', q'⟩, hpq'⟩ := y
    simp only at hpq hpq'
    by_cases h : p' = q'
    · subst h
      simp [matL, single_apply, Finsupp.single_apply]
    · have h' : ¬(q' = p ∧ p' = q) := by omega
      simp [matL, h, h', single_apply, Finsupp.single_apply]

end Trace

/-- A sum over `p ≤ q` of a symmetrised function is a full sum: no division by `2`. -/
private theorem sum_le_eq_sum (G F : Fin g → Fin g → R) (hdiag : ∀ p, G p p = F p p)
    (hlt : ∀ p q, p < q → G p q = F p q + F q p) :
    ∑ x : {x : Fin g × Fin g // x.1 ≤ x.2}, G x.1.1 x.1.2 = ∑ p, ∑ q, F p q := by
  have h1 : ∑ x : {x : Fin g × Fin g // x.1 ≤ x.2}, G x.1.1 x.1.2 =
      ∑ p, ∑ q, if p ≤ q then G p q else 0 := by
    rw [← Fintype.sum_prod_type' (fun p q : Fin g => if p ≤ q then G p q else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun x : Fin g × Fin g => G x.1 x.2).symm
  have h2 (p q : Fin g) : (if p ≤ q then G p q else 0) =
      (if p ≤ q then F p q else 0) + if p < q then F q p else 0 := by
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.le, hlt p q h]
    · subst h
      simp [hdiag]
    · simp [h.not_ge, h.not_gt]
  have h3 (p q : Fin g) : F p q = (if p ≤ q then F p q else 0) + if q < p then F p q else 0 := by
    rcases le_or_gt p q with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_ge]
  rw [h1]
  simp_rw [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q : Fin g => if p < q then F q p else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => (h3 p q).symm

/-- Entries of `[X, [Y, E_{kl}]]`. -/
private theorem adad_single (X Y : Matrix (SympIndex g) (SympIndex g) R) (k l i j : SympIndex g) :
    ⁅X, ⁅Y, (single k l 1 : Matrix (SympIndex g) (SympIndex g) R)⁆⁆ i j =
      (if l = j then (X * Y) i k else 0) - X i k * Y l j - Y i k * X l j +
        if i = k then (Y * X) l j else 0 := by
  have hl (M : Matrix (SympIndex g) (SympIndex g) R) :
      (M * single k l 1 : Matrix (SympIndex g) (SympIndex g) R) i j =
        if l = j then M i k else 0 := by
    simp [Matrix.mul_apply, single_apply, ite_and]
  have hr (M : Matrix (SympIndex g) (SympIndex g) R) :
      (single k l 1 * M : Matrix (SympIndex g) (SympIndex g) R) i j =
        if i = k then M l j else 0 := by
    simp [Matrix.mul_apply, single_apply, ite_and, eq_comm]
  have hm (M N : Matrix (SympIndex g) (SympIndex g) R) :
      (M * single k l 1 * N : Matrix (SympIndex g) (SympIndex g) R) i j = M i k * N l j := by
    simp [Matrix.mul_apply, single_apply, ite_and]
  have e : ⁅X, ⁅Y, (single k l 1 : Matrix (SympIndex g) (SympIndex g) R)⁆⁆ =
      X * Y * single k l 1 - X * single k l 1 * Y - Y * single k l 1 * X +
        single k l 1 * (Y * X) := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [e, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, hl, hr, hm, hm]

private theorem adad_add (X Y M N : Matrix (SympIndex g) (SympIndex g) R) (i j : SympIndex g) :
    ⁅X, ⁅Y, M + N⁆⁆ i j = ⁅X, ⁅Y, M⁆⁆ i j + ⁅X, ⁅Y, N⁆⁆ i j := by
  have h : ⁅X, ⁅Y, M + N⁆⁆ = ⁅X, ⁅Y, M⁆⁆ + ⁅X, ⁅Y, N⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h, Matrix.add_apply]

private theorem adad_sub (X Y M N : Matrix (SympIndex g) (SympIndex g) R) (i j : SympIndex g) :
    ⁅X, ⁅Y, M - N⁆⁆ i j = ⁅X, ⁅Y, M⁆⁆ i j - ⁅X, ⁅Y, N⁆⁆ i j := by
  have h : ⁅X, ⁅Y, M - N⁆⁆ = ⁅X, ⁅Y, M⁆⁆ - ⁅X, ⁅Y, N⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h, Matrix.sub_apply]

/-- Diagonal entries: `(Y X)_{g+p,g+p} = (X Y)_{pp}` and `(Y X)_{pp} = (X Y)_{g+p,g+p}`. -/
private theorem mul_diag (X Y : LieAlgebra.Symplectic.sp (Fin g) R) (p : Fin g) :
    (Y.1 * X.1) (Sum.inr p) (Sum.inr p) = (X.1 * Y.1) (Sum.inl p) (Sum.inl p) ∧
      (Y.1 * X.1) (Sum.inl p) (Sum.inl p) = (X.1 * Y.1) (Sum.inr p) (Sum.inr p) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type]
  constructor <;> rw [add_comm] <;> congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [(sp_entries Y p k).1, (sp_entries X k p).1]
    ring
  · rw [(sp_entries Y p k).2.2, (sp_entries X k p).2.1]
    ring
  · rw [(sp_entries Y p k).2.1, (sp_entries X k p).2.2]
    ring
  · rw [(sp_entries X p k).1, (sp_entries Y k p).1]
    ring

section AdSquare

variable (X Y : LieAlgebra.Symplectic.sp (Fin g) R)

/-- The diagonal coefficient of `ad X ∘ ad Y` at `H_{pq}`. -/
private theorem coeff_H (p q : Fin g) :
    ⁅X.1, ⁅Y.1, matH R p q⁆⁆ (Sum.inl p) (Sum.inl q) =
      (X.1 * Y.1) (Sum.inl p) (Sum.inl p) + (X.1 * Y.1) (Sum.inr q) (Sum.inr q) -
        X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) -
        Y.1 (Sum.inl p) (Sum.inl p) * X.1 (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inr q) * Y.1 (Sum.inr p) (Sum.inl q) +
        Y.1 (Sum.inl p) (Sum.inr q) * X.1 (Sum.inr p) (Sum.inl q) := by
  rw [matH, adad_sub, adad_single, adad_single, (mul_diag X Y q).2]
  simp only [reduceCtorEq, reduceIte]
  ring

/-- The diagonal coefficient of `ad X ∘ ad Y` at `U_{pp}`. -/
private theorem coeff_U_diag (p : Fin g) :
    ⁅X.1, ⁅Y.1, matU R p p⁆⁆ (Sum.inl p) (Sum.inr p) =
      2 * (X.1 * Y.1) (Sum.inl p) (Sum.inl p) +
        2 * (X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl p) (Sum.inl p)) := by
  simp only [matU, reduceIte, adad_single]
  rw [(mul_diag X Y p).1, (sp_entries X p p).1, (sp_entries Y p p).1]
  ring

/-- The diagonal coefficient of `ad X ∘ ad Y` at `U_{pq}`, `p < q`. -/
private theorem coeff_U_lt (p q : Fin g) (h : p < q) :
    ⁅X.1, ⁅Y.1, matU R p q⁆⁆ (Sum.inl p) (Sum.inr q) =
      (X.1 * Y.1) (Sum.inl p) (Sum.inl p) + (X.1 * Y.1) (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) +
        Y.1 (Sum.inl p) (Sum.inl p) * X.1 (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p) +
        Y.1 (Sum.inl p) (Sum.inl q) * X.1 (Sum.inl q) (Sum.inl p) := by
  simp only [matU, h.ne, reduceIte, adad_add, adad_single, Sum.inl.injEq,
    Sum.inr.injEq]
  rw [(mul_diag X Y q).1, (sp_entries X q q).1, (sp_entries Y q q).1, (sp_entries X p q).1,
    (sp_entries Y p q).1]
  ring

/-- The diagonal coefficient of `ad X ∘ ad Y` at `L_{pp}`. -/
private theorem coeff_L_diag (p : Fin g) :
    ⁅X.1, ⁅Y.1, matL R p p⁆⁆ (Sum.inr p) (Sum.inl p) =
      2 * (X.1 * Y.1) (Sum.inr p) (Sum.inr p) +
        2 * (X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl p) (Sum.inl p)) := by
  simp only [matL, reduceIte, adad_single]
  rw [(mul_diag X Y p).2, (sp_entries X p p).1, (sp_entries Y p p).1]
  ring

/-- The diagonal coefficient of `ad X ∘ ad Y` at `L_{pq}`, `p < q`. -/
private theorem coeff_L_lt (p q : Fin g) (h : p < q) :
    ⁅X.1, ⁅Y.1, matL R p q⁆⁆ (Sum.inr p) (Sum.inl q) =
      (X.1 * Y.1) (Sum.inr p) (Sum.inr p) + (X.1 * Y.1) (Sum.inr q) (Sum.inr q) +
        X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) +
        Y.1 (Sum.inl p) (Sum.inl p) * X.1 (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p) +
        Y.1 (Sum.inl p) (Sum.inl q) * X.1 (Sum.inl q) (Sum.inl p) := by
  simp only [matL, h.ne, reduceIte, adad_add, adad_single, Sum.inl.injEq,
    Sum.inr.injEq]
  rw [(mul_diag X Y q).2, (sp_entries X p p).1, (sp_entries Y p p).1, (sp_entries X p q).1,
    (sp_entries Y p q).1]
  ring

end AdSquare

/-- The trace of `ad X ∘ ad Y` on `𝔰𝔭_{2g}` is `(2g+2) tr(XY)`. -/
private theorem sum_repr_sp
    (b : Module.Basis (SpBasisIndex g) R (LieAlgebra.Symplectic.sp (Fin g) R))
    (hb : ∀ i, b i = spBasisVec R i) (X Y : LieAlgebra.Symplectic.sp (Fin g) R) :
    ∑ i, b.repr ⁅X, ⁅Y, b i⁆⁆ i = (2 * g + 2) * Matrix.trace (X.1 * Y.1) := by
  have eH (x : Fin g × Fin g) : b.repr ⁅X, ⁅Y, b (Sum.inl x)⁆⁆ (Sum.inl x) =
      ⁅X.1, ⁅Y.1, matH R x.1 x.2⁆⁆ (Sum.inl x.1) (Sum.inl x.2) := by
    rw [repr_H b hb, hb]
    rfl
  have eU (x : {x : Fin g × Fin g // x.1 ≤ x.2}) :
      b.repr ⁅X, ⁅Y, b (Sum.inr (Sum.inl x))⁆⁆ (Sum.inr (Sum.inl x)) =
        ⁅X.1, ⁅Y.1, matU R x.1.1 x.1.2⁆⁆ (Sum.inl x.1.1) (Sum.inr x.1.2) := by
    rw [repr_U b hb, hb]
    rfl
  have eL (x : {x : Fin g × Fin g // x.1 ≤ x.2}) :
      b.repr ⁅X, ⁅Y, b (Sum.inr (Sum.inr x))⁆⁆ (Sum.inr (Sum.inr x)) =
        ⁅X.1, ⁅Y.1, matL R x.1.1 x.1.2⁆⁆ (Sum.inr x.1.1) (Sum.inl x.1.2) := by
    rw [repr_L b hb, hb]
    rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [eH, eU, eL]
  -- the half sums over `p ≤ q` as full sums
  rw [sum_le_eq_sum (fun p q => ⁅X.1, ⁅Y.1, matU R p q⁆⁆ (Sum.inl p) (Sum.inr q))
      (fun p q => (if p = q then (X.1 * Y.1) (Sum.inl p) (Sum.inl p) else 0) +
        (X.1 * Y.1) (Sum.inl p) (Sum.inl p) +
        X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p))
      (fun p => by rw [coeff_U_diag]; simp only [reduceIte]; ring)
      (fun p q h => by rw [coeff_U_lt X Y p q h]; simp only [h.ne, h.ne', reduceIte]; ring),
    sum_le_eq_sum (fun p q => ⁅X.1, ⁅Y.1, matL R p q⁆⁆ (Sum.inr p) (Sum.inl q))
      (fun p q => (if p = q then (X.1 * Y.1) (Sum.inr p) (Sum.inr p) else 0) +
        (X.1 * Y.1) (Sum.inr p) (Sum.inr p) +
        X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) +
        X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p))
      (fun p => by rw [coeff_L_diag]; simp only [reduceIte]; ring)
      (fun p q h => by rw [coeff_L_lt X Y p q h]; simp only [h.ne, h.ne', reduceIte]; ring),
    Fintype.sum_prod_type]
  -- the two halves of `tr(XY)`, in blocks
  have hT : ∑ p, ∑ q, Y.1 (Sum.inl p) (Sum.inl p) * X.1 (Sum.inl q) (Sum.inl q) =
      ∑ p, ∑ q, X.1 (Sum.inl p) (Sum.inl p) * Y.1 (Sum.inl q) (Sum.inl q) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h1 : ∑ p, (X.1 * Y.1) (Sum.inl p) (Sum.inl p) =
      ∑ p, ∑ q, X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p) +
        ∑ p, ∑ q, X.1 (Sum.inl p) (Sum.inr q) * Y.1 (Sum.inr p) (Sum.inl q) := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [(sp_entries Y q p).2.2]
  have h2 : ∑ p, (X.1 * Y.1) (Sum.inr p) (Sum.inr p) =
      ∑ p, ∑ q, Y.1 (Sum.inl p) (Sum.inr q) * X.1 (Sum.inr p) (Sum.inl q) +
        ∑ p, ∑ q, X.1 (Sum.inl p) (Sum.inl q) * Y.1 (Sum.inl q) (Sum.inl p) := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [(sp_entries Y q p).2.1, mul_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [(sp_entries X q p).1, (sp_entries Y p q).1, neg_mul_neg]
  have h3 : Matrix.trace (X.1 * Y.1) = ∑ p, (X.1 * Y.1) (Sum.inl p) (Sum.inl p) +
      ∑ p, (X.1 * Y.1) (Sum.inr p) (Sum.inr p) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  simp only [coeff_H, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, reduceIte] at hT h1 h2 ⊢
  rw [h3]
  linear_combination (-1 : R) * hT - h1 - h2

namespace JacobiLie

/-- The components, as a linear equivalence. -/
private def toProdEquiv : JacobiLie g m R ≃ₗ[R]
    LieAlgebra.Symplectic.sp (Fin g) R × R × (Fin m → SympIndex g → R) × (Fin m → R) where
  toFun := toProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toProdEquiv_apply (x : JacobiLie g m R) :
    toProdEquiv x = (x.sp, x.wt, x.vec, x.cen) := rfl

private theorem toProdEquiv_symm_apply
    (x : LieAlgebra.Symplectic.sp (Fin g) R × R × (Fin m → SympIndex g → R) × (Fin m → R)) :
    toProdEquiv.symm x = (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : JacobiLie g m R) := rfl

/-- The trace of an endomorphism of the Jacobi–Heisenberg Lie algebra, by diagonal blocks. -/
private theorem trace_eq (b : Module.Basis (SpBasisIndex g) R (LieAlgebra.Symplectic.sp (Fin g) R))
    (F : JacobiLie g m R →ₗ[R] JacobiLie g m R) :
    LinearMap.trace R (JacobiLie g m R) F =
      ∑ i, b.repr (F (ofSp (b i))).sp i + ((F w).wt +
        (∑ a, ∑ i, (F (ofVec (Pi.single a (Pi.single i 1)))).vec a i +
          ∑ a, (F (ofCen (Pi.single a 1))).cen a)) := by
  classical
  let Bv : Module.Basis (Σ _ : Fin m, SympIndex g) R (Fin m → SympIndex g → R) :=
    Pi.basis fun _ => Pi.basisFun R (SympIndex g)
  let B := (b.prod ((Module.Basis.singleton Unit R).prod
    (Bv.prod (Pi.basisFun R (Fin m))))).map (toProdEquiv (g := g) (m := m) (R := R)).symm
  rw [LinearMap.trace_eq_matrix_trace R B F, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_
      ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_
        (Finset.sum_congr rfl fun a _ => ?_))))))
  · have hB : B (Sum.inl i) = ofSp (b i) := by
      simp [B, toProdEquiv_symm_apply, ofSp]
    rw [hB]
    simp [B, toProdEquiv_apply]
  · have hB : B (Sum.inr (Sum.inl ())) = w := by
      simp [B, toProdEquiv_symm_apply, w]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    rw [hB]
    simp [B, toProdEquiv_apply]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    have hB : B (Sum.inr (Sum.inr (Sum.inl ⟨a, i⟩))) = ofVec (Pi.single a (Pi.single i 1)) := by
      simp [B, Bv, toProdEquiv_symm_apply, ofVec]
    rw [hB]
    simp [B, Bv, toProdEquiv_apply, Pi.basis_repr]
  · have hB : B (Sum.inr (Sum.inr (Sum.inr a))) = ofCen (Pi.single a 1) := by
      simp [B, toProdEquiv_symm_apply, ofCen]
    rw [hB]
    simp [B, toProdEquiv_apply]

/-- `w` has weight `0` on `𝔰𝔭_{2g}`. -/
theorem lie_w_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    ⁅(w : JacobiLie g m R), (ofSp X : JacobiLie g m R)⁆ = 0 := by
  ext a <;> simp [w, ofSp, lie_vec, lie_cen, sympForm_eq]

/-- `w` has weight `1` on `𝔤₁`. -/
theorem lie_w_ofVec (v : Fin m → SympIndex g → R) :
    ⁅(w : JacobiLie g m R), ofVec v⁆ = ofVec v := by
  ext a <;> simp [w, ofVec, lie_vec, lie_cen, sympForm_eq]

/-- `w` has weight `2` on `𝔤₂`. -/
theorem lie_w_ofCen (ξ : Fin m → R) :
    ⁅(w : JacobiLie g m R), (ofCen ξ : JacobiLie g m R)⁆ = (2 : R) • ofCen ξ := by
  ext a <;> simp [w, ofCen, lie_vec, lie_cen, sympForm_eq]

/-- `ad(w) (ad(w) - 1) (ad(w) - 2) = 0`. -/
theorem ad_w_cubic :
    LieAlgebra.ad R (JacobiLie g m R) w * (LieAlgebra.ad R (JacobiLie g m R) w - 1) *
      (LieAlgebra.ad R (JacobiLie g m R) w - 2) = 0 := by
  have h2 (x : JacobiLie g m R) : (2 : Module.End R (JacobiLie g m R)) x = (2 : R) • x := by
    rw [two_smul, ← one_add_one_eq_two]
    rfl
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, h2,
    LieAlgebra.ad_apply, LinearMap.zero_apply]
  ext a
  · simp [w]
  · simp [w]
  · simp [w, lie_vec]
  · simp [w, lie_cen, sympForm_eq]

/-- `𝔰𝔭_{2g}` centralises `𝔤₂`. -/
theorem lie_ofSp_ofCen (X : LieAlgebra.Symplectic.sp (Fin g) R) (ξ : Fin m → R) :
    ⁅(ofSp X : JacobiLie g m R), (ofCen ξ : JacobiLie g m R)⁆ = 0 := by
  ext a <;> simp [ofSp, ofCen, lie_vec, lie_cen, sympForm_eq]

/-- **Killing form against the grading vector.** `B(x, w) = 2m(g+2) λ`, where `λ` is the
`w`-coefficient of `x`. -/
theorem killingForm_w (x : JacobiLie g m R) :
    killingForm R (JacobiLie g m R) x w = 2 * m * (g + 2) * x.wt := by
  obtain ⟨b, hb⟩ := exists_spBasis g R
  rw [killingForm_apply_apply, trace_eq b]
  -- on `𝔤₁` the composite is `X + λ`, and `tr X = 0`
  have hvec (a : Fin m) (i : SympIndex g) :
      ⁅x, ⁅(w : JacobiLie g m R), ofVec (Pi.single a (Pi.single i 1))⁆⁆.vec a i =
        x.sp.1 i i + x.wt := by
    rw [lie_w_ofVec]
    simp [ofVec, lie_vec]
  have htr : ∑ i, x.sp.1 i i = 0 := by
    simp [Fintype.sum_sum_type, (sp_entries x.sp _ _).1]
  -- on `𝔤₂` it is `4λ`
  have hcen (a : Fin m) :
      ⁅x, ⁅(w : JacobiLie g m R), (ofCen (Pi.single a 1) : JacobiLie g m R)⁆⁆.cen a =
        4 * x.wt := by
    rw [lie_w_ofCen]
    simp [ofCen, lie_cen, sympForm_eq]
    ring
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hvec, hcen, lie_w_ofSp, zero_sp,
    map_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, lie_wt,
    Finset.sum_add_distrib, htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_sum, nsmul_eq_mul, Nat.cast_add]
  ring

/-- Over `ℚ` the Killing complement of `w` in `𝔤₀ = 𝔰𝔭_{2g} ⊕ ℚ w` is `𝔰𝔭_{2g}`. -/
theorem killingForm_w_eq_zero_iff (hm : 1 ≤ m) (X : LieAlgebra.Symplectic.sp (Fin g) ℚ) (c : ℚ) :
    killingForm ℚ (JacobiLie g m ℚ) (ofSp X + c • w) w = 0 ↔ c = 0 := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hg : (g : ℚ) + 2 ≠ 0 := by positivity
  rw [killingForm_w]
  simp [ofSp, w, hm', hg]

/-- **Killing form on `𝔰𝔭_{2g}`.** `B(X, Y) = (2g+2+m) tr(XY)`. -/
theorem killingForm_ofSp (X Y : LieAlgebra.Symplectic.sp (Fin g) R) :
    killingForm R (JacobiLie g m R) (ofSp X) (ofSp Y) =
      (2 * g + 2 + m) * Matrix.trace ((X : Matrix (SympIndex g) (SympIndex g) R) *
        (Y : Matrix (SympIndex g) (SympIndex g) R)) := by
  obtain ⟨b, hb⟩ := exists_spBasis g R
  rw [killingForm_apply_apply, trace_eq b]
  -- on each copy of `R^{2g}` in `𝔤₁` the composite is `X Y`
  have hvec (a : Fin m) (i : SympIndex g) :
      ⁅(ofSp X : JacobiLie g m R), ⁅(ofSp Y : JacobiLie g m R),
        ofVec (Pi.single a (Pi.single i 1))⁆⁆.vec a i = (X.1 * Y.1) i i := by
    simp [ofVec, ofSp, lie_vec, Matrix.mul_apply, mulVec, dotProduct]
  have hsp (i : SpBasisIndex g) : ⁅(ofSp X : JacobiLie g m R), ⁅(ofSp Y : JacobiLie g m R),
      (ofSp (b i) : JacobiLie g m R)⁆⁆.sp = ⁅X, ⁅Y, b i⁆⁆ := rfl
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hvec, hsp, sum_repr_sp b hb,
    lie_ofSp_ofCen, lie_zero, zero_cen, Pi.zero_apply, Finset.sum_const_zero, lie_wt,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ + (0 + (m * Matrix.trace (X.1 * Y.1) + 0)) = _
  ring

end JacobiLie

end EffectiveUniformMM
