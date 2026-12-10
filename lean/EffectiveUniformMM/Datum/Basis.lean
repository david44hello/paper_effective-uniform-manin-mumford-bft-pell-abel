/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Datum.Lie
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis

import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integral basis, the rank and the structure constants

The Jacobi–Heisenberg Lie algebra over `R` has the basis
`H_{pq} = E_{p,q} - E_{g+q,g+p}`, `U_{pq} = E_{p,g+q} + E_{q,g+p}` (`p < q`), `U_{pp} = E_{p,g+p}`,
`L_{pq} = E_{g+p,q} + E_{g+q,p}` (`p < q`), `L_{pp} = E_{g+p,p}`, the grading vector `w`, the
vectors `e_p^{(a)}, f_p^{(a)}` and the central vectors `z̃_a`. So its rank is
`2g² + (2m+1)g + m + 1`, and over `ℤ` every structure constant lies in `{-2, -1, 0, 1, 2}`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ} {R : Type*} [CommRing R]

/-- `H_{pq} = E_{p,q} - E_{g+q,g+p}`. -/
def matH (R : Type*) [CommRing R] (p q : Fin g) : Matrix (SympIndex g) (SympIndex g) R :=
  single (Sum.inl p) (Sum.inl q) 1 - single (Sum.inr q) (Sum.inr p) 1

/-- `U_{pq} = E_{p,g+q} + E_{q,g+p}` for `p ≠ q`, and `U_{pp} = E_{p,g+p}`. -/
def matU (R : Type*) [CommRing R] (p q : Fin g) : Matrix (SympIndex g) (SympIndex g) R :=
  if p = q then single (Sum.inl p) (Sum.inr p) 1
  else single (Sum.inl p) (Sum.inr q) 1 + single (Sum.inl q) (Sum.inr p) 1

/-- `L_{pq} = E_{g+p,q} + E_{g+q,p}` for `p ≠ q`, and `L_{pp} = E_{g+p,p}`. -/
def matL (R : Type*) [CommRing R] (p q : Fin g) : Matrix (SympIndex g) (SympIndex g) R :=
  if p = q then single (Sum.inr p) (Sum.inl p) 1
  else single (Sum.inr p) (Sum.inl q) 1 + single (Sum.inr q) (Sum.inl p) 1

/-! ### Membership in `𝔰𝔭_{2g}` in terms of the entries -/

/-- `fromBlocks A B C D ∈ 𝔰𝔭_{2g}` exactly when `D = -Aᵀ` and `B`, `C` are symmetric. -/
private theorem fromBlocks_mem_sp_iff (A B C D : Matrix (Fin g) (Fin g) R) :
    fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin g) R ↔ D = -Aᵀ ∧ Bᵀ = B ∧ Cᵀ = C := by
  have h : fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin g) R ↔
      (fromBlocks A B C D)ᵀ * Matrix.J (Fin g) R = Matrix.J (Fin g) R * -fromBlocks A B C D := by
    simp [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  rw [h, Matrix.J, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj]
  simp only [mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero, mul_neg, neg_mul, neg_neg,
    neg_zero, neg_inj]
  constructor
  · rintro ⟨hC, hD, -, hB⟩
    exact ⟨hD.symm, hB, hC⟩
  · rintro ⟨rfl, hB, hC⟩
    exact ⟨hC, rfl, by simp, hB⟩

/-- Membership in `𝔰𝔭_{2g}`, entry by entry. -/
private theorem mem_sp_iff_entries (X : Matrix (SympIndex g) (SympIndex g) R) :
    X ∈ LieAlgebra.Symplectic.sp (Fin g) R ↔
      (∀ p q, X (Sum.inr p) (Sum.inr q) = -X (Sum.inl q) (Sum.inl p)) ∧
      (∀ p q, X (Sum.inl p) (Sum.inr q) = X (Sum.inl q) (Sum.inr p)) ∧
      (∀ p q, X (Sum.inr p) (Sum.inl q) = X (Sum.inr q) (Sum.inl p)) := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [fromBlocks_mem_sp_iff, ← Matrix.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, transpose_apply, of_apply]
  exact and_congr Iff.rfl (and_congr forall_comm forall_comm)

theorem matH_mem (p q : Fin g) : matH R p q ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  refine (mem_sp_iff_entries _).2 ⟨fun r s => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    simp [matH, single, and_comm]

theorem matU_mem (p q : Fin g) : matU R p q ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  refine (mem_sp_iff_entries _).2 ⟨fun r s => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    unfold matU <;> split_ifs <;> simp [single, and_comm, add_comm]

theorem matL_mem (p q : Fin g) : matL R p q ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  refine (mem_sp_iff_entries _).2 ⟨fun r s => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    unfold matL <;> split_ifs <;> simp [single, and_comm, add_comm]

/-- Index set of the basis of `𝔰𝔭_{2g}`: `H_{pq}` for all `p, q`; `U_{pq}` and `L_{pq}` for
`p ≤ q`. -/
abbrev SpBasisIndex (g : ℕ) : Type :=
  (Fin g × Fin g) ⊕ {x : Fin g × Fin g // x.1 ≤ x.2} ⊕ {x : Fin g × Fin g // x.1 ≤ x.2}

/-- The standard symplectic basis vectors of `𝔰𝔭_{2g}`. -/
def spBasisVec (R : Type*) [CommRing R] : SpBasisIndex g → LieAlgebra.Symplectic.sp (Fin g) R
  | Sum.inl x => ⟨matH R x.1 x.2, matH_mem x.1 x.2⟩
  | Sum.inr (Sum.inl x) => ⟨matU R x.1.1 x.1.2, matU_mem x.1.1 x.1.2⟩
  | Sum.inr (Sum.inr x) => ⟨matL R x.1.1 x.1.2, matL_mem x.1.1 x.1.2⟩

/-- Index set of the basis of the Jacobi–Heisenberg Lie algebra: `𝔰𝔭_{2g}`, `w`, the vectors
`e_p^{(a)}, f_p^{(a)}` and the central vectors `z̃_a`. -/
abbrev JacobiBasisIndex (g m : ℕ) : Type :=
  SpBasisIndex g ⊕ Unit ⊕ (Fin m × SympIndex g) ⊕ Fin m

/-- The basis vectors of the Jacobi–Heisenberg Lie algebra. -/
def jacobiBasisVec (R : Type*) [CommRing R] : JacobiBasisIndex g m → JacobiLie g m R
  | Sum.inl x => JacobiLie.ofSp (spBasisVec R x)
  | Sum.inr (Sum.inl _) => JacobiLie.w
  | Sum.inr (Sum.inr (Sum.inl x)) => JacobiLie.ofVec (Pi.single x.1 (Pi.single x.2 1))
  | Sum.inr (Sum.inr (Sum.inr a)) => JacobiLie.ofCen (Pi.single a 1)

/-! ### Coordinates on `𝔰𝔭_{2g}` -/

/-- The row and the column of the matrix entry that is the coordinate with index `i`. -/
private def spPos : SpBasisIndex g → SympIndex g × SympIndex g
  | Sum.inl x => (Sum.inl x.1, Sum.inl x.2)
  | Sum.inr (Sum.inl x) => (Sum.inl x.1.1, Sum.inr x.1.2)
  | Sum.inr (Sum.inr x) => (Sum.inr x.1.1, Sum.inl x.1.2)

/-- The matrix with the given coordinates: `fromBlocks A B C (-Aᵀ)`, with `B` and `C` symmetric. -/
private def spMat (c : SpBasisIndex g → R) : Matrix (SympIndex g) (SympIndex g) R :=
  fromBlocks (of fun p q => c (Sum.inl (p, q)))
    (of fun p q => c (Sum.inr (Sum.inl ⟨(min p q, max p q), min_le_max⟩)))
    (of fun p q => c (Sum.inr (Sum.inr ⟨(min p q, max p q), min_le_max⟩)))
    (of fun p q => -c (Sum.inl (q, p)))

private theorem spMat_mem (c : SpBasisIndex g → R) :
    spMat c ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  refine (mem_sp_iff_entries _).2 ⟨fun r s => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    simp [spMat, min_comm, max_comm]

/-- An element of `𝔰𝔭_{2g}` is determined by its coordinates. -/
private theorem spMat_coord (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    spMat (fun i => (X : Matrix (SympIndex g) (SympIndex g) R) (spPos i).1 (spPos i).2) =
      (X : Matrix (SympIndex g) (SympIndex g) R) := by
  obtain ⟨h₁, h₂, h₃⟩ := (mem_sp_iff_entries _).1 X.2
  ext (p | p) (q | q)
  · simp [spMat, spPos]
  · rcases le_total p q with h | h
    · simp [spMat, spPos, h]
    · simp [spMat, spPos, h, h₂ p q]
  · rcases le_total p q with h | h
    · simp [spMat, spPos, h]
    · simp [spMat, spPos, h, h₃ p q]
  · simp [spMat, spPos, h₁ p q]

private theorem coord_spMat (c : SpBasisIndex g → R) (i : SpBasisIndex g) :
    spMat c (spPos i).1 (spPos i).2 = c i := by
  rcases i with ⟨p, q⟩ | ⟨⟨p, q⟩, h⟩ | ⟨⟨p, q⟩, h⟩
  · simp [spMat, spPos]
  · have h' : p ≤ q := h
    simp [spMat, spPos, h']
  · have h' : p ≤ q := h
    simp [spMat, spPos, h']

/-- The coordinates of `𝔰𝔭_{2g}` as a linear equivalence. -/
private def spEquiv (g : ℕ) (R : Type*) [CommRing R] :
    LieAlgebra.Symplectic.sp (Fin g) R ≃ₗ[R] (SpBasisIndex g → R) where
  toFun X i := (X : Matrix (SympIndex g) (SympIndex g) R) (spPos i).1 (spPos i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨spMat c, spMat_mem c⟩
  left_inv X := Subtype.ext (spMat_coord X)
  right_inv c := funext (coord_spMat c)

private theorem spEquiv_apply (X : LieAlgebra.Symplectic.sp (Fin g) R) (i : SpBasisIndex g) :
    spEquiv g R X i = (X : Matrix (SympIndex g) (SympIndex g) R) (spPos i).1 (spPos i).2 := rfl

/-- The standard vectors have the standard unit vectors as coordinates. -/
private theorem spEquiv_spBasisVec (i : SpBasisIndex g) :
    spEquiv g R (spBasisVec R i) = Pi.single i 1 := by
  ext j
  rw [spEquiv_apply, Pi.single_apply]
  rcases i with ⟨p, q⟩ | ⟨⟨p, q⟩, h⟩ | ⟨⟨p, q⟩, h⟩ <;>
    rcases j with ⟨r, s⟩ | ⟨⟨r, s⟩, h'⟩ | ⟨⟨r, s⟩, h'⟩
  · simp [spBasisVec, spPos, matH, single, eq_comm]
  · simp [spBasisVec, spPos, matH, single]
  · simp [spBasisVec, spPos, matH, single]
  · by_cases hpq : p = q <;> simp [spBasisVec, spPos, matU, single, hpq]
  · -- `E_{q,g+p}` has no entry at `(r, g+s)`, because `p < q` and `r ≤ s`.
    have hqp : p ≠ q → ¬(q = r ∧ p = s) := by
      rintro hpq ⟨rfl, rfl⟩
      exact hpq (le_antisymm h h')
    by_cases hpq : p = q
    · subst hpq
      simp [spBasisVec, spPos, matU, single, eq_comm]
    · simp [spBasisVec, spPos, matU, single, hpq, hqp hpq, eq_comm]
  · by_cases hpq : p = q <;> simp [spBasisVec, spPos, matU, single, hpq]
  · by_cases hpq : p = q <;> simp [spBasisVec, spPos, matL, single, hpq]
  · by_cases hpq : p = q <;> simp [spBasisVec, spPos, matL, single, hpq]
  · -- `E_{g+q,p}` has no entry at `(g+r, s)`, because `p < q` and `r ≤ s`.
    have hqp : p ≠ q → ¬(q = r ∧ p = s) := by
      rintro hpq ⟨rfl, rfl⟩
      exact hpq (le_antisymm h h')
    by_cases hpq : p = q
    · subst hpq
      simp [spBasisVec, spPos, matL, single, eq_comm]
    · simp [spBasisVec, spPos, matL, single, hpq, hqp hpq, eq_comm]

/-! ### Coordinates on the Jacobi–Heisenberg Lie algebra -/

/-- The coordinates of the Jacobi–Heisenberg Lie algebra as a linear equivalence. -/
private def jacobiEquiv (g m : ℕ) (R : Type*) [CommRing R] :
    JacobiLie g m R ≃ₗ[R] (JacobiBasisIndex g m → R) where
  toFun x := Sum.elim (spEquiv g R x.sp)
    (Sum.elim (fun _ => x.wt) (Sum.elim (fun y => x.vec y.1 y.2) x.cen))
  map_add' x y := by
    ext (i | i | i | i) <;> simp
  map_smul' c x := by
    ext (i | i | i | i) <;> simp
  invFun c := ⟨(spEquiv g R).symm fun i => c (Sum.inl i), c (Sum.inr (Sum.inl ())),
    fun a s => c (Sum.inr (Sum.inr (Sum.inl (a, s)))), fun a => c (Sum.inr (Sum.inr (Sum.inr a)))⟩
  left_inv x := by
    refine JacobiLie.ext ?_ rfl rfl rfl
    exact (spEquiv g R).symm_apply_apply x.sp
  right_inv c := by
    ext (i | i | i | i)
    · exact congrFun ((spEquiv g R).apply_symm_apply fun i => c (Sum.inl i)) i
    · rfl
    · rfl
    · rfl

private theorem jacobiEquiv_apply (x : JacobiLie g m R) :
    jacobiEquiv g m R x = Sum.elim (spEquiv g R x.sp)
      (Sum.elim (fun _ => x.wt) (Sum.elim (fun y => x.vec y.1 y.2) x.cen)) := rfl

private local instance : DecidableEq (JacobiBasisIndex g m) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The standard vectors have the standard unit vectors as coordinates. -/
private theorem jacobiEquiv_jacobiBasisVec (i : JacobiBasisIndex g m) :
    jacobiEquiv g m R (jacobiBasisVec R i) = Pi.single i 1 := by
  rw [jacobiEquiv_apply]
  ext j
  rw [Pi.single_apply]
  rcases i with i | i | ⟨a, s⟩ | a
  · rcases j with j | j | ⟨b, t⟩ | b <;>
      simp [jacobiBasisVec, JacobiLie.ofSp, spEquiv_spBasisVec, Pi.single_apply]
  · rcases j with j | j | ⟨b, t⟩ | b <;> simp [jacobiBasisVec, JacobiLie.w]
  · rcases j with j | j | ⟨b, t⟩ | b
    · simp [jacobiBasisVec, JacobiLie.ofVec]
    · simp [jacobiBasisVec, JacobiLie.ofVec]
    · by_cases hb : b = a
      · subst hb
        simp [jacobiBasisVec, JacobiLie.ofVec, Pi.single_apply]
      · simp [jacobiBasisVec, JacobiLie.ofVec, hb]
    · simp [jacobiBasisVec, JacobiLie.ofVec]
  · rcases j with j | j | ⟨b, t⟩ | b <;>
      simp [jacobiBasisVec, JacobiLie.ofCen, Pi.single_apply]

/-- The standard vectors are a basis of `𝔰𝔭_{2g}` over every commutative ring. -/
theorem exists_spBasis (g : ℕ) (R : Type*) [CommRing R] :
    ∃ b : Module.Basis (SpBasisIndex g) R (LieAlgebra.Symplectic.sp (Fin g) R),
      ∀ i, b i = spBasisVec R i := by
  refine ⟨Module.Basis.ofEquivFun (spEquiv g R), fun i => ?_⟩
  simp only [Module.Basis.coe_ofEquivFun]
  rw [← spEquiv_spBasisVec, LinearEquiv.symm_apply_apply]

/-- The standard vectors are a basis of the Jacobi–Heisenberg Lie algebra. -/
theorem exists_jacobiBasis (g m : ℕ) (R : Type*) [CommRing R] :
    ∃ b : Module.Basis (JacobiBasisIndex g m) R (JacobiLie g m R),
      ∀ i, b i = jacobiBasisVec R i := by
  refine ⟨Module.Basis.ofEquivFun (jacobiEquiv g m R), fun i => ?_⟩
  simp only [Module.Basis.coe_ofEquivFun]
  rw [← jacobiEquiv_jacobiBasisVec, LinearEquiv.symm_apply_apply]

/-! ### The rank -/

/-- There are `g(g+1)/2` pairs `p ≤ q`. -/
private theorem two_mul_card_le_pairs (g : ℕ) :
    2 * Fintype.card {x : Fin g × Fin g // x.1 ≤ x.2} = g * (g + 1) := by
  have h := Nat.add_one_mul_choose_eq g 1
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin]
  rw [Nat.choose_one_right] at h
  linarith

private theorem card_spBasisIndex (g : ℕ) : Fintype.card (SpBasisIndex g) = g * (2 * g + 1) := by
  have h := two_mul_card_le_pairs g
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  linarith

/-- `𝔰𝔭_{2g}` has rank `g(2g+1)`. -/
theorem finrank_sp (g : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (LieAlgebra.Symplectic.sp (Fin g) R) = g * (2 * g + 1) := by
  obtain ⟨b, -⟩ := exists_spBasis g R
  rw [Module.finrank_eq_card_basis b, card_spBasisIndex]

/-- **Rank.** The Jacobi–Heisenberg lattice has rank `2g² + (2m+1)g + m + 1`. -/
theorem finrank_jacobiLie (g m : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (JacobiLie g m R) = 2 * g ^ 2 + (2 * m + 1) * g + m + 1 := by
  obtain ⟨b, -⟩ := exists_jacobiBasis g m R
  rw [Module.finrank_eq_card_basis b, Fintype.card_sum, card_spBasisIndex]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-! ### The structure constants -/

/-- Every row has at most one nonzero entry, and that entry has absolute value at most one. -/
private def RowSparse (X : Matrix (SympIndex g) (SympIndex g) ℤ) : Prop :=
  ∀ s, ∃ t, |X s t| ≤ 1 ∧ ∀ t', t' ≠ t → X s t' = 0

private theorem RowSparse.abs_le_one {X : Matrix (SympIndex g) (SympIndex g) ℤ} (hX : RowSparse X)
    (s t : SympIndex g) : |X s t| ≤ 1 := by
  obtain ⟨t₀, h₁, h₀⟩ := hX s
  by_cases h : t = t₀
  · rwa [h]
  · simp [h₀ t h]

/-- An entry of a product of two such matrices is one product of entries. -/
private theorem RowSparse.abs_mul_le_one {X Y : Matrix (SympIndex g) (SympIndex g) ℤ}
    (hX : RowSparse X) (hY : RowSparse Y) (s t : SympIndex g) : |(X * Y) s t| ≤ 1 := by
  obtain ⟨t₀, h₁, h₀⟩ := hX s
  rw [mul_apply, Finset.sum_eq_single t₀ (fun t' _ ht' => by rw [h₀ t' ht', zero_mul]) (by simp),
    abs_mul]
  exact (mul_le_mul h₁ (hY.abs_le_one _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem rowSparse_spBasisVec (i : SpBasisIndex g) :
    RowSparse (spBasisVec ℤ i : Matrix (SympIndex g) (SympIndex g) ℤ) := by
  rcases i with ⟨p, q⟩ | ⟨⟨p, q⟩, h⟩ | ⟨⟨p, q⟩, h⟩
  · rintro (r | r)
    · refine ⟨Sum.inl q, ?_, ?_⟩
      · by_cases hr : p = r <;> simp [spBasisVec, matH, single, hr]
      · rintro (t | t) ht <;> simp_all [spBasisVec, matH, single, eq_comm]
    · refine ⟨Sum.inr p, ?_, ?_⟩
      · by_cases hr : q = r <;> simp [spBasisVec, matH, single, hr]
      · rintro (t | t) ht <;> simp_all [spBasisVec, matH, single, eq_comm]
  · rintro (r | r)
    · by_cases hpq : p = q
      · refine ⟨Sum.inr p, ?_, ?_⟩
        · by_cases hr : q = r <;> simp [spBasisVec, matU, single, hpq, hr]
        · rintro (t | t) ht <;> simp_all [spBasisVec, matU, single, eq_comm]
      · by_cases hr : r = p
        · refine ⟨Sum.inr q, ?_, ?_⟩
          · simp [spBasisVec, matU, single, hpq, hr, Ne.symm hpq]
          · rintro (t | t) ht <;> simp_all [spBasisVec, matU, single, eq_comm]
        · refine ⟨Sum.inr p, ?_, ?_⟩
          · by_cases hr' : q = r <;> simp [spBasisVec, matU, single, hpq, hr', Ne.symm hr]
          · rintro (t | t) ht <;> simp_all [spBasisVec, matU, single, eq_comm]
    · refine ⟨Sum.inr p, ?_, fun t _ => ?_⟩ <;> by_cases hpq : p = q <;>
        simp [spBasisVec, matU, single, hpq]
  · rintro (r | r)
    · refine ⟨Sum.inl p, ?_, fun t _ => ?_⟩ <;> by_cases hpq : p = q <;>
        simp [spBasisVec, matL, single, hpq]
    · by_cases hpq : p = q
      · refine ⟨Sum.inl p, ?_, ?_⟩
        · by_cases hr : q = r <;> simp [spBasisVec, matL, single, hpq, hr]
        · rintro (t | t) ht <;> simp_all [spBasisVec, matL, single, eq_comm]
      · by_cases hr : r = p
        · refine ⟨Sum.inl q, ?_, ?_⟩
          · simp [spBasisVec, matL, single, hpq, hr, Ne.symm hpq]
          · rintro (t | t) ht <;> simp_all [spBasisVec, matL, single, eq_comm]
        · refine ⟨Sum.inl p, ?_, ?_⟩
          · by_cases hr' : q = r <;> simp [spBasisVec, matL, single, hpq, hr', Ne.symm hr]
          · rintro (t | t) ht <;> simp_all [spBasisVec, matL, single, eq_comm]

/-- The entries of the commutator of two standard vectors of `𝔰𝔭_{2g}`. -/
private theorem abs_spEquiv_lie_le_two (i j k : SpBasisIndex g) :
    |spEquiv g ℤ ⁅spBasisVec ℤ i, spBasisVec ℤ j⁆ k| ≤ 2 := by
  have hi := rowSparse_spBasisVec i
  have hj := rowSparse_spBasisVec j
  rw [spEquiv_apply]
  change |((spBasisVec ℤ i : Matrix (SympIndex g) (SympIndex g) ℤ) * spBasisVec ℤ j -
    (spBasisVec ℤ j : Matrix (SympIndex g) (SympIndex g) ℤ) * spBasisVec ℤ i) _ _| ≤ 2
  rw [Matrix.sub_apply]
  refine (abs_sub _ _).trans ?_
  linarith [hi.abs_mul_le_one hj (spPos k).1 (spPos k).2,
    hj.abs_mul_le_one hi (spPos k).1 (spPos k).2]

/-- `X e_t` is a column of `X`. -/
private theorem abs_mulVec_single_le_one (i : SpBasisIndex g) (a b : Fin m) (s t : SympIndex g) :
    |((spBasisVec ℤ i : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ
      (Pi.single a (Pi.single t 1) : Fin m → SympIndex g → ℤ) b) s| ≤ 1 := by
  by_cases h : b = a
  · subst h
    rw [Pi.single_eq_same, mulVec_single_one]
    exact (rowSparse_spBasisVec i).abs_le_one s t
  · simp [Pi.single_eq_of_ne h]

/-- The values of `Ψ` on standard vectors. -/
private theorem abs_sympForm_single_le_one (a a' b : Fin m) (s t : SympIndex g) :
    |sympForm ((Pi.single a (Pi.single s 1) : Fin m → SympIndex g → ℤ) b)
      ((Pi.single a' (Pi.single t 1) : Fin m → SympIndex g → ℤ) b)| ≤ 1 := by
  by_cases h : b = a
  · by_cases h' : b = a'
    · subst h
      subst h'
      rw [Pi.single_eq_same, Pi.single_eq_same, sympForm, mulVec_single_one, single_one_dotProduct]
      rcases s with s | s <;> rcases t with t | t <;> by_cases hst : s = t <;>
        simp [omegaMatrix, one_apply, hst]
    · simp [Pi.single_eq_of_ne h', sympForm]
  · simp [Pi.single_eq_of_ne h, sympForm]

private theorem abs_single_le_one {ι : Type*} [DecidableEq ι] (i j : ι) :
    |(Pi.single i 1 : ι → ℤ) j| ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

private theorem abs_single_single_le_one (a b : Fin m) (s t : SympIndex g) :
    |(Pi.single a (Pi.single t 1) : Fin m → SympIndex g → ℤ) b s| ≤ 1 := by
  by_cases h : b = a
  · subst h
    rw [Pi.single_eq_same]
    exact abs_single_le_one t s
  · simp [Pi.single_eq_of_ne h]

/-- The `𝔤₁`-components of the bracket of two standard vectors. -/
private theorem abs_lie_vec_le_one (i j : JacobiBasisIndex g m) (a : Fin m) (s : SympIndex g) :
    |⁅jacobiBasisVec ℤ i, jacobiBasisVec ℤ j⁆.vec a s| ≤ 1 := by
  rw [JacobiLie.lie_vec]
  rcases i with i | i | ⟨b, t⟩ | b <;> rcases j with j | j | ⟨b', t'⟩ | b' <;>
    simp [jacobiBasisVec, JacobiLie.ofSp, JacobiLie.ofVec, JacobiLie.ofCen, JacobiLie.w,
      abs_mulVec_single_le_one, abs_single_single_le_one]

private theorem sympForm_zero_left (v : SympIndex g → ℤ) : sympForm 0 v = 0 := by
  simp [sympForm]

private theorem sympForm_zero_right (u : SympIndex g → ℤ) : sympForm u 0 = 0 := by
  simp [sympForm]

/-- The central components of the bracket of two standard vectors. -/
private theorem abs_lie_cen_le_two (i j : JacobiBasisIndex g m) (a : Fin m) :
    |⁅jacobiBasisVec ℤ i, jacobiBasisVec ℤ j⁆.cen a| ≤ 2 := by
  rw [JacobiLie.lie_cen]
  rcases i with i | i | ⟨b, t⟩ | b <;> rcases j with j | j | ⟨b', t'⟩ | b' <;>
    simp [jacobiBasisVec, JacobiLie.ofSp, JacobiLie.ofVec, JacobiLie.ofCen, JacobiLie.w,
      sympForm_zero_left, sympForm_zero_right, abs_sympForm_single_le_one, abs_single_le_one,
      abs_mul]

/-- **Structure constants.** In the standard basis over `ℤ` every structure constant lies in
`{-2, -1, 0, 1, 2}`. -/
theorem abs_structureConstant_le_two
    (b : Module.Basis (JacobiBasisIndex g m) ℤ (JacobiLie g m ℤ))
    (hb : ∀ i, b i = jacobiBasisVec ℤ i) (i j k : JacobiBasisIndex g m) :
    |b.repr ⁅b i, b j⁆ k| ≤ 2 := by
  -- `b` is the basis given by the coordinates `jacobiEquiv`.
  have hb' : b = Module.Basis.ofEquivFun (jacobiEquiv g m ℤ) :=
    Module.Basis.eq_of_apply_eq fun i => by
      simp only [hb, Module.Basis.coe_ofEquivFun]
      rw [← jacobiEquiv_jacobiBasisVec, LinearEquiv.symm_apply_apply]
  rw [hb i, hb j, hb', Module.Basis.ofEquivFun_repr_apply, jacobiEquiv_apply]
  rcases k with k | k | ⟨a, s⟩ | a
  · -- The `𝔰𝔭`-component is nonzero only for two vectors of `𝔰𝔭`.
    simp only [Sum.elim_inl, JacobiLie.lie_sp]
    rcases i with i | i | i | i <;> rcases j with j | j | j | j <;>
      simp [jacobiBasisVec, JacobiLie.ofSp, JacobiLie.ofVec, JacobiLie.ofCen, JacobiLie.w,
        abs_spEquiv_lie_le_two]
  · simp
  · exact (abs_lie_vec_le_one i j a s).trans one_le_two
  · exact abs_lie_cen_le_two i j a

end EffectiveUniformMM
