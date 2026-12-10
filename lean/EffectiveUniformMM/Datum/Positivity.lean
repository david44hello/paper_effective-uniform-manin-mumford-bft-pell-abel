/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Datum.Killing
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Positivity at the base point, and the dimension of the period domain

With `J₀ = -½ Ω ∈ 𝔰𝔭_{2g}(ℝ)`: `ad(J₀)³ = -ad(J₀)` on `𝔰𝔭_{2g}`; the form `B(x, (1 + 2 ad(J₀)²) x)`
is negative definite on `𝔰𝔭_{2g}(ℝ)`; `4 ad(J₀)² = -1` on `𝔤₁`; and
`[v, [J₀, v]] = ∑_a |v^{(a)}|² z̃_a`. For `μ₀ = -i J₀ - ½ w` the `(-1)`-eigenspace of `ad(μ₀)` has
complex dimension `g(g+1)/2 + gm + m`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ}

/-! ### Matrix identities in `𝔰𝔭_{2g}` -/

section Matrix

variable {R : Type*} [CommRing R]

private theorem omegaMatrix_eq_neg_J : omegaMatrix g R = -Matrix.J (Fin g) R := by
  simp [omegaMatrix, Matrix.J, fromBlocks_neg]

/-- `X ∈ 𝔰𝔭_{2g}` means `Xᵀ Ω = -Ω X`. -/
private theorem mem_sp_iff (X : Matrix (SympIndex g) (SympIndex g) R) :
    X ∈ LieAlgebra.Symplectic.sp (Fin g) R ↔
      Xᵀ * omegaMatrix g R = -(omegaMatrix g R * X) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    omegaMatrix_eq_neg_J, mul_neg, mul_neg, neg_mul, neg_inj]

/-- `Ω² = -1`. -/
private theorem omegaMatrix_mul_self : omegaMatrix g R * omegaMatrix g R = -1 := by
  rw [← fromBlocks_one, fromBlocks_neg]
  simp [omegaMatrix, fromBlocks_multiply]

/-- `Ω X Ω = Xᵀ` for `X ∈ 𝔰𝔭_{2g}`. -/
private theorem omegaMatrix_conj (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    omegaMatrix g R * (X : Matrix (SympIndex g) (SympIndex g) R) * omegaMatrix g R =
      (X : Matrix (SympIndex g) (SympIndex g) R)ᵀ := by
  have hX := (mem_sp_iff _).1 X.2
  rw [← neg_eq_iff_eq_neg] at hX
  rw [← hX, neg_mul, mul_assoc, omegaMatrix_mul_self, mul_neg, mul_one, neg_neg]

private theorem sp_coe_lie (X Y : LieAlgebra.Symplectic.sp (Fin g) R) :
    ((⁅X, Y⁆ : LieAlgebra.Symplectic.sp (Fin g) R) : Matrix (SympIndex g) (SympIndex g) R) =
      (X : Matrix (SympIndex g) (SympIndex g) R) * (Y : Matrix (SympIndex g) (SympIndex g) R) -
        (Y : Matrix (SympIndex g) (SympIndex g) R) *
          (X : Matrix (SympIndex g) (SympIndex g) R) := rfl

private theorem omegaMatrix_mulVec_mulVec (v : SympIndex g → R) :
    omegaMatrix g R *ᵥ (omegaMatrix g R *ᵥ v) = -v := by
  rw [mulVec_mulVec, omegaMatrix_mul_self, neg_mulVec, one_mulVec]

/-! Entries of `Ω X`, `X Ω`, `Ω v`. -/

private theorem omegaMatrix_mulVec_inl (v : SympIndex g → R) (p : Fin g) :
    (omegaMatrix g R *ᵥ v) (Sum.inl p) = v (Sum.inr p) := by
  simp [omegaMatrix, fromBlocks_mulVec]

private theorem omegaMatrix_mulVec_inr (v : SympIndex g → R) (p : Fin g) :
    (omegaMatrix g R *ᵥ v) (Sum.inr p) = -v (Sum.inl p) := by
  simp [omegaMatrix, fromBlocks_mulVec, neg_mulVec]

private theorem omegaMatrix_mul_inl (X : Matrix (SympIndex g) (SympIndex g) R) (p : Fin g)
    (j : SympIndex g) : (omegaMatrix g R * X) (Sum.inl p) j = X (Sum.inr p) j :=
  omegaMatrix_mulVec_inl (fun i => X i j) p

private theorem omegaMatrix_mul_inr (X : Matrix (SympIndex g) (SympIndex g) R) (p : Fin g)
    (j : SympIndex g) : (omegaMatrix g R * X) (Sum.inr p) j = -X (Sum.inl p) j :=
  omegaMatrix_mulVec_inr (fun i => X i j) p

private theorem mul_omegaMatrix_inl (X : Matrix (SympIndex g) (SympIndex g) R) (i : SympIndex g)
    (q : Fin g) : (X * omegaMatrix g R) i (Sum.inl q) = -X i (Sum.inr q) := by
  simp [omegaMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

private theorem mul_omegaMatrix_inr (X : Matrix (SympIndex g) (SympIndex g) R) (i : SympIndex g)
    (q : Fin g) : (X * omegaMatrix g R) i (Sum.inr q) = X i (Sum.inl q) := by
  simp [omegaMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

end Matrix

/-- `Ω` lies in `𝔰𝔭_{2g}`. -/
theorem omegaMatrix_mem (g : ℕ) (R : Type*) [CommRing R] :
    omegaMatrix g R ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  have hT : (omegaMatrix g R)ᵀ = -omegaMatrix g R := by
    simp [omegaMatrix, fromBlocks_transpose, fromBlocks_neg]
  rw [mem_sp_iff, hT, neg_mul]

/-- The element `Ω` of `𝔰𝔭_{2g}`. -/
def omegaSp (g : ℕ) (R : Type*) [CommRing R] : LieAlgebra.Symplectic.sp (Fin g) R :=
  ⟨omegaMatrix g R, omegaMatrix_mem g R⟩

/-- The base point `J₀ = -½ Ω ∈ 𝔰𝔭_{2g}(ℝ)`. -/
noncomputable def baseJ (g : ℕ) : LieAlgebra.Symplectic.sp (Fin g) ℝ :=
  (-(1 / 2) : ℝ) • omegaSp g ℝ

private theorem coe_baseJ : (baseJ g : Matrix (SympIndex g) (SympIndex g) ℝ) =
    (-(1 / 2) : ℝ) • omegaMatrix g ℝ := rfl

/-- `[J₀, X] = -½ (Ω X - X Ω)`. -/
private theorem coe_lie_baseJ (X : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
    ((⁅baseJ g, X⁆ : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
        Matrix (SympIndex g) (SympIndex g) ℝ) =
      (-(1 / 2) : ℝ) • (omegaMatrix g ℝ * (X : Matrix (SympIndex g) (SympIndex g) ℝ) -
        (X : Matrix (SympIndex g) (SympIndex g) ℝ) * omegaMatrix g ℝ) := by
  rw [sp_coe_lie, coe_baseJ, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- `[J₀, [J₀, X]] = -½ (X + Xᵀ)`. -/
private theorem coe_lie_baseJ_sq (X : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
    ((⁅baseJ g, ⁅baseJ g, X⁆⁆ : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
        Matrix (SympIndex g) (SympIndex g) ℝ) =
      (-(1 / 2) : ℝ) • ((X : Matrix (SympIndex g) (SympIndex g) ℝ) +
        (X : Matrix (SympIndex g) (SympIndex g) ℝ)ᵀ) := by
  have hleft : omegaMatrix g ℝ * (omegaMatrix g ℝ * (X : Matrix (SympIndex g) (SympIndex g) ℝ)) =
      -(X : Matrix (SympIndex g) (SympIndex g) ℝ) := by
    rw [← mul_assoc, omegaMatrix_mul_self, neg_mul, one_mul]
  have hright : (X : Matrix (SympIndex g) (SympIndex g) ℝ) * omegaMatrix g ℝ * omegaMatrix g ℝ =
      -(X : Matrix (SympIndex g) (SympIndex g) ℝ) := by
    rw [mul_assoc, omegaMatrix_mul_self, mul_neg, mul_one]
  rw [coe_lie_baseJ, coe_lie_baseJ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hleft, hright,
    ← mul_assoc, omegaMatrix_conj]
  module

namespace JacobiLie

/-- The base point `J₀` as an element of the Jacobi–Heisenberg Lie algebra over `ℝ`. -/
noncomputable def baseJLie (g m : ℕ) : JacobiLie g m ℝ := ofSp (baseJ g)

/-- `ad(J₀)³ = -ad(J₀)` on `𝔰𝔭_{2g}(ℝ)`. -/
theorem lie_baseJ_cubed (X : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
    ⁅baseJ g, ⁅baseJ g, ⁅baseJ g, X⁆⁆⁆ = -⁅baseJ g, X⁆ := by
  -- `[J₀, X]` is symmetric, so the formula for `ad(J₀)²` gives `-[J₀, X]`.
  have hsymm : ((⁅baseJ g, X⁆ : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
      Matrix (SympIndex g) (SympIndex g) ℝ)ᵀ =
        ((⁅baseJ g, X⁆ : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
          Matrix (SympIndex g) (SympIndex g) ℝ) := by
    rw [← omegaMatrix_conj, coe_lie_baseJ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      ← mul_assoc, omegaMatrix_mul_self, ← mul_assoc, mul_assoc _ (omegaMatrix g ℝ),
      omegaMatrix_mul_self]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  apply Subtype.ext
  rw [coe_lie_baseJ_sq, hsymm, NegMemClass.coe_neg]
  module

private theorem lie_ofSp_ofSp {R : Type*} [CommRing R] (X Y : LieAlgebra.Symplectic.sp (Fin g) R) :
    ⁅(ofSp X : JacobiLie g m R), (ofSp Y : JacobiLie g m R)⁆ = ofSp ⁅X, Y⁆ := by
  ext a
  · rfl
  · rfl
  · simp [lie_vec, ofSp]
  · simp [lie_cen, ofSp, sympForm]

private theorem lie_ofSp_ofVec {R : Type*} [CommRing R] (X : LieAlgebra.Symplectic.sp (Fin g) R)
    (v : Fin m → SympIndex g → R) :
    ⁅(ofSp X : JacobiLie g m R), (ofVec v : JacobiLie g m R)⁆ =
      ofVec fun a => (X : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a := by
  ext a
  · simp [ofSp, ofVec]
  · rfl
  · simp [lie_vec, ofSp, ofVec]
  · simp [lie_cen, ofSp, ofVec, sympForm]

/-- `[J₀, v] = -½ Ω v`. -/
private theorem lie_baseJLie_ofVec (v : Fin m → SympIndex g → ℝ) :
    ⁅baseJLie g m, ofVec v⁆ = ofVec fun a => (-(1 / 2) : ℝ) • omegaMatrix g ℝ *ᵥ v a := by
  rw [baseJLie, lie_ofSp_ofVec, coe_baseJ]
  simp only [smul_mulVec]

/-- **Positivity on `𝔤₀`.** `B(x, (1 + 2 ad(J₀)²) x) < 0` for every nonzero `x ∈ 𝔰𝔭_{2g}(ℝ)`. -/
theorem killingForm_cartan_neg (X : LieAlgebra.Symplectic.sp (Fin g) ℝ) (hX : X ≠ 0) :
    killingForm ℝ (JacobiLie g m ℝ) (ofSp X)
      (ofSp X + (2 : ℝ) • ⁅baseJLie g m, ⁅baseJLie g m, ofSp X⁆⁆) < 0 := by
  have hsum : (ofSp X + (2 : ℝ) • ⁅baseJLie g m, ⁅baseJLie g m, ofSp X⁆⁆ : JacobiLie g m ℝ) =
      ofSp (X + (2 : ℝ) • ⁅baseJ g, ⁅baseJ g, X⁆⁆) := by
    rw [baseJLie, lie_ofSp_ofSp, lie_ofSp_ofSp]
    ext a <;> simp [ofSp]
  -- `X + 2 [J₀, [J₀, X]] = -Xᵀ`.
  have hcoe : ((X + (2 : ℝ) • ⁅baseJ g, ⁅baseJ g, X⁆⁆ : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
      Matrix (SympIndex g) (SympIndex g) ℝ) = -(X : Matrix (SympIndex g) (SympIndex g) ℝ)ᵀ := by
    rw [sp_coe_add, sp_coe_smul, coe_lie_baseJ_sq]
    module
  -- `tr(X Xᵀ)` is the sum of the squares of the entries of `X`.
  have htrace : 0 < trace ((X : Matrix (SympIndex g) (SympIndex g) ℝ) *
      (X : Matrix (SympIndex g) (SympIndex g) ℝ)ᵀ) := by
    have hne : (X : Matrix (SympIndex g) (SympIndex g) ℝ) ≠ 0 := fun h => hX (Subtype.ext h)
    obtain ⟨i, j, hij⟩ : ∃ i j, (X : Matrix (SympIndex g) (SympIndex g) ℝ) i j ≠ 0 := by
      by_contra! h
      exact hne (Matrix.ext h)
    simp only [trace, diag_apply, mul_apply, transpose_apply, ← sq]
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j, Finset.mem_univ j, by positivity⟩⟩
  rw [hsum, killingForm_ofSp, hcoe, mul_neg, trace_neg, mul_neg, neg_lt_zero]
  positivity

/-- `4 ad(J₀)² = -1` on `𝔤₁(ℝ)`. -/
theorem four_smul_lie_baseJ_sq (v : Fin m → SympIndex g → ℝ) :
    (4 : ℝ) • ⁅baseJLie g m, ⁅baseJLie g m, ofVec v⁆⁆ = -ofVec v := by
  rw [lie_baseJLie_ofVec, lie_baseJLie_ofVec]
  simp only [mulVec_smul, omegaMatrix_mulVec_mulVec]
  ext a i
  · simp [ofVec]
  · simp [ofVec]
  · simp only [smul_vec, neg_vec, ofVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · simp [ofVec]

/-- **Positivity on `𝔤₁`.** `[v, [J₀, v]] = ∑_a |v^{(a)}|² z̃_a`. -/
theorem lie_vec_lie_baseJ (v : Fin m → SympIndex g → ℝ) :
    ⁅(ofVec v : JacobiLie g m ℝ), ⁅baseJLie g m, ofVec v⁆⁆ =
      ofCen fun a => ∑ i, v a i ^ 2 := by
  rw [lie_baseJLie_ofVec]
  ext a
  · simp [ofVec, ofCen]
  · rfl
  · simp [lie_vec, ofVec, ofCen]
  · -- `2 Ψ(v, -½ Ω v) = -vᵀ Ω² v = |v|²`.
    have h : sympForm (v a) (omegaMatrix g ℝ *ᵥ v a) = -∑ i, v a i ^ 2 := by
      rw [sympForm, omegaMatrix_mulVec_mulVec, dotProduct_neg]
      simp only [dotProduct, ← sq]
    simp only [lie_cen, ofVec, ofCen, sympForm_smul_right, h]
    ring

/-- The base point `μ₀ = -i J₀ - ½ w = (i/2) Ω - ½ w` of the period domain. -/
noncomputable def baseMu (g m : ℕ) : JacobiLie g m ℂ :=
  ofSp ((Complex.I / 2) • omegaSp g ℂ) - (1 / 2 : ℂ) • w

/-- `x` lies in the `(-1)`-eigenspace of `ad(μ₀)` iff `λ = 0`, `(i/2) [Ω, X] = -X` and
`(i/2) Ω v = -½ v`; the central part is free. -/
private theorem lie_baseMu_eq_neg_iff (x : JacobiLie g m ℂ) :
    ⁅baseMu g m, x⁆ = -x ↔ x.wt = 0 ∧
      (Complex.I / 2) • (omegaMatrix g ℂ * (x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) -
        (x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) * omegaMatrix g ℂ) =
          -(x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) ∧
      ∀ a, (Complex.I / 2) • omegaMatrix g ℂ *ᵥ x.vec a = (-(1 / 2) : ℂ) • x.vec a := by
  have hsp : (baseMu g m).sp = (Complex.I / 2) • omegaSp g ℂ := by simp [baseMu, ofSp, w]
  have hwt : (baseMu g m).wt = -(1 / 2) := by simp [baseMu, ofSp, w]
  have hvec : (baseMu g m).vec = 0 := by simp [baseMu, ofSp, w]
  have hcen : (baseMu g m).cen = 0 := by simp [baseMu, ofSp, w]
  have hcoe : (((Complex.I / 2) • omegaSp g ℂ : LieAlgebra.Symplectic.sp (Fin g) ℂ) :
      Matrix (SympIndex g) (SympIndex g) ℂ) = (Complex.I / 2) • omegaMatrix g ℂ := rfl
  have hspiff : ⁅baseMu g m, x⁆.sp = (-x).sp ↔
      (Complex.I / 2) • (omegaMatrix g ℂ * (x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) -
        (x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) * omegaMatrix g ℂ) =
          -(x.sp : Matrix (SympIndex g) (SympIndex g) ℂ) := by
    rw [lie_sp, hsp, neg_sp, ← Subtype.coe_inj, sp_coe_lie, hcoe, smul_mul_assoc, mul_smul_comm,
      smul_sub, NegMemClass.coe_neg]
  have hveciff (a : Fin m) : ⁅baseMu g m, x⁆.vec a = (-x).vec a ↔
      (Complex.I / 2) • omegaMatrix g ℂ *ᵥ x.vec a = (-(1 / 2) : ℂ) • x.vec a := by
    rw [lie_vec, hsp, hwt, hvec, hcoe, smul_mulVec, Pi.zero_apply, mulVec_zero, smul_zero, sub_zero,
      sub_zero, neg_vec, Pi.neg_apply, ← eq_sub_iff_add_eq]
    have h : -x.vec a - (-(1 / 2) : ℂ) • x.vec a = (-(1 / 2) : ℂ) • x.vec a := by module
    rw [h]
  constructor
  · intro h
    refine ⟨?_, hspiff.1 (congrArg _ h), fun a => (hveciff a).1 (congrFun (congrArg _ h) a)⟩
    have h0 : (0 : ℂ) = -x.wt := congrArg JacobiLie.wt h
    exact neg_eq_zero.1 h0.symm
  · rintro ⟨h0, h1, h2⟩
    refine JacobiLie.ext (hspiff.2 h1) (by simp [h0]) (funext fun a => (hveciff a).2 (h2 a))
      (funext fun a => ?_)
    simp only [lie_cen, hwt, hvec, hcen, neg_cen, Pi.neg_apply, Pi.zero_apply]
    simp [sympForm]

/-- The symmetric matrix with entries `s {p, q}`. -/
private def symMatrix (s : Sym2 (Fin g) → ℂ) : Matrix (Fin g) (Fin g) ℂ := of fun p q => s s(p, q)

private theorem symMatrix_transpose (s : Sym2 (Fin g) → ℂ) : (symMatrix s)ᵀ = symMatrix s := by
  ext p q
  simp [symMatrix, Sym2.eq_swap]

/-- The matrix `(A, iA; iA, -A)` with `A` symmetric. -/
private noncomputable def periodMatrix (s : Sym2 (Fin g) → ℂ) :
    Matrix (SympIndex g) (SympIndex g) ℂ :=
  fromBlocks (symMatrix s) (Complex.I • symMatrix s) (Complex.I • symMatrix s) (-symMatrix s)

private theorem periodMatrix_mem (s : Sym2 (Fin g) → ℂ) :
    periodMatrix s ∈ LieAlgebra.Symplectic.sp (Fin g) ℂ := by
  rw [mem_sp_iff]
  simp [periodMatrix, omegaMatrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg,
    symMatrix_transpose]

private theorem periodMatrix_add (s t : Sym2 (Fin g) → ℂ) :
    periodMatrix (s + t) = periodMatrix s + periodMatrix t := by
  have h : symMatrix (s + t) = symMatrix s + symMatrix t := rfl
  rw [periodMatrix, periodMatrix, periodMatrix, fromBlocks_add, h, smul_add, neg_add]

private theorem periodMatrix_smul (c : ℂ) (s : Sym2 (Fin g) → ℂ) :
    periodMatrix (c • s) = c • periodMatrix s := by
  have h : symMatrix (c • s) = c • symMatrix s := rfl
  rw [periodMatrix, periodMatrix, fromBlocks_smul, h, smul_comm c Complex.I, smul_neg]

/-- The parametrisation `(A, a, ξ) ↦ (A, iA; iA, -A) + (a, i a) + ξ` of the `(-1)`-eigenspace of
`ad(μ₀)`, for `A` a symmetric matrix. -/
private noncomputable def periodMap (g m : ℕ) :
    ((Sym2 (Fin g) → ℂ) × (Fin m → Fin g → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] JacobiLie g m ℂ where
  toFun y :=
    ⟨⟨periodMatrix y.1, periodMatrix_mem y.1⟩, 0,
      fun a => Sum.elim (y.2.1 a) (Complex.I • y.2.1 a), y.2.2⟩
  map_add' y z := by
    refine JacobiLie.ext (Subtype.ext (periodMatrix_add y.1 z.1)) (add_zero _).symm
      (funext fun a => ?_) rfl
    ext (p | p)
    · rfl
    · exact mul_add _ _ _
  map_smul' c y := by
    refine JacobiLie.ext (Subtype.ext (periodMatrix_smul c y.1)) (mul_zero c).symm
      (funext fun a => ?_) rfl
    ext (p | p)
    · rfl
    · exact mul_left_comm _ _ _

private theorem periodMap_injective : Function.Injective (periodMap g m) := by
  rintro ⟨s, a, ξ⟩ ⟨s', a', ξ'⟩ h
  have hsp := congrArg (fun x : JacobiLie g m ℂ => (x.sp : Matrix (SympIndex g) (SympIndex g) ℂ)) h
  have hvec := congrArg JacobiLie.vec h
  have hcen : ξ = ξ' := congrArg JacobiLie.cen h
  have hs : s = s' := by
    funext z
    induction z with
    | _ p q => exact congrFun (congrFun hsp (Sum.inl p)) (Sum.inl q)
  have ha : a = a' := by
    funext b p
    exact congrFun (congrFun hvec b) (Sum.inl p)
  rw [hs, ha, hcen]

/-- The image of `periodMap` is the `(-1)`-eigenspace of `ad(μ₀)`. -/
private theorem range_periodMap (g m : ℕ) :
    LinearMap.range (periodMap g m) =
      Module.End.eigenspace (LieAlgebra.ad ℂ (JacobiLie g m ℂ) (baseMu g m)) (-1) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext x
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, neg_one_smul, lie_baseMu_eq_neg_iff]
  constructor
  · rintro ⟨⟨s, a, ξ⟩, rfl⟩
    refine ⟨rfl, ?_, fun b => ?_⟩
    · change (Complex.I / 2) • (omegaMatrix g ℂ * periodMatrix s -
        periodMatrix s * omegaMatrix g ℂ) = -periodMatrix s
      ext (p | p) (q | q) <;>
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, omegaMatrix_mul_inl,
          omegaMatrix_mul_inr, mul_omegaMatrix_inl, mul_omegaMatrix_inr, periodMatrix,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          smul_eq_mul]
      · linear_combination symMatrix s p q * hI
      · ring
      · ring
      · linear_combination -symMatrix s p q * hI
    · change (Complex.I / 2) • omegaMatrix g ℂ *ᵥ Sum.elim (a b) (Complex.I • a b) =
        (-(1 / 2) : ℂ) • Sum.elim (a b) (Complex.I • a b)
      ext (p | p) <;>
        simp only [Pi.smul_apply, omegaMatrix_mulVec_inl, omegaMatrix_mulVec_inr, Sum.elim_inl,
          Sum.elim_inr, smul_eq_mul]
      · linear_combination (1 / 2) * a b p * hI
      · ring
  · rintro ⟨hwt, hsp, hvec⟩
    obtain ⟨⟨X, hX⟩, c, v, ξ⟩ := x
    -- The blocks `(A, B; C, D)` of `X` satisfy `D = -A`, `B = C = i A`, and `A` is symmetric.
    have hblock (i j : SympIndex g) := congrFun (congrFun hsp i) j
    have h11 (p q : Fin g) := hblock (Sum.inl p) (Sum.inl q)
    have h12 (p q : Fin g) := hblock (Sum.inl p) (Sum.inr q)
    have h21 (p q : Fin g) := hblock (Sum.inr p) (Sum.inl q)
    have h22 (p q : Fin g) := hblock (Sum.inr p) (Sum.inr q)
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, omegaMatrix_mul_inl,
      omegaMatrix_mul_inr, mul_omegaMatrix_inl, mul_omegaMatrix_inr, smul_eq_mul] at h11 h12 h21 h22
    have hD (p q : Fin g) : X (Sum.inr p) (Sum.inr q) = -X (Sum.inl p) (Sum.inl q) := by
      linear_combination h11 p q + h22 p q
    have hB (p q : Fin g) : X (Sum.inl p) (Sum.inr q) = Complex.I * X (Sum.inl p) (Sum.inl q) := by
      linear_combination h12 p q - Complex.I / 2 * hD p q
    have hC (p q : Fin g) : X (Sum.inr p) (Sum.inl q) = Complex.I * X (Sum.inl p) (Sum.inl q) := by
      linear_combination h21 p q - Complex.I / 2 * hD p q
    have hA (p q : Fin g) : X (Sum.inl p) (Sum.inl q) = X (Sum.inl q) (Sum.inl p) := by
      have h := congrFun (congrFun ((mem_sp_iff X).1 hX) (Sum.inl p)) (Sum.inr q)
      rw [mul_omegaMatrix_inr, Matrix.neg_apply, omegaMatrix_mul_inl, transpose_apply, hD,
        neg_neg] at h
      exact h.symm
    -- The blocks `(a, b)` of `v` satisfy `b = i a`.
    have hv (b : Fin m) (p : Fin g) : v b (Sum.inr p) = Complex.I * v b (Sum.inl p) := by
      have h := congrFun (hvec b) (Sum.inl p)
      simp only [Pi.smul_apply, omegaMatrix_mulVec_inl, smul_eq_mul] at h
      linear_combination (-2 * Complex.I) * h + v b (Sum.inr p) * hI
    refine ⟨⟨Sym2.lift ⟨fun p q => X (Sum.inl p) (Sum.inl q), hA⟩, fun b p => v b (Sum.inl p), ξ⟩,
      JacobiLie.ext (Subtype.ext ?_) hwt.symm (funext fun b => ?_) rfl⟩
    · ext (p | p) (q | q)
      · rfl
      · exact (hB p q).symm
      · exact (hC p q).symm
      · exact (hD p q).symm
    · ext (p | p)
      · rfl
      · exact (hv b p).symm

/-- **Dimension of the period domain.** The `(-1)`-eigenspace of `ad(μ₀)` has complex dimension
`g(g+1)/2 + gm + m`. -/
theorem finrank_eigenspace_baseMu (g m : ℕ) :
    Module.finrank ℂ
      (Module.End.eigenspace (LieAlgebra.ad ℂ (JacobiLie g m ℂ) (baseMu g m)) (-1)) =
      g * (g + 1) / 2 + g * m + m := by
  rw [← range_periodMap, LinearMap.finrank_range_of_inj periodMap_injective]
  have hsym : Fintype.card (Sym2 (Fin g)) = g * (g + 1) / 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hsym, smul_eq_mul]
  ring

end JacobiLie

end EffectiveUniformMM
