/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Datum.Exp
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The integral automorphisms that fix the centre

Let `g, m ≥ 1`. A Lie algebra automorphism `φ` of the Jacobi–Heisenberg lattice over `ℤ` fixes the
central part `𝔤₂ = ℤ^m` pointwise if and only if it is a product
`exp(ad ½ s) ∘ exp(ad v) ∘ diag(γ₁, ε₂ γ₁, …, ε_m γ₁)` with `γ₁ ∈ Sp_{2g}(ℤ)`, signs `ε_a = ±1`
(`ε₁ = 1`), `v ∈ 𝔤₁(ℤ)` and `s ∈ ℤ^m`. Here `diag(γ₁, ε γ₁)` acts by `Ad γ₁` on `𝔰𝔭_{2g}`, fixes `w`
and `𝔤₂`, and acts by `ε_a γ₁` on the `a`-th copy of `ℤ^{2g}`; and `exp(ad ½ s)` is `x ↦ x - λ s`
for `x` with `w`-coefficient `λ`. For `m = 0` the statement would fail: `Ad diag(1, -1)` is an outer
automorphism of `𝔰𝔭_{2g}`.

If moreover `φ ≡ 1` modulo `N`, then `γ₁ ≡ 1`, all `ε_a = 1`, and `v ≡ 0`, `s ≡ 0` modulo `N`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ} {R : Type*} [CommRing R]

/-! ### The form `Ψ`, symplectic matrices and `𝔰𝔭_{2g}` -/

@[simp] private theorem sympForm_zero_left (v : SympIndex g → R) : sympForm 0 v = 0 := by
  simp [sympForm]

@[simp] private theorem sympForm_zero_right (u : SympIndex g → R) : sympForm u 0 = 0 := by
  simp [sympForm]

private theorem sympForm_neg_left' (u v : SympIndex g → R) : sympForm (-u) v = -sympForm u v := by
  simp [sympForm]

private theorem sympForm_neg_right' (u v : SympIndex g → R) : sympForm u (-v) = -sympForm u v := by
  simp [sympForm, mulVec_neg]

/-- `Ψ(A u, B v) = uᵀ (Aᵀ Ω B) v`. -/
private theorem sympForm_mulVec_mulVec (A B : Matrix (SympIndex g) (SympIndex g) R)
    (u v : SympIndex g → R) :
    sympForm (A *ᵥ u) (B *ᵥ v) = u ⬝ᵥ (Aᵀ * omegaMatrix g R * B) *ᵥ v := by
  rw [sympForm, ← vecMul_transpose A u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-- A matrix is determined by its bilinear form. -/
private theorem matrix_eq_of_dotProduct {N N' : Matrix (SympIndex g) (SympIndex g) R}
    (h : ∀ u v, u ⬝ᵥ N *ᵥ v = u ⬝ᵥ N' *ᵥ v) : N = N' := by
  ext i j
  simpa [mulVec_single_one, single_one_dotProduct] using h (Pi.single i 1) (Pi.single j 1)

private theorem omega_eq : omegaMatrix g R = -J (Fin g) R := by
  simp [omegaMatrix, J, fromBlocks_neg]

/-- The vector `J eₖ`, for which `Ψ(u, J eₖ) = u k`. -/
private def dualVec (k : SympIndex g) : SympIndex g → R := J (Fin g) R *ᵥ Pi.single k 1

private theorem sympForm_dualVec (u : SympIndex g → R) (k : SympIndex g) :
    sympForm u (dualVec k) = u k := by
  rw [sympForm, dualVec, mulVec_mulVec, omega_eq, Matrix.neg_mul, J_squared, neg_neg, one_mulVec,
    dotProduct_single_one]

/-- `Ψ` is nondegenerate (first argument). -/
private theorem eq_zero_of_sympForm_left {u : SympIndex g → R} (h : ∀ q, sympForm u q = 0) :
    u = 0 := by
  funext k
  rw [← sympForm_dualVec u k, h, Pi.zero_apply]

/-- `Ψ` is nondegenerate (second argument). -/
private theorem eq_zero_of_sympForm_right {u : SympIndex g → R} (h : ∀ q, sympForm q u = 0) :
    u = 0 :=
  eq_zero_of_sympForm_left fun q => by rw [sympForm_comm, h, neg_zero]

/-- A matrix that is skew for `Ψ` lies in `𝔰𝔭_{2g}`. -/
private theorem mem_sp_of_sympForm (A : Matrix (SympIndex g) (SympIndex g) R)
    (h : ∀ u v, sympForm (A *ᵥ u) v = -sympForm u (A *ᵥ v)) :
    A ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  have hA : Aᵀ * omegaMatrix g R = -(omegaMatrix g R * A) := by
    refine matrix_eq_of_dotProduct fun u v => ?_
    have h1 := sympForm_mulVec_mulVec A 1 u v
    have h2 := sympForm_mulVec_mulVec 1 A u v
    rw [one_mulVec, Matrix.mul_one] at h1
    rw [one_mulVec, transpose_one, Matrix.one_mul] at h2
    rw [← h1, h, h2, neg_mulVec, dotProduct_neg]
  have hJ : Aᵀ * J (Fin g) R = J (Fin g) R * -A := by
    rw [omega_eq, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hA
    rw [Matrix.mul_neg, ← hA, neg_neg]
  simpa [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using hJ

/-- Symplectic matrices preserve `Ψ`. -/
private theorem sympForm_symp {γ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ ∈ symplecticGroup (Fin g) R) (u v : SympIndex g → R) :
    sympForm (γ *ᵥ u) (γ *ᵥ v) = sympForm u v := by
  have h : γᵀ * omegaMatrix g R * γ = omegaMatrix g R := by
    rw [omega_eq, Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.mp hγ]
  rw [sympForm_mulVec_mulVec, h, sympForm]

/-- A matrix preserving `Ψ` is symplectic. -/
private theorem mem_symplecticGroup_of_sympForm {γ : Matrix (SympIndex g) (SympIndex g) R}
    (h : ∀ u v, sympForm (γ *ᵥ u) (γ *ᵥ v) = sympForm u v) : γ ∈ symplecticGroup (Fin g) R := by
  have hΩ : γᵀ * omegaMatrix g R * γ = omegaMatrix g R :=
    matrix_eq_of_dotProduct fun u v => by rw [← sympForm_mulVec_mulVec, h, sympForm]
  rw [omega_eq, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hΩ
  exact SymplecticGroup.mem_iff'.mpr hΩ

private theorem inv_mem_symp {γ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ ∈ symplecticGroup (Fin g) R) : γ⁻¹ ∈ symplecticGroup (Fin g) R := by
  have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) R).2
  rwa [SymplecticGroup.coe_inv'] at h

/-- The rank-one matrix `T_p : x ↦ Ψ(p, x) p`. -/
private def tMat (p : SympIndex g → R) : Matrix (SympIndex g) (SympIndex g) R :=
  vecMulVec p (p ᵥ* omegaMatrix g R)

private theorem tMat_mulVec (p x : SympIndex g → R) : tMat p *ᵥ x = sympForm p x • p := by
  ext i
  simp [tMat, vecMulVec_mulVec, sympForm, dotProduct_mulVec, mul_comm]

private theorem tMat_mem (p : SympIndex g → R) : tMat p ∈ LieAlgebra.Symplectic.sp (Fin g) R := by
  refine mem_sp_of_sympForm _ fun u v => ?_
  rw [tMat_mulVec, tMat_mulVec, sympForm_smul_left, sympForm_smul_right, sympForm_comm u p]
  ring

/-- `T_p` as an element of `𝔰𝔭_{2g}`. -/
private def tSp (p : SympIndex g → R) : LieAlgebra.Symplectic.sp (Fin g) R := ⟨tMat p, tMat_mem p⟩

private theorem tSp_mulVec (p x : SympIndex g → R) :
    ((tSp p : LieAlgebra.Symplectic.sp (Fin g) R) : Matrix (SympIndex g) (SympIndex g) R) *ᵥ x =
      sympForm p x • p :=
  tMat_mulVec p x

/-- An element `Y ∈ 𝔰𝔭_{2g}(ℤ)` with `ad(Y)² = 0` is zero. -/
private theorem sp_eq_zero_of_lie_lie {Y : LieAlgebra.Symplectic.sp (Fin g) ℤ}
    (h : ∀ Z : LieAlgebra.Symplectic.sp (Fin g) ℤ, ⁅Y, ⁅Y, Z⁆⁆ = 0) : Y = 0 := by
  -- `Ψ(p, [Y, [Y, T_p]] p) = -2 Ψ(p, Y p)²`, so `Ψ(p, Y p) = 0`.
  have hq : ∀ p, sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p) = 0 := by
    intro p
    have h0 := congrArg (fun Z : LieAlgebra.Symplectic.sp (Fin g) ℤ =>
      sympForm p ((Z : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p)) (h (tSp p))
    simp only [sp_lie_mulVec, tSp_mulVec, mulVec_sub, mulVec_smul, sympForm_sub_right,
      sympForm_smul_right, sympForm_self] at h0
    simp only [ZeroMemClass.coe_zero, zero_mulVec, sympForm_zero_right] at h0
    have h2 : (2 : ℤ) * (sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p) *
        sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p)) = 0 := by
      linear_combination -h0
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  -- Polarise: `Ψ(p, Y q) = 0` for all `p, q`.
  have hpq : ∀ p q, sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ q) = 0 := by
    intro p q
    have h1 := hq (p + q)
    rw [mulVec_add, sympForm_add_left, sympForm_add_right, sympForm_add_right, hq p, hq q] at h1
    have h2 : sympForm q ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p) =
        sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ q) := by
      rw [sympForm_comm, sympForm_sp, neg_neg]
    have h3 : (2 : ℤ) * sympForm p ((Y : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ q) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  apply Subtype.ext
  refine ext_iff_mulVec.mpr fun q => ?_
  simpa using eq_zero_of_sympForm_right fun p => hpq p q

/-- A matrix commuting with `𝔰𝔭_{2g}` is a scalar. -/
private theorem eq_smul_one_of_commute {C : Matrix (SympIndex g) (SympIndex g) R}
    (h : ∀ X : LieAlgebra.Symplectic.sp (Fin g) R,
      (X : Matrix (SympIndex g) (SympIndex g) R) * C = C * X)
    (k₀ : SympIndex g) : C = C k₀ k₀ • (1 : Matrix (SympIndex g) (SympIndex g) R) := by
  -- `T_p C = C T_p` reads `Ψ(p, C x) p = Ψ(p, x) C p`.
  have hT : ∀ p x, sympForm p (C *ᵥ x) • p = sympForm p x • (C *ᵥ p) := by
    intro p x
    have h1 := congrArg (· *ᵥ x) (h (tSp p))
    simpa only [← mulVec_mulVec, tSp_mulVec, mulVec_smul] using h1
  -- Off-diagonal entries vanish: take `p = eₖ` and `x = J eₖ`.
  have hoff : ∀ i k, i ≠ k → C i k = 0 := by
    intro i k hik
    have h1 := congrFun (hT (Pi.single k 1) (dualVec k)) i
    simpa [sympForm_dualVec, mulVec_single_one, hik] using h1.symm
  -- Diagonal entries agree: take `p = eₖ + eₗ` and `x = J eₖ`.
  have hdiag : ∀ k l, C k k = C l l := by
    intro k l
    by_cases hkl : k = l
    · rw [hkl]
    have h1 := hT (Pi.single k 1 + Pi.single l 1) (dualVec k)
    have hk := congrFun h1 k
    have hl := congrFun h1 l
    simp [sympForm_dualVec, mulVec_add, hkl, Ne.symm hkl, hoff k l hkl,
      hoff l k (Ne.symm hkl)] at hk hl
    linear_combination hl - hk
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hdiag i k₀]
  · simp [hij, hoff i j hij]

private theorem conj_mulVec_mulVec {γ₁ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ₁ ∈ symplecticGroup (Fin g) R) (Z : Matrix (SympIndex g) (SympIndex g) R)
    (q : SympIndex g → R) : (γ₁ * Z * γ₁⁻¹) *ᵥ (γ₁ *ᵥ q) = γ₁ *ᵥ (Z *ᵥ q) := by
  rw [mulVec_mulVec, Matrix.mul_assoc (γ₁ * Z),
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det hγ), Matrix.mul_one, ← mulVec_mulVec]

namespace JacobiLie

/-- `Ad γ₁` preserves `𝔰𝔭_{2g}` for `γ₁` symplectic. -/
theorem conj_mem_sp {γ₁ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ₁ ∈ symplecticGroup (Fin g) R) (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    γ₁ * (X : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹ ∈
      LieAlgebra.Symplectic.sp (Fin g) R := by
  have hdet := SymplecticGroup.symplectic_det hγ
  have hback : ∀ q : SympIndex g → R, γ₁ *ᵥ (γ₁⁻¹ *ᵥ q) = q := fun q => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine mem_sp_of_sympForm _ fun u v => ?_
  -- For `u = γ₁ u'`, `v = γ₁ v'`: `Ψ` is invariant under `γ₁` and `X` is skew for it.
  have key : ∀ u' v' : SympIndex g → R,
      sympForm ((γ₁ * (X : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹) *ᵥ (γ₁ *ᵥ u'))
          (γ₁ *ᵥ v') = -sympForm (γ₁ *ᵥ u')
          ((γ₁ * (X : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹) *ᵥ (γ₁ *ᵥ v')) :=
      fun u' v' => by
    rw [conj_mulVec_mulVec hγ, conj_mulVec_mulVec hγ, sympForm_symp hγ, sympForm_symp hγ,
      sympForm_sp]
  have h := key (γ₁⁻¹ *ᵥ u) (γ₁⁻¹ *ᵥ v)
  simp only [hback] at h
  exact h

/-- The map `diag(γ₁, ε₂ γ₁, …, ε_m γ₁)`. -/
noncomputable def blockAut {γ₁ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ₁ ∈ symplecticGroup (Fin g) R) (ε : Fin m → R) (x : JacobiLie g m R) :
    JacobiLie g m R :=
  ⟨⟨_, conj_mem_sp hγ x.sp⟩, x.wt, fun a => ε a • (γ₁ *ᵥ x.vec a), x.cen⟩

/-- The map `exp(ad ½ s) : x ↦ x - λ s`, `λ` the `w`-coefficient of `x`. -/
def centralShift (s : Fin m → R) (x : JacobiLie g m R) : JacobiLie g m R :=
  x - x.wt • ofCen s

/-- The map `exp(ad v) : x ↦ x + [v, x] + ½ [v, [v, x]]`. -/
def expAdMap (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) : JacobiLie g m R :=
  x + ⁅(ofVec v : JacobiLie g m R), x⁆ + halfAdSq v x


/-! ### Components of the generators -/

@[simp] private theorem sp_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    (ofSp X : JacobiLie g m R).sp = X := rfl
@[simp] private theorem wt_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    (ofSp X : JacobiLie g m R).wt = 0 := rfl
@[simp] private theorem vec_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    (ofSp X : JacobiLie g m R).vec = 0 := rfl
@[simp] private theorem cen_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    (ofSp X : JacobiLie g m R).cen = 0 := rfl
@[simp] private theorem sp_w : (w : JacobiLie g m R).sp = 0 := rfl
@[simp] private theorem wt_w : (w : JacobiLie g m R).wt = 1 := rfl
@[simp] private theorem vec_w : (w : JacobiLie g m R).vec = 0 := rfl
@[simp] private theorem cen_w : (w : JacobiLie g m R).cen = 0 := rfl
@[simp] private theorem sp_ofVec (u : Fin m → SympIndex g → R) :
    (ofVec u : JacobiLie g m R).sp = 0 := rfl
@[simp] private theorem wt_ofVec (u : Fin m → SympIndex g → R) :
    (ofVec u : JacobiLie g m R).wt = 0 := rfl
@[simp] private theorem vec_ofVec (u : Fin m → SympIndex g → R) :
    (ofVec u : JacobiLie g m R).vec = u := rfl
@[simp] private theorem cen_ofVec (u : Fin m → SympIndex g → R) :
    (ofVec u : JacobiLie g m R).cen = 0 := rfl
@[simp] private theorem sp_ofCen (ξ : Fin m → R) : (ofCen ξ : JacobiLie g m R).sp = 0 := rfl
@[simp] private theorem wt_ofCen (ξ : Fin m → R) : (ofCen ξ : JacobiLie g m R).wt = 0 := rfl
@[simp] private theorem vec_ofCen (ξ : Fin m → R) : (ofCen ξ : JacobiLie g m R).vec = 0 := rfl
@[simp] private theorem cen_ofCen (ξ : Fin m → R) : (ofCen ξ : JacobiLie g m R).cen = ξ := rfl

private theorem ofVec_add (u u' : Fin m → SympIndex g → R) :
    (ofVec (u + u') : JacobiLie g m R) = ofVec u + ofVec u' := by
  refine JacobiLie.ext ?_ ?_ ?_ ?_ <;> simp

private theorem ofVec_sub (u u' : Fin m → SympIndex g → R) :
    (ofVec (u - u') : JacobiLie g m R) = ofVec u - ofVec u' := by
  refine JacobiLie.ext ?_ ?_ ?_ ?_ <;> simp

private theorem ofVec_smul (c : R) (u : Fin m → SympIndex g → R) :
    (ofVec (c • u) : JacobiLie g m R) = c • ofVec u := by
  refine JacobiLie.ext ?_ ?_ ?_ ?_ <;> simp

/-- Every element is `X + λ w + v + ξ`. -/
private theorem eq_decomp (x : JacobiLie g m R) :
    x = ofSp x.sp + x.wt • w + ofVec x.vec + ofCen x.cen := by
  refine JacobiLie.ext ?_ ?_ ?_ ?_ <;> simp

private theorem lie_ofCen_right (x : JacobiLie g m R) (ξ : Fin m → R) :
    ⁅x, (ofCen ξ : JacobiLie g m R)⁆ = ofCen fun a => 2 * x.wt * ξ a := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_) <;>
    simp [lie_vec, lie_cen]

private theorem lie_w_left (x : JacobiLie g m R) :
    ⁅(w : JacobiLie g m R), x⁆ = ofVec x.vec + ofCen fun a => 2 * x.cen a := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_) <;>
    simp [lie_vec, lie_cen]

private theorem lie_w_ofVec (u : Fin m → SympIndex g → R) :
    ⁅(w : JacobiLie g m R), ofVec u⁆ = ofVec u := by
  rw [lie_w_left]
  refine JacobiLie.ext ?_ ?_ ?_ (funext fun a => ?_) <;> simp

private theorem lie_w_ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    ⁅(w : JacobiLie g m R), (ofSp X : JacobiLie g m R)⁆ = 0 := by
  rw [lie_w_left]
  refine JacobiLie.ext ?_ ?_ ?_ (funext fun a => ?_) <;> simp

private theorem lie_ofVec_ofVec (u u' : Fin m → SympIndex g → R) :
    ⁅(ofVec u : JacobiLie g m R), ofVec u'⁆ = ofCen fun a => 2 * sympForm (u a) (u' a) := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_) <;>
    simp [lie_vec, lie_cen]

private theorem lie_ofSp_ofVec (X : LieAlgebra.Symplectic.sp (Fin g) R)
    (u : Fin m → SympIndex g → R) :
    ⁅(ofSp X : JacobiLie g m R), ofVec u⁆ =
      ofVec fun a => (X : Matrix (SympIndex g) (SympIndex g) R) *ᵥ u a := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_) <;>
    simp [lie_vec, lie_cen]

/-! ### Components of the three kinds of maps -/

section Maps

variable {γ₁ : Matrix (SympIndex g) (SympIndex g) R} (hγ : γ₁ ∈ symplecticGroup (Fin g) R)
  (ε : Fin m → R) (v : Fin m → SympIndex g → R) (s : Fin m → R)

private theorem blockAut_sp_coe (x : JacobiLie g m R) :
    ((blockAut hγ ε x).sp : Matrix (SympIndex g) (SympIndex g) R) = γ₁ * x.sp * γ₁⁻¹ := rfl
private theorem blockAut_wt (x : JacobiLie g m R) : (blockAut hγ ε x).wt = x.wt := rfl
private theorem blockAut_vec (x : JacobiLie g m R) (a : Fin m) :
    (blockAut hγ ε x).vec a = ε a • (γ₁ *ᵥ x.vec a) := rfl
private theorem blockAut_cen (x : JacobiLie g m R) : (blockAut hγ ε x).cen = x.cen := rfl

@[simp] private theorem centralShift_sp (x : JacobiLie g m R) :
    (centralShift s x).sp = x.sp := by
  simp [centralShift]
@[simp] private theorem centralShift_wt (x : JacobiLie g m R) :
    (centralShift s x).wt = x.wt := by
  simp [centralShift]
@[simp] private theorem centralShift_vec (x : JacobiLie g m R) :
    (centralShift s x).vec = x.vec := by
  simp [centralShift]
private theorem centralShift_cen (x : JacobiLie g m R) (a : Fin m) :
    (centralShift s x).cen a = x.cen a - x.wt * s a := by
  simp [centralShift]

@[simp] private theorem expAdMap_sp (x : JacobiLie g m R) : (expAdMap v x).sp = x.sp := by
  simp [expAdMap, halfAdSq]
@[simp] private theorem expAdMap_wt (x : JacobiLie g m R) : (expAdMap v x).wt = x.wt := by
  simp [expAdMap, halfAdSq]
private theorem expAdMap_vec (x : JacobiLie g m R) (a : Fin m) :
    (expAdMap v x).vec a = x.vec a - (x.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a -
      x.wt • v a := by
  simp [expAdMap, halfAdSq, lie_vec]
  abel
private theorem expAdMap_cen (x : JacobiLie g m R) (a : Fin m) :
    (expAdMap v x).cen a = x.cen a + 2 * sympForm (v a) (x.vec a) -
      sympForm (v a) ((x.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a) := by
  simp [expAdMap, halfAdSq, lie_cen]
  ring

/-- The components of `exp(ad ½ s) ∘ exp(ad v) ∘ diag(γ₁, ε γ₁)`. -/
private theorem comp_sp_coe (x : JacobiLie g m R) :
    ((centralShift s (expAdMap v (blockAut hγ ε x))).sp :
      Matrix (SympIndex g) (SympIndex g) R) = γ₁ * x.sp * γ₁⁻¹ := by
  rw [centralShift_sp, expAdMap_sp, blockAut_sp_coe]

private theorem comp_wt (x : JacobiLie g m R) :
    (centralShift s (expAdMap v (blockAut hγ ε x))).wt = x.wt := by
  rw [centralShift_wt, expAdMap_wt, blockAut_wt]

private theorem comp_vec (x : JacobiLie g m R) (a : Fin m) :
    (centralShift s (expAdMap v (blockAut hγ ε x))).vec a =
      ε a • (γ₁ *ᵥ x.vec a) - (γ₁ * (x.sp : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹) *ᵥ v a -
        x.wt • v a := by
  rw [centralShift_vec, expAdMap_vec, blockAut_vec, blockAut_wt, blockAut_sp_coe]

private theorem comp_cen (x : JacobiLie g m R) (a : Fin m) :
    (centralShift s (expAdMap v (blockAut hγ ε x))).cen a =
      x.cen a + 2 * sympForm (v a) (ε a • (γ₁ *ᵥ x.vec a)) -
        sympForm (v a) ((γ₁ * (x.sp : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹) *ᵥ v a) -
          x.wt * s a := by
  rw [centralShift_cen, expAdMap_cen, expAdMap_wt, blockAut_cen, blockAut_vec, blockAut_wt,
    blockAut_sp_coe]

end Maps

/-! ### `diag(γ₁, ε γ₁)` and `exp(ad ½ s)` are automorphisms -/

section BlockAut

variable {γ₁ : Matrix (SympIndex g) (SympIndex g) R} (hγ : γ₁ ∈ symplecticGroup (Fin g) R)
  {ε : Fin m → R}

private theorem blockAut_add (ε : Fin m → R) (x y : JacobiLie g m R) :
    blockAut hγ ε (x + y) = blockAut hγ ε x + blockAut hγ ε y := by
  refine JacobiLie.ext (Subtype.ext ?_) rfl (funext fun a => ?_) rfl
  · change γ₁ * ((x + y).sp : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹ =
      γ₁ * x.sp * γ₁⁻¹ + γ₁ * y.sp * γ₁⁻¹
    rw [add_sp, sp_coe_add, Matrix.mul_add, Matrix.add_mul]
  · simp only [blockAut_vec, add_vec, Pi.add_apply, mulVec_add, smul_add]

private theorem blockAut_smul (ε : Fin m → R) (c : R) (x : JacobiLie g m R) :
    blockAut hγ ε (c • x) = c • blockAut hγ ε x := by
  refine JacobiLie.ext (Subtype.ext ?_) rfl (funext fun a => ?_) rfl
  · change γ₁ * ((c • x).sp : Matrix (SympIndex g) (SympIndex g) R) * γ₁⁻¹ =
      c • (γ₁ * x.sp * γ₁⁻¹)
    rw [smul_sp, sp_coe_smul, Matrix.mul_smul, Matrix.smul_mul]
  · simp only [blockAut_vec, smul_vec, Pi.smul_apply, mulVec_smul, smul_comm c (ε a)]

private theorem blockAut_lie (hε : ∀ a, ε a * ε a = 1) (x y : JacobiLie g m R) :
    blockAut hγ ε ⁅x, y⁆ = ⁅blockAut hγ ε x, blockAut hγ ε y⁆ := by
  have hc : ∀ Z : Matrix (SympIndex g) (SympIndex g) R, γ₁⁻¹ * (γ₁ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hγ), Matrix.one_mul]
  refine JacobiLie.ext (Subtype.ext ?_) rfl (funext fun a => ?_) (funext fun a => ?_)
  · simp only [blockAut_sp_coe, lie_sp, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc, hc]
  · simp only [blockAut_vec, lie_vec, blockAut_sp_coe, blockAut_wt, mulVec_smul,
      conj_mulVec_mulVec hγ, mulVec_sub, mulVec_add]
    module
  · simp only [blockAut_cen, lie_cen, blockAut_wt, blockAut_vec, sympForm_smul_left,
      sympForm_smul_right, sympForm_symp hγ]
    linear_combination (-2 * sympForm (x.vec a) (y.vec a)) * hε a

private theorem blockAut_inv_blockAut (hε : ∀ a, ε a * ε a = 1) (x : JacobiLie g m R) :
    blockAut (inv_mem_symp hγ) ε (blockAut hγ ε x) = x := by
  have hdet := SymplecticGroup.symplectic_det hγ
  have hc : ∀ Z : Matrix (SympIndex g) (SympIndex g) R, γ₁⁻¹ * (γ₁ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine JacobiLie.ext (Subtype.ext ?_) rfl (funext fun a => ?_) rfl
  · simp only [blockAut_sp_coe, nonsing_inv_nonsing_inv _ hdet, Matrix.mul_assoc, hc,
      nonsing_inv_mul _ hdet, Matrix.mul_one]
  · simp only [blockAut_vec, mulVec_smul, smul_smul, mulVec_mulVec, nonsing_inv_mul _ hdet,
      one_mulVec, hε a, one_smul]

private theorem blockAut_blockAut_inv (hε : ∀ a, ε a * ε a = 1) (x : JacobiLie g m R) :
    blockAut hγ ε (blockAut (inv_mem_symp hγ) ε x) = x := by
  have hdet := SymplecticGroup.symplectic_det hγ
  have hc : ∀ Z : Matrix (SympIndex g) (SympIndex g) R, γ₁ * (γ₁⁻¹ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  refine JacobiLie.ext (Subtype.ext ?_) rfl (funext fun a => ?_) rfl
  · simp only [blockAut_sp_coe, nonsing_inv_nonsing_inv _ hdet, Matrix.mul_assoc, hc,
      mul_nonsing_inv _ hdet, Matrix.mul_one]
  · simp only [blockAut_vec, mulVec_smul, smul_smul, mulVec_mulVec, mul_nonsing_inv _ hdet,
      one_mulVec, hε a, one_smul]

/-- `diag(γ₁, ε γ₁)` as a Lie algebra automorphism. -/
private noncomputable def blockAutEquiv (hε : ∀ a, ε a * ε a = 1) :
    JacobiLie g m R ≃ₗ⁅R⁆ JacobiLie g m R where
  toFun := blockAut hγ ε
  map_add' := blockAut_add hγ ε
  map_smul' := blockAut_smul hγ ε
  map_lie' := fun {x y} => blockAut_lie hγ hε x y
  invFun := blockAut (inv_mem_symp hγ) ε
  left_inv := blockAut_inv_blockAut hγ hε
  right_inv := blockAut_blockAut_inv hγ hε

end BlockAut

private theorem centralShift_add (s : Fin m → R) (x y : JacobiLie g m R) :
    centralShift s (x + y) = centralShift s x + centralShift s y := by
  simp only [centralShift, add_wt, add_smul]
  abel

private theorem centralShift_smul (s : Fin m → R) (c : R) (x : JacobiLie g m R) :
    centralShift s (c • x) = c • centralShift s x := by
  simp only [centralShift, smul_wt, smul_eq_mul, mul_smul, smul_sub]

private theorem centralShift_lie (s : Fin m → R) (x y : JacobiLie g m R) :
    centralShift s ⁅x, y⁆ = ⁅centralShift s x, centralShift s y⁆ := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_)
  · simp
  · simp
  · simp [lie_vec]
  · simp only [centralShift_cen, lie_cen, centralShift_wt, centralShift_vec, lie_wt]
    ring

private theorem centralShift_neg_centralShift (s : Fin m → R) (x : JacobiLie g m R) :
    centralShift (-s) (centralShift s x) = x := by
  refine JacobiLie.ext ?_ ?_ ?_ (funext fun a => ?_)
  · simp
  · simp
  · simp
  · simp only [centralShift_cen, centralShift_wt, Pi.neg_apply]
    ring

/-- `exp(ad ½ s)` as a Lie algebra automorphism. -/
private def centralShiftEquiv (s : Fin m → R) : JacobiLie g m R ≃ₗ⁅R⁆ JacobiLie g m R where
  toFun := centralShift s
  map_add' := centralShift_add s
  map_smul' := centralShift_smul s
  map_lie' := fun {x y} => centralShift_lie s x y
  invFun := centralShift (-s)
  left_inv := centralShift_neg_centralShift s
  right_inv x := by
    have h := centralShift_neg_centralShift (-s) x
    rwa [neg_neg] at h


/-- The three kinds of maps are automorphisms when `γ₁` is symplectic and `ε_a² = 1`. -/
theorem exists_lieEquiv_of_parameters {γ₁ : Matrix (SympIndex g) (SympIndex g) R}
    (hγ : γ₁ ∈ symplecticGroup (Fin g) R) {ε : Fin m → R} (hε : ∀ a, ε a * ε a = 1)
    (v : Fin m → SympIndex g → R) (s : Fin m → R) :
    ∃ e : JacobiLie g m R ≃ₗ⁅R⁆ JacobiLie g m R,
      ∀ x, e x = centralShift s (expAdMap v (blockAut hγ ε x)) := by
  obtain ⟨e, he, -⟩ := exists_expAd (g := g) (m := m) (R := R) v
  refine ⟨(blockAutEquiv hγ hε).trans (e.trans (centralShiftEquiv s)), fun x => ?_⟩
  rw [LieEquiv.trans_apply, LieEquiv.trans_apply, he]
  rfl

/-! ### Automorphisms of the lattice that fix the centre -/

private theorem equiv_map_lie (ψ : JacobiLie g m R ≃ₗ⁅R⁆ JacobiLie g m R)
    (x y : JacobiLie g m R) : ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆ :=
  ψ.toLieHom.map_lie x y

/-- The `a`-th diagonal block of `ψ` on `𝔤₁`, as a linear map. -/
private def blockLin (ψ : JacobiLie g m ℤ ≃ₗ⁅ℤ⁆ JacobiLie g m ℤ) (a : Fin m) :
    (SympIndex g → ℤ) →ₗ[ℤ] SympIndex g → ℤ where
  toFun p := (ψ (ofVec (Pi.single a p))).vec a
  map_add' p q := by
    simp only [Pi.single_add, ofVec_add, map_add, add_vec, Pi.add_apply]
  map_smul' c p := by
    simp only [Pi.single_smul, ofVec_smul, map_smul, smul_vec, Pi.smul_apply, RingHom.id_apply]

/-- The matrix of the `a`-th diagonal block. -/
private noncomputable def blockMat (ψ : JacobiLie g m ℤ ≃ₗ⁅ℤ⁆ JacobiLie g m ℤ) (a : Fin m) :
    Matrix (SympIndex g) (SympIndex g) ℤ :=
  LinearMap.toMatrix' (blockLin ψ a)

/-- The sign of the block `a` relative to the block `a₀`. -/
private noncomputable def blockSign (ψ : JacobiLie g m ℤ ≃ₗ⁅ℤ⁆ JacobiLie g m ℤ) (a₀ a : Fin m)
    (k₀ : SympIndex g) : ℤ :=
  ((blockMat ψ a₀)⁻¹ * blockMat ψ a) k₀ k₀

section FixCentre

variable {ψ : JacobiLie g m ℤ ≃ₗ⁅ℤ⁆ JacobiLie g m ℤ}

/-- `ψ` keeps the `w`-coefficient, since `[x, z̃] = 2 λ z̃`. -/
private theorem wt_map (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (x : JacobiLie g m ℤ) :
    (ψ x).wt = x.wt := by
  have h := congrArg (fun y : JacobiLie g m ℤ => y.cen ⟨0, hm⟩) (equiv_map_lie ψ x (ofCen 1))
  simp only [lie_ofCen_right, hψ, cen_ofCen, Pi.one_apply, mul_one] at h
  linarith

/-- `ψ(𝔤₁)` has no `𝔰𝔭_{2g}`-component: `ad(ψ v)²` takes values in `𝔤₂`. -/
private theorem sp_map_ofVec (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (u : Fin m → SympIndex g → ℤ) : (ψ (ofVec u)).sp = 0 := by
  refine sp_eq_zero_of_lie_lie fun Z => ?_
  obtain ⟨z, hz⟩ : ∃ z, ψ z = ofSp Z := ⟨ψ.symm (ofSp Z), ψ.apply_symm_apply _⟩
  have key : ⁅ψ (ofVec u), ⁅ψ (ofVec u), ψ z⁆⁆ = (2 : ℤ) • ψ (halfAdSq u z) := by
    rw [← map_smul, two_smul_halfAdSq, equiv_map_lie, equiv_map_lie]
  rw [hz, halfAdSq, hψ] at key
  simpa using congrArg JacobiLie.sp key

/-- The `𝔰𝔭_{2g}`-component of `ψ(w)` commutes with `𝔰𝔭_{2g}`, hence vanishes. -/
private theorem sp_map_w (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) : (ψ w).sp = 0 := by
  refine sp_eq_zero_of_lie_lie fun Z => ?_
  obtain ⟨z, hz⟩ : ∃ z, ψ z = ofSp Z := ⟨ψ.symm (ofSp Z), ψ.apply_symm_apply _⟩
  have key := congrArg JacobiLie.sp (equiv_map_lie ψ w z)
  rw [lie_w_left, map_add, hψ, add_sp, sp_map_ofVec hψ, hz, lie_sp, sp_ofCen, add_zero,
    sp_ofSp] at key
  rw [← key, lie_zero]

private theorem map_ofVec (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (u : Fin m → SympIndex g → ℤ) :
    ψ (ofVec u) = ofVec (ψ (ofVec u)).vec + ofCen (ψ (ofVec u)).cen := by
  have h1 := sp_map_ofVec hψ u
  have h2 := wt_map hm hψ (ofVec u)
  refine JacobiLie.ext ?_ ?_ ?_ ?_ <;> simp [h1, h2]

/-- On `𝔤₁` modulo `𝔤₂`, `ψ` preserves each form `Ψ(u_a, u'_a)`. -/
private theorem sympForm_map_ofVec (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (u u' : Fin m → SympIndex g → ℤ) (a : Fin m) :
    sympForm ((ψ (ofVec u)).vec a) ((ψ (ofVec u')).vec a) = sympForm (u a) (u' a) := by
  have h := congrArg (fun y : JacobiLie g m ℤ => y.cen a) (equiv_map_lie ψ (ofVec u) (ofVec u'))
  simp only [lie_ofVec_ofVec, hψ, cen_ofCen, lie_cen, wt_map hm hψ, wt_ofVec, mul_zero,
    zero_mul, sub_zero, zero_add] at h
  linarith

private theorem symm_fix (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (ξ : Fin m → ℤ) :
    ψ.symm (ofCen ξ) = ofCen ξ := by
  rw [LieEquiv.symm_apply_eq, hψ]

/-- On `𝔤₁` modulo `𝔤₂`, `ψ` is onto. -/
private theorem map_ofVec_symm (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (q : Fin m → SympIndex g → ℤ) : (ψ (ofVec (ψ.symm (ofVec q)).vec)).vec = q := by
  have h := congrArg (fun y => (ψ y).vec) (map_ofVec hm (symm_fix hψ) q)
  simp only [LieEquiv.apply_symm_apply, map_add, hψ, add_vec, vec_ofCen, vec_ofVec,
    add_zero] at h
  exact h.symm

/-- `ψ` is block-diagonal on `𝔤₁` modulo `𝔤₂`: the radical of the `a`-th form is the sum of the
other copies. -/
private theorem map_ofVec_block (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (u : Fin m → SympIndex g → ℤ) (a : Fin m) :
    (ψ (ofVec u)).vec a = (ψ (ofVec (Pi.single a (u a)))).vec a := by
  have hlin : (ψ (ofVec u)).vec a - (ψ (ofVec (Pi.single a (u a)))).vec a =
      (ψ (ofVec (u - Pi.single a (u a)))).vec a := by
    rw [ofVec_sub, map_sub, sub_vec, Pi.sub_apply]
  rw [← sub_eq_zero, hlin]
  refine eq_zero_of_sympForm_left fun q => ?_
  have hq := congrFun (map_ofVec_symm hm hψ (Pi.single a q)) a
  rw [Pi.single_eq_same] at hq
  rw [← hq, sympForm_map_ofVec hm hψ, Pi.sub_apply, Pi.single_eq_same, sub_self,
    sympForm_zero_left]

private theorem blockMat_mulVec (a : Fin m) (p : SympIndex g → ℤ) :
    blockMat ψ a *ᵥ p = (ψ (ofVec (Pi.single a p))).vec a :=
  LinearMap.toMatrix'_mulVec _ _

private theorem sympForm_blockMat (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a : Fin m)
    (p q : SympIndex g → ℤ) :
    sympForm (blockMat ψ a *ᵥ p) (blockMat ψ a *ᵥ q) = sympForm p q := by
  rw [blockMat_mulVec, blockMat_mulVec, sympForm_map_ofVec hm hψ, Pi.single_eq_same,
    Pi.single_eq_same]

private theorem blockMat_mem (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a : Fin m) :
    blockMat ψ a ∈ symplecticGroup (Fin g) ℤ :=
  mem_symplecticGroup_of_sympForm (sympForm_blockMat hm hψ a)

/-- Each block intertwines `X` with the `𝔰𝔭_{2g}`-component of `ψ(X)`. -/
private theorem blockMat_intertwine (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a : Fin m)
    (X : LieAlgebra.Symplectic.sp (Fin g) ℤ) :
    ((ψ (ofSp X)).sp : Matrix (SympIndex g) (SympIndex g) ℤ) * blockMat ψ a =
      blockMat ψ a * X := by
  refine ext_iff_mulVec.mpr fun p => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, blockMat_mulVec, blockMat_mulVec]
  have hs : (fun b => (X : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ
      (Pi.single a p : Fin m → SympIndex g → ℤ) b) =
      Pi.single a ((X : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ p) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  have h := congrArg (fun y : JacobiLie g m ℤ => y.vec a)
    (equiv_map_lie ψ (ofSp X) (ofVec (Pi.single a p)))
  simp only [lie_ofSp_ofVec, hs, lie_vec, sp_map_ofVec hψ, wt_map hm hψ, wt_ofSp, wt_ofVec,
    ZeroMemClass.coe_zero, zero_mulVec, zero_smul, sub_zero, add_zero] at h
  exact h.symm

/-- `ψ(X)` for `X ∈ 𝔰𝔭_{2g}`: the `𝔤₁`-component is forced by `[ψ w, ψ X] = 0`. -/
private theorem vec_map_ofSp (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (X : LieAlgebra.Symplectic.sp (Fin g) ℤ) (a : Fin m) :
    (ψ (ofSp X)).vec a =
      ((ψ (ofSp X)).sp : Matrix (SympIndex g) (SympIndex g) ℤ) *ᵥ (ψ w).vec a := by
  have h := congrArg (fun y : JacobiLie g m ℤ => y.vec a) (equiv_map_lie ψ w (ofSp X))
  simp only [lie_w_ofSp, map_zero, zero_vec, Pi.zero_apply, lie_vec, sp_map_w hψ,
    wt_map hm hψ, wt_w, wt_ofSp, ZeroMemClass.coe_zero, zero_mulVec, one_smul, zero_smul,
    sub_zero, zero_sub] at h
  linear_combination -h

/-- `ψ(X)` for `X ∈ 𝔰𝔭_{2g}`: the `𝔤₂`-component is forced by `[ψ w, ψ X] = 0`. -/
private theorem cen_map_ofSp (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (X : LieAlgebra.Symplectic.sp (Fin g) ℤ) (a : Fin m) :
    (ψ (ofSp X)).cen a = -sympForm ((ψ w).vec a) ((ψ (ofSp X)).vec a) := by
  have h := congrArg (fun y : JacobiLie g m ℤ => y.cen a) (equiv_map_lie ψ w (ofSp X))
  simp only [lie_w_ofSp, map_zero, zero_cen, Pi.zero_apply, lie_cen, wt_map hm hψ, wt_w,
    wt_ofSp, mul_one, mul_zero, zero_mul, sub_zero] at h
  linarith

/-- `ψ(v)` for `v ∈ 𝔤₁`: the `𝔤₂`-component is forced by `[ψ w, ψ v] = ψ v`. -/
private theorem cen_map_ofVec (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (u : Fin m → SympIndex g → ℤ) (a : Fin m) :
    (ψ (ofVec u)).cen a = -2 * sympForm ((ψ w).vec a) ((ψ (ofVec u)).vec a) := by
  have h := congrArg (fun y : JacobiLie g m ℤ => y.cen a) (equiv_map_lie ψ w (ofVec u))
  simp only [lie_w_ofVec, lie_cen, wt_map hm hψ, wt_w, wt_ofVec, mul_one, mul_zero, zero_mul,
    sub_zero] at h
  linarith

/-- `M_{a₀}⁻¹ M_a` commutes with `𝔰𝔭_{2g}`. -/
private theorem blockMat_commute (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a₀ a : Fin m)
    (X : LieAlgebra.Symplectic.sp (Fin g) ℤ) :
    (X : Matrix (SympIndex g) (SympIndex g) ℤ) * ((blockMat ψ a₀)⁻¹ * blockMat ψ a) =
      (blockMat ψ a₀)⁻¹ * blockMat ψ a * X := by
  have hdet := SymplecticGroup.symplectic_det (blockMat_mem hm hψ a₀)
  have hX : (X : Matrix (SympIndex g) (SympIndex g) ℤ) = (blockMat ψ a₀)⁻¹ *
      (((ψ (ofSp X)).sp : Matrix (SympIndex g) (SympIndex g) ℤ) * blockMat ψ a₀) := by
    rw [blockMat_intertwine hm hψ, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  conv_lhs => rw [hX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockMat ψ a₀) (blockMat ψ a₀)⁻¹, mul_nonsing_inv _ hdet,
    Matrix.one_mul, blockMat_intertwine hm hψ]

/-- All blocks are `±` the block `a₀`. -/
private theorem blockMat_eq_smul (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a₀ a : Fin m)
    (k₀ : SympIndex g) : blockMat ψ a = blockSign ψ a₀ a k₀ • blockMat ψ a₀ := by
  have hdet := SymplecticGroup.symplectic_det (blockMat_mem hm hψ a₀)
  have hC := eq_smul_one_of_commute (blockMat_commute hm hψ a₀ a) k₀
  calc blockMat ψ a = blockMat ψ a₀ * ((blockMat ψ a₀)⁻¹ * blockMat ψ a) := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = blockSign ψ a₀ a k₀ • blockMat ψ a₀ := by
        rw [blockSign]
        conv_lhs => rw [hC]
        rw [Matrix.mul_smul, Matrix.mul_one]

private theorem blockSign_self (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ) (a₀ : Fin m)
    (k₀ : SympIndex g) : blockSign ψ a₀ a₀ k₀ = 1 := by
  rw [blockSign, nonsing_inv_mul _ (SymplecticGroup.symplectic_det (blockMat_mem hm hψ a₀)),
    one_apply_eq]

private theorem blockSign_mul_self (hm : 1 ≤ m) (hψ : ∀ ξ, ψ (ofCen ξ) = ofCen ξ)
    (a₀ a : Fin m) (k₀ : SympIndex g) : blockSign ψ a₀ a k₀ * blockSign ψ a₀ a k₀ = 1 := by
  have h := sympForm_blockMat hm hψ a (Pi.single k₀ 1) (dualVec k₀)
  rw [blockMat_eq_smul hm hψ a₀ a k₀, smul_mulVec, smul_mulVec, sympForm_smul_left,
    sympForm_smul_right, sympForm_blockMat hm hψ a₀, sympForm_dualVec, Pi.single_eq_same] at h
  linear_combination h

end FixCentre

/-- **The automorphisms fixing the centre.** For `g, m ≥ 1`, a Lie automorphism of the lattice over
`ℤ` fixes `𝔤₂` pointwise if and only if it is `exp(ad ½ s) ∘ exp(ad v) ∘ diag(γ₁, ε₂ γ₁, …)` with
`γ₁ ∈ Sp_{2g}(ℤ)`, `ε_a = ±1` and `ε₁ = 1`. -/
theorem fixesCenter_iff (hg : 1 ≤ g) (hm : 1 ≤ m) (φ : JacobiLie g m ℤ ≃ₗ⁅ℤ⁆ JacobiLie g m ℤ) :
    (∀ ξ : Fin m → ℤ, φ (ofCen ξ) = ofCen ξ) ↔
      ∃ γ₁ : Matrix (SympIndex g) (SympIndex g) ℤ, ∃ hγ : γ₁ ∈ symplecticGroup (Fin g) ℤ,
        ∃ ε : Fin m → ℤ, (∀ a, ε a = 1 ∨ ε a = -1) ∧ ε ⟨0, hm⟩ = 1 ∧
        ∃ (v : Fin m → SympIndex g → ℤ) (s : Fin m → ℤ),
          ∀ x, φ x = centralShift s (expAdMap v (blockAut hγ ε x)) := by
  constructor
  · intro hφ
    -- `γ₁` is the first diagonal block of `φ` on `𝔤₁`, `ε_a` the sign of the `a`-th block.
    have hγ := blockMat_mem hm hφ ⟨0, hm⟩
    have hdet := SymplecticGroup.symplectic_det hγ
    have hεsq : ∀ a, blockSign φ ⟨0, hm⟩ a (Sum.inl ⟨0, hg⟩) *
        blockSign φ ⟨0, hm⟩ a (Sum.inl ⟨0, hg⟩) = 1 := fun a =>
      blockSign_mul_self hm hφ _ a _
    refine ⟨blockMat φ ⟨0, hm⟩, hγ, fun a => blockSign φ ⟨0, hm⟩ a (Sum.inl ⟨0, hg⟩),
      fun a => mul_self_eq_one_iff.mp (hεsq a), blockSign_self hm hφ _ _, -(φ w).vec,
      -(φ w).cen, ?_⟩
    obtain ⟨e, he⟩ := exists_lieEquiv_of_parameters hγ hεsq (-(φ w).vec) (-(φ w).cen)
    suffices hF : ∀ x, φ x = e x from fun x => (hF x).trans (he x)
    have hθ : ∀ X : LieAlgebra.Symplectic.sp (Fin g) ℤ,
        ((φ (ofSp X)).sp : Matrix (SympIndex g) (SympIndex g) ℤ) =
          blockMat φ ⟨0, hm⟩ * X * (blockMat φ ⟨0, hm⟩)⁻¹ := fun X => by
      rw [← blockMat_intertwine hm hφ ⟨0, hm⟩ X, Matrix.mul_assoc, mul_nonsing_inv _ hdet,
        Matrix.mul_one]
    have hvec : ∀ u a, (φ (ofVec u)).vec a =
        blockSign φ ⟨0, hm⟩ a (Sum.inl ⟨0, hg⟩) • (blockMat φ ⟨0, hm⟩ *ᵥ u a) := fun u a => by
      rw [map_ofVec_block hm hφ, ← blockMat_mulVec, blockMat_eq_smul hm hφ ⟨0, hm⟩ a
        (Sum.inl ⟨0, hg⟩), smul_mulVec]
    -- `φ` and `e` agree on the generators `𝔤₂`, `w`, `𝔤₁` and `𝔰𝔭_{2g}`.
    have h_cen : ∀ ξ, φ (ofCen ξ) = e (ofCen ξ) := fun ξ => by
      rw [he, hφ]
      refine JacobiLie.ext (Subtype.ext ?_) ?_ (funext fun a => ?_) (funext fun a => ?_)
      · rw [comp_sp_coe]
        simp
      · rw [comp_wt]
      · rw [comp_vec]
        simp
      · rw [comp_cen]
        simp
    have h_w : φ w = e w := by
      rw [he]
      refine JacobiLie.ext (Subtype.ext ?_) ?_ (funext fun a => ?_) (funext fun a => ?_)
      · rw [comp_sp_coe, sp_map_w hφ]
        simp
      · rw [comp_wt, wt_map hm hφ]
      · rw [comp_vec]
        simp
      · rw [comp_cen]
        simp
    have h_vec : ∀ u, φ (ofVec u) = e (ofVec u) := fun u => by
      rw [he]
      refine JacobiLie.ext (Subtype.ext ?_) ?_ (funext fun a => ?_) (funext fun a => ?_)
      · rw [comp_sp_coe, sp_map_ofVec hφ]
        simp
      · rw [comp_wt, wt_map hm hφ]
      · rw [comp_vec, hvec]
        simp
      · rw [comp_cen, cen_map_ofVec hm hφ, hvec]
        simp [sympForm_neg_left']
    have h_sp : ∀ X, φ (ofSp X) = e (ofSp X) := fun X => by
      rw [he]
      refine JacobiLie.ext (Subtype.ext ?_) ?_ (funext fun a => ?_) (funext fun a => ?_)
      · rw [comp_sp_coe, hθ, sp_ofSp]
      · rw [comp_wt, wt_map hm hφ]
      · rw [comp_vec, vec_map_ofSp hm hφ, hθ]
        simp [mulVec_neg]
      · rw [comp_cen, cen_map_ofSp hm hφ, vec_map_ofSp hm hφ, hθ]
        simp [sympForm_neg_left', sympForm_neg_right', mulVec_neg]
    intro x
    calc φ x = φ (ofSp x.sp + x.wt • w + ofVec x.vec + ofCen x.cen) := congrArg φ (eq_decomp x)
      _ = e (ofSp x.sp + x.wt • w + ofVec x.vec + ofCen x.cen) := by
        simp only [map_add, map_smul, h_sp, h_w, h_vec, h_cen]
      _ = e x := congrArg e (eq_decomp x).symm
  · rintro ⟨γ₁, hγ, ε, -, -, v, s, hφ⟩ ξ
    rw [hφ]
    refine JacobiLie.ext (Subtype.ext ?_) ?_ (funext fun a => ?_) (funext fun a => ?_)
    · rw [comp_sp_coe]
      simp
    · rw [comp_wt]
    · rw [comp_vec]
      simp
    · rw [comp_cen]
      simp

/-- The congruence statement with the normalisation `ε ⟨0, hm⟩ = 1` of `fixesCenter_iff`. Without
it the statement below fails: `γ₁ = -1`, `ε = -1`, `v = 0`, `s = 0` gives the identity map. -/
private theorem parameters_of_congr_of_eps (hg : 1 ≤ g) (hm : 1 ≤ m) {N : ℕ} (hN : 3 ≤ N)
    {γ₁ : Matrix (SympIndex g) (SympIndex g) ℤ} (hγ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    {ε : Fin m → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hε₁ : ε ⟨0, hm⟩ = 1)
    (v : Fin m → SympIndex g → ℤ) (s : Fin m → ℤ)
    (hcongr : ∀ x : JacobiLie g m ℤ, ∃ y : JacobiLie g m ℤ,
      centralShift s (expAdMap v (blockAut hγ ε x)) - x = (N : ℤ) • y) :
    γ₁.map (Int.castRingHom (ZMod N)) = 1 ∧ (∀ a, ε a = 1) ∧
      (∀ a i, (N : ℤ) ∣ v a i) ∧ ∀ a, (N : ℤ) ∣ s a := by
  -- At `w` the map is `w ↦ w - v - s`.
  obtain ⟨y, hy⟩ := hcongr w
  have hv : ∀ a i, (N : ℤ) ∣ v a i := fun a i => by
    have h := congrFun (congrFun (congrArg JacobiLie.vec hy) a) i
    rw [sub_vec, Pi.sub_apply, comp_vec, smul_vec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp at h
    exact ⟨-y.vec a i, by linarith⟩
  have hs : ∀ a, (N : ℤ) ∣ s a := fun a => by
    have h := congrFun (congrArg JacobiLie.cen hy) a
    rw [sub_cen, Pi.sub_apply, comp_cen, smul_cen, Pi.smul_apply, smul_eq_mul] at h
    simp at h
    exact ⟨-y.cen a, by linarith⟩
  -- At `e_j` in the `a`-th copy of `𝔤₁` the map is `e_j ↦ ε_a γ₁ e_j + (central)`.
  have hcol : ∀ a i j, (N : ℤ) ∣ ε a * γ₁ i j - (1 : Matrix (SympIndex g) (SympIndex g) ℤ) i j := by
    intro a i j
    obtain ⟨y, hy⟩ := hcongr (ofVec (Pi.single a (Pi.single j 1)))
    have h := congrFun (congrFun (congrArg JacobiLie.vec hy) a) i
    rw [sub_vec, Pi.sub_apply, comp_vec, smul_vec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp [Pi.single_apply] at h
    rw [Matrix.one_apply]
    exact ⟨y.vec a i, by linarith⟩
  have hγ1 : γ₁.map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    have h := hcol ⟨0, hm⟩ i j
    rw [hε₁, one_mul] at h
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h
    rw [Int.cast_sub, sub_eq_zero] at h'
    change ((γ₁ i j : ℤ) : ZMod N) = (1 : Matrix (SympIndex g) (SympIndex g) (ZMod N)) i j
    rw [h', Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨hγ1, fun a => ?_, hv, hs⟩
  -- `ε_a = -1` would give `γ₁ ≡ -1`, so `N ∣ 2`.
  rcases hε a with h1 | h1
  · exact h1
  exfalso
  have h2 := hcol a (Sum.inl ⟨0, hg⟩) (Sum.inl ⟨0, hg⟩)
  have h3 := hcol ⟨0, hm⟩ (Sum.inl ⟨0, hg⟩) (Sum.inl ⟨0, hg⟩)
  rw [h1, one_apply_eq] at h2
  rw [hε₁, one_apply_eq] at h3
  have h4 := dvd_add h3 h2
  rw [show 1 * γ₁ (Sum.inl ⟨0, hg⟩) (Sum.inl ⟨0, hg⟩) - 1 +
      (-1 * γ₁ (Sum.inl ⟨0, hg⟩) (Sum.inl ⟨0, hg⟩) - 1) = -2 by ring, dvd_neg] at h4
  have h5 := Int.le_of_dvd (by norm_num) h4
  omega

/-- **Congruence.** If `φ` fixes `𝔤₂` pointwise and `φ ≡ 1` modulo `N ≥ 3`, then in the
decomposition (normalised by `ε₁ = 1`, as in `fixesCenter_iff`) `γ₁ ≡ 1`, `ε = 1`, `v ≡ 0` and
`s ≡ 0` modulo `N`. Without `ε₁ = 1` this fails: `(-γ₁, -ε)` gives the same map as `(γ₁, ε)`. For
`N ≤ 2`, `ε_a = -1` is invisible modulo `N`. -/
theorem parameters_of_congr (hg : 1 ≤ g) (hm : 1 ≤ m) {N : ℕ} (hN : 3 ≤ N)
    {γ₁ : Matrix (SympIndex g) (SympIndex g) ℤ} (hγ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    {ε : Fin m → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hε₁ : ε ⟨0, hm⟩ = 1)
    (v : Fin m → SympIndex g → ℤ) (s : Fin m → ℤ)
    (hcongr : ∀ x : JacobiLie g m ℤ, ∃ y : JacobiLie g m ℤ,
      centralShift s (expAdMap v (blockAut hγ ε x)) - x = (N : ℤ) • y) :
    γ₁.map (Int.castRingHom (ZMod N)) = 1 ∧ (∀ a, ε a = 1) ∧
      (∀ a i, (N : ℤ) ∣ v a i) ∧ ∀ a, (N : ℤ) ∣ s a :=
  parameters_of_congr_of_eps hg hm hN hγ hε hε₁ v s hcongr

end JacobiLie

end EffectiveUniformMM
