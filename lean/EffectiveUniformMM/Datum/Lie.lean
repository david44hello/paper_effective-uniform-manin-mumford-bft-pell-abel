/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jacobi–Heisenberg Lie lattice

For `g, m` and a commutative ring `R`, the Lie algebra `𝔤 = 𝔤₀ ⊕ 𝔤₁ ⊕ 𝔤₂` with
`𝔤₀ = 𝔰𝔭_{2g} ⊕ R w`, `𝔤₁ = (R^{2g})^m` and `𝔤₂ = R^m`, and the brackets

* the matrix commutator on `𝔰𝔭_{2g}`, and `[w, X] = 0`, `[w, v] = v`, `[w, z̃_a] = 2 z̃_a`;
* `[X, v] = (X v^{(a)})_a`, `[X, z̃_a] = 0`;
* `[v, v'] = 2 ∑_a Ψ(v^{(a)}, v'^{(a)}) z̃_a` with `Ψ(u, v) = uᵀ Ω v`, `Ω = (0, 1; -1, 0)`.

Over `R = ℤ` this is the integral lattice of the mixed Shimura datum. Mathlib's matrix `Matrix.J` is
`-Ω`; it defines the same Lie algebra `𝔰𝔭_{2g}`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ} {R : Type*} [CommRing R]

/-- The index set `{1, …, g} ⊔ {1, …, g}` of the standard symplectic basis `e_p, f_p`. -/
abbrev SympIndex (g : ℕ) : Type := Fin g ⊕ Fin g

/-- The symplectic matrix `Ω = (0, 1; -1, 0)`. -/
def omegaMatrix (g : ℕ) (R : Type*) [CommRing R] : Matrix (SympIndex g) (SympIndex g) R :=
  fromBlocks 0 1 (-1) 0

/-- The symplectic form `Ψ(u, v) = uᵀ Ω v`. -/
def sympForm (u v : SympIndex g → R) : R := u ⬝ᵥ omegaMatrix g R *ᵥ v

/-- Elements `X + λ w + v + ∑_a ξ_a z̃_a` of the Jacobi–Heisenberg Lie algebra over `R`. -/
@[ext]
structure JacobiLie (g m : ℕ) (R : Type*) [CommRing R] where
  /-- The component `X ∈ 𝔰𝔭_{2g}`. -/
  sp : LieAlgebra.Symplectic.sp (Fin g) R
  /-- The coefficient `λ` of the grading vector `w`. -/
  wt : R
  /-- The component `v ∈ (R^{2g})^m`. -/
  vec : Fin m → SympIndex g → R
  /-- The coefficients `ξ` of the central vectors `z̃_a`. -/
  cen : Fin m → R

namespace JacobiLie

instance : Zero (JacobiLie g m R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (JacobiLie g m R) :=
  ⟨fun x y => ⟨x.sp + y.sp, x.wt + y.wt, x.vec + y.vec, x.cen + y.cen⟩⟩
instance : Neg (JacobiLie g m R) := ⟨fun x => ⟨-x.sp, -x.wt, -x.vec, -x.cen⟩⟩
instance : Sub (JacobiLie g m R) :=
  ⟨fun x y => ⟨x.sp - y.sp, x.wt - y.wt, x.vec - y.vec, x.cen - y.cen⟩⟩
instance {S : Type*} [SMul S R] [SMul S (LieAlgebra.Symplectic.sp (Fin g) R)] :
    SMul S (JacobiLie g m R) :=
  ⟨fun c x => ⟨c • x.sp, c • x.wt, c • x.vec, c • x.cen⟩⟩

/-- The components of an element, as a tuple. -/
def toProd (x : JacobiLie g m R) :
    LieAlgebra.Symplectic.sp (Fin g) R × R × (Fin m → SympIndex g → R) × (Fin m → R) :=
  (x.sp, x.wt, x.vec, x.cen)

theorem toProd_injective : Function.Injective (toProd : JacobiLie g m R → _) := by
  intro x y h
  simp only [toProd, Prod.mk.injEq] at h
  exact JacobiLie.ext h.1 h.2.1 h.2.2.1 h.2.2.2

instance : AddCommGroup (JacobiLie g m R) :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_sp : (0 : JacobiLie g m R).sp = 0 := rfl
@[simp] theorem zero_wt : (0 : JacobiLie g m R).wt = 0 := rfl
@[simp] theorem zero_vec : (0 : JacobiLie g m R).vec = 0 := rfl
@[simp] theorem zero_cen : (0 : JacobiLie g m R).cen = 0 := rfl
@[simp] theorem add_sp (x y : JacobiLie g m R) : (x + y).sp = x.sp + y.sp := rfl
@[simp] theorem add_wt (x y : JacobiLie g m R) : (x + y).wt = x.wt + y.wt := rfl
@[simp] theorem add_vec (x y : JacobiLie g m R) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem add_cen (x y : JacobiLie g m R) : (x + y).cen = x.cen + y.cen := rfl
@[simp] theorem neg_sp (x : JacobiLie g m R) : (-x).sp = -x.sp := rfl
@[simp] theorem neg_wt (x : JacobiLie g m R) : (-x).wt = -x.wt := rfl
@[simp] theorem neg_vec (x : JacobiLie g m R) : (-x).vec = -x.vec := rfl
@[simp] theorem neg_cen (x : JacobiLie g m R) : (-x).cen = -x.cen := rfl
@[simp] theorem sub_sp (x y : JacobiLie g m R) : (x - y).sp = x.sp - y.sp := rfl
@[simp] theorem sub_wt (x y : JacobiLie g m R) : (x - y).wt = x.wt - y.wt := rfl
@[simp] theorem sub_vec (x y : JacobiLie g m R) : (x - y).vec = x.vec - y.vec := rfl
@[simp] theorem sub_cen (x y : JacobiLie g m R) : (x - y).cen = x.cen - y.cen := rfl

/-- The components as an additive map. -/
def toProdHom : JacobiLie g m R →+
    LieAlgebra.Symplectic.sp (Fin g) R × R × (Fin m → SympIndex g → R) × (Fin m → R) where
  toFun := toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module R (JacobiLie g m R) :=
  toProd_injective.module R toProdHom fun _ _ => rfl

@[simp] theorem smul_sp (c : R) (x : JacobiLie g m R) : (c • x).sp = c • x.sp := rfl
@[simp] theorem smul_wt (c : R) (x : JacobiLie g m R) : (c • x).wt = c • x.wt := rfl
@[simp] theorem smul_vec (c : R) (x : JacobiLie g m R) : (c • x).vec = c • x.vec := rfl
@[simp] theorem smul_cen (c : R) (x : JacobiLie g m R) : (c • x).cen = c • x.cen := rfl

/-- The bracket of the Jacobi–Heisenberg Lie algebra. -/
instance : Bracket (JacobiLie g m R) (JacobiLie g m R) where
  bracket x y :=
    { sp := ⁅x.sp, y.sp⁆
      wt := 0
      vec := fun a => (x.sp : Matrix _ _ R) *ᵥ y.vec a - (y.sp : Matrix _ _ R) *ᵥ x.vec a +
        x.wt • y.vec a - y.wt • x.vec a
      cen := fun a => 2 * x.wt * y.cen a - 2 * y.wt * x.cen a +
        2 * sympForm (x.vec a) (y.vec a) }

@[simp] theorem lie_sp (x y : JacobiLie g m R) : ⁅x, y⁆.sp = ⁅x.sp, y.sp⁆ := rfl
@[simp] theorem lie_wt (x y : JacobiLie g m R) : ⁅x, y⁆.wt = 0 := rfl
theorem lie_vec (x y : JacobiLie g m R) (a : Fin m) :
    ⁅x, y⁆.vec a = (x.sp : Matrix _ _ R) *ᵥ y.vec a - (y.sp : Matrix _ _ R) *ᵥ x.vec a +
      x.wt • y.vec a - y.wt • x.vec a := rfl
theorem lie_cen (x y : JacobiLie g m R) (a : Fin m) :
    ⁅x, y⁆.cen a = 2 * x.wt * y.cen a - 2 * y.wt * x.cen a +
      2 * sympForm (x.vec a) (y.vec a) := rfl

end JacobiLie

theorem sp_coe_add (X Y : LieAlgebra.Symplectic.sp (Fin g) R) :
    ((X + Y : LieAlgebra.Symplectic.sp (Fin g) R) : Matrix (SympIndex g) (SympIndex g) R) =
      (X : Matrix (SympIndex g) (SympIndex g) R) + (Y : Matrix (SympIndex g) (SympIndex g) R) := rfl

theorem sp_coe_smul (c : R) (X : LieAlgebra.Symplectic.sp (Fin g) R) :
    ((c • X : LieAlgebra.Symplectic.sp (Fin g) R) : Matrix (SympIndex g) (SympIndex g) R) =
      c • (X : Matrix (SympIndex g) (SympIndex g) R) := rfl

/-- The bracket of `𝔰𝔭_{2g}` acts on vectors as a commutator. -/
theorem sp_lie_mulVec (X Y : LieAlgebra.Symplectic.sp (Fin g) R) (v : SympIndex g → R) :
    ((⁅X, Y⁆ : LieAlgebra.Symplectic.sp (Fin g) R) : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v =
      (X : Matrix (SympIndex g) (SympIndex g) R) *ᵥ
          ((Y : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v) -
        (Y : Matrix (SympIndex g) (SympIndex g) R) *ᵥ
          ((X : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v) := by
  change ((X : Matrix (SympIndex g) (SympIndex g) R) * (Y : Matrix (SympIndex g) (SympIndex g) R) -
    (Y : Matrix (SympIndex g) (SympIndex g) R) * (X : Matrix (SympIndex g) (SympIndex g) R)) *ᵥ v =
      _
  rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem sympForm_add_left (u u' v : SympIndex g → R) :
    sympForm (u + u') v = sympForm u v + sympForm u' v := by
  simp [sympForm, add_dotProduct]

theorem sympForm_add_right (u v v' : SympIndex g → R) :
    sympForm u (v + v') = sympForm u v + sympForm u v' := by
  simp [sympForm, mulVec_add, dotProduct_add]

theorem sympForm_sub_left (u u' v : SympIndex g → R) :
    sympForm (u - u') v = sympForm u v - sympForm u' v := by
  simp [sympForm, sub_dotProduct]

theorem sympForm_sub_right (u v v' : SympIndex g → R) :
    sympForm u (v - v') = sympForm u v - sympForm u v' := by
  simp [sympForm, mulVec_sub, dotProduct_sub]

theorem sympForm_smul_left (c : R) (u v : SympIndex g → R) :
    sympForm (c • u) v = c * sympForm u v := by
  simp [sympForm]

theorem sympForm_smul_right (c : R) (u v : SympIndex g → R) :
    sympForm u (c • v) = c * sympForm u v := by
  simp [sympForm, mulVec_smul]

/-- `Ψ(u, v) = u₁·v₂ - u₂·v₁`. -/
theorem sympForm_eq (u v : SympIndex g → R) :
    sympForm u v = ∑ i, u (Sum.inl i) * v (Sum.inr i) - ∑ i, u (Sum.inr i) * v (Sum.inl i) := by
  simp [sympForm, omegaMatrix, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    neg_mulVec, sub_eq_add_neg]

/-- `Ψ` is alternating. -/
theorem sympForm_self (u : SympIndex g → R) : sympForm u u = 0 := by
  rw [sympForm_eq, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `Ψ` is skew-symmetric. -/
theorem sympForm_comm (u v : SympIndex g → R) : sympForm u v = -sympForm v u := by
  rw [sympForm_eq, sympForm_eq, neg_sub]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `𝔰𝔭_{2g}` preserves `Ψ`: `Ψ(X u, v) + Ψ(u, X v) = 0`. -/
theorem sympForm_sp (X : LieAlgebra.Symplectic.sp (Fin g) R) (u v : SympIndex g → R) :
    sympForm ((X : Matrix _ _ R) *ᵥ u) v = -sympForm u ((X : Matrix _ _ R) *ᵥ v) := by
  have hX : (X : Matrix _ _ R)ᵀ * Matrix.J (Fin g) R =
      Matrix.J (Fin g) R * -(X : Matrix _ _ R) := by
    have h := X.2
    simpa [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using h
  have hΩ : omegaMatrix g R = -Matrix.J (Fin g) R := by
    simp [omegaMatrix, Matrix.J, fromBlocks_neg]
  have hX' : (X : Matrix _ _ R)ᵀ * omegaMatrix g R = -(omegaMatrix g R * (X : Matrix _ _ R)) := by
    rw [hΩ, mul_neg, hX, mul_neg, neg_mul, neg_neg]
  rw [sympForm, sympForm, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hX', neg_mulVec,
    dotProduct_neg, mulVec_mulVec]

namespace JacobiLie

instance : LieRing (JacobiLie g m R) where
  add_lie x y z := by
    ext a
    · simp [add_lie]
    · simp
    · simp only [lie_vec, add_sp, add_wt, add_vec, Pi.add_apply, sp_coe_add, add_mulVec,
        mulVec_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [lie_cen, add_wt, add_vec, add_cen, Pi.add_apply, sympForm_add_left]
      ring
  lie_add x y z := by
    ext a
    · simp [lie_add]
    · simp
    · simp only [lie_vec, add_sp, add_wt, add_vec, Pi.add_apply, sp_coe_add, add_mulVec,
        mulVec_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [lie_cen, add_wt, add_vec, add_cen, Pi.add_apply, sympForm_add_right]
      ring
  lie_self x := by
    ext a
    · simp
    · simp
    · simp [lie_vec]
    · simp [lie_cen, sympForm_self]
  leibniz_lie x y z := by
    refine JacobiLie.ext ?_ ?_ (funext fun a => funext fun i => ?_) (funext fun a => ?_)
    · simp only [lie_sp, add_sp]
      exact leibniz_lie x.sp y.sp z.sp
    · simp
    · simp only [lie_vec, lie_sp, lie_wt, add_vec, Pi.add_apply, sp_lie_mulVec, mulVec_add,
        mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · -- `Ψ(x, Z y) = Ψ(y, Z x)` because `Z ∈ 𝔰𝔭` and `Ψ` is skew.
      have hz : sympForm (x.vec a) ((z.sp : Matrix _ _ R) *ᵥ y.vec a) =
          sympForm (y.vec a) ((z.sp : Matrix _ _ R) *ᵥ x.vec a) := by
        rw [sympForm_comm (y.vec a), sympForm_sp, neg_neg]
      simp only [lie_vec, lie_cen, lie_wt, add_cen, Pi.add_apply, sympForm_add_left,
        sympForm_add_right, sympForm_sub_left, sympForm_sub_right, sympForm_smul_left,
        sympForm_smul_right, sympForm_sp, sympForm_comm (y.vec a) (x.vec a)]
      linear_combination (-2) * hz

instance : LieAlgebra R (JacobiLie g m R) where
  lie_smul c x y := by
    ext a
    · simp
    · simp
    · simp only [lie_vec, smul_sp, smul_wt, smul_vec, Pi.smul_apply, sp_coe_smul,
        smul_mulVec, mulVec_smul, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp only [lie_cen, smul_wt, smul_vec, smul_cen, Pi.smul_apply, sympForm_smul_right,
        smul_eq_mul]
      ring

/-- The element `X ∈ 𝔰𝔭_{2g}`. -/
def ofSp (X : LieAlgebra.Symplectic.sp (Fin g) R) : JacobiLie g m R := ⟨X, 0, 0, 0⟩

/-- The grading vector `w`. -/
def w : JacobiLie g m R := ⟨0, 1, 0, 0⟩

/-- The element `v ∈ 𝔤₁ = (R^{2g})^m`. -/
def ofVec (v : Fin m → SympIndex g → R) : JacobiLie g m R := ⟨0, 0, v, 0⟩

/-- The element `∑_a ξ_a z̃_a ∈ 𝔤₂ = R^m`. -/
def ofCen (ξ : Fin m → R) : JacobiLie g m R := ⟨0, 0, 0, ξ⟩

end JacobiLie

end EffectiveUniformMM
