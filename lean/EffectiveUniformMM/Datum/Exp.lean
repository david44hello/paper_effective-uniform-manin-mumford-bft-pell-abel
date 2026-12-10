/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Datum.Lie
public import Mathlib.RingTheory.Nilpotent.Exp

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The unipotent automorphisms `exp(ad v)` are integral

For `v ∈ 𝔤₁` one has `ad(v)³ = 0`, and `½ ad(v)²` sends `X ∈ 𝔰𝔭_{2g}` to
`-∑_a Ψ(v^{(a)}, X v^{(a)}) z̃_a`: the factor `2` in the Heisenberg bracket cancels the `½`. So
`exp(ad v) = 1 + ad(v) + ½ ad(v)²` is defined over every commutative ring, in particular over `ℤ`,
and it is an automorphism of the Lie algebra with inverse `exp(ad(-v))`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix

variable {g m : ℕ} {R : Type*} [CommRing R]

private theorem sympForm_neg_left (u v : SympIndex g → R) : sympForm (-u) v = -sympForm u v := by
  simp [sympForm]

private theorem sympForm_neg_right (u v : SympIndex g → R) : sympForm u (-v) = -sympForm u v := by
  simp [sympForm, mulVec_neg]

namespace JacobiLie

/-- The quadratic part `x ↦ -∑_a Ψ(v^{(a)}, X v^{(a)}) z̃_a` of `exp(ad v)`, where `X` is the
`𝔰𝔭_{2g}`-component of `x`. -/
def halfAdSq (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) : JacobiLie g m R :=
  ofCen fun a => -sympForm (v a) ((x.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a)

@[simp] private theorem halfAdSq_sp (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (halfAdSq v x).sp = 0 := rfl

@[simp] private theorem halfAdSq_wt (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (halfAdSq v x).wt = 0 := rfl

@[simp] private theorem halfAdSq_vec (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (halfAdSq v x).vec = 0 := rfl

private theorem halfAdSq_cen (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) (a : Fin m) :
    (halfAdSq v x).cen a = -sympForm (v a) ((x.sp : Matrix _ _ R) *ᵥ v a) := rfl

@[simp] private theorem ofVec_sp (v : Fin m → SympIndex g → R) :
    (ofVec v : JacobiLie g m R).sp = 0 := rfl

/-- The component of `[v, x]` in `𝔤₁` is `-X v - λ v`. -/
private theorem lie_ofVec_vec (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) (a : Fin m) :
    ⁅(ofVec v : JacobiLie g m R), x⁆.vec a =
      -((x.sp : Matrix _ _ R) *ᵥ v a) - x.wt • v a := by
  simp [lie_vec, ofVec]

/-- The component of `[v, x]` in `𝔤₂` is `2 Ψ(v, u)`. -/
private theorem lie_ofVec_cen (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) (a : Fin m) :
    ⁅(ofVec v : JacobiLie g m R), x⁆.cen a = 2 * sympForm (v a) (x.vec a) := by
  simp [lie_cen, ofVec]

/-- `halfAdSq v` is half of `ad(v)²`. -/
theorem two_smul_halfAdSq (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (2 : R) • halfAdSq v x = ⁅(ofVec v : JacobiLie g m R), ⁅(ofVec v : JacobiLie g m R), x⁆⁆ := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_)
  · simp
  · simp
  · simp [lie_ofVec_vec]
  · rw [smul_cen, Pi.smul_apply, halfAdSq_cen, lie_ofVec_cen, lie_ofVec_vec, sympForm_sub_right,
      sympForm_smul_right, sympForm_self, sympForm_neg_right, smul_eq_mul]
    ring

/-- `ad(v)³ = 0` for `v ∈ 𝔤₁`. -/
theorem lie_ofVec_cubed (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    ⁅(ofVec v : JacobiLie g m R), ⁅(ofVec v : JacobiLie g m R), ⁅(ofVec v : JacobiLie g m R), x⁆⁆⁆ =
      0 := by
  rw [← two_smul_halfAdSq]
  -- `halfAdSq v` depends only on the `𝔰𝔭_{2g}`-component, and that of `[v, x]` is `0`.
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_)
  · simp
  · simp
  · simp
  · simp [halfAdSq_cen, sympForm]

/-- The map `x ↦ x + [v, x] + ½ [v, [v, x]]`. -/
private def expAdFun (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) : JacobiLie g m R :=
  x + ⁅(ofVec v : JacobiLie g m R), x⁆ + halfAdSq v x

@[simp] private theorem expAdFun_sp (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (expAdFun v x).sp = x.sp := by
  simp [expAdFun]

@[simp] private theorem expAdFun_wt (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    (expAdFun v x).wt = x.wt := by
  simp [expAdFun]

private theorem expAdFun_vec (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) (a : Fin m) :
    (expAdFun v x).vec a = x.vec a - (x.sp : Matrix _ _ R) *ᵥ v a - x.wt • v a := by
  simp only [expAdFun, add_vec, halfAdSq_vec, Pi.add_apply, Pi.zero_apply, lie_ofVec_vec]
  abel

private theorem expAdFun_cen (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) (a : Fin m) :
    (expAdFun v x).cen a = x.cen a + 2 * sympForm (v a) (x.vec a) -
      sympForm (v a) ((x.sp : Matrix _ _ R) *ᵥ v a) := by
  simp only [expAdFun, add_cen, Pi.add_apply, lie_ofVec_cen, halfAdSq_cen]
  ring

/-- The maps of `v` and `-v` are inverse to each other. -/
private theorem expAdFun_neg_expAdFun (v : Fin m → SympIndex g → R) (x : JacobiLie g m R) :
    expAdFun (-v) (expAdFun v x) = x := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_)
  · simp
  · simp
  · simp only [expAdFun_vec, expAdFun_sp, expAdFun_wt, Pi.neg_apply, mulVec_neg, smul_neg]
    abel
  · simp only [expAdFun_cen, expAdFun_vec, expAdFun_sp, Pi.neg_apply, mulVec_neg,
      sympForm_neg_left, sympForm_neg_right, sympForm_sub_right, sympForm_smul_right,
      sympForm_self]
    ring

/-- The map `x ↦ x + [v, x] + ½ [v, [v, x]]` respects the bracket. -/
private theorem expAdFun_lie (v : Fin m → SympIndex g → R) (x y : JacobiLie g m R) :
    expAdFun v ⁅x, y⁆ = ⁅expAdFun v x, expAdFun v y⁆ := by
  refine JacobiLie.ext ?_ ?_ (funext fun a => ?_) (funext fun a => ?_)
  · simp
  · simp
  · simp only [expAdFun_vec, lie_vec, lie_sp, lie_wt, expAdFun_sp, expAdFun_wt, sp_lie_mulVec,
      mulVec_sub, mulVec_smul]
    module
  · -- `Ψ(v, X Y v) = -Ψ(v, Y X v)` because `X, Y ∈ 𝔰𝔭` and `Ψ` is skew.
    have hXY : sympForm (v a) ((x.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ
          ((y.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a)) =
        -sympForm (v a) ((y.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ
          ((x.sp : Matrix (SympIndex g) (SympIndex g) R) *ᵥ v a)) := by
      rw [← sympForm_sp y.sp, sympForm_comm, sympForm_sp, neg_neg]
    -- `Ψ(u, Y v) = Ψ(v, Y u)` for the same reason.
    have hY : sympForm (x.vec a) ((y.sp : Matrix _ _ R) *ᵥ v a) =
        sympForm (v a) ((y.sp : Matrix _ _ R) *ᵥ x.vec a) := by
      rw [sympForm_comm, sympForm_sp, neg_neg]
    simp only [expAdFun_cen, expAdFun_vec, lie_vec, lie_cen, lie_sp, expAdFun_wt, sp_lie_mulVec,
      sympForm_add_right, sympForm_sub_left, sympForm_sub_right, sympForm_smul_left,
      sympForm_smul_right, sympForm_sp, sympForm_self, sympForm_comm (x.vec a) (v a)]
    linear_combination hXY + 2 * hY

/-- **Integrality of `exp(ad v)`.** Over every commutative ring, `x ↦ x + [v, x] + ½ [v, [v, x]]`
is a Lie algebra automorphism, with inverse given by `-v`. -/
theorem exists_expAd (v : Fin m → SympIndex g → R) :
    ∃ e : JacobiLie g m R ≃ₗ⁅R⁆ JacobiLie g m R,
      (∀ x, e x = x + ⁅(ofVec v : JacobiLie g m R), x⁆ + halfAdSq v x) ∧
      ∀ x, e.symm x = x + ⁅(ofVec (-v) : JacobiLie g m R), x⁆ + halfAdSq (-v) x := by
  refine ⟨{ toFun := expAdFun v
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_
            map_lie' := fun {x y} => expAdFun_lie v x y
            invFun := expAdFun (-v)
            left_inv := expAdFun_neg_expAdFun v
            right_inv := fun x => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · have h : halfAdSq v (x + y) = halfAdSq v x + halfAdSq v y := by
      refine JacobiLie.ext (by simp) (by simp) (by simp) (funext fun a => ?_)
      simp only [halfAdSq_cen, add_cen, add_sp, Pi.add_apply, sp_coe_add, add_mulVec,
        sympForm_add_right]
      ring
    simp only [expAdFun, lie_add, h]
    abel
  · have h : halfAdSq v (c • x) = c • halfAdSq v x := by
      refine JacobiLie.ext (by simp) (by simp) (by simp) (funext fun a => ?_)
      simp only [halfAdSq_cen, smul_cen, smul_sp, Pi.smul_apply, sp_coe_smul, smul_mulVec,
        sympForm_smul_right, smul_eq_mul]
      ring
    simp only [expAdFun, lie_smul, h, smul_add, RingHom.id_apply]
  · have h := expAdFun_neg_expAdFun (-v) x
    rwa [neg_neg] at h

/-- Over `ℚ` this automorphism is the exponential of `ad(v)`. -/
theorem exp_ad_ofVec (v : Fin m → SympIndex g → ℚ) (x : JacobiLie g m ℚ) :
    IsNilpotent (LieAlgebra.ad ℚ (JacobiLie g m ℚ) (ofVec v)) ∧
      IsNilpotent.exp (LieAlgebra.ad ℚ (JacobiLie g m ℚ) (ofVec v)) x =
        x + ⁅(ofVec v : JacobiLie g m ℚ), x⁆ + halfAdSq v x := by
  have h3 : LieAlgebra.ad ℚ (JacobiLie g m ℚ) (ofVec v) ^ 3 = 0 := by
    refine LinearMap.ext fun y => ?_
    simpa [pow_succ] using lie_ofVec_cubed v y
  refine ⟨⟨3, h3⟩, ?_⟩
  -- The exponential series stops after the quadratic term.
  rw [IsNilpotent.exp_eq_sum h3]
  have h2 : (2 : ℚ)⁻¹ • ⁅(ofVec v : JacobiLie g m ℚ), ⁅(ofVec v : JacobiLie g m ℚ), x⁆⁆ =
      halfAdSq v x := by
    rw [← two_smul_halfAdSq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  simp [Finset.sum_range_succ, pow_succ, h2]

end JacobiLie

end EffectiveUniformMM
