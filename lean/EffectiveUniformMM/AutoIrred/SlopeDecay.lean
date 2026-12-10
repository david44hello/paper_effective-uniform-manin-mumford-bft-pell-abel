/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.AutoIrred.SlopeCount
public import EffectiveUniformMM.Theta.Series

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Decay of the theta-null product along a boundary ray

Let `τ₀ ∈ ℍ_g` and let `R ≠ 0` be an integral positive-semidefinite matrix. Along the ray
`τ₀ + i t R`, `t ≥ 0`, every theta-null `θ[p/2; q/2](0, ·)` with `p ∉ V_R` is at most
`C e^{-π t / 4}`, and every theta-null is bounded. So the product `F_th` of all even theta-nulls is
at most `C exp(-2π t 2^{2g-2} / 8)`: in the boundary coordinate `q_E = e^{2πi w / 8}` it vanishes
to order at least `2^{2g-2}`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex Finset

open scoped Real

variable {g : ℕ}

/-- The theta-null `θ[p/2; q/2](0, τ)` for `p, q ∈ 𝔽₂^g` (representatives `0, 1`). -/
noncomputable def thetaNullPair (p q : Fin g → ZMod 2) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) 0 τ

/-- The product `F_th(τ) = ∏_{(p,q) even} θ[p/2; q/2](0, τ)` of all even theta-nulls. -/
noncomputable def thetaNullProduct (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∏ x ∈ evenCharacteristics g, thetaNullPair x.1 x.2 τ

/-! ### Auxiliary facts about the ray -/

/-- The imaginary part of `τ₀ + i t R` is `Im τ₀ + t R`. -/
private lemma map_im_ray (τ₀ : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℤ) (t : ℝ) :
    (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ)).map Complex.im =
      τ₀.map Complex.im + t • R.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp

/-- An integral matrix that is positive semidefinite over `ℝ` is symmetric. -/
private lemma isSymm_of_posSemidef {R : Matrix (Fin g) (Fin g) ℤ}
    (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) : R.IsSymm := by
  refine IsSymm.ext fun i j => ?_
  have hij := hR.isHermitian.isSymm.apply i j
  simpa using hij

/-- The quadratic form of a positive-semidefinite integral matrix is nonnegative on `ℝ^g`. -/
private lemma form_nonneg {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef)
    (x : Fin g → ℝ) : 0 ≤ x ⬝ᵥ R.map ((↑) : ℤ → ℝ) *ᵥ x := by
  simpa using hR.dotProduct_mulVec_nonneg x

/-- The norm of a theta term in terms of the real vector `x = n + a` (as in `Theta.Series`). -/
private lemma norm_thetaTerm_eq (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) :
    ‖thetaTerm a b z τ n‖ = Real.exp (-π * ((fun i => (n i : ℝ) + a i) ⬝ᵥ
      (τ.map Complex.im *ᵥ fun i => (n i : ℝ) + a i)) -
        2 * π * ∑ i, ((n i : ℝ) + a i) * (z i).im) := by
  have hshift : latticeShift a n = fun i => (((n i : ℝ) + a i : ℝ) : ℂ) := by
    ext i
    simp [latticeShift]
  have hquad : (latticeShift a n ⬝ᵥ (τ *ᵥ latticeShift a n)).im =
      (fun i => (n i : ℝ) + a i) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (n i : ℝ) + a i) := by
    rw [hshift]
    simp only [dotProduct, mulVec, im_sum, im_ofReal_mul, im_mul_ofReal, map_apply]
  have hlin : (latticeShift a n ⬝ᵥ fun i => z i + (b i : ℂ)).im =
      ∑ i, ((n i : ℝ) + a i) * (z i).im := by
    rw [hshift]
    simp only [dotProduct, im_sum, im_ofReal_mul, add_im, ofReal_im, add_zero]
  have hre (w : ℂ) : (π * I * w).re = -π * w.im := by simp
  have hre' (w : ℂ) : (2 * π * I * w).re = -(2 * π * w.im) := by simp
  rw [thetaTerm, norm_exp, add_re, hre, hre', hquad, hlin, sub_eq_add_neg]

/-- At `z = 0`, moving along the ray multiplies the norm of a term by `exp(-π t xᵀ R x)`. -/
private lemma norm_thetaTerm_ray (a b : Fin g → ℝ) (τ₀ : Matrix (Fin g) (Fin g) ℂ)
    (R : Matrix (Fin g) (Fin g) ℤ) (t : ℝ) (n : Fin g → ℤ) :
    ‖thetaTerm a b 0 (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ)) n‖ =
      ‖thetaTerm a b 0 τ₀ n‖ * Real.exp (-(π * t * ((fun i => (n i : ℝ) + a i) ⬝ᵥ
        R.map ((↑) : ℤ → ℝ) *ᵥ fun i => (n i : ℝ) + a i))) := by
  rw [norm_thetaTerm_eq, norm_thetaTerm_eq, map_im_ray, ← Real.exp_add]
  congr 1
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, Pi.zero_apply,
    zero_im, mul_zero, Finset.sum_const_zero]
  ring

/-- The ray `τ₀ + i t R` stays in the Siegel upper half-space for `t ≥ 0`. -/
theorem isSiegel_add_ray {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : IsSiegel τ₀)
    {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    IsSiegel (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ)) := by
  refine ⟨hτ₀.1.add (((isSymm_of_posSemidef hR).map _).smul _), ?_⟩
  -- `Im τ = Im τ₀ + t R`: positive definite plus positive semidefinite
  rw [map_im_ray]
  exact hτ₀.2.add_posSemidef (hR.smul ht)

/-- A theta-null on the ray is at most the sum of the norms of its terms. -/
private lemma norm_thetaNullPair_ray_le_tsum {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : IsSiegel τ₀)
    {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) (p q : Fin g → ZMod 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖thetaNullPair p q (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ))‖ ≤
      ∑' n, ‖thetaTerm (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) 0
        (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ)) n‖ := by
  rw [thetaNullPair, theta_eq_tsum]
  exact norm_tsum_le_tsum_norm (summable_norm_thetaTerm (isSiegel_add_ray hτ₀ hR ht) _ _ _)

/-- Every theta-null is bounded along the ray. -/
theorem norm_thetaNullPair_ray_le {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : IsSiegel τ₀)
    {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) (p q : Fin g → ZMod 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖thetaNullPair p q (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ))‖ ≤
      ∑' n, ‖thetaTerm (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) 0 τ₀ n‖ := by
  refine (norm_thetaNullPair_ray_le_tsum hτ₀ hR p q ht).trans <|
    Summable.tsum_le_tsum (fun n => ?_) (summable_norm_thetaTerm (isSiegel_add_ray hτ₀ hR ht) _ _ _)
      (summable_norm_thetaTerm hτ₀ _ _ _)
  -- each term only shrinks, since `xᵀ R x ≥ 0`
  rw [norm_thetaTerm_ray]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le ht) (form_nonneg hR _))

/-- **Decay of one theta-null.** If `p ∉ V_R`, then along the ray
`‖θ[p/2; q/2](0, τ₀ + i t R)‖ ≤ e^{-π t / 4} ∑_n ‖(n-th term at τ₀)‖`. -/
theorem norm_thetaNullPair_ray_le_exp {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : IsSiegel τ₀)
    {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) {p : Fin g → ZMod 2}
    (hp : p ∉ kernelParity R) (q : Fin g → ZMod 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖thetaNullPair p q (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ))‖ ≤
      Real.exp (-(π * t / 4)) *
        ∑' n, ‖thetaTerm (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) 0 τ₀ n‖ := by
  refine (norm_thetaNullPair_ray_le_tsum hτ₀ hR p q ht).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (summable_norm_thetaTerm (isSiegel_add_ray hτ₀ hR ht) _ _ _)
    ((summable_norm_thetaTerm hτ₀ _ _ _).mul_left _)
  -- each term shrinks by `e^{-π t xᵀ R x} ≤ e^{-π t / 4}`, since `xᵀ R x ≥ 1/4` for `p ∉ V_R`
  rw [norm_thetaTerm_ray, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h8 := one_eighth_le_form hR hp n
  set Q := (fun i => (n i : ℝ) + ((p i).val : ℝ) / 2) ⬝ᵥ
    R.map ((↑) : ℤ → ℝ) *ᵥ fun i => (n i : ℝ) + ((p i).val : ℝ) / 2
  have hQ : (1 : ℝ) / 4 ≤ Q := by linarith
  have hπt := mul_le_mul_of_nonneg_left hQ (mul_nonneg Real.pi_pos.le ht)
  linarith

/-- **Order of vanishing of `F_th` along a boundary ray.** For `R ≠ 0` there is `C` with
`‖F_th(τ₀ + i t R)‖ ≤ C exp(-2π t 2^{2g-2} / 8)` for all `t ≥ 0`. -/
theorem exists_norm_thetaNullProduct_ray_le {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : IsSiegel τ₀)
    {R : Matrix (Fin g) (Fin g) ℤ} (hR : (R.map ((↑) : ℤ → ℝ)).PosSemidef) (hR0 : R ≠ 0) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖thetaNullProduct (τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ))‖ ≤
        C * Real.exp (-(2 * π * t * 2 ^ (2 * g - 2) / 8)) := by
  classical
  -- `M x`: the bound at `τ₀` for the theta-null of characteristic `x`, made `≥ 1`
  set M : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ℝ := fun x => max (∑' n, ‖thetaTerm
    (fun i => ((x.1 i).val : ℝ) / 2) (fun i => ((x.2 i).val : ℝ) / 2) 0 τ₀ n‖) 1
  refine ⟨∏ x ∈ evenCharacteristics g, M x, fun t ht => ?_⟩
  set τ := τ₀ + ((t : ℂ) * I) • R.map ((↑) : ℤ → ℂ)
  set e := Real.exp (-(π * t / 4)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr <| by
    have := mul_nonneg Real.pi_pos.le ht
    linarith
  -- each factor is at most `M x`, and at most `M x e` when `x.1 ∉ V_R`
  have hfac : ∀ x ∈ evenCharacteristics g, ‖thetaNullPair x.1 x.2 τ‖ ≤
      M x * (if x.1 ∉ kernelParity R then e else 1) := by
    intro x _
    split_ifs with hx
    · rw [mul_one]
      exact (norm_thetaNullPair_ray_le hτ₀ hR x.1 x.2 ht).trans (le_max_left _ _)
    · calc ‖thetaNullPair x.1 x.2 τ‖ ≤ e * _ := norm_thetaNullPair_ray_le_exp hτ₀ hR hx x.2 ht
        _ ≤ e * M x := mul_le_mul_of_nonneg_left (le_max_left _ _) he0
        _ = M x * e := mul_comm _ _
  have hprod : ‖thetaNullProduct τ‖ ≤ (∏ x ∈ evenCharacteristics g, M x) *
      e ^ #{x ∈ evenCharacteristics g | x.1 ∉ kernelParity R} := by
    calc ‖thetaNullProduct τ‖ = ∏ x ∈ evenCharacteristics g, ‖thetaNullPair x.1 x.2 τ‖ :=
          norm_prod _ _
      _ ≤ ∏ x ∈ evenCharacteristics g, M x * (if x.1 ∉ kernelParity R then e else 1) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
      _ = _ := by rw [prod_mul_distrib, ← prod_filter, prod_const]
  -- at least `2^{2g-2}` factors decay
  have hC : 0 ≤ ∏ x ∈ evenCharacteristics g, M x :=
    prod_nonneg fun x _ => zero_le_one.trans (le_max_right _ _)
  have hk := pow_le_pow_of_le_one he0 he1 (two_pow_le_card_even_not_mem hR0)
  have hexp : e ^ 2 ^ (2 * g - 2) = Real.exp (-(2 * π * t * 2 ^ (2 * g - 2) / 8)) := by
    rw [he, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ‖thetaNullProduct τ‖ ≤ _ := hprod
    _ ≤ (∏ x ∈ evenCharacteristics g, M x) * e ^ 2 ^ (2 * g - 2) :=
        mul_le_mul_of_nonneg_left hk hC
    _ = _ := by rw [hexp]

end EffectiveUniformMM
