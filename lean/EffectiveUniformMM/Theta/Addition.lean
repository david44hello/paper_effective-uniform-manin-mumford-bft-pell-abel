/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Series

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Module

/-!
# Level-`4`/level-`8` theta addition and duplication in genus `g`

The addition formula and the two Riemann–Frobenius duplication formulas. All three come from one
product formula, `theta_mul_theta`, proved by the parallelogram re-indexing `n + k = 2p + ε`,
`n - k = 2q + ε` of `ℤ^g × ℤ^g` with `ε ∈ {0,1}^g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

variable {g : ℕ}

/-- The parallelogram re-indexing `(n, k) ↦ (p, q, ε)` with `n = p + q + ε`, `k = p - q`, that is
`n + k = 2p + ε` and `n - k = 2q + ε`. -/
theorem exists_parallelogram_equiv (g : ℕ) :
    ∃ e : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → Fin 2) ≃ (Fin g → ℤ) × (Fin g → ℤ),
      ∀ p q ε, e ((p, q), ε) =
        (fun i => p i + q i + ((ε i).val : ℤ), fun i => p i - q i) := by
  refine ⟨{
    toFun := fun x => (fun i => x.1.1 i + x.1.2 i + ((x.2 i).val : ℤ), fun i => x.1.1 i - x.1.2 i)
    -- `ε` is the common parity of `n + k` and `n - k`; `p`, `q` are the rounded-down halves.
    invFun := fun y => ((fun i => (y.1 i + y.2 i) / 2, fun i => (y.1 i - y.2 i) / 2),
      fun i => ⟨((y.1 i + y.2 i) % 2).toNat, by omega⟩)
    left_inv := ?_
    right_inv := ?_ }, fun p q ε => rfl⟩
  · rintro ⟨⟨p, q⟩, ε⟩
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      (funext fun i => Fin.ext ?_) <;>
    · have hε := (ε i).isLt
      dsimp only
      omega
  · rintro ⟨n, k⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    · dsimp only
      omega

/-- The parallelogram identity for one pair of theta terms: if `x = P + Q` and `y = P - Q` for the
four shifted lattice vectors, then `xᵀτx + yᵀτy = 2(PᵀτP + QᵀτQ)` and
`xᵀz + yᵀw = Pᵀ(z+w) + Qᵀ(z-w)`. -/
private theorem thetaTerm_mul_thetaTerm {a a' A A' : Fin g → ℝ} {n k p q : Fin g → ℤ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (hx : latticeShift a n = latticeShift A p + latticeShift A' q)
    (hy : latticeShift a' k = latticeShift A p - latticeShift A' q) :
    thetaTerm a 0 z τ n * thetaTerm a' 0 w τ k =
      thetaTerm A 0 (z + w) ((2 : ℂ) • τ) p * thetaTerm A' 0 (z - w) ((2 : ℂ) • τ) q := by
  have hzero : ∀ v : Fin g → ℂ, (fun i => v i + (((0 : Fin g → ℝ) i : ℝ) : ℂ)) = v := fun v => by
    ext i
    simp
  simp only [thetaTerm, ← Complex.exp_add, hx, hy, hzero, smul_mulVec, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

/-- **The product formula.** For `τ ∈ ℍ_g`, real characteristics `a, a'` and all `z, w ∈ ℂ^g`,
`θ[a;0](z,τ) θ[a';0](w,τ) = ∑_ε θ[(ε+a+a')/2;0](z+w,2τ) θ[(ε+a-a')/2;0](z-w,2τ)`. -/
theorem theta_mul_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a a' : Fin g → ℝ) (z w : Fin g → ℂ) :
    theta a 0 z τ * theta a' 0 w τ =
      ∑ ε : Fin g → Fin 2,
        theta (fun i => (((ε i).val : ℝ) + a i + a' i) / 2) 0 (z + w) ((2 : ℂ) • τ) *
          theta (fun i => (((ε i).val : ℝ) + a i - a' i) / 2) 0 (z - w) ((2 : ℂ) • τ) := by
  obtain ⟨e, he⟩ := exists_parallelogram_equiv g
  have h2τ : IsSiegel ((2 : ℂ) • τ) := by
    simpa using IsSiegel.smul hτ (c := 2) two_pos
  -- Absolute convergence on both sides.
  have hl := summable_norm_thetaTerm hτ a 0 z
  have hr := summable_norm_thetaTerm hτ a' 0 w
  have hP := fun ε : Fin g → Fin 2 => summable_norm_thetaTerm h2τ
    (fun i => (((ε i).val : ℝ) + a i + a' i) / 2) 0 (z + w)
  have hQ := fun ε : Fin g → Fin 2 => summable_norm_thetaTerm h2τ
    (fun i => (((ε i).val : ℝ) + a i - a' i) / 2) 0 (z - w)
  -- The re-indexed double series, term by term.
  have hterm : ∀ (x : (Fin g → ℤ) × (Fin g → ℤ)) (ε : Fin g → Fin 2),
      thetaTerm a 0 z τ (e (x, ε)).1 * thetaTerm a' 0 w τ (e (x, ε)).2 =
        thetaTerm (fun i => (((ε i).val : ℝ) + a i + a' i) / 2) 0 (z + w) ((2 : ℂ) • τ) x.1 *
          thetaTerm (fun i => (((ε i).val : ℝ) + a i - a' i) / 2) 0 (z - w) ((2 : ℂ) • τ) x.2 := by
    rintro ⟨p, q⟩ ε
    rw [he]
    refine thetaTerm_mul_thetaTerm τ z w (funext fun i => ?_) (funext fun i => ?_) <;>
    · simp only [latticeShift, Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
  have hsum : Summable fun y : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → Fin 2) =>
      thetaTerm a 0 z τ (e y).1 * thetaTerm a' 0 w τ (e y).2 :=
    e.summable_iff.mpr (summable_mul_of_summable_norm hl hr)
  calc theta a 0 z τ * theta a' 0 w τ
      = ∑' y : (Fin g → ℤ) × (Fin g → ℤ), thetaTerm a 0 z τ y.1 * thetaTerm a' 0 w τ y.2 :=
        tsum_mul_tsum_of_summable_norm hl hr
    _ = ∑' y, thetaTerm a 0 z τ (e y).1 * thetaTerm a' 0 w τ (e y).2 :=
        (e.tsum_eq fun y => thetaTerm a 0 z τ y.1 * thetaTerm a' 0 w τ y.2).symm
    _ = ∑' x, ∑ ε, thetaTerm a 0 z τ (e (x, ε)).1 * thetaTerm a' 0 w τ (e (x, ε)).2 := by
        rw [hsum.tsum_prod]
        exact tsum_congr fun x => tsum_fintype _
    _ = ∑ ε, ∑' x, thetaTerm a 0 z τ (e (x, ε)).1 * thetaTerm a' 0 w τ (e (x, ε)).2 := by
        refine Summable.tsum_finsetSum fun ε _ => ?_
        simp only [hterm]
        exact summable_mul_of_summable_norm (hP ε) (hQ ε)
    _ = _ := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        simp only [hterm]
        exact (tsum_mul_tsum_of_summable_norm (hP ε) (hQ ε)).symm

/-- **Level-`4`/level-`8` addition formula.** For `k, l ∈ ℤ^g` and `u, v ∈ ℂ^g`,
`θ_{k/4}(u+v) θ_{l/4}(u-v) = ∑_ε θ̃_{(4ε+k+l)/8}(u) θ̃_{(4ε+k-l)/8}(v)`, with `θ_{k/4}` of level `4`
and `θ̃_{k/8}` of level `8`. -/
theorem levelTheta_four_add_mul_sub {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (k l : Fin g → ℤ) (u v : Fin g → ℂ) :
    levelTheta 4 k (u + v) τ * levelTheta 4 l (u - v) τ =
      ∑ ε : Fin g → Fin 2,
        levelTheta 8 (fun i => 4 * ((ε i).val : ℤ) + k i + l i) u τ *
          levelTheta 8 (fun i => 4 * ((ε i).val : ℤ) + k i - l i) v τ := by
  have h4τ : IsSiegel ((4 : ℂ) • τ) := by
    simpa using hτ.smul (c := 4) four_pos
  have hz : (4 : ℂ) • (u + v) + (4 : ℂ) • (u - v) = (8 : ℂ) • u := by module
  have hw : (4 : ℂ) • (u + v) - (4 : ℂ) • (u - v) = (8 : ℂ) • v := by module
  have hτ8 : (2 : ℂ) • (4 : ℂ) • τ = (8 : ℂ) • τ := by module
  simp only [levelTheta, Nat.cast_ofNat]
  rw [theta_mul_theta h4τ, hz, hw, hτ8]
  refine Finset.sum_congr rfl fun ε _ => congrArg₂ (· * ·) ?_ ?_ <;>
  · congr 1
    funext i
    push_cast
    ring

/-- **First duplication formula.** For half-integer characteristics `p/2, q/2` with
`p, q ∈ {0,1}^g`, `θ[p/2; q/2](z,τ)² = ∑_ε (-1)^{(ε+p)·q} θ[ε/2;0](0,2τ) θ[ε/2+p/2;0](2z,2τ)`. -/
theorem theta_half_sq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (p q : Fin g → Fin 2) (z : Fin g → ℂ) :
    theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) z τ ^ 2 =
      ∑ ε : Fin g → Fin 2,
        (-1 : ℂ) ^ (∑ i, ((ε i).val + (p i).val) * (q i).val) *
          theta (fun i => ((ε i).val : ℝ) / 2) 0 0 ((2 : ℂ) • τ) *
          theta (fun i => ((ε i).val : ℝ) / 2 + ((p i).val : ℝ) / 2) 0
            ((2 : ℂ) • z) ((2 : ℂ) • τ) := by
  -- Move `q/2` into the argument; then `z + q/2` is doubled to `2z + q` and `q` is integral.
  have hz : (fun i => z i + (((q i).val : ℝ) / 2 : ℝ)) +
      (fun i => z i + (((q i).val : ℝ) / 2 : ℝ)) =
      fun i => ((2 : ℂ) • z) i + (((q i).val : ℤ) : ℂ) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [theta_eq_theta_zero_add, sq, theta_mul_theta hτ, hz, sub_self]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hA : (fun i => (((ε i).val : ℝ) + ((p i).val : ℝ) / 2 + ((p i).val : ℝ) / 2) / 2) =
      fun i => ((ε i).val : ℝ) / 2 + ((p i).val : ℝ) / 2 := by
    funext i
    ring
  have hB : (fun i => (((ε i).val : ℝ) + ((p i).val : ℝ) / 2 - ((p i).val : ℝ) / 2) / 2) =
      fun i => ((ε i).val : ℝ) / 2 := by
    funext i
    ring
  -- The integral shift by `q` gives the sign.
  have hsign : cexp (2 * π * I * ∑ i, ((((ε i).val : ℝ) / 2 + ((p i).val : ℝ) / 2 : ℝ) : ℂ) *
      (((q i).val : ℤ) : ℂ)) = (-1 : ℂ) ^ (∑ i, ((ε i).val + (p i).val) * (q i).val) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hA, hB, theta_add_int_arg, hsign]
  ring

/-- **Second duplication formula.** For `p, p' ∈ {0,1}^g`,
`θ[p/2;0](2z,2τ) θ[p'/2;0](2z,2τ) = ∑_δ θ_{(2δ+p+p')/4}(z) θ_{(2δ+p-p')/4}(0)`, with `θ_{k/4}` of
level `4`. -/
theorem theta_half_mul_theta_half {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (p p' : Fin g → Fin 2) (z : Fin g → ℂ) :
    theta (fun i => ((p i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) *
        theta (fun i => ((p' i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) =
      ∑ δ : Fin g → Fin 2,
        levelTheta 4 (fun i => 2 * ((δ i).val : ℤ) + ((p i).val : ℤ) + ((p' i).val : ℤ)) z τ *
          levelTheta 4 (fun i => 2 * ((δ i).val : ℤ) + ((p i).val : ℤ) - ((p' i).val : ℤ)) 0 τ := by
  have h2τ : IsSiegel ((2 : ℂ) • τ) := by
    simpa using hτ.smul (c := 2) two_pos
  have hz : (2 : ℂ) • z + (2 : ℂ) • z = (4 : ℂ) • z := by module
  have hw : (2 : ℂ) • z - (2 : ℂ) • z = (4 : ℂ) • (0 : Fin g → ℂ) := by module
  have hτ4 : (2 : ℂ) • (2 : ℂ) • τ = (4 : ℂ) • τ := by module
  simp only [levelTheta, Nat.cast_ofNat]
  rw [theta_mul_theta h2τ, hz, hw, hτ4]
  refine Finset.sum_congr rfl fun δ _ => congrArg₂ (· * ·) ?_ ?_ <;>
  · congr 1
    funext i
    push_cast
    ring

end EffectiveUniformMM
