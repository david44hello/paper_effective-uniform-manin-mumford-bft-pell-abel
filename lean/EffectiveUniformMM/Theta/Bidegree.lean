/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Addition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Products of two squared half-integer theta functions as forms of bidegree `(3,1)`

The product `θ[η₁](z,τ)² θ[η₂](z,τ)²` is a fixed integral polynomial of bidegree `(3,1)` in the
level-`4` coordinates `(ι₄(0), ι₄(z))`, and at `z = 0` a fixed integral quartic form in `ι₄(0)`. The
polynomials depend only on `η₁, η₂`, not on `τ` or `z`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex MvPolynomial

open scoped Real

variable {g : ℕ}

/-- The half-integer theta function `θ[α/2; β/2](z, τ)`, `α, β ∈ {0,1}^g`. -/
noncomputable def thetaHalf (α β : Fin g → Fin 2) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  theta (fun i => ((α i).val : ℝ) / 2) (fun i => ((β i).val : ℝ) / 2) z τ

/-- The bidegree weight on the variables `(ι₄(0), ι₄(z))`: the left copy of the level-`4` indices
has weight `(1,0)`, the right copy has weight `(0,1)`. -/
def biweight (g : ℕ) : (Fin g → Fin 4) ⊕ (Fin g → Fin 4) → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

/-- Reduction of the characteristic `ε/2 + α/2` modulo `ℤ^g` to `(ε + α mod 2)/2`. -/
theorem theta_half_add_half (ε α : Fin g → Fin 2) (w : Fin g → ℂ) (σ : Matrix (Fin g) (Fin g) ℂ) :
    theta (fun i => ((ε i).val : ℝ) / 2 + ((α i).val : ℝ) / 2) 0 w σ =
      theta (fun i => (((ε + α) i).val : ℝ) / 2) 0 w σ := by
  -- the integral part is `1` exactly when `ε i = α i = 1`
  have hval : ∀ a b : Fin 2, a.val + b.val = (a + b).val + 2 * (a.val * b.val) := by decide
  rw [← theta_add_intCast (fun i => (((ε + α) i).val : ℝ) / 2) 0 w σ
    (fun i => (((ε i).val * (α i).val : ℕ) : ℤ))]
  congr 1
  funext i
  have hi : ((ε i).val : ℝ) + (α i).val = ((ε i + α i).val : ℝ) + 2 * ((ε i).val * (α i).val) :=
    mod_cast hval (ε i) (α i)
  simp only [Pi.add_apply, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  linarith

section Polynomial

variable {σ M : Type*}

/-- The index `(2δ + c + c')/4` reduced modulo `ℤ^g`. -/
def halfAdd (δ c c' : Fin g → Fin 2) : Fin g → Fin 4 :=
  reduceMod 4 fun i => 2 * ((δ i).val : ℤ) + ((c i).val : ℤ) + ((c' i).val : ℤ)

/-- The index `(2δ + c - c')/4` reduced modulo `ℤ^g`. -/
def halfSub (δ c c' : Fin g → Fin 2) : Fin g → Fin 4 :=
  reduceMod 4 fun i => 2 * ((δ i).val : ℤ) + ((c i).val : ℤ) - ((c' i).val : ℤ)

/-- The quadratic polynomial `∑_δ x_{(2δ+c+c')/4} y_{(2δ+c-c')/4}` of the second duplication
formula. The variables `x_a = X (R a)` stand for `θ_a(τ, z)` and `y_a = X (L a)` for `θ_a(τ, 0)`. -/
noncomputable def dupPoly (L R : (Fin g → Fin 4) → σ) (c c' : Fin g → Fin 2) : MvPolynomial σ ℤ :=
  ∑ δ : Fin g → Fin 2, X (R (halfAdd δ c c')) * X (L (halfSub δ c c'))

/-- The quartic polynomial for `θ[α₁/2;β₁/2](z,τ)² θ[α₂/2;β₂/2](z,τ)²`: the signed double sum over
`(ε, ε')` of the quadratic form for `θ[ε/2](0,2τ) θ[ε'/2](0,2τ)` times the bilinear form for
`θ[(ε+α₁)/2](2z,2τ) θ[(ε'+α₂)/2](2z,2τ)`. -/
noncomputable def quarticPoly (L R : (Fin g → Fin 4) → σ) (α₁ β₁ α₂ β₂ : Fin g → Fin 2) :
    MvPolynomial σ ℤ :=
  ∑ ε : Fin g → Fin 2, ∑ ε' : Fin g → Fin 2,
    C ((-1) ^ (∑ i, ((ε i).val + (α₁ i).val) * (β₁ i).val) *
        (-1) ^ (∑ i, ((ε' i).val + (α₂ i).val) * (β₂ i).val)) *
      (dupPoly L L ε ε' * dupPoly L R (ε + α₁) (ε' + α₂))

variable [AddCommMonoid M] {w : σ → M} {L R : (Fin g → Fin 4) → σ} {m n : M}

/-- If the variables `L a` have weight `m` and the `R a` weight `n`, then `dupPoly` has weight
`n + m`. -/
theorem isWeightedHomogeneous_dupPoly (hL : ∀ a, w (L a) = m) (hR : ∀ a, w (R a) = n)
    (c c' : Fin g → Fin 2) : (dupPoly L R c c').IsWeightedHomogeneous w (n + m) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun δ _ => ?_
  have hx := isWeightedHomogeneous_X ℤ w (R (halfAdd δ c c'))
  have hy := isWeightedHomogeneous_X ℤ w (L (halfSub δ c c'))
  rw [hR] at hx
  rw [hL] at hy
  exact hx.mul hy

/-- If the variables `L a` have weight `m` and the `R a` weight `n`, then `quarticPoly` has weight
`(m + m) + (n + m)`. -/
theorem isWeightedHomogeneous_quarticPoly (hL : ∀ a, w (L a) = m) (hR : ∀ a, w (R a) = n)
    (α₁ β₁ α₂ β₂ : Fin g → Fin 2) :
    (quarticPoly L R α₁ β₁ α₂ β₂).IsWeightedHomogeneous w (m + m + (n + m)) :=
  IsWeightedHomogeneous.sum _ _ _ fun _ _ => IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
    ((isWeightedHomogeneous_dupPoly hL hL _ _).mul
      (isWeightedHomogeneous_dupPoly hL hR _ _)).C_mul _

end Polynomial

section Evaluation

variable {σ : Type*} {L R : (Fin g → Fin 4) → σ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}
  {f : σ → ℂ}

/-- the second duplication formula as the value of `dupPoly` at the level-`4` theta functions. -/
theorem aeval_dupPoly (hτ : IsSiegel τ) (hL : ∀ a, f (L a) = thetaPoint 4 0 τ a)
    (hR : ∀ a, f (R a) = thetaPoint 4 z τ a) (c c' : Fin g → Fin 2) :
    aeval f (dupPoly L R c c') =
      theta (fun i => ((c i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) *
        theta (fun i => ((c' i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) := by
  simp only [theta_half_mul_theta_half hτ, dupPoly, map_sum, map_mul, aeval_X, hL, hR,
    halfAdd, halfSub, thetaPoint_reduceMod]

/-- The value of `quarticPoly` at the level-`4` theta functions is the product of both squares. -/
theorem aeval_quarticPoly (hτ : IsSiegel τ) (hL : ∀ a, f (L a) = thetaPoint 4 0 τ a)
    (hR : ∀ a, f (R a) = thetaPoint 4 z τ a) (α₁ β₁ α₂ β₂ : Fin g → Fin 2) :
    aeval f (quarticPoly L R α₁ β₁ α₂ β₂) =
      thetaHalf α₁ β₁ z τ ^ 2 * thetaHalf α₂ β₂ z τ ^ 2 := by
  -- multiply two instances of the first duplication formula and compare the double sums
  simp only [thetaHalf, theta_half_sq hτ, Finset.sum_mul_sum, quarticPoly, map_sum]
  refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one, aeval_dupPoly hτ hL hL, aeval_dupPoly hτ hL hR,
    theta_half_add_half, smul_zero]
  ring

end Evaluation

/-- **Bidegree `(3,1)`.** For half-integer characteristics `η₁ = (α₁, β₁)` and
`η₂ = (α₂, β₂)` there is one integral polynomial of bidegree `(3,1)` in `(ι₄(0), ι₄(z))` that equals
`θ[η₁](z,τ)² θ[η₂](z,τ)²` for all `τ ∈ ℍ_g` and `z ∈ ℂ^g`. -/
theorem exists_bidegree_three_one (α₁ β₁ α₂ β₂ : Fin g → Fin 2) :
    ∃ P : MvPolynomial ((Fin g → Fin 4) ⊕ (Fin g → Fin 4)) ℤ,
      P.IsWeightedHomogeneous (biweight g) (3, 1) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ z : Fin g → ℂ,
        thetaHalf α₁ β₁ z τ ^ 2 * thetaHalf α₂ β₂ z τ ^ 2 =
          aeval (Sum.elim (thetaPoint 4 0 τ) (thetaPoint 4 z τ)) P := by
  refine ⟨quarticPoly Sum.inl Sum.inr α₁ β₁ α₂ β₂, ?_, fun τ hτ z =>
    (aeval_quarticPoly (L := Sum.inl) (R := Sum.inr) (z := z) hτ (fun _ => rfl) (fun _ => rfl)
      α₁ β₁ α₂ β₂).symm⟩
  -- the weight is `(1,0) + (1,0) + ((0,1) + (1,0)) = (3,1)`
  exact isWeightedHomogeneous_quarticPoly (w := biweight g) (m := (1, 0)) (n := (0, 1))
    (fun _ => rfl) (fun _ => rfl) α₁ β₁ α₂ β₂

/-- **Bidegree `(4,0)` at `z = 0`.** One integral quartic form in `ι₄(0)` equals
`θ[η₁](0,τ)² θ[η₂](0,τ)²` for all `τ ∈ ℍ_g`. -/
theorem exists_quartic_thetaNull (α₁ β₁ α₂ β₂ : Fin g → Fin 2) :
    ∃ P : MvPolynomial (Fin g → Fin 4) ℤ, P.IsHomogeneous 4 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ →
        thetaHalf α₁ β₁ 0 τ ^ 2 * thetaHalf α₂ β₂ 0 τ ^ 2 =
          aeval (thetaPoint 4 0 τ) P := by
  -- the same polynomial with both families of variables identified
  refine ⟨quarticPoly id id α₁ β₁ α₂ β₂, ?_, fun τ hτ =>
    (aeval_quarticPoly (L := id) (R := id) (z := 0) hτ (fun _ => rfl) (fun _ => rfl)
      α₁ β₁ α₂ β₂).symm⟩
  exact isWeightedHomogeneous_quarticPoly (w := 1) (m := 1) (n := 1)
    (fun _ => rfl) (fun _ => rfl) α₁ β₁ α₂ β₂

end EffectiveUniformMM
