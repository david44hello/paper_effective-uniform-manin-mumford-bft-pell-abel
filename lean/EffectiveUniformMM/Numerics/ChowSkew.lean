/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Skew-symmetric matrices and the incidence equations of the Chow-cone family

For `x ≠ 0` in `K^n` (with `2 ≠ 0` in `K`) the vectors `S x`, `S` skew-symmetric, are exactly the
vectors orthogonal to `x`. So a polynomial `F` in `r+1` vector variables vanishes at
`(S₀ x, …, S_r x)` for all skew `S_j` if and only if it vanishes on all tuples of vectors orthogonal
to `x`. Substituting `u^{(j)} = S_j x` with the upper-triangular entries of `S_j` as new variables
turns a homogeneous `F` of degree `e` into a polynomial whose coefficients (in the entries of the
`S_j`) are homogeneous of degree `e` in `x`, and linear in `F`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- **The skew step.** For `x ≠ 0`, `{S x : Sᵀ = -S} = x^⊥`. -/
theorem skew_mulVec_iff (h2 : (2 : K) ≠ 0) {x : Fin n → K} (hx : x ≠ 0) (y : Fin n → K) :
    (∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = -S ∧ S *ᵥ x = y) ↔ y ⬝ᵥ x = 0 := by
  constructor
  · -- (⇒): `(S x)·x = (Sᵀ x)·x = -(S x)·x`, so `2 (S x)·x = 0`
    rintro ⟨S, hS, rfl⟩
    have h : (S *ᵥ x) ⬝ᵥ x = -((S *ᵥ x) ⬝ᵥ x) := by
      calc (S *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (S *ᵥ x) := dotProduct_comm _ _
        _ = (Sᵀ *ᵥ x) ⬝ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = -((S *ᵥ x) ⬝ᵥ x) := by rw [hS, neg_mulVec, neg_dotProduct]
    have h2t : (2 : K) * ((S *ᵥ x) ⬝ᵥ x) = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp h2t).resolve_left h2
  · -- (⇐): with `x k ≠ 0`, take `S = (x k)⁻¹ (y e_kᵀ - e_k yᵀ)`
    intro hy
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    refine ⟨(x k)⁻¹ • (vecMulVec y (Pi.single k 1) - vecMulVec (Pi.single k 1) y), ?_, ?_⟩
    · ext i j
      simp only [transpose_apply, smul_apply, sub_apply, Matrix.neg_apply, vecMulVec_apply,
        smul_eq_mul]
      ring
    · rw [smul_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, single_one_dotProduct, hy]
      simp [smul_smul, hk]

/-- **Vanishing on skew images.** For `x ≠ 0`, `F(S₀ x, …, S_r x) = 0` for all skew `S_j` if and
only if `F(u^{(0)}, …, u^{(r)}) = 0` whenever every `u^{(j)}` is orthogonal to `x`. -/
theorem forall_skew_eval_eq_zero_iff (h2 : (2 : K) ≠ 0) {r : ℕ}
    (F : MvPolynomial (Fin (r + 1) × Fin n) K) {x : Fin n → K} (hx : x ≠ 0) :
    (∀ S : Fin (r + 1) → Matrix (Fin n) (Fin n) K, (∀ j, (S j)ᵀ = -S j) →
        eval (fun p => (S p.1 *ᵥ x) p.2) F = 0) ↔
      ∀ u : Fin (r + 1) → Fin n → K, (∀ j, u j ⬝ᵥ x = 0) → eval (fun p => u p.1 p.2) F = 0 := by
  constructor
  · -- (⇒): realize each `u j` as `S j x` by the skew step
    intro hS u hu
    choose S hS' using fun j => (skew_mulVec_iff h2 hx (u j)).mpr (hu j)
    have e : (fun p : Fin (r + 1) × Fin n => (S p.1 *ᵥ x) p.2) = fun p => u p.1 p.2 :=
      funext fun p => by rw [(hS' p.1).2]
    simpa only [e] using hS S fun j => (hS' j).1
  · -- (⇐): each `S j x` is orthogonal to `x`
    intro hu S hS
    exact hu (fun j => S j *ᵥ x) fun j => (skew_mulVec_iff h2 hx _).mp ⟨S j, hS j, rfl⟩

/-- The substitution `u^{(j)}_i ↦ ∑_{a<b} s_{j,a,b} (E_{ab} - E_{ba}) x`, `i`-th entry: the vector
`S_j x` with the upper-triangular entries `s_{j,a,b}` of `S_j` as variables. Variables: `Sum.inl`
for the `s_{j,a,b}`, `Sum.inr` for the coordinates of `x`. -/
noncomputable def skewSubst (r n : ℕ) (R : Type*) [CommRing R] :
    Fin (r + 1) × Fin n →
      MvPolynomial ((Fin (r + 1) × {ab : Fin n × Fin n // ab.1 < ab.2}) ⊕ Fin n) R :=
  fun p => ∑ ab : {ab : Fin n × Fin n // ab.1 < ab.2},
    X (Sum.inl (p.1, ab)) *
      ((if p.2 = ab.1.1 then X (Sum.inr ab.1.2) else 0) -
        (if p.2 = ab.1.2 then X (Sum.inr ab.1.1) else 0))

/-- The weight `0` on the entries of the `S_j` and `1` on the coordinates of `x`. -/
def xWeight (r n : ℕ) : (Fin (r + 1) × {ab : Fin n × Fin n // ab.1 < ab.2}) ⊕ Fin n → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- Each entry of the substitution has degree `1` in `x`. -/
private lemma isWeightedHomogeneous_skewSubst {R : Type*} [CommRing R] {r : ℕ}
    (p : Fin (r + 1) × Fin n) : (skewSubst r n R p).IsWeightedHomogeneous (xWeight r n) 1 := by
  have hite : ∀ (P : Prop) [Decidable P] (c : Fin n),
      (if P then (X (Sum.inr c) : MvPolynomial _ R) else 0).IsWeightedHomogeneous
        (xWeight r n) 1 := by
    intro P _ c
    split_ifs
    · exact isWeightedHomogeneous_X R _ _
    · exact isWeightedHomogeneous_zero R _ _
  refine IsWeightedHomogeneous.sum _ _ _ fun ab _ => ?_
  -- `s_{j,a,b}` has weight `0`, the bracket has weight `1`
  exact (isWeightedHomogeneous_X R (xWeight r n) (Sum.inl (p.1, ab))).mul
    ((hite _ ab.1.2).sub (hite _ ab.1.1))

/-- **Lemma 3.1(1), degree in `x`.** If `F` is homogeneous of degree `e`, then `F(S₀ x, …, S_r x)`,
as a polynomial in the entries of the `S_j` and in `x`, is homogeneous of degree `e` in `x`; its
coefficients are integer polynomials when `F` has integer coefficients. -/
theorem isWeightedHomogeneous_bind₁_skewSubst {R : Type*} [CommRing R] {r e : ℕ}
    {F : MvPolynomial (Fin (r + 1) × Fin n) R} (hF : F.IsHomogeneous e) :
    (bind₁ (skewSubst r n R) F).IsWeightedHomogeneous (xWeight r n) e := by
  -- write `F` as a sum of monomials of degree `e`
  rw [F.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : Finsupp.weight 1 d = e := hF (mem_support_iff.mp hd)
  rw [bind₁_monomial]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => by
    simpa using (isWeightedHomogeneous_skewSubst i).pow (d i)

/-- The `p`-th entry of the substitution, evaluated: the `p.2`-th entry of `S_{p.1} x`. -/
private lemma eval_skewSubst {r : ℕ} (s : Fin (r + 1) × {ab : Fin n × Fin n // ab.1 < ab.2} → K)
    (x : Fin n → K) (p : Fin (r + 1) × Fin n) :
    eval (Sum.elim s x) (skewSubst r n K p) =
      ∑ b, (if h : p.2 < b then s (p.1, ⟨(p.2, b), h⟩) else if h' : b < p.2 then
        -s (p.1, ⟨(b, p.2), h'⟩) else 0) * x b := by
  obtain ⟨j, i⟩ := p
  -- extend the upper-triangular entries by zero to all pairs `(a, b)`
  set t : Fin n × Fin n → K := fun ab => if h : ab.1 < ab.2 then s (j, ⟨ab, h⟩) else 0
  have hG : eval (Sum.elim s x) (skewSubst r n K (j, i)) = ∑ ab : Fin n × Fin n,
      t ab * ((if i = ab.1 then x ab.2 else 0) - (if i = ab.2 then x ab.1 else 0)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ab : Fin n × Fin n => ab.1 < ab.2)]
    have hzero : ∑ ab : {ab : Fin n × Fin n // ¬ ab.1 < ab.2},
        t ab.1 * ((if i = ab.1.1 then x ab.1.2 else 0) -
          (if i = ab.1.2 then x ab.1.1 else 0)) = 0 :=
      Finset.sum_eq_zero fun ab _ => by simp [t, ab.2]
    rw [hzero, add_zero]
    simp only [skewSubst, map_sum, map_mul, map_sub, eval_X, Sum.elim_inl,
      apply_ite (eval (Sum.elim s x)), map_zero, Sum.elim_inr]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp [t, ab.2]
  -- the matrix entry is `t (i, b) - t (b, i)`
  have hM : ∀ b, (if h : i < b then s (j, ⟨(i, b), h⟩) else if h' : b < i then
      -s (j, ⟨(b, i), h'⟩) else 0) = t (i, b) - t (b, i) := by
    intro b
    rcases lt_trichotomy i b with h | rfl | h
    · simp [t, h, h.not_gt]
    · simp [t]
    · simp [t, h, h.not_gt]
  have h1 : ∑ a, ∑ b, t (a, b) * (if i = a then x b else 0) = ∑ b, t (i, b) * x b := by
    rw [Finset.sum_comm]
    simp [mul_ite]
  have h2 : ∑ a, ∑ b, t (a, b) * (if i = b then x a else 0) = ∑ b, t (b, i) * x b := by
    simp [mul_ite]
  rw [hG, Fintype.sum_prod_type]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, hM, sub_mul]

/-- The substitution evaluates to `F(S₀ x, …, S_r x)`. -/
theorem eval_bind₁_skewSubst {r : ℕ} (F : MvPolynomial (Fin (r + 1) × Fin n) K)
    (s : Fin (r + 1) × {ab : Fin n × Fin n // ab.1 < ab.2} → K) (x : Fin n → K) :
    eval (Sum.elim s x) (bind₁ (skewSubst r n K) F) =
      eval (fun p => ((Matrix.of fun a b =>
        if h : a < b then s (p.1, ⟨(a, b), h⟩) else if h' : b < a then -s (p.1, ⟨(b, a), h'⟩)
          else 0) *ᵥ x) p.2) F := by
  -- substitute, then compare the `p`-th entries
  calc eval (Sum.elim s x) (bind₁ (skewSubst r n K) F)
      = eval (fun p => eval (Sum.elim s x) (skewSubst r n K p)) F := eval₂Hom_bind₁ _ _ _ _
    _ = _ := by simp only [eval_skewSubst, mulVec, dotProduct, of_apply]

end EffectiveUniformMM
