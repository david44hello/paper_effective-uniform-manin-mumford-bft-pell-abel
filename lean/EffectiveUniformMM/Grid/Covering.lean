/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The grid-covering lemma

Let `X` be a set of points of `K^σ` (for instance the affine cone of a projective variety) and
let `P₁, …, P_B` be polynomials in `m` blocks of variables, homogeneous of degree at most `D₁` in
each block, none of them vanishing identically on `X^m`. If every `m`-tuple of points of `T ⊆ X`
is a zero of some `P_i`, then `T` is covered by at most `B` hypersurface sections `X ∩ {Q_i = 0}`,
all proper, with `Q_i` homogeneous of degree at most `D₁`. The bound does not depend on `m`.
No irreducibility is needed for this part.
-/

@[expose] public section

namespace EffectiveUniformMM

open MvPolynomial

variable {K : Type*} [CommRing K] {σ : Type*}

/-- `P` is homogeneous of degree `e j` in the `j`-th block of variables, for every `j`. -/
def IsBlockHomogeneous {m : ℕ} (P : MvPolynomial (Fin m × σ) K) (e : Fin m → ℕ) : Prop :=
  ∀ j, P.IsWeightedHomogeneous (fun i : Fin m × σ => if i.1 = j then 1 else 0) (e j)

/-- The value of a block polynomial at an `m`-tuple of points. -/
noncomputable def blockEval {m : ℕ} (x : Fin m → σ → K) (P : MvPolynomial (Fin m × σ) K) : K :=
  MvPolynomial.eval (fun i => x i.1 i.2) P

/-- Substitution of weighted homogeneous polynomials of the right weights. -/
theorem isWeightedHomogeneous_aeval {ι κ : Type*} {w : ι → ℕ} {w' : κ → ℕ}
    {P : MvPolynomial ι K} {n : ℕ} (hP : P.IsWeightedHomogeneous w n)
    (f : ι → MvPolynomial κ K) (hf : ∀ i, (f i).IsWeightedHomogeneous w' (w i)) :
    (MvPolynomial.aeval f P).IsWeightedHomogeneous w' n := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have h1 : Finsupp.weight w d = n := hP (MvPolynomial.mem_support_iff.1 hd)
  have h2 : (∏ i ∈ d.support, f i ^ d i).IsWeightedHomogeneous w' (∑ i ∈ d.support, d i • w i) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => (hf i).pow (d i)
  have h3 : ∑ i ∈ d.support, d i • w i = n := by
    rw [← h1, Finsupp.weight_apply]; rfl
  rw [h3] at h2
  have h4 := (isWeightedHomogeneous_C w' (P.coeff d)).mul h2
  rwa [zero_add] at h4

/-- The polynomial in the first block obtained by fixing the other blocks. -/
noncomputable def headPoly {m : ℕ} (a : Fin m → σ → K) (P : MvPolynomial (Fin (m + 1) × σ) K) :
    MvPolynomial σ K :=
  MvPolynomial.aeval (fun i : Fin (m + 1) × σ =>
    Fin.cases (motive := fun _ => MvPolynomial σ K) (X i.2) (fun j => C (a j i.2)) i.1) P

/-- The polynomial in the last `m` blocks obtained by fixing the first block. -/
noncomputable def tailPoly {m : ℕ} (t : σ → K) (P : MvPolynomial (Fin (m + 1) × σ) K) :
    MvPolynomial (Fin m × σ) K :=
  MvPolynomial.aeval (fun i : Fin (m + 1) × σ =>
    Fin.cases (motive := fun _ => MvPolynomial (Fin m × σ) K) (C (t i.2))
      (fun j => X (j, i.2)) i.1) P

theorem eval_headPoly {m : ℕ} (a : Fin m → σ → K) (t : σ → K)
    (P : MvPolynomial (Fin (m + 1) × σ) K) :
    MvPolynomial.eval t (headPoly a P) = blockEval (Fin.cons t a) P := by
  rw [headPoly, blockEval, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom,
    ← RingHom.comp_apply]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · rintro ⟨i, k⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem eval_tailPoly {m : ℕ} (a : Fin m → σ → K) (t : σ → K)
    (P : MvPolynomial (Fin (m + 1) × σ) K) :
    blockEval a (tailPoly t P) = blockEval (Fin.cons t a) P := by
  rw [tailPoly, blockEval, blockEval, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom,
    ← RingHom.comp_apply]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · rintro ⟨i, k⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem isHomogeneous_headPoly {m : ℕ} (a : Fin m → σ → K) {P : MvPolynomial (Fin (m + 1) × σ) K}
    {e : Fin (m + 1) → ℕ} (hP : IsBlockHomogeneous P e) : (headPoly a P).IsHomogeneous (e 0) := by
  refine isWeightedHomogeneous_aeval (w' := 1) (hP 0) _ ?_
  rintro ⟨i, k⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using isWeightedHomogeneous_X K (1 : σ → ℕ) k
  · simpa using isWeightedHomogeneous_C (1 : σ → ℕ) (a j k)

theorem isBlockHomogeneous_tailPoly {m : ℕ} (t : σ → K) {P : MvPolynomial (Fin (m + 1) × σ) K}
    {e : Fin (m + 1) → ℕ} (hP : IsBlockHomogeneous P e) :
    IsBlockHomogeneous (tailPoly t P) (fun j => e j.succ) := by
  intro j
  refine isWeightedHomogeneous_aeval (hP j.succ) _ ?_
  rintro ⟨i, k⟩
  refine Fin.cases ?_ (fun l => ?_) i
  · have : ¬ (0 : Fin (m + 1)) = j.succ := (Fin.succ_ne_zero j).symm
    simpa [this] using isWeightedHomogeneous_C (fun i : Fin m × σ => if i.1 = j then 1 else 0) (t k)
  · simpa using isWeightedHomogeneous_X K (fun i : Fin m × σ => if i.1 = j then 1 else 0) (l, k)

/-- **Grid-covering lemma.** If no `P_i` vanishes identically on `X^m` and every `m`-tuple of
points of `T` is a zero of some `P_i`, then `T` is covered by `B` proper hypersurface
sections `X ∩ {Q_i = 0}` with `Q_i` homogeneous of degree at most `D₁`. -/
theorem grid_covering {B D₁ : ℕ} {X T : Set (σ → K)} {m : ℕ}
    (P : Fin B → MvPolynomial (Fin m × σ) K) (e : Fin B → Fin m → ℕ)
    (hP : ∀ i, IsBlockHomogeneous (P i) (e i)) (he : ∀ i j, e i j ≤ D₁)
    (hne : ∀ i, ∃ x : Fin m → σ → K, (∀ j, x j ∈ X) ∧ blockEval x (P i) ≠ 0)
    (hT : ∀ t : Fin m → σ → K, (∀ j, t j ∈ T) → ∃ i, blockEval t (P i) = 0) :
    ∃ Q : Fin B → MvPolynomial σ K,
      (∀ i, (∃ d ≤ D₁, (Q i).IsHomogeneous d) ∧ ∃ x ∈ X, MvPolynomial.eval x (Q i) ≠ 0) ∧
      ∀ t ∈ T, ∃ i, MvPolynomial.eval t (Q i) = 0 := by
  induction m with
  | zero =>
    exfalso
    obtain ⟨i, hi⟩ := hT (fun j => j.elim0) (fun j => j.elim0)
    obtain ⟨x, -, hx⟩ := hne i
    exact hx (by rw [← hi]; congr 1; exact Subsingleton.elim _ _)
  | succ m ih =>
    choose x hxX hx using hne
    by_cases hcov : ∀ t ∈ T, ∃ i, MvPolynomial.eval t (headPoly (Fin.tail (x i)) (P i)) = 0
    · refine ⟨fun i => headPoly (Fin.tail (x i)) (P i), fun i => ⟨⟨e i 0, he i 0,
        isHomogeneous_headPoly _ (hP i)⟩, x i 0, hxX i 0, ?_⟩, hcov⟩
      rw [eval_headPoly, Fin.cons_self_tail]
      exact hx i
    · push Not at hcov
      obtain ⟨t₁, ht₁, hne₁⟩ := hcov
      refine ih (fun i => tailPoly t₁ (P i)) (fun i j => e i j.succ)
        (fun i => isBlockHomogeneous_tailPoly t₁ (hP i)) (fun i j => he i j.succ) ?_ ?_
      · intro i
        refine ⟨Fin.tail (x i), fun j => hxX i j.succ, ?_⟩
        rw [eval_tailPoly, ← eval_headPoly]
        exact hne₁ i
      · intro t ht
        obtain ⟨i, hi⟩ := hT (Fin.cons t₁ t) (fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · simpa using ht₁
          · simpa using ht j)
        exact ⟨i, by rw [eval_tailPoly]; exact hi⟩

end EffectiveUniformMM
