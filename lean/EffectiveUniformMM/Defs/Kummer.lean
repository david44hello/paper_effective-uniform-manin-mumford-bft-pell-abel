/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Kummer quotients of products of abelian groups: definitions

For a product `A = ∏ i, C i` of abelian groups, the Kummer map of a product of indecomposable
principally polarized abelian varieties identifies two points exactly when they differ by a sign
in each factor. `IsKummer π` records this property of a map `π` out of `A`.
-/

@[expose] public section

namespace EffectiveUniformMM

/-- The fibres of `π` are the orbits of independent sign changes of the factors. -/
def IsKummer {ι : Type*} {C : ι → Type*} [∀ i, AddCommGroup (C i)] {X : Type*}
    (π : (∀ i, C i) → X) : Prop :=
  ∀ x y, π x = π y ↔ ∀ i, y i = x i ∨ y i = -x i

/-- A subgroup is `2`-divisible: each element is twice an element of the subgroup. -/
def TwoDivisible {A : Type*} [AddCommGroup A] (B : AddSubgroup A) : Prop :=
  ∀ b ∈ B, ∃ c ∈ B, b = c + c

end EffectiveUniformMM
