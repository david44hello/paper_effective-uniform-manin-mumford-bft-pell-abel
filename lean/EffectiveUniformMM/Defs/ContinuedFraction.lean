/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial continued fractions at infinity: definitions

`K((1/X))` is modelled by `LaurentSeries K`, whose variable stands for `1/X`; the embedding
`toInf` sends `X` to the inverse of the variable. `polyPart f` is the polynomial part of `f`
(the terms of nonnegative degree in `X`); the partial quotients of the continued fraction
`f = [a₀; a₁, a₂, …]` are `aₙ = partialQuot f n`, where `α₀ = f`, `aₙ = polyPart αₙ` and
`αₙ₊₁ = 1 / (αₙ - aₙ)`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial

variable {K : Type*} [Field K]

/-- The embedding `K[X] → K((1/X))`. The variable of `LaurentSeries K` is `1/X`. -/
noncomputable def toInf (K : Type*) [Field K] : K[X] →+* LaurentSeries K :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K))

/-- The polynomial part of a Laurent series in `1/X`. -/
noncomputable def polyPart (f : LaurentSeries K) : K[X] :=
  ∑ n ∈ Finset.range ((-f.order).toNat + 1), Polynomial.monomial n (f.coeff (-(n : ℤ)))

/-- The complete quotients `α₀ = f`, `αₙ₊₁ = 1 / (αₙ - polyPart αₙ)`. -/
noncomputable def completeQuot (f : LaurentSeries K) : ℕ → LaurentSeries K
  | 0 => f
  | n + 1 => (completeQuot f n - toInf K (polyPart (completeQuot f n)))⁻¹

/-- The partial quotients `aₙ = polyPart αₙ` of the continued fraction of `f`. -/
noncomputable def partialQuot (f : LaurentSeries K) (n : ℕ) : K[X] :=
  polyPart (completeQuot f n)

end EffectiveUniformMM
