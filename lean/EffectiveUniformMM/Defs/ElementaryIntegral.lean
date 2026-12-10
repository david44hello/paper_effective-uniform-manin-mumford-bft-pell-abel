/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.ContinuedFraction

/-!
# Elementary integrals on the curve `y² = D(x)`: definitions

Everything takes place in `K((1/X))`, where `s` is a square root of `D`. The function field
`K(x)(√D)` is the set of series `f` with `e f = a + b s` for polynomials `a, b, e`, `e ≠ 0`.
The derivation `d/dx` is written with the Euler operator: if `t = 1/X`, then
`d/dx = -t · (t d/dt)`.

By Liouville's theorem, an element `ω` of the function field has an elementary integral exactly
when `ω = dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with constants `cᵢ` and with `v, uᵢ` in the function field;
`HasLiouvilleForm` is this condition.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial HahnSeries

variable {K : Type*} [Field K]

theorem euler_support_isPWO (f : LaurentSeries K) :
    (Function.support fun n : ℤ => (n : K) * f.coeff n).IsPWO :=
  f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn

/-- The Euler operator `t d/dt` on Laurent series in `t`. -/
def euler (f : LaurentSeries K) : LaurentSeries K where
  coeff n := (n : K) * f.coeff n
  isPWO_support' := euler_support_isPWO f

/-- The derivation `d/dx` on `K((1/X))`. -/
noncomputable def ddx (f : LaurentSeries K) : LaurentSeries K :=
  -(HahnSeries.single (1 : ℤ) (1 : K) * euler f)

/-- `f` lies in the function field `K(x)(s)`. -/
def InCurveField (s f : LaurentSeries K) : Prop :=
  ∃ a b e : K[X], e ≠ 0 ∧ toInf K e * f = toInf K a + toInf K b * s

/-- `ω = dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with `v, uᵢ ∈ K(x)(s)`, `uᵢ ≠ 0` and constants `cᵢ`. -/
def HasLiouvilleForm (s ω : LaurentSeries K) : Prop :=
  ∃ (r : ℕ) (c : Fin r → K) (u : Fin r → LaurentSeries K) (v : LaurentSeries K),
    InCurveField s v ∧ (∀ i, InCurveField s (u i) ∧ u i ≠ 0) ∧
      ω = ddx v + ∑ i, HahnSeries.C (c i) * (ddx (u i) / u i)

end EffectiveUniformMM
