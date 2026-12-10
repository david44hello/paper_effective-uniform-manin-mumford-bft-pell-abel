/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Comparator challenge — Abel's theorem on the polynomial Pell equation and the genus-`g` theta addition lemma

From the paper "Uniform Manin–Mumford in All Dimensions, Higher-Dimensional Bogomolov–Fu–Tschinkel,
and Abel's (1826) Pell Problem Are Effective".

Statement side only: each compared theorem below is deliberately left open. The proofs are in
`RegistrySolution.lean` and the library `EffectiveUniformMM/`, from Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) and Mathlib, with no cited hypothesis.

Compared here:
* `abel_pell` — Proposition 5.1, (a) ⇔ (c) with the period bound of (iii): for `D` monic and
  squarefree of degree `2g + 2` (any `g`, any field with `2 ≠ 0`), the Pell equation
  `A² - D B² = 1` with `B ≠ 0` is solvable if and only if the continued fraction of `√D` in
  `K((1/X))` is eventually periodic; every solution has `deg A ≥ g + 1` and gives a period of length
  at most `2 (deg A - g)`. With `N` the least degree of `A`, the minimal period is at most `2 (N - g)`.
* `abel_elementary` — Proposition 5.1, (a) ⇔ (b), over an algebraically closed field of
  characteristic `0`. "Elementary" is taken in Liouville's form: `h dx / √D` equals
  `dv + ∑ cᵢ duᵢ / uᵢ` with constants `cᵢ` and `v, uᵢ` in the function field `K(x)(√D)`.
* `lem_3_2` — Lemma 3.2 in full: the level-`4`/level-`8` addition formula, the projective pinning of
  `ι₄(u)` and of `(ι₄(u + v), ι₄(u - v))` by the cross-ratio equations, the two Riemann–Frobenius
  duplication formulas, and the integral polynomials of bidegree `(3, 1)` and `(4, 0)`.

NOT formalized: Theorems 1–5 of the paper (Manin–Mumford, Bogomolov–Fu–Tschinkel, the uniform
Abel–Pell theorem, Baker–Poonen, moduli exhaustion) and condition (d) of Proposition 5.1 (torsion in
the Jacobian). They rest on abelian varieties, Jacobians, compactifications and cited results that
are not formalized here. The companion library proves further supporting steps, which are not
compared; `CLAIM_MAP.tsv` lists every numbered claim of the paper with its status.
-/

@[expose] public section

namespace EffectiveUniformMMRegistry

open Polynomial Matrix

/-! ## Continued fractions and elementary integrals in `K((1/X))` -/

/-- The embedding `K[X] → K((1/X))`. The variable of `LaurentSeries K` is `1/X`. -/
noncomputable def toInf (K : Type*) [Field K] : K[X] →+* LaurentSeries K :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K))

/-- The polynomial part of a Laurent series in `1/X` (its terms of degree `≥ 0` in `X`). -/
noncomputable def polyPart {K : Type*} [Field K] (f : LaurentSeries K) : K[X] :=
  ∑ n ∈ Finset.range ((-f.order).toNat + 1), Polynomial.monomial n (f.coeff (-(n : ℤ)))

/-- The complete quotients `α₀ = f`, `αₙ₊₁ = 1 / (αₙ - polyPart αₙ)`. -/
noncomputable def completeQuot {K : Type*} [Field K] (f : LaurentSeries K) :
    ℕ → LaurentSeries K
  | 0 => f
  | n + 1 => (completeQuot f n - toInf K (polyPart (completeQuot f n)))⁻¹

/-- The partial quotients `aₙ = polyPart αₙ` of the continued fraction `f = [a₀; a₁, a₂, …]`. -/
noncomputable def partialQuot {K : Type*} [Field K] (f : LaurentSeries K) (n : ℕ) : K[X] :=
  polyPart (completeQuot f n)

/-- The Euler operator `t d/dt` on Laurent series in `t = 1/X`. -/
def euler {K : Type*} [Field K] (f : LaurentSeries K) : LaurentSeries K where
  coeff n := (n : K) * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn

/-- The derivation `d/dx = -t · (t d/dt)` on `K((1/X))`. -/
noncomputable def ddx {K : Type*} [Field K] (f : LaurentSeries K) : LaurentSeries K :=
  -(HahnSeries.single (1 : ℤ) (1 : K) * euler f)

/-- `f` lies in the function field `K(x)(s)`: `e f = a + b s` for polynomials `a, b, e`, `e ≠ 0`. -/
def InCurveField {K : Type*} [Field K] (s f : LaurentSeries K) : Prop :=
  ∃ a b e : K[X], e ≠ 0 ∧ toInf K e * f = toInf K a + toInf K b * s

/-- Liouville's form: `ω = dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with `v, uᵢ ∈ K(x)(s)`, `uᵢ ≠ 0`, constants
`cᵢ`. By Liouville's theorem this says that `∫ ω dx` is elementary. -/
def HasLiouvilleForm {K : Type*} [Field K] (s ω : LaurentSeries K) : Prop :=
  ∃ (r : ℕ) (c : Fin r → K) (u : Fin r → LaurentSeries K) (v : LaurentSeries K),
    InCurveField s v ∧ (∀ i, InCurveField s (u i) ∧ u i ≠ 0) ∧
      ω = ddx v + ∑ i, HahnSeries.C (c i) * (ddx (u i) / u i)

/-! ## Genus-`g` theta functions -/

/-- `τ` lies in the Siegel upper half-space `ℍ_g`: symmetric with positive-definite imaginary
part. -/
def IsSiegel {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  τ.IsSymm ∧ (τ.map Complex.im).PosDef

/-- The theta series `θ[a; b](z, τ) = ∑_{n ∈ ℤ^g} exp(π i (n+a)ᵀ τ (n+a) + 2 π i (n+a)ᵀ (z+b))`
with real characteristics `a, b ∈ ℝ^g`. -/
noncomputable def theta {g : ℕ} (a b : Fin g → ℝ) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp
    (Real.pi * Complex.I *
        ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ τ *ᵥ (fun i => ((n i : ℂ) + a i))) +
      2 * Real.pi * Complex.I * ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ (fun i => z i + b i)))

/-- The level-`N` theta function `θ_{k/N}(τ, z) = θ[k/N; 0](N z, N τ)`, `k ∈ ℤ^g`. -/
noncomputable def levelTheta {g : ℕ} (N : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  theta (fun i => (k i : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)

/-- Reduction of an index `k ∈ ℤ^g` modulo `N`. -/
def reduceMod {g : ℕ} (N : ℕ) [NeZero N] (k : Fin g → ℤ) : Fin g → Fin N :=
  fun i => Fin.ofNat N (k i % N).toNat

/-- The homogeneous coordinates `(θ_{k/N}(τ, z))_k`, `k ∈ {0, …, N-1}^g`, of the point `ι_N(z)` of
the level-`N` theta embedding. -/
noncomputable def thetaPoint {g : ℕ} (N : ℕ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g → Fin N) → ℂ :=
  fun k => levelTheta N (fun i => ((k i).val : ℤ)) z τ

/-- Two coordinate vectors represent the same point of projective space. -/
def SameProjPoint {ι : Type*} (x y : ι → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ x = c • y

/-- The bilinear form `R_{k,l}(y, y') = ∑_ε y_{(4ε+k+l)/8} y'_{(4ε+k-l)/8}` in level-`8`
coordinates, indices reduced modulo `8`. -/
def crossSum {g : ℕ} (y y' : (Fin g → Fin 8) → ℂ) (k l : Fin g → Fin 4) : ℂ :=
  ∑ ε : Fin g → Fin 2,
    y (reduceMod 8 fun i => 4 * ((ε i).val : ℤ) + ((k i).val : ℤ) + ((l i).val : ℤ)) *
      y' (reduceMod 8 fun i => 4 * ((ε i).val : ℤ) + ((k i).val : ℤ) - ((l i).val : ℤ))

/-! ## The compared theorems -/

/-- **Abel's theorem (Proposition 5.1, (a) ⇔ (c), with the period bound of (iii)).** Let `D` be
monic and squarefree of degree `2g + 2` over a field with `2 ≠ 0`. Then `D` has a square root `s` in
`K((1/X))`, and for either square root: the Pell equation `A² - D B² = 1` has a solution with
`B ≠ 0` if and only if the continued fraction of `s` is eventually periodic. Every solution has
`deg A ≥ g + 1` and gives a period of length `L ≤ 2 (deg A - g)`, valid from the first partial
quotient after the integral part. -/
theorem abel_pell {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {g : ℕ} {D : K[X]} (hD : D.Monic)
    (hsq : Squarefree D) (hdeg : D.natDegree = 2 * g + 2) :
    (∃ s : LaurentSeries K, s ^ 2 = toInf K D) ∧
    ∀ s : LaurentSeries K, s ^ 2 = toInf K D →
      ((∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1) ↔
        ∃ L ≥ 1, ∃ n₀, ∀ n ≥ n₀, partialQuot s (n + L) = partialQuot s n) ∧
      ∀ A B : K[X], B ≠ 0 → A ^ 2 - D * B ^ 2 = 1 →
        g + 1 ≤ A.natDegree ∧ ∃ L, 1 ≤ L ∧ L ≤ 2 * (A.natDegree - g) ∧
          ∀ n ≥ 1, partialQuot s (n + L) = partialQuot s n :=
  sorry

/-- **Abel's theorem on elementary integrals (Proposition 5.1, (a) ⇔ (b)).** Let `K` be
algebraically closed of characteristic `0`, and `D` squarefree of degree `2g + 2` with square root
`s` in `K((1/X))`. The Pell equation `A² - D B² = 1` has a solution with `B ≠ 0` if and only if
some polynomial `h` of degree exactly `g` makes `∫ h dx / √D` elementary in Liouville's form:
`h / s = dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with constants `cᵢ` and `v, uᵢ` in `K(x)(s)`. Such an `s` exists:
the leading coefficient of `D` is a square in `K`, and `abel_pell` gives a root for the monic part. -/
theorem abel_elementary {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ} {D : K[X]}
    {s : LaurentSeries K} (hsq : Squarefree D) (hdeg : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) :
    (∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1) ↔
      ∃ h : K[X], h ≠ 0 ∧ h.natDegree = g ∧ HasLiouvilleForm s (toInf K h / s) :=
  sorry

/-- **Lemma 3.2 (level-`4`/level-`8` theta addition and genus-`g` Riemann–Frobenius
duplication).** For `τ ∈ ℍ_g`:
1. the addition formula `θ_{k/4}(u+v) θ_{l/4}(u-v) = ∑_ε θ_{(4ε+k+l)/8}(u) θ_{(4ε+k-l)/8}(v)`
   for all `k, l ∈ ℤ^g`;
2. pinning of `ι₄(u)`: if `y, y₀` represent `ι₈(u), ι₈(0)`, a nonzero `x` satisfies
   `x_k x_l R_{k',l'}(y, y₀) = x_{k'} x_{l'} R_{k,l}(y, y₀)` for all indices if and only if `x`
   represents `ι₄(u)`;
3. pinning of `(ι₄(u+v), ι₄(u-v))`: if `y, y'` represent `ι₈(u), ι₈(v)`, nonzero `x, w` satisfy
   `x_k w_l R_{k',l'}(y, y') = x_{k'} w_{l'} R_{k,l}(y, y')` for all indices if and only if `x`
   represents `ι₄(u+v)` and `w` represents `ι₄(u-v)`;
4. for `p, q ∈ {0,1}^g`, `θ[p/2; q/2](z,τ)² = ∑_ε (-1)^{(ε+p)·q} θ[ε/2;0](0,2τ) θ[(ε+p)/2;0](2z,2τ)`;
5. for `p, p' ∈ {0,1}^g`, `θ[p/2;0](2z,2τ) θ[p'/2;0](2z,2τ) = ∑_δ θ_{(2δ+p+p')/4}(z) θ_{(2δ+p-p')/4}(0)`;
6. for half-integer characteristics `η₁ = (α₁, β₁)`, `η₂ = (α₂, β₂)` there is one integral
   polynomial of bidegree `(3, 1)` in `(ι₄(0), ι₄(z))` equal to `θ[η₁](z,τ)² θ[η₂](z,τ)²` for all
   `τ` and `z`, and one integral quartic form in `ι₄(0)` equal to `θ[η₁](0,τ)² θ[η₂](0,τ)²`. -/
theorem lem_3_2 {g : ℕ} :
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ (k l : Fin g → ℤ) (u v : Fin g → ℂ),
      levelTheta 4 k (u + v) τ * levelTheta 4 l (u - v) τ =
        ∑ ε : Fin g → Fin 2,
          levelTheta 8 (fun i => 4 * ((ε i).val : ℤ) + k i + l i) u τ *
            levelTheta 8 (fun i => 4 * ((ε i).val : ℤ) + k i - l i) v τ) ∧
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ (u : Fin g → ℂ)
      (y y₀ : (Fin g → Fin 8) → ℂ) (x : (Fin g → Fin 4) → ℂ),
      SameProjPoint y (thetaPoint 8 u τ) → SameProjPoint y₀ (thetaPoint 8 0 τ) → x ≠ 0 →
      ((∀ k l k' l', x k * x l * crossSum y y₀ k' l' - x k' * x l' * crossSum y y₀ k l = 0) ↔
        SameProjPoint x (thetaPoint 4 u τ))) ∧
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ (u v : Fin g → ℂ)
      (y y' : (Fin g → Fin 8) → ℂ) (x w : (Fin g → Fin 4) → ℂ),
      SameProjPoint y (thetaPoint 8 u τ) → SameProjPoint y' (thetaPoint 8 v τ) → x ≠ 0 → w ≠ 0 →
      ((∀ k l k' l', x k * w l * crossSum y y' k' l' - x k' * w l' * crossSum y y' k l = 0) ↔
        SameProjPoint x (thetaPoint 4 (u + v) τ) ∧ SameProjPoint w (thetaPoint 4 (u - v) τ))) ∧
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ (p q : Fin g → Fin 2) (z : Fin g → ℂ),
      theta (fun i => ((p i).val : ℝ) / 2) (fun i => ((q i).val : ℝ) / 2) z τ ^ 2 =
        ∑ ε : Fin g → Fin 2,
          (-1 : ℂ) ^ (∑ i, ((ε i).val + (p i).val) * (q i).val) *
            theta (fun i => ((ε i).val : ℝ) / 2) 0 0 ((2 : ℂ) • τ) *
            theta (fun i => ((ε i).val : ℝ) / 2 + ((p i).val : ℝ) / 2) 0
              ((2 : ℂ) • z) ((2 : ℂ) • τ)) ∧
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ (p p' : Fin g → Fin 2) (z : Fin g → ℂ),
      theta (fun i => ((p i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) *
          theta (fun i => ((p' i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) =
        ∑ δ : Fin g → Fin 2,
          levelTheta 4 (fun i => 2 * ((δ i).val : ℤ) + ((p i).val : ℤ) + ((p' i).val : ℤ)) z τ *
            levelTheta 4 (fun i => 2 * ((δ i).val : ℤ) + ((p i).val : ℤ) - ((p' i).val : ℤ))
              0 τ) ∧
    (∀ α₁ β₁ α₂ β₂ : Fin g → Fin 2,
      (∃ P : MvPolynomial ((Fin g → Fin 4) ⊕ (Fin g → Fin 4)) ℤ,
        P.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (3, 1) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ → ∀ z : Fin g → ℂ,
          theta (fun i => ((α₁ i).val : ℝ) / 2) (fun i => ((β₁ i).val : ℝ) / 2) z τ ^ 2 *
              theta (fun i => ((α₂ i).val : ℝ) / 2) (fun i => ((β₂ i).val : ℝ) / 2) z τ ^ 2 =
            MvPolynomial.aeval (Sum.elim (thetaPoint 4 0 τ) (thetaPoint 4 z τ)) P) ∧
      (∃ P : MvPolynomial (Fin g → Fin 4) ℤ, P.IsHomogeneous 4 ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsSiegel τ →
          theta (fun i => ((α₁ i).val : ℝ) / 2) (fun i => ((β₁ i).val : ℝ) / 2) 0 τ ^ 2 *
              theta (fun i => ((α₂ i).val : ℝ) / 2) (fun i => ((β₂ i).val : ℝ) / 2) 0 τ ^ 2 =
            MvPolynomial.aeval (thetaPoint 4 0 τ) P)) :=
  sorry

end EffectiveUniformMMRegistry

end
