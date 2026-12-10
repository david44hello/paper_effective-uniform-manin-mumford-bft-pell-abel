# What to read — Lean companion to "Uniform Manin–Mumford in All Dimensions, Higher-Dimensional Bogomolov–Fu–Tschinkel, and Abel's (1826) Pell Problem Are Effective"

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## 1. In one paragraph

Lean proves supporting results of the paper, not its main results. Theorems 1–5 are not formalized. What Lean
proves, from its three standard axioms and Mathlib, with no claim resting on a cited result: Abel's theorem on the
polynomial Pell equation (Proposition 5.1, all parts except (d) and except the identification of `N` with the order
of `δ_D` in (i); (b) in Liouville's form), the genus-`g` theta addition lemma (Lemma 3.2, in full), the first claim
of Lemma 5.4 and the irreducibility in its second sentence (with the theta transformation formula for `Sp_2g(ℤ)` up
to a nonzero constant), the covering half of Lemma 3.6, the group core of Proposition 4.2, the algebraic parts of
Propositions 2.1–2.2, Lemma 3.1(1), numerical parts of Lemma 2.6, Appendix A.3, Appendix B.1 and Section 6, and
steps of the proofs of Lemmas 3.1(2) and 3.7(1) and of Proposition 5.7. Section 4a names
the one thing taken as given.

## 2. Read in this order

1. `RegistryChallenge.lean`: the three compared statements and every definition they use, in about 230 lines.
2. `CLAIM_MAP.tsv`: every numbered claim of the paper, its status and its Lean names.
3. `EffectiveUniformMM/Defs/`: the definitions of the library (`ContinuedFraction.lean`, `ElementaryIntegral.lean`,
   `Theta.lean`, `Kummer.lean`).
4. `PROOF_STEPS.tsv`: steps of the paper's proofs that the library proves, with one line on each route.

## 3. How the definitions model the paper

- `K((1/X))` is `LaurentSeries K` with variable `t = 1/X`; `toInf : K[X] → K((1/X))` sends `X` to `t⁻¹`.
  `partialQuot s n` is the `n`-th partial quotient of the continued fraction of `s`.
- `N` is the least degree of `A` over the solutions of `A² - D B² = 1` with `B ≠ 0`. The paper defines `N` as the
  order of `δ_D` in the Jacobian; the two agree over `ℂ` by Proposition 5.1(i), whose Jacobian part is not formalized.
- "Elementary" is Liouville's form: `h/√D = dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with constants `cᵢ` and `v, uᵢ` in the function
  field `K(x)(√D)` (`HasLiouvilleForm`). Liouville's theorem, which says that an elementary integral has this form, is
  not formalized; the Lean statement uses the form itself.
- `theta a b z τ` is the series `∑_{n ∈ ℤ^g} exp(π i (n+a)ᵀ τ (n+a) + 2π i (n+a)ᵀ (z+b))` for real `a, b`;
  `summable_theta` shows it converges on the Siegel upper half-space (`IsSiegel`). `levelTheta N k z τ` is
  `θ[k/N; 0](N z, N τ)`; `thetaPoint N z τ` is the coordinate vector of `ι_N(z)`.

## 4. Where the Lean route differs from the printed proof

- Proposition 5.1, `L ≤ 2(N - g)`: the printed proof gives `L ≤ 2 L₀` without a reason. Lean proves it by the
  reflection `Q_(L₀ - j) = c^((-1)^j) Q_j` of the quasi-period, for either parity of `L₀` (`cfPQ_reflect`).
- Proposition 5.1, the square root of `D`: Lean proves that it exists in `K((1/X))` (Hensel's lemma: Mathlib's
  `HenselianRing` structure of `PowerSeries K`, `HenselianRing.is_henselian`) and states the theorem for either root.
- Lemma 5.4: the printed proof uses an orthogonal splitting and parity forms on it. Lean derives the splitting from
  `γ` and Mumford's standard hyperelliptic system, and links it to theta-nulls through the transformation formula. In
  the case `λ = 1` the printed proof uses the rank of the Gram matrix `J - I`; Lean runs the `λ = 0` argument on the
  other summand. The theta multiplier (an 8th root of unity) is not determined; the constant is only shown nonzero.
- Proposition 5.7, proof: `θ(x) ≥ x/2` for `20 ≤ x < 11555` is proved on an explicit chain of primes whose
  inequalities the kernel checks (`decide +kernel`); for larger `x` Mathlib's `Chebyshev.theta_ge` gives it.
- Proposition 2.1(3): the dimension is proved as the dimension of the `(-1)`-eigenspace of `ad(μ₀)`; the period
  domain itself is not formalized.
- Appendix B.1, Step 2: only the `F₂` count and the slope arithmetic; the boundary-divisor and bigness statements are
  geometry and are not formalized.
- Lemma 6.2: the library proves the injectivity of the difference map given the `g¹₂` fact as the explicit
  hypothesis `SumsOfPairs`; this is a proof step, not a claim of the map, and Lemma 6.2 itself is not formalized.

## 4a. Taken as given

- `SumsOfPairs j i` (`Packets/Counting.lean`): two pairs of points with the same sum agree up to order or are both
  of the form `(P, i P)`. For an Abel–Jacobi map `j` of a curve of genus at least two, with `i` the hyperelliptic
  involution when the curve is hyperelliptic (any injective `i` otherwise), this is the uniqueness of the `g¹₂`
  (Hartshorne, *Algebraic Geometry*, Ch. IV, Prop. 5.3; refereed). It is a hypothesis of
  `delta_three_injOn`, `delta_two_fibre`, `torsion_packets_three` and `torsion_packets_two` only: proof steps of
  Lemma 6.2 and Theorem 4. No row of `CLAIM_MAP.tsv` rests on it.
- Nothing else. The cited statements of Alpöge (2026) are not used by any Lean statement.

## 5. What Mathlib supplies

Hahn and Laurent series, Hensel's lemma for power series (`HenselianRing`), the Euler operator built on `HahnSeries`, `RatFunc`
and its fraction-field structure, unconditional sums (`tsum`) and their summability, the identity theorem for
analytic functions on a line, Fourier coefficients on the unit torus (`UnitAddTorus.mFourier`), Mathlib's symplectic group, `MvPolynomial` with
weighted homogeneity, the Riemann zeta function at negative odd integers, and `Finset`/`Fintype` counting.

## 6. How the release was checked

- `scripts/check.sh`: builds the library from its sources, scans every `.lean` file for forbidden constructs
  (`sorry` is allowed only as the three open proofs of `RegistryChallenge.lean`), and checks that `AUDIT.md` is
  exactly Lean's `#print axioms` report for every declaration named in `CLAIM_MAP.tsv` (`scripts/audit.py`).
- `scripts/kernel_replay.sh`: replays every declaration of the library with Lean's kernel (`leanchecker`) and
  re-checks an export of it, with its Mathlib and core dependencies, with six independent checkers (`leanchecker`,
  its paranoid mode, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- `lake comparator --config=comparator.json --paranoid` (the README's command), and once more with the standalone
  checker nanoda 0.4.32 as an external kernel.
- `PrintAxioms.lean`: `lake env lean PrintAxioms.lean` prints the axioms of the headline theorems.

The results of these runs on the released commit are recorded at the release.
