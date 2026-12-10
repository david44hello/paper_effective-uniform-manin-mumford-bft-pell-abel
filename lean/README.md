# Lean companion: Uniform Manin–Mumford in All Dimensions, Higher-Dimensional Bogomolov–Fu–Tschinkel, and Abel's (1826) Pell Problem Are Effective

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_effective-uniform-manin-mumford-bft-pell-abel).

This Lean library proves supporting results of the paper from Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) and Mathlib. No claim of the paper is proved here from a cited result; proof steps
of Lemma 6.2 and Theorem 4 take the uniqueness of the `g¹₂` (Hartshorne, Ch. IV, Prop. 5.3) as an explicit
hypothesis. The
paper's main results are NOT proved here: Theorems 1–5 (effective uniform Manin–Mumford, Bogomolov–Fu–Tschinkel and
Kummer rigidity, the uniform Abel–Pell theorem, Baker–Poonen, moduli exhaustion) are not formalized. They rest on
abelian varieties, Jacobians, Siegel compactifications and the cited statements of Alpöge (2026), which are
unrefereed and given there as statements only.

| Paper | Lean (namespace `EffectiveUniformMM`) |
|---|---|
| Proposition 5.1, (a) ⇔ (c) and (iii), Abel's theorem: for `D` monic squarefree of degree `2g + 2`, the Pell equation `A² - D B² = 1` (`B ≠ 0`) is solvable iff the continued fraction of `√D` is eventually periodic; with `N` the least degree of `A`, the minimal period is at most `2(N - g)` | `abel_pell` |
| Proposition 5.1, (a) ⇔ (b): solvable iff `∫ h dx / √D` is elementary for some `h` of degree `g` ("elementary" in Liouville's form; algebraically closed field of characteristic `0`) | `abel_elementary` |
| Proposition 5.1(i), (ii): with `N` the least degree of `A` such that `A² - D B²` is a nonzero constant, the degrees of such `A` are the multiples of `N`; `B ∣ A'`, `h = A'/B` has degree `g` and `d log(A + B√D)/dx = h/√D` | `pell_degrees`, `pell_logDeriv` |
| Lemma 3.2 in full: level-`4`/level-`8` theta addition, projective pinning of `ι₄(u)` and `(ι₄(u+v), ι₄(u-v))`, the two Riemann–Frobenius duplications, bidegree `(3,1)` and `(4,0)` | `levelTheta_four_add_mul_sub`, `pin_iff`, `pin_add_sub_iff`, `theta_half_sq`, `theta_half_mul_theta_half`, `exists_bidegree_three_one`, `exists_quartic_thetaNull` |
| Lemma 5.4, first claim, and the irreducibility in its second sentence (through the theta transformation formula for `Sp_2g(ℤ)` up to a nonzero constant); the step into the hyperelliptic locus is not formalized | `exists_admissible_thetaNull_eq_zero`, `not_reducible_of_admissible_ne_zero`, `exists_theta_siegelAct` |
| Lemma 3.6, the covering half (not the Bézout count of components) | `grid_covering` |
| Proposition 4.2, the coset classification for abelian groups (not the polarization condition, the closed embedding of (3), or special subvarieties) | `kummer_coset_iff`, `kummer_full`, `kummer_parity` |
| Propositions 2.1 and 2.2, algebraic parts; Theorem 2.5, fibre indices; Lemma 2.6, numerical part; Lemma 3.1(1) | listed in `CLAIM_MAP.tsv` |

What is proved, what is taken as given with its source, and how the release was checked:
[WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` gives every numbered claim of the paper with its status.

## How to verify

Install [elan](https://github.com/leanprover/elan) and bubblewrap (`bwrap`). In this folder, run

```sh
lake exe cache get && lake comparator --config=comparator.json --paranoid
```

It checks that `RegistrySolution.lean` proves the three statements of `RegistryChallenge.lean` (`abel_pell`,
`abel_elementary` and `lem_3_2`, which is Lemma 3.2 in full) using only the three standard axioms. It ends with

```text
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
