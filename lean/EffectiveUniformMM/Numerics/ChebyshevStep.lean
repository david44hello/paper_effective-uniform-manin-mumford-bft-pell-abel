/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.Prime

/-!
# The Chebyshev step and the discriminant scaling

For `p_max ≥ 20` the primes in `(D+1, p_max]` have `∑ log p ≥ p_max/2 - 2(D+1)`. So if
`log M₀ < p_max/2 - 2(D+1)` and `M₀ ≠ 0`, some prime in `(D+1, p_max]` does not divide `M₀`. And
for a monic polynomial of degree `n`, `disc(cⁿ f(X/c)) = c^{n(n-1)} disc(f)`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Real Finset

/-- `log 4 < 2`, since `exp 2 = (exp 1)² > 2² = 4`. -/
private lemma log_four_lt_two : log (4 : ℝ) < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h := Real.add_one_lt_exp (x := 1) one_ne_zero
  nlinarith

/-- `θ(x) - θ(D+1)` is at most the sum of `log p` over the primes in `(D+1, ⌊x⌋]`. -/
private lemma theta_sub_le_sum (D : ℕ) (x : ℝ) :
    Chebyshev.theta x - Chebyshev.theta (D + 1) ≤
      ∑ p ∈ (Ioc (D + 1) ⌊x⌋₊).filter Nat.Prime, log (p : ℝ) := by
  have hfl : ⌊((D : ℝ) + 1)⌋₊ = D + 1 := by exact_mod_cast Nat.floor_natCast (D + 1)
  have hsub : (Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
      (Ioc 0 (D + 1)).filter Nat.Prime ∪ (Ioc (D + 1) ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioc, mem_union] at hp ⊢
    rcases le_or_gt p (D + 1) with h | h
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨⟨h, hp.1.2⟩, hp.2⟩
  have hdisj :
      Disjoint ((Ioc 0 (D + 1)).filter Nat.Prime) ((Ioc (D + 1) ⌊x⌋₊).filter Nat.Prime) := by
    refine disjoint_filter_filter (disjoint_left.2 fun p h1 h2 ↦ ?_)
    simp only [mem_Ioc] at h1 h2
    omega
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ ↦ log (p : ℝ)) fun p _ _ ↦ log_natCast_nonneg p
  rw [sum_union hdisj] at hle
  simp only [Chebyshev.theta, hfl]
  linarith

/-- `θ(a) + ∑_{p ∈ L} log p ≤ θ(b)` for a set `L` of primes in `(a, b]`. -/
private lemma theta_add_le {a b : ℕ} (hab : a ≤ b) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ a < p ∧ p ≤ b) :
    Chebyshev.theta a + ∑ p ∈ L, log (p : ℝ) ≤ Chebyshev.theta b := by
  have hdisj : Disjoint ((Ioc 0 a).filter Nat.Prime) L := by
    refine disjoint_left.2 fun p h1 h2 ↦ ?_
    have := (hL p h2).2.1
    simp only [mem_filter, mem_Ioc] at h1
    omega
  have hsub : (Ioc 0 a).filter Nat.Prime ∪ L ⊆ (Ioc 0 b).filter Nat.Prime := by
    intro p hp
    simp only [mem_union, mem_filter, mem_Ioc] at hp ⊢
    rcases hp with h | h
    · exact ⟨⟨h.1.1, h.1.2.trans hab⟩, h.2⟩
    · obtain ⟨hp, -, hhi⟩ := hL p h
      exact ⟨⟨hp.pos, hhi⟩, hp⟩
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ ↦ log (p : ℝ)) fun p _ _ ↦ log_natCast_nonneg p
  rw [sum_union hdisj] at hle
  simp only [Chebyshev.theta, Nat.floor_natCast]
  linarith

/-- One step of the prime chain: from `log A ≤ θ(a)` to `log (A ∏ L) ≤ θ(b)`. -/
private lemma theta_step {a b A : ℕ} (hA : 0 < A) (h : log (A : ℝ) ≤ Chebyshev.theta a)
    (hab : a ≤ b) (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime ∧ a < p ∧ p ≤ b) :
    0 < A * ∏ p ∈ L, p ∧ log ((A * ∏ p ∈ L, p : ℕ) : ℝ) ≤ Chebyshev.theta b := by
  have hadd := theta_add_le hab L hL
  have hne : ∀ p ∈ L, ((p : ℕ) : ℝ) ≠ 0 := fun p hp ↦ by exact_mod_cast (hL p hp).1.ne_zero
  refine ⟨Nat.mul_pos hA (prod_pos fun p hp ↦ (hL p hp).1.pos), ?_⟩
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (by exact_mod_cast hA.ne') (prod_ne_zero_iff.2 hne),
    Real.log_prod hne]
  linarith

/-- From `log Q ≤ θ(m)` and `3^k ≤ Q²` (so `log Q ≥ k/2`): `(n+1)/2 ≤ θ(n)` for `m ≤ n < k`. -/
private lemma cover {m k n Q : ℕ} (hQ : log (Q : ℝ) ≤ Chebyshev.theta m) (hk : 3 ^ k ≤ Q ^ 2)
    (hmn : m ≤ n) (hnk : n + 1 ≤ k) : ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n := by
  have hQpos : 0 < Q := by
    by_contra h0
    have h3k : 0 < 3 ^ k := by positivity
    rw [show Q = 0 by omega, zero_pow two_ne_zero] at hk
    omega
  have h3 : (1 : ℝ) ≤ log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog : (k : ℝ) * log 3 ≤ 2 * log (Q : ℝ) := by
    have := Real.log_le_log (by positivity)
      (show ((3 ^ k : ℕ) : ℝ) ≤ ((Q ^ 2 : ℕ) : ℝ) by exact_mod_cast hk)
    push_cast at this
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hmono : Chebyshev.theta m ≤ Chebyshev.theta n := Chebyshev.theta_mono (by exact_mod_cast hmn)
  have hnk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-- The product of the primes `≤ 19`. -/
private def chainQ1 : ℕ := 1 * ∏ p ∈
    ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), p

private lemma chain1 : 0 < chainQ1 ∧ log (chainQ1 : ℝ) ≤ Chebyshev.theta (19 : ℕ) :=
  theta_step (a := 0) one_pos (by simp) (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 29`. -/
private def chainQ2 : ℕ := chainQ1 * ∏ p ∈
    ({23, 29} : Finset ℕ), p

private lemma chain2 : 0 < chainQ2 ∧ log (chainQ2 : ℝ) ≤ Chebyshev.theta (29 : ℕ) :=
  theta_step chain1.1 chain1.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 41`. -/
private def chainQ3 : ℕ := chainQ2 * ∏ p ∈
    ({31, 37, 41} : Finset ℕ), p

private lemma chain3 : 0 < chainQ3 ∧ log (chainQ3 : ℝ) ≤ Chebyshev.theta (41 : ℕ) :=
  theta_step chain2.1 chain2.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 59`. -/
private def chainQ4 : ℕ := chainQ3 * ∏ p ∈
    ({43, 47, 53, 59} : Finset ℕ), p

private lemma chain4 : 0 < chainQ4 ∧ log (chainQ4 : ℝ) ≤ Chebyshev.theta (59 : ℕ) :=
  theta_step chain3.1 chain3.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 89`. -/
private def chainQ5 : ℕ := chainQ4 * ∏ p ∈
    ({61, 67, 71, 73, 79, 83, 89} : Finset ℕ), p

private lemma chain5 : 0 < chainQ5 ∧ log (chainQ5 : ℝ) ≤ Chebyshev.theta (89 : ℕ) :=
  theta_step chain4.1 chain4.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 139`. -/
private def chainQ6 : ℕ := chainQ5 * ∏ p ∈
    ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ), p

private lemma chain6 : 0 < chainQ6 ∧ log (chainQ6 : ℝ) ≤ Chebyshev.theta (139 : ℕ) :=
  theta_step chain5.1 chain5.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 229`. -/
private def chainQ7 : ℕ := chainQ6 * ∏ p ∈
    ({149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ), p

private lemma chain7 : 0 < chainQ7 ∧ log (chainQ7 : ℝ) ≤ Chebyshev.theta (229 : ℕ) :=
  theta_step chain6.1 chain6.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 379`. -/
private def chainQ8 : ℕ := chainQ7 * ∏ p ∈
    ({233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
    347, 349, 353, 359, 367, 373, 379} : Finset ℕ), p

private lemma chain8 : 0 < chainQ8 ∧ log (chainQ8 : ℝ) ≤ Chebyshev.theta (379 : ℕ) :=
  theta_step chain7.1 chain7.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 631`. -/
private def chainQ9 : ℕ := chainQ8 * ∏ p ∈
    ({383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
    491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
    613, 617, 619, 631} : Finset ℕ), p

private lemma chain9 : 0 < chainQ9 ∧ log (chainQ9 : ℝ) ≤ Chebyshev.theta (631 : ℕ) :=
  theta_step chain8.1 chain8.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 907`. -/
private def chainQ10 : ℕ := chainQ9 * ∏ p ∈
    ({641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
    881, 883, 887, 907} : Finset ℕ), p

private lemma chain10 : 0 < chainQ10 ∧ log (chainQ10 : ℝ) ≤ Chebyshev.theta (907 : ℕ) :=
  theta_step chain9.1 chain9.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 1187`. -/
private def chainQ11 : ℕ := chainQ10 * ∏ p ∈
    ({911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021,
    1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117,
    1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187} : Finset ℕ), p

private lemma chain11 : 0 < chainQ11 ∧ log (chainQ11 : ℝ) ≤ Chebyshev.theta (1187 : ℕ) :=
  theta_step chain10.1 chain10.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 1483`. -/
private def chainQ12 : ℕ := chainQ11 * ∏ p ∈
    ({1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
    1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
    1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483} : Finset ℕ), p

private lemma chain12 : 0 < chainQ12 ∧ log (chainQ12 : ℝ) ≤ Chebyshev.theta (1483 : ℕ) :=
  theta_step chain11.1 chain11.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 1777`. -/
private def chainQ13 : ℕ := chainQ12 * ∏ p ∈
    ({1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583,
    1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
    1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777} : Finset ℕ), p

private lemma chain13 : 0 < chainQ13 ∧ log (chainQ13 : ℝ) ≤ Chebyshev.theta (1777 : ℕ) :=
  theta_step chain12.1 chain12.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 2087`. -/
private def chainQ14 : ℕ := chainQ13 * ∏ p ∈
    ({1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
    1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
    2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087} : Finset ℕ), p

private lemma chain14 : 0 < chainQ14 ∧ log (chainQ14 : ℝ) ≤ Chebyshev.theta (2087 : ℕ) :=
  theta_step chain13.1 chain13.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 2389`. -/
private def chainQ15 : ℕ := chainQ14 * ∏ p ∈
    ({2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
    2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
    2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389} : Finset ℕ), p

private lemma chain15 : 0 < chainQ15 ∧ log (chainQ15 : ℝ) ≤ Chebyshev.theta (2389 : ℕ) :=
  theta_step chain14.1 chain14.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 2711`. -/
private def chainQ16 : ℕ := chainQ15 * ∏ p ∈
    ({2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531,
    2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
    2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711} : Finset ℕ), p

private lemma chain16 : 0 < chainQ16 ∧ log (chainQ16 : ℝ) ≤ Chebyshev.theta (2711 : ℕ) :=
  theta_step chain15.1 chain15.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 3037`. -/
private def chainQ17 : ℕ := chainQ16 * ∏ p ∈
    ({2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819,
    2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953,
    2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037} : Finset ℕ), p

private lemma chain17 : 0 < chainQ17 ∧ log (chainQ17 : ℝ) ≤ Chebyshev.theta (3037 : ℕ) :=
  theta_step chain16.1 chain16.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 3371`. -/
private def chainQ18 : ℕ := chainQ17 * ∏ p ∈
    ({3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
    3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
    3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371} : Finset ℕ), p

private lemma chain18 : 0 < chainQ18 ∧ log (chainQ18 : ℝ) ≤ Chebyshev.theta (3371 : ℕ) :=
  theta_step chain17.1 chain17.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 3691`. -/
private def chainQ19 : ℕ := chainQ18 * ∏ p ∈
    ({3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
    3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
    3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691} : Finset ℕ), p

private lemma chain19 : 0 < chainQ19 ∧ log (chainQ19 : ℝ) ≤ Chebyshev.theta (3691 : ℕ) :=
  theta_step chain18.1 chain18.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 4019`. -/
private def chainQ20 : ℕ := chainQ19 * ∏ p ∈
    ({3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
    3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
    3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019} : Finset ℕ), p

private lemma chain20 : 0 < chainQ20 ∧ log (chainQ20 : ℝ) ≤ Chebyshev.theta (4019 : ℕ) :=
  theta_step chain19.1 chain19.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 4357`. -/
private def chainQ21 : ℕ := chainQ20 * ∏ p ∈
    ({4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
    4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
    4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357} : Finset ℕ), p

private lemma chain21 : 0 < chainQ21 ∧ log (chainQ21 : ℝ) ≤ Chebyshev.theta (4357 : ℕ) :=
  theta_step chain20.1 chain20.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 4703`. -/
private def chainQ22 : ℕ := chainQ21 * ∏ p ∈
    ({4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493,
    4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637,
    4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703} : Finset ℕ), p

private lemma chain22 : 0 < chainQ22 ∧ log (chainQ22 : ℝ) ≤ Chebyshev.theta (4703 : ℕ) :=
  theta_step chain21.1 chain21.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 5039`. -/
private def chainQ23 : ℕ := chainQ22 * ∏ p ∈
    ({4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
    4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
    4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039} : Finset ℕ), p

private lemma chain23 : 0 < chainQ23 ∧ log (chainQ23 : ℝ) ≤ Chebyshev.theta (5039 : ℕ) :=
  theta_step chain22.1 chain22.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 5417`. -/
private def chainQ24 : ℕ := chainQ23 * ∏ p ∈
    ({5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179,
    5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
    5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417} : Finset ℕ), p

private lemma chain24 : 0 < chainQ24 ∧ log (chainQ24 : ℝ) ≤ Chebyshev.theta (5417 : ℕ) :=
  theta_step chain23.1 chain23.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 5741`. -/
private def chainQ25 : ℕ := chainQ24 * ∏ p ∈
    ({5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
    5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
    5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741} : Finset ℕ), p

private lemma chain25 : 0 < chainQ25 ∧ log (chainQ25 : ℝ) ≤ Chebyshev.theta (5741 : ℕ) :=
  theta_step chain24.1 chain24.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 6091`. -/
private def chainQ26 : ℕ := chainQ25 * ∏ p ∈
    ({5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857,
    5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
    6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091} : Finset ℕ), p

private lemma chain26 : 0 < chainQ26 ∧ log (chainQ26 : ℝ) ≤ Chebyshev.theta (6091 : ℕ) :=
  theta_step chain25.1 chain25.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

/-- The product of the primes `≤ 6421`. -/
private def chainQ27 : ℕ := chainQ26 * ∏ p ∈
    ({6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221,
    6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337,
    6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421} : Finset ℕ), p

private lemma chain27 : 0 < chainQ27 ∧ log (chainQ27 : ℝ) ≤ Chebyshev.theta (6421 : ℕ) :=
  theta_step chain26.1 chain26.2 (by norm_num) _
    (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)

private lemma small1 {n : ℕ} (h1 : 19 ≤ n) (h2 : n < 29) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain1.2 (k := 29) (by decide +kernel) h1 (by omega)

private lemma small2 {n : ℕ} (h1 : 29 ≤ n) (h2 : n < 41) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain2.2 (k := 41) (by decide +kernel) h1 (by omega)

private lemma small3 {n : ℕ} (h1 : 41 ≤ n) (h2 : n < 59) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain3.2 (k := 59) (by decide +kernel) h1 (by omega)

private lemma small4 {n : ℕ} (h1 : 59 ≤ n) (h2 : n < 89) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain4.2 (k := 89) (by decide +kernel) h1 (by omega)

private lemma small5 {n : ℕ} (h1 : 89 ≤ n) (h2 : n < 139) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain5.2 (k := 139) (by decide +kernel) h1 (by omega)

private lemma small6 {n : ℕ} (h1 : 139 ≤ n) (h2 : n < 229) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain6.2 (k := 229) (by decide +kernel) h1 (by omega)

private lemma small7 {n : ℕ} (h1 : 229 ≤ n) (h2 : n < 379) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain7.2 (k := 379) (by decide +kernel) h1 (by omega)

private lemma small8 {n : ℕ} (h1 : 379 ≤ n) (h2 : n < 631) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain8.2 (k := 631) (by decide +kernel) h1 (by omega)

private lemma small9 {n : ℕ} (h1 : 631 ≤ n) (h2 : n < 907) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain9.2 (k := 907) (by decide +kernel) h1 (by omega)

private lemma small10 {n : ℕ} (h1 : 907 ≤ n) (h2 : n < 1187) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain10.2 (k := 1187) (by decide +kernel) h1 (by omega)

private lemma small11 {n : ℕ} (h1 : 1187 ≤ n) (h2 : n < 1483) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain11.2 (k := 1483) (by decide +kernel) h1 (by omega)

private lemma small12 {n : ℕ} (h1 : 1483 ≤ n) (h2 : n < 1777) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain12.2 (k := 1777) (by decide +kernel) h1 (by omega)

private lemma small13 {n : ℕ} (h1 : 1777 ≤ n) (h2 : n < 2087) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain13.2 (k := 2087) (by decide +kernel) h1 (by omega)

private lemma small14 {n : ℕ} (h1 : 2087 ≤ n) (h2 : n < 2389) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain14.2 (k := 2389) (by decide +kernel) h1 (by omega)

private lemma small15 {n : ℕ} (h1 : 2389 ≤ n) (h2 : n < 2711) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain15.2 (k := 2711) (by decide +kernel) h1 (by omega)

private lemma small16 {n : ℕ} (h1 : 2711 ≤ n) (h2 : n < 3037) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain16.2 (k := 3037) (by decide +kernel) h1 (by omega)

private lemma small17 {n : ℕ} (h1 : 3037 ≤ n) (h2 : n < 3371) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain17.2 (k := 3371) (by decide +kernel) h1 (by omega)

private lemma small18 {n : ℕ} (h1 : 3371 ≤ n) (h2 : n < 3691) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain18.2 (k := 3691) (by decide +kernel) h1 (by omega)

private lemma small19 {n : ℕ} (h1 : 3691 ≤ n) (h2 : n < 4019) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain19.2 (k := 4019) (by decide +kernel) h1 (by omega)

private lemma small20 {n : ℕ} (h1 : 4019 ≤ n) (h2 : n < 4357) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain20.2 (k := 4357) (by decide +kernel) h1 (by omega)

private lemma small21 {n : ℕ} (h1 : 4357 ≤ n) (h2 : n < 4703) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain21.2 (k := 4703) (by decide +kernel) h1 (by omega)

private lemma small22 {n : ℕ} (h1 : 4703 ≤ n) (h2 : n < 5039) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain22.2 (k := 5039) (by decide +kernel) h1 (by omega)

private lemma small23 {n : ℕ} (h1 : 5039 ≤ n) (h2 : n < 5417) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain23.2 (k := 5417) (by decide +kernel) h1 (by omega)

private lemma small24 {n : ℕ} (h1 : 5417 ≤ n) (h2 : n < 5741) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain24.2 (k := 5741) (by decide +kernel) h1 (by omega)

private lemma small25 {n : ℕ} (h1 : 5741 ≤ n) (h2 : n < 6091) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain25.2 (k := 6091) (by decide +kernel) h1 (by omega)

private lemma small26 {n : ℕ} (h1 : 6091 ≤ n) (h2 : n < 6421) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain26.2 (k := 6421) (by decide +kernel) h1 (by omega)

private lemma small27 {n : ℕ} (h1 : 6421 ≤ n) (h2 : n < 11555) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n :=
  cover chain27.2 (k := 11555) (by decide +kernel) h1 (by omega)

/-- `(n+1)/2 ≤ θ(n)` for `20 ≤ n < 11555`, by an explicit chain of primes up to `6421`. -/
private lemma theta_nat_small {n : ℕ} (h20 : 20 ≤ n) (hn : n < 11555) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n := by
  rcases lt_or_ge n 29 with h | h
  · exact small1 (by omega) h
  rcases lt_or_ge n 41 with h | h
  · exact small2 (by omega) h
  rcases lt_or_ge n 59 with h | h
  · exact small3 (by omega) h
  rcases lt_or_ge n 89 with h | h
  · exact small4 (by omega) h
  rcases lt_or_ge n 139 with h | h
  · exact small5 (by omega) h
  rcases lt_or_ge n 229 with h | h
  · exact small6 (by omega) h
  rcases lt_or_ge n 379 with h | h
  · exact small7 (by omega) h
  rcases lt_or_ge n 631 with h | h
  · exact small8 (by omega) h
  rcases lt_or_ge n 907 with h | h
  · exact small9 (by omega) h
  rcases lt_or_ge n 1187 with h | h
  · exact small10 (by omega) h
  rcases lt_or_ge n 1483 with h | h
  · exact small11 (by omega) h
  rcases lt_or_ge n 1777 with h | h
  · exact small12 (by omega) h
  rcases lt_or_ge n 2087 with h | h
  · exact small13 (by omega) h
  rcases lt_or_ge n 2389 with h | h
  · exact small14 (by omega) h
  rcases lt_or_ge n 2711 with h | h
  · exact small15 (by omega) h
  rcases lt_or_ge n 3037 with h | h
  · exact small16 (by omega) h
  rcases lt_or_ge n 3371 with h | h
  · exact small17 (by omega) h
  rcases lt_or_ge n 3691 with h | h
  · exact small18 (by omega) h
  rcases lt_or_ge n 4019 with h | h
  · exact small19 (by omega) h
  rcases lt_or_ge n 4357 with h | h
  · exact small20 (by omega) h
  rcases lt_or_ge n 4703 with h | h
  · exact small21 (by omega) h
  rcases lt_or_ge n 5039 with h | h
  · exact small22 (by omega) h
  rcases lt_or_ge n 5417 with h | h
  · exact small23 (by omega) h
  rcases lt_or_ge n 5741 with h | h
  · exact small24 (by omega) h
  rcases lt_or_ge n 6091 with h | h
  · exact small25 (by omega) h
  rcases lt_or_ge n 6421 with h | h
  · exact small26 (by omega) h
  exact small27 h hn

/-- `(n+1)/2 ≤ θ(n)` for `n ≥ 11000`, from Chebyshev's bound
`θ(n) ≥ n log 2 - log(n+1) - 2√n log n`. -/
private lemma theta_nat_large {n : ℕ} (hn : 11000 ≤ n) :
    ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta n := by
  have hcheb := Chebyshev.theta_ge n
  set x : ℝ := (n : ℝ) with hxdef
  have hx : (11000 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hn
  have hx0 : 0 ≤ x := by linarith
  -- `v = x^{1/8}`, written with square roots
  set v := √(√(√x)) with hvdef
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv4 : v ^ 4 = √x := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hvdef, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hv8 : v ^ 8 = x := by
    rw [show v ^ 8 = (v ^ 4) ^ 2 by ring, hv4, Real.sq_sqrt hx0]
  have hv : 16 / 5 ≤ v := by
    by_contra h
    have h8 : v ^ 8 < (16 / 5) ^ 8 := pow_lt_pow_left₀ (lt_of_not_ge h) hv0 (by norm_num)
    norm_num at h8
    linarith
  have hv1 : 0 < v := by linarith
  -- `log v ≤ v / e ≤ 1000 v / 2718`
  have hlogv : 2718 * log v ≤ 1000 * v := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv1 (Real.exp_pos 1))
    rw [Real.log_div hv1.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have he : (2718 : ℝ) / 1000 < exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have h2 : v / exp 1 * exp 1 = v := div_mul_cancel₀ v (Real.exp_pos 1).ne'
    nlinarith
  have hlogx : log x = 8 * log v := by rw [← hv8, Real.log_pow]; norm_num
  have hlog1 : log (x + 1) ≤ log 2 + log x := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : (693 : ℝ) / 1000 < log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hl2' : log 2 < (694 : ℝ) / 1000 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  rw [← hv4, hlogx, show 2 * v ^ 4 * (8 * log v) = 16 * (v ^ 4 * log v) by ring] at hcheb
  rw [hlogx] at hlog1
  -- the remaining inequality is linear in `x, v, v⁵, log v, v⁴ log v`
  have h3 : (16 / 5) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
  have h4 : (16 / 5) ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
  have hA : x * (693 / 1000) ≤ x * log 2 := mul_le_mul_of_nonneg_left hl2.le hx0
  have hB : 2718 * (v ^ 4 * log v) ≤ 1000 * v ^ 5 := by
    calc 2718 * (v ^ 4 * log v) = v ^ 4 * (2718 * log v) := by ring
      _ ≤ v ^ 4 * (1000 * v) := mul_le_mul_of_nonneg_left hlogv (by positivity)
      _ = 1000 * v ^ 5 := by ring
  have hC : (16 / 5) ^ 3 * v ^ 5 ≤ x := by
    calc (16 / 5) ^ 3 * v ^ 5 ≤ v ^ 3 * v ^ 5 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = x := by rw [← hv8]; ring
  have hD : (16 / 5) ^ 4 * v ≤ v ^ 5 := by
    calc (16 / 5) ^ 4 * v ≤ v ^ 4 * v := mul_le_mul_of_nonneg_right h4 hv0
      _ = v ^ 5 := by ring
  norm_num at hC hD
  linarith

/-- `θ(x) ≥ x/2` for `x ≥ 20`. -/
theorem half_le_theta {x : ℝ} (hx : 20 ≤ x) : x / 2 ≤ Chebyshev.theta x := by
  -- reduce to `n = ⌊x⌋`, using `x < n + 1`
  have h20 : 20 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hn : ((⌊x⌋₊ : ℝ) + 1) / 2 ≤ Chebyshev.theta ⌊x⌋₊ := by
    rcases lt_or_ge ⌊x⌋₊ 11555 with h | h
    · exact theta_nat_small h20 h
    · exact theta_nat_large (by omega)
  rw [Chebyshev.theta_eq_theta_coe_floor x]
  linarith

/-- **The Chebyshev step.** For `p_max ≥ 20`, `∑_{D+1 < p ≤ p_max} log p ≥ p_max/2 - 2(D+1)`. -/
theorem sum_log_primes_Ioc_ge (D : ℕ) {pmax : ℝ} (hp : 20 ≤ pmax) :
    pmax / 2 - 2 * (D + 1) ≤ Chebyshev.theta pmax - Chebyshev.theta (D + 1) := by
  have hhalf := half_le_theta hp
  have hupper : Chebyshev.theta (D + 1) ≤ log 4 * (D + 1) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hD : (0 : ℝ) ≤ D + 1 := by positivity
  nlinarith [log_four_lt_two]

/-- **A good prime exists.** If `M₀ ≠ 0` and `log M₀ < p_max/2 - 2(D+1)` with `p_max ≥ 20`, some
prime `p` with `D + 1 < p ≤ p_max` does not divide `M₀`. -/
theorem exists_prime_not_dvd (D : ℕ) {pmax : ℝ} (hp : 20 ≤ pmax) {M₀ : ℕ} (hM : M₀ ≠ 0)
    (hlog : log M₀ < pmax / 2 - 2 * (D + 1)) :
    ∃ p : ℕ, p.Prime ∧ D + 1 < p ∧ (p : ℝ) ≤ pmax ∧ ¬ p ∣ M₀ := by
  by_contra! hall
  set S := (Ioc (D + 1) ⌊pmax⌋₊).filter Nat.Prime with hS
  -- every prime of `S` divides `M₀`, hence so does their product
  have hdvd : (∏ p ∈ S, p) ∣ M₀ := by
    refine Finset.prod_primes_dvd M₀ (fun p hp ↦ (mem_filter.1 hp).2.prime) fun p hp ↦ ?_
    obtain ⟨hpI, hpp⟩ := mem_filter.1 hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hpI
    exact hall p hpp hlo ((Nat.le_floor_iff (by linarith)).1 hhi)
  have hle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ M₀ := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have hposN : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (mem_filter.1 hp).2.pos
  have hpos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hposN
  -- so `∑_{p ∈ S} log p ≤ log M₀`
  have hsum : ∑ p ∈ S, log (p : ℝ) ≤ log M₀ := by
    rw [← Real.log_prod fun p hp ↦ by exact_mod_cast (mem_filter.1 hp).2.ne_zero, ← Nat.cast_prod]
    exact Real.log_le_log hpos hle
  -- and `θ(p_max) - θ(D+1) ≤ ∑_{p ∈ S} log p`
  have htheta := theta_sub_le_sum D pmax
  linarith [sum_log_primes_Ioc_ge D hp]

section Discr

open Polynomial

/-- The polynomial in `discr_scale` is `f.scaleRoots c`. -/
private lemma sum_eq_scaleRoots {R : Type*} [CommRing R] (f : Polynomial R) (c : R) :
    (∑ k ∈ range (f.natDegree + 1),
        Polynomial.C (c ^ (f.natDegree - k) * f.coeff k) * Polynomial.X ^ k) =
      f.scaleRoots c := by
  ext i
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    coeff_scaleRoots]
  split_ifs with h
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- The derivative of `p.scaleRoots s` at `s * r` is `s ^ (n - 1) * p'(r)`. -/
private lemma eval_derivative_scaleRoots {K : Type*} [Field K] [Infinite K] (p : K[X])
    (s r : K) (hs : s ≠ 0) (hn : 1 ≤ p.natDegree) :
    eval (s * r) (derivative (p.scaleRoots s)) = s ^ (p.natDegree - 1) * eval r (derivative p) := by
  -- `(p.scaleRoots s)(s X) = s ^ n * p(X)`, then differentiate
  have hcomp : (p.scaleRoots s).comp (C s * X) = C (s ^ p.natDegree) * p := by
    apply Polynomial.funext
    intro x
    simp [eval_comp, scaleRoots_eval_mul]
  have hd := congrArg (fun q => eval r (derivative q)) hcomp
  simp only [derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C,
    eval_comp, eval_X] at hd
  have hpow : s ^ p.natDegree = s * s ^ (p.natDegree - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, mul_assoc] at hd
  exact mul_left_cancel₀ hs hd

/-- Over an algebraically closed field: `Res(g, g') = c ^ (n (n - 1)) Res(f, f')`
for `g = f.scaleRoots c`, `c ≠ 0`. -/
private lemma resultant_scaleRoots_derivative {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]}
    (hf : f.Monic) (c : K) (hc : c ≠ 0) (hn : 1 ≤ f.natDegree) :
    resultant (f.scaleRoots c) (derivative (f.scaleRoots c)) f.natDegree (f.natDegree - 1) =
      c ^ (f.natDegree * (f.natDegree - 1)) *
        resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have hsplit := IsAlgClosed.splits f
  have hdeg : (derivative (f.scaleRoots c)).natDegree ≤ f.natDegree - 1 := by
    simpa [natDegree_scaleRoots] using natDegree_derivative_le (f.scaleRoots c)
  have h1 := resultant_eq_prod_eval (f.scaleRoots c) _ (f.natDegree - 1) hdeg
    (hsplit.scaleRoots c)
  have h2 := resultant_eq_prod_eval f (derivative f) (f.natDegree - 1)
    (natDegree_derivative_le f) hsplit
  rw [natDegree_scaleRoots] at h1
  rw [h1, h2, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hc), Multiset.map_map]
  simp only [Function.comp_def, eval_derivative_scaleRoots f c _ hc hn, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, leadingCoeff_scaleRoots, hf.leadingCoeff,
    one_pow, one_mul, ← hsplit.natDegree_eq_card_roots]
  ring

/-- Over a domain: `Res(g, g') = c ^ (n (n - 1)) Res(f, f')` for `g = f.scaleRoots c`, `n ≥ 2`. -/
private lemma resultant_scaleRoots_derivative_domain {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.Monic) (c : R) (hn : 2 ≤ f.natDegree) :
    resultant (f.scaleRoots c) (derivative (f.scaleRoots c)) f.natDegree (f.natDegree - 1) =
      c ^ (f.natDegree * (f.natDegree - 1)) *
        resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  by_cases hc : c = 0
  · -- `g = X ^ n`, and `g'` has zero constant term
    subst hc
    have hX : (derivative (X ^ f.natDegree : R[X])).natDegree ≤ f.natDegree - 1 := by
      simpa using natDegree_derivative_le (X ^ f.natDegree : R[X])
    have h0 : (derivative (X ^ f.natDegree : R[X])).coeff 0 = 0 := by
      simp [derivative_X_pow, coeff_X_pow]
      omega
    rw [scaleRoots_zero, hf.leadingCoeff, one_smul, resultant_X_pow_left _ _ _ hX, h0,
      zero_pow (by omega), zero_pow (Nat.mul_pos (by omega) (by omega)).ne', zero_mul]
  · -- map to the algebraic closure of the fraction field
    obtain ⟨φ, hφ⟩ : ∃ φ : R →+* AlgebraicClosure (FractionRing R), Function.Injective φ :=
      ⟨(algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R)),
        (algebraMap (FractionRing R) _).injective.comp
          (IsFractionRing.injective R (FractionRing R))⟩
    apply hφ
    have hnK : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
    have hmapS : (f.scaleRoots c).map φ = (f.map φ).scaleRoots (φ c) :=
      map_scaleRoots f c φ (by simp [hf.leadingCoeff])
    have key := resultant_scaleRoots_derivative (hf.map φ) (φ c)
      ((map_ne_zero_iff φ hφ).mpr hc) (by omega)
    rw [hnK] at key
    rw [map_mul, map_pow, ← resultant_map_map, ← resultant_map_map, ← derivative_map,
      ← derivative_map, hmapS]
    exact key

/-- **Discriminant scaling.** For monic `f` of degree `n` and any `c` in `R`,
`disc(cⁿ f(X/c)) = c^{n(n-1)} disc(f)`; here `cⁿ f(X/c) = ∑_k c^{n-k} a_k X^k`. -/
theorem discr_scale {R : Type*} [CommRing R] [IsDomain R] {f : Polynomial R} (hf : f.Monic)
    (c : R) :
    Polynomial.discr (∑ k ∈ range (f.natDegree + 1),
        Polynomial.C (c ^ (f.natDegree - k) * f.coeff k) * Polynomial.X ^ k) =
      c ^ (f.natDegree * (f.natDegree - 1)) * Polynomial.discr f := by
  rw [sum_eq_scaleRoots]
  -- degree 0: `f = 1`
  by_cases h0 : f.natDegree = 0
  · rw [hf.natDegree_eq_zero.mp h0]
    simp
  -- degree 1: both discriminants are `1`
  by_cases h1 : f.natDegree = 1
  · have hd : f.degree = 1 := by rw [degree_eq_natDegree hf.ne_zero, h1]; rfl
    rw [discr_of_degree_eq_one hd, discr_of_degree_eq_one (by rwa [degree_scaleRoots]), h1]
    simp
  -- degree `≥ 2`: compare `Res(g, g')` and `Res(f, f')` via `resultant_deriv`
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hposg : 0 < (f.scaleRoots c).degree := by rwa [degree_scaleRoots]
  have key := resultant_scaleRoots_derivative_domain hf c (by omega)
  have e1 := resultant_deriv hposg
  have e2 := resultant_deriv hpos
  rw [natDegree_scaleRoots, leadingCoeff_scaleRoots, hf.leadingCoeff] at e1
  rw [hf.leadingCoeff] at e2
  rw [e1, e2] at key
  have hu : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) * key -
    (discr (f.scaleRoots c) - c ^ (f.natDegree * (f.natDegree - 1)) * discr f) * hu


end Discr


end EffectiveUniformMM
