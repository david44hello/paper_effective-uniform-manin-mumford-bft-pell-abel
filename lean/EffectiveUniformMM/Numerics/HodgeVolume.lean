/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Hirzebruch–Mumford Hodge volume

The number `V(g) = 2^{C(g,2) - g + 1} d₀! ∏_{k=1}^g (k-1)!/(2k-1)! |ζ(1-2k)|` with `d₀ = g(g+1)/2`.
The functional equation of `ζ` gives the closed form
`V(g) = d₀! / (2^{g-1} (2π)^{d₀}) ∏_{k=1}^g (k-1)!/π^k ζ(2k)`. The number is rational, the first
values are `1/12`, `1/1440`, `1/90720`, and `V(g) ≤ d₀! (g!)^g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Finset Nat

/-- The dimension `d₀ = g(g+1)/2` of the Siegel upper half-space. -/
def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

/-- The Hodge volume `V(g) = 2^{C(g,2) - g + 1} d₀! ∏_{k=1}^g (k-1)!/(2k-1)! |ζ(1-2k)|`. -/
noncomputable def hodgeVolume (g : ℕ) : ℝ :=
  (2 : ℝ) ^ ((g.choose 2 : ℤ) - g + 1) * (siegelDim g)! *
    ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / (2 * k - 1)! * ‖riemannZeta (1 - 2 * (k : ℂ))‖

/-! ### The real number `ζ(2k)` -/

/-- The value `ζ(2k) = ∑ 1/n^{2k}` as a real number. -/
private noncomputable def zetaEven (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)

private lemma riemannZeta_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k) = (zetaEven k : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (show 1 < 2 * k by lia)
  push_cast at h
  rw [h, zetaEven, Complex.ofReal_tsum]
  push_cast
  rfl

private lemma summable_zetaEven {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ => 1 / (n : ℝ) ^ (2 * k) :=
  Real.summable_one_div_nat_pow.mpr (by lia)

private lemma zetaEven_pos {k : ℕ} (hk : 1 ≤ k) : 0 < zetaEven k :=
  (summable_zetaEven hk).tsum_pos (fun n => by positivity) 1 (by simp)

/-- `ζ(2k) ≤ ζ(2) = π²/6 ≤ π ≤ π^k`. -/
private lemma zetaEven_le {k : ℕ} (hk : 1 ≤ k) : zetaEven k ≤ Real.pi ^ k := by
  have hle : zetaEven k ≤ zetaEven 1 := by
    refine (summable_zetaEven hk).tsum_le_tsum (fun n => ?_) (summable_zetaEven le_rfl)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show k ≠ 0 by lia]
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn' (by lia))
  have hone : zetaEven 1 = Real.pi ^ 2 / 6 := by
    simpa [zetaEven] using hasSum_zeta_two.tsum_eq
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  calc zetaEven k ≤ Real.pi ^ 2 / 6 := hone ▸ hle
    _ ≤ Real.pi ^ 1 := by nlinarith
    _ ≤ Real.pi ^ k := pow_le_pow_right₀ (by linarith) hk

/-- The functional equation at `s = 2k`, in real form. -/
private lemma norm_zeta_eq {k : ℕ} (hk : 1 ≤ k) :
    ‖riemannZeta (1 - 2 * (k : ℂ))‖ =
      2 * (2 * k - 1)! / (2 * Real.pi) ^ (2 * k) * zetaEven k := by
  have hs (n : ℕ) : (2 * k : ℂ) ≠ -n := fun h => by
    have h' : (2 * k + n : ℂ) = 0 := by rw [h]; ring
    norm_cast at h'
    lia
  have hs' : (2 * k : ℂ) ≠ 1 := fun h => by
    norm_cast at h
    lia
  have hGamma : Complex.Gamma (2 * k) = ((2 * k - 1)! : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (2 * k - 1)
    rw [← h]
    congr 1
    have : ((2 * k - 1 + 1 : ℕ) : ℂ) = (2 * k : ℕ) := by rw [Nat.sub_add_cancel (by lia)]
    push_cast at this
    exact this.symm
  have hcos : Complex.cos (Real.pi * (2 * k) / 2) = (-1) ^ k := by
    rw [show (Real.pi * (2 * k) / 2 : ℂ) = ((k * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  have hpow : (2 * Real.pi : ℂ) ^ (-(2 * k : ℂ)) = (((2 * Real.pi) ^ (2 * k) : ℝ) : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, show (2 * k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
    push_cast
    rfl
  rw [riemannZeta_one_sub hs hs', hGamma, hcos, hpow, riemannZeta_two_mul_eq hk]
  simp only [norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_real, Complex.norm_natCast, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos (zetaEven_pos hk), abs_of_pos Real.pi_pos, abs_two]
  ring

/-- `|ζ(1-2k)| = 2 (2k-1)! / (2π)^{2k} ζ(2k)` for `k ≥ 1`. -/
theorem norm_riemannZeta_one_sub_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ((‖riemannZeta (1 - 2 * (k : ℂ))‖ : ℝ) : ℂ) =
      2 * (2 * k - 1)! / (2 * Real.pi) ^ (2 * k) * riemannZeta (2 * k) := by
  rw [norm_zeta_eq hk, riemannZeta_two_mul_eq hk]
  push_cast
  rfl

/-- The powers of `2` and `π` in the closed form, by induction on `g`. -/
private lemma two_zpow_mul_prod (g : ℕ) :
    (2 : ℝ) ^ ((g.choose 2 : ℤ) - g + 1) *
        ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / (2 * k - 1)! * ‖riemannZeta (1 - 2 * (k : ℂ))‖ =
      2 / (2 ^ g * (2 * Real.pi) ^ siegelDim g) *
        ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / Real.pi ^ k * zetaEven k := by
  induction g with
  | zero => simp [siegelDim]
  | succ g ih =>
    have hchoose : (((g + 1).choose 2 : ℕ) : ℤ) - ((g + 1 : ℕ) : ℤ) + 1 =
        ((g.choose 2 : ℤ) - g + 1) + (g - 1) := by
      rw [Nat.choose_succ_succ' g 1, Nat.choose_one_right]
      push_cast
      ring
    have hdim : siegelDim (g + 1) = siegelDim g + (g + 1) := by
      rw [siegelDim, siegelDim, show (g + 1) * (g + 1 + 1) = g * (g + 1) + (g + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
    have htwo : (2 : ℝ) ^ ((g : ℤ) - 1) = 2 ^ g / 2 := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
    rw [prod_Icc_succ_top (by lia), prod_Icc_succ_top (by lia), hchoose,
      zpow_add₀ two_ne_zero, htwo, hdim, norm_zeta_eq (show 1 ≤ g + 1 by lia)]
    -- separate the old factors, which `ih` handles, from the new one
    set A := ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / (2 * k - 1)! * ‖riemannZeta (1 - 2 * (k : ℂ))‖
    set B := ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / Real.pi ^ k * zetaEven k
    have hfac : ((2 * (g + 1) - 1)! : ℝ) ≠ 0 := by positivity
    have hpi := Real.pi_ne_zero
    calc _ = ((2 : ℝ) ^ ((g.choose 2 : ℤ) - g + 1) * A) * (2 ^ g / 2 *
          (((g + 1 - 1)! : ℝ) / (2 * (g + 1) - 1)! *
            (2 * (2 * (g + 1) - 1)! / (2 * Real.pi) ^ (2 * (g + 1)) * zetaEven (g + 1)))) := by
          ring
      _ = _ := by
          rw [ih]
          field_simp
          ring

/-- The closed form over the real numbers, for every `g`. -/
private lemma hodgeVolume_eq_real (g : ℕ) :
    hodgeVolume g = (siegelDim g)! * (2 / (2 ^ g * (2 * Real.pi) ^ siegelDim g) *
      ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / Real.pi ^ k * zetaEven k) := by
  rw [← two_zpow_mul_prod, hodgeVolume]
  ring

/-- **Closed form.** `V(g) = d₀! / (2^{g-1} (2π)^{d₀}) ∏_{k=1}^g (k-1)!/π^k ζ(2k)` for `g ≥ 1`. -/
theorem hodgeVolume_eq {g : ℕ} (hg : 1 ≤ g) :
    (hodgeVolume g : ℂ) =
      (siegelDim g)! / (2 ^ (g - 1) * (2 * Real.pi) ^ siegelDim g) *
        ∏ k ∈ Icc 1 g, ((k - 1)! : ℂ) / Real.pi ^ k * riemannZeta (2 * k) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by lia⟩
  have hprod : ∏ k ∈ Icc 1 (n + 1), ((k - 1)! : ℂ) / Real.pi ^ k * riemannZeta (2 * k) =
      ((∏ k ∈ Icc 1 (n + 1), ((k - 1)! : ℝ) / Real.pi ^ k * zetaEven k : ℝ) : ℂ) := by
    push_cast
    refine prod_congr rfl fun k hk => ?_
    rw [riemannZeta_two_mul_eq (mem_Icc.mp hk).1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hprod, hodgeVolume_eq_real, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- `|ζ(1-2k)| = |B_{2k}| / (2k)`. -/
private lemma norm_zeta_eq_bernoulli {k : ℕ} (hk : 1 ≤ k) :
    ‖riemannZeta (1 - 2 * (k : ℂ))‖ = ((|bernoulli' (2 * k)| / (2 * k) : ℚ) : ℝ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli' (2 * k - 1)
  have hcast : ((2 * k - 1 : ℕ) : ℂ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by lia)]
    push_cast
    rfl
  rw [Nat.sub_add_cancel (by lia), hcast, neg_sub, sub_add_cancel] at h
  rw [h, norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
    Complex.norm_ratCast]
  push_cast
  rfl

/-- The Hodge volume is a positive rational number. -/
theorem hodgeVolume_rational (g : ℕ) : ∃ q : ℚ, 0 < q ∧ hodgeVolume g = q := by
  let q : ℚ := (2 : ℚ) ^ ((g.choose 2 : ℤ) - g + 1) * (siegelDim g)! *
    ∏ k ∈ Icc 1 g, ((k - 1)! : ℚ) / (2 * k - 1)! * (|bernoulli' (2 * k)| / (2 * k))
  have hq : hodgeVolume g = q := by
    rw [hodgeVolume]
    simp only [q]
    push_cast
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [norm_zeta_eq_bernoulli (mem_Icc.mp hk).1]
    push_cast
    rfl
  refine ⟨q, ?_, hq⟩
  -- positivity comes from `|ζ(1-2k)| > 0`
  have hpos : 0 < hodgeVolume g := by
    rw [hodgeVolume]
    refine mul_pos (by positivity) (prod_pos fun k hk => ?_)
    have hz := zetaEven_pos (mem_Icc.mp hk).1
    rw [norm_zeta_eq (mem_Icc.mp hk).1]
    positivity
  rw [hq] at hpos
  exact_mod_cast hpos

private lemma norm_zeta_one : ‖riemannZeta (1 - 2 * ((1 : ℕ) : ℂ))‖ = 1 / 12 := by
  rw [norm_zeta_eq_bernoulli le_rfl, mul_one, bernoulli'_two, abs_of_pos (by norm_num)]
  norm_num

private lemma norm_zeta_two : ‖riemannZeta (1 - 2 * ((2 : ℕ) : ℂ))‖ = 1 / 120 := by
  rw [norm_zeta_eq_bernoulli (by norm_num), bernoulli'_four, abs_of_neg (by norm_num)]
  norm_num

private lemma bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  rw [bernoulli'_def]
  norm_num [sum_range_succ, h5, hc2, hc4]

private lemma norm_zeta_three : ‖riemannZeta (1 - 2 * ((3 : ℕ) : ℂ))‖ = 1 / 252 := by
  rw [norm_zeta_eq_bernoulli (by norm_num), bernoulli'_six, abs_of_pos (by norm_num)]
  norm_num

theorem hodgeVolume_one : hodgeVolume 1 = 1 / 12 := by
  have hdim : siegelDim 1 = 1 := by decide
  have hchoose : Nat.choose 1 2 = 0 := by decide
  rw [hodgeVolume, hdim, hchoose]
  simp only [prod_Icc_succ_top (Nat.le_add_left 1 _), Icc_eq_empty_of_lt zero_lt_one, prod_empty,
    zero_add, norm_zeta_one]
  norm_num [Nat.factorial]

theorem hodgeVolume_two : hodgeVolume 2 = 1 / 1440 := by
  have hdim : siegelDim 2 = 3 := by decide
  have hchoose : Nat.choose 2 2 = 1 := by decide
  rw [hodgeVolume, hdim, hchoose]
  simp only [prod_Icc_succ_top (Nat.le_add_left 1 _), Icc_eq_empty_of_lt zero_lt_one, prod_empty,
    zero_add, Nat.reduceAdd, norm_zeta_one, norm_zeta_two]
  norm_num [Nat.factorial]

theorem hodgeVolume_three : hodgeVolume 3 = 1 / 90720 := by
  have hdim : siegelDim 3 = 6 := by decide
  have hchoose : Nat.choose 3 2 = 3 := by decide
  rw [hodgeVolume, hdim, hchoose]
  simp only [prod_Icc_succ_top (Nat.le_add_left 1 _), Icc_eq_empty_of_lt zero_lt_one, prod_empty,
    zero_add, Nat.reduceAdd, norm_zeta_one, norm_zeta_two, norm_zeta_three]
  norm_num [Nat.factorial]

/-- **Upper bound.** `V(g) ≤ d₀! ∏_{k=1}^g (k-1)! ≤ d₀! (g!)^g` for `g ≥ 1`. -/
theorem hodgeVolume_le {g : ℕ} (hg : 1 ≤ g) :
    hodgeVolume g ≤ (siegelDim g)! * ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) ∧
      ((siegelDim g)! : ℝ) * ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) ≤ (siegelDim g)! * (g ! : ℝ) ^ g := by
  constructor
  · rw [hodgeVolume_eq_real]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpi3 := Real.pi_gt_three
    -- the constant `2 / (2^g (2π)^{d₀})` is at most `1`
    have hconst : 2 / (2 ^ g * (2 * Real.pi) ^ siegelDim g) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (2 : ℝ) = 2 ^ 1 * 1 := by norm_num
        _ ≤ 2 ^ g * (2 * Real.pi) ^ siegelDim g :=
          mul_le_mul (pow_le_pow_right₀ one_le_two hg) (one_le_pow₀ (by linarith))
            zero_le_one (by positivity)
    -- each factor `ζ(2k) / π^k` is at most `1`
    have hprod : ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) / Real.pi ^ k * zetaEven k ≤
        ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) := by
      refine prod_le_prod₀ (fun k hk => ?_) fun k hk => ?_
      · have := zetaEven_pos (mem_Icc.mp hk).1
        positivity
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (zetaEven_le (mem_Icc.mp hk).1) (by positivity)
    calc _ ≤ 1 * ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) :=
          mul_le_mul hconst hprod (prod_nonneg fun k hk => by
            have := zetaEven_pos (mem_Icc.mp hk).1
            positivity) zero_le_one
      _ = _ := one_mul _
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ k ∈ Icc 1 g, ((k - 1)! : ℝ) ≤ ∏ _k ∈ Icc 1 g, (g ! : ℝ) := by
          refine prod_le_prod₀ (fun k _ => by positivity) fun k hk => ?_
          have := (mem_Icc.mp hk).2
          exact_mod_cast Nat.factorial_le (by lia)
      _ = (g ! : ℝ) ^ g := by simp

end EffectiveUniformMM
