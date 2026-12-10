/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Defs.Theta
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Convergence and periodicity of the genus-`g` theta series

The series `θ[a; b](z, τ)` converges absolutely, uniformly for `z` in a polydisc. It depends on `a`
only modulo `ℤ^g`, so the level-`N` theta functions are indexed by `(ℤ/N)^g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

variable {g : ℕ}

/-- The shifted lattice vector `n + a ∈ ℂ^g`. -/
def latticeShift (a : Fin g → ℝ) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun i => (n i : ℂ) + (a i : ℂ)

/-- The `n`-th term `exp(π i (n+a)ᵀ τ (n+a) + 2 π i (n+a)ᵀ (z+b))` of the theta series. -/
noncomputable def thetaTerm (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * (latticeShift a n ⬝ᵥ (τ *ᵥ latticeShift a n)) +
    2 * π * I * (latticeShift a n ⬝ᵥ fun i => z i + (b i : ℂ)))

/-- The theta series is the sum of its terms. -/
theorem theta_eq_tsum (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta a b z τ = ∑' n, thetaTerm a b z τ n := rfl

/-- The Siegel upper half-space is not empty: it contains `i` times the identity. -/
theorem isSiegel_I_smul_one (g : ℕ) : IsSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have him : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.im]
  rw [him]
  exact Matrix.PosDef.one

/-- Scaling by a positive real preserves `ℍ_g`. -/
theorem IsSiegel.smul {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    {c : ℝ} (hc : 0 < c) : IsSiegel ((c : ℂ) • τ) := by
  refine ⟨hτ.1.smul _, ?_⟩
  have him : ((c : ℂ) • τ).map Complex.im = c • τ.map Complex.im := by
    ext i j
    simp
  rw [him]
  exact hτ.2.smul hc

/-! ### Auxiliary estimates for the convergence of the theta series -/

/-- A positive-definite real quadratic form dominates a positive multiple of `∑ x_i²`. -/
private lemma exists_pos_mul_sum_sq_le {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Y *ᵥ x) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have hg' : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  -- The form attains a minimum `m > 0` on the unit sphere of the sup norm.
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ (Y *ᵥ x) := by fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    rintro rfl
    simp at hx₀
  have hm : 0 < x₀ ⬝ᵥ (Y *ᵥ x₀) := by simpa using hY.dotProduct_mulVec_pos hx₀_ne
  refine ⟨(x₀ ⬝ᵥ (Y *ᵥ x₀)) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  -- By homogeneity, the form at `x` is at least `m * ‖x‖²`.
  have hscaled : x₀ ⬝ᵥ (Y *ᵥ x₀) ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (Y *ᵥ x))) := by
    have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hnorm]
    have hle := isMinOn_iff.mp hmin _ hmem
    simpa [mulVec_smul, smul_dotProduct, dotProduct_smul] using hle
  have hform : (x₀ ⬝ᵥ (Y *ᵥ x₀)) * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Y *ᵥ x) := by
    calc (x₀ ⬝ᵥ (Y *ᵥ x₀)) * ‖x‖ ^ 2
        ≤ (‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (Y *ᵥ x)))) * ‖x‖ ^ 2 := by gcongr
      _ = x ⬝ᵥ (Y *ᵥ x) := by field_simp
  -- Each coordinate is at most the sup norm.
  have hsum : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin g, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
      _ = g * ‖x‖ ^ 2 := by simp
  calc (x₀ ⬝ᵥ (Y *ᵥ x₀)) / g * ∑ i, x i ^ 2
      ≤ (x₀ ⬝ᵥ (Y *ᵥ x₀)) / g * (g * ‖x‖ ^ 2) := by gcongr
    _ = (x₀ ⬝ᵥ (Y *ᵥ x₀)) * ‖x‖ ^ 2 := by field_simp
    _ ≤ x ⬝ᵥ (Y *ᵥ x) := hform

/-- The shifted one-variable Gaussian series with a linear term converges. -/
private lemma summable_gaussian_shift {c : ℝ} (hc : 0 < c) (S : ℝ) (hS : 0 ≤ S) (s : ℝ) :
    Summable fun n : ℤ => Real.exp (-π * (c * (n + s) ^ 2 - 2 * S * |(n : ℝ) + s|)) := by
  have hbase := (summable_pow_mul_jacobiTheta₂_term_bound S (half_pos hc) 0).mul_left
    (Real.exp (π * (c * s ^ 2 + 2 * S * |s|)))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hbase
  rw [pow_zero, one_mul, ← Real.exp_add, Real.exp_le_exp, Int.cast_abs]
  -- `n² / 2 ≤ (n + s)² + s²` and `|n + s| ≤ |n| + |s|`.
  have hsq : c * ((n : ℝ) ^ 2 / 2) ≤ c * ((n + s) ^ 2 + s ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((n : ℝ) + 2 * s)]) hc.le
  have habs : S * |(n : ℝ) + s| ≤ S * (|(n : ℝ)| + |s|) :=
    mul_le_mul_of_nonneg_left (abs_add_le _ _) hS
  have hdiff : 0 ≤ π * ((c * ((n + s) ^ 2 + s ^ 2) - c * ((n : ℝ) ^ 2 / 2)) +
      2 * (S * (|(n : ℝ)| + |s|) - S * |(n : ℝ) + s|)) :=
    mul_nonneg Real.pi_pos.le (by linarith)
  linarith

/-- A finite product of nonnegative summable one-variable families is summable over `ℤ^g`. -/
private lemma summable_prod_fin : ∀ {k : ℕ} {f : Fin k → ℤ → ℝ}, (∀ i n, 0 ≤ f i n) →
    (∀ i, Summable (f i)) → Summable fun n : Fin k → ℤ => ∏ i, f i (n i)
  | 0, _, _, _ => Summable.of_finite
  | k + 1, f, hnonneg, hsum => by
    have htail := summable_prod_fin (fun i => hnonneg i.succ) fun i => hsum i.succ
    have hmul := (hsum 0).mul_of_nonneg htail (hnonneg 0)
      fun n => Finset.prod_nonneg fun i _ => hnonneg i.succ (n i)
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff]
    refine hmul.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The norm of a theta term in terms of the real vector `x = n + a`. -/
private lemma norm_thetaTerm (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) :
    ‖thetaTerm a b z τ n‖ = Real.exp (-π * ((fun i => (n i : ℝ) + a i) ⬝ᵥ
      (τ.map Complex.im *ᵥ fun i => (n i : ℝ) + a i)) -
        2 * π * ∑ i, ((n i : ℝ) + a i) * (z i).im) := by
  have hshift : latticeShift a n = fun i => (((n i : ℝ) + a i : ℝ) : ℂ) := by
    ext i
    simp [latticeShift]
  have hquad : (latticeShift a n ⬝ᵥ (τ *ᵥ latticeShift a n)).im =
      (fun i => (n i : ℝ) + a i) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (n i : ℝ) + a i) := by
    rw [hshift]
    simp only [dotProduct, mulVec, im_sum, im_ofReal_mul, im_mul_ofReal, map_apply]
  have hlin : (latticeShift a n ⬝ᵥ fun i => z i + (b i : ℂ)).im =
      ∑ i, ((n i : ℝ) + a i) * (z i).im := by
    rw [hshift]
    simp only [dotProduct, im_sum, im_ofReal_mul, add_im, ofReal_im, add_zero]
  have hre (w : ℂ) : (π * I * w).re = -π * w.im := by simp
  have hre' (w : ℂ) : (2 * π * I * w).re = -(2 * π * w.im) := by simp
  rw [thetaTerm, norm_exp, add_re, hre, hre', hquad, hlin, sub_eq_add_neg]

/-- **Locally uniform convergence.** On every polydisc `‖z_i‖ ≤ R` the terms of the theta series are
bounded by a summable family that does not depend on `z`. -/
theorem exists_summable_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) (R : ℝ) :
    ∃ u : (Fin g → ℤ) → ℝ, Summable u ∧
      ∀ z : Fin g → ℂ, (∀ i, ‖z i‖ ≤ R) → ∀ n, ‖thetaTerm a b z τ n‖ ≤ u n := by
  obtain ⟨c, hc, hform⟩ := exists_pos_mul_sum_sq_le hτ.2
  -- The bound is a product of one-variable Gaussian families.
  have hsum := summable_prod_fin
    (f := fun i (k : ℤ) => Real.exp (-π * (c * (k + a i) ^ 2 - 2 * |R| * |(k : ℝ) + a i|)))
    (fun _ _ => (Real.exp_pos _).le)
    fun i => summable_gaussian_shift hc |R| (abs_nonneg R) (a i)
  refine ⟨_, hsum, fun z hz n => ?_⟩
  rw [norm_thetaTerm, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hquad := mul_le_mul_of_nonneg_left (hform fun i => (n i : ℝ) + a i) Real.pi_pos.le
  -- The linear term is at most `|R| * ∑ |n_i + a_i|`.
  have hlin : -∑ i, ((n i : ℝ) + a i) * (z i).im ≤ |R| * ∑ i, |(n i : ℝ) + a i| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc -(((n i : ℝ) + a i) * (z i).im) ≤ |((n i : ℝ) + a i) * (z i).im| := neg_le_abs _
      _ = |(z i).im| * |(n i : ℝ) + a i| := by rw [abs_mul, mul_comm]
      _ ≤ |R| * |(n i : ℝ) + a i| :=
          mul_le_mul_of_nonneg_right
            ((abs_im_le_norm _).trans ((hz i).trans (le_abs_self R))) (abs_nonneg _)
  have hlin' := mul_le_mul_of_nonneg_left hlin Real.two_pi_pos.le
  linarith

/-- The theta series converges absolutely. -/
theorem summable_norm_thetaTerm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) (z : Fin g → ℂ) : Summable fun n => ‖thetaTerm a b z τ n‖ := by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound hτ a b (∑ i, ‖z i‖)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (hbound z fun i => Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)) hu

/-- Theta characteristics matter only modulo `ℤ^g`. -/
theorem theta_add_intCast (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (m : Fin g → ℤ) : theta (fun i => a i + (m i : ℝ)) b z τ = theta a b z τ := by
  -- Reindex the sum by the translation `n ↦ n + m`.
  rw [theta_eq_tsum, theta_eq_tsum, ← (Equiv.addRight m).tsum_eq (thetaTerm a b z τ)]
  refine tsum_congr fun n => ?_
  have hshift : latticeShift (fun i => a i + (m i : ℝ)) n = latticeShift a (n + m) := by
    ext i
    simp only [latticeShift, Pi.add_apply]
    push_cast
    ring
  simp only [thetaTerm, hshift, Equiv.coe_addRight]

/-- The lower characteristic is a translation of the argument. -/
theorem theta_eq_theta_zero_add (a b : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta a b z τ = theta a 0 (fun i => z i + (b i : ℂ)) τ := by
  simp [theta_eq_tsum, thetaTerm]

/-- Quasi-periodicity under integral translations of the argument. -/
theorem theta_add_int_arg (a : Fin g → ℝ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (m : Fin g → ℤ) :
    theta a 0 (fun i => z i + (m i : ℂ)) τ =
      cexp (2 * π * I * ∑ i, (a i : ℂ) * (m i : ℂ)) * theta a 0 z τ := by
  rw [theta_eq_tsum, theta_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  -- The extra factor is `exp(2 π i (n+a)ᵀ m)`, and `exp(2 π i nᵀ m) = 1`.
  have hlin : (latticeShift a n ⬝ᵥ fun i => z i + (m i : ℂ) + (((0 : Fin g → ℝ) i : ℝ) : ℂ)) =
      (latticeShift a n ⬝ᵥ fun i => z i + (((0 : Fin g → ℝ) i : ℝ) : ℂ)) +
        ∑ i, (a i : ℂ) * (m i : ℂ) + ((∑ i, n i * m i : ℤ) : ℂ) := by
    simp only [dotProduct, latticeShift]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [thetaTerm, thetaTerm, hlin, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨∑ i, n i * m i, by ring⟩

/-- **The theta series converges absolutely** for `τ` in the Siegel upper half-space. -/
theorem summable_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) (z : Fin g → ℂ) :
    Summable fun n : Fin g → ℤ => ‖cexp
      (π * I * ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ τ *ᵥ (fun i => ((n i : ℂ) + a i))) +
        2 * π * I * ((fun i => ((n i : ℂ) + a i)) ⬝ᵥ (fun i => z i + b i)))‖ :=
  summable_norm_thetaTerm hτ a b z

/-- The level-`N` theta function depends only on `k` modulo `N`. -/
theorem levelTheta_congr {N : ℕ} (hN : N ≠ 0) {k l : Fin g → ℤ} (h : ∀ i, k i ≡ l i [ZMOD N])
    (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) : levelTheta N k z τ = levelTheta N l z τ := by
  -- `l = k + N m`, so the characteristics `l/N` and `k/N` differ by the integer vector `m`.
  choose m hm using fun i => (h i).dvd
  rw [levelTheta, levelTheta, ← theta_add_intCast (fun i => (k i : ℝ) / N) 0 _ _ m]
  congr 1
  funext i
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hl : (l i : ℝ) = k i + N * m i := by
    have := hm i
    have h' : l i = k i + N * m i := by linarith
    exact_mod_cast h'
  rw [hl]
  field_simp

/-- Componentwise reduction modulo `N` into `{0, …, N-1}`. -/
def reduceMod (N : ℕ) [NeZero N] (k : Fin g → ℤ) : Fin g → Fin N :=
  fun i => Fin.ofNat N (k i % N).toNat

/-- Homogeneous coordinates `(θ[k/N; 0](N z, N τ))_k`, `k ∈ {0, …, N-1}^g`, of the point `ι_N(z)` of
the level-`N` theta embedding. -/
noncomputable def thetaPoint (N : ℕ) (z : Fin g → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g → Fin N) → ℂ :=
  fun k => levelTheta N (fun i => ((k i).val : ℤ)) z τ

/-- The coordinate of `ι_N(z)` at `k mod N` is the level-`N` theta function with index `k`. -/
theorem thetaPoint_reduceMod (N : ℕ) [NeZero N] (k : Fin g → ℤ) (z : Fin g → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : thetaPoint N z τ (reduceMod N k) = levelTheta N k z τ := by
  refine levelTheta_congr (NeZero.ne N) (fun i => ?_) z τ
  have h₀ := Int.emod_nonneg (k i) (Int.natCast_ne_zero.mpr (NeZero.ne N))
  simp only [reduceMod, Fin.val_ofNat, Int.natCast_mod, Int.toNat_of_nonneg h₀]
  exact (Int.mod_modEq _ _).trans (Int.mod_modEq (k i) N)

end EffectiveUniformMM
