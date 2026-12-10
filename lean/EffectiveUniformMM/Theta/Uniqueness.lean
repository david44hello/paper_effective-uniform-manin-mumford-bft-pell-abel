/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Periodicity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Theta functions are determined by their quasi-periodicity

A continuous function `f` on `ℂ^g` that is holomorphic on every complex line and has the same
behaviour as `θ[a; b](·, τ)` under the translations by `ℤ^g` and `τ ℤ^g` is a constant multiple of
`θ[a; b](·, τ)`. Proof: the second relation is a recursion for the Fourier coefficients of `f` on
the real torus, so they are those of a multiple of the theta series; then `f` and that multiple
agree on `ℝ^g`, hence on `ℂ^g`.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex MeasureTheory Filter

open scoped Real Topology

variable {g : ℕ}

/-- The theta series is a continuous function of `z ∈ ℂ^g`. -/
theorem continuous_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (a b : Fin g → ℝ) :
    Continuous fun z : Fin g → ℂ => theta a b z τ := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  -- On the ball `‖z‖ < ‖z₀‖ + 1` the series converges uniformly.
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound hτ a b (‖z₀‖ + 1)
  have hc : ContinuousOn (fun z : Fin g → ℂ => ∑' n, thetaTerm a b z τ n)
      (Metric.ball 0 (‖z₀‖ + 1)) := by
    refine continuousOn_tsum (fun n => Continuous.continuousOn ?_) hu fun n z hz =>
      hbound z (fun i => (norm_le_pi_norm z i).trans (mem_ball_zero_iff.mp hz).le) n
    simp only [thetaTerm, dotProduct]
    fun_prop
  exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

/-! ### Tools: the identity theorem, integrals over a period box, and the torus -/

/-- Two entire functions of one variable that agree on the real line are equal. -/
private theorem eq_of_eq_on_real {p q : ℂ → ℂ} (hp : Differentiable ℂ p)
    (hq : Differentiable ℂ q) (h : ∀ t : ℝ, p t = q t) (t : ℂ) : p t = q t := by
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (analyticOnNhd_univ_iff_differentiable.mpr hp)
    (analyticOnNhd_univ_iff_differentiable.mpr hq) ?_) t
  -- `0` is a limit of nonzero real numbers.
  have hlim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  exact hlim.frequently (Frequently.of_forall h)

/-- If two functions on `ℂ^g` are holomorphic on complex lines and agree on `ℝ^g`, they are
equal. -/
private theorem eq_of_eq_on_real_points {p q : (Fin g → ℂ) → ℂ}
    (hp : ∀ z w : Fin g → ℂ, Differentiable ℂ fun t : ℂ => p (z + t • w))
    (hq : ∀ z w : Fin g → ℂ, Differentiable ℂ fun t : ℂ => q (z + t • w))
    (h : ∀ x : Fin g → ℝ, p (fun i => (x i : ℂ)) = q fun i => (x i : ℂ)) (z : Fin g → ℂ) :
    p z = q z := by
  -- The line `t ↦ Re z + t Im z` is real for real `t` and passes through `z` at `t = i`.
  have hz : ((fun i => ((z i).re : ℂ)) + I • fun i => ((z i).im : ℂ)) = z := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, re_add_im]
  have hline := eq_of_eq_on_real (hp (fun i => ((z i).re : ℂ)) fun i => ((z i).im : ℂ))
    (hq (fun i => ((z i).re : ℂ)) fun i => ((z i).im : ℂ)) (fun t => ?_) I
  · simpa only [hz] using hline
  · have ht : ((fun i => ((z i).re : ℂ)) + (t : ℂ) • fun i => ((z i).im : ℂ)) =
        fun i => (((z i).re + t * (z i).im : ℝ) : ℂ) := by
      funext i
      simp
    simpa only [ht] using h fun i => (z i).re + t * (z i).im

/-- The period box `∏ (v_i, v_i + 1]` in `ℝ^g`. -/
private def unitBox (v : Fin g → ℝ) : Set (Fin g → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc (v i) (v i + 1)}

/-- An integral over the period box of a function that is continuous, and entire in the parameter
`t`, is entire in `t`. -/
private theorem differentiable_integral_unitBox {φ : (Fin g → ℝ) → ℂ → ℂ}
    (hφ : Continuous (Function.uncurry φ)) (hd : ∀ x, Differentiable ℂ (φ x)) (v : Fin g → ℝ) :
    Differentiable ℂ fun t => ∫ x in unitBox v, φ x t := by
  intro t₀
  have hK : IsCompact (Set.Icc v fun i => v i + 1) := isCompact_Icc
  have hsub : unitBox v ⊆ Set.Icc v fun i => v i + 1 :=
    fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hmeas : MeasurableSet (unitBox v) := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hfin : volume (unitBox v) ≠ ⊤ := ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  -- `φ` is bounded on a compact neighbourhood, so Cauchy's estimate bounds the derivative.
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall t₀ 2)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hint (t : ℂ) : IntegrableOn (fun x => φ x t) (unitBox v) :=
    ((hφ.comp (by fun_prop : Continuous fun x : Fin g → ℝ => (x, t))).continuousOn
      |>.integrableOn_compact hK).mono_set hsub
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => φ x t)
    (F' := fun t x => deriv (φ x) t) (bound := fun _ => C) (Metric.ball_mem_nhds t₀ one_pos)
    (.of_forall fun t => (hint t).aestronglyMeasurable) (hint t₀) ?_ ?_
    (integrableOn_const hfin) ?_).2.differentiableAt
  · exact ((stronglyMeasurable_deriv_with_param hφ).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hmeas] with x hx t ht
    have hbound := norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) one_pos
      (hd x).diffContOnCl fun w hw => hC (x, w) ⟨hsub hx, ?_⟩
    · simpa using! hbound
    · rw [Metric.mem_closedBall]
      have h₁ : dist w t = 1 := hw
      have h₂ : dist t t₀ < 1 := ht
      linarith [dist_triangle w t t₀]
  · exact .of_forall fun x t _ => (hd x t).hasDerivAt

/-- A continuous `ℤ^g`-periodic function on `ℝ^g` descends to the torus. -/
private theorem exists_torus_lift {p : (Fin g → ℝ) → ℂ} (hp : Continuous p)
    (hper : ∀ (x : Fin g → ℝ) (m : Fin g → ℤ), p (fun i => x i + (m i : ℝ)) = p x) :
    ∃ F : C(UnitAddTorus (Fin g), ℂ),
      ∀ x : Fin g → ℝ, F (fun i => (x i : UnitAddCircle)) = p x := by
  let proj : C(Fin g → ℝ, UnitAddTorus (Fin g)) := ⟨fun x i => (x i : UnitAddCircle), by fun_prop⟩
  have hquot : Topology.IsQuotientMap proj :=
    (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hfac : Function.FactorsThrough (⟨p, hp⟩ : C(Fin g → ℝ, ℂ)) proj := by
    intro x y hxy
    have hex (i : Fin g) : ∃ m : ℤ, x i = y i + m := by
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp
        (show ((x i - y i : ℝ) : UnitAddCircle) = 0 by
          rw [AddCircle.coe_sub, sub_eq_zero]
          exact congrFun hxy i)
      refine ⟨m, ?_⟩
      rw [zsmul_one] at hm
      linarith
    choose m hm using hex
    rw [show x = fun i => y i + (m i : ℝ) from funext hm]
    exact hper y m
  exact ⟨hquot.lift ⟨p, hp⟩ hfac, fun x => DFunLike.congr_fun (hquot.lift_comp ⟨p, hp⟩ hfac) x⟩

/-- **Shift of the contour.** Let `h` be continuous, holomorphic on complex lines and
`ℤ^g`-periodic. Then the mean of `h` over `ζ + [0,1]^g` does not depend on `ζ ∈ ℂ^g`. -/
private theorem integral_unitBox_add {h : (Fin g → ℂ) → ℂ} (hcont : Continuous h)
    (hline : ∀ z w : Fin g → ℂ, Differentiable ℂ fun t : ℂ => h (z + t • w))
    (hper : ∀ (z : Fin g → ℂ) (m : Fin g → ℤ), h (z + fun i => (m i : ℂ)) = h z)
    (ζ : Fin g → ℂ) :
    ∫ x in unitBox 0, h ((fun i => (x i : ℂ)) + ζ) = ∫ x in unitBox 0, h fun i => (x i : ℂ) := by
  refine eq_of_eq_on_real_points
    (p := fun ζ => ∫ x in unitBox (0 : Fin g → ℝ), h ((fun i => (x i : ℂ)) + ζ))
    (q := fun _ => ∫ x in unitBox (0 : Fin g → ℝ), h fun i => (x i : ℂ))
    (fun z w => ?_) (fun _ _ => differentiable_const _) (fun v => ?_) ζ
  · -- The mean is entire along every complex line.
    refine differentiable_integral_unitBox
      (φ := fun x t => h ((fun i => (x i : ℂ)) + (z + t • w))) ?_ (fun x => ?_) 0
    · refine hcont.comp ?_
      fun_prop
    · simpa only [add_assoc] using hline ((fun i => (x i : ℂ)) + z) w
  · -- For a real translation use the periodicity.
    obtain ⟨F, hF⟩ := exists_torus_lift (p := fun x => h fun i => (x i : ℂ))
      (hcont.comp (by fun_prop)) fun x m => by
        rw [← hper (fun i => (x i : ℂ)) m]
        congr 1
        funext i
        simp
    have hmove : ∫ x in unitBox v, h (fun i => (x i : ℂ)) =
        ∫ x in unitBox 0, h fun i => (x i : ℂ) := by
      have hbox := (UnitAddTorus.mFourierCoeff_eq_integral F 0 v).symm.trans
        (UnitAddTorus.mFourierCoeff_eq_integral F 0 0)
      simpa only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul, hF]
        using! hbox
    have hpre : (fun x => x + v) ⁻¹' unitBox v = unitBox 0 := by
      ext x
      refine forall_congr' fun i => ?_
      simp only [Pi.add_apply, Pi.zero_apply, Set.mem_Ioc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have htrans := (measurePreserving_add_right volume v).setIntegral_preimage_emb
      (measurableEmbedding_addRight v) (fun x => h fun i => (x i : ℂ)) (unitBox v)
    rw [hpre, hmove] at htrans
    rw [← htrans]
    refine integral_congr_ae (.of_forall fun x => congrArg h (funext fun i => ?_))
    simp

/-! ### The Fourier coefficients of a quasi-periodic function -/

/-- The monomial `e^{2πi n·x}` on the torus. -/
private theorem mFourier_coe (n : Fin g → ℤ) (x : Fin g → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
      cexp (2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ fun i => (x i : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum,
    dotProduct, Finset.mul_sum, ofReal_one, div_one, mul_assoc]

/-- The shifted lattice vector `n + a` as a sum of two vectors. -/
private theorem latticeShift_eq_add (a : Fin g → ℝ) (n : Fin g → ℤ) :
    latticeShift a n = (fun i => (n i : ℂ)) + fun i => (a i : ℂ) := rfl

/-- For real `x`, the theta term is `e^{2πi a·x}` times its value at `0` times `e^{2πi n·x}`. -/
private theorem thetaTerm_real (a b x : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) :
    thetaTerm a b (fun i => (x i : ℂ)) τ n =
      cexp (2 * π * I * ((fun i => (a i : ℂ)) ⬝ᵥ fun i => (x i : ℂ))) *
        (thetaTerm a b 0 τ n * UnitAddTorus.mFourier n fun i => (x i : UnitAddCircle)) := by
  rw [mFourier_coe, thetaTerm, thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hx : (fun i => (x i : ℂ) + (b i : ℂ)) = (fun i => (x i : ℂ)) + fun i => (b i : ℂ) := rfl
  have h0 : (fun i => (0 : Fin g → ℂ) i + (b i : ℂ)) = fun i => (b i : ℂ) := by simp
  rw [hx, h0, dotProduct_add, latticeShift_eq_add a n, add_dotProduct _ _ fun i => (x i : ℂ)]
  ring

/-- The recursion for `h_n(z) = f(z) e^{-2πi (n+a)·z}`: the translate of `h_0` by `τ n` is a
multiple of `h_n`, and the constant is a quotient of two terms of the theta series. -/
private theorem thetaTerm_mul_translate {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (a b : Fin g → ℝ) {f : (Fin g → ℂ) → ℂ}
    (hquasi : ∀ (z : Fin g → ℂ) (n : Fin g → ℤ),
      f (z + τ *ᵥ fun i => (n i : ℂ)) =
        cexp (-(π * I * ((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ))) -
          2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ fun i => z i + (b i : ℂ))) * f z)
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaTerm a b 0 τ n * (f (z + τ *ᵥ fun i => (n i : ℂ)) *
        cexp (-(2 * π * I * (latticeShift a 0 ⬝ᵥ (z + τ *ᵥ fun i => (n i : ℂ)))))) =
      thetaTerm a b 0 τ 0 * (f z * cexp (-(2 * π * I * (latticeShift a n ⬝ᵥ z)))) := by
  have hsymm : (fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (a i : ℂ)) =
      (fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  have hz : (fun i => z i + (b i : ℂ)) = z + fun i => (b i : ℂ) := rfl
  have h0 : (fun i => (0 : Fin g → ℂ) i + (b i : ℂ)) = fun i => (b i : ℂ) := by simp
  have ha : latticeShift a 0 = fun i => (a i : ℂ) := by
    funext i
    simp [latticeShift]
  rw [hquasi, thetaTerm, thetaTerm, h0, hz, ha, latticeShift_eq_add a n]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hsymm]
  rw [show ∀ p q r s : ℂ, p * (q * r * s) = p * q * s * r by intros; ring,
    show ∀ p q r : ℂ, p * (q * r) = p * r * q by intros; ring,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-- **Uniqueness of theta functions.** Let `f : ℂ^g → ℂ` be continuous and holomorphic on every
complex line, with `f(z + m) = exp(2πi aᵀ m) f(z)` and
`f(z + τ n) = exp(-πi nᵀ τ n - 2πi nᵀ (z + b)) f(z)` for all `m, n ∈ ℤ^g`. Then `f` is a constant
multiple of `θ[a; b](·, τ)`. -/
theorem exists_eq_const_mul_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) {f : (Fin g → ℂ) → ℂ} (hcont : Continuous f)
    (hline : ∀ z w : Fin g → ℂ, Differentiable ℂ fun t : ℂ => f (z + t • w))
    (hint : ∀ (z : Fin g → ℂ) (m : Fin g → ℤ),
      f (z + fun i => (m i : ℂ)) = cexp (2 * π * I * ∑ i, (a i : ℂ) * (m i : ℂ)) * f z)
    (hquasi : ∀ (z : Fin g → ℂ) (n : Fin g → ℤ),
      f (z + τ *ᵥ fun i => (n i : ℂ)) =
        cexp (-(π * I * ((fun i => (n i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (n i : ℂ))) -
          2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ fun i => z i + (b i : ℂ))) * f z) :
    ∃ c : ℂ, ∀ z, f z = c * theta a b z τ := by
  -- `h_n(z) = f(z) e^{-2πi (n+a)·z}`.
  let h (n : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
    f z * cexp (-(2 * π * I * (latticeShift a n ⬝ᵥ z)))
  have hhcont (n : Fin g → ℤ) : Continuous (h n) := by
    refine hcont.mul ?_
    simp only [dotProduct]
    fun_prop
  have hhline (n : Fin g → ℤ) (z w : Fin g → ℂ) :
      Differentiable ℂ fun t : ℂ => h n (z + t • w) := by
    refine (hline z w).mul ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have ha0 : latticeShift a 0 = fun i => (a i : ℂ) := by
    funext i
    simp [latticeShift]
  have hhper (z : Fin g → ℂ) (m : Fin g → ℤ) : h 0 (z + fun i => (m i : ℂ)) = h 0 z := by
    simp only [h, hint, ha0, dotProduct_add]
    rw [mul_right_comm, ← Complex.exp_add, mul_comm]
    congr 2
    simp only [dotProduct]
    ring
  -- `h_0` descends to a continuous function `F` on the torus.
  obtain ⟨F, hF⟩ := exists_torus_lift (p := fun x => h 0 fun i => (x i : ℂ))
    ((hhcont 0).comp (by fun_prop)) fun x m => by
      rw [← hhper (fun i => (x i : ℂ)) m]
      congr 1
      funext i
      simp
  -- The Fourier coefficients of `F`: the shift of the contour by `τ n` gives a recursion.
  set c : ℂ := (∫ x in unitBox (0 : Fin g → ℝ), h 0 fun i => (x i : ℂ)) / thetaTerm a b 0 τ 0
    with hc
  have hT (n : Fin g → ℤ) : thetaTerm a b 0 τ n ≠ 0 := Complex.exp_ne_zero _
  have hcoeff (n : Fin g → ℤ) : UnitAddTorus.mFourierCoeff F n = c * thetaTerm a b 0 τ n := by
    have hn : UnitAddTorus.mFourierCoeff F n =
        ∫ x in unitBox (0 : Fin g → ℝ), h n fun i => (x i : ℂ) := by
      refine (UnitAddTorus.mFourierCoeff_eq_integral F n 0).trans
        (integral_congr_ae (.of_forall fun x => ?_))
      simp only [hF, h, mFourier_coe, smul_eq_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [latticeShift, dotProduct, Pi.neg_apply, Int.cast_neg, Pi.zero_apply,
        Int.cast_zero, zero_add, add_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hshift := integral_unitBox_add (hhcont 0) (hhline 0) hhper (τ *ᵥ fun i => (n i : ℂ))
    have hmul := congrArg (thetaTerm a b 0 τ n * ·) hshift
    simp only [h, ← integral_const_mul, thetaTerm_mul_translate hτ.1 a b hquasi] at hmul
    rw [integral_const_mul, integral_const_mul] at hmul
    rw [hn, hc, div_mul_eq_mul_div, eq_div_iff (hT 0), mul_comm, hmul, mul_comm]
  -- So `F` is the sum of its Fourier series, and `f = c θ` on `ℝ^g`.
  have hsum : Summable (UnitAddTorus.mFourierCoeff F) := by
    simp only [funext hcoeff]
    exact (summable_norm_thetaTerm hτ a b 0).of_norm.mul_left c
  refine ⟨c, eq_of_eq_on_real_points hline
    (fun z w => (differentiable_theta_line hτ a b z w).const_mul c) fun x => ?_⟩
  have hx := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    fun i => (x i : UnitAddCircle)).tsum_eq
  simp only [hcoeff, hF, smul_eq_mul, mul_assoc, tsum_mul_left] at hx
  simp only [theta_eq_tsum, thetaTerm_real, tsum_mul_left]
  rw [mul_left_comm, hx]
  simp only [h, ha0]
  rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

end EffectiveUniformMM
