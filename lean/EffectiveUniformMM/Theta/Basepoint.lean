/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Theta.Addition
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The level-`4` theta functions have no common zero, and the pinning equations

If all level-`4` theta functions vanish at `z₀`, then by the duplication formula and the product
formula `θ(z₀+u, τ) θ(z₀-u, τ) = 0` for every `u`. This contradicts the identity theorem on a
complex line, because the theta series is not identically zero. So `ι₄(z)` is a point of projective
space.

The pinning equations then determine `ι₄(u)`, and the pair `ι₄(u+v)`, `ι₄(u-v)`, from the points
`ι₈(0)`, `ι₈(u)`, `ι₈(v)` through quadratic expressions in the level-`8` coordinates.
-/

@[expose] public section

namespace EffectiveUniformMM

open Matrix Complex

open scoped Real

variable {g : ℕ}

/-- The theta series is entire along every complex line. -/
theorem differentiable_theta_line {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsSiegel τ) (a b : Fin g → ℝ) (z w : Fin g → ℂ) :
    Differentiable ℂ fun t : ℂ => theta a b (z + t • w) τ := by
  intro t₀
  -- On the ball `‖t‖ < ‖t₀‖ + 1` the arguments `z + t • w` stay in a fixed polydisc.
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound hτ a b (∑ i, ‖z i‖ + (‖t₀‖ + 1) * ∑ i, ‖w i‖)
  have hd : DifferentiableOn ℂ (fun t : ℂ => ∑' n, thetaTerm a b (z + t • w) τ n)
      (Metric.ball 0 (‖t₀‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) Metric.isOpen_ball
      fun n t ht => hbound _ (fun i => ?_) n
    · refine Differentiable.differentiableOn ?_
      simp only [thetaTerm, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · have ht' : ‖t‖ ≤ ‖t₀‖ + 1 := (mem_ball_zero_iff.mp ht).le
      have hz : ‖z i‖ ≤ ∑ j, ‖z j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
      have hw : ‖w i‖ ≤ ∑ j, ‖w j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i)
      calc ‖(z + t • w) i‖ ≤ ‖z i‖ + ‖t‖ * ‖w i‖ := by
            simpa only [Pi.add_apply, Pi.smul_apply, norm_smul] using norm_add_le (z i) (t • w i)
        _ ≤ _ := by gcongr
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- If a convergent series `∑ c_n f_n` is zero and a continuous linear map sends `f` to an
orthonormal family, then every coefficient `c_n` is zero. -/
private theorem coeff_eq_zero_of_hasSum_zero {ι X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L : X →L[ℂ] E) {f : ι → X}
    (hf : Orthonormal ℂ fun n => L (f n)) {c : ι → ℂ} (hc : HasSum (fun n => c n • f n) 0)
    (m : ι) : c m = 0 := by
  classical
  have hs := (innerSL ℂ (L (f m))).hasSum (L.hasSum hc)
  simp only [map_smul, map_zero, innerSL_apply_apply, orthonormal_iff_ite.mp hf, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at hs
  have hm := hasSum_single (f := fun n => if m = n then c n else 0) m
    fun n hn => by simp [hn.symm]
  simpa using hm.unique hs

/-- **Fourier uniqueness.** If `∑ |c_n| < ∞` and `∑ c_n e^{2πi n·x} = 0` for all real `x`, then
every `c_n` is zero. -/
private theorem coeff_eq_zero_of_tsum_mFourier {c : (Fin g → ℤ) → ℂ}
    (hc : Summable fun n => ‖c n‖)
    (h : ∀ x : Fin g → ℝ,
      ∑' n, c n * UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) = 0)
    (m : Fin g → ℤ) : c m = 0 := by
  have hs : Summable fun n => c n • UnitAddTorus.mFourier n :=
    .of_norm (by simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hc)
  have h0 : ∑' n, c n • UnitAddTorus.mFourier n = 0 := by
    ext y
    -- every point of the torus comes from a real vector
    obtain ⟨x, rfl⟩ : ∃ x : Fin g → ℝ, (fun i => (x i : UnitAddCircle)) = y :=
      ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose,
        funext fun i => (QuotientAddGroup.mk_surjective (y i)).choose_spec⟩
    rw [ContinuousMap.zero_apply, ← h x]
    exact ((ContinuousMap.evalCLM ℂ _).hasSum hs.hasSum).tsum_eq.symm
  exact coeff_eq_zero_of_hasSum_zero _ UnitAddTorus.orthonormal_mFourier (h0 ▸ hs.hasSum) m

/-- For real `x` the theta term is `e^{2πi a·x}` times a constant times the monomial
`e^{2πi n·x}`. -/
private theorem thetaTerm_ofReal (a b x : Fin g → ℝ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) :
    thetaTerm a b (fun i => (x i : ℂ)) τ n =
      cexp (2 * π * I * ∑ i, (a i : ℂ) * (x i : ℂ)) *
        (thetaTerm a b 0 τ n * UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle))) := by
  have hF : UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
      cexp (2 * π * I * ∑ i, (n i : ℂ) * (x i : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum,
      Finset.mul_sum, ofReal_one, div_one, mul_assoc]
  rw [hF, thetaTerm, thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsplit : (latticeShift a n ⬝ᵥ fun i => (x i : ℂ) + (b i : ℂ)) =
      ∑ i, (a i : ℂ) * (x i : ℂ) + (latticeShift a n ⬝ᵥ fun i => (0 : Fin g → ℂ) i + (b i : ℂ)) +
        ∑ i, (n i : ℂ) * (x i : ℂ) := by
    simp only [dotProduct, latticeShift, Pi.zero_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  ring

/-- The theta series is not identically zero in `z`. -/
theorem exists_theta_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a b : Fin g → ℝ) : ∃ z : Fin g → ℂ, theta a b z τ ≠ 0 := by
  by_contra! hzero
  -- On real arguments the series is a Fourier series with coefficients `thetaTerm a b 0 τ n ≠ 0`.
  refine Complex.exp_ne_zero _ (coeff_eq_zero_of_tsum_mFourier
    (summable_norm_thetaTerm hτ a b 0) (fun x => ?_) 0)
  have hx := hzero fun i => (x i : ℂ)
  simp only [theta_eq_tsum, thetaTerm_ofReal, tsum_mul_left] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)

/-- There is `u` with `θ[a;0](z₀+u, τ) ≠ 0` and `θ[a';0](z₀-u, τ) ≠ 0`. -/
theorem exists_theta_mul_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (a a' : Fin g → ℝ) (z₀ : Fin g → ℂ) :
    ∃ u : Fin g → ℂ, theta a 0 (z₀ + u) τ * theta a' 0 (z₀ - u) τ ≠ 0 := by
  by_contra! hzero
  obtain ⟨p, hp⟩ := exists_theta_ne_zero hτ a 0
  obtain ⟨q, hq⟩ := exists_theta_ne_zero hτ a' 0
  -- The line `u(t) = u₁ + t (u₂ - u₁)` with `z₀ + u₁ = p` and `z₀ - u₂ = q`.
  have hf := analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_theta_line hτ a 0 p (z₀ - q - (p - z₀)))
  have hh := analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_theta_line hτ a' 0 (z₀ - (p - z₀)) (-(z₀ - q - (p - z₀))))
  have hprod : ∀ t ∈ (Set.univ : Set ℂ),
      theta a 0 (p + t • (z₀ - q - (p - z₀))) τ *
        theta a' 0 (z₀ - (p - z₀) + t • -(z₀ - q - (p - z₀))) τ = 0 := by
    intro t _
    convert hzero (p - z₀ + t • (z₀ - q - (p - z₀))) using 3
    · abel
    · rw [smul_neg]
      abel
  -- Identity theorem: one factor vanishes on the whole line, against `t = 0` or `t = 1`.
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hprod isPreconnected_univ with h | h
  · exact hp (by simpa using h 0 (Set.mem_univ _))
  · refine hq ?_
    have h1 := h 1 (Set.mem_univ _)
    rwa [one_smul, show z₀ - (p - z₀) + -(z₀ - q - (p - z₀)) = q by abel] at h1

/-- **The level-`4` theta functions have no common zero** (`4Θ` is basepoint-free). -/
theorem exists_levelTheta_four_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (z : Fin g → ℂ) : ∃ k : Fin g → Fin 4, levelTheta 4 (fun i => ((k i).val : ℤ)) z τ ≠ 0 := by
  by_contra! hzero
  have hall (k : Fin g → ℤ) : levelTheta 4 k z τ = 0 :=
    (thetaPoint_reduceMod 4 k z τ).symm.trans (hzero _)
  -- Duplication with `p = p'`: every `θ[p/2;0](2z, 2τ)` is zero.
  have hhalf (p : Fin g → Fin 2) :
      theta (fun i => ((p i).val : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • τ) = 0 := by
    refine mul_self_eq_zero.mp ?_
    rw [theta_half_mul_theta_half hτ]
    simp only [hall, zero_mul, Finset.sum_const_zero]
  -- The product formula then kills `θ(z+u, τ) θ(z-u, τ)` for every `u`.
  obtain ⟨u, hu⟩ := exists_theta_mul_ne_zero hτ 0 0 z
  refine hu ?_
  rw [theta_mul_theta hτ]
  refine Finset.sum_eq_zero fun ε _ => ?_
  have hz : z + u + (z - u) = (2 : ℂ) • z := by
    rw [two_smul]
    abel
  simp only [Pi.zero_apply, add_zero, hz, hhalf, zero_mul]

/-- The level-`8` theta functions have no common zero. -/
theorem exists_levelTheta_eight_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (z : Fin g → ℂ) : ∃ k : Fin g → Fin 8, levelTheta 8 (fun i => ((k i).val : ℤ)) z τ ≠ 0 := by
  by_contra! hzero
  have hall (k : Fin g → ℤ) : levelTheta 8 k z τ = 0 :=
    (thetaPoint_reduceMod 8 k z τ).symm.trans (hzero _)
  -- The addition formula kills `θ_0(z+v) θ_0(z-v)` for every `v`.
  have h4τ : IsSiegel ((4 : ℂ) • τ) := by
    simpa using hτ.smul (c := 4) four_pos
  obtain ⟨u, hu⟩ := exists_theta_mul_ne_zero h4τ 0 0 ((4 : ℂ) • z)
  refine hu ?_
  have h := levelTheta_four_add_mul_sub hτ 0 0 z ((4 : ℂ)⁻¹ • u)
  simp only [hall, zero_mul, Finset.sum_const_zero] at h
  have hadd : (4 : ℂ) • (z + (4 : ℂ)⁻¹ • u) = (4 : ℂ) • z + u := by module
  have hsub : (4 : ℂ) • (z - (4 : ℂ)⁻¹ • u) = (4 : ℂ) • z - u := by module
  have hchar : (fun i => (((0 : Fin g → ℤ) i : ℤ) : ℝ) / 4) = 0 := by
    funext i
    simp
  simpa only [levelTheta, hchar, Nat.cast_ofNat, hadd, hsub] using h

/-- Two coordinate vectors represent the same point of projective space: they differ by a nonzero
scalar. -/
def SameProjPoint {ι : Type*} (x y : ι → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ x = c • y

/-- The bilinear form `R_{k,l}(y, y') = ∑_ε y_{(4ε+k+l)/8} y'_{(4ε+k-l)/8}` in level-`8`
coordinates, with indices reduced modulo `8`. -/
def crossSum (y y' : (Fin g → Fin 8) → ℂ) (k l : Fin g → Fin 4) : ℂ :=
  ∑ ε : Fin g → Fin 2,
    y (reduceMod 8 fun i => 4 * ((ε i).val : ℤ) + ((k i).val : ℤ) + ((l i).val : ℤ)) *
      y' (reduceMod 8 fun i => 4 * ((ε i).val : ℤ) + ((k i).val : ℤ) - ((l i).val : ℤ))

/-- The addition formula in level-`8` coordinates. -/
theorem crossSum_thetaPoint {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (u v : Fin g → ℂ) (k l : Fin g → Fin 4) :
    crossSum (thetaPoint 8 u τ) (thetaPoint 8 v τ) k l =
      thetaPoint 4 (u + v) τ k * thetaPoint 4 (u - v) τ l := by
  simp only [crossSum, thetaPoint_reduceMod]
  exact (levelTheta_four_add_mul_sub hτ _ _ u v).symm

/-- Rescaling the two level-`8` points rescales `R_{k,l}`. -/
private theorem crossSum_smul (c c' : ℂ) (y y' : (Fin g → Fin 8) → ℂ) (k l : Fin g → Fin 4) :
    crossSum (c • y) (c' • y') k l = c * c' * crossSum y y' k l := by
  simp only [crossSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ => by ring

/-- A vector with `x_a p_{a₀} = x_{a₀} p_a` for all `a`, where `x_{a₀}, p_{a₀} ≠ 0`, is a nonzero
multiple of `p`. -/
private theorem exists_smul_of_cross {ι : Type*} {p x : ι → ℂ} {a₀ : ι} (hp : p a₀ ≠ 0)
    (hx : x a₀ ≠ 0) (h : ∀ a, x a * p a₀ = x a₀ * p a) : SameProjPoint x p := by
  refine ⟨x a₀ / p a₀, div_ne_zero hx hp, funext fun a => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp, h a]

/-- For nonzero vectors, `x ⊗ w` is proportional to `p ⊗ q` if and only if `x` is proportional to
`p` and `w` is proportional to `q`. -/
private theorem rank_one_iff {ι : Type*} {p q x w : ι → ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hx : x ≠ 0)
    (hw : w ≠ 0) :
    (∀ a b a' b', x a * w b * (p a' * q b') - x a' * w b' * (p a * q b) = 0) ↔
      SameProjPoint x p ∧ SameProjPoint w q := by
  constructor
  · intro h
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hp
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hq
    obtain ⟨a₁, ha₁⟩ := Function.ne_iff.mp hx
    obtain ⟨b₁, hb₁⟩ := Function.ne_iff.mp hw
    simp only [Pi.zero_apply] at ha₀ hb₀ ha₁ hb₁
    -- `x_{a₀} w_{b₀}` is nonzero, because `x_{a₁} w_{b₁} p_{a₀} q_{b₀}` is.
    have hne : x a₀ * w b₀ ≠ 0 := by
      intro h0
      have h1 := h a₁ b₁ a₀ b₀
      rw [h0, zero_mul, sub_zero] at h1
      exact mul_ne_zero (mul_ne_zero ha₁ hb₁) (mul_ne_zero ha₀ hb₀) h1
    have hxa : x a₀ ≠ 0 := left_ne_zero_of_mul hne
    have hwb : w b₀ ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨exists_smul_of_cross ha₀ hxa fun a => ?_, exists_smul_of_cross hb₀ hwb fun b => ?_⟩
    · refine mul_right_cancel₀ (mul_ne_zero hwb hb₀) ?_
      linear_combination h a b₀ a₀ b₀
    · refine mul_right_cancel₀ (mul_ne_zero hxa ha₀) ?_
      linear_combination h a₀ b a₀ b₀
  · rintro ⟨⟨c, -, rfl⟩, d, -, rfl⟩ a b a' b'
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The coordinate vector of `ι₄(z)` is nonzero. -/
theorem thetaPoint_four_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ)
    (z : Fin g → ℂ) : thetaPoint 4 z τ ≠ 0 :=
  Function.ne_iff.mpr (exists_levelTheta_four_ne_zero hτ z)

/-- **Pinning `ι₄(u+v)` and `ι₄(u-v)`.** Let `y, y'` represent the level-`8` points `ι₈(u)` and
`ι₈(v)`. Nonzero vectors `x, w` satisfy `x_k w_l R_{k',l'}(y, y') = x_{k'} w_{l'} R_{k,l}(y, y')`
for all indices if and only if `x` represents `ι₄(u+v)` and `w` represents `ι₄(u-v)`. -/
theorem pin_add_sub_iff {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (u v : Fin g → ℂ)
    {y y' : (Fin g → Fin 8) → ℂ} (hy : SameProjPoint y (thetaPoint 8 u τ))
    (hy' : SameProjPoint y' (thetaPoint 8 v τ))
    {x w : (Fin g → Fin 4) → ℂ} (hx : x ≠ 0) (hw : w ≠ 0) :
    (∀ k l k' l', x k * w l * crossSum y y' k' l' - x k' * w l' * crossSum y y' k l = 0) ↔
      SameProjPoint x (thetaPoint 4 (u + v) τ) ∧ SameProjPoint w (thetaPoint 4 (u - v) τ) := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨c', hc', rfl⟩ := hy'
  rw [← rank_one_iff (thetaPoint_four_ne_zero hτ (u + v)) (thetaPoint_four_ne_zero hτ (u - v))
    hx hw]
  refine forall₄_congr fun k l k' l' => ?_
  rw [crossSum_smul, crossSum_smul, crossSum_thetaPoint hτ, crossSum_thetaPoint hτ]
  have hcc : c * c' ≠ 0 := mul_ne_zero hc hc'
  constructor
  · intro h
    refine (mul_eq_zero.mp ?_).resolve_left hcc
    linear_combination h
  · intro h
    linear_combination c * c' * h

/-- **Pinning `ι₄(u)`.** Let `y, y₀` represent the level-`8` points `ι₈(u)`, `ι₈(0)`. A nonzero
vector `x` satisfies `x_k x_l R_{k',l'}(y, y₀) = x_{k'} x_{l'} R_{k,l}(y, y₀)` for all indices if
and only if it represents `ι₄(u)`. -/
theorem pin_iff {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (u : Fin g → ℂ)
    {y y₀ : (Fin g → Fin 8) → ℂ} (hy : SameProjPoint y (thetaPoint 8 u τ))
    (hy₀ : SameProjPoint y₀ (thetaPoint 8 0 τ)) {x : (Fin g → Fin 4) → ℂ} (hx : x ≠ 0) :
    (∀ k l k' l', x k * x l * crossSum y y₀ k' l' - x k' * x l' * crossSum y y₀ k l = 0) ↔
      SameProjPoint x (thetaPoint 4 u τ) := by
  simpa only [add_zero, sub_zero, and_self_iff] using pin_add_sub_iff hτ u 0 hy hy₀ hx hx

end EffectiveUniformMM
