/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import EffectiveUniformMM.Pell.Derivation
public import EffectiveUniformMM.Pell.LocalResidue
public import EffectiveUniformMM.Pell.SquareRoot
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer

/-!
# Abel's theorem on elementary integrals

Over an algebraically closed field of characteristic zero, with `D` monic and squarefree of
degree `2g + 2`, the Pell equation `A² - D B² = 1` has a solution with `B ≠ 0` if and only if
there is a polynomial `h` of degree exactly `g` for which `h / √D` has the form
`dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` in the function field `K(x)(√D)`. By Liouville's theorem this form
is equivalent to the integral `∫ h dx / √D` being elementary.
-/

@[expose] public section

namespace EffectiveUniformMM

open Polynomial

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- The embedding `K(X) → K((1/X))`. -/
noncomputable def ratToInf (K : Type*) [Field K] : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (toInf_injective (K := K))

@[simp] theorem ratToInf_poly (p : K[X]) : ratToInf K (ι p) = toInf K p :=
  IsFractionRing.lift_algebraMap _ _

theorem noRel_ratFunc {s : LaurentSeries K} (hr : NoRel s) {x y : RatFunc K}
    (h : ratToInf K x + ratToInf K y * s = 0) : y = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) x
  obtain ⟨p', q', hq', rfl⟩ := IsFractionRing.div_surjective (A := K[X]) y
  have e1 := toInf_ne_zero (nonZeroDivisors.ne_zero hq)
  have e2 := toInf_ne_zero (nonZeroDivisors.ne_zero hq')
  simp only [map_div₀, ratToInf_poly] at h
  have h1 := (hr (p * q') (p' * q) (by
    rw [map_mul, map_mul]
    field_simp at h
    linear_combination h)).2
  rw [(mul_eq_zero.1 h1).resolve_right (nonZeroDivisors.ne_zero hq), map_zero, zero_div]

section Transfer

variable {D : K[X]} {s : LaurentSeries K}

/-- `2 D s' = D' s`. -/
theorem two_D_ddx_root (hs : s ^ 2 = toInf K D) :
    2 * toInf K D * ddx s = toInf K (derivative D) * s := by
  rw [← two_mul_ddx_root hs, ← hs]; ring

theorem ddx_of_curve (hs : s ^ 2 = toInf K D) {v : LaurentSeries K} {a b e : K[X]} (he : e ≠ 0)
    (hv : toInf K e * v = toInf K a + toInf K b * s) :
    ∃ x : RatFunc K, 2 * toInf K D * ddx v = ratToInf K x + ratToInf K (exactQ D b e) * s := by
  have hE := toInf_ne_zero he
  have h1 := congrArg ddx hv
  rw [ddx_mul, ddx_add, ddx_mul, ddx_toInf, ddx_toInf, ddx_toInf] at h1
  refine ⟨ι (2 * D * (e * derivative a - derivative e * a)) / ι (e ^ 2), ?_⟩
  simp only [exactQ, map_div₀, ratToInf_poly, map_mul, map_add, map_sub, map_pow, map_ofNat]
  have h2 := two_D_ddx_root hs
  field_simp
  linear_combination 2 * toInf K D * toInf K e * h1 - 2 * toInf K D * toInf K (derivative e) * hv +
    toInf K e * toInf K b * h2

theorem nrm_ne_zero_of_curve (hs : s ^ 2 = toInf K D) (hr : NoRel s) {u : LaurentSeries K}
    (hu : u ≠ 0) {a b e : K[X]} (he : e ≠ 0) (h : toInf K e * u = toInf K a + toInf K b * s) :
    nrm D a b ≠ 0 := by
  intro h0
  have h1 : (toInf K a - toInf K b * s) * (toInf K a + toInf K b * s) = 0 := by
    have := congrArg (toInf K) h0
    simp only [nrm, map_sub, map_mul, map_pow, map_zero, ← hs] at this
    linear_combination this
  rcases mul_eq_zero.1 h1 with h2 | h2
  · obtain ⟨h3, h4⟩ := hr a (-b) (by rw [map_neg]; linear_combination h2)
    rw [h3, neg_eq_zero.1 h4, map_zero, zero_mul, add_zero] at h
    exact mul_ne_zero (toInf_ne_zero he) hu h
  · rw [h2] at h
    exact mul_ne_zero (toInf_ne_zero he) hu h

theorem logDeriv_of_curve (hs : s ^ 2 = toInf K D) (hr : NoRel s) {u : LaurentSeries K}
    (hu : u ≠ 0) {a b e : K[X]} (he : e ≠ 0) (h : toInf K e * u = toInf K a + toInf K b * s) :
    ∃ x : RatFunc K, 2 * toInf K D * (ddx u / u) =
      ratToInf K x + ratToInf K (logQ D a b) * s := by
  have hn := toInf_ne_zero (nrm_ne_zero_of_curve hs hr hu he h)
  have hE := toInf_ne_zero he
  have h1 := congrArg ddx h
  rw [ddx_mul, ddx_add, ddx_mul, ddx_toInf, ddx_toInf, ddx_toInf] at h1
  have h2 := two_D_ddx_root hs
  refine ⟨ι (2 * D * derivative a * a - (2 * D * derivative b + b * derivative D) * b * D) /
    ι (nrm D a b) - ι (2 * D * derivative e) / ι e, ?_⟩
  have hN : toInf K (nrm D a b) =
      (toInf K a - toInf K b * s) * (toInf K a + toInf K b * s) := by
    simp only [nrm, map_sub, map_mul, map_pow, ← hs]; ring
  have key : 2 * toInf K D * ddx u * (toInf K e * toInf K (nrm D a b)) =
      (toInf K (2 * D * derivative a * a -
          (2 * D * derivative b + b * derivative D) * b * D) * toInf K e -
        toInf K (2 * D * derivative e) * toInf K (nrm D a b) +
        toInf K (wrn D a b) * toInf K e * s) * u := by
    rw [hN, ← h]
    simp only [wrn, map_sub, map_mul, map_add, map_ofNat]
    linear_combination (2 * toInf K D * (toInf K a - toInf K b * s) * toInf K e * u) * h1 +
      toInf K b * (toInf K a - toInf K b * s) * toInf K e * u * h2 -
      (2 * toInf K D * toInf K (derivative b) * toInf K b +
        toInf K b * toInf K (derivative D) * toInf K b) * toInf K e * u * hs
  simp only [logQ, map_sub, map_div₀, ratToInf_poly]
  rw [map_sub] at key
  rw [mul_div_assoc', div_eq_iff hu]
  field_simp
  linear_combination key

end Transfer

/-- Constants of a relation among rational functions can be replaced by integers. -/
theorem exists_int_combination [CharZero K] {r : ℕ} (c : Fin r → K) (L : Fin r → RatFunc K)
    (h : ∑ i, ι (C (c i)) * L i ≠ 0) :
    ∃ z : Fin r → ℤ, ∑ i, z i • L i ≠ 0 ∧
      ∀ m : Fin r → ℤ, ∑ i, c i * m i = 0 → ∑ i, z i * m i = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ K
  obtain ⟨k, hk⟩ : ∃ k, ∑ i, ι (C ((B.repr (c i) k : ℚ) : K)) * L i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    let S := Finset.univ.biUnion fun i => (B.repr (c i)).support
    have hci : ∀ i, c i = ∑ k ∈ S, ((B.repr (c i) k : ℚ) : K) * B k := by
      intro i
      conv_lhs => rw [← B.linearCombination_repr (c i), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (s := S)
        (Finset.subset_biUnion_of_mem (fun i => (B.repr (c i)).support) (Finset.mem_univ i)) _
        (by simp)]
      exact Finset.sum_congr rfl fun k _ => Rat.smul_def _ _
    calc ∑ i, ι (C (c i)) * L i
        = ∑ i, ∑ k ∈ S, ι (C (B k)) * (ι (C ((B.repr (c i) k : ℚ) : K)) * L i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hci i]
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_mul]; ring
      _ = ∑ k ∈ S, ι (C (B k)) * ∑ i, ι (C ((B.repr (c i) k : ℚ) : K)) * L i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hc k, mul_zero]
  obtain ⟨⟨N, hN⟩, hz⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => B.repr (c i) k)
  choose z hz using hz
  have hN0 : N ≠ 0 := nonZeroDivisors.ne_zero hN
  have hz' : ∀ i, (z i : ℚ) = N * B.repr (c i) k := fun i => by
    have := hz i
    simpa [Algebra.smul_def] using this
  refine ⟨z, ?_, ?_⟩
  · have e : ∑ i, z i • L i = ι (C (N : K)) * ∑ i, ι (C ((B.repr (c i) k : ℚ) : K)) * L i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul, ← C_mul]
      have : (N : K) * ((B.repr (c i) k : ℚ) : K) = ((z i : ℤ) : K) := by
        have := congrArg (fun q : ℚ => (q : K)) (hz' i)
        push_cast at this
        exact this.symm
      rw [this, zsmul_eq_mul]
      simp
    rw [e]
    exact mul_ne_zero (iota_ne_zero (C_ne_zero.2 (by exact_mod_cast hN0))) hk
  · intro m hm
    have h1 : ∑ i, (m i : ℚ) * B.repr (c i) k = 0 := by
      have h2 : B.repr (∑ i, c i * m i) k = 0 := by rw [hm]; simp
      rw [map_sum, Finsupp.finsetSum_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : c i * m i = m i • c i := by rw [zsmul_eq_mul, mul_comm]
      rw [e, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
    have h3 : ((∑ i, z i * m i : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← mul_zero (N : ℚ), ← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hz' i]; ring
    exact_mod_cast h3

/-- A pair of nonzero norm whose `logQ` is regular everywhere and not zero gives a solution of the
Pell equation. -/
theorem exists_pell_of_reg [IsAlgClosed K] [CharZero K] {D a b : K[X]} (hsq : Squarefree D)
    (hn : nrm D a b ≠ 0) (h0 : logQ D a b ≠ 0) (hreg : ∀ t, Reg t (logQ D a b)) :
    ∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1 := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hn (by simp [nrm, hc.1, hc.2])
  obtain ⟨c, a₁, b₁, hc, rfl, rfl, hcop⟩ := exists_coprime_pair a b hab
  rw [logQ_scale hc] at h0 hreg
  rw [nrm_scale] at hn
  have hn₁ := right_ne_zero_of_mul hn
  have hsep : D.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have ha0 : a₁ ≠ 0 := by rintro rfl; exact h0 (by simp [logQ, wrn])
  have hb0 : b₁ ≠ 0 := by rintro rfl; exact h0 (by simp [logQ, wrn])
  have hroot : ∀ t, (nrm D a₁ b₁).eval t = 0 →
      a₁.eval t = 0 ∧ (derivative (nrm D a₁ b₁)).eval t ≠ 0 := by
    intro t ht
    have he : a₁.eval t ^ 2 = D.eval t * b₁.eval t ^ 2 := by
      simpa [nrm, sub_eq_zero] using ht
    by_cases hD : D.eval t = 0
    · rw [hD, zero_mul] at he
      have ha := (pow_eq_zero_iff two_ne_zero).1 he
      have hb := (eval_ne_zero_of_coprime hcop t).resolve_left (by simpa using ha)
      have hD' := (eval_ne_zero_of_coprime hsep t).resolve_left (by simpa using hD)
      refine ⟨ha, ?_⟩
      have : (derivative (nrm D a₁ b₁)).eval t = -((derivative D).eval t * b₁.eval t ^ 2) := by
        simp only [nrm, derivative_sub, derivative_mul, pow_two, eval_sub, eval_add, eval_mul,
          ha, hD]
        ring
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero hD' (pow_ne_zero 2 hb))
    · exfalso
      have hb : b₁.eval t ≠ 0 := by
        intro h1
        rw [h1, zero_pow two_ne_zero, mul_zero] at he
        rcases eval_ne_zero_of_coprime hcop t with h | h
        · exact h ((pow_eq_zero_iff two_ne_zero).1 he)
        · exact h h1
      obtain ⟨n₂, hn₂, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hn₁ t
      have hk : 0 < rootMultiplicity t (nrm D a₁ b₁) := (rootMultiplicity_pos hn₁).2 ht
      obtain ⟨l, hl⟩ : ∃ l, rootMultiplicity t (nrm D a₁ b₁) = l + 1 :=
        ⟨rootMultiplicity t (nrm D a₁ b₁) - 1, by omega⟩
      rw [hl] at hn₂
      have hn₂t : n₂.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
      have hder : derivative (nrm D a₁ b₁) =
          (X - C t) ^ l * (C ((l : K) + 1) * n₂ + (X - C t) * derivative n₂) := by
        rw [hn₂, derivative_mul, derivative_pow]
        simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
      have hR : Reg t (ι (2 * D * derivative b₁ + b₁ * derivative D) -
          ι a₁ * logQ D a₁ b₁) := (reg_poly t _).sub ((reg_poly t _).mul (hreg t))
      have hG : ι (D * b₁ * (C ((l : K) + 1) * n₂ + (X - C t) * derivative n₂)) =
          (ι (2 * D * derivative b₁ + b₁ * derivative D) - ι a₁ * logQ D a₁ b₁) *
            ι ((X - C t) * n₂) := by
        have hy := iota_ne_zero (pow_ne_zero l (X_sub_C_ne_zero t))
        have hW : ι (wrn D a₁ b₁) = logQ D a₁ b₁ * ι (nrm D a₁ b₁) := by
          rw [logQ, div_mul_cancel₀ _ (iota_ne_zero hn₁)]
        have hid := congrArg (fun p => ι p) (wrn_identity D a₁ b₁)
        simp only [map_add, map_mul, map_neg] at hid
        rw [hW] at hid
        apply mul_left_cancel₀ hy
        have e1 := congrArg (fun p => ι p) hder
        have e2 := congrArg (fun p => ι p) hn₂
        simp only [map_mul, map_add, pow_succ] at e1 e2 hid ⊢
        linear_combination -(ι D * ι b₁) * e1 + hid +
          (ι 2 * ι D * ι (derivative b₁) + ι b₁ * ι (derivative D) - ι a₁ * logQ D a₁ b₁) * e2
      have h4 := hR.eval_eq_zero hG (by simp)
      simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, zero_mul,
        add_zero] at h4
      have hl1 : (l : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      exact mul_ne_zero (mul_ne_zero hD hb) (mul_ne_zero hl1 hn₂t) h4
  have hdvd : nrm D a₁ b₁ ∣ a₁ := by
    apply (IsAlgClosed.splits (nrm D a₁ b₁)).dvd_of_roots_le_roots hn₁
    classical
    rw [Multiset.le_iff_subset]
    · intro t ht
      rw [mem_roots hn₁] at ht
      rw [mem_roots ha0]
      exact (hroot t ht).1
    · rw [Multiset.nodup_iff_count_le_one]
      intro t
      rw [count_roots]
      by_contra hc
      have := (one_lt_rootMultiplicity_iff_isRoot hn₁).1 (not_le.1 hc)
      exact (hroot t this.1).2 this.2
  obtain ⟨a₂, ha₂⟩ := hdvd
  refine ⟨2 * a₁ * a₂ - 1, 2 * a₂ * b₁, ?_, ?_⟩
  · have ha₂0 : a₂ ≠ 0 := fun h => ha0 (by rw [ha₂, h, mul_zero])
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha₂0) hb0
  · have e : nrm D a₁ b₁ = a₁ ^ 2 - D * b₁ ^ 2 := rfl
    rw [e] at ha₂
    linear_combination (-4 * a₂) * ha₂

/-- If `h / √D`, `deg h ≤ g`, `h ≠ 0`, has the form of Liouville's theorem, the Pell equation is
solvable. -/
theorem exists_pell_of_liouvilleForm [IsAlgClosed K] [CharZero K] {g : ℕ} {D h : K[X]}
    {s : LaurentSeries K} (hsq : Squarefree D) (hdeg : D.natDegree = 2 * g + 2)
    (hs : s ^ 2 = toInf K D) (hh0 : h ≠ 0) (hhd : h.natDegree ≤ g)
    (hL : HasLiouvilleForm s (toInf K h / s)) :
    ∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1 := by
  have hD0 : D ≠ 0 := fun h => by simp [h] at hdeg
  have hr : NoRel s :=
    noRel_of_not_isSquare hs (not_isSquare_of_squarefree hsq (by omega))
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hs; exact toInf_ne_zero hD0 hs.symm
  have hsep : D.Separable := PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨r, c, u, v, ⟨a₀', b₀', e₀', he₀', hv'⟩, hu, hω⟩ := hL
  -- normalise the representation of `v`
  obtain ⟨d, b₀, e₀, hd, hb₀, he₀, hcop⟩ := exists_coprime_pair b₀' e₀' (Or.inr he₀')
  have he₀0 : e₀ ≠ 0 := fun h => he₀' (by rw [he₀, h, mul_zero])
  choose a b e he hue using fun i => (hu i).1
  have hn : ∀ i, nrm D (a i) (b i) ≠ 0 := fun i =>
    nrm_ne_zero_of_curve hs hr (hu i).2 (he i) (hue i)
  have hex : exactQ D b₀' e₀' = exactQ D b₀ e₀ := by
    have e1 := iota_ne_zero hd
    have e2 := iota_ne_zero he₀0
    rw [exactQ, exactQ, hb₀, he₀]
    simp only [derivative_mul, map_add, map_sub, map_mul, map_pow]
    field_simp
    ring
  -- the equation `2 h = (2 D q' + q D') + ∑ cᵢ Lᵢ` in `K(x)`
  have hE : ι (2 * h) = exactQ D b₀ e₀ + ∑ i, ι (C (c i)) * logQ D (a i) (b i) := by
    obtain ⟨x, hx⟩ := ddx_of_curve hs he₀' hv'
    choose y hy using fun i => logDeriv_of_curve hs hr (hu i).2 (he i) (hue i)
    rw [hex] at hx
    have h1 : toInf K (2 * h) * s = 2 * toInf K D * (toInf K h / s) := by
      rw [map_mul, map_ofNat, ← hs]; field_simp
    have hC : ∀ i, (HahnSeries.C (c i) : LaurentSeries K) = ratToInf K (ι (C (c i))) := by
      intro i; rw [ratToInf_poly]; simp [toInf]
    rw [hω, mul_add, hx, Finset.mul_sum] at h1
    have h2 : ∀ i, 2 * toInf K D * (HahnSeries.C (c i) * (ddx (u i) / u i)) =
        ratToInf K (ι (C (c i)) * y i) + ratToInf K (ι (C (c i)) * logQ D (a i) (b i)) * s := by
      intro i
      rw [map_mul, map_mul, ← hC]
      linear_combination (HahnSeries.C (c i) : LaurentSeries K) * hy i
    simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum] at h1
    have h3 := noRel_ratFunc hr (x := x + ∑ i, ι (C (c i)) * y i)
      (y := exactQ D b₀ e₀ + ∑ i, ι (C (c i)) * logQ D (a i) (b i) - ι (2 * h)) (by
        rw [map_sub, map_add, map_add, ratToInf_poly]
        linear_combination -h1)
    exact (sub_eq_zero.1 h3).symm
  -- residues at the points with `D(t) ≠ 0`
  have hres : ∀ t, D.eval t ≠ 0 → ∃ (ρ : K) (m : Fin r → ℤ), ρ ≠ 0 ∧
      ∀ i, Reg t (logQ D (a i) (b i) - ι (C (ρ * m i)) / ι (X - C t)) := by
    intro t ht
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (D.eval t) two_pos
    choose m hm using fun i => residue_logQ ht hρ (hn i)
    refine ⟨ρ, m, ?_, hm⟩
    rintro rfl
    exact ht (by rw [← hρ]; simp)
  -- `e₀` has no roots
  have he₀c : ∀ t, e₀.eval t ≠ 0 := by
    intro t
    by_cases ht : D.eval t = 0
    · have hD' := (eval_ne_zero_of_coprime hsep t).resolve_left (by simpa using ht)
      apply exactQ_no_pole_of_root ht hD' he₀0 hcop
      rw [← sub_eq_iff_eq_add.2 hE]
      exact (reg_poly t _).sub (reg_sum _ _ fun i _ =>
        (reg_poly t _).mul (reg_logQ_of_root ht hD' (hn i)))
    · obtain ⟨ρ, m, -, hm⟩ := hres t ht
      apply exactQ_no_pole ht he₀0 hcop
      rw [← sub_eq_iff_eq_add.2 hE, sub_mul, Finset.sum_mul]
      refine ((reg_poly t _).mul (reg_poly t _)).sub (reg_sum _ _ fun i _ => ?_)
      have e1 := iota_ne_zero (X_sub_C_ne_zero t)
      have : ι (C (c i)) * logQ D (a i) (b i) * ι (X - C t) =
          ι (C (c i)) * ((logQ D (a i) (b i) - ι (C (ρ * m i)) / ι (X - C t)) * ι (X - C t) +
            ι (C (ρ * m i))) := by
        field_simp; ring
      rw [this]
      exact (reg_poly t _).mul (((hm i).mul (reg_poly t _)).add (reg_poly t _))
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : K, ε ≠ 0 ∧ e₀ = C ε := by
    have hd0 : e₀.degree = 0 := by
      by_contra hc
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root e₀ hc
      exact he₀c t ht
    refine ⟨e₀.coeff 0, ?_, eq_C_of_degree_eq_zero hd0⟩
    intro h1
    rw [eq_C_of_degree_eq_zero hd0, h1, C_0] at he₀0
    exact he₀0 rfl
  -- hence the logarithmic part is a nonzero polynomial
  obtain ⟨R, hR0, hR⟩ : ∃ R : K[X], R ≠ 0 ∧
      ∑ i, ι (C (c i)) * logQ D (a i) (b i) = ι R := by
    set q := C ε⁻¹ * b₀ with hq
    have hεq : exactQ D b₀ e₀ = ι (2 * D * derivative q + q * derivative D) := by
      have h1 : C ε * C ε⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hε, C_1]
      rw [exactQ, hεe, div_eq_iff (iota_ne_zero (pow_ne_zero 2 (C_ne_zero.2 hε))), ← map_mul, hq]
      congr 1
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, mul_zero, sub_zero]
      linear_combination -(2 * D * derivative b₀ + b₀ * derivative D) * C ε * h1
    refine ⟨2 * h - (2 * D * derivative q + q * derivative D), ?_, ?_⟩
    · intro h1
      by_cases hq0 : q = 0
      · rw [hq0] at h1
        simp only [derivative_zero, mul_zero, zero_mul, add_zero, sub_zero] at h1
        exact mul_ne_zero two_ne_zero hh0 h1
      · have h2 := congrArg (fun p => coeff p (q.natDegree + (2 * g + 1))) h1
        simp only [coeff_sub, coeff_add, coeff_zero] at h2
        have c1 : (2 * h).coeff (q.natDegree + (2 * g + 1)) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have : (2 * h).natDegree ≤ h.natDegree := by
            rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm]; exact natDegree_C_mul_le _ _
          omega
        have c2 : (q * derivative D).coeff (q.natDegree + (2 * g + 1)) =
            q.leadingCoeff * (D.leadingCoeff * (2 * g + 2)) := by
          rw [coeff_mul_add_eq_of_natDegree_le le_rfl (by
            have := natDegree_derivative_le D; omega), coeff_derivative]
          rw [show 2 * g + 1 + 1 = D.natDegree by omega]
          simp only [leadingCoeff]; push_cast; ring
        have c3 : (2 * D * derivative q).coeff (q.natDegree + (2 * g + 1)) =
            2 * (D.leadingCoeff * (q.leadingCoeff * q.natDegree)) := by
          rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, mul_assoc, coeff_C_mul]
          congr 1
          rcases Nat.eq_zero_or_pos q.natDegree with h3 | h3
          · rw [eq_C_of_natDegree_eq_zero h3]; simp
          · obtain ⟨l, hl⟩ : ∃ l, q.natDegree = l + 1 := ⟨q.natDegree - 1, by omega⟩
            rw [show q.natDegree + (2 * g + 1) = D.natDegree + l by omega,
              coeff_mul_add_eq_of_natDegree_le le_rfl (by
                have := natDegree_derivative_le q; omega), coeff_derivative, ← hl]
            simp only [leadingCoeff]
            rw [hl]; push_cast; ring
        rw [c1, c2, c3] at h2
        have h3 : D.leadingCoeff * q.leadingCoeff * (2 * (q.natDegree + g + 1) : ℕ) = 0 := by
          push_cast; linear_combination -h2
        refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hD0)
          (leadingCoeff_ne_zero.2 hq0)) (Nat.cast_ne_zero.2 (by omega)) h3
    · rw [map_sub, ← hεq, hE]; ring
  -- replace the constants by integers
  obtain ⟨z, hz0, hz⟩ := exists_int_combination c (fun i => logQ D (a i) (b i))
    (by rw [hR]; exact iota_ne_zero hR0)
  have hmem : ∑ i, z i • logQ D (a i) (b i) ∈ logGroup D :=
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _
      (show logQ D (a i) (b i) ∈ logGroup D from ⟨a i, b i, hn i, rfl⟩) _
  obtain ⟨α, β, hαβ, hL⟩ : ∃ α β, nrm D α β ≠ 0 ∧
      logQ D α β = ∑ i, z i • logQ D (a i) (b i) := hmem
  refine exists_pell_of_reg hsq hαβ (by rw [hL]; exact hz0) fun t => ?_
  rw [hL]
  by_cases ht : D.eval t = 0
  · have hD' := (eval_ne_zero_of_coprime hsep t).resolve_left (by simpa using ht)
    refine reg_sum _ _ fun i _ => ?_
    rw [zsmul_eq_mul, show ((z i : ℤ) : RatFunc K) = ι (C ((z i : ℤ) : K)) by simp]
    exact (reg_poly t _).mul (reg_logQ_of_root ht hD' (hn i))
  · obtain ⟨ρ, m, hρ, hm⟩ := hres t ht
    have e1 := iota_ne_zero (X_sub_C_ne_zero t)
    -- the residues of the `cᵢ`-combination add up to zero
    have hsum : ∑ i, c i * (m i : K) = 0 := by
      have h1 : Reg t (∑ i, ι (C (c i)) * (logQ D (a i) (b i) - ι (C (ρ * m i)) / ι (X - C t))) :=
        reg_sum _ _ fun i _ => (reg_poly t _).mul (hm i)
      have h2 : ∑ i, ι (C (c i)) * (logQ D (a i) (b i) - ι (C (ρ * m i)) / ι (X - C t)) =
          ι R - ι (C (ρ * ∑ i, c i * (m i : K))) / ι (X - C t) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hR]
        congr 1
        rw [Finset.mul_sum, map_sum, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_div_assoc, ← map_mul, ← C_mul]
        congr 3; ring
      rw [h2] at h1
      have h3 := (reg_poly t R).sub h1
      rw [sub_sub_cancel] at h3
      have h4 := h3.eval_eq_zero (G := C (ρ * ∑ i, c i * (m i : K))) (H := X - C t)
        (div_mul_cancel₀ _ e1).symm (by simp)
      rw [eval_C] at h4
      exact (mul_eq_zero.1 h4).resolve_left hρ
    have hzm := hz m hsum
    have h5 : ∑ i, z i • logQ D (a i) (b i) =
        ∑ i, ι (C ((z i : ℤ) : K)) * (logQ D (a i) (b i) - ι (C (ρ * m i)) / ι (X - C t)) := by
      have h6 : ∑ i, ι (C ((z i : ℤ) : K)) * (ι (C (ρ * m i)) / ι (X - C t)) = 0 := by
        have : ∀ i, ι (C ((z i : ℤ) : K)) * (ι (C (ρ * m i)) / ι (X - C t)) =
            ι (C (ρ * ((z i * m i : ℤ) : K))) / ι (X - C t) := by
          intro i
          rw [← mul_div_assoc, ← map_mul, ← C_mul]
          congr 3; push_cast; ring
        simp only [this]
        rw [← Finset.sum_div, ← map_sum, ← map_sum, ← Finset.mul_sum, ← Int.cast_sum, hzm]
        simp
      simp only [mul_sub, Finset.sum_sub_distrib, h6, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul, show ((z i : ℤ) : RatFunc K) = ι (C ((z i : ℤ) : K)) by simp]
    rw [h5]
    exact reg_sum _ _ fun i _ => (reg_poly t _).mul (hm i)

/-- **Abel's theorem on elementary integrals (1826).** Let `K` be algebraically closed of
characteristic zero and `D` squarefree of degree `2g + 2`, with a square root `s` in `K((1/X))`.
The Pell equation `A² - D B² = 1` has a solution with `B ≠ 0` if and only if there is a polynomial
`h` of degree exactly `g` such that `h / √D` is `dv/dx + ∑ cᵢ (duᵢ/dx)/uᵢ` with constants `cᵢ` and
`v, uᵢ` in the function field `K(x)(√D)`; by Liouville's theorem, such that `∫ h dx / √D` is
elementary. -/
theorem abel_elementary [IsAlgClosed K] [CharZero K] {g : ℕ} {D : K[X]} {s : LaurentSeries K}
    (hsq : Squarefree D) (hdeg : D.natDegree = 2 * g + 2) (hs : s ^ 2 = toInf K D) :
    (∃ A B : K[X], B ≠ 0 ∧ A ^ 2 - D * B ^ 2 = 1) ↔
      ∃ h : K[X], h ≠ 0 ∧ h.natDegree = g ∧ HasLiouvilleForm s (toInf K h / s) := by
  constructor
  · rintro ⟨A, B, hB, hAB⟩
    obtain ⟨H, -, hH0, hHd, hder⟩ := pell_logDeriv hdeg hs hB hAB
    refine ⟨H, hH0, hHd, 1, fun _ => 1, fun _ => toInf K A + toInf K B * s, 0,
      ⟨0, 0, 1, one_ne_zero, by simp⟩, fun _ => ⟨⟨A, B, 1, one_ne_zero, by simp⟩, ?_⟩, ?_⟩
    · intro h0
      have hr : NoRel s :=
        noRel_of_not_isSquare hs (not_isSquare_of_squarefree hsq (by omega))
      exact hB (hr A B h0).2
    · have hne : toInf K A + toInf K B * s ≠ 0 := by
        intro h0
        have hr : NoRel s :=
          noRel_of_not_isSquare hs (not_isSquare_of_squarefree hsq (by omega))
        exact hB (hr A B h0).2
      rw [ddx_zero, zero_add, Fin.sum_univ_one, hder, map_one, one_mul, mul_div_assoc,
        div_self hne, mul_one]
  · rintro ⟨h, hh0, hhd, hL⟩
    exact exists_pell_of_liouvilleForm hsq hdeg hs hh0 hhd.le hL

end EffectiveUniformMM
