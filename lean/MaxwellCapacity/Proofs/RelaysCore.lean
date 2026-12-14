/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace MaxwellCapacity

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Theorem 5.1: Self-Operator Remainder Derivatives and Radial Schur Integrals -/

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  simp

theorem thm_5_1_self_operator_bound_integrals_proved {k D : ℝ} (hk : 0 < k) (hD : 0 < D) :
    let f : ℝ → ℂ := fun r =>
      (Complex.I * (k : ℂ) / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    let f₁ : ℝ → ℂ := fun r =>
      (-(k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    let f₂ : ℝ → ℂ := fun r =>
      (-Complex.I * (k : ℂ) ^ 3 / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    (∀ r : ℝ, HasDerivAt f (f₁ r) r ∧ ‖f₁ r‖ ≤ k ^ 2 / (8 * Real.pi)) ∧
    (∀ r : ℝ, HasDerivAt f₁ (f₂ r) r ∧ ‖f₂ r‖ ≤ k ^ 3 / (12 * Real.pi)) ∧
    (k⁻¹ ^ 2 + (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r))) +
      k⁻¹ ^ 2 * (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (k ^ 3 / (12 * Real.pi) + k ^ 2 / (8 * Real.pi * r))) =
      selfOpBound k D) ∧
    (selfOpBound 1 2 = 44 / 9) := by
  intro f f₁ f₂
  -- Helper: parametric derivative of ∫ t in 0..1, t^m * exp(I * k * r * t)
  have hparam : ∀ (m : ℕ) (r : ℝ),
      HasDerivAt
        (fun x : ℝ => ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ)))
        (∫ t in (0 : ℝ)..1, Complex.I * (k : ℂ) * ((t : ℂ) ^ (m + 1) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))))
        r := by
    intro m r
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (x : ℝ) (t : ℝ) => (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ)))
      (F' := fun (x : ℝ) (t : ℝ) => Complex.I * (k : ℂ) * ((t : ℂ) ^ (m + 1) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ))))
      (bound := fun _ : ℝ => k)
      (s := Set.univ)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := r)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun x =>
        (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ))).aestronglyMeasurable)
      ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ => Complex.I * (k : ℂ) * ((t : ℂ) ^ (m + 1) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht x _ => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have ht0 : 0 ≤ t := le_of_lt ht.1
        have ht1 : t ≤ 1 := ht.2
        have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ))‖ = 1 := by
          have : Complex.I * (k : ℂ) * (x : ℂ) * (t : ℂ) = Complex.I * ((k * x * t : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, norm_exp_I_mul_real]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hk), hexp, mul_one, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0]
        have hpow : t ^ (m + 1) ≤ 1 := pow_le_one₀ ht0 ht1
        nlinarith)
      ((continuous_const : Continuous fun _ : ℝ => k).intervalIntegrable 0 1 (μ := volume))
      (Filter.Eventually.of_forall fun t _ x _ => by
        have hx : HasDerivAt (fun y : ℝ => Complex.I * (k : ℂ) * (y : ℂ) * (t : ℂ))
            (Complex.I * (k : ℂ) * (t : ℂ)) x := by
          have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
          convert (h1.const_mul (Complex.I * (k : ℂ))).mul_const (t : ℂ) using 1
          ring
        convert hx.cexp.const_mul ((t : ℂ) ^ m) using 1
        rw [pow_succ]; ring)
    exact h.2
  -- Norm bound helper for ∫ t in 0..1, t^m * exp(...)
  have hnorm_int : ∀ (m : ℕ) (r : ℝ),
      ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖ ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
    intro m r
    calc
      ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖
          ≤ ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ m * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ t in (0 : ℝ)..1, t ^ m := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖ = 1 := by
              have : Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ) = Complex.I * ((k * r * t : ℝ) : ℂ) := by
                push_cast; ring
              rw [this, norm_exp_I_mul_real]
            rw [norm_mul, hexp, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by
            rw [integral_pow]
            norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: HasDerivAt f (f₁ r) r ∧ ‖f₁ r‖ ≤ k^2 / (8π)
    intro r
    constructor
    · have h0 := hparam 0 r
      simp only [pow_zero, one_mul, zero_add, pow_one] at h0
      have hmul := h0.const_mul (Complex.I * (k : ℂ) / (4 * (Real.pi : ℂ)))
      have hpull :
          (Complex.I * (k : ℂ) / (4 * (Real.pi : ℂ))) *
            (∫ t in (0 : ℝ)..1, Complex.I * (k : ℂ) * ((t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ)))) =
          f₁ r := by
        rw [intervalIntegral.integral_const_mul]
        dsimp [f₁]
        rw [← mul_assoc]
        congr 1
        have hcoeff : Complex.I * (k : ℂ) / (4 * (Real.pi : ℂ)) * (Complex.I * (k : ℂ)) =
            -(k : ℂ) ^ 2 / (4 * (Real.pi : ℂ)) := by
          have hpi : (4 * (Real.pi : ℂ)) ≠ 0 := by
            exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
          field_simp [hpi]
          ring_nf
          rw [Complex.I_sq]
          ring
        exact hcoeff
      rwa [hpull] at hmul
    · dsimp [f₁]
      rw [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hk), norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have h1 := hnorm_int 1 r
      simp only [pow_one, Nat.cast_add, Nat.cast_one] at h1
      calc
        k ^ 2 / (4 * Real.pi) *
            ‖∫ t in (0 : ℝ)..1, (t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖
            ≤ k ^ 2 / (4 * Real.pi) * (1 / (1 + 1)) := by gcongr
        _ = k ^ 2 / (8 * Real.pi) := by ring
  · -- Part 2: HasDerivAt f₁ (f₂ r) r ∧ ‖f₂ r‖ ≤ k^3 / (12π)
    intro r
    constructor
    · have h1 := hparam 1 r
      simp only [pow_one] at h1
      have hmul := h1.const_mul (-(k : ℂ) ^ 2 / (4 * (Real.pi : ℂ)))
      have hpull :
          (-(k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) *
            (∫ t in (0 : ℝ)..1, Complex.I * (k : ℂ) * ((t : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ)))) =
          f₂ r := by
        rw [intervalIntegral.integral_const_mul]
        dsimp [f₂]
        ring
      rwa [hpull] at hmul
    · dsimp [f₂]
      rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hk), norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have h2 := hnorm_int 2 r
      norm_num at h2
      calc
        k ^ 3 / (4 * Real.pi) *
            ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))‖
            ≤ k ^ 3 / (4 * Real.pi) * (1 / 3) := by gcongr
        _ = k ^ 3 / (12 * Real.pi) := by ring
  · -- Part 3: radial integrals sum to selfOpBound k D
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hint1 : (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r))) = D ^ 2 / 2 := by
      have hcongr : (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r))) =
          ∫ r in (0 : ℝ)..D, r := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
        rw [Set.uIoc_of_le (le_of_lt hD)] at hr
        have hr_ne : r ≠ 0 := ne_of_gt hr.1
        field_simp [hpi_ne, hr_ne]
      rw [hcongr, integral_id]
      ring
    have hint2 : (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (k ^ 3 / (12 * Real.pi) + k ^ 2 / (8 * Real.pi * r))) =
        k ^ 3 / 9 * D ^ 3 + k ^ 2 / 4 * D ^ 2 := by
      have hcongr : (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (k ^ 3 / (12 * Real.pi) + k ^ 2 / (8 * Real.pi * r))) =
          ∫ r in (0 : ℝ)..D, (k ^ 3 / 3 * r ^ 2 + k ^ 2 / 2 * r) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
        rw [Set.uIoc_of_le (le_of_lt hD)] at hr
        have hr_ne : r ≠ 0 := ne_of_gt hr.1
        field_simp [hpi_ne, hr_ne]
        ring
      rw [hcongr, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun r : ℝ => k ^ 3 / 3 * r ^ 2).intervalIntegrable 0 D)
        ((by fun_prop : Continuous fun r : ℝ => k ^ 2 / 2 * r).intervalIntegrable 0 D),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id]
      ring
    rw [hint1, hint2]
    dsimp [selfOpBound]
    field_simp [ne_of_gt hk]
    ring
  · -- Part 4: selfOpBound 1 2 = 44 / 9
    norm_num [selfOpBound]

/-! ### Auxiliary Hilbert-Space Conjugation & Coercive Invertibility Lemmas -/

private lemma conj_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Conjugation H) (x : H) : ‖K.toFun x‖ = ‖x‖ := by
  have hsq : ‖K.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := K.inner_conj x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (((‖K.toFun x‖ ^ 2 : ℝ) : ℂ)) = (((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      simpa using h1
    exact_mod_cast h2
  nlinarith [norm_nonneg (K.toFun x), norm_nonneg x]

private lemma transposeOp_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) :
    transposeOp K (1 : H →L[ℂ] H) = 1 := by
  ext x
  change K.toFun ((ContinuousLinearMap.id ℂ H).adjoint (K.toFun x)) = x
  rw [ContinuousLinearMap.adjoint_id]
  exact K.involutive x

private lemma transposeOp_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A + B) = transposeOp K A + transposeOp K B := by
  ext x
  simp [transposeOp, map_add]

private lemma transposeOp_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (c : ℂ) (A : H →L[ℂ] H) :
    transposeOp K (c • A) = c • transposeOp K A := by
  ext x
  change K.toFun ((c • A).adjoint (K.toFun x)) = c • K.toFun (A.adjoint (K.toFun x))
  rw [map_smulₛₗ, smul_apply, map_smulₛₗ]
  simp

private lemma transposeOp_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A * B) = transposeOp K B * transposeOp K A := by
  ext x
  change K.toFun ((A * B).adjoint (K.toFun x)) =
    K.toFun (B.adjoint (K.toFun (K.toFun (A.adjoint (K.toFun x)))))
  rw [K.involutive]
  have hadj : (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp A B
  rw [hadj]
  rfl

/-- Unconditional Lax–Milgram invertibility on any complex Hilbert space via Neumann series
on `1 - t • A`: if `Re ⟨v, A v⟩ ≥ c ‖v‖²` (`c > 0`), then `A` is a unit with `‖A⁻¹‖ ≤ 1 / c`. -/
private lemma unit_of_re_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : H, c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re) :
    ∃ u : (H →L[ℂ] H)ˣ, (u : H →L[ℂ] H) = A ∧ ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / c := by
  by_cases hH : Nontrivial H
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    have hc_le_norm : c ≤ ‖A‖ := by
      have h1 : c * ‖v₀‖ ^ 2 ≤ ‖A‖ * ‖v₀‖ ^ 2 := by
        calc
          c * ‖v₀‖ ^ 2 ≤ (⟪v₀, A v₀⟫_ℂ).re := hcoerc v₀
          _ ≤ ‖⟪v₀, A v₀⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖v₀‖ * ‖A v₀‖ := norm_inner_le_norm v₀ (A v₀)
          _ ≤ ‖v₀‖ * (‖A‖ * ‖v₀‖) := by gcongr; exact A.le_opNorm v₀
          _ = ‖A‖ * ‖v₀‖ ^ 2 := by ring
      have hsq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos hv₀_pos
      nlinarith
    let M : ℝ := ‖A‖ + 1
    have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg A]
    have hc_lt_M : c < M := by dsimp [M]; linarith
    let t : ℝ := c / M ^ 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hq_nonneg : 0 ≤ 1 - c ^ 2 / M ^ 2 := by
      have : c ^ 2 / M ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hq_lt_one : 1 - c ^ 2 / M ^ 2 < 1 := by
      have : 0 < c ^ 2 / M ^ 2 := by positivity
      linarith
    let B : H →L[ℂ] H := 1 - ((t : ℂ) • A)
    have hB_norm : ‖B‖ ≤ Real.sqrt (1 - c ^ 2 / M ^ 2) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro v
      have hsq : ‖B v‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖v‖ ^ 2 := by
        have hBv : B v = v - (t : ℂ) • A v := by simp [B]
        rw [hBv, norm_sub_sq (𝕜 := ℂ)]
        have hinner : RCLike.re ⟪v, (t : ℂ) • A v⟫_ℂ = t * (⟪v, A v⟫_ℂ).re := by
          rw [inner_smul_right]
          simp
        have hnorm_tA : ‖(t : ℂ) • A v‖ ≤ t * M * ‖v‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
          calc
            t * ‖A v‖ ≤ t * (‖A‖ * ‖v‖) := by gcongr; exact A.le_opNorm v
            _ ≤ t * (M * ‖v‖) := by gcongr; dsimp [M]; linarith
            _ = t * M * ‖v‖ := by ring
        have hsq_tA : ‖(t : ℂ) • A v‖ ^ 2 ≤ (t * M) ^ 2 * ‖v‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hnorm_tA 2
          linarith [show (t * M * ‖v‖) ^ 2 = (t * M) ^ 2 * ‖v‖ ^ 2 by ring]
        rw [hinner]
        have hco : c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := hcoerc v
        have hcoeff : 1 - 2 * t * c + (t * M) ^ 2 = 1 - c ^ 2 / M ^ 2 := by
          dsimp [t]; field_simp [ne_of_gt hM]; ring
        have hstep1 : ‖v‖ ^ 2 - 2 * (t * (⟪v, A v⟫_ℂ).re) + ‖(t : ℂ) • A v‖ ^ 2 ≤
            (1 - 2 * t * c + (t * M) ^ 2) * ‖v‖ ^ 2 := by
          have h2 : 2 * t * (c * ‖v‖ ^ 2) ≤ 2 * (t * (⟪v, A v⟫_ℂ).re) := by nlinarith
          linarith
        rwa [hcoeff] at hstep1
      rw [← Real.sqrt_sq (norm_nonneg (B v)), ← Real.sqrt_sq (norm_nonneg v),
        ← Real.sqrt_mul hq_nonneg]
      exact Real.sqrt_le_sqrt hsq
    have hB_lt_one : ‖B‖ < 1 := lt_of_le_of_lt hB_norm (by
      rw [Real.sqrt_lt' (by norm_num)]; linarith)
    let u₁ : (H →L[ℂ] H)ˣ := Units.oneSub B hB_lt_one
    have hu₁_val : (u₁ : H →L[ℂ] H) = (t : ℂ) • A := by
      dsimp [u₁, B]
      rw [Units.val_oneSub]
      abel
    let u : (H →L[ℂ] H)ˣ :=
      { val := A
        inv := (t : ℂ) • ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
        val_inv := by
          have hmul : ((t : ℂ) • A) * ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
            rw [← hu₁_val]; exact u₁.mul_inv
          rw [mul_smul_comm, ← smul_mul_assoc, hmul]
        inv_val := by
          have hmul : ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * ((t : ℂ) • A) = 1 := by
            rw [← hu₁_val]; exact u₁.inv_mul
          rw [smul_mul_assoc, ← mul_smul_comm, hmul] }
    refine ⟨u, rfl, ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    let v : H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w
    have hAv : A v = w := by
      have h := congrArg (fun f : H →L[ℂ] H => f w) u.val_inv
      simpa [u, v] using h
    have h1 : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
      calc
        c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := hcoerc v
        _ = (⟪v, w⟫_ℂ).re := by rw [hAv]
        _ ≤ ‖⟪v, w⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    by_cases hv0 : ‖v‖ = 0
    · rw [show ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w‖ = ‖v‖ from rfl, hv0]; positivity
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have h2 : c * ‖v‖ ≤ ‖w‖ := by nlinarith
      rw [show ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w‖ = ‖v‖ from rfl, one_div,
        inv_mul_eq_div, le_div_iff₀ hc]
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hH
    let u : (H →L[ℂ] H)ˣ :=
      { val := A
        inv := A
        val_inv := Subsingleton.elim _ _
        inv_val := Subsingleton.elim _ _ }
    refine ⟨u, rfl, ?_⟩
    have h0 : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity

/-! ### Theorem 5.2: Explicit Strictly Passive Reciprocal `T`-Operator Ball -/

theorem thm_5_2_passive_reciprocal_ball_proved
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) {S : H →L[ℂ] H} {B : ℝ}
    (hS_recip : IsReciprocal K S) (hS_poynting : ∀ v : H, 0 ≤ imQuad S v)
    (hB : 0 < B) (hS_norm : ‖S‖ ≤ B) :
    let α : ℝ := 1 / (10 * B)
    (∀ E : H →L[ℂ] H, IsReciprocal K E → ‖E‖ ≤ α / 2 →
      let T : H →L[ℂ] H := ((Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H) + E
      IsReciprocal K T ∧
      ‖T‖ ≤ (3 / 2 : ℝ) * α ∧
      IsUnit T ∧
      IsUnit (1 + T * S) ∧
      ∃ χ : H →L[ℂ] H,
        IsReciprocal K χ ∧
        (1 + T * S) * χ = T ∧
        (∀ E_inc J : H, J = χ (E_inc + S J) ↔ J = T E_inc) ∧
        (∀ v : H, ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤ imQuad χ v)) ∧
    ((425 : ℝ) / 100000 < (11 / 40 : ℝ) * (1 / (10 * selfOpBound 1 2)) / (23 / 20 : ℝ) ^ 2) := by
  intro α
  let _ := hS_poynting
  have hα : 0 < α := by dsimp [α]; positivity
  have hαB : α * B = 1 / 10 := by dsimp [α]; field_simp [ne_of_gt hB]
  constructor
  · intro E hE_recip hE_norm T
    have hT_recip : IsReciprocal K T := by
      dsimp [IsReciprocal, T]
      rw [transposeOp_add, transposeOp_smul]
      change (Complex.I * (α : ℂ)) • transposeOp K (1 : H →L[ℂ] H) + transposeOp K E =
        (Complex.I * (α : ℂ)) • (1 : H →L[ℂ] H) + E
      rw [transposeOp_one, hE_recip]
    have hT_norm : ‖T‖ ≤ (3 / 2 : ℝ) * α := by
      dsimp [T]
      have h1 : ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H‖ ≤ α := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hα)]
        calc
          α * ‖ContinuousLinearMap.id ℂ H‖ ≤ α * 1 := by
            gcongr; exact ContinuousLinearMap.norm_id_le
          _ = α := mul_one α
      calc
        ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H + E‖
            ≤ ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H‖ + ‖E‖ := norm_add_le _ _
        _ ≤ α + α / 2 := add_le_add h1 hE_norm
        _ = (3 / 2 : ℝ) * α := by ring
    have hT_im : ∀ v : H, (α / 2) * ‖v‖ ^ 2 ≤ imQuad T v := by
      intro v
      dsimp [imQuad, T]
      rw [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, Complex.add_im]
      have h1 : (Complex.I * (α : ℂ) * ⟪v, v⟫_ℂ).im = α * ‖v‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
        simp [Complex.mul_im, Complex.mul_re, sq]
      have h2 : |(⟪v, E v⟫_ℂ).im| ≤ (α / 2) * ‖v‖ ^ 2 := by
        calc
          |(⟪v, E v⟫_ℂ).im| ≤ ‖⟪v, E v⟫_ℂ‖ := Complex.abs_im_le_norm _
          _ ≤ ‖v‖ * ‖E v‖ := norm_inner_le_norm v (E v)
          _ ≤ ‖v‖ * (‖E‖ * ‖v‖) := by gcongr; exact E.le_opNorm v
          _ ≤ ‖v‖ * ((α / 2) * ‖v‖) := by gcongr
          _ = (α / 2) * ‖v‖ ^ 2 := by ring
      have h3 : -((α / 2) * ‖v‖ ^ 2) ≤ (⟪v, E v⟫_ℂ).im := neg_le_of_abs_le h2
      linarith
    -- Invertibility of T via unit_of_re_coercive on (-I) • T
    have hcoercT : ∀ v : H, (α / 2) * ‖v‖ ^ 2 ≤ (⟪v, ((-Complex.I) • T) v⟫_ℂ).re := by
      intro v
      rw [smul_apply, inner_smul_right]
      have hre : (-Complex.I * ⟪v, T v⟫_ℂ).re = (⟪v, T v⟫_ℂ).im := by
        simp [Complex.mul_re]
      rw [hre]
      exact hT_im v
    obtain ⟨uIT, huIT_val, _⟩ := unit_of_re_coercive (by linarith : 0 < α / 2) hcoercT
    let uT : (H →L[ℂ] H)ˣ :=
      { val := T
        inv := (-Complex.I) • ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
        val_inv := by
          have h : (uIT : H →L[ℂ] H) * ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := uIT.mul_inv
          rw [huIT_val] at h
          rw [mul_smul_comm, ← smul_mul_assoc, h]
        inv_val := by
          have h : ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uIT : H →L[ℂ] H) = 1 := uIT.inv_mul
          rw [huIT_val] at h
          rw [smul_mul_assoc, ← mul_smul_comm, h] }
    have hT_unit : IsUnit T := ⟨uT, rfl⟩
    -- Invertibility of 1 + T * S and 1 + S * T via Units.oneSub
    have hTS_norm : ‖-(T * S)‖ < 1 := by
      rw [norm_neg]
      calc
        ‖T * S‖ ≤ ‖T‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le T S
        _ ≤ ((3 / 2 : ℝ) * α) * B := mul_le_mul hT_norm hS_norm (norm_nonneg S) (by positivity)
        _ = (3 / 2 : ℝ) * (α * B) := by ring
        _ = 3 / 20 := by rw [hαB]; norm_num
        _ < 1 := by norm_num
    have hST_norm : ‖-(S * T)‖ < 1 := by
      rw [norm_neg]
      calc
        ‖S * T‖ ≤ ‖S‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le S T
        _ ≤ B * ((3 / 2 : ℝ) * α) := mul_le_mul hS_norm hT_norm (norm_nonneg T) (by positivity)
        _ = (3 / 2 : ℝ) * (α * B) := by ring
        _ = 3 / 20 := by rw [hαB]; norm_num
        _ < 1 := by norm_num
    let uTS : (H →L[ℂ] H)ˣ := Units.oneSub (-(T * S)) hTS_norm
    let uST : (H →L[ℂ] H)ˣ := Units.oneSub (-(S * T)) hST_norm
    have huTS_val : (uTS : H →L[ℂ] H) = 1 + T * S := by
      dsimp [uTS]; rw [Units.val_oneSub, sub_neg_eq_add]
    have huST_val : (uST : H →L[ℂ] H) = 1 + S * T := by
      dsimp [uST]; rw [Units.val_oneSub, sub_neg_eq_add]
    have hTS_unit : IsUnit (1 + T * S) := ⟨uTS, huTS_val⟩
    let χ : H →L[ℂ] H := ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * T
    have hmul_left : (1 + T * S) * χ = T := by
      dsimp [χ]; rw [← huTS_val, ← mul_assoc, uTS.mul_inv, one_mul]
    have hmul_right : χ * (1 + S * T) = T := by
      dsimp [χ]
      have hcomm : T * (1 + S * T) = (1 + T * S) * T := by noncomm_ring
      rw [mul_assoc, hcomm, ← mul_assoc, ← huTS_val, uTS.inv_mul, one_mul]
    have hχ_recip : IsReciprocal K χ := by
      dsimp [IsReciprocal]
      have htr : transposeOp K χ * (1 + S * T) = T := by
        have h1 := congrArg (transposeOp K) hmul_left
        rw [IsReciprocal] at hS_recip hT_recip
        rw [transposeOp_mul K (1 + T * S) χ, transposeOp_add, transposeOp_one,
          transposeOp_mul K T S, hS_recip, hT_recip] at h1
        exact h1
      have heq : transposeOp K χ * (uST : H →L[ℂ] H) = χ * (uST : H →L[ℂ] H) := by
        rw [huST_val, htr, hmul_right]
      have h2 := congrArg (fun f => f * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) heq
      simpa [mul_assoc, uST.mul_inv] using h2
    have hLS : ∀ E_inc J : H, J = χ (E_inc + S J) ↔ J = T E_inc := by
      intro E_inc J
      constructor
      · intro hJ
        have h1 := congrArg (fun x => (1 + T * S) x) hJ
        have h2 : (1 + T * S) (χ (E_inc + S J)) = T (E_inc + S J) := by
          change ((1 + T * S) * χ) (E_inc + S J) = T (E_inc + S J)
          rw [hmul_left]
        rw [h2] at h1
        simp only [add_apply, one_apply_eq_self, mul_apply_eq_comp, map_add] at h1
        exact add_right_cancel h1
      · intro hJ
        have h1 : (1 + T * S) J = (1 + T * S) (χ (E_inc + S J)) := by
          have h2 : (1 + T * S) (χ (E_inc + S J)) = T (E_inc + S J) := by
            change ((1 + T * S) * χ) (E_inc + S J) = T (E_inc + S J)
            rw [hmul_left]
          rw [h2]
          simp only [add_apply, one_apply_eq_self, mul_apply_eq_comp, map_add]
          rw [hJ]
        have hcancel : ∀ x : H, ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((1 + T * S) x) = x := by
          intro x
          rw [← huTS_val]
          change (((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uTS : H →L[ℂ] H)) x = x
          rw [uTS.inv_mul]; rfl
        have h3 := congrArg (fun x => ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) h1
        rwa [hcancel, hcancel] at h3
    have hχ_diss : ∀ v : H, ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤ imQuad χ v := by
      intro v
      let w : H := ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) v
      have hv_eq : v = w + S (T w) := by
        have h1 : (uST : H →L[ℂ] H) w = v := by
          change ((uST : H →L[ℂ] H) * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) v = v
          rw [uST.mul_inv]; rfl
        rw [huST_val] at h1
        simpa [add_apply, one_apply_eq_self,
          mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h1.symm
      have hχv : χ v = T w := by
        have h1 : χ ((1 + S * T) w) = T w := by
          change (χ * (1 + S * T)) w = T w
          rw [hmul_right]
        have h2 : (1 + S * T) w = v := by
          rw [← huST_val]
          change ((uST : H →L[ℂ] H) * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) v = v
          rw [uST.mul_inv]; rfl
        rw [h2] at h1
        exact h1
      have hv_norm : ‖v‖ ≤ (23 / 20 : ℝ) * ‖w‖ := by
        rw [hv_eq]
        have hST_w : ‖S (T w)‖ ≤ (3 / 20 : ℝ) * ‖w‖ := by
          calc
            ‖S (T w)‖ ≤ ‖S‖ * ‖T w‖ := S.le_opNorm (T w)
            _ ≤ B * (‖T‖ * ‖w‖) := by gcongr; exact T.le_opNorm w
            _ ≤ B * (((3 / 2 : ℝ) * α) * ‖w‖) := by gcongr
            _ = (3 / 2 : ℝ) * (α * B) * ‖w‖ := by ring
            _ = (3 / 20 : ℝ) * ‖w‖ := by rw [hαB]; ring
        calc
          ‖w + S (T w)‖ ≤ ‖w‖ + ‖S (T w)‖ := norm_add_le _ _
          _ ≤ ‖w‖ + (3 / 20 : ℝ) * ‖w‖ := by linarith
          _ = (23 / 20 : ℝ) * ‖w‖ := by ring
      have hw_sq : ‖v‖ ^ 2 / (23 / 20 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]
        have := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        linarith [show ((23 / 20 : ℝ) * ‖w‖) ^ 2 = (23 / 20 : ℝ) ^ 2 * ‖w‖ ^ 2 by ring]
      have him_split : imQuad χ v = imQuad T w - imQuad S (T w) := by
        dsimp [imQuad]
        rw [hχv, hv_eq, inner_add_left, Complex.add_im]
        have hconj : (⟪S (T w), T w⟫_ℂ).im = -(⟪T w, S (T w)⟫_ℂ).im := by
          have h := inner_conj_symm (𝕜 := ℂ) (T w) (S (T w))
          rw [← h, Complex.conj_im]
          ring
        linarith
      have hS_bound : imQuad S (T w) ≤ (9 / 40 : ℝ) * α * ‖w‖ ^ 2 := by
        dsimp [imQuad]
        calc
          (⟪T w, S (T w)⟫_ℂ).im ≤ ‖⟪T w, S (T w)⟫_ℂ‖ := Complex.im_le_norm _
          _ ≤ ‖T w‖ * ‖S (T w)‖ := norm_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖w‖) * (‖S‖ * (‖T‖ * ‖w‖)) := by
              gcongr
              · exact T.le_opNorm w
              · exact (S.le_opNorm (T w)).trans (by gcongr; exact T.le_opNorm w)
          _ ≤ (((3 / 2 : ℝ) * α) * ‖w‖) * (B * (((3 / 2 : ℝ) * α) * ‖w‖)) := by gcongr
          _ = (9 / 4 : ℝ) * (α * B) * α * ‖w‖ ^ 2 := by ring
          _ = (9 / 40 : ℝ) * α * ‖w‖ ^ 2 := by rw [hαB]; ring
      have hT_lo := hT_im w
      have hcomb : (11 / 40 : ℝ) * α * ‖w‖ ^ 2 ≤ imQuad χ v := by linarith
      calc
        ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2
            = (11 / 40 : ℝ) * α * (‖v‖ ^ 2 / (23 / 20 : ℝ) ^ 2) := by ring
        _ ≤ (11 / 40 : ℝ) * α * ‖w‖ ^ 2 := by gcongr
        _ ≤ imQuad χ v := hcomb
    exact ⟨hT_recip, hT_norm, hT_unit, hTS_unit, χ, hχ_recip, hmul_left, hLS, hχ_diss⟩
  · -- Numeric check at B = selfOpBound 1 2 = 44/9
    norm_num [selfOpBound]

/-! ### Theorem 5.3: Unconditional Lax–Milgram Multi-Relay Subsystem Well-Posedness -/

theorem thm_5_3_lax_milgram_multirelay_wellposed_proved
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {χ G : H →L[ℂ] H} {M₀ η : ℝ}
    (hM₀ : 0 < M₀) (hη : 0 < η)
    (hχ_norm : ‖χ‖ ≤ M₀)
    (hχ_coercive : ∀ v : H, η * ‖v‖ ^ 2 ≤ imQuad χ v)
    (hG_poynting : ∀ v : H, 0 ≤ imQuad G v) :
    ∃ uχ : (H →L[ℂ] H)ˣ,
      (uχ : H →L[ℂ] H) = χ ∧
      ‖((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / η ∧
      (∀ J : H, (η / M₀ ^ 2) * ‖J‖ ^ 2 ≤ -imQuad (((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - G) J) ∧
      ∃ uQ : (H →L[ℂ] H)ˣ,
        (uQ : H →L[ℂ] H) = ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - G ∧
        ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ M₀ ^ 2 / η := by
  -- Step 1: Invert χ via (-I) • χ
  have hcoerc1 : ∀ v : H, η * ‖v‖ ^ 2 ≤ (⟪v, ((-Complex.I) • χ) v⟫_ℂ).re := by
    intro v
    rw [smul_apply, inner_smul_right]
    have hre : (-Complex.I * ⟪v, χ v⟫_ℂ).re = (⟪v, χ v⟫_ℂ).im := by simp [Complex.mul_re]
    rw [hre]
    exact hχ_coercive v
  obtain ⟨uIχ, huIχ_val, huIχ_norm⟩ := unit_of_re_coercive hη hcoerc1
  let uχ : (H →L[ℂ] H)ˣ :=
    { val := χ
      inv := (-Complex.I) • ((uIχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
      val_inv := by
        have h : (uIχ : H →L[ℂ] H) * ((uIχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := uIχ.mul_inv
        rw [huIχ_val] at h
        rw [mul_smul_comm, ← smul_mul_assoc, h]
      inv_val := by
        have h : ((uIχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uIχ : H →L[ℂ] H) = 1 := uIχ.inv_mul
        rw [huIχ_val] at h
        rw [smul_mul_assoc, ← mul_smul_comm, h] }
  have huχ_inv_norm : ‖((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / η := by
    change ‖(-Complex.I) • ((uIχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / η
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact huIχ_norm
  -- Step 2: Coercivity of Q = χ⁻¹ - G
  let Q : H →L[ℂ] H := ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - G
  have hQ_coerc : ∀ J : H, (η / M₀ ^ 2) * ‖J‖ ^ 2 ≤ -imQuad Q J := by
    intro J
    let E : H := ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) J
    have hχE : χ E = J := by
      have h := congrArg (fun f : H →L[ℂ] H => f J) uχ.val_inv
      simpa [uχ, E] using h
    have hJ_norm : ‖J‖ ≤ M₀ * ‖E‖ := by
      rw [← hχE]
      calc
        ‖χ E‖ ≤ ‖χ‖ * ‖E‖ := χ.le_opNorm E
        _ ≤ M₀ * ‖E‖ := by gcongr
    have hE_sq : ‖J‖ ^ 2 / M₀ ^ 2 ≤ ‖E‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg J) hJ_norm 2
      linarith [show (M₀ * ‖E‖) ^ 2 = M₀ ^ 2 * ‖E‖ ^ 2 by ring]
    have himQ : -imQuad Q J = imQuad χ E + imQuad G J := by
      dsimp [imQuad, Q]
      rw [sub_apply, inner_sub_right, Complex.sub_im]
      have h1 : (⟪J, E⟫_ℂ).im = -(⟪E, χ E⟫_ℂ).im := by
        rw [← hχE]
        have h := inner_conj_symm (𝕜 := ℂ) E (χ E)
        rw [← h, Complex.conj_im]
        ring
      change -((⟪J, E⟫_ℂ).im - (⟪J, G J⟫_ℂ).im) = (⟪E, χ E⟫_ℂ).im + (⟪J, G J⟫_ℂ).im
      linarith
    rw [himQ]
    have h1 := hχ_coercive E
    have h2 := hG_poynting J
    calc
      (η / M₀ ^ 2) * ‖J‖ ^ 2 = η * (‖J‖ ^ 2 / M₀ ^ 2) := by ring
      _ ≤ η * ‖E‖ ^ 2 := by gcongr
      _ ≤ imQuad χ E + imQuad G J := by linarith
  -- Step 3: Invert Q via I • Q
  have hcoerc2 : ∀ J : H, (η / M₀ ^ 2) * ‖J‖ ^ 2 ≤ (⟪J, (Complex.I • Q) J⟫_ℂ).re := by
    intro J
    rw [smul_apply, inner_smul_right]
    have hre : (Complex.I * ⟪J, Q J⟫_ℂ).re = -(⟪J, Q J⟫_ℂ).im := by simp [Complex.mul_re]
    rw [hre]
    exact hQ_coerc J
  obtain ⟨uIQ, huIQ_val, huIQ_norm⟩ := unit_of_re_coercive (by positivity : 0 < η / M₀ ^ 2) hcoerc2
  let uQ : (H →L[ℂ] H)ˣ :=
    { val := Q
      inv := Complex.I • ((uIQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
      val_inv := by
        have h : (uIQ : H →L[ℂ] H) * ((uIQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := uIQ.mul_inv
        rw [huIQ_val] at h
        rw [mul_smul_comm, ← smul_mul_assoc, h]
      inv_val := by
        have h : ((uIQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uIQ : H →L[ℂ] H) = 1 := uIQ.inv_mul
        rw [huIQ_val] at h
        rw [smul_mul_assoc, ← mul_smul_comm, h] }
  have huQ_inv_norm : ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ M₀ ^ 2 / η := by
    change ‖Complex.I • ((uIQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ M₀ ^ 2 / η
    rw [norm_smul, Complex.norm_I, one_mul]
    have heq : 1 / (η / M₀ ^ 2) = M₀ ^ 2 / η := by field_simp [ne_of_gt hM₀, ne_of_gt hη]
    rwa [← heq]
  exact ⟨uχ, rfl, huχ_inv_norm, hQ_coerc, uQ, rfl, huQ_inv_norm⟩

/-! ### Theorem 5.9: Log-Volume-to-Capacity Rate Conversion -/

theorem thm_5_9_log_volume_to_capacity_rate_proved {H_len : ℝ} (hH : 0 < H_len)
    {V : ℕ → ℝ} {C : ℝ → ℝ} {N₀ : ℕ}
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      -(Real.sqrt 2 / 3) * H_len * (n : ℝ) * Real.sqrt (n : ℝ) -
        ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V n)
    (hC : ∀ P : ℝ, 1 < P → ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V n ≤ C P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in Filter.atTop,
      1 / (6 * H_len ^ 2) - ε ≤ C P / (Real.log P) ^ 3 := by
  intro ε hε
  let nOf : ℝ → ℕ := fun P => Nat.floor ((Real.log P) ^ 2 / (2 * H_len ^ 2))
  have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hq_top : Tendsto (fun P : ℝ => (Real.log P) ^ 2 / (2 * H_len ^ 2)) atTop atTop := by
    have h1 : Tendsto (fun L : ℝ => L ^ 2 / (2 * H_len ^ 2)) atTop atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.atTop_mul_const (by positivity : 0 < (2 * H_len ^ 2)⁻¹)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact h1.comp hL_top
  have hn_top : Tendsto nOf atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      rcases Filter.eventually_atTop.mp (hq_top.eventually_ge_atTop (b : ℝ)) with ⟨P₀, hP₀⟩
      exact ⟨P₀, fun P hP => Nat.le_floor (hP₀ P hP)⟩
  -- Pick δ > 0 for the V-envelope so 2 * δ * (1 / (2 H^2))^{3/2} < ε / 4
  let δ : ℝ := ε * H_len ^ 3 / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hV_ev : ∀ᶠ P : ℝ in atTop,
      -(Real.sqrt 2 / 3) * H_len * (nOf P : ℝ) * Real.sqrt (nOf P : ℝ) -
        δ * (nOf P : ℝ) * Real.sqrt (nOf P : ℝ) ≤ V (nOf P) :=
    hn_top.eventually (hV δ hδ)
  have hN₀_ev : ∀ᶠ P : ℝ in atTop, max N₀ 2 ≤ nOf P :=
    hn_top.eventually (Filter.eventually_ge_atTop (max N₀ 2))
  have hP_ev : ∀ᶠ P : ℝ in atTop, Real.exp 2 ≤ P := Filter.eventually_ge_atTop (Real.exp 2)
  -- Key limit: (nOf P : ℝ) / (Real.log P)^2 → 1 / (2 * H_len^2)
  have h_n_div_L2 : Tendsto (fun P : ℝ => (nOf P : ℝ) / (Real.log P) ^ 2)
      atTop (nhds (1 / (2 * H_len ^ 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun P : ℝ => 1 / (2 * H_len ^ 2) - 1 / (Real.log P) ^ 2)
      (h := fun _ : ℝ => 1 / (2 * H_len ^ 2)) ?_ tendsto_const_nhds ?_ ?_
    · have hinv : Tendsto (fun P : ℝ => 1 / (Real.log P) ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL_top)
      simpa using tendsto_const_nhds.sub hinv
    · filter_upwards [hP_ev] with P hP
      have hL : 2 ≤ Real.log P := by
        have := Real.log_le_log (Real.exp_pos 2) hP
        rwa [Real.log_exp] at this
      have hL2 : 0 < (Real.log P) ^ 2 := by positivity
      have hfl : (Real.log P) ^ 2 / (2 * H_len ^ 2) - 1 < (nOf P : ℝ) :=
        Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hL2]
      have : (1 / (2 * H_len ^ 2) - 1 / (Real.log P) ^ 2) * (Real.log P) ^ 2 =
          (Real.log P) ^ 2 / (2 * H_len ^ 2) - 1 := by field_simp [ne_of_gt hL2]
      linarith
    · filter_upwards [hP_ev] with P hP
      have hL : 2 ≤ Real.log P := by
        have := Real.log_le_log (Real.exp_pos 2) hP
        rwa [Real.log_exp] at this
      have hL2 : 0 < (Real.log P) ^ 2 := by positivity
      have hfl : (nOf P : ℝ) ≤ (Real.log P) ^ 2 / (2 * H_len ^ 2) :=
        Nat.floor_le (by positivity)
      rw [div_le_iff₀ hL2]
      have : 1 / (2 * H_len ^ 2) * (Real.log P) ^ 2 = (Real.log P) ^ 2 / (2 * H_len ^ 2) := by ring
      linarith
  -- Term 2: (nOf P : ℝ) * Real.log (nOf P : ℝ) / (Real.log P)^3 → 0
  have h_nlogn_zero : Tendsto (fun P : ℝ => (nOf P : ℝ) * Real.log (nOf P : ℝ) / (Real.log P) ^ 3)
      atTop (nhds 0) := by
    -- Bounded by (1 / (2 H^2)) * (Real.log ((Real.log P)^2 / (2 H^2)) / Real.log P) → 0
    have hlogL_div_L : Tendsto (fun L : ℝ => Real.log L / L) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have hbound_zero : Tendsto (fun P : ℝ =>
        (1 / (2 * H_len ^ 2)) * ((2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)|) / Real.log P))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun P : ℝ => 2 * (Real.log (Real.log P) / Real.log P) +
          |Real.log (2 * H_len ^ 2)| / Real.log P) atTop (nhds (2 * 0 + 0)) :=
        ((hlogL_div_L.comp hL_top).const_mul 2).add (tendsto_const_nhds.div_atTop hL_top)
      simp only [mul_zero, add_zero] at h1
      have h2 := h1.const_mul (1 / (2 * H_len ^ 2))
      simp only [mul_zero] at h2
      refine h2.congr fun P => ?_
      ring
    refine squeeze_zero' ?_ ?_ hbound_zero
    · filter_upwards [hN₀_ev, hP_ev] with P hN hP
      have hL : 2 ≤ Real.log P := by
        have := Real.log_le_log (Real.exp_pos 2) hP; rwa [Real.log_exp] at this
      have hn1 : (1 : ℝ) ≤ (nOf P : ℝ) := by
        have : 2 ≤ nOf P := le_trans (le_max_right _ _) hN
        exact_mod_cast (show 1 ≤ nOf P by omega)
      have hlogn : 0 ≤ Real.log (nOf P : ℝ) := Real.log_nonneg hn1
      positivity
    · filter_upwards [hN₀_ev, hP_ev] with P hN hP
      have hL : 2 ≤ Real.log P := by
        have := Real.log_le_log (Real.exp_pos 2) hP; rwa [Real.log_exp] at this
      have hL_pos : 0 < Real.log P := by linarith
      have hn_pos : (0 : ℝ) < (nOf P : ℝ) := by
        have : 2 ≤ nOf P := le_trans (le_max_right _ _) hN
        positivity
      have hfl : (nOf P : ℝ) ≤ (Real.log P) ^ 2 / (2 * H_len ^ 2) := Nat.floor_le (by positivity)
      have hlog_le : Real.log (nOf P : ℝ) ≤ 2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)| := by
        calc
          Real.log (nOf P : ℝ) ≤ Real.log ((Real.log P) ^ 2 / (2 * H_len ^ 2)) :=
            Real.log_le_log hn_pos hfl
          _ = Real.log ((Real.log P) ^ 2) - Real.log (2 * H_len ^ 2) :=
            Real.log_div (by positivity) (by positivity)
          _ = 2 * Real.log (Real.log P) - Real.log (2 * H_len ^ 2) := by
            rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)| := by
            linarith [neg_le_abs (Real.log (2 * H_len ^ 2))]
      have hlogn_nn : 0 ≤ Real.log (nOf P : ℝ) := by
        apply Real.log_nonneg
        have : 2 ≤ nOf P := le_trans (le_max_right _ _) hN
        exact_mod_cast (show 1 ≤ nOf P by omega)
      have hstep : (nOf P : ℝ) * Real.log (nOf P : ℝ) ≤
          ((Real.log P) ^ 2 / (2 * H_len ^ 2)) * (2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)|) :=
        mul_le_mul hfl hlog_le hlogn_nn (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc
        (nOf P : ℝ) * Real.log (nOf P : ℝ)
            ≤ ((Real.log P) ^ 2 / (2 * H_len ^ 2)) *
                (2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)|) := hstep
        _ = 1 / (2 * H_len ^ 2) *
              ((2 * Real.log (Real.log P) + |Real.log (2 * H_len ^ 2)|) / Real.log P) *
              (Real.log P) ^ 3 := by
            field_simp [ne_of_gt hL_pos]
  -- Combine all three terms in the lower bound
  have hmain_lim :
      Tendsto (fun P : ℝ =>
        (nOf P : ℝ) / (Real.log P) ^ 2 -
        (nOf P : ℝ) * Real.log (nOf P : ℝ) / (Real.log P) ^ 3 -
        2 * ((Real.sqrt 2 / 3) * H_len + δ) *
          ((nOf P : ℝ) / (Real.log P) ^ 2) * Real.sqrt ((nOf P : ℝ) / (Real.log P) ^ 2))
        atTop
        (nhds (1 / (2 * H_len ^ 2) - 0 -
          2 * ((Real.sqrt 2 / 3) * H_len + δ) *
            (1 / (2 * H_len ^ 2)) * Real.sqrt (1 / (2 * H_len ^ 2)))) := by
    exact (h_n_div_L2.sub h_nlogn_zero).sub
      (((h_n_div_L2.const_mul (2 * ((Real.sqrt 2 / 3) * H_len + δ))).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp h_n_div_L2)))
  have hlim_gt : 1 / (6 * H_len ^ 2) - ε <
      1 / (2 * H_len ^ 2) - 0 -
        2 * ((Real.sqrt 2 / 3) * H_len + δ) *
          (1 / (2 * H_len ^ 2)) * Real.sqrt (1 / (2 * H_len ^ 2)) := by
    have hsqrt_val : Real.sqrt (1 / (2 * H_len ^ 2)) = 1 / (Real.sqrt 2 * H_len) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (le_of_lt hH)]
    rw [hsqrt_val]
    have hsimp :
        1 / (2 * H_len ^ 2) - 0 -
          2 * ((Real.sqrt 2 / 3) * H_len + δ) * (1 / (2 * H_len ^ 2)) * (1 / (Real.sqrt 2 * H_len)) =
        1 / (6 * H_len ^ 2) - δ / (Real.sqrt 2 * H_len ^ 3) := by
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [ne_of_gt hH, hs2]
      ring
    rw [hsimp]
    have hs2_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hδ_small : δ / (Real.sqrt 2 * H_len ^ 3) < ε := by
      dsimp [δ]
      rw [div_lt_iff₀ (by positivity)]
      have : ε * H_len ^ 3 / 4 < ε * (Real.sqrt 2 * H_len ^ 3) := by
        have hpos : 0 < ε * H_len ^ 3 := by positivity
        nlinarith
      exact this
    linarith
  filter_upwards [hmain_lim.eventually (lt_mem_nhds hlim_gt), hV_ev, hN₀_ev, hP_ev] with P hlim hVP hN hP
  have hL : 2 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 2) hP; rwa [Real.log_exp] at this
  have hL_pos : 0 < Real.log P := by linarith
  have hP1 : 1 < P := by
    have : (1 : ℝ) < Real.exp 2 := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hN₀_le : N₀ ≤ nOf P := le_trans (le_max_left _ _) hN
  have hn_pos : (0 : ℝ) < (nOf P : ℝ) := by
    have : 2 ≤ nOf P := le_trans (le_max_right _ _) hN
    positivity
  have hC_lo := hC P hP1 (nOf P) hN₀_le
  have hlog_div : Real.log (P / (nOf P : ℝ)) = Real.log P - Real.log (nOf P : ℝ) :=
    Real.log_div (by linarith) (ne_of_gt hn_pos)
  have hsqrt_div : Real.sqrt ((nOf P : ℝ) / (Real.log P) ^ 2) = Real.sqrt (nOf P : ℝ) / Real.log P := by
    rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_sq (le_of_lt hL_pos)]
  have hcomb :
      (nOf P : ℝ) / (Real.log P) ^ 2 -
        (nOf P : ℝ) * Real.log (nOf P : ℝ) / (Real.log P) ^ 3 -
        2 * ((Real.sqrt 2 / 3) * H_len + δ) *
          ((nOf P : ℝ) / (Real.log P) ^ 2) * Real.sqrt ((nOf P : ℝ) / (Real.log P) ^ 2) ≤
        C P / (Real.log P) ^ 3 := by
    rw [hsqrt_div, le_div_iff₀ (by positivity)]
    have hL_ne : Real.log P ≠ 0 := ne_of_gt hL_pos
    have hrewrite :
        ((nOf P : ℝ) / (Real.log P) ^ 2 -
          (nOf P : ℝ) * Real.log (nOf P : ℝ) / (Real.log P) ^ 3 -
          2 * ((Real.sqrt 2 / 3) * H_len + δ) *
            ((nOf P : ℝ) / (Real.log P) ^ 2) * (Real.sqrt (nOf P : ℝ) / Real.log P)) *
          (Real.log P) ^ 3 =
        (nOf P : ℝ) * (Real.log P - Real.log (nOf P : ℝ)) +
          2 * (-(Real.sqrt 2 / 3) * H_len * (nOf P : ℝ) * Real.sqrt (nOf P : ℝ) -
            δ * (nOf P : ℝ) * Real.sqrt (nOf P : ℝ)) := by
      field_simp [hL_ne]
      ring
    rw [hrewrite, ← hlog_div]
    linarith
  linarith

end MaxwellCapacity
