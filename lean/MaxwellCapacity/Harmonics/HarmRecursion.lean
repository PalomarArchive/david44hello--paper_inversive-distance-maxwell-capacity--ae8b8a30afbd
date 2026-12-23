/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.WaveDefs

/-! The Fourier coefficients of the powers of the null wave `ζ_α · x`: the three-term recursion in the degree, the lowest coefficient,
and the generating function of one order on the unit sphere. -/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Nat

namespace MaxwellCapacity.HarmRec

/-- The `m`-th Fourier coefficient of `(ζ_α · x)^l`. -/
noncomputable def coef (m : ℤ) (l : ℕ) (x : E3) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi), cdot (waveVec 1 1 α) x ^ l * cexp (-(I * m * α))

private theorem two_pi_ne : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)

theorem cdot_eq (x : E3) (α : ℝ) :
    cdot (waveVec 1 1 α) x = (x 2 : ℂ) + I * ((x 0 : ℂ) * (Real.cos α : ℂ) + (x 1 : ℂ) * (Real.sin α : ℂ)) := by
  simp only [cdot, waveVec, Fin.sum_univ_three]
  simp
  ring

private theorem cdot_fourier (x : E3) (α : ℝ) :
    cdot (waveVec 1 1 α) x = (x 2 : ℂ) + (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ)) * cexp (I * α) +
      (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ)) * cexp (-(I * α)) := by
  have h1 : cexp (I * α) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : cexp (-(I * α)) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
    rw [show -(I * (α : ℂ)) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [cdot_eq, h1, h2]
  have h3 : I * I = -1 := Complex.I_mul_I
  linear_combination (I * (x 1 : ℂ) * (Real.sin α : ℂ)) * h3

private theorem cdot_continuous (x : E3) : Continuous fun α : ℝ => cdot (waveVec 1 1 α) x := by
  simp only [cdot_eq]
  fun_prop

private theorem integrand_integrable (m : ℤ) (l : ℕ) (x : E3) (c : ℂ) :
    IntervalIntegrable (fun α : ℝ => c * (cdot (waveVec 1 1 α) x ^ l * cexp (-(I * m * α)))) volume 0 (2 * Real.pi) := by
  have h1 := cdot_continuous x
  have h2 : Continuous fun α : ℝ => c * (cdot (waveVec 1 1 α) x ^ l * cexp (-(I * m * α))) :=
    continuous_const.mul ((h1.pow l).mul (by fun_prop))
  exact h2.intervalIntegrable _ _

theorem coef_zero (m : ℤ) (x : E3) : coef m 0 x = if m = 0 then 1 else 0 := by
  unfold coef
  simp only [pow_zero, one_mul]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one]
    push_cast
    rw [one_div, inv_mul_cancel₀ two_pi_ne]
  · have hc : -(I * (m : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero (by exact_mod_cast hm))
    have h1 : ∀ α : ℝ, cexp (-(I * m * α)) = cexp (-(I * (m : ℂ)) * α) := fun α => by
      congr 1
      ring
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : cexp (-(I * (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-m, by push_cast; ring⟩
    rw [h2]
    simp

/-- One more factor couples neighbouring orders. -/
theorem coef_succ (m : ℤ) (l : ℕ) (x : E3) :
    coef m (l + 1) x = (x 2 : ℂ) * coef m l x + (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ)) * coef (m - 1) l x +
      (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ)) * coef (m + 1) l x := by
  unfold coef
  have h1 : ∀ α : ℝ, cdot (waveVec 1 1 α) x ^ (l + 1) * cexp (-(I * m * α)) =
      (x 2 : ℂ) * (cdot (waveVec 1 1 α) x ^ l * cexp (-(I * m * α))) +
        ((I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ))) * (cdot (waveVec 1 1 α) x ^ l * cexp (-(I * (m - 1 : ℤ) * α))) +
        ((I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ))) * (cdot (waveVec 1 1 α) x ^ l * cexp (-(I * (m + 1 : ℤ) * α))) := by
    intro α
    have h2 : cexp (-(I * (m - 1 : ℤ) * α)) = cexp (I * α) * cexp (-(I * m * α)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : cexp (-(I * (m + 1 : ℤ) * α)) = cexp (-(I * α)) * cexp (-(I * m * α)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h2, h3, pow_succ]
    nth_rewrite 2 [cdot_fourier]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_add ((integrand_integrable m l x _).add (integrand_integrable (m - 1) l x _)) (integrand_integrable (m + 1) l x _),
    intervalIntegral.integral_add (integrand_integrable m l x _) (integrand_integrable (m - 1) l x _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem coef_eq_zero (l : ℕ) : ∀ (m : ℤ) (x : E3), l < m.natAbs → coef m l x = 0 := by
  induction l with
  | zero =>
    intro m x hm
    rw [coef_zero, ite_eq_right]
    intro h0
    simp [h0] at hm
  | succ l ih =>
    intro m x hm
    rw [coef_succ, ih m x (by omega), ih (m - 1) x (by omega), ih (m + 1) x (by omega)]
    simp

/-- `x₀ - i x₁` for orders `m ≥ 0` and `x₀ + i x₁` for `m < 0`. -/
noncomputable def azi (m : ℤ) (x : E3) : ℂ := (x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)

/-- The lowest degree of each order. -/
theorem coef_lowest (m : ℤ) (x : E3) : coef m m.natAbs x = ((I / 2) * azi m x) ^ m.natAbs := by
  have hpos : ∀ l : ℕ, coef (l : ℤ) l x = ((I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ))) ^ l := by
    intro l
    induction l with
    | zero => simp [coef_zero]
    | succ l ih =>
      have h1 : (((l + 1 : ℕ) : ℤ) - 1) = l := by push_cast; ring
      rw [coef_succ, coef_eq_zero l _ x (by omega), coef_eq_zero l (((l + 1 : ℕ) : ℤ) + 1) x (by omega), h1, ih, pow_succ]
      ring
  have hneg : ∀ l : ℕ, coef (-(l : ℤ)) l x = ((I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ))) ^ l := by
    intro l
    induction l with
    | zero => simp [coef_zero]
    | succ l ih =>
      have h1 : (-((l + 1 : ℕ) : ℤ) + 1) = -l := by push_cast; ring
      rw [coef_succ, coef_eq_zero l _ x (by omega), coef_eq_zero l (-((l + 1 : ℕ) : ℤ) - 1) x (by omega), h1, ih, pow_succ]
      ring
  unfold azi
  split_ifs with hm
  · have h1 := hpos m.natAbs
    rw [Int.natAbs_of_nonneg hm] at h1
    rw [h1]
    congr 2
    ring
  · have h1 := hneg m.natAbs
    have h2 : (-(m.natAbs : ℤ)) = m := by omega
    rw [h2] at h1
    rw [h1]

/-- The three-term recursion in the degree, from two integrations by parts. -/
theorem coef_recursion (m : ℤ) (l : ℕ) (x : E3) :
    (((l : ℂ) + 1) ^ 2 - (m : ℂ) ^ 2) * coef m (l + 1) x =
      ((l : ℂ) + 1) * ((2 * (l : ℂ) + 1) * (x 2 : ℂ) * coef m l x - (l : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) * coef m (l - 1) x) := by
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ((‖x‖ ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℂ, Z = fun α => cdot (waveVec 1 1 α) x := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℝ → ℂ, Z' = fun α => I * (-(x 0 : ℂ) * (Real.sin α : ℂ) + (x 1 : ℂ) * (Real.cos α : ℂ)) := ⟨_, rfl⟩
  have hd : ∀ α, HasDerivAt Z (Z' α) α := by
    intro α
    have h1 := (Real.hasDerivAt_cos α).ofReal_comp
    have h2 := (Real.hasDerivAt_sin α).ofReal_comp
    have h3 := (((h1.const_mul (x 0 : ℂ)).add (h2.const_mul (x 1 : ℂ))).const_mul I).const_add (x 2 : ℂ)
    rw [hZ]
    simp only [cdot_eq]
    refine h3.congr_deriv ?_
    rw [hZ']
    push_cast
    ring
  have hd' : ∀ α, HasDerivAt Z' (-(Z α - (x 2 : ℂ))) α := by
    intro α
    have h1 := (Real.hasDerivAt_cos α).ofReal_comp
    have h2 := (Real.hasDerivAt_sin α).ofReal_comp
    have h3 := ((h2.const_mul (-(x 0 : ℂ))).add (h1.const_mul (x 1 : ℂ))).const_mul I
    rw [hZ']
    refine h3.congr_deriv ?_
    rw [hZ]
    simp only [cdot_eq]
    push_cast
    ring
  have hsq : ∀ α, Z' α ^ 2 = -(Z α ^ 2 - 2 * (x 2 : ℂ) * Z α + R) := by
    intro α
    rw [hR]
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (Real.cos α : ℂ) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (Real.sin α : ℂ) := ⟨_, rfl⟩
    have h1 : c ^ 2 + s ^ 2 = 1 := by
      rw [hc, hs]
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [hZ, hZ', h2]
    simp only [cdot_eq, ← hc, ← hs]
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination (-(x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2) * h1 +
      ((-(x 0 : ℂ) * s + (x 1 : ℂ) * c) ^ 2 + ((x 0 : ℂ) * c + (x 1 : ℂ) * s) ^ 2) * Complex.I_sq
  have hE : ∀ α : ℝ, HasDerivAt (fun α : ℝ => cexp (-(I * m * α))) (-(I * m) * cexp (-(I * m * α))) α := by
    intro α
    have h1 : HasDerivAt (fun α : ℝ => -(I * (m : ℂ) * (α : ℂ))) (-(I * m)) α := by
      have h2 := ((hasDerivAt_id α).ofReal_comp.const_mul (I * (m : ℂ))).neg
      refine h2.congr_deriv ?_
      simp
    refine h1.cexp.congr_deriv ?_
    ring
  -- the function whose derivative is the recursion
  have hmain : ∀ α : ℝ, HasDerivAt (fun α : ℝ => (((l : ℂ) + 1) * Z α ^ l * Z' α + I * m * Z α ^ (l + 1)) * cexp (-(I * m * α)))
      (-(((l : ℂ) + 1) ^ 2 - (m : ℂ) ^ 2) * (Z α ^ (l + 1) * cexp (-(I * m * α))) +
        ((l : ℂ) + 1) * (2 * (l : ℂ) + 1) * (x 2 : ℂ) * (Z α ^ l * cexp (-(I * m * α))) +
        -(((l : ℂ) + 1) * (l : ℂ) * R) * (Z α ^ (l - 1) * cexp (-(I * m * α)))) α := by
    intro α
    have h1 := ((hd α).fun_pow l).const_mul ((l : ℂ) + 1)
    have h2 := (h1.mul (hd' α)).add (((hd α).fun_pow (l + 1)).const_mul (I * (m : ℂ)))
    refine (h2.mul (hE α)).congr_deriv ?_
    have h3 := hsq α
    have h4 : (l : ℂ) * Z α ^ (l - 1) * Z α = (l : ℂ) * Z α ^ l := by
      cases l with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
    have h5 : (l : ℂ) * Z α ^ (l - 1) * Z α ^ 2 = (l : ℂ) * Z α ^ (l + 1) := by
      rw [pow_two, ← mul_assoc, h4, pow_succ]
      ring
    simp only [Pi.add_apply, Pi.mul_apply, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ] at *
    linear_combination (((l : ℂ) + 1) * (l : ℂ) * Z α ^ (l - 1) * cexp (-(I * m * α))) * h3 -
      (((l : ℂ) + 1) * cexp (-(I * m * α))) * h5 + (2 * (x 2 : ℂ) * ((l : ℂ) + 1) * cexp (-(I * m * α))) * h4 -
      ((m : ℂ) ^ 2 * (Z α ^ l * Z α) * cexp (-(I * m * α))) * Complex.I_sq
  have hper : ∀ f : ℝ → ℂ, f = (fun α : ℝ => (((l : ℂ) + 1) * Z α ^ l * Z' α + I * m * Z α ^ (l + 1)) * cexp (-(I * m * α))) →
      f (2 * Real.pi) - f 0 = 0 := by
    intro f hf
    have h1 : cexp (-(I * m * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-m, by push_cast; ring⟩
    rw [hf, hZ, hZ']
    simp only [cdot_eq, h1, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, mul_zero, neg_zero,
      Complex.exp_zero, sub_self]
  have hi := fun (j : ℕ) (c : ℂ) => integrand_integrable m j x c
  have hZeq : ∀ α, cdot (waveVec 1 1 α) x = Z α := fun α => by rw [hZ]
  simp only [hZeq] at hi
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hmain α)
    (((hi (l + 1) _).add (hi l _)).add (hi (l - 1) _))
  rw [hper _ rfl, intervalIntegral.integral_add ((hi (l + 1) _).add (hi l _)) (hi (l - 1) _),
    intervalIntegral.integral_add (hi (l + 1) _) (hi l _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  unfold coef
  simp only [hZeq]
  linear_combination (-(1 / (2 * (Real.pi : ℂ)))) * hint

/-! ### The generating function on the unit sphere -/

section PowerSeries

variable (b : ℕ → ℂ) (hb : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun i => ‖b i‖ * r ^ i)

include hb in
/-- The derivatives of the terms are dominated on smaller intervals. -/
private theorem summable_deriv (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun i : ℕ => ‖b i‖ * ((i : ℝ) * r ^ (i - 1)) := by
  obtain ⟨s, hrs, hs1⟩ := exists_between h1
  have hs0 : 0 < s := h0.trans_lt hrs
  have hsum := hb s hs0.le hs1
  obtain ⟨M, hM⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  have hM' : ∀ i, ‖b i‖ * s ^ i ≤ M := fun i => hM ⟨i, rfl⟩
  have hq : ‖r / s‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hs0]
    exact hrs
  have h2 : Summable fun i : ℕ => (i : ℝ) * (r / s) ^ (i - 1) := by
    have h3 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq)
    rw [← summable_nat_add_iff 1]
    have h4 := (h3.add (summable_geometric_of_norm_lt_one hq))
    refine h4.congr fun i => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (h2.mul_left (M / s))
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h5 := hM' (n + 1)
    rw [Nat.add_sub_cancel]
    have h6 : ‖b (n + 1)‖ ≤ M / s ^ (n + 1) := by rwa [le_div_iff₀ (by positivity)]
    calc ‖b (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) ≤ M / s ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = M / s * (((n + 1 : ℕ) : ℝ) * (r / s) ^ n) := by
        rw [div_pow, pow_succ]
        field_simp

include hb in
private theorem hasDerivAt_series (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (fun t : ℝ => ∑' i, b i * (t : ℂ) ^ i) (∑' i : ℕ, b i * ((i : ℂ) * (t : ℂ) ^ (i - 1))) t := by
  obtain ⟨r, hr0, hr1⟩ := exists_between ht
  have hr : 0 ≤ r := (abs_nonneg t).trans hr0.le
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (i : ℕ) (t : ℝ) => b i * (t : ℂ) ^ i)
    (g' := fun (i : ℕ) (t : ℝ) => b i * ((i : ℂ) * (t : ℂ) ^ (i - 1))) (summable_deriv b hb r hr hr1) isOpen_Ioo
    (isPreconnected_Ioo (a := -r) (b := r)) ?_ ?_ (y₀ := 0) ⟨by linarith [(abs_nonneg t).trans_lt hr0], (abs_nonneg t).trans_lt hr0⟩ ?_ (abs_lt.1 hr0)
  · intro i s _
    have h1 := (((hasDerivAt_id s).ofReal_comp).fun_pow i).const_mul (b i)
    refine h1.congr_deriv ?_
    simp
  · intro i s hs
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    have h2 : |s| ≤ r := (abs_lt.2 hs).le
    gcongr
  · refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
    have h3 : i ≠ 0 := by simpa using hi
    simp [h3]

include hb in
private theorem summable_term (t : ℝ) (ht : |t| < 1) : Summable fun i => b i * (t : ℂ) ^ i := by
  refine Summable.of_norm ((hb |t| (abs_nonneg t) ht).congr fun i => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

include hb in
private theorem summable_term_deriv (t : ℝ) (ht : |t| < 1) : Summable fun i : ℕ => b i * ((i : ℂ) * (t : ℂ) ^ (i - 1)) := by
  refine Summable.of_norm ((summable_deriv b hb |t| (abs_nonneg t) ht).congr fun i => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]

set_option maxHeartbeats 1600000 in
include hb in
/-- The differential equation of the series. -/
private theorem series_ode (z : ℝ) (μ : ℕ) (h1 : b 1 = (2 * (μ : ℂ) + 1) * z * b 0)
    (h2 : ∀ i : ℕ, ((i : ℂ) + 2) * b (i + 2) = (2 * (i : ℂ) + 2 * μ + 3) * z * b (i + 1) - ((i : ℂ) + 2 * μ + 1) * b i) :
    ∀ s : ℝ, |s| < 1 → (∑' i : ℕ, b i * ((i : ℂ) * (s : ℂ) ^ (i - 1))) * (1 - 2 * s * z + (s : ℂ) ^ 2) =
      (2 * (μ : ℂ) + 1) * ((z : ℂ) - s) * ∑' i, b i * (s : ℂ) ^ i := by
  intro s hs
  obtain ⟨F, hF⟩ : ∃ F, F = ∑' i, b i * (s : ℂ) ^ i := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑' i : ℕ, b i * ((i : ℂ) * (s : ℂ) ^ (i - 1)) := ⟨_, rfl⟩
  rw [← hF, ← hD]
  have sF : HasSum (fun i => b i * (s : ℂ) ^ i) F := by
    rw [hF]
    exact (summable_term b hb s hs).hasSum
  have sD : HasSum (fun i : ℕ => b i * ((i : ℂ) * (s : ℂ) ^ (i - 1))) D := by
    rw [hD]
    exact (summable_term_deriv b hb s hs).hasSum
  -- `s D = ∑ i b_i s^i`
  have sD1 : HasSum (fun i : ℕ => (i : ℂ) * b i * (s : ℂ) ^ i) (s * D) := by
    refine (sD.mul_left (s : ℂ)).congr_fun fun i => ?_
    cases i with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  -- the shifted series
  have e1 : HasSum (fun i : ℕ => ((i : ℂ) + 1) * b (i + 1) * (s : ℂ) ^ i) D := by
    have h3 := (hasSum_nat_add_iff' 1).2 sD
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h3
    refine h3.congr_fun fun i => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have e2 : HasSum (fun i : ℕ => ((i : ℂ) + 2) * b (i + 2) * (s : ℂ) ^ (i + 1)) (D - b 1) := by
    have h3 := (hasSum_nat_add_iff' 1).2 e1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] at h3
    refine h3.congr_fun fun i => ?_
    push_cast
    ring
  have e3 : HasSum (fun i : ℕ => (2 * (i : ℂ) + 2 * μ + 1) * z * b i * (s : ℂ) ^ i) (2 * z * (s * D) + (2 * μ + 1) * z * F) := by
    refine ((sD1.mul_left (2 * (z : ℂ))).add (sF.mul_left ((2 * (μ : ℂ) + 1) * z))).congr_fun fun i => ?_
    ring
  have e4 : HasSum (fun i : ℕ => (2 * (i : ℂ) + 2 * μ + 3) * z * b (i + 1) * (s : ℂ) ^ (i + 1))
      (2 * z * (s * D) + (2 * μ + 1) * z * F - (2 * μ + 1) * z * b 0) := by
    have h3 := (hasSum_nat_add_iff' 1).2 e3
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one] at h3
    refine h3.congr_fun fun i => ?_
    push_cast
    ring
  have e5 : HasSum (fun i : ℕ => ((i : ℂ) + 2 * μ + 1) * b i * (s : ℂ) ^ (i + 1)) (s * (s * D) + (2 * μ + 1) * s * F) := by
    refine ((sD1.mul_left (s : ℂ)).add (sF.mul_left ((2 * (μ : ℂ) + 1) * s))).congr_fun fun i => ?_
    rw [pow_succ]
    ring
  have e6 : HasSum (fun i : ℕ => ((i : ℂ) + 2) * b (i + 2) * (s : ℂ) ^ (i + 1))
      (2 * z * (s * D) + (2 * μ + 1) * z * F - (2 * μ + 1) * z * b 0 - (s * (s * D) + (2 * μ + 1) * s * F)) := by
    refine (e4.sub e5).congr_fun fun i => ?_
    rw [h2]
    ring
  have h7 := e2.unique e6
  rw [h1] at h7
  linear_combination h7

include hb in
/-- A power series with the recursion of the Gegenbauer polynomials. -/
theorem series_eq (z : ℝ) (hz : |z| ≤ 1) (μ : ℕ) (h1 : b 1 = (2 * (μ : ℂ) + 1) * z * b 0)
    (h2 : ∀ i : ℕ, ((i : ℂ) + 2) * b (i + 2) = (2 * (i : ℂ) + 2 * μ + 3) * z * b (i + 1) - ((i : ℂ) + 2 * μ + 1) * b i)
    (t : ℝ) (ht : |t| < 1) :
    ∑' i, b i * (t : ℂ) ^ i = b 0 / (((1 - 2 * t * z + t ^ 2) ^ ((μ : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hP : ∀ s : ℝ, |s| < 1 → 0 < 1 - 2 * s * z + s ^ 2 := by
    intro s hs
    have h3 : s * z ≤ |s| := by
      calc s * z ≤ |s * z| := le_abs_self _
        _ = |s| * |z| := abs_mul s z
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg s)
        _ = |s| := mul_one _
    have h4 : 0 < (1 - |s|) ^ 2 := by
      have : 0 < 1 - |s| := by linarith
      positivity
    nlinarith [sq_abs s]
  have hode := series_ode b hb z μ h1 h2
  -- the product with the power of the denominator is constant
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun s : ℝ => (∑' i, b i * (s : ℂ) ^ i) * (((1 - 2 * s * z + s ^ 2) ^ ((μ : ℝ) + 1 / 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hGd : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G 0 s := by
    intro s hs
    have hs' : |s| < 1 := abs_lt.2 hs
    have hp := hP s hs'
    have h3 : HasDerivAt (fun s : ℝ => 1 - 2 * s * z + s ^ 2) (-(2 * z) + 2 * s) s := by
      have h4 := ((((hasDerivAt_id s).const_mul 2).mul_const z).const_sub 1).add ((hasDerivAt_id s).pow 2)
      refine h4.congr_deriv ?_
      simp
    have h4 := (h3.rpow_const (p := (μ : ℝ) + 1 / 2) (Or.inl hp.ne')).ofReal_comp
    have h5 := (hasDerivAt_series b hb s hs').mul h4
    rw [hG]
    refine h5.congr_deriv ?_
    have h6 : (1 - 2 * s * z + s ^ 2) ^ ((μ : ℝ) + 1 / 2) = (1 - 2 * s * z + s ^ 2) ^ ((μ : ℝ) + 1 / 2 - 1) * (1 - 2 * s * z + s ^ 2) := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [h6]
    have h7 := hode s hs'
    push_cast
    push_cast at h7
    linear_combination (((1 - 2 * s * z + s ^ 2) ^ ((μ : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) * h7
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1)) (f := G)
    (fun s hs => (hGd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hGd s hs).deriv) (abs_lt.1 ht)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  rw [hG] at hconst
  have h8 : ∑' i, b i * ((0 : ℝ) : ℂ) ^ i = b 0 := by
    rw [tsum_eq_single 0 fun i hi => by simp [hi]]
    simp
  simp only [h8] at hconst
  rw [eq_div_iff, hconst]
  · simp
  · exact_mod_cast (Real.rpow_pos_of_pos (hP t ht) _).ne'

end PowerSeries

end MaxwellCapacity.HarmRec
