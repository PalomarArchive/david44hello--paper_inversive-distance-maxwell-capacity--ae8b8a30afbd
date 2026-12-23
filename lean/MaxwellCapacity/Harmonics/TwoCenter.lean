/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.RealHarm

/-! The two-center expansion of the Newtonian potential, and its normal derivative. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace MaxwellCapacity

section Helpers

open scoped Nat Real

/-- The null vector `ζ_α = (i cos α, i sin α, 1)` applied to a point. -/
private noncomputable def zc (α : ℝ) (x : E3) : ℂ := cdot (waveVec 1 1 α) x

private lemma zc_eq (α : ℝ) (x : E3) :
    zc α x = ((x 2 : ℝ) : ℂ) + Complex.I * ((x 0 * Real.cos α + x 1 * Real.sin α : ℝ) : ℂ) := by
  simp only [zc, cdot, waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

private lemma zc_sub_smul (α a b : ℝ) (y θ : E3) : zc α (a • y - b • θ) = a * zc α y - b * zc α θ := by
  simp only [zc_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma norm_zc_le (α : ℝ) (x : E3) : ‖zc α x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, zc_eq,
    Complex.normSq_apply, Fin.sum_univ_three]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0 * Real.sin α - x 1 * Real.cos α), Real.sin_sq_add_cos_sq α]

private lemma continuous_zc : Continuous fun p : ℝ × E3 => zc p.1 p.2 := by
  simp only [zc_eq]
  fun_prop

private lemma continuous_zc_left (x : E3) : Continuous fun α : ℝ => zc α x := by
  simp only [zc_eq]
  fun_prop

private lemma continuous_zc_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → E3} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => zc (f x) (g x) := by
  simp only [zc_eq]
  fun_prop

/-- The mean of `(ζ_α · v)^n` over `α`. -/
private noncomputable def meanPow (n : ℕ) (v : E3) : ℂ := (1 / (2 * (π : ℂ))) * ∫ α in (0 : ℝ)..(2 * π), zc α v ^ n

private lemma continuous_meanPow (n : ℕ) : Continuous (meanPow n) := by
  unfold meanPow
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_zc.comp continuous_swap).pow n

private lemma norm_meanPow_le (n : ℕ) (v : E3) : ‖meanPow n v‖ ≤ ‖v‖ ^ n := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (f := fun α => zc α v ^ n)
    (C := ‖v‖ ^ n) (fun α _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_zc_le α v) n)
  have hp := Real.pi_pos
  have h1 : ‖(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) := by
    rw [norm_div, norm_mul, norm_one, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hp.le]
  rw [meanPow, norm_mul, h1]
  rw [sub_zero, abs_of_pos (by positivity)] at h
  calc 1 / (2 * π) * ‖∫ α in (0 : ℝ)..(2 * π), zc α v ^ n‖ ≤ 1 / (2 * π) * (‖v‖ ^ n * (2 * π)) := by gcongr
    _ = ‖v‖ ^ n := by field_simp

private lemma harm_zero_eq (n : ℕ) (v : E3) :
    harm 0 n v = ((√(2 * (n : ℝ) + 1) : ℝ) : ℂ) * meanPow n v := by
  have h1 : √(((2 * n + 1) * n ! * n ! : ℕ) : ℝ) = √(2 * (n : ℝ) + 1) * (n ! : ℝ) := by
    push_cast
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [harm, deg, Int.natAbs_zero, add_zero, mul_zero, Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one, h1, meanPow, zc, intervalIntegral.integral_div]
  push_cast
  field_simp

/-- Laplace's integral, summed. -/
private lemma hasSum_laplace (d : ℝ) (v : E3) (hv : ‖v‖ < d) :
    HasSum (fun n : ℕ => (((d ^ (n + 1))⁻¹ : ℝ) : ℂ) * meanPow n v) ((‖d • axis3 - v‖⁻¹ : ℝ) : ℂ) := by
  have hd : 0 < d := (norm_nonneg v).trans_lt hv
  obtain ⟨R, hR1, hR2⟩ := exists_between hv
  have hR : 0 < R := (norm_nonneg v).trans_lt hR1
  have hx : ‖R⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR]
    exact hR1.le
  have hζ : |R / d| < 1 := by rwa [abs_of_pos (by positivity), div_lt_one hd]
  have h := (harm_generating 0 (R⁻¹ • v) hx (R / d) hζ).mul_left ((d⁻¹ : ℝ) : ℂ)
  have hn : ‖d • axis3 - v‖ = d * √(1 - 2 * (R / d) * (R⁻¹ • v) 2 + (R / d) ^ 2 * ‖R⁻¹ • v‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (d • axis3 - v))]
    nth_rewrite 2 [← Real.sqrt_sq hd.le]
    rw [← Real.sqrt_mul (sq_nonneg d)]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [axis3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, PiLp.single_apply]
    simp
    field_simp
    ring
  convert h using 1
  · funext n
    rw [harm_smul, harm_zero_eq]
    have h3 : ((√(2 * (n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    have h4 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have h5 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [deg, Int.natAbs_zero, add_zero, mul_zero, Nat.choose_self, Nat.cast_one, Real.sqrt_one, one_mul]
    push_cast
    have h6 : ((R : ℂ) / d) ^ n * ((R : ℂ)⁻¹) ^ n = ((d : ℂ) ^ n)⁻¹ := by
      rw [← mul_pow, ← inv_pow]
      congr 1
      field_simp
    calc ((d : ℂ) ^ (n + 1))⁻¹ * meanPow n v = (d : ℂ)⁻¹ * (((R : ℂ) / d) ^ n * ((R : ℂ)⁻¹) ^ n) * meanPow n v := by
          rw [h6, pow_succ, mul_inv]
          ring
      _ = _ := by
          generalize ((R : ℂ) / d) ^ n = u₁
          generalize ((R : ℂ)⁻¹) ^ n = u₂
          field_simp
  · rw [hn]
    simp only [Int.natAbs_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, pow_zero, mul_one, div_one,
      Nat.cast_zero, zero_add, Complex.ofReal_one, one_div]
    rw [Real.sqrt_eq_rpow]
    push_cast
    rw [mul_inv]
    simp

private lemma integrable_sphere {F : Type*} [NormedAddCommGroup F] {f : Metric.sphere (0 : E3) 1 → F}
    (hf : Continuous f) : Integrable f sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma swap_sphere {f : ℝ → Metric.sphere (0 : E3) 1 → ℂ} (hf : Continuous (Function.uncurry f)) :
    ∫ θ, (∫ α in (0 : ℝ)..(2 * π), f α θ) ∂sphereMeasure = ∫ α in (0 : ℝ)..(2 * π), ∫ θ, f α θ ∂sphereMeasure := by
  refine (MeasureTheory.intervalIntegral_integral_swap ?_).symm
  rw [← Measure.restrict_univ (μ := sphereMeasure), Measure.prod_restrict]
  have h : IntegrableOn (Function.uncurry f) (Set.uIcc 0 (2 * π) ×ˢ Set.univ) (volume.prod sphereMeasure) :=
    hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)
  exact h.mono_set (Set.prod_mono Set.uIoc_subset_uIcc subset_rfl)

private lemma integral_cexp_int (n : ℤ) :
    ∫ α in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * n * α) = if n = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.I * n * ((2 * π : ℝ) : ℂ) = n * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma kernel_expand (l μ : ℕ) (α β : ℝ) :
    Complex.exp (-(Complex.I * μ * α)) *
        (2 * (1 - (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ))) ^ l =
      ∑ k ∈ Finset.range (2 * l + 1), ((-1) ^ (l + k) * ((2 * l).choose k : ℂ) *
        Complex.exp (-(Complex.I * ((k : ℂ) - l) * β))) * Complex.exp (Complex.I * (((k : ℤ) - l - μ : ℤ) : ℂ) * α) := by
  have hw : (2 * (1 - (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ))) =
      (-1) * Complex.exp (-(Complex.I * (α - β))) * (-Complex.exp (Complex.I * (α - β)) + 1) ^ 2 := by
    have h1 : (Real.cos α : ℂ) * (Real.cos β : ℂ) + (Real.sin α : ℂ) * (Real.sin β : ℂ) =
        (Complex.exp (Complex.I * (α - β)) + Complex.exp (-(Complex.I * (α - β)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sin, ← Complex.cos_sub, Complex.cos]
      congr 3 <;> ring_nf
    have h2 : Complex.exp (Complex.I * (α - β)) * Complex.exp (-(Complex.I * (α - β))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (-2) * h1 + (Complex.exp (Complex.I * (α - β)) - 2) * h2
  rw [hw, mul_pow, mul_pow, ← pow_mul, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow (Complex.exp _) k, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h3 : Complex.exp (-(Complex.I * μ * α)) * Complex.exp ((l : ℂ) * -(Complex.I * (α - β))) *
      Complex.exp ((k : ℂ) * (Complex.I * (α - β))) =
      Complex.exp (-(Complex.I * ((k : ℂ) - l) * β)) * Complex.exp (Complex.I * (((k : ℤ) - l - μ : ℤ) : ℂ) * α) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [one_pow, pow_add]
  linear_combination ((-1) ^ l * (-1) ^ k * ((2 * l).choose k : ℂ)) * h3

private lemma fourier_kernel (l μ : ℕ) (β : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), Complex.exp (-(Complex.I * μ * α)) *
        (2 * (1 - (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ))) ^ l =
      2 * π * ((-1) ^ μ * ((2 * l).choose (l + μ) : ℂ) * Complex.exp (-(Complex.I * μ * β))) := by
  simp_rw [kernel_expand]
  rw [intervalIntegral.integral_finsetSum fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_cexp_int]
  rw [Finset.sum_eq_single (l + μ)]
  · rw [ite_eq_left (by push_cast; ring)]
    have h1 : ((-1 : ℂ)) ^ (l + (l + μ)) = (-1) ^ μ := by
      rw [← add_assoc, pow_add, ← two_mul, pow_mul]
      simp
    rw [h1]
    push_cast
    rw [add_sub_cancel_left]
    ring
  · intro k _ hk
    rw [ite_eq_right (by omega), mul_zero]
  · intro h
    rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The normalization `√((2l+1) i! (i+2μ)!)`, `l = i + μ`. -/
private noncomputable def nrm (μ i : ℕ) : ℝ := √(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ)

private lemma nrm_pos (μ i : ℕ) : 0 < nrm μ i := Real.sqrt_pos.2 (by positivity)

private lemma nrm_ne_zero (μ i : ℕ) : (nrm μ i : ℂ) ≠ 0 := by exact_mod_cast (nrm_pos μ i).ne'

private lemma nrm_sq_mul_choose (μ i : ℕ) :
    (nrm μ i : ℂ) ^ 2 * ((2 * (i + μ)).choose (i + μ + μ) : ℂ) = ((2 * (i + μ) + 1)! : ℂ) := by
  have h1 : nrm μ i ^ 2 = (((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i + μ + μ ≤ 2 * (i + μ) by omega)
  have h3 : 2 * (i + μ) - (i + μ + μ) = i := by omega
  have h4 : i + μ + μ = i + 2 * μ := by ring
  rw [h3] at h2
  rw [← Complex.ofReal_pow, h1, Nat.factorial_succ, ← h2, h4]
  push_cast
  ring

private lemma harm_eq (μ i : ℕ) (x : E3) :
    harm (μ : ℤ) i x = (nrm μ i : ℂ) / ((i + μ)! : ℂ) * ((1 / (2 * (π : ℂ))) *
      ∫ α in (0 : ℝ)..(2 * π), zc α x ^ (i + μ) * Complex.exp (-(Complex.I * μ * α))) := by
  have h : ∀ α : ℝ, cdot (waveVec 1 1 α) x ^ (i + μ) / ((i + μ)! : ℂ) * Complex.exp (-(Complex.I * μ * α)) =
      ((i + μ)! : ℂ)⁻¹ * (zc α x ^ (i + μ) * Complex.exp (-(Complex.I * μ * α))) := fun α => by
    rw [zc]
    ring
  simp only [harm, deg, Int.natAbs_natCast, Int.cast_natCast, h, intervalIntegral.integral_const_mul, nrm]
  ring

private lemma waveVec_null (α : ℝ) : ∑ i, waveVec 1 1 α i ^ 2 = 0 := by
  have h : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  simp only [waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-1) * h + ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) * Complex.I_sq

private lemma waveVec_dot (α β : ℝ) : ∑ i, waveVec 1 1 α i * waveVec 1 1 β i =
    1 - (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ) := by
  simp only [waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((Real.cos α : ℂ) * (Real.cos β : ℂ) + (Real.sin α : ℂ) * (Real.sin β : ℂ)) * Complex.I_sq

private lemma integral_harm_zc_pow (μ i k : ℕ) (β : ℝ) :
    ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * zc β (θ : E3) ^ k ∂sphereMeasure =
      if k = i + μ then ((i + μ)! : ℂ) * (-1) ^ μ / (nrm μ i : ℂ) * Complex.exp (-(Complex.I * μ * β)) else 0 := by
  have h : ∀ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * zc β (θ : E3) ^ k =
      (nrm μ i : ℂ) / ((i + μ)! : ℂ) * (1 / (2 * (π : ℂ))) * ∫ α in (0 : ℝ)..(2 * π),
        Complex.exp (-(Complex.I * μ * α)) * (zc α (θ : E3) ^ (i + μ) * zc β (θ : E3) ^ k) := fun θ => by
    have h1 : ∀ α : ℝ, Complex.exp (-(Complex.I * μ * α)) * (zc α (θ : E3) ^ (i + μ) * zc β (θ : E3) ^ k) =
        zc α (θ : E3) ^ (i + μ) * Complex.exp (-(Complex.I * μ * α)) * zc β (θ : E3) ^ k := fun α => by ring
    simp_rw [h1, intervalIntegral.integral_mul_const]
    rw [harm_eq]
    ring
  simp_rw [h]
  rw [integral_const_mul, swap_sphere]
  · have h2 : ∀ α : ℝ, ∫ θ : Metric.sphere (0 : E3) 1, Complex.exp (-(Complex.I * μ * α)) *
        (zc α (θ : E3) ^ (i + μ) * zc β (θ : E3) ^ k) ∂sphereMeasure =
        if k = i + μ then ((i + μ)! : ℂ) ^ 2 / ((2 * (i + μ) + 1)! : ℂ) * (Complex.exp (-(Complex.I * μ * α)) *
          (2 * (1 - (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ))) ^ (i + μ)) else 0 := by
      intro α
      rw [integral_const_mul]
      simp only [zc]
      rw [integral_sphere_cdot_pow_mul_cdot_pow _ _ (waveVec_null α) (waveVec_null β), waveVec_dot]
      by_cases hk : k = i + μ
      · rw [ite_eq_left hk, ite_eq_left hk.symm]
        ring
      · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]
    simp_rw [h2]
    by_cases hk : k = i + μ
    · simp only [hk, if_true]
      rw [intervalIntegral.integral_const_mul, fourier_kernel, ← nrm_sq_mul_choose]
      have h3 := nrm_ne_zero μ i
      have h4 : ((i + μ)! : ℂ) ≠ 0 := by exact_mod_cast (i + μ).factorial_ne_zero
      have h5 : ((2 * (i + μ)).choose (i + μ + μ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have h6 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    · simp only [hk, if_false, intervalIntegral.integral_zero, mul_zero]
  · have h0 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => (p.2 : E3) := by fun_prop
    have h1 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => zc p.1 (p.2 : E3) :=
      continuous_zc_comp continuous_fst h0
    have h2 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => zc β (p.2 : E3) :=
      continuous_zc_comp continuous_const h0
    have h3 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => Complex.exp (-(Complex.I * μ * p.1)) := by
      fun_prop
    exact h3.mul ((h1.pow (i + μ)).mul (h2.pow k))

private lemma zc_eq_exp (α : ℝ) (y : E3) :
    zc α y = (y 2 : ℂ) + (Complex.I * y 0 + y 1) / 2 * Complex.exp (Complex.I * α) +
      (Complex.I * y 0 - y 1) / 2 * Complex.exp (-(Complex.I * α)) := by
  rw [zc_eq]
  push_cast
  rw [Complex.cos, Complex.sin, neg_mul, mul_comm (α : ℂ) Complex.I]
  linear_combination ((y 1 : ℂ) * (Complex.exp (-(Complex.I * α)) - Complex.exp (Complex.I * α)) / 2) * Complex.I_sq

private lemma integral_zc_pow_exp (y : E3) (l : ℕ) : ∀ m : ℤ, (l : ℤ) < |m| →
    ∫ α in (0 : ℝ)..(2 * π), zc α y ^ l * Complex.exp (-(Complex.I * m * α)) = 0 := by
  induction l with
  | zero =>
    intro m hm
    have h := integral_cexp_int (-m)
    have hm' : m ≠ 0 := by
      rintro rfl
      simp at hm
    rw [ite_eq_right (by simpa using hm')] at h
    rw [← h]
    congr 1
    funext α
    rw [pow_zero, one_mul]
    congr 1
    push_cast
    ring
  | succ l ih =>
    intro m hm
    have h : ∀ α : ℝ, zc α y ^ (l + 1) * Complex.exp (-(Complex.I * m * α)) =
        (y 2 : ℂ) * (zc α y ^ l * Complex.exp (-(Complex.I * m * α))) +
        (Complex.I * y 0 + y 1) / 2 * (zc α y ^ l * Complex.exp (-(Complex.I * ((m - 1 : ℤ) : ℂ) * α))) +
        (Complex.I * y 0 - y 1) / 2 * (zc α y ^ l * Complex.exp (-(Complex.I * ((m + 1 : ℤ) : ℂ) * α))) := by
      intro α
      have h1 : Complex.exp (-(Complex.I * ((m - 1 : ℤ) : ℂ) * α)) =
          Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * m * α)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h2 : Complex.exp (-(Complex.I * ((m + 1 : ℤ) : ℂ) * α)) =
          Complex.exp (-(Complex.I * α)) * Complex.exp (-(Complex.I * m * α)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h1, h2, pow_succ]
      nth_rewrite 2 [zc_eq_exp]
      ring
    have hc : ∀ (c : ℂ) (n : ℤ), IntervalIntegrable
        (fun α : ℝ => c * (zc α y ^ l * Complex.exp (-(Complex.I * n * α)))) volume 0 (2 * π) := fun c n =>
      (continuous_const.mul (((continuous_zc_left y).pow l).mul (by fun_prop))).intervalIntegrable _ _
    simp_rw [h]
    push_cast at hm
    rw [intervalIntegral.integral_add ((hc _ _).add (hc _ _)) (hc _ _), intervalIntegral.integral_add (hc _ _) (hc _ _)]
    simp only [intervalIntegral.integral_const_mul]
    rw [ih m (by omega), ih (m - 1) (by rw [lt_abs] at hm ⊢; omega), ih (m + 1) (by rw [lt_abs] at hm ⊢; omega)]
    simp

private lemma integral_harm_meanPow (a b : ℝ) (y : E3) (μ i n : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * meanPow n (a • y - b • (θ : E3)) ∂sphereMeasure =
      if i + μ ≤ n then (n.choose (i + μ) : ℂ) * (a : ℂ) ^ (n - (i + μ)) * (-b : ℂ) ^ (i + μ) *
        (((i + μ)! : ℂ) * (-1) ^ μ / (nrm μ i : ℂ)) * ((1 / (2 * (π : ℂ))) *
          ∫ α in (0 : ℝ)..(2 * π), zc α y ^ (n - (i + μ)) * Complex.exp (-(Complex.I * μ * α))) else 0 := by
  have h1 : ∀ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * meanPow n (a • y - b • (θ : E3)) =
      (1 / (2 * (π : ℂ))) * ∫ α in (0 : ℝ)..(2 * π), harm (μ : ℤ) i (θ : E3) * zc α (a • y - b • (θ : E3)) ^ n := fun θ => by
    rw [intervalIntegral.integral_const_mul, meanPow]
    ring
  have hh : Continuous fun θ : Metric.sphere (0 : E3) 1 => harm (μ : ℤ) i (θ : E3) :=
    (harm_continuous _ _).comp continuous_subtype_val
  have h2 : ∀ α : ℝ, ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * zc α (a • y - b • (θ : E3)) ^ n ∂sphereMeasure =
      if i + μ ≤ n then (n.choose (i + μ) : ℂ) * (a : ℂ) ^ (n - (i + μ)) * (-b : ℂ) ^ (i + μ) *
        (((i + μ)! : ℂ) * (-1) ^ μ / (nrm μ i : ℂ)) *
          (zc α y ^ (n - (i + μ)) * Complex.exp (-(Complex.I * μ * α))) else 0 := by
    intro α
    have h3 : ∀ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * zc α (a • y - b • (θ : E3)) ^ n =
        ∑ k ∈ Finset.range (n + 1), ((-b : ℂ) ^ k * (a * zc α y) ^ (n - k) * (n.choose k : ℂ)) *
          (harm (μ : ℤ) i (θ : E3) * zc α (θ : E3) ^ k) := fun θ => by
      have h4 : zc α (a • y - b • (θ : E3)) = (-b : ℂ) * zc α (θ : E3) + a * zc α y := by
        rw [zc_sub_smul]
        ring
      rw [h4, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow (-b : ℂ)]
      ring
    simp_rw [h3]
    have hz : Continuous fun θ : Metric.sphere (0 : E3) 1 => zc α (θ : E3) :=
      continuous_zc_comp continuous_const continuous_subtype_val
    rw [integral_finsetSum]
    swap
    · intro k _
      exact integrable_sphere (continuous_const.mul (hh.mul (hz.pow k)))
    simp_rw [integral_const_mul, integral_harm_zc_pow, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs
    · rw [mul_pow]
      ring
    · rfl
  simp_rw [h1]
  rw [integral_const_mul, swap_sphere]
  · simp_rw [h2]
    split_ifs
    · rw [intervalIntegral.integral_const_mul]
      ring
    · simp
  · have h3 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => a • y - b • (p.2 : E3) := by fun_prop
    have h4 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => zc p.1 (a • y - b • (p.2 : E3)) :=
      continuous_zc_comp continuous_fst h3
    have h5 : Continuous fun p : ℝ × Metric.sphere (0 : E3) 1 => harm (μ : ℤ) i (p.2 : E3) := hh.comp continuous_snd
    exact h5.mul (h4.pow n)

private lemma norm_shift_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (y : E3) (hy : ‖y‖ ≤ 1) (θ : Metric.sphere (0 : E3) 1) :
    ‖a • y - b • (θ : E3)‖ ≤ a + b := by
  have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  calc ‖a • y - b • (θ : E3)‖ ≤ ‖a • y‖ + ‖b • (θ : E3)‖ := norm_sub_le _ _
    _ = a * ‖y‖ + b := by
        rw [norm_smul, norm_smul, hθ, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_one]
    _ ≤ a + b := by nlinarith

private lemma norm_lower (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (y : E3) (hy : ‖y‖ ≤ 1)
    (θ : Metric.sphere (0 : E3) 1) : d - a - b ≤ ‖d • axis3 + b • (θ : E3) - a • y‖ := by
  have h1 := norm_shift_le a b ha hb y hy θ
  have h2 := norm_sub_norm_le (d • axis3) (a • y - b • (θ : E3))
  have h3 : ‖d • axis3‖ = d := by
    rw [norm_smul, Real.norm_of_nonneg hd, axis3]
    simp
  rw [h3, sub_sub_eq_add_sub] at h2
  linarith

private lemma continuous_shift (a b d : ℝ) (y : E3) :
    Continuous fun θ : Metric.sphere (0 : E3) 1 => d • axis3 + b • (θ : E3) - a • y :=
  (continuous_const.add (continuous_subtype_val.const_smul b)).sub continuous_const

private lemma continuous_inv_norm (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a + b < d) (y : E3) (hy : ‖y‖ ≤ 1) :
    Continuous fun θ : Metric.sphere (0 : E3) 1 => ‖d • axis3 + b • (θ : E3) - a • y‖⁻¹ :=
  (continuous_shift a b d y).norm.inv₀ fun θ =>
    (lt_of_lt_of_le (by linarith) (norm_lower a b d ha hb (by linarith) y hy θ)).ne'

private lemma hasSum_integral_harm (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a + b < d) (y : E3) (hy : ‖y‖ ≤ 1)
    (μ i : ℕ) :
    HasSum (fun n : ℕ => (((d ^ (n + 1))⁻¹ : ℝ) : ℂ) *
        ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * meanPow n (a • y - b • (θ : E3)) ∂sphereMeasure)
      (∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) *
        ((‖d • axis3 + b • (θ : E3) - a • y‖⁻¹ : ℝ) : ℂ) ∂sphereMeasure) := by
  have hd0 : 0 < d := by linarith
  have hh : Continuous fun θ : Metric.sphere (0 : E3) 1 => harm (μ : ℤ) i (θ : E3) :=
    (harm_continuous _ _).comp continuous_subtype_val
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Metric.sphere (0 : E3) 1)).exists_bound_of_continuousOn hh.continuousOn
  have hm : ∀ n : ℕ, Continuous fun θ : Metric.sphere (0 : E3) 1 => meanPow n (a • y - b • (θ : E3)) := fun n =>
    (continuous_meanPow n).comp (continuous_const.sub (continuous_subtype_val.const_smul b))
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun n _ => C * (d⁻¹ * ((a + b) / d) ^ n)) (fun n => ?_) (fun n => ?_)
    ?_ (integrable_const _) ?_
  · exact (continuous_const.mul (hh.mul (hm n))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ => ?_
    have h1 : ‖meanPow n (a • y - b • (θ : E3))‖ ≤ (a + b) ^ n :=
      (norm_meanPow_le n _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le a b ha hb y hy θ) n)
    have h2 := hC θ (Set.mem_univ θ)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (d ^ (n + 1))⁻¹ * (‖harm (μ : ℤ) i (θ : E3)‖ * ‖meanPow n (a • y - b • (θ : E3))‖)
        ≤ (d ^ (n + 1))⁻¹ * (C * (a + b) ^ n) := by gcongr
      _ = C * (d⁻¹ * ((a + b) / d) ^ n) := by
          rw [div_pow, pow_succ, mul_inv]
          ring
  · refine Filter.Eventually.of_forall fun θ => ?_
    exact ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hd0).2 hd)).mul_left _).mul_left _
  · refine Filter.Eventually.of_forall fun θ => ?_
    have h1 := (hasSum_laplace d (a • y - b • (θ : E3)) ((norm_shift_le a b ha hb y hy θ).trans_lt hd)).mul_left
      (harm (μ : ℤ) i (θ : E3))
    rw [sub_sub_eq_add_sub] at h1
    convert h1 using 1
    funext n
    ring

/-- The coefficient for the order `μ` and the numbers `i`, `p`. -/
private noncomputable def cof (a b d : ℝ) (μ i p : ℕ) : ℝ :=
  (-1) ^ i * (((i + μ + (p + μ))! : ℕ) : ℝ) * b ^ (i + μ) * a ^ (p + μ) /
    (d ^ (i + μ + (p + μ) + 1) * nrm μ i * nrm μ p)

private lemma term_eq (a b d : ℝ) (hd : 0 < d) (y : E3) (μ i p : ℕ) :
    (cof a b d μ i p : ℂ) * harm (μ : ℤ) p y = (((d ^ (p + μ + (i + μ) + 1))⁻¹ : ℝ) : ℂ) *
      ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * meanPow (p + μ + (i + μ)) (a • y - b • (θ : E3)) ∂sphereMeasure := by
  have h1 : ((p + μ + (i + μ)).choose (i + μ) : ℂ) * ((p + μ)! : ℂ) * ((i + μ)! : ℂ) = ((i + μ + (p + μ))! : ℂ) := by
    rw [add_comm (i + μ) (p + μ)]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (p + μ) (i + μ)
  have h2 : (-b : ℂ) ^ (i + μ) * (-1) ^ μ = (-1) ^ i * (b : ℂ) ^ (i + μ) := by
    have h3 : ((-1 : ℂ)) ^ μ * (-1) ^ μ = 1 := by
      rw [← mul_pow]
      simp
    rw [neg_pow, pow_add (-1 : ℂ)]
    linear_combination ((-1) ^ i * (b : ℂ) ^ (i + μ)) * h3
  have h4 : ((p + μ)! : ℂ) ≠ 0 := by exact_mod_cast (p + μ).factorial_ne_zero
  have h5 := nrm_ne_zero μ i
  have h6 := nrm_ne_zero μ p
  have h7 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [integral_harm_meanPow, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, harm_eq, cof]
  generalize (1 / (2 * (π : ℂ))) * ∫ α in (0 : ℝ)..(2 * π), zc α y ^ (p + μ) * Complex.exp (-(Complex.I * μ * α)) = J
  push_cast
  rw [← h1, add_comm (i + μ) (p + μ)]
  calc _ = ((-1) ^ i * (b : ℂ) ^ (i + μ)) * (((p + μ + (i + μ)).choose (i + μ) : ℂ) * ((i + μ)! : ℂ) * (a : ℂ) ^ (p + μ) /
        ((d : ℂ) ^ (p + μ + (i + μ) + 1) * nrm μ i) * J) := by field_simp
    _ = _ := by
        rw [← h2]
        ring

private lemma hasSum_complex (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a + b < d) (y : E3) (hy : ‖y‖ ≤ 1) (μ i : ℕ) :
    HasSum (fun p : ℕ => (cof a b d μ i p : ℂ) * harm (μ : ℤ) p y)
      (∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) *
        ((‖d • axis3 + b • (θ : E3) - a • y‖⁻¹ : ℝ) : ℂ) ∂sphereMeasure) := by
  have hg : Function.Injective fun p : ℕ => p + μ + (i + μ) := fun p q h => by
    simp only at h
    omega
  have h := (hg.hasSum_iff fun n hn => ?_).2 (hasSum_integral_harm a b d ha hb hd y hy μ i)
  · convert h using 1
    funext p
    exact term_eq a b d (by linarith) y μ i p
  · have hn' : n < μ + (i + μ) := by
      by_contra hc
      exact hn ⟨n - (μ + (i + μ)), by simp only; omega⟩
    rw [integral_harm_meanPow]
    split_ifs with hi
    · have h0 := integral_zc_pow_exp y (n - (i + μ)) (μ : ℤ) (by rw [Nat.abs_cast]; omega)
      rw [Int.cast_natCast] at h0
      rw [h0]
      simp
    · simp

/-- The real part or imaginary part that turns `harm |m|` into the real harmonic of order `m`. -/
private noncomputable def partL (m : ℤ) : ℂ →L[ℝ] ℝ :=
  if m = 0 then Complex.reCLM
  else if 0 < m then √2 • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((-Complex.I) ^ m.natAbs))
  else √2 • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((-Complex.I) ^ m.natAbs))

private lemma sharm_eq (j : ℕ) (x : E3) :
    sharm j x = partL (hOrd j) (harm ((hOrd j).natAbs : ℤ) (hNum j) x) := by
  unfold sharm partL
  split_ifs with h1 h2
  · rw [h1]
    rfl
  · rfl
  · rfl

private lemma partL_mul (m : ℤ) (z : ℂ) (r : ℝ) : partL m (z * (r : ℂ)) = partL m z * r := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private lemma twoCenter_hIdx (a b d : ℝ) (i p : ℕ) :
    twoCenter b a d i (hIdx (hOrd i) p) = cof a b d (hOrd i).natAbs (hNum i) p := by
  have h1 : Nat.sqrt (hIdx (hOrd i) p) = p + (hOrd i).natAbs := by
    rw [← hNum_add_natAbs_hOrd, hNum_hIdx, hOrd_hIdx]
  rw [twoCenter, hOrd_hIdx, ite_eq_left rfl, hNum_hIdx, h1, ← hNum_add_natAbs_hOrd i]
  rfl

private lemma twoCenter_scale (a b d β : ℝ) (hb : b ≠ 0) (i j : ℕ) :
    twoCenter β a d i j = (β / b) ^ Nat.sqrt i * twoCenter b a d i j := by
  unfold twoCenter
  split_ifs
  · have h : (β / b) ^ Nat.sqrt i * b ^ Nat.sqrt i = β ^ Nat.sqrt i := by
      rw [← mul_pow, div_mul_cancel₀ _ hb]
    rw [← h]
    ring
  · simp

end Helpers

theorem hasSum_twoCenter (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a + b < d) (i : ℕ) (y : Space3) (hy : ‖y‖ ≤ 1) :
    HasSum (fun j => twoCenter b a d i j * sharm j y)
      (∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + b • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure) := by
  have h1 := (partL (hOrd i)).hasSum (hasSum_complex a b d ha hb hd y hy (hOrd i).natAbs (hNum i))
  have hc : Continuous fun θ : Metric.sphere (0 : E3) 1 => harm ((hOrd i).natAbs : ℤ) (hNum i) (θ : E3) *
      ((‖d • axis3 + b • (θ : E3) - a • y‖⁻¹ : ℝ) : ℂ) :=
    ((harm_continuous _ _).comp continuous_subtype_val).mul
      (Complex.continuous_ofReal.comp (continuous_inv_norm a b d ha hb hd y hy))
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_sphere hc)] at h1
  simp only [partL_mul, ← sharm_eq] at h1
  have hg : Function.Injective (hIdx (hOrd i)) := fun p q h => by
    rw [← hNum_hIdx (hOrd i) p, h, hNum_hIdx]
  refine (hg.hasSum_iff fun j hj => ?_).1 ?_
  · have hne : hOrd i ≠ hOrd j := fun h => hj ⟨hNum j, by rw [h, hIdx_hOrd_hNum]⟩
    rw [twoCenter, ite_eq_right hne, zero_mul]
  · convert h1 using 1
    funext p
    rw [Function.comp_apply, twoCenter_hIdx, sharm_eq, hOrd_hIdx, hNum_hIdx, mul_comm (cof _ _ _ _ _ _ : ℂ), partL_mul, mul_comm]

/-- The derivative of `β ↦ ‖d e₃ + β θ - a y‖⁻¹`. -/
private lemma hasDerivAt_inv_norm (a d β : ℝ) (y θ : Space3) (h0 : d • axis3 + β • θ - a • y ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖d • axis3 + t • θ - a • y‖⁻¹)
      (⟪a • y - (d • axis3 + β • θ), θ⟫_ℝ / ‖a • y - (d • axis3 + β • θ)‖ ^ 3) β := by
  have h1 : HasDerivAt (fun t : ℝ => d • axis3 + t • θ - a • y) θ β := by
    simpa using (((hasDerivAt_id' β).smul_const θ).const_add (d • axis3)).sub_const (a • y)
  have hn : ‖d • axis3 + β • θ - a • y‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h2 := h1.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  have h3 : a • y - (d • axis3 + β • θ) = -(d • axis3 + β • θ - a • y) := by abel
  have h4 := h2.fun_inv hn
  rw [h3, norm_neg, inner_neg_left]
  convert h4 using 1
  field_simp

private lemma hasDerivAt_integral_kernel (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hd : a + b < d) (i : ℕ) (y : Space3)
    (hy : ‖y‖ ≤ 1) :
    HasDerivAt (fun β : ℝ => ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) *
        ‖d • axis3 + β • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure)
      (∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) *
        (⟪a • y - (d • axis3 + b • (θ : Space3)), (θ : Space3)⟫_ℝ / ‖a • y - (d • axis3 + b • (θ : Space3))‖ ^ 3)
          ∂sphereMeasure) b := by
  have hs : Continuous fun θ : Metric.sphere (0 : Space3) 1 => sharm i (θ : Space3) :=
    (continuous_sharm i).comp continuous_subtype_val
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Metric.sphere (0 : Space3) 1)).exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨c, hc1, hc2⟩ := exists_between (show b < d - a by linarith)
  have hδ : 0 < d - a - c := by linarith
  have hlow : ∀ β ∈ Set.Ioo 0 c, ∀ θ : Metric.sphere (0 : Space3) 1,
      d - a - c ≤ ‖d • axis3 + β • (θ : Space3) - a • y‖ := fun β hβ θ =>
    le_trans (by linarith [hβ.2]) (norm_lower a β d ha hβ.1.le (by linarith) y hy θ)
  have hflip : ∀ (β : ℝ) (θ : Metric.sphere (0 : Space3) 1), ‖a • y - (d • axis3 + β • (θ : Space3))‖ =
      ‖d • axis3 + β • (θ : Space3) - a • y‖ := fun β θ => norm_sub_rev _ _
  have hmem : Set.Ioo 0 c ∈ nhds b := Ioo_mem_nhds hb hc1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C * ((d - a - c) ^ 2)⁻¹)
    (F' := fun β (θ : Metric.sphere (0 : Space3) 1) => sharm i (θ : Space3) *
      (⟪a • y - (d • axis3 + β • (θ : Space3)), (θ : Space3)⟫_ℝ / ‖a • y - (d • axis3 + β • (θ : Space3))‖ ^ 3))
    hmem ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [hmem] with β hβ
    exact (hs.mul (continuous_inv_norm a β d ha hβ.1.le (by linarith [hβ.2]) y hy)).aestronglyMeasurable
  · exact integrable_sphere (hs.mul (continuous_inv_norm a b d ha hb.le hd y hy))
  · have h1 : Continuous fun θ : Metric.sphere (0 : Space3) 1 => a • y - (d • axis3 + b • (θ : Space3)) :=
      continuous_const.sub (continuous_const.add (continuous_subtype_val.const_smul b))
    have h2 : ∀ θ : Metric.sphere (0 : Space3) 1, ‖a • y - (d • axis3 + b • (θ : Space3))‖ ^ 3 ≠ 0 := fun θ => by
      rw [hflip]
      exact pow_ne_zero 3 (hδ.trans_le (hlow b ⟨hb, hc1⟩ θ)).ne'
    exact (hs.mul ((h1.inner continuous_subtype_val).div (h1.norm.pow 3) h2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ β hβ => ?_
    have h1 := hlow β hβ θ
    have h2 := hC θ (Set.mem_univ θ)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h2
    have hθ : ‖(θ : Space3)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have h3 := norm_inner_le_norm (𝕜 := ℝ) (a • y - (d • axis3 + β • (θ : Space3))) (θ : Space3)
    rw [hθ, mul_one, hflip] at h3
    have h4 : 0 < ‖d • axis3 + β • (θ : Space3) - a • y‖ := hδ.trans_le h1
    rw [norm_mul, norm_div, norm_pow, norm_norm, hflip]
    refine mul_le_mul h2 ?_ (by positivity) hC0
    calc _ ≤ ‖d • axis3 + β • (θ : Space3) - a • y‖ / ‖d • axis3 + β • (θ : Space3) - a • y‖ ^ 3 := by gcongr
      _ = (‖d • axis3 + β • (θ : Space3) - a • y‖ ^ 2)⁻¹ := by field_simp
      _ ≤ ((d - a - c) ^ 2)⁻¹ := by gcongr
  · refine Filter.Eventually.of_forall fun θ β hβ => ?_
    exact (hasDerivAt_inv_norm a d β y θ (norm_pos_iff.1 (hδ.trans_le (hlow β hβ θ)))).const_mul _

theorem integral_sharm_normal_kernel (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hd : a + b < d) (i : ℕ) (y : Space3) (hy : ‖y‖ ≤ 1) :
    ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) *
        (⟪a • y - (d • axis3 + b • (θ : Space3)), (θ : Space3)⟫_ℝ / ‖a • y - (d • axis3 + b • (θ : Space3))‖ ^ 3) ∂sphereMeasure =
      Nat.sqrt i / b *
        ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + b • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure := by
  have hscale : ∀ β, 0 ≤ β → a + β < d →
      ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + β • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure =
        (β / b) ^ Nat.sqrt i *
          ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + b • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure := by
    intro β hβ hβd
    refine (hasSum_twoCenter a β d ha hβ hβd i y hy).unique ?_
    convert (hasSum_twoCenter a b d ha hb.le hd i y hy).mul_left ((β / b) ^ Nat.sqrt i) using 1
    funext j
    rw [twoCenter_scale a b d β hb.ne', mul_assoc]
  have hD1 : HasDerivAt (fun β : ℝ => ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) *
      ‖d • axis3 + β • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure) (Nat.sqrt i / b *
        ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + b • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure) b := by
    have h := (((hasDerivAt_id' b).div_const b).fun_pow (Nat.sqrt i)).mul_const
      (∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ‖d • axis3 + b • (θ : Space3) - a • y‖⁻¹ ∂sphereMeasure)
    rw [div_self hb.ne', one_pow, mul_one, mul_one_div] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hb (show b < d - a by linarith)] with β hβ
    exact hscale β hβ.1.le (by linarith [hβ.2])
  exact (hasDerivAt_integral_kernel a b d ha hb hd i y hy).unique hD1

end MaxwellCapacity
