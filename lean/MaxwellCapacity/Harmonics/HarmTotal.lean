/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.SphereInt

/-! The solid harmonics are total in `L²` of the unit sphere. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat ComplexConjugate

namespace MaxwellCapacity

private instance sphereMeasure_finite : IsFiniteMeasure sphereMeasure :=
  ⟨by simp [sphereMeasure_univ]⟩

/-- The azimuthal factor is `u^m` for nonnegative orders and `v^|m|`
for negative orders, where `u = x + iy` and `v = x - iy`. -/
private noncomputable def azimuthFactor (m : ℤ)
    (θ : Metric.sphere (0 : E3) 1) : ℂ :=
  if 0 ≤ m then
    (((θ : E3) 0 : ℂ) + I * ((θ : E3) 1 : ℂ)) ^ m.natAbs
  else
    (((θ : E3) 0 : ℂ) - I * ((θ : E3) 1 : ℂ)) ^ m.natAbs

/-- A moment against an azimuthal factor and a power of the vertical coordinate. -/
private noncomputable def azimuthMoment (f : Lp ℂ 2 sphereMeasure)
    (m : ℤ) (i : ℕ) : ℂ :=
  ∫ θ : Metric.sphere (0 : E3) 1,
    (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ i) * f θ ∂sphereMeasure

/-- A continuous function on the sphere can be paired integrably with an
`L²` function, by compactness and Hölder's inequality. -/
private theorem integrable_continuous_mul_lp
    (g : Metric.sphere (0 : E3) 1 → ℂ)
    (hg : Continuous g)
    (f : Lp ℂ 2 sphereMeasure) :
    Integrable
      (fun θ : Metric.sphere (0 : E3) 1 => g θ * f θ)
      sphereMeasure := by
  have hgc : HasCompactSupport g := by
    exact isClosed_closure.isCompact
  have hgLp : MemLp g (2 : ENNReal) sphereMeasure :=
    hg.memLp_of_hasCompactSupport hgc
  exact hgLp.integrable_mul (Lp.memLp f)

section FourierAux

open intervalIntegral

private theorem two_pi_complex_ne_zero :
    2 * (Real.pi : ℂ) ≠ 0 := by
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

/-- Integrating an integer Fourier mode over one period selects the
constant mode. -/
private theorem integral_fourier_mode (k : ℤ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      cexp (I * (k : ℂ) * (α : ℂ))) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const, Algebra.smul_def,
      Complex.ofReal_mul]
  · rw [if_neg hk]
    have hkC : (k : ℂ) ≠ 0 := by
      exact_mod_cast hk
    have hc : I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero hkC
    have hend :
        cexp ((I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg :
          (I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast <;> ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [integral_exp_mul_complex hc, hend]
    simp

/-- The normalized integral pairing of two Fourier modes. -/
private theorem integral_fourier_modes (k m : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        cexp (-(I * (k : ℂ) * (α : ℂ))) *
          cexp (I * (m : ℂ) * (α : ℂ))) =
      if k = m then (1 : ℂ) else 0 := by
  classical
  have heq (α : ℝ) :
      cexp (-(I * (k : ℂ) * (α : ℂ))) *
          cexp (I * (m : ℂ) * (α : ℂ)) =
        cexp (I * ((m - k : ℤ) : ℂ) * (α : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast <;> ring
  simp_rw [heq]
  rw [integral_fourier_mode]
  by_cases hkm : k = m
  · subst m
    simp only [sub_self, if_pos rfl]
    simpa using (inv_mul_cancel₀ two_pi_complex_ne_zero)
  · have hsub : m - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkm)
    simp [hsub, hkm]

/-- The harmonic of degree zero is the constant function one. -/
private theorem harm_zero_zero (x : E3) :
    harm 0 0 x = 1 := by
  have hint :
      (∫ α in (0 : ℝ)..(2 * Real.pi), (1 : ℂ)) =
        2 * (Real.pi : ℂ) := by
    simpa using integral_fourier_mode 0
  simp [harm, deg, hint, one_div, two_pi_complex_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  field_simp [hpi] <;> ring

end FourierAux

/-- The normalization in the definition of a harmonic never vanishes. -/
private theorem harm_normalization_ne_zero (m : ℤ) (i : ℕ) :
    (√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) ≠
      0 := by
  have hn :
      0 < (2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! :=
    Nat.mul_pos
      (Nat.mul_pos (by omega) (Nat.factorial_pos i))
      (Nat.factorial_pos (i + 2 * m.natAbs))
  have hr :
      (0 : ℝ) <
        (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) := by
    exact_mod_cast hn
  have hs :
      √(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) ≠
        (0 : ℝ) :=
    ne_of_gt (Real.sqrt_pos.2 hr)
  exact_mod_cast hs

/-- The Fourier coefficient in a harmonic, before its positive
normalization factor is applied. -/
private noncomputable def harmFourierCoeff (m : ℤ) (i : ℕ) (x : E3) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi),
    cdot (waveVec 1 1 α) x ^ (deg m i) / ((deg m i)! : ℂ) *
      cexp (-(I * m * α))

/-- On the unit sphere `(x + iy)(x - iy) = 1 - z²`. -/
private theorem sphere_horizontal (θ : Metric.sphere (0 : E3) 1) :
    (((θ : E3) 0 : ℂ) + I * ((θ : E3) 1 : ℂ)) *
        (((θ : E3) 0 : ℂ) - I * ((θ : E3) 1 : ℂ)) =
      1 - ((θ : E3) 2 : ℂ) ^ 2 := by
  have hnorm : ‖(θ : E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hs :
      ((θ : E3) 0) ^ 2 + ((θ : E3) 1) ^ 2 +
        ((θ : E3) 2) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : E3)
    simp [hnorm, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] at h
    nlinarith [h]
  have hsC :
      ((θ : E3) 0 : ℂ) ^ 2 + ((θ : E3) 1 : ℂ) ^ 2 +
        ((θ : E3) 2 : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun r : ℝ => (r : ℂ)) hs
  linear_combination hsC - (((θ : E3) 1 : ℂ) ^ 2) * Complex.I_sq

/-! ### The Fourier coefficients of a power of `z + A e^{iα} + B e^{-iα}`

They satisfy a three-term recursion in the exponent. If `A B = (z² - 1)/4`, the coefficient of
order `n ≥ 0` is `A^n` times a real polynomial in `z`, and that of order `-n` is `B^n` times the
same polynomial. All contributions to the top coefficient are positive. -/

/-- The `m`-th Fourier coefficient of `(z + A e^{iα} + B e^{-iα})^l`. -/
private noncomputable def fourierPow (A B z : ℂ) (l : ℕ) (m : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi),
    (z + A * cexp (I * α) + B * cexp (-(I * α))) ^ l * cexp (-(I * m * α))

private theorem fourierPow_zero (A B z : ℂ) (m : ℤ) :
    fourierPow A B z 0 m = if m = 0 then 1 else 0 := by
  have h := integral_fourier_modes m 0
  simpa [fourierPow] using h

private theorem fourierPow_succ (A B z : ℂ) (l : ℕ) (m : ℤ) :
    fourierPow A B z (l + 1) m =
      z * fourierPow A B z l m + A * fourierPow A B z l (m - 1) +
        B * fourierPow A B z l (m + 1) := by
  have hcont (k : ℤ) : Continuous (fun α : ℝ =>
      (z + A * cexp (I * α) + B * cexp (-(I * α))) ^ l * cexp (-(I * k * α))) := by
    fun_prop
  have hpoint (α : ℝ) :
      (z + A * cexp (I * α) + B * cexp (-(I * α))) ^ (l + 1) * cexp (-(I * m * α)) =
        z * ((z + A * cexp (I * α) + B * cexp (-(I * α))) ^ l * cexp (-(I * m * α))) +
        A * ((z + A * cexp (I * α) + B * cexp (-(I * α))) ^ l *
          cexp (-(I * ((m - 1 : ℤ) : ℂ) * α))) +
        B * ((z + A * cexp (I * α) + B * cexp (-(I * α))) ^ l *
          cexp (-(I * ((m + 1 : ℤ) : ℂ) * α))) := by
    have h1 : cexp (-(I * ((m - 1 : ℤ) : ℂ) * α)) =
        cexp (-(I * m * α)) * cexp (I * α) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : cexp (-(I * ((m + 1 : ℤ) : ℂ) * α)) =
        cexp (-(I * m * α)) * cexp (-(I * α)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    ring
  unfold fourierPow
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  · exact ((hcont m).const_mul z).intervalIntegrable _ _
  · exact ((hcont (m - 1)).const_mul A).intervalIntegrable _ _
  · exact (((hcont m).const_mul z).add ((hcont (m - 1)).const_mul A)).intervalIntegrable _ _
  · exact ((hcont (m + 1)).const_mul B).intervalIntegrable _ _

/-- The polynomials in the vertical coordinate, given by the three-term recursion. -/
private noncomputable def azPoly : ℕ → ℕ → Polynomial ℝ
  | 0, n => if n = 0 then 1 else 0
  | l + 1, 0 => Polynomial.X * azPoly l 0 +
      Polynomial.C (1 / 2) * (Polynomial.X * (Polynomial.X * azPoly l 1) - azPoly l 1)
  | l + 1, n + 1 => Polynomial.X * azPoly l (n + 1) + azPoly l n +
      Polynomial.C (1 / 4) *
        (Polynomial.X * (Polynomial.X * azPoly l (n + 2)) - azPoly l (n + 2))

private theorem fourierPow_eq (A B : ℂ) (z : ℝ) (hAB : A * B = ((z : ℂ) ^ 2 - 1) / 4) (l : ℕ) :
    ∀ n : ℕ,
      fourierPow A B z l (n : ℤ) = A ^ n * (((azPoly l n).eval z : ℝ) : ℂ) ∧
      fourierPow A B z l (-(n : ℤ)) = B ^ n * (((azPoly l n).eval z : ℝ) : ℂ) := by
  induction l with
  | zero =>
      intro n
      by_cases hn : n = 0
      · subst n
        simp [fourierPow_zero, azPoly]
      · simp [fourierPow_zero, azPoly, hn]
  | succ l ih =>
      intro n
      cases n with
      | zero =>
          have h0 := (ih 0).1
          have hp := (ih 1).1
          have hm := (ih 1).2
          simp only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, one_mul] at h0 hp hm
          have key : fourierPow A B z (l + 1) 0 =
              (((azPoly (l + 1) 0).eval z : ℝ) : ℂ) := by
            rw [fourierPow_succ, zero_sub, zero_add, h0, hp, hm]
            simp only [azPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            push_cast
            linear_combination (2 * (((azPoly l 1).eval z : ℝ) : ℂ)) * hAB
          simp [key]
      | succ n =>
          have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
          have e2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
          have e3 : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
          have e4 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
          constructor
          · rw [fourierPow_succ, e1, e2, (ih (n + 1)).1, (ih n).1, (ih (n + 2)).1]
            simp only [azPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            push_cast
            linear_combination (A ^ (n + 1) * (((azPoly l (n + 2)).eval z : ℝ) : ℂ)) * hAB
          · rw [fourierPow_succ, e3, e4, (ih (n + 1)).2, (ih n).2, (ih (n + 2)).2]
            simp only [azPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            push_cast
            linear_combination (B ^ (n + 1) * (((azPoly l (n + 2)).eval z : ℝ) : ℂ)) * hAB

/-- The part of the recursion with the factor `z² - 1` has degree one higher, and its top
coefficient is not negative. -/
private theorem quad_coeff (cc : ℝ) (hcc : 0 < cc) (q : Polynomial ℝ) (l n : ℕ)
    (hq : ∀ k, (l < n + 1 + k → q.coeff k = 0) ∧ (l = n + 1 + k → 0 < q.coeff k)) (k : ℕ) :
    (l + 1 < n + k → (Polynomial.C cc *
      (Polynomial.X * (Polynomial.X * q) - q)).coeff k = 0) ∧
    (l + 1 = n + k → 0 ≤ (Polynomial.C cc *
      (Polynomial.X * (Polynomial.X * q) - q)).coeff k) := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  match k with
  | 0 =>
      rw [Polynomial.coeff_X_mul_zero]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [(hq 0).1 (by omega)] <;> simp
  | 1 =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [(hq 1).1 (by omega)] <;> simp
  | k + 2 =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [(hq (k + 2)).1 (by omega), (hq k).1 (by omega)]
        simp
      · rw [(hq (k + 2)).1 (by omega), sub_zero]
        exact (mul_pos hcc ((hq k).2 (by omega))).le

/-- `azPoly l n` has degree at most `l - n` (it is zero for `l < n`), and its coefficient of
degree `l - n` is positive. -/
private theorem azPoly_coeff (l : ℕ) :
    ∀ n k : ℕ, (l < n + k → (azPoly l n).coeff k = 0) ∧
      (l = n + k → 0 < (azPoly l n).coeff k) := by
  induction l with
  | zero =>
      intro n k
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hn : n = 0
        · have hk : k ≠ 0 := by omega
          simp [azPoly, hn, Polynomial.coeff_one, hk]
        · simp [azPoly, hn]
      · have hn : n = 0 := by omega
        have hk : k = 0 := by omega
        simp [azPoly, hn, hk]
  | succ l ih =>
      intro n k
      cases n with
      | zero =>
          have hquad := quad_coeff (1 / 2) (by norm_num) (azPoly l 1) l 0
            (fun k => by simpa using ih 1 k) k
          rw [azPoly, Polynomial.coeff_add]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [hquad.1 h, Polynomial.coeff_X_mul, (ih 0 j).1 (by omega), add_zero]
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [Polynomial.coeff_X_mul]
            exact add_pos_of_pos_of_nonneg ((ih 0 j).2 (by omega)) (hquad.2 h)
      | succ n =>
          have hquad := quad_coeff (1 / 4) (by norm_num) (azPoly l (n + 2)) l (n + 1)
            (fun k => ih (n + 2) k) k
          rw [azPoly, Polynomial.coeff_add, Polynomial.coeff_add]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [hquad.1 h, (ih n k).1 (by omega), add_zero, add_zero]
            cases k with
            | zero => exact Polynomial.coeff_X_mul_zero _
            | succ j =>
                rw [Polynomial.coeff_X_mul]
                exact (ih (n + 1) j).1 (by omega)
          · refine add_pos_of_pos_of_nonneg
              (add_pos_of_nonneg_of_pos ?_ ((ih n k).2 (by omega))) (hquad.2 h)
            cases k with
            | zero => exact (Polynomial.coeff_X_mul_zero _).ge
            | succ j =>
                rw [Polynomial.coeff_X_mul]
                exact ((ih (n + 1) j).2 (by omega)).le

/-- The linear form of the null vector in the variables `u = x + iy`, `v = x - iy`, `z`. -/
private theorem cdot_waveVec_exp (α : ℝ) (x : E3) :
    cdot (waveVec 1 1 α) x =
      (x 2 : ℂ) + I / 2 * ((x 0 : ℂ) - I * (x 1 : ℂ)) * cexp (I * α) +
        I / 2 * ((x 0 : ℂ) + I * (x 1 : ℂ)) * cexp (-(I * α)) := by
  have h1 : cexp (I * α) = Complex.cos α + Complex.sin α * I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h2 : cexp (-(I * α)) = Complex.cos α - Complex.sin α * I := by
    rw [show -(I * (α : ℂ)) = (-(α : ℂ)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  simp only [cdot, waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_cos, Complex.ofReal_sin]
  linear_combination (I * (x 1 : ℂ) * Complex.sin α) * Complex.I_sq

private theorem harmFourierCoeff_eq_fourierPow (m : ℤ) (i : ℕ) (x : E3) :
    harmFourierCoeff m i x =
      fourierPow (I / 2 * ((x 0 : ℂ) - I * (x 1 : ℂ))) (I / 2 * ((x 0 : ℂ) + I * (x 1 : ℂ)))
        (x 2 : ℂ) (deg m i) m / ((deg m i)! : ℂ) := by
  unfold harmFourierCoeff fourierPow
  have hpoint (α : ℝ) :
      cdot (waveVec 1 1 α) x ^ (deg m i) / ((deg m i)! : ℂ) * cexp (-(I * m * α)) =
        ((deg m i)! : ℂ)⁻¹ *
          (((x 2 : ℂ) + I / 2 * ((x 0 : ℂ) - I * (x 1 : ℂ)) * cexp (I * α) +
            I / 2 * ((x 0 : ℂ) + I * (x 1 : ℂ)) * cexp (-(I * α))) ^ (deg m i) *
              cexp (-(I * m * α))) := by
    rw [cdot_waveVec_exp]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The Fourier coefficient on the sphere, with one polynomial in the vertical coordinate. -/
private theorem conj_harmFourierCoeff (m : ℤ) (i : ℕ) (θ : Metric.sphere (0 : E3) 1) :
    conj (harmFourierCoeff m i (θ : E3)) =
      (-I / 2) ^ m.natAbs / ((deg m i)! : ℂ) *
        (azimuthFactor m θ *
          (((azPoly (deg m i) m.natAbs).eval ((θ : E3) 2) : ℝ) : ℂ)) := by
  have hAB : (I / 2 * (((θ : E3) 0 : ℂ) - I * ((θ : E3) 1 : ℂ))) *
      (I / 2 * (((θ : E3) 0 : ℂ) + I * ((θ : E3) 1 : ℂ))) =
        (((θ : E3) 2 : ℂ) ^ 2 - 1) / 4 := by
    linear_combination (I ^ 2 / 4) * sphere_horizontal θ +
      ((1 - ((θ : E3) 2 : ℂ) ^ 2) / 4) * Complex.I_sq
  have hF := fourierPow_eq _ _ _ hAB (deg m i) m.natAbs
  rw [harmFourierCoeff_eq_fourierPow]
  unfold azimuthFactor
  by_cases hm : 0 ≤ m
  · have hcast : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg hm
    have h := hF.1
    rw [hcast] at h
    rw [h, if_pos hm]
    simp only [map_div₀, map_mul, map_pow, map_sub, Complex.conj_I, Complex.conj_ofReal,
      map_natCast, map_ofNat, mul_pow]
    ring
  · have hcast : -((m.natAbs : ℕ) : ℤ) = m := by omega
    have h := hF.2
    rw [hcast] at h
    rw [h, if_neg hm]
    simp only [map_div₀, map_mul, map_pow, map_add, Complex.conj_I, Complex.conj_ofReal,
      map_natCast, map_ofNat, mul_pow]
    ring

/-- The remaining positive-degree Fourier expansion. The normalization
and the degree-zero case are handled separately. -/
private theorem harmFourierCoeff_triangular_of_deg_pos
    (m : ℤ) (i : ℕ) (_hdeg : 0 < deg m i) :
    ∃ a : ℕ → ℂ, a i ≠ 0 ∧
      ∀ θ : Metric.sphere (0 : E3) 1,
        conj (harmFourierCoeff m i (θ : E3)) =
          ∑ j ∈ Finset.range (i + 1),
            a j * (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ j) := by
  have hcoeff := azPoly_coeff (deg m i) m.natAbs
  have hnat : (azPoly (deg m i) m.natAbs).natDegree < i + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      (fun k hk => (hcoeff k).1 (by unfold deg; omega)))
  have hconst : (-I / 2) ^ m.natAbs / ((deg m i)! : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero _)
  have htop : (((azPoly (deg m i) m.natAbs).coeff i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ((hcoeff i).2 (by unfold deg; omega)).ne'
  refine ⟨fun j => (-I / 2) ^ m.natAbs / ((deg m i)! : ℂ) *
    (((azPoly (deg m i) m.natAbs).coeff j : ℝ) : ℂ), mul_ne_zero hconst htop, ?_⟩
  intro θ
  rw [conj_harmFourierCoeff, Polynomial.eval_eq_sum_range' hnat]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The pointwise algebraic statement needed from the Fourier expansion.
No integration against an `L²` function is involved in this statement. -/
private theorem harm_triangular_pointwise (m : ℤ) (i : ℕ) :
    ∃ a : ℕ → ℂ, a i ≠ 0 ∧
      ∀ θ : Metric.sphere (0 : E3) 1,
        conj (harm m i (θ : E3)) =
          ∑ j ∈ Finset.range (i + 1),
            a j * (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ j) := by
  by_cases hdeg : deg m i = 0
  · have hi : i = 0 := by
      unfold deg at hdeg
      omega
    have hm : m = 0 := by
      have habs : m.natAbs = 0 := by
        unfold deg at hdeg
        omega
      exact Int.natAbs_eq_zero.mp habs
    subst i
    subst m
    refine ⟨fun _ => 1, one_ne_zero, ?_⟩
    intro θ
    simp [harm_zero_zero, azimuthFactor]
  · obtain ⟨a, ha, hpoint⟩ :=
      harmFourierCoeff_triangular_of_deg_pos m i (Nat.pos_of_ne_zero hdeg)
    let c : ℂ :=
      (√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ)
    have hc0 : c ≠ 0 := harm_normalization_ne_zero m i
    have hc : conj c ≠ 0 := by
      intro hz
      apply hc0
      simpa using congrArg (fun z : ℂ => conj z) hz
    refine ⟨fun j => conj c * a j, mul_ne_zero hc ha, ?_⟩
    intro θ
    have hharm :
        harm m i (θ : E3) = c * harmFourierCoeff m i (θ : E3) := rfl
    rw [hharm, map_mul, hpoint θ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mul_assoc]

/-- Fourier expansion of the harmonic, followed by `uv = 1 - z²`, gives
a triangular identity for its integral against any square-integrable function.

The coefficients depend only on the harmonic indices, and the diagonal
coefficient is nonzero. -/
private theorem harm_triangular_integrals (m : ℤ) (i : ℕ) :
    ∃ a : ℕ → ℂ, a i ≠ 0 ∧
      ∀ f : Lp ℂ 2 sphereMeasure,
        (∫ θ : Metric.sphere (0 : E3) 1,
          conj (harm m i (θ : E3)) * f θ ∂sphereMeasure) =
          ∑ j ∈ Finset.range (i + 1), a j * azimuthMoment f m j := by
  obtain ⟨a, ha, hpoint⟩ := harm_triangular_pointwise m i
  refine ⟨a, ha, ?_⟩
  intro f
  have hg (j : ℕ) :
      Continuous
        (fun θ : Metric.sphere (0 : E3) 1 =>
          a j * (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ j)) := by
    unfold azimuthFactor
    split_ifs <;> fun_prop
  calc
    (∫ θ : Metric.sphere (0 : E3) 1,
        conj (harm m i (θ : E3)) * f θ ∂sphereMeasure) =
        ∫ θ : Metric.sphere (0 : E3) 1,
          ∑ j ∈ Finset.range (i + 1),
            (a j * (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ j)) *
              f θ ∂sphereMeasure := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [hpoint θ, Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (i + 1),
        ∫ θ : Metric.sphere (0 : E3) 1,
          (a j * (azimuthFactor m θ * ((θ : E3) 2 : ℂ) ^ j)) *
            f θ ∂sphereMeasure := by
      exact integral_finset_sum _ (fun j _ =>
        integrable_continuous_mul_lp _ (hg j) f)
    _ = ∑ j ∈ Finset.range (i + 1), a j * azimuthMoment f m j := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold azimuthMoment
      simp_rw [mul_assoc]
      rw [integral_const_mul]

/-- Strong induction in the vertical degree inverts the triangular moment
identities. This step does not require an explicit formula for their coefficients. -/
private theorem azimuth_moments_vanish (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ (m : ℤ) (i : ℕ),
      ∫ θ : Metric.sphere (0 : E3) 1,
        conj (harm m i (θ : E3)) * f θ ∂sphereMeasure = 0)
    (m : ℤ) (i : ℕ) :
    azimuthMoment f m i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
      obtain ⟨a, ha, htri⟩ := harm_triangular_integrals m i
      have hsum :
          (∑ j ∈ Finset.range (i + 1), a j * azimuthMoment f m j) = 0 := by
        rw [← htri f]
        exact hf m i
      have hlow :
          (∑ j ∈ Finset.range i, a j * azimuthMoment f m j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ih j (Finset.mem_range.mp hj), mul_zero]
      rw [Finset.sum_range_succ, hlow, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left ha

private noncomputable def sphereU
    (θ : Metric.sphere (0 : E3) 1) : ℂ :=
  ((θ : E3) 0 : ℂ) + I * ((θ : E3) 1 : ℂ)

private noncomputable def sphereV
    (θ : Metric.sphere (0 : E3) 1) : ℂ :=
  ((θ : E3) 0 : ℂ) - I * ((θ : E3) 1 : ℂ)

private noncomputable def sphereZ
    (θ : Metric.sphere (0 : E3) 1) : ℂ :=
  ((θ : E3) 2 : ℂ)

private theorem continuous_sphereU : Continuous sphereU := by
  unfold sphereU
  fun_prop

private theorem continuous_sphereV : Continuous sphereV := by
  unfold sphereV
  fun_prop

private theorem continuous_sphereZ : Continuous sphereZ := by
  unfold sphereZ
  fun_prop

private theorem continuous_azimuthFactor (m : ℤ) :
    Continuous (azimuthFactor m) := by
  unfold azimuthFactor
  split_ifs <;> fun_prop

private theorem azimuthFactor_nat (m : ℕ)
    (θ : Metric.sphere (0 : E3) 1) :
    azimuthFactor (m : ℤ) θ = sphereU θ ^ m := by
  simp [azimuthFactor, sphereU]

private theorem azimuthFactor_neg_nat (m : ℕ)
    (θ : Metric.sphere (0 : E3) 1) :
    azimuthFactor (-(m : ℤ)) θ = sphereV θ ^ m := by
  by_cases hm : m = 0
  · subst m
    simp [azimuthFactor]
  · have hm' : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
    simp [azimuthFactor, hm', sphereV, hm]

/-- The sphere relation in complex horizontal coordinates. -/
private theorem sphere_uv (θ : Metric.sphere (0 : E3) 1) :
    sphereU θ * sphereV θ = 1 - sphereZ θ ^ 2 := by
  have hnorm : ‖(θ : E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hs :
      ((θ : E3) 0) ^ 2 + ((θ : E3) 1) ^ 2 +
        ((θ : E3) 2) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : E3)
    simp [hnorm, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] at h
    nlinarith [h]
  have hsC :
      ((θ : E3) 0 : ℂ) ^ 2 + ((θ : E3) 1 : ℂ) ^ 2 +
        ((θ : E3) 2 : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun r : ℝ => (r : ℂ)) hs
  dsimp only [sphereU, sphereV, sphereZ]
  linear_combination hsC - (((θ : E3) 1 : ℂ) ^ 2) * Complex.I_sq

/-- The algebraic span of the functions whose moments are already known. -/
private noncomputable def azimuthSpan :
    Submodule ℂ (Metric.sphere (0 : E3) 1 → ℂ) :=
  Submodule.span ℂ
    (Set.range (fun mi : ℤ × ℕ =>
      fun θ : Metric.sphere (0 : E3) 1 =>
        azimuthFactor mi.1 θ * sphereZ θ ^ mi.2))

private theorem azimuth_monomial_mem (m : ℤ) (i : ℕ) :
    (fun θ : Metric.sphere (0 : E3) 1 =>
      azimuthFactor m θ * sphereZ θ ^ i) ∈ azimuthSpan := by
  unfold azimuthSpan
  exact Submodule.subset_span ⟨(m, i), rfl⟩

/-- Removing one `u` and one `v` produces two lower horizontal monomials. -/
private theorem uvz_monomial_step (a b c : ℕ) :
    (fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ (a + 1) * sphereV θ ^ (b + 1) * sphereZ θ ^ c) =
    (fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) -
    (fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ (c + 2)) := by
  funext θ
  change
    sphereU θ ^ (a + 1) * sphereV θ ^ (b + 1) * sphereZ θ ^ c =
      sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c -
        sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ (c + 2)
  calc
    sphereU θ ^ (a + 1) * sphereV θ ^ (b + 1) * sphereZ θ ^ c =
        (sphereU θ ^ a * sphereV θ ^ b) *
          (sphereU θ * sphereV θ) * sphereZ θ ^ c := by
            simp only [pow_succ]
            ring
    _ = (sphereU θ ^ a * sphereV θ ^ b) *
          (1 - sphereZ θ ^ 2) * sphereZ θ ^ c := by
            rw [sphere_uv]
    _ = sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c -
          sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ (c + 2) := by
            simp only [pow_add]
            ring

/-- Every `u,v,z` monomial lies in the azimuthal span. This is the
algebraic reduction and requires no integration identities. -/
private theorem uvz_monomial_mem_azimuthSpan (a b c : ℕ) :
    (fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) ∈ azimuthSpan := by
  induction a generalizing b c with
  | zero =>
      simpa only [azimuthFactor_neg_nat, pow_zero, one_mul] using
        (azimuth_monomial_mem (-(b : ℤ)) c)
  | succ a ih =>
      cases b with
      | zero =>
          simpa only [azimuthFactor_nat, pow_zero, mul_one] using
            (azimuth_monomial_mem ((a + 1 : ℕ) : ℤ) c)
      | succ b =>
          change
            (fun θ : Metric.sphere (0 : E3) 1 =>
              sphereU θ ^ (a + 1) * sphereV θ ^ (b + 1) *
                sphereZ θ ^ c) ∈ azimuthSpan
          rw [uvz_monomial_step a b c]
          exact azimuthSpan.sub_mem (ih b c) (ih b (c + 2))

/-- Continuity and vanishing of the integral pairing extend from a set of
continuous generators to its algebraic span. Integrability is retained
explicitly when using additivity of the integral. -/
private theorem continuous_pairing_span
    (S : Set (Metric.sphere (0 : E3) 1 → ℂ))
    (hS : ∀ g ∈ S, Continuous g)
    (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ g ∈ S,
      ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure = 0)
    {g : Metric.sphere (0 : E3) 1 → ℂ}
    (hg : g ∈ Submodule.span ℂ S) :
    Continuous g ∧
      (∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) = 0 := by
  let K : Submodule ℂ (Metric.sphere (0 : E3) 1 → ℂ) :=
    { carrier := {g | Continuous g ∧
        (∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) = 0}
      zero_mem' := by
        constructor
        · exact continuous_const
        · simp
      add_mem' := by
        intro g h hg hh
        refine ⟨hg.1.add hh.1, ?_⟩
        change
          (∫ θ : Metric.sphere (0 : E3) 1,
            (g θ + h θ) * f θ ∂sphereMeasure) = 0
        simp_rw [add_mul]
        rw [integral_add
          (integrable_continuous_mul_lp g hg.1 f)
          (integrable_continuous_mul_lp h hh.1 f)]
        rw [hg.2, hh.2, add_zero]
      smul_mem' := by
        intro c g hg
        refine ⟨?_, ?_⟩
        · change Continuous
            (fun θ : Metric.sphere (0 : E3) 1 => c * g θ)
          exact continuous_const.mul hg.1
        · change
            (∫ θ : Metric.sphere (0 : E3) 1,
              (c * g θ) * f θ ∂sphereMeasure) = 0
          simp_rw [mul_assoc]
          rw [integral_const_mul, hg.2, mul_zero] }
  have hSK : S ⊆ K := by
    intro g hg
    exact ⟨hS g hg, hf g hg⟩
  have hspan : Submodule.span ℂ S ≤ K :=
    Submodule.span_le.mpr hSK
  exact hspan hg

/-- The coordinate monomials, considered first as ordinary functions. -/
private noncomputable def uvzMonomials :
    Set (Metric.sphere (0 : E3) 1 → ℂ) :=
  Set.range (fun abc : ℕ × ℕ × ℕ =>
    fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ abc.1 * sphereV θ ^ abc.2.1 * sphereZ θ ^ abc.2.2)

/-- Continuous functions whose underlying functions are in the algebraic
span of the coordinate monomials. -/
private noncomputable def uvzContinuousSpan :
    Submodule ℂ C(Metric.sphere (0 : E3) 1, ℂ) :=
  { carrier := {g |
      (g : Metric.sphere (0 : E3) 1 → ℂ) ∈
        Submodule.span ℂ uvzMonomials}
    zero_mem' := by
      change (0 : Metric.sphere (0 : E3) 1 → ℂ) ∈
        Submodule.span ℂ uvzMonomials
      exact Submodule.zero_mem _
    add_mem' := by
      intro g h hg hh
      change
        ((g : Metric.sphere (0 : E3) 1 → ℂ) +
          (h : Metric.sphere (0 : E3) 1 → ℂ)) ∈
          Submodule.span ℂ uvzMonomials
      exact Submodule.add_mem _ hg hh
    smul_mem' := by
      intro c g hg
      change
        (c • (g : Metric.sphere (0 : E3) 1 → ℂ)) ∈
          Submodule.span ℂ uvzMonomials
      exact Submodule.smul_mem _ c hg }

private theorem uvz_monomial_mem_span (a b c : ℕ) :
    (fun θ : Metric.sphere (0 : E3) 1 =>
      sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) ∈
        Submodule.span ℂ uvzMonomials := by
  exact Submodule.subset_span ⟨(a, b, c), rfl⟩

/-- Multiplication by a fixed function preserves the span if it does so
on each monomial generator. -/
private theorem uvz_span_mul_of_generators
    (g : Metric.sphere (0 : E3) 1 → ℂ)
    (hg : ∀ h ∈ uvzMonomials,
      g * h ∈ Submodule.span ℂ uvzMonomials)
    {h : Metric.sphere (0 : E3) 1 → ℂ}
    (hh : h ∈ Submodule.span ℂ uvzMonomials) :
    g * h ∈ Submodule.span ℂ uvzMonomials := by
  let K : Submodule ℂ (Metric.sphere (0 : E3) 1 → ℂ) :=
    { carrier := {h | g * h ∈ Submodule.span ℂ uvzMonomials}
      zero_mem' := by
        change g * 0 ∈ Submodule.span ℂ uvzMonomials
        rw [mul_zero]
        exact Submodule.zero_mem _
      add_mem' := by
        intro h k hh hk
        change g * (h + k) ∈ Submodule.span ℂ uvzMonomials
        rw [mul_add]
        exact Submodule.add_mem _ hh hk
      smul_mem' := by
        intro c h hh
        change g * (c • h) ∈ Submodule.span ℂ uvzMonomials
        have heq : g * (c • h) = c • (g * h) := by
          funext θ
          change g θ * (c * h θ) = c * (g θ * h θ)
          ring
        rw [heq]
        exact Submodule.smul_mem _ c hh }
  have hle : Submodule.span ℂ uvzMonomials ≤ K :=
    Submodule.span_le.mpr hg
  exact hle hh

/-- Products of two functions in the monomial span stay in the span. -/
private theorem uvz_span_mul
    {g h : Metric.sphere (0 : E3) 1 → ℂ}
    (hg : g ∈ Submodule.span ℂ uvzMonomials)
    (hh : h ∈ Submodule.span ℂ uvzMonomials) :
    g * h ∈ Submodule.span ℂ uvzMonomials := by
  have hmono : ∀ g ∈ uvzMonomials, ∀ h ∈ uvzMonomials,
      g * h ∈ Submodule.span ℂ uvzMonomials := by
    rintro g ⟨⟨a, b, c⟩, rfl⟩ h ⟨⟨d, e, k⟩, rfl⟩
    have heq :
        (fun θ : Metric.sphere (0 : E3) 1 =>
          sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) *
        (fun θ : Metric.sphere (0 : E3) 1 =>
          sphereU θ ^ d * sphereV θ ^ e * sphereZ θ ^ k) =
        (fun θ : Metric.sphere (0 : E3) 1 =>
          sphereU θ ^ (a + d) * sphereV θ ^ (b + e) *
            sphereZ θ ^ (c + k)) := by
      funext θ
      simp only [Pi.mul_apply, pow_add]
      ring
    rw [heq]
    exact uvz_monomial_mem_span (a + d) (b + e) (c + k)
  have hright : ∀ k ∈ uvzMonomials,
      k * h ∈ Submodule.span ℂ uvzMonomials := by
    intro k hk
    exact uvz_span_mul_of_generators k (hmono k hk) hh
  have hswap : h * g ∈ Submodule.span ℂ uvzMonomials :=
    uvz_span_mul_of_generators h (by
      intro k hk
      rw [mul_comm]
      exact hright k hk) hg
  simpa only [mul_comm] using hswap

/-- Complex conjugation exchanges the horizontal coordinates, so preserves
the span of their monomials. -/
private theorem uvz_span_star
    {g : Metric.sphere (0 : E3) 1 → ℂ}
    (hg : g ∈ Submodule.span ℂ uvzMonomials) :
    star g ∈ Submodule.span ℂ uvzMonomials := by
  have hU (θ : Metric.sphere (0 : E3) 1) :
      star (sphereU θ) = sphereV θ := by
    change conj (sphereU θ) = sphereV θ
    apply Complex.ext <;> simp [sphereU, sphereV]
  have hV (θ : Metric.sphere (0 : E3) 1) :
      star (sphereV θ) = sphereU θ := by
    have h := congrArg (fun z : ℂ => star z) (hU θ)
    simpa only [star_star] using h.symm
  have hZ (θ : Metric.sphere (0 : E3) 1) :
      star (sphereZ θ) = sphereZ θ := by
    simp [sphereZ]
  let K : Submodule ℂ (Metric.sphere (0 : E3) 1 → ℂ) :=
    { carrier := {g | star g ∈ Submodule.span ℂ uvzMonomials}
      zero_mem' := by
        change star (0 : Metric.sphere (0 : E3) 1 → ℂ) ∈
          Submodule.span ℂ uvzMonomials
        simpa only [star_zero] using
          (Submodule.zero_mem (Submodule.span ℂ uvzMonomials))
      add_mem' := by
        intro g h hg hh
        change star (g + h) ∈ Submodule.span ℂ uvzMonomials
        rw [star_add]
        exact Submodule.add_mem _ hg hh
      smul_mem' := by
        intro c g hg
        change star (c • g) ∈ Submodule.span ℂ uvzMonomials
        simpa only [star_smul] using
          (Submodule.smul_mem (Submodule.span ℂ uvzMonomials) (star c) hg) }
  have hgen : uvzMonomials ⊆ K := by
    rintro g ⟨⟨a, b, c⟩, rfl⟩
    change
      star (fun θ : Metric.sphere (0 : E3) 1 =>
        sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) ∈
          Submodule.span ℂ uvzMonomials
    have heq :
        star (fun θ : Metric.sphere (0 : E3) 1 =>
          sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) =
        (fun θ : Metric.sphere (0 : E3) 1 =>
          sphereU θ ^ b * sphereV θ ^ a * sphereZ θ ^ c) := by
      funext θ
      change
        star (sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) =
          sphereU θ ^ b * sphereV θ ^ a * sphereZ θ ^ c
      simp only [star_mul, star_pow, hU θ, hV θ, hZ θ]
      ring
    rw [heq]
    exact uvz_monomial_mem_span b a c
  have hle : Submodule.span ℂ uvzMonomials ≤ K :=
    Submodule.span_le.mpr hgen
  exact hle hg

/-- The purely uniform-density part of Stone-Weierstrass. The monomial
span is a separating star subalgebra: conjugation exchanges `u` and `v`
and fixes `z`. -/
private theorem uvzContinuousSpan_dense :
    Dense
      (uvzContinuousSpan :
        Set C(Metric.sphere (0 : E3) 1, ℂ)) := by
  have hone :
      (1 : C(Metric.sphere (0 : E3) 1, ℂ)) ∈ uvzContinuousSpan := by
    change (fun _ : Metric.sphere (0 : E3) 1 => (1 : ℂ)) ∈
      Submodule.span ℂ uvzMonomials
    simpa only [pow_zero, one_mul] using
      (uvz_monomial_mem_span 0 0 0)
  let A : StarSubalgebra ℂ C(Metric.sphere (0 : E3) 1, ℂ) :=
    { carrier := (uvzContinuousSpan :
        Set C(Metric.sphere (0 : E3) 1, ℂ))
      zero_mem' := uvzContinuousSpan.zero_mem
      add_mem' := by
        intro g h hg hh
        exact uvzContinuousSpan.add_mem hg hh
      one_mem' := hone
      mul_mem' := by
        intro g h hg hh
        change
          ((g : Metric.sphere (0 : E3) 1 → ℂ) *
            (h : Metric.sphere (0 : E3) 1 → ℂ)) ∈
              Submodule.span ℂ uvzMonomials
        exact uvz_span_mul hg hh
      algebraMap_mem' := by
        intro c
        rw [Algebra.algebraMap_eq_smul_one]
        exact uvzContinuousSpan.smul_mem c hone
      star_mem' := by
        intro g hg
        change star (g : Metric.sphere (0 : E3) 1 → ℂ) ∈
          Submodule.span ℂ uvzMonomials
        exact uvz_span_star hg }
  let U : C(Metric.sphere (0 : E3) 1, ℂ) :=
    ⟨sphereU, continuous_sphereU⟩
  let Z : C(Metric.sphere (0 : E3) 1, ℂ) :=
    ⟨sphereZ, continuous_sphereZ⟩
  have hU : U ∈ A := by
    change sphereU ∈ Submodule.span ℂ uvzMonomials
    simpa only [pow_one, pow_zero, mul_one] using
      (uvz_monomial_mem_span 1 0 0)
  have hZ : Z ∈ A := by
    change sphereZ ∈ Submodule.span ℂ uvzMonomials
    simpa only [pow_one, pow_zero, one_mul] using
      (uvz_monomial_mem_span 0 0 1)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_cases hu : sphereU x = sphereU y
    · have hz : sphereZ x ≠ sphereZ y := by
        intro hz
        apply hxy
        apply Subtype.ext
        ext j
        fin_cases j
        · simpa [sphereU, Complex.mul_re, Complex.mul_im] using
            congrArg Complex.re hu
        · simpa [sphereU, Complex.mul_re, Complex.mul_im] using
            congrArg Complex.im hu
        · simpa [sphereZ] using congrArg Complex.re hz
      exact ⟨_, ⟨Z, hZ, rfl⟩, hz⟩
    · exact ⟨_, ⟨U, hU, rfl⟩, hu⟩
  have hclosure :
      A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      A hsep
  apply dense_iff_closure_eq.mpr
  change
    (A.topologicalClosure :
      Set C(Metric.sphere (0 : E3) 1, ℂ)) =
    ((⊤ : StarSubalgebra ℂ C(Metric.sphere (0 : E3) 1, ℂ)) :
      Set C(Metric.sphere (0 : E3) 1, ℂ))
  exact congrArg
    (fun B : StarSubalgebra ℂ C(Metric.sphere (0 : E3) 1, ℂ) =>
      (B : Set C(Metric.sphere (0 : E3) 1, ℂ))) hclosure

/-- Express the bilinear integral pairing using the Hilbert-space inner
product, conjugating the continuous test function first. -/
private theorem continuousMap_pairing_eq_inner
    (g : C(Metric.sphere (0 : E3) 1, ℂ))
    (f : Lp ℂ 2 sphereMeasure) :
    (∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) =
      inner ℂ (ContinuousMap.toLp 2 sphereMeasure ℂ (star g)) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ENNReal))
      sphereMeasure (star g)] with θ hθ
  rw [hθ]
  simp [RCLike.inner_apply, mul_comm]

/-- Pairing with a fixed `L²` function is continuous for the uniform
topology on continuous functions. -/
private theorem continuous_continuousMap_pairing
    (f : Lp ℂ 2 sphereMeasure) :
    Continuous
      (fun g : C(Metric.sphere (0 : E3) 1, ℂ) =>
        ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) := by
  have hc :
      Continuous
        (fun g : C(Metric.sphere (0 : E3) 1, ℂ) =>
          inner ℂ (ContinuousMap.toLp 2 sphereMeasure ℂ (star g)) f) := by
    exact
      ((ContinuousMap.toLp 2 sphereMeasure ℂ).continuous.comp
        continuous_star).inner continuous_const
  have heq :
      (fun g : C(Metric.sphere (0 : E3) 1, ℂ) =>
        ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) =
      (fun g : C(Metric.sphere (0 : E3) 1, ℂ) =>
        inner ℂ (ContinuousMap.toLp 2 sphereMeasure ℂ (star g)) f) := by
    funext g
    exact continuousMap_pairing_eq_inner g f
  rw [heq]
  exact hc

/-- Continuous test functions suffice, by their density in `L²`. -/
private theorem eq_zero_of_continuous_integrals
    (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ g : C(Metric.sphere (0 : E3) 1, ℂ),
      ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure = 0) :
    f = 0 := by
  have hd :
      DenseRange
        (ContinuousMap.toLp (2 : ENNReal) sphereMeasure ℂ :
          C(Metric.sphere (0 : E3) 1, ℂ) →L[ℂ]
            Lp ℂ 2 sphereMeasure) :=
    ContinuousMap.toLp_denseRange ℂ sphereMeasure ℂ (by norm_num)
  apply hd.eq_zero_of_inner_right ℂ
  intro g
  have h :=
    (continuousMap_pairing_eq_inner (star g) f).symm.trans (hf (star g))
  simpa only [star_star] using h

/-- The remaining density statement, expressed only in terms of the three
explicit continuous coordinate functions. Stone-Weierstrass and density
of continuous functions in `L²` give this implication. -/
private theorem eq_zero_of_uvz_integrals
    (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ a b c : ℕ,
      ∫ θ : Metric.sphere (0 : E3) 1,
        (sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) *
          f θ ∂sphereMeasure = 0) :
    f = 0 := by
  have hS : ∀ g ∈ uvzMonomials, Continuous g := by
    rintro g ⟨⟨a, b, c⟩, rfl⟩
    exact ((continuous_sphereU.pow a).mul
      (continuous_sphereV.pow b)).mul (continuous_sphereZ.pow c)
  have hmono :
      ∀ g ∈ uvzMonomials,
        (∫ θ : Metric.sphere (0 : E3) 1,
          g θ * f θ ∂sphereMeasure) = 0 := by
    rintro g ⟨⟨a, b, c⟩, rfl⟩
    exact hf a b c
  have hspan :
      ∀ g ∈ uvzContinuousSpan,
        (∫ θ : Metric.sphere (0 : E3) 1,
          g θ * f θ ∂sphereMeasure) = 0 := by
    intro g hg
    have hg' :
        (g : Metric.sphere (0 : E3) 1 → ℂ) ∈
          Submodule.span ℂ uvzMonomials := hg
    exact (continuous_pairing_span uvzMonomials hS f hmono hg').2
  have hzero :
      (fun g : C(Metric.sphere (0 : E3) 1, ℂ) =>
        ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure) =
      (fun _ : C(Metric.sphere (0 : E3) 1, ℂ) => (0 : ℂ)) :=
    (continuous_continuousMap_pairing f).ext_on
      uvzContinuousSpan_dense continuous_const hspan
  apply eq_zero_of_continuous_integrals f
  intro g
  exact congrFun hzero g

/-- Analytic density step: continuous generators whose linear span contains
all `u,v,z` monomials suffice to test an `L²` function.

The remaining ingredients are continuity of the integral pairing,
Stone-Weierstrass, and density of continuous functions in `L²`. -/
private theorem eq_zero_of_polynomial_span
    (S : Set (Metric.sphere (0 : E3) 1 → ℂ))
    (hS : ∀ g ∈ S, Continuous g)
    (hpoly : ∀ a b c : ℕ,
      (fun θ : Metric.sphere (0 : E3) 1 =>
        sphereU θ ^ a * sphereV θ ^ b * sphereZ θ ^ c) ∈
          Submodule.span ℂ S)
    (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ g ∈ S,
      ∫ θ : Metric.sphere (0 : E3) 1, g θ * f θ ∂sphereMeasure = 0) :
    f = 0 := by
  apply eq_zero_of_uvz_integrals f
  intro a b c
  exact (continuous_pairing_span S hS f hf (hpoly a b c)).2

/-- The azimuthal monomials are total: reduce coordinate monomials using
`uv = 1 - z²`, then use polynomial density on the sphere and continuous-function
density in `L²`. -/
private theorem eq_zero_of_azimuth_moments (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ (m : ℤ) (i : ℕ), azimuthMoment f m i = 0) :
    f = 0 := by
  let S : Set (Metric.sphere (0 : E3) 1 → ℂ) :=
    Set.range (fun mi : ℤ × ℕ =>
      fun θ : Metric.sphere (0 : E3) 1 =>
        azimuthFactor mi.1 θ * sphereZ θ ^ mi.2)
  refine eq_zero_of_polynomial_span S ?_ ?_ f ?_
  · rintro g ⟨⟨m, i⟩, rfl⟩
    exact (continuous_azimuthFactor m).mul (continuous_sphereZ.pow i)
  · intro a b c
    exact uvz_monomial_mem_azimuthSpan a b c
  · rintro g ⟨⟨m, i⟩, rfl⟩
    exact hf m i

/-- A square-integrable function on the sphere that is orthogonal to all harmonics vanishes. -/
theorem harm_total (f : Lp ℂ 2 sphereMeasure)
    (hf : ∀ (m : ℤ) (i : ℕ), ∫ θ : Metric.sphere (0 : E3) 1, conj (harm m i (θ : E3)) * f θ ∂sphereMeasure = 0) :
    f = 0 := by
  apply eq_zero_of_azimuth_moments f
  intro m i
  exact azimuth_moments_vanish f hf m i

end MaxwellCapacity
