/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.WaveDefs

/-! The outgoing Helmholtz kernel as a superposition of plane waves. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat

namespace MaxwellCapacity

/-- Expand a plane wave into its vertical and transverse factors in the exponent. -/
private lemma planeWave_neg_waveVec_exp
    (lam t : ℂ) (α : ℝ) (x : E3) :
    planeWave (-(waveVec lam t α)) x =
      cexp (-(t * (x 2 : ℂ)) -
        I * lam * ((x 0 : ℂ) * (Real.cos α : ℂ) +
          (x 1 : ℂ) * (Real.sin α : ℂ))) := by
  unfold planeWave cdot
  congr 1
  simp [waveVec, Fin.sum_univ_three] <;> ring

private lemma transverse_frequency_le
    (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    √(t ^ 2 + k ^ 2) ≤ t + k := by
  calc
    √(t ^ 2 + k ^ 2) ≤ √((t + k) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg ht hk]
    _ = t + k := Real.sqrt_sq (add_nonneg ht hk)

/-- Away from the evanescent endpoint, division by the transverse frequency is valid. -/
private lemma transverse_frequency_pos
    (k t : ℝ) (ht : 0 < t) :
    0 < √(t ^ 2 + k ^ 2) := by
  apply Real.sqrt_pos.2
  exact add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg k)

private lemma norm_E3_eq_sqrt (x : E3) :
    ‖x‖ = √((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs]

/-- Translating the azimuth does not change an integral over one full period. -/
private lemma periodic_azimuth_integral_sub
    (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), f (α - θ)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f α := by
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub, zero_add, add_zero, sub_eq_add_neg, add_comm] using
    (hf.intervalIntegral_add_eq (-θ) 0)

/-- Polar coordinates for the real transverse phase, including the origin. -/
private lemma transverse_phase_polar
    (a b α : ℝ) :
    a * Real.cos α + b * Real.sin α =
      ‖(a : ℂ) + I * (b : ℂ)‖ *
        Real.cos (α - Complex.arg ((a : ℂ) + I * (b : ℂ))) := by
  let w : ℂ := (a : ℂ) + I * (b : ℂ)
  have hc : ‖w‖ * Real.cos (Complex.arg w) = a := by
    simpa [w] using (Complex.norm_mul_cos_arg w)
  have hs : ‖w‖ * Real.sin (Complex.arg w) = b := by
    simpa [w] using (Complex.norm_mul_sin_arg w)
  change a * Real.cos α + b * Real.sin α =
    ‖w‖ * Real.cos (α - Complex.arg w)
  calc
    a * Real.cos α + b * Real.sin α =
        (‖w‖ * Real.cos (Complex.arg w)) * Real.cos α +
          (‖w‖ * Real.sin (Complex.arg w)) * Real.sin α := by
      rw [hc, hs]
    _ = ‖w‖ * Real.cos (α - Complex.arg w) := by
      rw [Real.cos_sub]
      ring

/-- The scalar-coordinate plane-wave integral. -/
private noncomputable def sommerfeldIntegral (k a b z : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((∫ t in Set.Ioi (0 : ℝ),
          cexp (-((t : ℂ) * (z : ℂ)) -
            I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) *
              ((a : ℂ) * (Real.cos α : ℂ) +
                (b : ℂ) * (Real.sin α : ℂ)))) +
        I * ∫ u in (0 : ℝ)..k,
          cexp (I * (u : ℂ) * (z : ℂ) -
            I * (Real.sqrt (k ^ 2 - u ^ 2) : ℂ) *
              ((a : ℂ) * (Real.cos α : ℂ) +
                (b : ℂ) * (Real.sin α : ℂ))))

/-- The azimuthal integral depends only on the transverse radius. -/
private lemma sommerfeldIntegral_azimuth
    (k a b z : ℝ) :
    sommerfeldIntegral k a b z =
      sommerfeldIntegral k ‖(a : ℂ) + I * (b : ℂ)‖ 0 z := by
  let ρ : ℝ := ‖(a : ℂ) + I * (b : ℂ)‖
  let θ : ℝ := Complex.arg ((a : ℂ) + I * (b : ℂ))
  have hphase (α : ℝ) :
      (a : ℂ) * (Real.cos α : ℂ) +
          (b : ℂ) * (Real.sin α : ℂ) =
        (ρ : ℂ) * (Real.cos (α - θ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul] using
      congrArg (fun s : ℝ => (s : ℂ)) (transverse_phase_polar a b α)
  let F : ℝ → ℂ := fun α =>
    ((∫ t in Set.Ioi (0 : ℝ),
        cexp (-((t : ℂ) * (z : ℂ)) -
          I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) *
            ((ρ : ℂ) * (Real.cos α : ℂ)))) +
      I * ∫ u in (0 : ℝ)..k,
        cexp (I * (u : ℂ) * (z : ℂ) -
          I * (Real.sqrt (k ^ 2 - u ^ 2) : ℂ) *
            ((ρ : ℂ) * (Real.cos α : ℂ))))
  have hperiodic : Function.Periodic F (2 * Real.pi) := by
    intro α
    simp only [F, Real.cos_add_two_pi]
  have hreduce :
      sommerfeldIntegral k a b z =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), F (α - θ) := by
    unfold sommerfeldIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro α hα
    simp only [F, hphase]
  rw [hreduce, periodic_azimuth_integral_sub F hperiodic θ]
  simp only [sommerfeldIntegral, F, ρ, Complex.ofReal_zero, zero_mul, add_zero]

/-- The evanescent integral on the vertical axis. -/
private lemma evanescent_axis_integral
    (z : ℝ) (hz : 0 < z) :
    (∫ t in Set.Ioi (0 : ℝ),
      cexp (-((t : ℂ) * (z : ℂ)))) = 1 / (z : ℂ) := by
  simpa [mul_comm, div_eq_mul_inv] using
    (integral_exp_mul_complex_Ioi
      (a := -(z : ℂ))
      (by simpa using (neg_lt_zero.mpr hz))
      (0 : ℝ))

/-- The propagating integral on the vertical axis. -/
private lemma propagating_axis_integral
    (k z : ℝ) (hz : 0 < z) :
    (∫ u in (0 : ℝ)..k, cexp (I * (u : ℂ) * (z : ℂ))) =
      (cexp (I * (k : ℂ) * (z : ℂ)) - 1) /
        (I * (z : ℂ)) := by
  have hzC : (z : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hz)
  have hc : I * (z : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hzC
  first
  | simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (intervalIntegral.integral_exp_mul_complex
        (a := (0 : ℝ)) (b := k) hc)
  | simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (integral_exp_mul_complex
        (a := (0 : ℝ)) (b := k) hc)

/-- Evaluation of the full integral on the positive vertical axis. -/
private lemma sommerfeldIntegral_axis
    (k z : ℝ) (hz : 0 < z) :
    sommerfeldIntegral k 0 0 z =
      cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ) := by
  have hzC : (z : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hz)
  have hpiC : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt Real.pi_pos)
  have hpi : 2 * (Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) hpiC
  have hsum :
      1 / (z : ℂ) +
          I * ((cexp (I * (k : ℂ) * (z : ℂ)) - 1) /
            (I * (z : ℂ))) =
        cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ) := by
    field_simp [hzC, Complex.I_ne_zero] <;> ring
  simp only [sommerfeldIntegral, Complex.ofReal_zero, zero_mul,
    mul_zero, add_zero, sub_zero]
  rw [evanescent_axis_integral z hz, propagating_axis_integral k z hz,
    hsum, intervalIntegral.integral_const]
  simp only [sub_zero, Algebra.smul_def]
  change
    (1 / (2 * (Real.pi : ℂ))) *
      (((2 * Real.pi : ℝ) : ℂ) *
        (cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ))) =
      cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ)
  rw [Complex.ofReal_mul]
  change
    (1 / (2 * (Real.pi : ℂ))) *
      ((2 * (Real.pi : ℂ)) *
        (cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ))) =
      cexp (I * (k : ℂ) * (z : ℂ)) / (z : ℂ)
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]

/-- The algebraic part of the evanescent flux identity.

Here `c` and `s` stand for the cosine and sine of the azimuth.
The two products are `V₁ ∂ₜS` and `V₂ ∂αS`. -/
private lemma evanescent_rotation_flux
    (lam t ρ z c s : ℂ)
    (hlam : lam ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    (I * lam * c) * (-z - I * (t / lam) * ρ * c) +
        (-I * (t / lam) * s) * (I * lam * ρ * s) =
      -I * lam * z * c + ρ * t := by
  calc
    (I * lam * c) * (-z - I * (t / lam) * ρ * c) +
        (-I * (t / lam) * s) * (I * lam * ρ * s) =
        -I * lam * z * c + t * ρ * (c ^ 2 + s ^ 2) := by
      field_simp [hlam] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    _ = -I * lam * z * c + ρ * t := by
      rw [hcs]
      ring

/-- The algebraic part of the propagating flux identity after `u = k cos γ`.

Here `cγ`, `sγ` are the trigonometric factors in `γ`, and `cα`, `sα`
are those in the azimuth. -/
private lemma propagating_rotation_flux
    (k ρ z cγ sγ cα sα : ℂ)
    (hcs : cα ^ 2 + sα ^ 2 = 1) :
    (sγ * cα) * (-I * k * sγ * z - I * k * cγ * ρ * cα) +
        (-cγ * sα) * (I * k * sγ * ρ * sα) =
      sγ * (-I * k * sγ * z * cα - I * k * cγ * ρ) := by
  calc
    (sγ * cα) * (-I * k * sγ * z - I * k * cγ * ρ * cα) +
        (-cγ * sα) * (I * k * sγ * ρ * sα) =
        sγ * (-I * k * sγ * z * cα -
          I * k * cγ * ρ * (cα ^ 2 + sα ^ 2)) := by
      ring
    _ = sγ * (-I * k * sγ * z * cα - I * k * cγ * ρ) := by
      rw [hcs]
      ring

/-- The elementary derivative shared by the two meridional kernels. -/
private lemma hasDerivAt_meridional_exponential
    (A B : ℂ) (β : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        cexp (A * (Real.cos θ : ℂ) + B * (Real.sin θ : ℂ)))
      ((-A * (Real.sin β : ℂ) + B * (Real.cos β : ℂ)) *
        cexp (A * (Real.cos β : ℂ) + B * (Real.sin β : ℂ))) β := by
  have hc :
      HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ))
        (-(Real.sin β : ℂ)) β := by
    simpa only [Complex.ofReal_neg] using
      (Real.hasDerivAt_cos β).ofReal_comp
  have hs :
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ))
        (Real.cos β : ℂ) β := by
    exact (Real.hasDerivAt_sin β).ofReal_comp
  have hphase :
      HasDerivAt
        (fun θ : ℝ =>
          A * (Real.cos θ : ℂ) + B * (Real.sin θ : ℂ))
        (A * (-(Real.sin β : ℂ)) + B * (Real.cos β : ℂ)) β :=
    (hc.const_mul A).add (hs.const_mul B)
  convert hphase.cexp using 1 <;> ring

/-- The smooth propagating kernel after the cosine substitution. -/
private noncomputable def propagatingAngularKernel
    (k ρ z γ α : ℝ) : ℂ :=
  cexp (I * (k : ℂ) * (Real.cos γ : ℂ) * (z : ℂ) -
    I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
      (Real.cos α : ℂ))

/-- The substitution `u = k cos γ` removes the propagating square root. -/
private lemma propagating_cosine_substitution
    (k ρ z α : ℝ) (hk : 0 ≤ k) :
    (∫ u in (0 : ℝ)..k,
      cexp (I * (u : ℂ) * (z : ℂ) -
        I * (Real.sqrt (k ^ 2 - u ^ 2) : ℂ) *
          (ρ : ℂ) * (Real.cos α : ℂ))) =
      ∫ γ in (0 : ℝ)..(Real.pi / 2),
        (k : ℂ) * (Real.sin γ : ℂ) *
          propagatingAngularKernel k ρ z γ α := by
  let F : ℝ → ℂ := fun u =>
    cexp (I * (u : ℂ) * (z : ℂ) -
      I * (Real.sqrt (k ^ 2 - u ^ 2) : ℂ) *
        (ρ : ℂ) * (Real.cos α : ℂ))
  let G : ℝ → ℂ := fun γ =>
    (k : ℂ) * (Real.sin γ : ℂ) *
      propagatingAngularKernel k ρ z γ α
  change (∫ u in (0 : ℝ)..k, F u) =
    ∫ γ in (0 : ℝ)..(Real.pi / 2), G γ
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hd (γ : ℝ) :
      HasDerivAt (fun θ : ℝ => k * Real.cos θ)
        (-(k * Real.sin γ)) γ := by
    convert (Real.hasDerivAt_cos γ).const_mul k using 1 <;> ring
  have hdcont : Continuous (fun γ : ℝ => -(k * Real.sin γ)) := by
    fun_prop
  have hsub :
      (∫ γ in (0 : ℝ)..(Real.pi / 2),
        (-(k * Real.sin γ)) • F (k * Real.cos γ)) =
        ∫ u in k..(0 : ℝ), F u := by
    simpa only [Function.comp_apply, Real.cos_zero,
      Real.cos_pi_div_two, mul_one, mul_zero] using
      (intervalIntegral.integral_deriv_smul_comp
        (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun γ _ => hd γ) hdcont.continuousOn hF)
  have hroot (γ : ℝ)
      (hγ : γ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2)) :
      Real.sqrt (k ^ 2 - (k * Real.cos γ) ^ 2) =
        k * Real.sin γ := by
    have hγ' : γ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      simpa only [Set.uIcc_of_le
        (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hγ
    have hs : 0 ≤ Real.sin γ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hγ'.1
        (by linarith [hγ'.2, Real.pi_pos])
    have hsq :
        k ^ 2 - (k * Real.cos γ) ^ 2 =
          (k * Real.sin γ) ^ 2 := by
      calc
        k ^ 2 - (k * Real.cos γ) ^ 2 =
            k ^ 2 * (1 - Real.cos γ ^ 2) := by ring
        _ = (k * Real.sin γ) ^ 2 := by
          rw [show 1 - Real.cos γ ^ 2 = Real.sin γ ^ 2 by
            nlinarith [Real.sin_sq_add_cos_sq γ]]
          ring
    rw [hsq, Real.sqrt_sq (mul_nonneg hk hs)]
  have htransform :
      (∫ γ in (0 : ℝ)..(Real.pi / 2),
        (-(k * Real.sin γ)) • F (k * Real.cos γ)) =
        -(∫ γ in (0 : ℝ)..(Real.pi / 2), G γ) := by
    calc
      (∫ γ in (0 : ℝ)..(Real.pi / 2),
          (-(k * Real.sin γ)) • F (k * Real.cos γ)) =
          ∫ γ in (0 : ℝ)..(Real.pi / 2), -G γ := by
        apply intervalIntegral.integral_congr
        intro γ hγ
        dsimp only [F, G]
        rw [hroot γ hγ]
        simp [Algebra.smul_def, propagatingAngularKernel, mul_assoc]
      _ = -(∫ γ in (0 : ℝ)..(Real.pi / 2), G γ) := by
        rw [intervalIntegral.integral_neg]
  have hreverse :
      (∫ u in k..(0 : ℝ), F u) =
        -(∫ u in (0 : ℝ)..k, F u) := by
    rw [intervalIntegral.integral_symm]
  rw [htransform, hreverse] at hsub
  exact (neg_inj.mp hsub).symm

private lemma hasDerivAt_propagatingAngularKernel_gamma
    (k ρ z γ α : ℝ) :
    HasDerivAt
      (fun θ : ℝ => propagatingAngularKernel k ρ z θ α)
      ((-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) -
          I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
            (Real.cos α : ℂ)) *
        propagatingAngularKernel k ρ z γ α) γ := by
  have hc :
      HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ))
        (-(Real.sin γ : ℂ)) γ := by
    simpa only [Complex.ofReal_neg] using
      (Real.hasDerivAt_cos γ).ofReal_comp
  have hs :
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ))
        (Real.cos γ : ℂ) γ :=
    (Real.hasDerivAt_sin γ).ofReal_comp
  have hphase :
      HasDerivAt
        (fun θ : ℝ =>
          I * (k : ℂ) * (Real.cos θ : ℂ) * (z : ℂ) -
            I * (k : ℂ) * (Real.sin θ : ℂ) * (ρ : ℂ) *
              (Real.cos α : ℂ))
        (I * (k : ℂ) * (-(Real.sin γ : ℂ)) * (z : ℂ) -
          I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
            (Real.cos α : ℂ)) γ :=
    ((hc.const_mul (I * (k : ℂ))).mul_const (z : ℂ)).sub
      (((hs.const_mul (I * (k : ℂ))).mul_const (ρ : ℂ)).mul_const
        (Real.cos α : ℂ))
  dsimp only [propagatingAngularKernel]
  convert hphase.cexp using 1 <;> ring

private lemma hasDerivAt_propagatingAngularKernel_alpha
    (k ρ z γ α : ℝ) :
    HasDerivAt
      (fun θ : ℝ => propagatingAngularKernel k ρ z γ θ)
      ((I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
          (Real.sin α : ℂ)) *
        propagatingAngularKernel k ρ z γ α) α := by
  have hc :
      HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ))
        (-(Real.sin α : ℂ)) α := by
    simpa only [Complex.ofReal_neg] using
      (Real.hasDerivAt_cos α).ofReal_comp
  have hphase :
      HasDerivAt
        (fun θ : ℝ =>
          I * (k : ℂ) * (Real.cos γ : ℂ) * (z : ℂ) -
            I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
              (Real.cos θ : ℂ))
        (0 -
          (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ)) *
            (-(Real.sin α : ℂ))) α :=
    (hasDerivAt_const α
      (I * (k : ℂ) * (Real.cos γ : ℂ) * (z : ℂ))).sub
      (hc.const_mul
        (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ)))
  dsimp only [propagatingAngularKernel]
  convert hphase.cexp using 1 <;> ring

/-- The derivative of the flux through a constant-`γ` boundary. -/
private lemma hasDerivAt_propagating_gamma_flux
    (k ρ z γ α : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        (Real.sin θ : ℂ) * (Real.cos α : ℂ) *
          propagatingAngularKernel k ρ z θ α)
      (((Real.cos γ : ℂ) * (Real.cos α : ℂ) +
          ((Real.sin γ : ℂ) * (Real.cos α : ℂ)) *
            (-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) -
              I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
                (Real.cos α : ℂ))) *
        propagatingAngularKernel k ρ z γ α) γ := by
  have hs :
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ))
        (Real.cos γ : ℂ) γ :=
    (Real.hasDerivAt_sin γ).ofReal_comp
  convert
    ((hs.mul_const (Real.cos α : ℂ)).mul
      (hasDerivAt_propagatingAngularKernel_gamma k ρ z γ α))
    using 1 <;> ring

/-- The derivative of the flux through a constant-azimuth boundary. -/
private lemma hasDerivAt_propagating_alpha_flux
    (k ρ z γ α : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        -(Real.cos γ : ℂ) * (Real.sin θ : ℂ) *
          propagatingAngularKernel k ρ z γ θ)
      ((-(Real.cos γ : ℂ) * (Real.cos α : ℂ) +
          (-(Real.cos γ : ℂ) * (Real.sin α : ℂ)) *
            (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
              (Real.sin α : ℂ))) *
        propagatingAngularKernel k ρ z γ α) α := by
  have hs :
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ))
        (Real.cos α : ℂ) α :=
    (Real.hasDerivAt_sin α).ofReal_comp
  convert
    ((hs.const_mul (-(Real.cos γ : ℂ))).mul
      (hasDerivAt_propagatingAngularKernel_alpha k ρ z γ α))
    using 1 <;> ring

/-- The propagating rotation field is the divergence of the two angular fluxes. -/
private lemma propagating_flux_divergence
    (k ρ z γ α : ℝ) :
    deriv
        (fun θ : ℝ =>
          (Real.sin θ : ℂ) * (Real.cos α : ℂ) *
            propagatingAngularKernel k ρ z θ α) γ +
      deriv
        (fun θ : ℝ =>
          -(Real.cos γ : ℂ) * (Real.sin θ : ℂ) *
            propagatingAngularKernel k ρ z γ θ) α =
      (Real.sin γ : ℂ) *
        ((-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) *
              (Real.cos α : ℂ) -
            I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ)) *
          propagatingAngularKernel k ρ z γ α) := by
  rw [(hasDerivAt_propagating_gamma_flux k ρ z γ α).deriv,
    (hasDerivAt_propagating_alpha_flux k ρ z γ α).deriv]
  have hreal : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast hreal
  have h :=
    propagating_rotation_flux
      (k : ℂ) (ρ : ℂ) (z : ℂ)
      (Real.cos γ : ℂ) (Real.sin γ : ℂ)
      (Real.cos α : ℂ) (Real.sin α : ℂ) hcs
  linear_combination h * propagatingAngularKernel k ρ z γ α

/-- Integrating the `γ`-flux derivative gives the equatorial boundary term. -/
private lemma propagating_gamma_flux_integral
    (k ρ z α : ℝ) :
    (∫ γ in (0 : ℝ)..(Real.pi / 2),
      (((Real.cos γ : ℂ) * (Real.cos α : ℂ) +
          ((Real.sin γ : ℂ) * (Real.cos α : ℂ)) *
            (-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) -
              I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
                (Real.cos α : ℂ))) *
        propagatingAngularKernel k ρ z γ α)) =
      (Real.cos α : ℂ) *
        cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  have hc :
      Continuous (fun γ : ℝ =>
        (((Real.cos γ : ℂ) * (Real.cos α : ℂ) +
            ((Real.sin γ : ℂ) * (Real.cos α : ℂ)) *
              (-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) -
                I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
                  (Real.cos α : ℂ))) *
          propagatingAngularKernel k ρ z γ α)) := by
    unfold propagatingAngularKernel
    fun_prop
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (fun γ _ => hasDerivAt_propagating_gamma_flux k ρ z γ α)
      (hc.intervalIntegrable _ _)
  simpa [propagatingAngularKernel, neg_mul] using hFTC

/-- The azimuthal flux integrates to zero over a full period. -/
private lemma propagating_alpha_flux_integral
    (k ρ z γ : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      ((-(Real.cos γ : ℂ) * (Real.cos α : ℂ) +
          (-(Real.cos γ : ℂ) * (Real.sin α : ℂ)) *
            (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
              (Real.sin α : ℂ))) *
        propagatingAngularKernel k ρ z γ α)) = 0 := by
  have hc :
      Continuous (fun α : ℝ =>
        ((-(Real.cos γ : ℂ) * (Real.cos α : ℂ) +
            (-(Real.cos γ : ℂ) * (Real.sin α : ℂ)) *
              (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
                (Real.sin α : ℂ))) *
          propagatingAngularKernel k ρ z γ α)) := by
    unfold propagatingAngularKernel
    fun_prop
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun α _ => hasDerivAt_propagating_alpha_flux k ρ z γ α)
      (hc.intervalIntegrable _ _)
  simpa only [Real.sin_two_pi, Real.sin_zero, Complex.ofReal_zero,
    mul_zero, zero_mul, sub_self] using hFTC

/-- The evanescent kernel with its transverse frequency treated as a parameter. -/
private noncomputable def evanescentAngularKernel
    (lam t ρ z α : ℝ) : ℂ :=
  cexp (-((t : ℂ) * (z : ℂ)) -
    I * (lam : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ))

private lemma norm_evanescentAngularKernel
    (lam t ρ z α : ℝ) :
    ‖evanescentAngularKernel lam t ρ z α‖ =
      Real.exp (-(t * z)) := by
  rw [evanescentAngularKernel, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- Meridional differentiation of the evanescent kernel is elementary
before integrating in the frequency and the azimuth. -/
private lemma hasDerivAt_evanescentAngularKernel_meridian
    (lam t R β α : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        evanescentAngularKernel lam t
          (R * Real.sin θ) (R * Real.cos θ) α)
      ((-I * (lam : ℂ) * ((R * Real.cos β : ℝ) : ℂ) *
            (Real.cos α : ℂ) +
          ((R * Real.sin β : ℝ) : ℂ) * (t : ℂ)) *
        evanescentAngularKernel lam t
          (R * Real.sin β) (R * Real.cos β) α) β := by
  have hkernel (θ : ℝ) :
      cexp ((-(t : ℂ) * (R : ℂ)) * (Real.cos θ : ℂ) +
        (-I * (lam : ℂ) * (R : ℂ) * (Real.cos α : ℂ)) *
          (Real.sin θ : ℂ)) =
        evanescentAngularKernel lam t
          (R * Real.sin θ) (R * Real.cos θ) α := by
    unfold evanescentAngularKernel
    congr 1
    push_cast
    ring
  have h :=
    hasDerivAt_meridional_exponential
      (-(t : ℂ) * (R : ℂ))
      (-I * (lam : ℂ) * (R : ℂ) * (Real.cos α : ℂ)) β
  simp only [hkernel] at h
  convert h using 1 <;> push_cast <;> ring

/-- Meridional differentiation of the smooth propagating kernel. -/
private lemma hasDerivAt_propagatingAngularKernel_meridian
    (k R β γ α : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        propagatingAngularKernel k
          (R * Real.sin θ) (R * Real.cos θ) γ α)
      ((-I * (k : ℂ) * (Real.sin γ : ℂ) *
            ((R * Real.cos β : ℝ) : ℂ) * (Real.cos α : ℂ) -
          I * (k : ℂ) * (Real.cos γ : ℂ) *
            ((R * Real.sin β : ℝ) : ℂ)) *
        propagatingAngularKernel k
          (R * Real.sin β) (R * Real.cos β) γ α) β := by
  have hkernel (θ : ℝ) :
      cexp ((I * (k : ℂ) * (R : ℂ) * (Real.cos γ : ℂ)) *
          (Real.cos θ : ℂ) +
        (-I * (k : ℂ) * (R : ℂ) * (Real.sin γ : ℂ) *
          (Real.cos α : ℂ)) * (Real.sin θ : ℂ)) =
        propagatingAngularKernel k
          (R * Real.sin θ) (R * Real.cos θ) γ α := by
    unfold propagatingAngularKernel
    congr 1
    push_cast
    ring
  have h :=
    hasDerivAt_meridional_exponential
      (I * (k : ℂ) * (R : ℂ) * (Real.cos γ : ℂ))
      (-I * (k : ℂ) * (R : ℂ) * (Real.sin γ : ℂ) *
        (Real.cos α : ℂ)) β
  simp only [hkernel] at h
  convert h using 1 <;> push_cast <;> ring

private lemma hasDerivAt_evanescentAngularKernel_alpha
    (lam t ρ z α : ℝ) :
    HasDerivAt
      (fun θ : ℝ => evanescentAngularKernel lam t ρ z θ)
      ((I * (lam : ℂ) * (ρ : ℂ) * (Real.sin α : ℂ)) *
        evanescentAngularKernel lam t ρ z α) α := by
  have hc :
      HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ))
        (-(Real.sin α : ℂ)) α := by
    simpa only [Complex.ofReal_neg] using
      (Real.hasDerivAt_cos α).ofReal_comp
  have hphase :
      HasDerivAt
        (fun θ : ℝ =>
          -((t : ℂ) * (z : ℂ)) -
            I * (lam : ℂ) * (ρ : ℂ) * (Real.cos θ : ℂ))
        (0 - (I * (lam : ℂ) * (ρ : ℂ)) *
          (-(Real.sin α : ℂ))) α :=
    (hasDerivAt_const α (-((t : ℂ) * (z : ℂ)))).sub
      (hc.const_mul (I * (lam : ℂ) * (ρ : ℂ)))
  dsimp only [evanescentAngularKernel]
  convert hphase.cexp using 1 <;> ring

/-- No nonzero-frequency assumption is needed for the azimuthal flux:
complex division is total, and the frequency is fixed here. -/
private lemma hasDerivAt_evanescent_alpha_flux
    (lam t ρ z α : ℝ) :
    HasDerivAt
      (fun θ : ℝ =>
        -I * ((t : ℂ) / (lam : ℂ)) * (Real.sin θ : ℂ) *
          evanescentAngularKernel lam t ρ z θ)
      ((-I * ((t : ℂ) / (lam : ℂ)) * (Real.cos α : ℂ) +
          (-I * ((t : ℂ) / (lam : ℂ)) * (Real.sin α : ℂ)) *
            (I * (lam : ℂ) * (ρ : ℂ) * (Real.sin α : ℂ))) *
        evanescentAngularKernel lam t ρ z α) α := by
  have hs :
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ))
        (Real.cos α : ℂ) α :=
    (Real.hasDerivAt_sin α).ofReal_comp
  convert
    ((hs.const_mul (-I * ((t : ℂ) / (lam : ℂ)))).mul
      (hasDerivAt_evanescentAngularKernel_alpha lam t ρ z α))
    using 1 <;> ring

/-- The evanescent azimuthal flux has zero integral over one period. -/
private lemma evanescent_alpha_flux_integral
    (lam t ρ z : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      ((-I * ((t : ℂ) / (lam : ℂ)) * (Real.cos α : ℂ) +
          (-I * ((t : ℂ) / (lam : ℂ)) * (Real.sin α : ℂ)) *
            (I * (lam : ℂ) * (ρ : ℂ) * (Real.sin α : ℂ))) *
        evanescentAngularKernel lam t ρ z α)) = 0 := by
  have hc :
      Continuous (fun α : ℝ =>
        ((-I * ((t : ℂ) / (lam : ℂ)) * (Real.cos α : ℂ) +
            (-I * ((t : ℂ) / (lam : ℂ)) * (Real.sin α : ℂ)) *
              (I * (lam : ℂ) * (ρ : ℂ) * (Real.sin α : ℂ))) *
          evanescentAngularKernel lam t ρ z α)) := by
    unfold evanescentAngularKernel
    fun_prop
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun α _ => hasDerivAt_evanescent_alpha_flux lam t ρ z α)
      (hc.intervalIntegrable _ _)
  simpa only [Real.sin_two_pi, Real.sin_zero, Complex.ofReal_zero,
    mul_zero, zero_mul, sub_self] using hFTC

/-- The transverse frequency is differentiable on the open evanescent ray,
including when `k = 0`. -/
private lemma hasDerivAt_transverse_frequency
    (k t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => Real.sqrt (s ^ 2 + k ^ 2))
      (t / Real.sqrt (t ^ 2 + k ^ 2)) t := by
  have hpos : 0 < t ^ 2 + k ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg k)
  have hroot : Real.sqrt (t ^ 2 + k ^ 2) ≠ 0 :=
    ne_of_gt (transverse_frequency_pos k t ht)
  have hsq :
      HasDerivAt (fun s : ℝ => s ^ 2 + k ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (k ^ 2)
  convert (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hsq using 1 <;>
    first
    | rfl
    | (field_simp [hroot] <;> ring)

/-- Frequency differentiation of the evanescent kernel. -/
private lemma hasDerivAt_evanescentAngularKernel_t
    (k t ρ z α : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ =>
        evanescentAngularKernel (Real.sqrt (s ^ 2 + k ^ 2)) s ρ z α)
      ((-(z : ℂ) -
          I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
            (ρ : ℂ) * (Real.cos α : ℂ)) *
        evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α) t := by
  have hlam :
      HasDerivAt
        (fun s : ℝ => (Real.sqrt (s ^ 2 + k ^ 2) : ℂ))
        ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) t := by
    simpa only [Complex.ofReal_div] using
      (hasDerivAt_transverse_frequency k t ht).ofReal_comp
  have hid :
      HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hphase :
      HasDerivAt
        (fun s : ℝ =>
          -((s : ℂ) * (z : ℂ)) -
            I * (Real.sqrt (s ^ 2 + k ^ 2) : ℂ) *
              (ρ : ℂ) * (Real.cos α : ℂ))
        (-(z : ℂ) -
          I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
            (ρ : ℂ) * (Real.cos α : ℂ)) t := by
    convert
      ((hid.mul_const (z : ℂ)).neg).sub
        (((hlam.const_mul I).mul_const (ρ : ℂ)).mul_const
          (Real.cos α : ℂ)) using 1 <;>
      first
      | rfl
      | ring
  dsimp only [evanescentAngularKernel]
  convert hphase.cexp using 1 <;> ring

/-- The derivative of the evanescent frequency flux. -/
private lemma hasDerivAt_evanescent_t_flux
    (k t ρ z α : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ =>
        I * (Real.sqrt (s ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
          evanescentAngularKernel (Real.sqrt (s ^ 2 + k ^ 2)) s ρ z α)
      ((I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
            (Real.cos α : ℂ) +
          (I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ)) *
            (-(z : ℂ) -
              I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
                (ρ : ℂ) * (Real.cos α : ℂ))) *
        evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α) t := by
  have hlam :
      HasDerivAt
        (fun s : ℝ => (Real.sqrt (s ^ 2 + k ^ 2) : ℂ))
        ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) t := by
    simpa only [Complex.ofReal_div] using
      (hasDerivAt_transverse_frequency k t ht).ofReal_comp
  convert
    (((hlam.const_mul I).mul_const (Real.cos α : ℂ)).mul
      (hasDerivAt_evanescentAngularKernel_t k t ρ z α ht))
    using 1 <;> ring

/-- The evanescent rotation field is the divergence of its two fluxes. -/
private lemma evanescent_flux_divergence
    (k t ρ z α : ℝ) (ht : 0 < t) :
    deriv
        (fun s : ℝ =>
          I * (Real.sqrt (s ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
            evanescentAngularKernel (Real.sqrt (s ^ 2 + k ^ 2)) s ρ z α) t +
      deriv
        (fun θ : ℝ =>
          -I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
            (Real.sin θ : ℂ) *
              evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z θ) α =
      (-I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (z : ℂ) *
            (Real.cos α : ℂ) +
          (ρ : ℂ) * (t : ℂ)) *
        evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α := by
  rw [(hasDerivAt_evanescent_t_flux k t ρ z α ht).deriv,
    (hasDerivAt_evanescent_alpha_flux
      (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α).deriv]
  have hlam : (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (transverse_frequency_pos k t ht))
  have hreal : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast hreal
  have h :=
    evanescent_rotation_flux
      (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) (t : ℂ) (ρ : ℂ) (z : ℂ)
      (Real.cos α : ℂ) (Real.sin α : ℂ) hlam hcs
  linear_combination
    h * evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α

/-- The lower endpoint of the frequency flux is the term that cancels
the propagating equatorial flux. -/
private lemma evanescent_t_flux_at_zero
    (k ρ z α : ℝ) (hk : 0 ≤ k) :
    I * (Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
        evanescentAngularKernel
          (Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2)) 0 ρ z α =
      I * (k : ℂ) * (Real.cos α : ℂ) *
        cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  simp [evanescentAngularKernel, Real.sqrt_sq hk, neg_mul]

/-- A uniform-in-azimuth majorant for the frequency flux. -/
private lemma norm_evanescent_t_flux_le
    (k t ρ z α : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ‖I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
        evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α‖ ≤
      (t + k) * Real.exp (-(t * z)) := by
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    one_mul, norm_evanescentAngularKernel]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
  calc
    Real.sqrt (t ^ 2 + k ^ 2) * |Real.cos α| ≤
        Real.sqrt (t ^ 2 + k ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (Real.sqrt_nonneg _)
    _ ≤ t + k := by
      simpa only [mul_one] using transverse_frequency_le k t hk ht

/-- Explicit meridional coordinates, with positive vertical coordinate.

Using `arctan (ρ / z)` avoids any separate inverse-trigonometric
endpoint argument. -/
private lemma meridional_arctan_coordinates
    (ρ z : ℝ) (hz : 0 < z) :
    Real.sqrt (ρ ^ 2 + z ^ 2) * Real.sin (Real.arctan (ρ / z)) = ρ ∧
      Real.sqrt (ρ ^ 2 + z ^ 2) * Real.cos (Real.arctan (ρ / z)) = z := by
  let R : ℝ := Real.sqrt (ρ ^ 2 + z ^ 2)
  let D : ℝ := Real.sqrt (1 + (ρ / z) ^ 2)
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hD2 : D ^ 2 = 1 + (ρ / z) ^ 2 := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  have hsq : (z * D) ^ 2 = ρ ^ 2 + z ^ 2 := by
    rw [mul_pow, hD2]
    field_simp [hz0] <;> ring
  have hR : R = z * D := by
    change Real.sqrt (ρ ^ 2 + z ^ 2) = z * D
    rw [← hsq, Real.sqrt_sq (le_of_lt (mul_pos hz hD))]
  constructor
  · rw [Real.sin_arctan]
    change R * ((ρ / z) / D) = ρ
    rw [hR]
    field_simp [hz0, ne_of_gt hD] <;> ring
  · rw [Real.cos_arctan]
    change R * (1 / D) = z
    rw [hR]
    field_simp [ne_of_gt hD] <;> ring

/-! ### Product-measure form of the rotation argument -/

/-- Splitting off half of the decay absorbs a linear factor. -/
private lemma linear_mul_exp_neg_le
    (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (ht : 0 ≤ t) :
    (a + b * t) * Real.exp (-(t * c)) ≤
      (a + b * (2 / c)) * Real.exp (-(t * (c / 2))) := by
  have hle : a + b * t ≤ (a + b * (2 / c)) * Real.exp (t * (c / 2)) := by
    have h1 : 1 ≤ Real.exp (t * (c / 2)) := Real.one_le_exp (by positivity)
    have h2 : t * (c / 2) ≤ Real.exp (t * (c / 2)) := by
      linarith [Real.add_one_le_exp (t * (c / 2))]
    have h3 : t ≤ (2 / c) * Real.exp (t * (c / 2)) := by
      calc
        t = (2 / c) * (t * (c / 2)) := by field_simp
        _ ≤ (2 / c) * Real.exp (t * (c / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    calc
      a + b * t ≤ a * Real.exp (t * (c / 2)) +
          b * ((2 / c) * Real.exp (t * (c / 2))) :=
        add_le_add (le_mul_of_one_le_right ha h1)
          (mul_le_mul_of_nonneg_left h3 hb)
      _ = (a + b * (2 / c)) * Real.exp (t * (c / 2)) := by ring
  calc
    (a + b * t) * Real.exp (-(t * c)) ≤
        ((a + b * (2 / c)) * Real.exp (t * (c / 2))) *
          Real.exp (-(t * c)) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (a + b * (2 / c)) * Real.exp (-(t * (c / 2))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma integrableOn_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t * c))) (Set.Ioi (0 : ℝ)) := by
  simpa only [neg_mul, mul_neg, mul_comm] using
    (integrableOn_exp_mul_Ioi (a := -c) (neg_lt_zero.mpr hc) (0 : ℝ))

private lemma integrableOn_linear_mul_exp
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (a + b * t) * Real.exp (-(t * c)))
      (Set.Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_neg_mul (c / 2) (by positivity)).const_mul
    (a + b * (2 / c))).mono' ?_ ?_
  · have hcont : Continuous
        (fun t : ℝ => (a + b * t) * Real.exp (-(t * c))) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact linear_mul_exp_neg_le a b c t ha hb hc ht0

/-- Azimuth times evanescent frequency. -/
private noncomputable abbrev evMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioi (0 : ℝ)))

/-- Azimuth times propagating polar angle. -/
private noncomputable abbrev prMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2)))

private lemma ae_evMeasure_pos : ∀ᵐ p ∂evMeasure, 0 < p.2 := by
  have h := ae_restrict_mem
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
    ((measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (measurableSet_Ioi (a := (0 : ℝ))))
  rw [evMeasure, Measure.prod_restrict]
  exact h.mono fun p hp => hp.2

private lemma integrable_evMeasure_of_bound
    (f : ℝ × ℝ → ℂ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hf : Measurable f)
    (hbound : ∀ p : ℝ × ℝ, 0 < p.2 →
      ‖f p‖ ≤ (a + b * p.2) * Real.exp (-(p.2 * c))) :
    Integrable f evMeasure :=
  ((integrableOn_linear_mul_exp a b c ha hb hc).comp_snd _).mono'
    hf.aestronglyMeasurable
    (ae_evMeasure_pos.mono fun p hp => hbound p hp)

private lemma integrable_prMeasure_of_continuous
    (f : ℝ × ℝ → ℂ) (hf : Continuous f) :
    Integrable f prMeasure := by
  rw [prMeasure, Measure.prod_restrict]
  have h : IntegrableOn f
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- The scalar integral as two integrals over product measures. -/
private lemma sommerfeldIntegral_eq_prod
    (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    sommerfeldIntegral k ρ 0 z =
      (1 / (2 * (Real.pi : ℂ))) *
        ((∫ p : ℝ × ℝ,
            evanescentAngularKernel (Real.sqrt (p.2 ^ 2 + k ^ 2))
              p.2 ρ z p.1 ∂evMeasure) +
          I * ∫ p : ℝ × ℝ,
            (k : ℂ) * (Real.sin p.2 : ℂ) *
              propagatingAngularKernel k ρ z p.2 p.1 ∂prMeasure) := by
  have hev : Integrable
      (fun p : ℝ × ℝ =>
        evanescentAngularKernel (Real.sqrt (p.2 ^ 2 + k ^ 2))
          p.2 ρ z p.1) evMeasure := by
    refine integrable_evMeasure_of_bound _ 1 0 z zero_le_one le_rfl hz ?_ ?_
    · unfold evanescentAngularKernel
      fun_prop
    · intro p _
      rw [norm_evanescentAngularKernel]
      simp
  have hpr : Integrable
      (fun p : ℝ × ℝ =>
        (k : ℂ) * (Real.sin p.2 : ℂ) *
          propagatingAngularKernel k ρ z p.2 p.1) prMeasure := by
    refine integrable_prMeasure_of_continuous _ ?_
    unfold propagatingAngularKernel
    fun_prop
  unfold sommerfeldIntegral
  congr 1
  rw [integral_prod _ hev, integral_prod _ hpr,
    intervalIntegral.integral_of_le (by positivity),
    ← integral_const_mul,
    ← integral_add hev.integral_prod_left
      (hpr.integral_prod_left.const_mul I)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
  dsimp only
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [evanescentAngularKernel]
    congr 1
    push_cast
    ring
  · rw [← intervalIntegral.integral_of_le (by positivity),
      ← propagating_cosine_substitution k ρ z α hk]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    push_cast
    ring

/-- The `t`-derivative of the evanescent frequency flux. -/
private noncomputable def evTD (k ρ z α t : ℝ) : ℂ :=
  (I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) * (Real.cos α : ℂ) +
      (I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ)) *
        (-(z : ℂ) -
          I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) *
            (ρ : ℂ) * (Real.cos α : ℂ))) *
    evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α

/-- The `α`-derivative of the evanescent azimuthal flux. -/
private noncomputable def evAD (k ρ z α t : ℝ) : ℂ :=
  (-I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) * (Real.cos α : ℂ) +
      (-I * ((t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)) * (Real.sin α : ℂ)) *
        (I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (ρ : ℂ) * (Real.sin α : ℂ))) *
    evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α

/-- The meridional derivative of the evanescent kernel. -/
private noncomputable def evBD (k ρ z α t : ℝ) : ℂ :=
  (-I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (z : ℂ) * (Real.cos α : ℂ) +
      (ρ : ℂ) * (t : ℂ)) *
    evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α

private lemma evTD_add_evAD (k ρ z α t : ℝ) (ht : 0 < t) :
    evTD k ρ z α t + evAD k ρ z α t = evBD k ρ z α t := by
  have h := evanescent_flux_divergence k t ρ z α ht
  rw [(hasDerivAt_evanescent_t_flux k t ρ z α ht).deriv,
    (hasDerivAt_evanescent_alpha_flux
      (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α).deriv] at h
  exact h

private lemma norm_ratio_le_one (k t : ℝ) (ht : 0 ≤ t) :
    ‖(t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg ht (Real.sqrt_nonneg _))]
  refine div_le_one_of_le₀ (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg k]

private lemma norm_ofReal_cos_le_one (x : ℝ) : ‖(Real.cos x : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one x

private lemma norm_ofReal_sin_le_one (x : ℝ) : ‖(Real.sin x : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one x

private lemma norm_transverse_frequency_le (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ‖(Real.sqrt (t ^ 2 + k ^ 2) : ℂ)‖ ≤ t + k := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact transverse_frequency_le k t hk ht

private lemma norm_evTD_le (k ρ z α t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ‖evTD k ρ z α t‖ ≤
      ((1 + k * (|z| + |ρ|)) + (|z| + |ρ|) * t) * Real.exp (-(t * z)) := by
  unfold evTD
  rw [norm_mul, norm_evanescentAngularKernel]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hr := norm_ratio_le_one k t ht
  have hl := norm_transverse_frequency_le k t hk ht
  have hc := norm_ofReal_cos_le_one α
  set r : ℂ := (t : ℂ) / (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)
  set lam : ℂ := (Real.sqrt (t ^ 2 + k ^ 2) : ℂ)
  set cc : ℂ := (Real.cos α : ℂ)
  have h1 : ‖I * r * cc‖ ≤ 1 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_mul hr hc (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : ‖I * lam * cc‖ ≤ t + k := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc
      ‖lam‖ * ‖cc‖ ≤ (t + k) * 1 :=
        mul_le_mul hl hc (norm_nonneg _) (by positivity)
      _ = t + k := mul_one _
  have h3 : ‖-(z : ℂ) - I * r * (ρ : ℂ) * cc‖ ≤ |z| + |ρ| := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    · rw [show I * r * (ρ : ℂ) * cc = (I * r * cc) * (ρ : ℂ) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
  calc
    ‖I * r * cc + I * lam * cc * (-(z : ℂ) - I * r * (ρ : ℂ) * cc)‖ ≤
        ‖I * r * cc‖ +
          ‖I * lam * cc‖ * ‖-(z : ℂ) - I * r * (ρ : ℂ) * cc‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + (t + k) * (|z| + |ρ|) :=
      add_le_add h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    _ = (1 + k * (|z| + |ρ|)) + (|z| + |ρ|) * t := by ring

private lemma norm_evBD_le (k ρ z α t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ‖evBD k ρ z α t‖ ≤
      (k * |z| + (|z| + |ρ|) * t) * Real.exp (-(t * z)) := by
  unfold evBD
  rw [norm_mul, norm_evanescentAngularKernel]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hl := norm_transverse_frequency_le k t hk ht
  have hc := norm_ofReal_cos_le_one α
  have h1 : ‖-I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (z : ℂ) *
      (Real.cos α : ℂ)‖ ≤ (t + k) * |z| := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real z, Real.norm_eq_abs]
    calc
      ‖(Real.sqrt (t ^ 2 + k ^ 2) : ℂ)‖ * |z| * ‖(Real.cos α : ℂ)‖ ≤
          ((t + k) * |z|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) hc
          (norm_nonneg _) (by positivity)
      _ = (t + k) * |z| := mul_one _
  have h2 : ‖(ρ : ℂ) * (t : ℂ)‖ ≤ |ρ| * t := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg ht]
  calc
    _ ≤ (t + k) * |z| + |ρ| * t :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = k * |z| + (|z| + |ρ|) * t := by ring

private lemma integrable_evTD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    Integrable (fun p : ℝ × ℝ => evTD k ρ z p.1 p.2) evMeasure := by
  refine integrable_evMeasure_of_bound _ (1 + k * (|z| + |ρ|)) (|z| + |ρ|) z
    (by positivity) (by positivity) hz ?_
    (fun p hp => norm_evTD_le k ρ z p.1 p.2 hk hp.le)
  unfold evTD evanescentAngularKernel
  fun_prop

private lemma integrable_evBD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    Integrable (fun p : ℝ × ℝ => evBD k ρ z p.1 p.2) evMeasure := by
  refine integrable_evMeasure_of_bound _ (k * |z|) (|z| + |ρ|) z
    (by positivity) (by positivity) hz ?_
    (fun p hp => norm_evBD_le k ρ z p.1 p.2 hk hp.le)
  unfold evBD evanescentAngularKernel
  fun_prop

private lemma integrable_evAD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    Integrable (fun p : ℝ × ℝ => evAD k ρ z p.1 p.2) evMeasure := by
  refine ((integrable_evBD k ρ z hk hz).sub
    (integrable_evTD k ρ z hk hz)).congr ?_
  filter_upwards [ae_evMeasure_pos] with p hp
  rw [Pi.sub_apply, ← evTD_add_evAD k ρ z p.1 p.2 hp]
  ring

/-- The frequency flux vanishes at infinity. -/
private lemma tendsto_evanescent_t_flux
    (k ρ z α : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    Filter.Tendsto
      (fun t : ℝ =>
        I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
          evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α)
      Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto
      (fun t : ℝ => (k + 1 * (2 / z)) * Real.exp (-(t * (z / 2))))
      Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun t : ℝ => t * (z / 2))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const (by positivity)
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul
        (k + 1 * (2 / z))
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  refine (norm_evanescent_t_flux_le k t ρ z α hk ht).trans ?_
  have h := linear_mul_exp_neg_le k 1 z t hk zero_le_one hz ht
  rwa [one_mul, add_comm k t] at h

/-- The frequency flux integrates to minus its value at `t = 0`. -/
private lemma integral_evTD_frequency
    (k ρ z α : ℝ) (hk : 0 ≤ k) (hz : 0 < z)
    (hint : IntegrableOn (fun t : ℝ => evTD k ρ z α t) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), evTD k ρ z α t) =
      -(I * (k : ℂ) * (Real.cos α : ℂ) *
        cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ))) := by
  have hcont : Continuous
      (fun t : ℝ =>
        I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) * (Real.cos α : ℂ) *
          evanescentAngularKernel (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z α) := by
    unfold evanescentAngularKernel
    fun_prop
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun t : ℝ => evTD k ρ z α t)
    hcont.continuousWithinAt
    (fun t ht => hasDerivAt_evanescent_t_flux k t ρ z α ht)
    hint (tendsto_evanescent_t_flux k ρ z α hk hz)
  rw [h, evanescent_t_flux_at_zero k ρ z α hk, zero_sub]

private lemma integral_evTD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    (∫ p : ℝ × ℝ, evTD k ρ z p.1 p.2 ∂evMeasure) =
      -∫ α in (0 : ℝ)..(2 * Real.pi),
        I * (k : ℂ) * (Real.cos α : ℂ) *
          cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  have hint := integrable_evTD k ρ z hk hz
  rw [integral_prod _ hint, intervalIntegral.integral_of_le (by positivity),
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with α hα
  exact integral_evTD_frequency k ρ z α hk hz hα

private lemma integral_evAD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    (∫ p : ℝ × ℝ, evAD k ρ z p.1 p.2 ∂evMeasure) = 0 := by
  rw [integral_prod_symm _ (integrable_evAD k ρ z hk hz)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
  have h := evanescent_alpha_flux_integral (Real.sqrt (t ^ 2 + k ^ 2)) t ρ z
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  exact h

/-- The integrated evanescent rotation derivative is a boundary term. -/
private lemma integral_evBD (k ρ z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    (∫ p : ℝ × ℝ, evBD k ρ z p.1 p.2 ∂evMeasure) =
      -∫ α in (0 : ℝ)..(2 * Real.pi),
        I * (k : ℂ) * (Real.cos α : ℂ) *
          cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  calc
    (∫ p : ℝ × ℝ, evBD k ρ z p.1 p.2 ∂evMeasure) =
        ∫ p : ℝ × ℝ,
          (evTD k ρ z p.1 p.2 + evAD k ρ z p.1 p.2) ∂evMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_evMeasure_pos] with p hp
      exact (evTD_add_evAD k ρ z p.1 p.2 hp).symm
    _ = _ := by
      rw [integral_add (integrable_evTD k ρ z hk hz)
        (integrable_evAD k ρ z hk hz), integral_evTD k ρ z hk hz,
        integral_evAD k ρ z hk hz, add_zero]

/-- The `γ`-derivative of the propagating polar flux. -/
private noncomputable def prGD (k ρ z α γ : ℝ) : ℂ :=
  ((Real.cos γ : ℂ) * (Real.cos α : ℂ) +
      ((Real.sin γ : ℂ) * (Real.cos α : ℂ)) *
        (-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) -
          I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ) *
            (Real.cos α : ℂ))) *
    propagatingAngularKernel k ρ z γ α

/-- The `α`-derivative of the propagating azimuthal flux. -/
private noncomputable def prAD (k ρ z α γ : ℝ) : ℂ :=
  (-(Real.cos γ : ℂ) * (Real.cos α : ℂ) +
      (-(Real.cos γ : ℂ) * (Real.sin α : ℂ)) *
        (I * (k : ℂ) * (Real.sin γ : ℂ) * (ρ : ℂ) *
          (Real.sin α : ℂ))) *
    propagatingAngularKernel k ρ z γ α

/-- The meridional derivative of the propagating kernel. -/
private noncomputable def prBD (k ρ z α γ : ℝ) : ℂ :=
  (-I * (k : ℂ) * (Real.sin γ : ℂ) * (z : ℂ) * (Real.cos α : ℂ) -
      I * (k : ℂ) * (Real.cos γ : ℂ) * (ρ : ℂ)) *
    propagatingAngularKernel k ρ z γ α

private lemma prGD_add_prAD (k ρ z α γ : ℝ) :
    prGD k ρ z α γ + prAD k ρ z α γ =
      (Real.sin γ : ℂ) * prBD k ρ z α γ := by
  have h := propagating_flux_divergence k ρ z γ α
  rw [(hasDerivAt_propagating_gamma_flux k ρ z γ α).deriv,
    (hasDerivAt_propagating_alpha_flux k ρ z γ α).deriv] at h
  exact h

private lemma integrable_prGD (k ρ z : ℝ) :
    Integrable (fun p : ℝ × ℝ => prGD k ρ z p.1 p.2) prMeasure := by
  refine integrable_prMeasure_of_continuous _ ?_
  unfold prGD propagatingAngularKernel
  fun_prop

private lemma integrable_prAD (k ρ z : ℝ) :
    Integrable (fun p : ℝ × ℝ => prAD k ρ z p.1 p.2) prMeasure := by
  refine integrable_prMeasure_of_continuous _ ?_
  unfold prAD propagatingAngularKernel
  fun_prop

private lemma integral_prGD (k ρ z : ℝ) :
    (∫ p : ℝ × ℝ, prGD k ρ z p.1 p.2 ∂prMeasure) =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (Real.cos α : ℂ) *
          cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  rw [integral_prod _ (integrable_prGD k ρ z),
    intervalIntegral.integral_of_le (by positivity)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
  have h := propagating_gamma_flux_integral k ρ z α
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  exact h

private lemma integral_prAD (k ρ z : ℝ) :
    (∫ p : ℝ × ℝ, prAD k ρ z p.1 p.2 ∂prMeasure) = 0 := by
  rw [integral_prod_symm _ (integrable_prAD k ρ z)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun γ => ?_)
  have h := propagating_alpha_flux_integral k ρ z γ
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  exact h

/-- The integrated propagating rotation derivative is a boundary term. -/
private lemma integral_prBD (k ρ z : ℝ) :
    (∫ p : ℝ × ℝ,
        (k : ℂ) * (Real.sin p.2 : ℂ) * prBD k ρ z p.1 p.2 ∂prMeasure) =
      (k : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (Real.cos α : ℂ) *
          cexp (-I * (k : ℂ) * (ρ : ℂ) * (Real.cos α : ℂ)) := by
  calc
    (∫ p : ℝ × ℝ,
        (k : ℂ) * (Real.sin p.2 : ℂ) * prBD k ρ z p.1 p.2 ∂prMeasure) =
        ∫ p : ℝ × ℝ,
          (k : ℂ) * (prGD k ρ z p.1 p.2 + prAD k ρ z p.1 p.2) ∂prMeasure := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [prGD_add_prAD, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_prGD k ρ z)
        (integrable_prAD k ρ z), integral_prGD, integral_prAD, add_zero]

/-- Differentiation under the evanescent product integral. -/
private lemma hasDerivAt_ev_prod
    (k R β : ℝ) (hk : 0 ≤ k) (hR : 0 < R) (hβ : 0 < Real.cos β) :
    HasDerivAt
      (fun θ : ℝ => ∫ p : ℝ × ℝ,
        evanescentAngularKernel (Real.sqrt (p.2 ^ 2 + k ^ 2)) p.2
          (R * Real.sin θ) (R * Real.cos θ) p.1 ∂evMeasure)
      (∫ p : ℝ × ℝ,
        evBD k (R * Real.sin β) (R * Real.cos β) p.1 p.2 ∂evMeasure) β := by
  let c : ℝ := R * (Real.cos β / 2)
  have hc : 0 < c := by positivity
  have hs : {θ : ℝ | Real.cos β / 2 < Real.cos θ} ∈ nhds β :=
    (isOpen_lt continuous_const Real.continuous_cos).mem_nhds
      (show Real.cos β / 2 < Real.cos β by linarith)
  have hmeas (θ : ℝ) : Measurable (fun p : ℝ × ℝ =>
      evanescentAngularKernel (Real.sqrt (p.2 ^ 2 + k ^ 2)) p.2
        (R * Real.sin θ) (R * Real.cos θ) p.1) := by
    unfold evanescentAngularKernel
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (θ : ℝ) (p : ℝ × ℝ) =>
      evBD k (R * Real.sin θ) (R * Real.cos θ) p.1 p.2)
    (bound := fun p : ℝ × ℝ =>
      (k * R + (R + R) * p.2) * Real.exp (-(p.2 * c)))
    hs (Filter.Eventually.of_forall fun θ => (hmeas θ).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_).2
  · refine integrable_evMeasure_of_bound _ 1 0 (R * Real.cos β)
      zero_le_one le_rfl (by positivity) (hmeas β) (fun p _ => ?_)
    rw [norm_evanescentAngularKernel]
    simp
  · exact (integrable_evBD k _ _ hk (by positivity)).aestronglyMeasurable
  · filter_upwards [ae_evMeasure_pos] with p hp θ hθ
    have hθ' : Real.cos β / 2 < Real.cos θ := hθ
    have hz : |R * Real.cos θ| ≤ R := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one θ)
    have hρ : |R * Real.sin θ| ≤ R := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one θ)
    refine (norm_evBD_le k _ _ p.1 p.2 hk hp.le).trans ?_
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · exact add_le_add (mul_le_mul_of_nonneg_left hz hk)
        (mul_le_mul_of_nonneg_right (add_le_add hz hρ) hp.le)
    · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hθ'.le hR.le) hp.le
  · exact (integrableOn_linear_mul_exp (k * R) (R + R) c
      (by positivity) (by positivity) hc).comp_snd _
  · exact Filter.Eventually.of_forall fun p θ _ =>
      hasDerivAt_evanescentAngularKernel_meridian
        (Real.sqrt (p.2 ^ 2 + k ^ 2)) p.2 R θ p.1

private lemma norm_propagatingAngularKernel (k ρ z γ α : ℝ) :
    ‖propagatingAngularKernel k ρ z γ α‖ = 1 := by
  rw [propagatingAngularKernel, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_prBD_le (k R θ α γ : ℝ) (hk : 0 ≤ k) (hR : 0 < R) :
    ‖(k : ℂ) * (Real.sin γ : ℂ) *
        prBD k (R * Real.sin θ) (R * Real.cos θ) α γ‖ ≤
      k * (k * R + k * R) := by
  have hkn : ‖(k : ℂ)‖ = k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hk]
  have hz : ‖((R * Real.cos θ : ℝ) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one θ)
  have hρ : ‖((R * Real.sin θ : ℝ) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one θ)
  have h1 : ‖-I * (k : ℂ) * (Real.sin γ : ℂ) *
      ((R * Real.cos θ : ℝ) : ℂ) * (Real.cos α : ℂ)‖ ≤ k * R := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, hkn]
    calc
      _ ≤ k * 1 * R * 1 := by
        gcongr
        · exact norm_ofReal_sin_le_one γ
        · exact norm_ofReal_cos_le_one α
      _ = k * R := by ring
  have h2 : ‖I * (k : ℂ) * (Real.cos γ : ℂ) *
      ((R * Real.sin θ : ℝ) : ℂ)‖ ≤ k * R := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hkn]
    calc
      _ ≤ k * 1 * R := by
        gcongr
        exact norm_ofReal_cos_le_one γ
      _ = k * R := by ring
  have h3 : ‖(k : ℂ) * (Real.sin γ : ℂ)‖ ≤ k := by
    rw [norm_mul, hkn]
    exact mul_le_of_le_one_right hk (norm_ofReal_sin_le_one γ)
  rw [norm_mul]
  refine mul_le_mul h3 ?_ (norm_nonneg _) hk
  unfold prBD
  rw [norm_mul, norm_propagatingAngularKernel, mul_one]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Differentiation under the propagating product integral. -/
private lemma hasDerivAt_pr_prod
    (k R β : ℝ) (hk : 0 ≤ k) (hR : 0 < R) :
    HasDerivAt
      (fun θ : ℝ => ∫ p : ℝ × ℝ,
        (k : ℂ) * (Real.sin p.2 : ℂ) *
          propagatingAngularKernel k
            (R * Real.sin θ) (R * Real.cos θ) p.2 p.1 ∂prMeasure)
      (∫ p : ℝ × ℝ,
        (k : ℂ) * (Real.sin p.2 : ℂ) *
          prBD k (R * Real.sin β) (R * Real.cos β) p.1 p.2 ∂prMeasure) β := by
  have hcont (θ : ℝ) : Continuous (fun p : ℝ × ℝ =>
      (k : ℂ) * (Real.sin p.2 : ℂ) *
        propagatingAngularKernel k
          (R * Real.sin θ) (R * Real.cos θ) p.2 p.1) := by
    unfold propagatingAngularKernel
    fun_prop
  have hcont' : Continuous (fun p : ℝ × ℝ =>
      (k : ℂ) * (Real.sin p.2 : ℂ) *
        prBD k (R * Real.sin β) (R * Real.cos β) p.1 p.2) := by
    unfold prBD propagatingAngularKernel
    fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (θ : ℝ) (p : ℝ × ℝ) =>
      (k : ℂ) * (Real.sin p.2 : ℂ) *
        prBD k (R * Real.sin θ) (R * Real.cos θ) p.1 p.2)
    (bound := fun _ : ℝ × ℝ => k * (k * R + k * R))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun θ => (hcont θ).aestronglyMeasurable)
    (integrable_prMeasure_of_continuous _ (hcont β))
    hcont'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p θ _ =>
      norm_prBD_le k R θ p.1 p.2 hk hR)
    (integrable_const _)
    (Filter.Eventually.of_forall fun p θ _ =>
      (hasDerivAt_propagatingAngularKernel_meridian k R θ p.2 p.1).const_mul
        ((k : ℂ) * (Real.sin p.2 : ℂ)))).2

/-- The local analytic step: the two integrated flux boundary terms cancel.

The angle lies in an open interval so this also supplies ordinary derivatives
at the endpoints of any closed meridional segment in the upper half-space. -/
private lemma sommerfeld_meridional_hasDerivAt_zero
    (k R β : ℝ) (hk : 0 ≤ k) (hR : 0 < R)
    (hβ0 : -(Real.pi / 2) < β) (hβ1 : β < Real.pi / 2) :
    HasDerivAt
      (fun θ : ℝ =>
        sommerfeldIntegral k (R * Real.sin θ) 0 (R * Real.cos θ))
      0 β := by
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨hβ0, hβ1⟩
  have hd := ((hasDerivAt_ev_prod k R β hk hR hcos).add
    ((hasDerivAt_pr_prod k R β hk hR).const_mul I)).const_mul
      (1 / (2 * (Real.pi : ℂ)))
  have hzero :
      (1 / (2 * (Real.pi : ℂ))) *
        ((∫ p : ℝ × ℝ,
            evBD k (R * Real.sin β) (R * Real.cos β) p.1 p.2 ∂evMeasure) +
          I * ∫ p : ℝ × ℝ,
            (k : ℂ) * (Real.sin p.2 : ℂ) *
              prBD k (R * Real.sin β) (R * Real.cos β) p.1 p.2
                ∂prMeasure) = 0 := by
    rw [integral_evBD k _ _ hk (mul_pos hR hcos), integral_prBD]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  rw [hzero] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hs : ∀ᶠ θ in nhds β, 0 < Real.cos θ :=
    Real.continuous_cos.continuousAt.eventually_const_lt hcos
  filter_upwards [hs] with θ hθ
  exact sommerfeldIntegral_eq_prod k _ _ hk (mul_pos hR hθ)

/-- Constancy along a meridional circle in the upper half-space.

The remaining analytic step is differentiation under the integrals,
followed by integration of the two flux identities. Their endpoint
terms cancel. -/
private lemma sommerfeld_meridional_constant
    (k R β : ℝ) (hk : 0 ≤ k) (hR : 0 < R)
    (hβ0 : 0 ≤ β) (hβ1 : β < Real.pi / 2) :
    sommerfeldIntegral k (R * Real.sin β) 0 (R * Real.cos β) =
      sommerfeldIntegral k 0 0 R := by
  let f : ℝ → ℂ := fun θ =>
    sommerfeldIntegral k (R * Real.sin θ) 0 (R * Real.cos θ)
  have hd : ∀ θ ∈ Set.Icc (0 : ℝ) β, HasDerivAt f 0 θ := by
    intro θ hθ
    apply sommerfeld_meridional_hasDerivAt_zero k R θ hk hR
    · exact lt_of_lt_of_le (by linarith [Real.pi_pos]) hθ.1
    · exact lt_of_le_of_lt hθ.2 hβ1
  have hc : ContinuousOn f (Set.Icc (0 : ℝ) β) := by
    intro θ hθ
    exact (hd θ hθ).continuousAt.continuousWithinAt
  have heq : f β = f 0 :=
    constant_of_has_deriv_right_zero hc
      (fun θ hθ => (hd θ ⟨hθ.1, le_of_lt hθ.2⟩).hasDerivWithinAt)
      β ⟨hβ0, le_rfl⟩
  simpa only [f, Real.sin_zero, Real.cos_zero, mul_zero, mul_one] using heq

/-- Meridional rotation after removing the transverse azimuth.

The remaining analytic step is cancellation of the evanescent and
propagating boundary terms under this rotation. -/
private lemma sommerfeld_meridional_rotate_to_axis
    (k ρ z : ℝ) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hz : 0 < z) :
    sommerfeldIntegral k ρ 0 z =
      sommerfeldIntegral k 0 0 (Real.sqrt (ρ ^ 2 + z ^ 2)) := by
  by_cases hzero : ρ = 0
  · subst ρ
    simp [Real.sqrt_sq (le_of_lt hz)]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hzero)
    have hβ0 : 0 ≤ Real.arctan (ρ / z) :=
      le_of_lt (Real.arctan_pos.mpr (div_pos hρpos hz))
    have hR : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := by
      positivity
    rcases meridional_arctan_coordinates ρ z hz with ⟨hs, hc⟩
    simpa only [hs, hc] using
      (sommerfeld_meridional_constant k
        (Real.sqrt (ρ ^ 2 + z ^ 2)) (Real.arctan (ρ / z))
        hk hR hβ0 (Real.arctan_lt_pi_div_two (ρ / z)))

/-- Rotation to the positive vertical axis.

The outstanding analytic step is the cancellation of the evanescent and
propagating boundary terms under rotation. -/
private lemma sommerfeld_rotate_to_axis
    (k a b z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    sommerfeldIntegral k a b z =
      sommerfeldIntegral k 0 0
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2)) := by
  have hnorm :
      ‖(a : ℂ) + I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  calc
    sommerfeldIntegral k a b z =
        sommerfeldIntegral k ‖(a : ℂ) + I * (b : ℂ)‖ 0 z :=
      sommerfeldIntegral_azimuth k a b z
    _ = sommerfeldIntegral k 0 0
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2)) := by
      simpa only [hnorm] using
        (sommerfeld_meridional_rotate_to_axis
          k ‖(a : ℂ) + I * (b : ℂ)‖ z hk (norm_nonneg _) hz)

/-- Scalar-coordinate form of the remaining analytic identity. -/
private lemma sommerfeld_scalar
    (k a b z : ℝ) (hk : 0 ≤ k) (hz : 0 < z) :
    cexp (I * (k : ℂ) *
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((∫ t in Set.Ioi (0 : ℝ),
              cexp (-((t : ℂ) * (z : ℂ)) -
                I * (Real.sqrt (t ^ 2 + k ^ 2) : ℂ) *
                  ((a : ℂ) * (Real.cos α : ℂ) +
                    (b : ℂ) * (Real.sin α : ℂ)))) +
            I * ∫ u in (0 : ℝ)..k,
              cexp (I * (u : ℂ) * (z : ℂ) -
                I * (Real.sqrt (k ^ 2 - u ^ 2) : ℂ) *
                  ((a : ℂ) * (Real.cos α : ℂ) +
                    (b : ℂ) * (Real.sin α : ℂ)))) := by
  change
    cexp (I * (k : ℂ) *
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2) : ℂ)) /
        (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2) : ℂ) =
      sommerfeldIntegral k a b z
  have hR : 0 < Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2) := by
    positivity
  rw [sommerfeld_rotate_to_axis k a b z hk hz,
    sommerfeldIntegral_axis k (Real.sqrt (a ^ 2 + b ^ 2 + z ^ 2)) hR]

/-- For `x` in the upper half space the kernel `e^{ik|x|}/|x|` is the sum of the evanescent waves (vertical part `t > 0`)
and of the propagating waves (vertical part `-iu`, `0 < u < k`). -/
theorem helmholtz_plane_waves (k : ℝ) (hk : 0 ≤ k) (x : E3) (hx : 0 < x 2) :
    cexp (I * k * ‖x‖) / ‖x‖ =
      (1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((∫ t in Set.Ioi (0 : ℝ), planeWave (-(waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α)) x) +
          I * ∫ u in (0 : ℝ)..k, planeWave (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x) := by
  simpa only [planeWave_neg_waveVec_exp, norm_E3_eq_sqrt,
    neg_mul, neg_neg] using
    (sommerfeld_scalar k (x 0) (x 1) (x 2) hk hx)

end MaxwellCapacity
