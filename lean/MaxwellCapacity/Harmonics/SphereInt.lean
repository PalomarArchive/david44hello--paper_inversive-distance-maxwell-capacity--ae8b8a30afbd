/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.WaveDefs

/-! Integrals of powers and exponentials of complex linear forms over the unit sphere. -/

@[expose] public section

open MeasureTheory Complex Metric
open scoped Nat

namespace MaxwellCapacity

private lemma sphere_volume_mass_bounds :
    (volume : Measure E3).toSphere Set.univ ≠ 0 ∧
      (volume : Measure E3).toSphere Set.univ ≠ ⊤ := by
  constructor
  · intro h
    exact (Measure.toSphere_ne_zero (μ := (volume : Measure E3)))
      (Measure.measure_univ_eq_zero.mp h)
  · exact measure_ne_top _ _

theorem sphereMeasure_univ : sphereMeasure Set.univ = 1 := by
  simpa only [sphereMeasure, Measure.smul_apply, smul_eq_mul] using
    ENNReal.inv_mul_cancel
      sphere_volume_mass_bounds.1 sphere_volume_mass_bounds.2

instance : IsProbabilityMeasure sphereMeasure where
  measure_univ := sphereMeasure_univ

/-- The Gaussian weight `e^{-|x|²}` as a complex number. -/
private noncomputable def sphGauss (x : E3) : ℂ := ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)

/-- The radial moment `∫_0^∞ r^{m+2} e^{-r²} dr`. -/
private noncomputable def sphRadial (m : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ (m + 2) * Real.exp (-r ^ 2)

private lemma sphRadial_eq (m : ℕ) :
    sphRadial m = 1 / 2 * Real.Gamma (((m : ℝ) + 3) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((m + 2 : ℕ) : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [sphRadial, h]
  congr 2
  push_cast
  ring

private lemma sphRadial_pos (m : ℕ) : 0 < sphRadial m := by
  rw [sphRadial_eq]
  have : 0 < Real.Gamma (((m : ℝ) + 3) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma sphRadial_step (m : ℕ) :
    2 * sphRadial (m + 2) = ((m : ℝ) + 3) * sphRadial m := by
  rw [sphRadial_eq, sphRadial_eq]
  have h : (((m + 2 : ℕ) : ℝ) + 3) / 2 = ((m : ℝ) + 3) / 2 + 1 := by
    push_cast
    ring
  rw [h, Real.Gamma_add_one (by positivity)]
  ring

private lemma cdot_continuous (w : Fin 3 → ℂ) : Continuous (cdot w) := by
  unfold cdot
  fun_prop

private lemma cdot_smul (w : Fin 3 → ℂ) (r : ℝ) (x : E3) :
    cdot w (r • x) = (r : ℂ) * cdot w x := by
  simp only [cdot, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma cdot_add_single (w : Fin 3 → ℂ) (x : E3) (i : Fin 3) (t : ℝ) :
    cdot w (x + t • EuclideanSpace.single i (1 : ℝ)) = cdot w x + (t : ℂ) * w i := by
  simp only [cdot, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

private lemma norm_cdot_le (w : Fin 3 → ℂ) (x : E3) :
    ‖cdot w x‖ ≤ (∑ i, ‖w i‖) * ‖x‖ := by
  unfold cdot
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

private lemma sphGauss_continuous : Continuous sphGauss := by
  unfold sphGauss
  fun_prop

private lemma integrable_norm_pow_gauss (m : ℕ) :
    Integrable (fun x : E3 => ‖x‖ ^ m * Real.exp (-‖x‖ ^ 2)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun r : ℝ => r ^ m * Real.exp (-r ^ 2))]
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := ((m + 2 : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  simp only [Real.rpow_natCast, neg_mul, one_mul] at h
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  ring

/-- Products of powers of two linear forms are integrable against the Gaussian weight. -/
private lemma integrable_cdot_gauss (u w : Fin 3 → ℂ) (a b : ℕ) :
    Integrable (fun x : E3 => cdot u x ^ a * cdot w x ^ b * sphGauss x) := by
  refine Integrable.mono'
    ((integrable_norm_pow_gauss (a + b)).const_mul
      ((∑ i, ‖u i‖) ^ a * (∑ i, ‖w i‖) ^ b))
    ((((cdot_continuous u).pow a).mul ((cdot_continuous w).pow b)).mul
      sphGauss_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, sphGauss, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖cdot u x‖ ^ a * ‖cdot w x‖ ^ b * Real.exp (-‖x‖ ^ 2) ≤
        ((∑ i, ‖u i‖) * ‖x‖) ^ a * ((∑ i, ‖w i‖) * ‖x‖) ^ b * Real.exp (-‖x‖ ^ 2) := by
      gcongr
      · exact norm_cdot_le u x
      · exact norm_cdot_le w x
    _ = _ := by
      rw [mul_pow, mul_pow, pow_add]
      ring

private lemma hasLineDerivAt_cdot_pow (w : Fin 3 → ℂ) (n : ℕ) (i : Fin 3) (x : E3) :
    HasLineDerivAt ℝ (fun y : E3 => cdot w y ^ n)
      ((n : ℂ) * cdot w x ^ (n - 1) * w i) x (EuclideanSpace.single i (1 : ℝ)) := by
  unfold HasLineDerivAt
  simp only [cdot_add_single]
  have h1 : HasDerivAt (fun t : ℝ => cdot w x + (t : ℂ) * w i) (w i) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (w i)).const_add
      (cdot w x)
  simpa using h1.fun_pow n

private lemma hasLineDerivAt_sphGauss (i : Fin 3) (x : E3) :
    HasLineDerivAt ℝ sphGauss (-2 * (x i : ℂ) * sphGauss x) x
      (EuclideanSpace.single i (1 : ℝ)) := by
  unfold HasLineDerivAt
  have hnorm (t : ℝ) :
      ‖x + t • (EuclideanSpace.single i (1 : ℝ) : E3)‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (t * x i) + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
    simp
  have h1 : HasDerivAt (fun t : ℝ => -(‖x‖ ^ 2 + 2 * (t * x i) + t ^ 2)) (-(2 * x i)) 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (x i)).const_mul 2).const_add
      (‖x‖ ^ 2)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
    exact h.fun_neg.congr_deriv (by simp)
  have h2 := h1.exp.ofReal_comp
  simp only [sphGauss, hnorm]
  refine h2.congr_deriv ?_
  simp
  ring

/-- Integration by parts in one coordinate. -/
private lemma gauss_moment_coord (w : Fin 3 → ℂ) (n : ℕ) (i : Fin 3) :
    2 * ∫ x : E3, (x i : ℂ) * cdot w x ^ n * sphGauss x =
      (n : ℂ) * w i * ∫ x : E3, cdot w x ^ (n - 1) * sphGauss x := by
  have hcoord (x : E3) : cdot (Pi.single i 1) x = (x i : ℂ) := by
    simp [cdot, Pi.single_apply]
  have hint1 : Integrable (fun x : E3 => cdot w x ^ (n - 1) * sphGauss x) := by
    simpa using integrable_cdot_gauss w w 0 (n - 1)
  have hint2 : Integrable (fun x : E3 => cdot w x ^ n * sphGauss x) := by
    simpa using integrable_cdot_gauss w w 0 n
  have hint3 : Integrable (fun x : E3 => (x i : ℂ) * cdot w x ^ n * sphGauss x) := by
    simpa [hcoord] using integrable_cdot_gauss (Pi.single i 1) w 1 n
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E3)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun y : E3 => cdot w y ^ n)
    (f' := fun x : E3 => (n : ℂ) * cdot w x ^ (n - 1) * w i)
    (g := sphGauss) (g' := fun x : E3 => -2 * (x i : ℂ) * sphGauss x)
    (v := EuclideanSpace.single i (1 : ℝ))
    ((hint1.const_mul ((n : ℂ) * w i)).congr (Filter.Eventually.of_forall fun x => by
      simp only [ContinuousLinearMap.mul_apply']
      ring))
    ((hint3.const_mul (-2)).congr (Filter.Eventually.of_forall fun x => by
      simp only [ContinuousLinearMap.mul_apply']
      ring))
    (by simpa only [ContinuousLinearMap.mul_apply'] using hint2)
    (fun x _ => hasLineDerivAt_cdot_pow w n i x)
    (fun x _ => hasLineDerivAt_sphGauss i x)
  simp only [ContinuousLinearMap.mul_apply'] at h
  have hl : (∫ x : E3, cdot w x ^ n * (-2 * (x i : ℂ) * sphGauss x)) =
      -2 * ∫ x : E3, (x i : ℂ) * cdot w x ^ n * sphGauss x := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  have hr : (∫ x : E3, (n : ℂ) * cdot w x ^ (n - 1) * w i * sphGauss x) =
      (n : ℂ) * w i * ∫ x : E3, cdot w x ^ (n - 1) * sphGauss x := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hl, hr] at h
  linear_combination -h

/-- The recurrence for Gaussian moments of a linear form. -/
private lemma gauss_moment_recurrence (w : Fin 3 → ℂ) (n : ℕ) :
    2 * ∫ x : E3, cdot w x ^ (n + 1) * sphGauss x =
      (n : ℂ) * (∑ i, w i ^ 2) * ∫ x : E3, cdot w x ^ (n - 1) * sphGauss x := by
  have hcoord (i : Fin 3) (x : E3) : cdot (Pi.single i 1) x = (x i : ℂ) := by
    simp [cdot, Pi.single_apply]
  have hint (i : Fin 3) :
      Integrable (fun x : E3 => w i * ((x i : ℂ) * cdot w x ^ n * sphGauss x)) := by
    have h := integrable_cdot_gauss (Pi.single i 1) w 1 n
    simp only [hcoord, pow_one] at h
    exact h.const_mul (w i)
  have hsplit : (∫ x : E3, cdot w x ^ (n + 1) * sphGauss x) =
      ∑ i, w i * ∫ x : E3, (x i : ℂ) * cdot w x ^ n * sphGauss x := by
    simp only [← integral_const_mul]
    rw [← integral_finset_sum _ (fun i _ => hint i)]
    congr 1
    ext x
    rw [pow_succ']
    nth_rewrite 1 [cdot]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination w i * gauss_moment_coord w n i

/-- Polar coordinates for Gaussian moments of a linear form. -/
private lemma gauss_moment_polar (w : Fin 3 → ℂ) (m : ℕ) :
    ∫ x : E3, cdot w x ^ m * sphGauss x =
      (∫ θ : Metric.sphere (0 : E3) 1,
        cdot w (θ : E3) ^ m ∂(volume : Measure E3).toSphere) * (sphRadial m : ℂ) := by
  have hrad : (∫ r : Set.Ioi (0 : ℝ),
      (((r : ℝ) ^ m * Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) = (sphRadial m : ℂ) := by
    rw [integral_complex_ofReal, sphRadial]
    congr 1
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
        Real.toNNReal (a ^ (Module.finrank ℝ E3 - 1)) • (a ^ m * Real.exp (-a ^ 2))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0.le _), smul_eq_mul]
    ring
  calc
    ∫ x : E3, cdot w x ^ m * sphGauss x =
        ∫ x : ({(0 : E3)}ᶜ : Set E3), cdot w (x : E3) ^ m * sphGauss (x : E3)
          ∂((volume : Measure E3).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E3 => cdot w x ^ m * sphGauss x), restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ),
          cdot w (p.1 : E3) ^ m *
            (((p.2 : ℝ) ^ m * Real.exp (-(p.2 : ℝ) ^ 2) : ℝ) : ℂ)
          ∂((volume : Measure E3).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
      rw [← (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)]
      congr 1
      ext x
      have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      have hxC : ((‖(x : E3)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
      simp only [homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, cdot_smul, sphGauss]
      have hxm : ((‖(x : E3)‖ : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m hxC
      push_cast
      rw [mul_pow, inv_pow]
      field_simp
    _ = _ := by
      rw [integral_prod_mul (μ := (volume : Measure E3).toSphere)
        (ν := Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))
        (fun θ : Metric.sphere (0 : E3) 1 => cdot w (θ : E3) ^ m)
        (fun r : Set.Ioi (0 : ℝ) =>
          (((r : ℝ) ^ m * Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ)), hrad]

/-- The recurrence for the unnormalized surface measure. -/
private lemma toSphere_moment_recurrence (w : Fin 3 → ℂ) (n : ℕ) :
    ((n : ℂ) + 2) * (∫ θ : Metric.sphere (0 : E3) 1,
      cdot w (θ : E3) ^ (n + 1) ∂(volume : Measure E3).toSphere) =
      (n : ℂ) * (∑ i, w i ^ 2) *
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ (n - 1) ∂(volume : Measure E3).toSphere) := by
  have h := gauss_moment_recurrence w n
  rw [gauss_moment_polar, gauss_moment_polar] at h
  cases n with
  | zero =>
    have hR : (sphRadial (0 + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (sphRadial_pos (0 + 1)).ne'
    simp only [Nat.cast_zero, zero_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hR,
      or_false] at h
    rw [h]
    simp
  | succ k =>
    have hR : (sphRadial k : ℂ) ≠ 0 := by
      exact_mod_cast (sphRadial_pos k).ne'
    have hstep : 2 * (sphRadial (k + 1 + 1) : ℂ) = ((k : ℂ) + 3) * (sphRadial k : ℂ) := by
      exact_mod_cast sphRadial_step k
    simp only [Nat.add_sub_cancel] at h ⊢
    apply mul_right_cancel₀ hR
    push_cast at h ⊢
    linear_combination h - (∫ θ : Metric.sphere (0 : E3) 1,
      cdot w (θ : E3) ^ (k + 1 + 1) ∂(volume : Measure E3).toSphere) * hstep

/-- The two-step recurrence for spherical moments, including the vanishing first moment. -/
private lemma sphere_cdot_moment_recurrence (w : Fin 3 → ℂ) (n : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      cdot w (θ : E3) ^ (n + 1) ∂sphereMeasure) =
      (n : ℂ) * (∑ i, w i ^ 2) *
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ (n - 1) ∂sphereMeasure) /
        ((n : ℂ) + 2) := by
  have hn : (n : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show n + 2 ≠ 0 by omega)
  rw [eq_div_iff hn]
  simp only [sphereMeasure, integral_smul_measure, Complex.real_smul]
  linear_combination
    (((((volume : Measure E3).toSphere Set.univ)⁻¹).toReal : ℝ) : ℂ) *
      toSphere_moment_recurrence w n

theorem integral_sphere_cdot_pow (w : Fin 3 → ℂ) (n : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, cdot w (θ : E3) ^ n ∂sphereMeasure =
      if Even n then (∑ i, w i ^ 2) ^ (n / 2) / ((n : ℂ) + 1) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [sphere_cdot_moment_recurrence w n]
      cases n with
      | zero =>
        simp
      | succ k =>
        rw [show k.succ - 1 = k by omega, ih k (by omega)]
        by_cases he : Even k
        · have he2 : Even (k + 1 + 1) := by
            obtain ⟨j, hj⟩ := he
            exact ⟨j + 1, by omega⟩
          have hhalf : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
          rw [if_pos he, if_pos he2, hhalf]
          simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
          have hd : (k : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (show k + 1 ≠ 0 by omega)
          have hcancel :
              ((k : ℂ) + 1) * (∑ i, w i ^ 2) *
                  ((∑ i, w i ^ 2) ^ (k / 2) / ((k : ℂ) + 1)) =
                (∑ i, w i ^ 2) ^ (k / 2 + 1) := by
            rw [pow_succ]
            field_simp [hd]
            <;> ring
          rw [hcancel]
          congr 1 <;> ring
        · have he2 : ¬ Even (k + 1 + 1) := by
            intro h
            apply he
            obtain ⟨j, hj⟩ := h
            exact ⟨j - 1, by omega⟩
          simp [he, he2]

private lemma integral_sphere_null_cdot_pow
    (z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (n : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, cdot z (θ : E3) ^ n ∂sphereMeasure =
      if n = 0 then 1 else 0 := by
  rw [integral_sphere_cdot_pow]
  by_cases hn : n = 0
  · subst n
    simp
  · by_cases he : Even n
    · have hhalf : n / 2 ≠ 0 := by
        obtain ⟨k, hk⟩ := he
        omega
      simp [hn, he, hz, hhalf]
    · simp [hn, he]

/-- The scalar exponential series, isolated from the integration argument. -/
private lemma sphere_hasSum_cexp (a : ℂ) :
    HasSum (fun n : ℕ => a ^ n / (n ! : ℂ)) (cexp a) := by
  simpa only [Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp a)

/-- Termwise integration of the exponential series on the compact sphere. -/
private lemma integral_sphere_planeWave_eq_tsum (w : Fin 3 → ℂ) :
    ∫ θ : Metric.sphere (0 : E3) 1, planeWave w (θ : E3) ∂sphereMeasure =
      ∑' n : ℕ,
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ n ∂sphereMeasure) / (n ! : ℂ) := by
  letI : CompactSpace (Metric.sphere (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  let f : ContinuousMap (Metric.sphere (0 : E3) 1) ℂ :=
    ⟨fun θ => cdot w (θ : E3), by
      unfold cdot
      fun_prop⟩
  have hsum :
      HasSum
        (fun n : ℕ =>
          ∫ θ : Metric.sphere (0 : E3) 1,
            cdot w (θ : E3) ^ n / (n ! : ℂ) ∂sphereMeasure)
        (∫ θ : Metric.sphere (0 : E3) 1,
          planeWave w (θ : E3) ∂sphereMeasure) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => ‖f‖ ^ n / (n ! : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro n
      change AEStronglyMeasurable
        (fun θ => f θ ^ n / (n ! : ℂ)) sphereMeasure
      exact ((f.continuous.pow n).div_const _).aestronglyMeasurable
    · intro n
      filter_upwards [] with θ
      change ‖f θ ^ n / (n ! : ℂ)‖ ≤ ‖f‖ ^ n / (n ! : ℝ)
      simpa only [norm_div, norm_pow, Complex.norm_natCast] using
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg (f θ)) (f.norm_coe_le_norm θ) n)
          (Nat.cast_nonneg (n !))
    · exact Filter.Eventually.of_forall
        (fun _ => Real.summable_pow_div_factorial ‖f‖)
    · exact integrable_const _
    · filter_upwards [] with θ
      simpa only [planeWave] using
        sphere_hasSum_cexp (cdot w (θ : E3))
  calc
    _ = ∑' n : ℕ,
        ∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ n / (n ! : ℂ) ∂sphereMeasure :=
      hsum.tsum_eq.symm
    _ = _ := by
      simp only [div_eq_mul_inv, integral_mul_const]

/-- Reindex a series supported on the even natural numbers. -/
private lemma sphere_tsum_even (f : ℕ → ℂ) :
    (∑' n : ℕ, if Even n then f (n / 2) else 0) = ∑' j : ℕ, f j := by
  classical
  have hi : Function.Injective (fun j : ℕ => 2 * j) := by
    intro j k hjk
    change 2 * j = 2 * k at hjk
    omega
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun j : ℕ => 2 * j)) :
      (if Even n then f (n / 2) else 0) = 0 := by
    have hne : ¬ Even n := by
      rintro ⟨k, hk⟩
      apply hn
      refine ⟨k, ?_⟩
      change 2 * k = n
      omega
    simp [hne]
  have hcomp (j : ℕ) :
      (if Even (2 * j) then f ((2 * j) / 2) else 0) = f j := by
    have he : Even (2 * j) := ⟨j, by omega⟩
    have hdiv : (2 * j) / 2 = j := by omega
    rw [if_pos he, hdiv]
  have hreindex :
      (∑' j : ℕ, if Even (2 * j) then f ((2 * j) / 2) else 0) =
        ∑' n : ℕ, if Even n then f (n / 2) else 0 := by
    refine hi.tsum_eq
      (f := fun n : ℕ => if Even n then f (n / 2) else 0) ?_
    intro n hn
    by_contra hnot
    change (if Even n then f (n / 2) else 0) ≠ 0 at hn
    exact hn (hzero n hnot)
  simpa only [hcomp] using hreindex.symm

theorem integral_sphere_planeWave (w : Fin 3 → ℂ) :
    ∫ θ : Metric.sphere (0 : E3) 1, planeWave w (θ : E3) ∂sphereMeasure =
      ∑' j : ℕ, (∑ i, w i ^ 2) ^ j / ((2 * j + 1)! : ℂ) := by
  classical
  rw [integral_sphere_planeWave_eq_tsum w]
  simp_rw [integral_sphere_cdot_pow]
  calc
    _ = ∑' n : ℕ, if Even n then
        (∑ i, w i ^ 2) ^ (n / 2) / ((2 * (n / 2) + 1)! : ℂ)
      else 0 := by
        apply tsum_congr
        intro n
        by_cases hn : Even n
        · have hn' : 2 * (n / 2) = n := by
            obtain ⟨k, hk⟩ := hn
            omega
          simp only [if_pos hn, hn']
          simp only [div_div, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
        · simp [hn]
    _ = _ := sphere_tsum_even
      (fun j => (∑ i, w i ^ 2) ^ j / ((2 * j + 1)! : ℂ))

/-- Continuous scalar functions on the sphere are integrable for its probability measure. -/
private lemma sphere_integrable_continuous
    (f : Metric.sphere (0 : E3) 1 → ℂ) (hf : Continuous f) :
    Integrable f sphereMeasure := by
  letI : CompactSpace (Metric.sphere (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  let F : ContinuousMap (Metric.sphere (0 : E3) 1) ℂ := ⟨f, hf⟩
  exact
    (integrable_const ‖F‖ :
      Integrable (fun _ : Metric.sphere (0 : E3) 1 => ‖F‖) sphereMeasure).mono'
      hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun θ => F.norm_coe_le_norm θ))

/-- Compare coefficients in the moment of `t z + z'`, when both vectors are null. -/
private lemma integral_sphere_null_mixed_choose
    (z z' : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0)
    (hz' : ∑ i, z' i ^ 2 = 0) (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℂ) *
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot z (θ : E3) ^ k * cdot z' (θ : E3) ^ (n - k) ∂sphereMeasure) =
      if Even n then
        if n / 2 = k then
          (2 * ∑ i, z i * z' i) ^ (n / 2) / ((n : ℂ) + 1)
        else 0
      else 0 := by
  classical
  let m : ℕ → ℂ := fun j =>
    ∫ θ : Metric.sphere (0 : E3) 1,
      cdot z (θ : E3) ^ j * cdot z' (θ : E3) ^ (n - j) ∂sphereMeasure
  let b : ℂ := 2 * ∑ i, z i * z' i
  let p : Polynomial ℂ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.monomial j ((n.choose j : ℂ) * m j)
  let q : Polynomial ℂ :=
    if Even n then
      Polynomial.monomial (n / 2) (b ^ (n / 2) / ((n : ℂ) + 1))
    else 0
  have hpq : p = q := by
    apply Polynomial.funext
    intro t
    have hlin (θ : Metric.sphere (0 : E3) 1) :
        cdot (fun i => t * z i + z' i) (θ : E3) =
          t * cdot z (θ : E3) + cdot z' (θ : E3) := by
      simp only [cdot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    have hquad :
        (∑ i, (t * z i + z' i) ^ 2) = t * b := by
      calc
        _ = ∑ i,
            (t ^ 2 * z i ^ 2 + t * (2 * (z i * z' i)) + z' i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = t ^ 2 * (∑ i, z i ^ 2) +
            t * (2 * ∑ i, z i * z' i) + (∑ i, z' i ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = t * b := by
          rw [hz, hz']
          dsimp [b]
          ring
    have hbinom :
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot (fun i => t * z i + z' i) (θ : E3) ^ n ∂sphereMeasure) =
          ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * m j) * t ^ j := by
      calc
        _ = ∫ θ : Metric.sphere (0 : E3) 1,
            ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : ℂ) *
                (cdot z (θ : E3) ^ j * cdot z' (θ : E3) ^ (n - j))) *
                t ^ j ∂sphereMeasure := by
          apply integral_congr_ae
          filter_upwards [] with θ
          rw [hlin, add_pow]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mul_pow]
          ring
        _ = _ := by
          rw [integral_finset_sum _ (fun j hj =>
            sphere_integrable_continuous _ (by
              unfold cdot
              fun_prop))]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [integral_mul_const, integral_const_mul, m]
    calc
      p.eval t =
          ∫ θ : Metric.sphere (0 : E3) 1,
            cdot (fun i => t * z i + z' i) (θ : E3) ^ n ∂sphereMeasure := by
        rw [hbinom]
        simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
      _ = q.eval t := by
        rw [integral_sphere_cdot_pow, hquad]
        by_cases hn : Even n
        · simp only [q, if_pos hn, Polynomial.eval_monomial, mul_pow]
          ring
        · simp [q, hn]
  have hc := congrArg (fun r : Polynomial ℂ => r.coeff k) hpq
  have hlt : k < n + 1 := by omega
  by_cases hn : Even n <;>
    simpa [p, q, m, b, hn, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Finset.mem_range, hlt, eq_comm] using hc

theorem integral_sphere_cdot_pow_mul_cdot_pow (z z' : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0)
    (hz' : ∑ i, z' i ^ 2 = 0) (l l' : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, cdot z (θ : E3) ^ l * cdot z' (θ : E3) ^ l' ∂sphereMeasure =
      if l = l' then (l ! : ℂ) ^ 2 * (2 * ∑ i, z i * z' i) ^ l / ((2 * l + 1)! : ℂ) else 0 := by
  classical
  have hc := integral_sphere_null_mixed_choose z z' hz hz' (l + l') l (by omega)
  have hsub : l + l' - l = l' := by omega
  rw [hsub] at hc
  have hchoose : ((l + l').choose l : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.ne_of_gt (Nat.choose_pos (show l ≤ l + l' by omega)))
  by_cases hll : l = l'
  · subst l'
    rw [if_pos rfl]
    have he : Even (l + l) := ⟨l, rfl⟩
    have hhalf : (l + l) / 2 = l := by omega
    simp only [if_pos he, hhalf, if_pos rfl, ↓reduceIte] at hc
    have hsum : l + l = 2 * l := by omega
    rw [hsum] at hc hchoose
    have hsub2 : 2 * l - l = l := by omega
    have hfacN :
        (2 * l).choose l * l ! * l ! = (2 * l)! := by
      have h := Nat.choose_mul_factorial_mul_factorial
        (show l ≤ 2 * l by omega)
      simpa only [hsub2] using h
    have hfac :
        ((2 * l).choose l : ℂ) * (l ! : ℂ) ^ 2 = ((2 * l)! : ℂ) := by
      simpa only [Nat.cast_mul, pow_two, mul_assoc] using
        congrArg (fun a : ℕ => (a : ℂ)) hfacN
    have hden :
        ((2 * l + 1)! : ℂ) =
          (((2 * l : ℕ) : ℂ) + 1) *
            (((2 * l).choose l : ℂ) * (l ! : ℂ) ^ 2) := by
      rw [hfac]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfact : (l ! : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero l)
    have hn : (((2 * l : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show 2 * l + 1 ≠ 0 by omega)
    apply mul_left_cancel₀ hchoose
    rw [hc, hden]
    field_simp [hchoose, hfact, hn]
    <;> ring
  · rw [if_neg hll]
    by_cases he : Even (l + l')
    · have hhalf : (l + l') / 2 ≠ l := by
        intro hh
        obtain ⟨j, hj⟩ := he
        apply hll
        omega
      have hzero := hc
      simp only [if_pos he, if_neg hhalf] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hchoose
    · have hzero := hc
      simp only [if_neg he] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hchoose

/-- The exponential series can also be integrated after multiplication by a fixed power. -/
private lemma integral_sphere_planeWave_mul_cdot_pow_eq_tsum
    (w z : Fin 3 → ℂ) (l : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1,
        planeWave w (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure =
      ∑' n : ℕ,
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l ∂sphereMeasure) /
          (n ! : ℂ) := by
  letI : CompactSpace (Metric.sphere (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  let f : ContinuousMap (Metric.sphere (0 : E3) 1) ℂ :=
    ⟨fun θ => cdot w (θ : E3), by
      unfold cdot
      fun_prop⟩
  let g : ContinuousMap (Metric.sphere (0 : E3) 1) ℂ :=
    ⟨fun θ => cdot z (θ : E3) ^ l, by
      unfold cdot
      fun_prop⟩
  have hsum :
      HasSum
        (fun n : ℕ =>
          ∫ θ : Metric.sphere (0 : E3) 1,
            (cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l) /
              (n ! : ℂ) ∂sphereMeasure)
        (∫ θ : Metric.sphere (0 : E3) 1,
          planeWave w (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => (‖f‖ ^ n / (n ! : ℝ)) * ‖g‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      change AEStronglyMeasurable
        (fun θ => (f θ ^ n * g θ) / (n ! : ℂ)) sphereMeasure
      exact (((f.continuous.pow n).mul g.continuous).div_const _).aestronglyMeasurable
    · intro n
      filter_upwards [] with θ
      change ‖(f θ ^ n * g θ) / (n ! : ℂ)‖ ≤
        (‖f‖ ^ n / (n ! : ℝ)) * ‖g‖
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      calc
        ‖f θ‖ ^ n * ‖g θ‖ / (n ! : ℝ) ≤
            (‖f‖ ^ n * ‖g‖) / (n ! : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n !))
          exact mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg (f θ)) (f.norm_coe_le_norm θ) n)
            (g.norm_coe_le_norm θ)
            (norm_nonneg (g θ))
            (pow_nonneg (norm_nonneg f) n)
        _ = (‖f‖ ^ n / (n ! : ℝ)) * ‖g‖ := by ring
    · exact Filter.Eventually.of_forall
        (fun _ => (Real.summable_pow_div_factorial ‖f‖).mul_right ‖g‖)
    · exact integrable_const _
    · filter_upwards [] with θ
      have hterm (n : ℕ) :
          (cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l) / (n ! : ℂ) =
            (cdot w (θ : E3) ^ n / (n ! : ℂ)) * cdot z (θ : E3) ^ l := by
        ring
      simpa only [hterm, planeWave] using
        (sphere_hasSum_cexp (cdot w (θ : E3))).mul_right
          (cdot z (θ : E3) ^ l)
  calc
    _ = ∑' n : ℕ,
        ∫ θ : Metric.sphere (0 : E3) 1,
          (cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l) /
            (n ! : ℂ) ∂sphereMeasure :=
      hsum.tsum_eq.symm
    _ = _ := by
      simp only [div_eq_mul_inv, integral_mul_const]

/-- When the exponential's vector is also null, only one exponential coefficient survives. -/
private lemma integral_sphere_planeWave_mul_cdot_pow_of_null
    (w z : Fin 3 → ℂ) (hw : ∑ i, w i ^ 2 = 0)
    (hz : ∑ i, z i ^ 2 = 0) (l : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1,
        planeWave w (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure =
      (l ! : ℂ) * (2 * ∑ i, w i * z i) ^ l / ((2 * l + 1)! : ℂ) := by
  rw [integral_sphere_planeWave_mul_cdot_pow_eq_tsum]
  calc
    _ = (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ l * cdot z (θ : E3) ^ l ∂sphereMeasure) /
          (l ! : ℂ) := by
      apply tsum_eq_single l
      intro n hn
      rw [integral_sphere_cdot_pow_mul_cdot_pow w z hw hz n l]
      simp [hn]
    _ = _ := by
      rw [integral_sphere_cdot_pow_mul_cdot_pow w z hw hz l l]
      simp only [if_pos rfl, ite_true]
      have hf : (l ! : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_ne_zero l)
      have hd : ((2 * l + 1)! : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_ne_zero (2 * l + 1))
      field_simp [hf, hd]
      <;> ring

/-- Coefficient comparison for one null vector and one unrestricted vector. -/
private lemma sphere_mixed_moment_choose
    (w z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0)
    (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℂ) *
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot w (θ : E3) ^ (n - k) * cdot z (θ : E3) ^ k ∂sphereMeasure) =
      if Even n then
        ((n / 2).choose k : ℂ) * (2 * ∑ i, w i * z i) ^ k *
          (∑ i, w i ^ 2) ^ (n / 2 - k) / ((n : ℂ) + 1)
      else 0 := by
  classical
  let m : ℕ → ℂ := fun j =>
    ∫ θ : Metric.sphere (0 : E3) 1,
      cdot w (θ : E3) ^ (n - j) * cdot z (θ : E3) ^ j ∂sphereMeasure
  let a : ℂ := ∑ i, w i ^ 2
  let b : ℂ := 2 * ∑ i, w i * z i
  let p : Polynomial ℂ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.monomial j ((n.choose j : ℂ) * m j)
  let q : Polynomial ℂ :=
    if Even n then
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.monomial j
          (((n / 2).choose j : ℂ) * b ^ j * a ^ (n / 2 - j) /
            ((n : ℂ) + 1))
    else 0
  have hpq : p = q := by
    apply Polynomial.funext
    intro t
    have hlin (θ : Metric.sphere (0 : E3) 1) :
        cdot (fun i => t * z i + w i) (θ : E3) =
          t * cdot z (θ : E3) + cdot w (θ : E3) := by
      simp only [cdot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    have hquad :
        (∑ i, (t * z i + w i) ^ 2) = t * b + a := by
      calc
        _ = ∑ i,
            (t ^ 2 * z i ^ 2 + t * (2 * (w i * z i)) + w i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = t ^ 2 * (∑ i, z i ^ 2) +
            t * (2 * ∑ i, w i * z i) + (∑ i, w i ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = t * b + a := by
          rw [hz]
          dsimp [a, b]
          ring
    have hbinom :
        (∫ θ : Metric.sphere (0 : E3) 1,
          cdot (fun i => t * z i + w i) (θ : E3) ^ n ∂sphereMeasure) =
          ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * m j) * t ^ j := by
      calc
        _ = ∫ θ : Metric.sphere (0 : E3) 1,
            ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : ℂ) *
                (cdot w (θ : E3) ^ (n - j) * cdot z (θ : E3) ^ j)) *
                t ^ j ∂sphereMeasure := by
          apply integral_congr_ae
          filter_upwards [] with θ
          rw [hlin, add_pow]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mul_pow]
          ring
        _ = _ := by
          rw [integral_finset_sum _ (fun j hj =>
            sphere_integrable_continuous _ (by
              unfold cdot
              fun_prop))]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [integral_mul_const, integral_const_mul, m]
    have hqeval (hn : Even n) :
        q.eval t = (t * b + a) ^ (n / 2) / ((n : ℂ) + 1) := by
      simp only [q, if_pos hn, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
      rw [add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [mul_pow]
      ring
    calc
      p.eval t =
          ∫ θ : Metric.sphere (0 : E3) 1,
            cdot (fun i => t * z i + w i) (θ : E3) ^ n ∂sphereMeasure := by
        rw [hbinom]
        simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
      _ = q.eval t := by
        rw [integral_sphere_cdot_pow, hquad]
        by_cases hn : Even n
        · rw [if_pos hn, hqeval hn]
        · simp [q, hn]
  have hc := congrArg (fun r : Polynomial ℂ => r.coeff k) hpq
  have hlt : k < n + 1 := by omega
  by_cases hn : Even n
  · by_cases hkh : k ≤ n / 2
    · have hkh' : k < n / 2 + 1 := by omega
      simpa [p, q, m, a, b, hn, Polynomial.finset_sum_coeff,
        Polynomial.coeff_monomial, Finset.mem_range, hlt, hkh', eq_comm] using hc
    · have hkh' : ¬ k < n / 2 + 1 := by omega
      have hchoose : (n / 2).choose k = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simpa [p, q, m, a, b, hn, Polynomial.finset_sum_coeff,
        Polynomial.coeff_monomial, Finset.mem_range, hlt, hkh',
        hchoose, eq_comm] using hc
  · simpa [p, q, m, a, b, hn, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Finset.mem_range, hlt, eq_comm] using hc

/-- The coefficient identity after division by the exponential factorial. -/
private lemma sphere_mixed_moment_div_factorial
    (w z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (n l : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
        cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l ∂sphereMeasure) /
        (n ! : ℂ) =
      if Even (n + l) then
        (l ! : ℂ) * (2 * ∑ i, w i * z i) ^ l *
          (((n + l) / 2).choose l : ℂ) *
          (∑ i, w i ^ 2) ^ ((n + l) / 2 - l) /
          ((n + l + 1)! : ℂ)
      else 0 := by
  have hc := sphere_mixed_moment_choose w z hz (n + l) l (by omega)
  have hsub : n + l - l = n := by omega
  rw [hsub] at hc
  have hchoose : ((n + l).choose l : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.ne_of_gt (Nat.choose_pos (show l ≤ n + l by omega)))
  have hfacN :
      (n + l).choose l * l ! * n ! = (n + l)! := by
    have h := Nat.choose_mul_factorial_mul_factorial
      (show l ≤ n + l by omega)
    simpa only [hsub] using h
  have hfac :
      ((n + l).choose l : ℂ) * (l ! : ℂ) * (n ! : ℂ) =
        ((n + l)! : ℂ) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun a : ℕ => (a : ℂ)) hfacN
  have hden :
      ((n + l + 1)! : ℂ) =
        (((n + l : ℕ) : ℂ) + 1) *
          (((n + l).choose l : ℂ) * (l ! : ℂ) * (n ! : ℂ)) := by
    rw [hfac]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hlf : (l ! : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero l)
  have hnf : (n ! : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hn1 : (((n + l : ℕ) : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show n + l + 1 ≠ 0 by omega)
  by_cases he : Even (n + l)
  · simp only [if_pos he] at hc ⊢
    apply mul_left_cancel₀ hchoose
    rw [← mul_div_assoc, hc, hden]
    field_simp [hchoose, hlf, hnf, hn1]
    <;> ring
  · simp only [if_neg he] at hc ⊢
    have hzero := (mul_eq_zero.mp hc).resolve_left hchoose
    rw [hzero, zero_div]

private lemma sphere_choose_add_symm (l j : ℕ) :
    (l + j).choose l = (l + j).choose j := by
  apply mul_right_cancel₀
    (mul_ne_zero (Nat.factorial_ne_zero l) (Nat.factorial_ne_zero j))
  have hsub1 : l + j - l = j := by omega
  have hsub2 : l + j - j = l := by omega
  calc
    _ = (l + j)! := by
      have h := Nat.choose_mul_factorial_mul_factorial
        (show l ≤ l + j by omega)
      simpa only [hsub1, mul_assoc] using h
    _ = _ := by
      have h := Nat.choose_mul_factorial_mul_factorial
        (show j ≤ l + j by omega)
      simpa only [hsub2, mul_comm, mul_left_comm, mul_assoc] using h.symm

/-- The remaining mixed-moment series identity for a non-null exponential vector. -/
private lemma sphere_mixed_moment_series_of_nonnull
    (w z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (l : ℕ)
    (hl : l ≠ 0) (hw : ∑ i, w i ^ 2 ≠ 0) :
    (∑' n : ℕ,
      (∫ θ : Metric.sphere (0 : E3) 1,
        cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l ∂sphereMeasure) /
        (n ! : ℂ)) =
      (l ! : ℂ) * (2 * ∑ i, w i * z i) ^ l *
        ∑' n : ℕ, ((l + n).choose n : ℂ) * (∑ i, w i ^ 2) ^ n /
          ((2 * l + 2 * n + 1)! : ℂ) := by
  classical
  let g : ℕ → ℂ := fun n =>
    (∫ θ : Metric.sphere (0 : E3) 1,
      cdot w (θ : E3) ^ n * cdot z (θ : E3) ^ l ∂sphereMeasure) /
      (n ! : ℂ)
  let c : ℂ := (l ! : ℂ) * (2 * ∑ i, w i * z i) ^ l
  let f : ℕ → ℂ := fun j =>
    ((l + j).choose j : ℂ) * (∑ i, w i ^ 2) ^ j /
      ((2 * l + 2 * j + 1)! : ℂ)
  have hi : Function.Injective (fun j : ℕ => l + 2 * j) := by
    intro j k hjk
    change l + 2 * j = l + 2 * k at hjk
    omega
  have hcomp (j : ℕ) : g (l + 2 * j) = c * f j := by
    dsimp only [g, c, f]
    rw [sphere_mixed_moment_div_factorial w z hz (l + 2 * j) l]
    have he : Even (l + 2 * j + l) := ⟨l + j, by omega⟩
    have hhalf : (l + 2 * j + l) / 2 = l + j := by omega
    have hexp : l + j - l = j := by omega
    have hindex : l + 2 * j + l + 1 = 2 * l + 2 * j + 1 := by omega
    rw [if_pos he, hhalf, hexp, hindex, sphere_choose_add_symm l j]
    ring
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun j : ℕ => l + 2 * j)) :
      g n = 0 := by
    dsimp only [g]
    rw [sphere_mixed_moment_div_factorial w z hz n l]
    by_cases he : Even (n + l)
    · rw [if_pos he]
      have hlt : (n + l) / 2 < l := by
        by_contra hnot
        have hle : l ≤ (n + l) / 2 := by omega
        obtain ⟨k, hk⟩ := he
        apply hn
        refine ⟨k - l, ?_⟩
        change l + 2 * (k - l) = n
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · rw [if_neg he]
  have hreindex :
      (∑' j : ℕ, g (l + 2 * j)) = ∑' n : ℕ, g n := by
    refine hi.tsum_eq (f := g) ?_
    intro n hn
    by_contra hnot
    exact hn (hzero n hnot)
  change (∑' n : ℕ, g n) = c * ∑' j : ℕ, f j
  calc
    _ = ∑' j : ℕ, g (l + 2 * j) := hreindex.symm
    _ = ∑' j : ℕ, c * f j := tsum_congr hcomp
    _ = _ := by rw [tsum_mul_left]

/-- The mixed moments of two linear forms with a null vector. -/
theorem integral_sphere_planeWave_mul_cdot_pow (w z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (l : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, planeWave w (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure =
      (l ! : ℂ) * (2 * ∑ i, w i * z i) ^ l *
        ∑' n : ℕ, ((l + n).choose n : ℂ) * (∑ i, w i ^ 2) ^ n / ((2 * l + 2 * n + 1)! : ℂ) := by
  by_cases hl : l = 0
  · subst l
    simpa using integral_sphere_planeWave w
  · by_cases hz0 : z = 0
    · subst z
      simp [cdot, hl]
    · by_cases hw0 : w = 0
      · subst w
        simpa [planeWave, cdot, hl] using
          integral_sphere_null_cdot_pow z hz l
      · by_cases hw : ∑ i, w i ^ 2 = 0
        · rw [integral_sphere_planeWave_mul_cdot_pow_of_null w z hw hz l, hw]
          have hs :
              (∑' n : ℕ, ((l + n).choose n : ℂ) * (0 : ℂ) ^ n /
                ((2 * l + 2 * n + 1)! : ℂ)) =
                1 / ((2 * l + 1)! : ℂ) := by
            calc
              _ = ((l + 0).choose 0 : ℂ) * (0 : ℂ) ^ 0 /
                  ((2 * l + 2 * 0 + 1)! : ℂ) := by
                apply tsum_eq_single 0
                intro n hn
                simp [hn]
              _ = _ := by simp
          rw [hs]
          ring
        · rw [integral_sphere_planeWave_mul_cdot_pow_eq_tsum]
          exact sphere_mixed_moment_series_of_nonnull w z hz l hl hw

end MaxwellCapacity
