/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs
public import MaxwellCapacity.Harmonics.SphereInt
public import MaxwellCapacity.Waves.WaveDefs

/-! Two scalar densities give an electric current whose two polarizations decouple. -/

@[expose] public section

open MeasureTheory Complex

namespace MaxwellCapacity

/-- The two polarization vectors of the wave vector `w`: `w × e₃` and `w × (w × e₃) / k`. -/
noncomputable def polOne (w : Fin 3 → ℂ) : Fin 3 → ℂ := ![w 1, -w 0, 0]
noncomputable def polTwo (k : ℝ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![w 2 * w 0 / k, w 2 * w 1 / k, -(w 0 ^ 2 + w 1 ^ 2) / k]

/-- The projector `I + k⁻² w wᵀ` in terms of the two polarizations, on the cone `w · w = -k²`. -/
theorem projector_eq (k : ℝ) (hk : 0 < k) (w : Fin 3 → ℂ) (hw : ∑ i, w i ^ 2 = -(k : ℂ) ^ 2) (i j : Fin 3) :
    -(w 0 ^ 2 + w 1 ^ 2) * ((if i = j then 1 else 0) + w i * w j / (k : ℂ) ^ 2) =
      polTwo k w i * polTwo k w j - polOne w i * polOne w j := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Fin.sum_univ_three] at hw
  fin_cases i <;> fin_cases j <;> simp [polOne, polTwo] <;> field_simp
  · linear_combination (-(w 0 ^ 2)) * hw
  · linear_combination (-(w 0 * w 1)) * hw
  · linear_combination (-(w 0 * w 1)) * hw
  · linear_combination (-(w 1 ^ 2)) * hw
  · linear_combination (-(w 0 ^ 2 + w 1 ^ 2)) * hw

/-! ### Plane waves -/

/-- The linear form `x ↦ w · x` as a continuous linear map. -/
private noncomputable def cdotL (w : Fin 3 → ℂ) : Space3 →L[ℝ] ℂ :=
  ∑ i, w i • (Complex.ofRealCLM ∘L (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ))

private lemma cdotL_apply (w : Fin 3 → ℂ) (x : Space3) : cdotL w x = cdot w x := by
  simp [cdotL, cdot]

private lemma planeWave_eq (w : Fin 3 → ℂ) : planeWave w = fun x : Space3 => cexp (cdotL w x) := by
  funext x
  rw [planeWave, cdotL_apply]

private lemma cdotL_single (w : Fin 3 → ℂ) (i : Fin 3) : cdotL w (EuclideanSpace.single i 1) = w i := by
  rw [cdotL_apply, cdot, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma contDiff_planeWave (w : Fin 3 → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (planeWave w) := by
  rw [planeWave_eq]
  exact (cdotL w).contDiff.cexp

private lemma planeWave_add (w : Fin 3 → ℂ) (x y : Space3) :
    planeWave w (x + y) = planeWave w x * planeWave w y := by
  simp only [planeWave_eq, map_add, Complex.exp_add]

private lemma planeWave_smul (w : Fin 3 → ℂ) (r : ℝ) (x : Space3) :
    planeWave w (r • x) = planeWave (fun i => (r : ℂ) * w i) x := by
  simp only [planeWave, cdot, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma fderiv_planeWave (w : Fin 3 → ℂ) (x : Space3) (i : Fin 3) :
    fderiv ℝ (planeWave w) x (EuclideanSpace.single i 1) = w i * planeWave w x := by
  have h : HasFDerivAt (planeWave w) (cexp (cdotL w x) • cdotL w) x := by
    rw [planeWave_eq]
    exact (cdotL w).hasFDerivAt.cexp
  rw [h.fderiv, smul_apply, cdotL_single, planeWave_eq, smul_eq_mul, mul_comm]

/-! ### Test functions in a small ball -/

/-- Smooth functions that vanish outside the ball of radius `ε`. -/
private def IsTest (ε : ℝ) (g : Space3 → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ z, ε < ‖z‖ → g z = 0

private lemma hasCompactSupport_of_zero {ε : ℝ} {g : Space3 → ℂ} (h0 : ∀ z, ε < ‖z‖ → g z = 0) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space3) ε) fun z hz => h0 z (by simpa using hz)

private lemma IsTest.add {ε : ℝ} {g h : Space3 → ℂ} (hg : IsTest ε g) (hh : IsTest ε h) :
    IsTest ε (fun z => g z + h z) :=
  ⟨hg.1.add hh.1, fun z hz => by simp [hg.2 z hz, hh.2 z hz]⟩

private lemma IsTest.const_mul {ε : ℝ} {g : Space3 → ℂ} (hg : IsTest ε g) (c : ℂ) :
    IsTest ε (fun z => c * g z) :=
  ⟨contDiff_const.mul hg.1, fun z hz => by simp [hg.2 z hz]⟩

private lemma IsTest.zero (ε : ℝ) : IsTest ε (fun _ => 0) := ⟨contDiff_const, fun _ _ => rfl⟩

/-- The partial derivative of a function on space. -/
private noncomputable def pd (i : Fin 3) (g : Space3 → ℂ) (z : Space3) : ℂ :=
  fderiv ℝ g z (EuclideanSpace.single i 1)

private lemma IsTest.pd {ε : ℝ} {g : Space3 → ℂ} (hg : IsTest ε g) (i : Fin 3) : IsTest ε (pd i g) := by
  refine ⟨(hg.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const, fun z hz => ?_⟩
  have h : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy using hg.2 y hy
  simp [MaxwellCapacity.pd, h.fderiv_eq]

private lemma IsTest.integrable {ε : ℝ} {g : Space3 → ℂ} (hg : IsTest ε g) (w : Fin 3 → ℂ) :
    Integrable (fun z => planeWave w z * g z) :=
  ((contDiff_planeWave w).continuous.mul hg.1.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero hg.2).mul_left

/-- Integration by parts against a plane wave. -/
private lemma integral_planeWave_pd {ε : ℝ} {g : Space3 → ℂ} (hg : IsTest ε g) (w : Fin 3 → ℂ) (i : Fin 3) :
    ∫ z, planeWave w z * pd i g z = -(w i) * ∫ z, planeWave w z * g z := by
  have h1 : ∀ z, fderiv ℝ (planeWave w) z (EuclideanSpace.single i 1) * g z = w i * (planeWave w z * g z) := by
    intro z
    rw [fderiv_planeWave, mul_assoc]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3))
    (f := planeWave w) (g := g) (v := EuclideanSpace.single i 1)
    (by simp only [h1]; exact (hg.integrable w).const_mul _) ((hg.pd i).integrable w) (hg.integrable w)
    (fun x _ => ((contDiff_planeWave w).differentiable (by simp)).differentiableAt)
    (fun x _ => (hg.1.differentiable (by simp)).differentiableAt)
  simp only [h1, integral_const_mul] at h
  rw [neg_mul]
  exact h

/-! ### A reproducing bump -/

/-- Integrals in polar coordinates. -/
private lemma integral_polar (F : Space3 → ℂ) (hF : Integrable F) :
    ∫ z, F z = ∫ r : Set.Ioi (0 : ℝ), ∫ θ : Metric.sphere (0 : Space3) 1, F ((r : ℝ) • (θ : Space3))
      ∂(volume : Measure Space3).toSphere ∂Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1) := by
  have mp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have he := (homeomorphUnitSphereProd Space3).measurableEmbedding
  set G : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ) → ℂ := fun p => F ((p.2 : ℝ) • (p.1 : Space3)) with hG
  have hGF : ∀ x : ({0}ᶜ : Set Space3), G (homeomorphUnitSphereProd Space3 x) = F x := by
    intro x
    have h := congrArg Subtype.val ((homeomorphUnitSphereProd Space3).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h
    simp only [hG]
    rw [h]
  have hms : MeasurableSet ({0}ᶜ : Set Space3) := (measurableSet_singleton 0).compl
  have hGi : Integrable G ((volume : Measure Space3).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) := by
    refine (mp.integrable_comp_emb he).1 ?_
    have h := (integrableOn_iff_comap_subtypeVal hms).1 (hF.integrableOn (s := ({0}ᶜ : Set Space3)))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (hGF x).symm
  calc ∫ z, F z = ∫ z in ({0}ᶜ : Set Space3), F z := by rw [restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set Space3), F x ∂(volume : Measure Space3).comap (↑) :=
      (integral_subtype_comap hms F).symm
    _ = ∫ x : ({0}ᶜ : Set Space3), G (homeomorphUnitSphereProd Space3 x) ∂(volume : Measure Space3).comap (↑) := by
      simp only [hGF]
    _ = _ := mp.integral_comp he G
    _ = _ := integral_prod_symm G hGi

/-- The integral of a plane wave over the unit sphere depends on `w · w` only. -/
private lemma integral_toSphere_planeWave (v w : Fin 3 → ℂ) (h : ∑ i, v i ^ 2 = ∑ i, w i ^ 2) :
    ∫ θ : Metric.sphere (0 : Space3) 1, planeWave v (θ : Space3) ∂(volume : Measure Space3).toSphere =
      ∫ θ : Metric.sphere (0 : Space3) 1, planeWave w (θ : Space3) ∂(volume : Measure Space3).toSphere := by
  have h1 := integral_sphere_planeWave v
  rw [h, ← integral_sphere_planeWave w, sphereMeasure, integral_smul_measure, integral_smul_measure] at h1
  have h2 : (((volume : Measure E3).toSphere Set.univ)⁻¹).toReal ≠ 0 := by
    refine ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top _ _), ENNReal.inv_ne_top.2 ?_⟩
    exact Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  exact smul_right_injective ℂ h2 h1

/-- A radial bump. -/
private noncomputable def radBump (δ : ℝ) (z : Space3) : ℝ := expNegInvGlue (δ ^ 2 - ‖z‖ ^ 2)

private lemma radBump_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radBump δ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma radBump_zero {δ : ℝ} (hδ : 0 < δ) (z : Space3) (hz : δ ≤ ‖z‖) : radBump δ z = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

private lemma radBump_isTest {δ ε : ℝ} (hδ : 0 < δ) (hε : δ ≤ ε) : IsTest ε (fun z => (radBump δ z : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (radBump_contDiff δ), fun z hz => by
    simp only [radBump_zero hδ z (hε.trans hz.le), Complex.ofReal_zero]⟩

private lemma integral_radBump_eq {δ : ℝ} (hδ : 0 < δ) (v w : Fin 3 → ℂ) (h : ∑ i, v i ^ 2 = ∑ i, w i ^ 2) :
    ∫ z, planeWave v z * (radBump δ z : ℂ) = ∫ z, planeWave w z * (radBump δ z : ℂ) := by
  have key : ∀ u : Fin 3 → ℂ, ∀ r : Set.Ioi (0 : ℝ), ∀ θ : Metric.sphere (0 : Space3) 1,
      planeWave u ((r : ℝ) • (θ : Space3)) * (radBump δ ((r : ℝ) • (θ : Space3)) : ℂ) =
        planeWave (fun i => ((r : ℝ) : ℂ) * u i) (θ : Space3) * (expNegInvGlue (δ ^ 2 - (r : ℝ) ^ 2) : ℂ) := by
    intro u r θ
    have hθ : ‖(θ : Space3)‖ = 1 := by simp
    rw [planeWave_smul, radBump, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]
  rw [integral_polar _ ((radBump_isTest hδ le_rfl).integrable v),
    integral_polar _ ((radBump_isTest hδ le_rfl).integrable w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [key, integral_mul_const]
  rw [integral_toSphere_planeWave _ (fun i => ((r : ℝ) : ℂ) * w i)]
  simp only [mul_pow, ← Finset.mul_sum, h]

private lemma integral_radBump_ne_zero {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hkδ : k * δ ≤ 1) :
    ∫ z, planeWave ![0, 0, I * k] z * (radBump δ z : ℂ) ≠ 0 := by
  have hint := (radBump_isTest hδ le_rfl).integrable ![0, 0, I * k]
  have hre : ∀ z : Space3, (planeWave ![0, 0, I * k] z * (radBump δ z : ℂ)).re = Real.cos (k * z 2) * radBump δ z := by
    intro z
    have h1 : cdot ![0, 0, I * k] z = ((k * z 2 : ℝ) : ℂ) * I := by
      simp [cdot, Fin.sum_univ_three]
      ring
    rw [planeWave, h1, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < ∫ z : Space3, Real.cos (k * z 2) * radBump δ z := by
    have hc : Continuous fun z : Space3 => Real.cos (k * z 2) * radBump δ z :=
      (Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul
        (radBump_contDiff δ).continuous
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) δ) fun z hz => ?_
      rw [radBump_zero hδ z (by simpa using (not_le.1 (by simpa using hz)).le), mul_zero]
    · intro z
      rcases le_or_gt δ ‖z‖ with h | h
      · simp [radBump_zero hδ z h]
      · refine mul_nonneg (Real.cos_pos_of_le_one ?_).le (expNegInvGlue.nonneg _)
        have h2 : |z 2| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 2
        rw [abs_mul, abs_of_pos hk]
        nlinarith [abs_nonneg (z 2)]
    · have : 0 < radBump δ (0 : Space3) := expNegInvGlue.pos_of_pos (by simp; positivity)
      simpa using this.ne'
  intro h0
  have h1 := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply, hre, h0, Complex.zero_re] at h1
  exact hpos.ne' h1

/-- A smooth bump in a small ball that reproduces all plane waves on the cone. -/
private lemma exists_bump {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∃ g : Space3 → ℂ, IsTest ε g ∧ ∀ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = -(k : ℂ) ^ 2 →
      ∫ z, planeWave w z * g z = 1 := by
  have hδ : 0 < min ε (1 / k) := lt_min hε (by positivity)
  have hkδ : k * min ε (1 / k) ≤ 1 := by
    calc k * min ε (1 / k) ≤ k * (1 / k) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ = 1 := by field_simp
  set δ := min ε (1 / k) with hδdef
  have hne := integral_radBump_ne_zero hk hδ hkδ
  set c := ∫ z, planeWave ![0, 0, I * k] z * (radBump δ z : ℂ) with hc
  refine ⟨_, (radBump_isTest hδ (min_le_left _ _)).const_mul c⁻¹, fun w hw => ?_⟩
  have h1 : ∀ z, planeWave w z * (c⁻¹ * (radBump δ z : ℂ)) = c⁻¹ * (planeWave w z * (radBump δ z : ℂ)) :=
    fun z => by ring
  have h2 : ∑ i, w i ^ 2 = ∑ i, (![0, 0, I * k] : Fin 3 → ℂ) i ^ 2 := by
    rw [hw, Fin.sum_univ_three]
    simp [mul_pow]
  simp only [h1, integral_const_mul]
  rw [integral_radBump_eq hδ w _ h2, ← hc, inv_mul_cancel₀ hne]

/-! ### Convolution operators -/

private instance (b : ℝ) : IsFiniteMeasure (ballVol 0 b) :=
  ⟨by rw [ballVol, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

private lemma integral_norm_le (μ : Measure Space3) [IsFiniteMeasure μ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℂ 2 μ, ∫ y, ‖f y‖ ∂μ ≤ C * ‖f‖ := by
  refine ⟨(μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)).toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two (Lp.aestronglyMeasurable f)
  have h2 : eLpNorm f 2 μ * μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))
    norm_num
  have h3 := ENNReal.toReal_mono h2 h1
  rw [ENNReal.toReal_mul, ← Lp.norm_def, mul_comm] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]

private lemma Lp_integrable {μ : Measure Space3} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) : Integrable f μ :=
  (Lp.memLp f).integrable one_le_two

private lemma conv_integrable {μ : Measure Space3} [IsFiniteMeasure μ] {g : Space3 → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) (f : Lp ℂ 2 μ) (y : Space3) : Integrable (fun y' => g (y - y') * f y') μ :=
  (Lp_integrable f).bdd_mul (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y' => hM (y - y'))

private lemma conv_continuous {μ : Measure Space3} [IsFiniteMeasure μ] {g : Space3 → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) (f : Lp ℂ 2 μ) : Continuous fun y => ∫ y', g (y - y') * f y' ∂μ := by
  refine continuous_of_dominated (bound := fun y' => M * ‖f y'‖) (fun y => (conv_integrable hg hM f y).1) ?_
    ((Lp_integrable f).norm.const_mul M) ?_
  · intro y
    refine Filter.Eventually.of_forall fun y' => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun y' => ?_
    exact (hg.comp (continuous_id.sub continuous_const)).mul continuous_const

private lemma conv_norm_le {μ : Measure Space3} [IsFiniteMeasure μ] {g : Space3 → ℂ} {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) (f : Lp ℂ 2 μ) (y : Space3) :
    ‖∫ y', g (y - y') * f y' ∂μ‖ ≤ M * ∫ y', ‖f y'‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((Lp_integrable f).norm.const_mul M) (Filter.Eventually.of_forall fun y' => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- Convolution with a bounded continuous function is bounded from `L²(μ)` to `L²` of a ball. -/
private lemma exists_conv (b : ℝ) (μ : Measure Space3) [IsFiniteMeasure μ] {g : Space3 → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (ballVol 0 b), ∀ f, T f =ᵐ[ballVol 0 b] fun y => ∫ y', g (y - y') * f y' ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨C, hC0, hC⟩ := integral_norm_le μ
  have hmem : ∀ f : Lp ℂ 2 μ, MemLp (fun y => ∫ y', g (y - y') * f y' ∂μ) 2 (ballVol 0 b) := fun f =>
    MemLp.of_bound (conv_continuous hg hM f).aestronglyMeasurable (M * ∫ y', ‖f y'‖ ∂μ)
      (Filter.Eventually.of_forall fun y => conv_norm_le hM f y)
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (ballVol 0 b) :=
    { toFun := fun f => (hmem f).toLp
      map_add' := by
        intro f h
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.add_apply]
        rw [← integral_add (conv_integrable hg hM f y) (conv_integrable hg hM h y)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f h] with y' hy'
        rw [hy', Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y' hy'
        rw [hy', Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨L.mkContinuous ((measureUnivNNReal (ballVol 0 b) : ℝ) ^ (2 : ENNReal).toReal⁻¹ * (M * C)) fun f => ?_,
    fun f => (hmem f).coeFn_toLp⟩
  have h1 : ‖L f‖ ≤ (measureUnivNNReal (ballVol 0 b) : ℝ) ^ (2 : ENNReal).toReal⁻¹ * (M * (C * ‖f‖)) := by
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [(hmem f).coeFn_toLp] with y hy
    change ‖(hmem f).toLp _ y‖ ≤ _
    rw [hy]
    exact (conv_norm_le hM f y).trans (mul_le_mul_of_nonneg_left (hC f) hM0)
  refine h1.trans (le_of_eq ?_)
  ring

/-- The transform of a convolution on the cone. -/
private lemma integral_conv {ε a b : ℝ} (hab : ε + a ≤ b) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) {g : Space3 → ℂ} (hg : Continuous g) (h0 : ∀ z, ε < ‖z‖ → g z = 0) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) (f : Lp ℂ 2 μ) (w : Fin 3 → ℂ) :
    ∫ y, planeWave w y * ∫ y', g (y - y') * f y' ∂μ ∂ballVol 0 b =
      (∫ z, planeWave w z * g z) * ∫ y, planeWave w y * f y ∂μ := by
  have hE : Continuous (planeWave w : Space3 → ℂ) := (contDiff_planeWave w).continuous
  have hEi : Integrable (planeWave w) (ballVol 0 b) :=
    hE.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) b)
  have hint : Integrable (Function.uncurry fun y y' : Space3 => planeWave w y * (g (y - y') * f y'))
      ((ballVol 0 b).prod μ) := by
    have h1 := (hEi.mul_prod (Lp_integrable f)).bdd_mul (f := fun p : Space3 × Space3 => g (p.1 - p.2)) (c := M)
      (hg.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hM _)
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  have h1 : ∀ y, planeWave w y * ∫ y', g (y - y') * f y' ∂μ = ∫ y', planeWave w y * (g (y - y') * f y') ∂μ :=
    fun y => (integral_const_mul _ _).symm
  simp only [h1]
  rw [integral_integral_swap hint, ← integral_const_mul]
  have hae : ∀ᵐ y' ∂μ, y' ∈ Metric.closedBall (0 : Space3) a := by
    rw [ae_iff]
    exact hμ
  refine integral_congr_ae ?_
  filter_upwards [hae] with y' hy'
  have hy2 : ‖y'‖ ≤ a := by simpa using hy'
  have h2 : ∫ y, planeWave w y * (g (y - y') * f y') ∂ballVol 0 b = ∫ y, planeWave w y * (g (y - y') * f y') := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hyb : b < ‖y‖ := by simpa using hy
    have : ε < ‖y - y'‖ := by linarith [norm_sub_norm_le y y']
    rw [h0 _ this]
    ring
  rw [h2, ← integral_add_right_eq_self _ y', ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [add_sub_cancel_right, planeWave_add]
  ring

/-- Three test functions give a bounded operator into the currents, with the product of the transforms as transform. -/
private lemma exists_current {ε a b : ℝ} (hab : ε + a ≤ b) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (g : Fin 3 → Space3 → ℂ) (hg : ∀ i, IsTest ε (g i)) :
    ∃ B : Lp ℂ 2 μ →L[ℂ] Lp Vec3 2 (ballVol 0 b), ∀ (f : Lp ℂ 2 μ) (w : Fin 3 → ℂ) (i : Fin 3),
      ∫ y, planeWave w y * B f y i ∂ballVol 0 b = (∫ z, planeWave w z * g i z) * ∫ y, planeWave w y * f y ∂μ := by
  have hM : ∀ i, ∃ M, ∀ z, ‖g i z‖ ≤ M := fun i =>
    (hg i).1.continuous.bounded_above_of_compact_support (hasCompactSupport_of_zero (hg i).2)
  choose M hM using hM
  choose T hT using fun i => exists_conv b μ (hg i).1.continuous (hM i)
  let e : Fin 3 → (ℂ →L[ℂ] Vec3) := fun i => ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))
  refine ⟨∑ i, (e i).compLpL 2 (ballVol 0 b) ∘L T i, fun f w i => ?_⟩
  rw [← integral_conv hab μ hμ (hg i).1.continuous (hg i).2 (hM i) f w]
  refine integral_congr_ae ?_
  have h1 : ∀ j, (e j).compLpL 2 (ballVol 0 b) (T j f) =ᵐ[ballVol 0 b] fun y => e j (T j f y) := fun j =>
    (e j).coeFn_compLpL (T j f)
  have h2 : (∑ j, (e j).compLpL 2 (ballVol 0 b) ∘L T j) f =
      (e 0).compLpL 2 (ballVol 0 b) (T 0 f) + (e 1).compLpL 2 (ballVol 0 b) (T 1 f) +
        (e 2).compLpL 2 (ballVol 0 b) (T 2 f) := by
    simp [Fin.sum_univ_three]
  rw [h2]
  filter_upwards [h1 0, h1 1, h1 2, hT i f, Lp.coeFn_add ((e 0).compLpL 2 (ballVol 0 b) (T 0 f) +
    (e 1).compLpL 2 (ballVol 0 b) (T 1 f)) ((e 2).compLpL 2 (ballVol 0 b) (T 2 f)),
    Lp.coeFn_add ((e 0).compLpL 2 (ballVol 0 b) (T 0 f)) ((e 1).compLpL 2 (ballVol 0 b) (T 1 f))] with y y0 y1 y2 yi ya yb
  rw [ya, Pi.add_apply, yb, Pi.add_apply, y0, y1, y2, ← yi]
  congr 1
  fin_cases i <;> simp [e]

/-- For densities `f₁`, `f₂` on a finite measure in the ball of radius `a < b` there is a current in the ball of radius `b`
whose two polarization amplitudes are `λ² f̂₁` and `λ² f̂₂`, `λ² = -(w₁² + w₂²)`, for every `w` on the cone. -/
theorem exists_debye_current (k a b : ℝ) (hk : 0 < k) (hab : a < b) (hb : 0 < b) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) :
    ∃ B₁ B₂ : Lp ℂ 2 μ →L[ℂ] Lp Vec3 2 (ballVol 0 b), ∀ (f : Lp ℂ 2 μ) (w : Fin 3 → ℂ), ∑ i, w i ^ 2 = -(k : ℂ) ^ 2 →
      (∑ i, polOne w i * ∫ y, planeWave w y * B₁ f y i ∂ballVol 0 b =
        -(w 0 ^ 2 + w 1 ^ 2) * ∫ y, planeWave w y * f y ∂μ) ∧
      (∑ i, polTwo k w i * ∫ y, planeWave w y * B₁ f y i ∂ballVol 0 b = 0) ∧
      (∑ i, polOne w i * ∫ y, planeWave w y * B₂ f y i ∂ballVol 0 b = 0) ∧
      (∑ i, polTwo k w i * ∫ y, planeWave w y * B₂ f y i ∂ballVol 0 b =
        -(w 0 ^ 2 + w 1 ^ 2) * ∫ y, planeWave w y * f y ∂μ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨η, hη, hη1⟩ := exists_bump hk (sub_pos.2 hab)
  obtain ⟨B₁, hB₁⟩ := exists_current (b := b) (by linarith : (b - a) + a ≤ b) μ hμ
    ![pd 1 η, fun z => (-1) * pd 0 η z, fun _ => 0] (by
      intro i
      fin_cases i
      · exact hη.pd 1
      · exact (hη.pd 0).const_mul (-1)
      · exact IsTest.zero _)
  obtain ⟨B₂, hB₂⟩ := exists_current (b := b) (by linarith : (b - a) + a ≤ b) μ hμ
    ![fun z => (k : ℂ)⁻¹ * pd 2 (pd 0 η) z, fun z => (k : ℂ)⁻¹ * pd 2 (pd 1 η) z,
      fun z => (-(k : ℂ)⁻¹) * (pd 0 (pd 0 η) z + pd 1 (pd 1 η) z)] (by
      intro i
      fin_cases i
      · exact ((hη.pd 0).pd 2).const_mul _
      · exact ((hη.pd 1).pd 2).const_mul _
      · exact (((hη.pd 0).pd 0).add ((hη.pd 1).pd 1)).const_mul _)
  refine ⟨B₁, B₂, fun f w hw => ?_⟩
  have hcm : ∀ (c : ℂ) (g : Space3 → ℂ), ∫ z, planeWave w z * (c * g z) = c * ∫ z, planeWave w z * g z := by
    intro c g
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  have h1 : ∀ i, ∫ z, planeWave w z * pd i η z = -w i := by
    intro i
    rw [integral_planeWave_pd hη, hη1 w hw, mul_one]
  have h2 : ∀ i j, ∫ z, planeWave w z * pd i (pd j η) z = w i * w j := by
    intro i j
    rw [integral_planeWave_pd (hη.pd j), h1]
    ring
  have h3 : ∫ z, planeWave w z * (pd 0 (pd 0 η) z + pd 1 (pd 1 η) z) = w 0 ^ 2 + w 1 ^ 2 := by
    simp only [mul_add]
    rw [integral_add (((hη.pd 0).pd 0).integrable w) (((hη.pd 1).pd 1).integrable w), h2, h2]
    ring
  set F := ∫ y, planeWave w y * f y ∂μ with hF
  have a0 := hB₁ f w 0
  have a1 := hB₁ f w 1
  have a2 := hB₁ f w 2
  have b0 := hB₂ f w 0
  have b1 := hB₂ f w 1
  have b2 := hB₂ f w 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcm, h1, h2, h3, mul_zero, integral_zero,
    zero_mul] at a0 a1 a2 b0 b1 b2
  rw [Fin.sum_univ_three] at hw
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, polOne, polTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, ?_⟩
  field_simp
  linear_combination ((w 0 ^ 2 + w 1 ^ 2) * F) * hw

end MaxwellCapacity
