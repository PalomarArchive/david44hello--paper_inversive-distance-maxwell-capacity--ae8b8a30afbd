/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! The Newtonian potential inverts the Laplacian: `∫ G₀(x - y) Δχ(y) dy = -χ(x)` for smooth `χ` with compact support. -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace MaxwellCapacity

/-- The regularized kernel `(|y|² + ε²)^(-1/2)`. -/
private noncomputable def regK (ε : ℝ) (y : Space3) : ℝ := (√(‖y‖ ^ 2 + ε ^ 2))⁻¹

private theorem regK_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (y : Space3) :
    HasFDerivAt (regK ε) (-(regK ε y) ^ 3 • innerSL ℝ y) y := by
  have hN : 0 < ‖y‖ ^ 2 + ε ^ 2 := by positivity
  have hs : 0 < √(‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hN
  have h1 : HasFDerivAt (fun y : Space3 => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const _
  have h2 := ((Real.hasDerivAt_sqrt hN.ne').inv hs.ne').comp_hasFDerivAt y h1
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext v
  change -(1 / (2 * √(‖y‖ ^ 2 + ε ^ 2))) / (√(‖y‖ ^ 2 + ε ^ 2)) ^ 2 * ((2 : ℕ) • innerSL ℝ y v) =
    -((√(‖y‖ ^ 2 + ε ^ 2))⁻¹) ^ 3 * innerSL ℝ y v
  rw [nsmul_eq_mul]
  push_cast
  field_simp

private theorem regK_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (regK ε) :=
  continuous_iff_continuousAt.2 fun y => (regK_hasFDerivAt hε y).continuousAt

private theorem regK_nonneg (ε : ℝ) (y : Space3) : 0 ≤ regK ε y := inv_nonneg.2 (Real.sqrt_nonneg _)

private theorem regK_le (ε : ℝ) {y : Space3} (hy : y ≠ 0) : regK ε y ≤ ‖y‖⁻¹ := by
  refine inv_anti₀ (norm_pos_iff.2 hy) (Real.le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg ε]

private theorem regK_tendsto {y : Space3} (hy : y ≠ 0) : Tendsto (fun ε => regK ε y) (𝓝[>] 0) (𝓝 ‖y‖⁻¹) := by
  have h1 : ContinuousAt (fun ε : ℝ => (√(‖y‖ ^ 2 + ε ^ 2))⁻¹) 0 := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    have : 0 < ‖y‖ := norm_pos_iff.2 hy
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 := h1.tendsto
  have h3 : √(‖y‖ ^ 2 + (0 : ℝ) ^ 2) = ‖y‖ := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg y)]
  simp only [h3] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- Integration by parts with the regularized kernel. -/
private theorem regK_parts {ε : ℝ} (hε : 0 < ε) (ψ : Space3 → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) (i : Fin 3) :
    ∫ y, ((regK ε y : ℝ) : ℂ) * fderiv ℝ ψ y (EuclideanSpace.single i 1) = ∫ y, ((regK ε y ^ 3 * y i : ℝ) : ℂ) * ψ y := by
  have hc : Continuous fun y => ((regK ε y : ℝ) : ℂ) := Complex.continuous_ofReal.comp (regK_continuous hε)
  have hd : ∀ y, HasFDerivAt (fun y => ((regK ε y : ℝ) : ℂ)) (Complex.ofRealCLM ∘L (-(regK ε y) ^ 3 • innerSL ℝ y)) y := fun y =>
    Complex.ofRealCLM.hasFDerivAt.comp y (regK_hasFDerivAt hε y)
  have hd' : ∀ y, fderiv ℝ (fun y => ((regK ε y : ℝ) : ℂ)) y (EuclideanSpace.single i 1) = ((-(regK ε y ^ 3 * y i) : ℝ) : ℂ) := by
    intro y
    rw [(hd y).fderiv]
    change ((-(regK ε y) ^ 3 * innerSL ℝ y (EuclideanSpace.single i 1) : ℝ) : ℂ) = _
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  have hc3 : Continuous fun y : Space3 => ((-(regK ε y ^ 3 * y i) : ℝ) : ℂ) := by
    have h1 := regK_continuous hε
    have h2 : Continuous fun y : Space3 => y i := (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous
    exact Complex.continuous_ofReal.comp ((h1.pow 3).mul h2).neg
  have hψ' : Continuous fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3))
    (f := fun y => ((regK ε y : ℝ) : ℂ)) (g := ψ) (v := EuclideanSpace.single i 1)
    (by
      simp only [hd']
      exact (hc3.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hc.mul hψ').integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_left)
    ((hc.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun y _ => (hd y).differentiableAt) (fun y _ => hψ.differentiable (by simp) y)
  rw [h, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hd']
  push_cast
  ring

private theorem finrank_space : Module.finrank ℝ Space3 = 3 := by simp [Space3]

private theorem ae_ne_zero : ∀ᵐ y : Space3 ∂volume, y ≠ 0 := by
  rw [ae_iff]
  simp

private theorem inv_pow_locallyIntegrable (m : ℕ) (hm : m < 3) : LocallyIntegrable (fun y : Space3 => ‖y‖⁻¹ ^ m) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := (m : ℝ)) (by rw [finrank_space]; norm_num)
    (by rw [finrank_space]; exact_mod_cast hm) (ae_of_all _ fun y => ?_) (by fun_prop)
  rw [one_mul, Real.rpow_neg (norm_nonneg y), Real.rpow_natCast, inv_pow, Real.norm_of_nonneg (by positivity)]

/-- Dominated convergence for a family of kernels against a continuous function with compact support. -/
private theorem kernel_limit (κ : ℝ → Space3 → ℝ) (κ₀ b : Space3 → ℝ) (hb : LocallyIntegrable b volume)
    (hm : ∀ ε, Measurable (κ ε)) (h1 : ∀ ε, ∀ y ≠ 0, |κ ε y| ≤ b y)
    (h2 : ∀ y ≠ 0, Tendsto (fun ε => κ ε y) (𝓝[>] 0) (𝓝 (κ₀ y))) (g : Space3 → ℂ) (hg : Continuous g) (hgs : HasCompactSupport g) :
    Tendsto (fun ε => ∫ y, ((κ ε y : ℝ) : ℂ) * g y) (𝓝[>] 0) (𝓝 (∫ y, ((κ₀ y : ℝ) : ℂ) * g y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => b y * ‖g y‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ε => ((Complex.measurable_ofReal.comp (hm ε)).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [ae_ne_zero] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h1 ε y hy) (norm_nonneg _)
  · exact hb.integrable_smul_right_of_hasCompactSupport hg.norm hgs.norm
  · filter_upwards [ae_ne_zero] with y hy
    exact ((Complex.continuous_ofReal.tendsto _).comp (h2 y hy)).mul_const _

private theorem coord_le (y : Space3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

private theorem regK_measurable (ε : ℝ) : Measurable (regK ε) := by
  unfold regK
  fun_prop

/-- Integration by parts with the kernel `1/|y|`. -/
private theorem inv_norm_parts (ψ : Space3 → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) (i : Fin 3) :
    ∫ y : Space3, ((‖y‖⁻¹ : ℝ) : ℂ) * fderiv ℝ ψ y (EuclideanSpace.single i 1) = ∫ y : Space3, ((‖y‖⁻¹ ^ 3 * y i : ℝ) : ℂ) * ψ y := by
  have hψ' : Continuous fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := kernel_limit regK (fun y => ‖y‖⁻¹) (fun y => ‖y‖⁻¹ ^ 1) (inv_pow_locallyIntegrable 1 (by norm_num)) regK_measurable
    (fun ε y hy => by
      rw [abs_of_nonneg (regK_nonneg ε y), pow_one]
      exact regK_le ε hy) (fun y hy => regK_tendsto hy) _ hψ' (hs.fderiv_apply ℝ _)
  have h2 := kernel_limit (fun ε y => regK ε y ^ 3 * y i) (fun y => ‖y‖⁻¹ ^ 3 * y i) (fun y => ‖y‖⁻¹ ^ 2)
    (inv_pow_locallyIntegrable 2 (by norm_num))
    (fun ε => ((regK_measurable ε).pow_const 3).mul (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).measurable)
    (fun ε y hy => by
      have h3 : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [abs_mul, abs_of_nonneg (pow_nonneg (regK_nonneg ε y) 3)]
      calc regK ε y ^ 3 * |y i| ≤ ‖y‖⁻¹ ^ 3 * ‖y‖ :=
            mul_le_mul (pow_le_pow_left₀ (regK_nonneg ε y) (regK_le ε hy) 3) (coord_le y i) (abs_nonneg _) (by positivity)
        _ = ‖y‖⁻¹ ^ 2 := by field_simp)
    (fun y hy => ((regK_tendsto hy).pow 3).mul_const _) ψ hψ.continuous hs
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (regK_parts hε ψ hψ hs i).symm

/-- Along a ray the radial derivative integrates to minus the value at the origin. -/
private theorem ray_integral (χ : Space3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) (θ : Space3) (hθ : θ ≠ 0) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ χ (r • θ) θ = -χ 0 := by
  have h1 : ContDiff ℝ 1 fun r : ℝ => χ (r • θ) :=
    (hχ.of_le (by exact_mod_cast le_top)).comp (contDiff_id.smul contDiff_const)
  have h2 : HasCompactSupport fun r : ℝ => χ (r • θ) := hs.comp_isClosedEmbedding (isClosedEmbedding_smul_left hθ)
  have h3 := h2.integral_Ioi_deriv_eq h1 0
  rw [zero_smul] at h3
  rw [← h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h4 : HasDerivAt (fun r : ℝ => r • θ) ((1 : ℝ) • θ) r := (hasDerivAt_id r).smul_const θ
  have h5 := ((hχ.differentiable (by simp) (r • θ)).hasFDerivAt).comp_hasDerivAt r h4
  rw [one_smul] at h5
  exact h5.deriv.symm

private theorem radial_term (χ : Space3 → ℂ) (y : Space3) :
    ((‖y‖⁻¹ ^ 3 : ℝ) : ℂ) * fderiv ℝ χ y y = ∑ i, ((‖y‖⁻¹ ^ 3 * y i : ℝ) : ℂ) * fderiv ℝ χ y (EuclideanSpace.single i 1) := by
  have h1 : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : fderiv ℝ χ y y = ∑ i, y i • fderiv ℝ χ y (EuclideanSpace.single i 1) := by
    have h3 := congrArg (fderiv ℝ χ y) h1
    rw [map_sum] at h3
    exact h3.trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem radial_integrable (χ : Space3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) (i : Fin 3) :
    Integrable fun y : Space3 => ((‖y‖⁻¹ ^ 3 * y i : ℝ) : ℂ) * fderiv ℝ χ y (EuclideanSpace.single i 1) := by
  have h1 : LocallyIntegrable (fun y : Space3 => ((‖y‖⁻¹ ^ 3 * y i : ℝ) : ℂ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := (2 : ℝ)) (by rw [finrank_space]; norm_num)
      (by rw [finrank_space]; norm_num) ?_ ?_
    · filter_upwards [ae_ne_zero] with y hy
      have h3 : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖⁻¹ ^ 3), one_mul,
        Real.rpow_neg h3.le, Real.rpow_two]
      calc ‖y‖⁻¹ ^ 3 * |y i| ≤ ‖y‖⁻¹ ^ 3 * ‖y‖ := mul_le_mul_of_nonneg_left (coord_le y i) (by positivity)
        _ = (‖y‖ ^ 2)⁻¹ := by field_simp
    · refine (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
      exact ((measurable_norm.inv).pow_const 3).mul (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).measurable
  exact h1.integrable_smul_right_of_hasCompactSupport ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ _)

/-- Polar coordinates for the radial derivative. -/
private theorem radial_integral (χ : Space3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) :
    ∫ y : Space3, ((‖y‖⁻¹ ^ 3 : ℝ) : ℂ) * fderiv ℝ χ y y = -(4 * Real.pi : ℝ) * χ 0 := by
  obtain ⟨F, hF⟩ : ∃ F : Space3 → ℂ, F = fun y => ((‖y‖⁻¹ ^ 3 : ℝ) : ℂ) * fderiv ℝ χ y y := ⟨_, rfl⟩
  have hFi : Integrable F := by
    rw [hF]
    simp only [radial_term]
    exact integrable_finsetSum _ fun i _ => radial_integrable χ hχ hs i
  obtain ⟨g, hg⟩ : ∃ g : Metric.sphere (0 : Space3) 1 × Ioi (0 : ℝ) → ℂ, g = fun p => F ((p.2 : ℝ) • (p.1 : Space3)) := ⟨_, rfl⟩
  have hgF : ∀ x : ({(0 : Space3)}ᶜ : Set Space3), g (homeomorphUnitSphereProd Space3 x) = F x := by
    intro x
    rw [hg]
    have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    have h1 : ((homeomorphUnitSphereProd Space3 x).2 : ℝ) • ((homeomorphUnitSphereProd Space3 x).1 : Space3) = (x : Space3) := by
      rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]
    change F (((homeomorphUnitSphereProd Space3 x).2 : ℝ) • ((homeomorphUnitSphereProd Space3 x).1 : Space3)) = _
    rw [h1]
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd Space3).measurableEmbedding
  have hgi : Integrable g ((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have h1 : g ∘ homeomorphUnitSphereProd Space3 = F ∘ ((↑) : ({(0 : Space3)}ᶜ : Set Space3) → Space3) := funext hgF
    rw [h1, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hFi.integrableOn
  have h1 : ∫ y, F y = ∫ p, g p ∂((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) := by
    rw [← hmp.integral_comp hemb]
    simp only [hgF]
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have h2 : ∀ θ : Metric.sphere (0 : Space3) 1,
      ∫ r, g (θ, r) ∂(Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1)) = -χ 0 := by
    intro θ
    have hθ : ‖(θ : Space3)‖ = 1 := by simpa using θ.2
    have hθ0 : (θ : Space3) ≠ 0 := fun h0 => by simp [h0] at hθ
    rw [← ray_integral χ hχ hs θ hθ0, hg]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
        Real.toNNReal (a ^ (Module.finrank ℝ Space3 - 1)) • F (a • (θ : Space3))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    simp only [finrank_space]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0.le _), hF]
    simp only [norm_smul, hθ, mul_one, Real.norm_of_nonneg hr0.le, map_smul, Complex.real_smul]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
  have h3 : ∫ y, F y = -(4 * Real.pi : ℝ) * χ 0 := by
    rw [h1, integral_prod _ hgi]
    simp only [h2]
    rw [integral_const, Measure.toSphere_real_apply_univ, finrank_space, measureReal_def, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    ring
  rw [← h3, hF]

private theorem green_zero (z : Space3) : green 0 z = ((4 * Real.pi)⁻¹ : ℝ) * ((‖z‖⁻¹ : ℝ) : ℂ) := by
  unfold green outgoing
  push_cast
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  ring

/-- The representation formula at the origin. -/
private theorem newton_origin (χ : Space3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) :
    ∫ y, green 0 y * ∑ i, fderiv ℝ (fun y' => fderiv ℝ χ y' (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) = -χ 0 := by
  have hi : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun y' => fderiv ℝ χ y' (EuclideanSpace.single i 1) := fun i =>
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hint : ∀ i : Fin 3, Integrable fun y : Space3 =>
      ((‖y‖⁻¹ : ℝ) : ℂ) * fderiv ℝ (fun y' => fderiv ℝ χ y' (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) := by
    intro i
    have h1 : LocallyIntegrable (fun y : Space3 => ((‖y‖⁻¹ : ℝ) : ℂ)) volume := by
      have h2 := inv_pow_locallyIntegrable 1 (by norm_num)
      simp only [pow_one] at h2
      intro x
      obtain ⟨s, hsx, hsi⟩ := h2 x
      exact ⟨s, hsx, Integrable.ofReal hsi⟩
    exact h1.integrable_smul_right_of_hasCompactSupport (((hi i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hs.fderiv_apply ℝ _).fderiv_apply ℝ _)
  have h1 : ∫ y : Space3, ((‖y‖⁻¹ : ℝ) : ℂ) *
      ∑ i, fderiv ℝ (fun y' => fderiv ℝ χ y' (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) = -(4 * Real.pi : ℝ) * χ 0 := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hint i, ← radial_integral χ hχ hs]
    simp only [radial_term]
    rw [integral_finsetSum _ fun i _ => radial_integrable χ hχ hs i]
    exact Finset.sum_congr rfl fun i _ => inv_norm_parts _ (hi i) (hs.fderiv_apply ℝ _) i
  simp only [green_zero, mul_assoc]
  rw [integral_const_mul, h1]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private theorem green_even (k : ℝ) (z : Space3) : green k (-z) = green k z := by
  unfold green outgoing
  rw [norm_neg]

/-- The Newtonian potential of a Laplacian. -/
theorem newton_representation (χ : Space3 → ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) (x : Space3) :
    ∫ y, green 0 (x - y) * ∑ i, fderiv ℝ (fun y' => fderiv ℝ χ y' (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) = -χ x := by
  have h1 := newton_origin (fun z => χ (x + z)) (hχ.comp (contDiff_const.add contDiff_id))
    (hs.comp_isClosedEmbedding (Homeomorph.addLeft x).isClosedEmbedding)
  rw [add_zero] at h1
  rw [← h1, ← integral_add_left_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 : ∀ (i : Fin 3), (fun y' => fderiv ℝ (fun z => χ (x + z)) y' (EuclideanSpace.single i 1)) =
      fun y' => (fun y'' => fderiv ℝ χ y'' (EuclideanSpace.single i 1)) (x + y') := by
    intro i
    funext y'
    rw [fderiv_comp_add_left]
  have h3 : x - (x + z) = -z := by abel
  simp only [h2]
  rw [h3, green_even]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun L : Space3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
    (fderiv_comp_add_left (f := fun y'' => fderiv ℝ χ y'' (EuclideanSpace.single i 1)) (x := z) x).symm

end MaxwellCapacity
