/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelBasics

/-! Potentials `∫ φ(y) κ(x - y) dy` of a density with compact support: derivatives away from the density, derivatives put on the
density, and the decay of the potential of a derivative. -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity.FarPotential

/-- A kernel that is smooth away from the origin. -/
def Away (κ : Space3 → ℂ) : Prop := ∀ z : Space3, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) κ z

theorem Away.fderiv {κ : Space3 → ℂ} (h : Away κ) (v : Space3) : Away fun z => fderiv ℝ κ z v := fun z hz =>
  ((h z hz).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem sub_ne_zero_of_far {ρ : ℝ} (hρ : 0 < ρ) {x y : Space3} (h : ρ ≤ dist x y) : x - y ≠ 0 := by
  intro h0
  rw [dist_eq_norm, h0, norm_zero] at h
  linarith

theorem far_of_ball {φ : Space3 → ℂ} {x : Space3} {ρ : ℝ} (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) :
    ∀ x' ∈ Metric.ball x (ρ / 2), ∀ y ∈ tsupport φ, ρ / 2 ≤ dist x' y := by
  intro x' hx' y hy
  have h1 := hd y hy
  have h2 := dist_triangle x x' y
  rw [Metric.mem_ball, dist_comm] at hx'
  linarith

theorem continuous_smul_kernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {κ : Space3 → F}
    (hκ : ∀ z : Space3, z ≠ 0 → ContinuousAt κ z) {φ : Space3 → ℂ} (hφ : Continuous φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) : Continuous fun y => φ y • κ (x - y) := by
  refine continuous_of_tsupport fun y hy => ?_
  have hy' := tsupport_smul_subset_left φ (fun y => κ (x - y)) hy
  have h1 : ContinuousAt (fun y => κ (x - y)) y :=
    ContinuousAt.comp (f := fun y => x - y) (hκ _ (sub_ne_zero_of_far hρ (hd y hy'))) (continuous_const.sub continuous_id).continuousAt
  exact hφ.continuousAt.smul h1

theorem integrable_smul_kernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {κ : Space3 → F}
    (hκ : ∀ z : Space3, z ≠ 0 → ContinuousAt κ z) {φ : Space3 → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) : Integrable fun y => φ y • κ (x - y) :=
  (continuous_smul_kernel hκ hφ hρ hd).integrable_of_hasCompactSupport hs.smul_right

theorem zero_smul_clm (L : Space3 →L[ℝ] ℂ) : (0 : ℂ) • L = 0 := by
  ext v
  exact zero_mul _

/-- Differentiation under the integral, for a point away from the support of the density. -/
theorem hasFDerivAt_smul_kernel {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) :
    HasFDerivAt (fun x' => ∫ y, φ y • κ (x' - y)) (∫ y, φ y • fderiv ℝ κ (x - y)) x := by
  have hκ0 : ∀ z : Space3, z ≠ 0 → ContinuousAt κ z := fun z hz => (hκ z hz).continuousAt
  have hκ1 : ∀ z : Space3, z ≠ 0 → ContinuousAt (_root_.fderiv ℝ κ) z := fun z hz => (hκ z hz).continuousAt_fderiv (by simp)
  have hfar := far_of_ball hd
  have hρ2 : 0 < ρ / 2 := by linarith
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Space3)
  obtain ⟨C, hC⟩ := KernelBasics.continuousOn_shell_bound (_root_.fderiv ℝ κ) (fun z hz => (hκ1 z hz).continuousWithinAt) (ρ / 2)
    (‖x‖ + ρ / 2 + R) hρ2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball x (ρ / 2)) (bound := fun y => ‖φ y‖ * C)
    (F' := fun x' y => φ y • _root_.fderiv ℝ κ (x' - y)) (Metric.ball_mem_nhds x hρ2) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds x hρ2] with x' hx'
    exact (continuous_smul_kernel hκ0 hφ hρ2 (hfar x' hx')).aestronglyMeasurable
  · exact integrable_smul_kernel hκ0 hφ hs hρ hd
  · exact (continuous_smul_kernel hκ1 hφ hρ hd).aestronglyMeasurable
  · refine ae_of_all _ fun y x' hx' => ?_
    by_cases hy : y ∈ tsupport φ
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left (hC _ ?_ ?_) (norm_nonneg _)
      · rw [← dist_eq_norm]
        exact hfar x' hx' y hy
      · have h1 : ‖y‖ ≤ R := by simpa using hR hy
        have h2 : ‖x'‖ ≤ ‖x‖ + ρ / 2 := by
          have h3 : ‖x' - x‖ < ρ / 2 := by
            rw [← dist_eq_norm]
            exact hx'
          have h4 := norm_add_le (x' - x) x
          rw [sub_add_cancel] at h4
          linarith
        linarith [norm_sub_le x' y]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul_clm, norm_zero, norm_zero, zero_mul]
  · exact (hφ.norm.mul continuous_const).integrable_of_hasCompactSupport hs.norm.mul_right
  · refine ae_of_all _ fun y x' hx' => ?_
    by_cases hy : y ∈ tsupport φ
    · have h1 : x' - y ≠ 0 := sub_ne_zero_of_far hρ2 (hfar x' hx' y hy)
      have h2 : HasFDerivAt (fun x' => κ (x' - y)) (_root_.fderiv ℝ κ (x' - y)) x' := by
        have h3 := ((hκ _ h1).differentiableAt (by simp)).hasFDerivAt
        have h4 := h3.comp x' ((hasFDerivAt_id x').sub_const y)
        rwa [ContinuousLinearMap.comp_id] at h4
      exact h2.const_smul (φ y)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul_clm]
      simp only [zero_smul]
      exact hasFDerivAt_const _ _

noncomputable def pot (κ : Space3 → ℂ) (φ : Space3 → ℂ) (x : Space3) : ℂ := ∫ y, φ y • κ (x - y)

theorem pot_fderiv_apply {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) (v : Space3) :
    _root_.fderiv ℝ (pot κ φ) x v = pot (fun z => _root_.fderiv ℝ κ z v) φ x := by
  have h1 : HasFDerivAt (pot κ φ) (∫ y, φ y • _root_.fderiv ℝ κ (x - y)) x := hasFDerivAt_smul_kernel hκ hφ hs hρ hd
  rw [h1.fderiv, ContinuousLinearMap.integral_apply
    (integrable_smul_kernel (fun z hz => (hκ z hz).continuousAt_fderiv (by simp)) hφ hs hρ hd)]
  rfl

theorem pot_second {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) (v : Space3) :
    HasFDerivAt (fun x' => _root_.fderiv ℝ (pot κ φ) x' v)
      (∫ y, φ y • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ κ z v) (x - y)) x := by
  have hρ2 : 0 < ρ / 2 := by linarith
  refine (hasFDerivAt_smul_kernel (hκ.fderiv v) hφ hs hρ hd).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x hρ2] with x' hx'
  exact pot_fderiv_apply hκ hφ hs hρ2 (far_of_ball hd x' hx') v

/-- The potential of a smooth density with compact support is smooth. -/
theorem pot_contDiff {κ : Space3 → ℂ} (hκ : LocallyIntegrable κ volume) {φ : Space3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) : ContDiff ℝ (⊤ : ℕ∞) (pot κ φ) :=
  hs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) hφ hκ

/-- The derivative of a potential, put on the density. -/
theorem pot_fderiv_density {κ : Space3 → ℂ} (hκ : LocallyIntegrable κ volume) {φ : Space3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (x v : Space3) :
    _root_.fderiv ℝ (pot κ φ) x v = pot κ (fun y => _root_.fderiv ℝ φ y v) x := by
  have h1 := hs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (hφ.of_le (by exact_mod_cast le_top)) hκ x
  have h2 : HasFDerivAt (pot κ φ) _ x := h1
  rw [h2.fderiv]
  have h3 := (hs.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).precompL Space3)
    (hφ.continuous_fderiv (by simp)) hκ x
  exact ContinuousLinearMap.integral_apply h3 v

/-- The integrand of a potential is integrable. -/
theorem pot_integrable {κ : Space3 → ℂ} (hκ : LocallyIntegrable κ volume) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (x : Space3) : Integrable fun y => φ y • κ (x - y) :=
  hs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) hφ hκ x

/-- The derivative of the static kernel is at most `1 / |z|²`. -/
theorem norm_fderiv_green_le {z : Space3} (hz : z ≠ 0) : ‖_root_.fderiv ℝ (green 0) z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : HasFDerivAt (fun w : Space3 => ‖w‖) (_root_.fderiv ℝ (fun w : Space3 => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ hz : ContDiffAt ℝ 1 _ z).differentiableAt one_ne_zero).hasFDerivAt
  have hL : ‖_root_.fderiv ℝ (fun w : Space3 => ‖w‖) z‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_one_norm : LipschitzWith 1 (fun w : Space3 => ‖w‖))
  have h2 := (((hasDerivAt_inv hn).comp_hasFDerivAt z h1).const_smul ((4 * Real.pi)⁻¹ : ℝ))
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp z h2
  have h4 : green 0 = Complex.ofRealCLM ∘ ((4 * Real.pi)⁻¹ • (fun y : ℝ => y⁻¹) ∘ fun w : Space3 => ‖w‖) := by
    funext w
    change green 0 w = (((4 * Real.pi)⁻¹ * ‖w‖⁻¹ : ℝ) : ℂ)
    unfold green outgoing
    push_cast
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    ring
  rw [h4, HasFDerivAt.fderiv h3]
  have hpi : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), norm_neg,
    Real.norm_of_nonneg (by positivity)]
  calc (4 * Real.pi)⁻¹ * ((‖z‖ ^ 2)⁻¹ * ‖_root_.fderiv ℝ (fun w : Space3 => ‖w‖) z‖) ≤ 1 * ((‖z‖ ^ 2)⁻¹ * 1) := by gcongr
    _ = (‖z‖ ^ 2)⁻¹ := by ring

/-- The potential of a derivative decays like `1 / |x|²`. -/
theorem pot_derivative_decay (hG : LocallyIntegrable (green 0) (volume : Measure Space3)) {φ : Space3 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (v : Space3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖pot (green 0) (fun y => _root_.fderiv ℝ φ y v) x‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹ := by
  have hA : Away (green 0) := fun z hz => KernelBasics.green_contDiffAt 0 hz
  obtain ⟨R₀, hR₀⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Space3)
  obtain ⟨R, hRR, hR0⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  have hR : ∀ y ∈ tsupport φ, ‖y‖ ≤ R := fun y hy => by
    have h1 : ‖y‖ ≤ R₀ := by simpa using hR₀ hy
    exact h1.trans hRR
  have hcont : Continuous (pot (green 0) (fun y => _root_.fderiv ℝ φ y v)) :=
    (pot_contDiff hG ((hφ.fderiv_right (by simp)).clm_apply contDiff_const) (hs.fderiv_apply ℝ v)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) (2 * R + 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hI : 0 ≤ ∫ y, ‖φ y‖ := integral_nonneg fun y => norm_nonneg _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp; linarith))
  refine ⟨C * (2 * R + 2) ^ 2 + 16 * ‖v‖ * ∫ y, ‖φ y‖, by positivity, fun x => ?_⟩
  have hx0 : 0 < (1 + ‖x‖) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hx0]
  rcases le_or_gt ‖x‖ (2 * R + 1) with hx | hx
  · have h1 := hC x (by simpa using hx)
    have h2 : (1 + ‖x‖) ^ 2 ≤ (2 * R + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : ‖pot (green 0) (fun y => _root_.fderiv ℝ φ y v) x‖ * (1 + ‖x‖) ^ 2 ≤ C * (2 * R + 2) ^ 2 :=
      mul_le_mul h1 h2 hx0.le hC0
    have h4 : 0 ≤ 16 * ‖v‖ * ∫ y, ‖φ y‖ := by positivity
    linarith
  · have hxpos : 0 < ‖x‖ := by linarith
    have hfar : ∀ y ∈ tsupport φ, ‖x‖ / 2 ≤ dist x y := by
      intro y hy
      have h1 := hR y hy
      have h2 := norm_sub_norm_le x y
      rw [dist_eq_norm]
      linarith
    have h1 : pot (green 0) (fun y => _root_.fderiv ℝ φ y v) x = ∫ y, φ y • _root_.fderiv ℝ (green 0) (x - y) v := by
      rw [← pot_fderiv_density hG hφ hs, pot_fderiv_apply hA hφ.continuous hs (half_pos hxpos) hfar]
      rfl
    have h2 : ‖pot (green 0) (fun y => _root_.fderiv ℝ φ y v) x‖ ≤ ∫ y, ‖φ y‖ * (4 * (‖x‖ ^ 2)⁻¹ * ‖v‖) := by
      rw [h1]
      refine norm_integral_le_of_norm_le ((hφ.continuous.integrable_of_hasCompactSupport hs).norm.mul_const _) (ae_of_all _ fun y => ?_)
      rw [norm_smul]
      by_cases hy : y ∈ tsupport φ
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h3 := hfar y hy
        have h4 : x - y ≠ 0 := sub_ne_zero_of_far (half_pos hxpos) h3
        rw [dist_eq_norm] at h3
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((norm_fderiv_green_le h4).trans ?_) (norm_nonneg _))
        calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 2)
          _ = 4 * (‖x‖ ^ 2)⁻¹ := by
            field_simp
            norm_num
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]
    rw [integral_mul_const] at h2
    have h5 : (1 + ‖x‖) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
    have h6 : (∫ y, ‖φ y‖) * (4 * (‖x‖ ^ 2)⁻¹ * ‖v‖) * (1 + ‖x‖) ^ 2 ≤ (∫ y, ‖φ y‖) * (4 * (‖x‖ ^ 2)⁻¹ * ‖v‖) * (4 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (∫ y, ‖φ y‖) * (4 * (‖x‖ ^ 2)⁻¹ * ‖v‖) * (4 * ‖x‖ ^ 2) = 16 * ‖v‖ * ∫ y, ‖φ y‖ := by
      field_simp
      ring
    have h8 := mul_le_mul_of_nonneg_right h2 hx0.le
    have h9 : 0 ≤ C * (2 * R + 2) ^ 2 := by positivity
    linarith

end MaxwellCapacity.FarPotential
