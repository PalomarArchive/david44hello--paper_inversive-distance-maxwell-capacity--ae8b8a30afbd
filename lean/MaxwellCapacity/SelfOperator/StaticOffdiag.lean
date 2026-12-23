/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SelfOperator.StaticPart

/-! Away from the sources the projection onto the gradient fields is the integral operator with the static dipole kernel. -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- A kernel that is smooth away from the origin. -/
private def Away (κ : Space3 → ℂ) : Prop := ∀ z : Space3, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) κ z

private theorem Away.fderiv {κ : Space3 → ℂ} (h : Away κ) (v : Space3) : Away fun z => fderiv ℝ κ z v := fun z hz =>
  ((h z hz).fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem sub_ne_zero_of_far {ρ : ℝ} (hρ : 0 < ρ) {x y : Space3} (h : ρ ≤ dist x y) : x - y ≠ 0 := by
  intro h0
  rw [dist_eq_norm, h0, norm_zero] at h
  linarith

private theorem far_of_ball {φ : Space3 → ℂ} {x : Space3} {ρ : ℝ} (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) :
    ∀ x' ∈ Metric.ball x (ρ / 2), ∀ y ∈ tsupport φ, ρ / 2 ≤ dist x' y := by
  intro x' hx' y hy
  have h1 := hd y hy
  have h2 := dist_triangle x x' y
  rw [Metric.mem_ball, dist_comm] at hx'
  linarith

private theorem continuous_smul_kernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {κ : Space3 → F}
    (hκ : ∀ z : Space3, z ≠ 0 → ContinuousAt κ z) {φ : Space3 → ℂ} (hφ : Continuous φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) : Continuous fun y => φ y • κ (x - y) := by
  refine continuous_of_tsupport fun y hy => ?_
  have hy' := tsupport_smul_subset_left φ (fun y => κ (x - y)) hy
  have h1 : ContinuousAt (fun y => κ (x - y)) y :=
    ContinuousAt.comp (f := fun y => x - y) (hκ _ (sub_ne_zero_of_far hρ (hd y hy'))) (continuous_const.sub continuous_id).continuousAt
  exact hφ.continuousAt.smul h1

private theorem integrable_smul_kernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {κ : Space3 → F}
    (hκ : ∀ z : Space3, z ≠ 0 → ContinuousAt κ z) {φ : Space3 → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) : Integrable fun y => φ y • κ (x - y) :=
  (continuous_smul_kernel hκ hφ hρ hd).integrable_of_hasCompactSupport hs.smul_right

private theorem zero_smul_clm (L : Space3 →L[ℝ] ℂ) : (0 : ℂ) • L = 0 := by
  ext v
  exact zero_mul _

/-- Differentiation under the integral, for a point away from the support of the density. -/
private theorem hasFDerivAt_smul_kernel {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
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

private noncomputable def pot (κ : Space3 → ℂ) (φ : Space3 → ℂ) (x : Space3) : ℂ := ∫ y, φ y • κ (x - y)

private theorem pot_fderiv_apply {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) (v : Space3) :
    _root_.fderiv ℝ (pot κ φ) x v = pot (fun z => _root_.fderiv ℝ κ z v) φ x := by
  have h1 : HasFDerivAt (pot κ φ) (∫ y, φ y • _root_.fderiv ℝ κ (x - y)) x := hasFDerivAt_smul_kernel hκ hφ hs hρ hd
  rw [h1.fderiv, ContinuousLinearMap.integral_apply
    (integrable_smul_kernel (fun z hz => (hκ z hz).continuousAt_fderiv (by simp)) hφ hs hρ hd)]
  rfl

private theorem pot_second {κ : Space3 → ℂ} (hκ : Away κ) {φ : Space3 → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) (v : Space3) :
    HasFDerivAt (fun x' => _root_.fderiv ℝ (pot κ φ) x' v)
      (∫ y, φ y • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ κ z v) (x - y)) x := by
  have hρ2 : 0 < ρ / 2 := by linarith
  refine (hasFDerivAt_smul_kernel (hκ.fderiv v) hφ hs hρ hd).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x hρ2] with x' hx'
  exact pot_fderiv_apply hκ hφ hs hρ2 (far_of_ball hd x' hx') v

private theorem vectorPotential_coord (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) (j : Fin 3) : vectorPotential 0 φ x j = pot (green 0) (fun y => φ y j) x := by
  have h1 := (EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).integral_comp_comm (vectorPotential_integrable 0 φ hφ hs x)
  refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  change green 0 (x - y) * φ y j = φ y j * green 0 (x - y)
  exact mul_comm _ _

private theorem fderiv_coord {u : Space3 → Vec3} {x : Space3} (hu : DifferentiableAt ℝ u x) (v : Space3) (j : Fin 3) :
    _root_.fderiv ℝ u x v j = _root_.fderiv ℝ (fun x' => u x' j) x v := by
  have h1 : HasFDerivAt (fun x' => u x' j) (((EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).restrictScalars ℝ) ∘L _root_.fderiv ℝ u x) x :=
    ((EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  rw [h1.fderiv]
  rfl

private theorem tsupport_coord (φ : Space3 → Vec3) (j : Fin 3) : tsupport (fun y => φ y j) ⊆ tsupport φ := by
  refine closure_mono fun y hy h0 => hy ?_
  change φ y j = 0
  rw [h0]
  rfl

/-- The second derivatives of the potential of a current, away from the current. -/
private theorem cgrad_divergence_far (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) (i : Fin 3) :
    cgrad (divergence (vectorPotential 0 φ)) x i = ∑ j, ∫ y, φ y j • hessian (green 0) (x - y) i j := by
  have hc : ∀ j, Continuous fun y => φ y j := fun j => (EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).continuous.comp hφ.continuous
  have hsj : ∀ j, HasCompactSupport fun y => φ y j := fun j => hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_coord φ j)
  have hG : Away (green 0) := fun z hz => KernelBasics.green_contDiffAt 0 hz
  have h1 : divergence (vectorPotential 0 φ) =
      fun x' => ∑ j, _root_.fderiv ℝ (pot (green 0) (fun y => φ y j)) x' (EuclideanSpace.single j 1) := by
    funext x'
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_coord ((vectorPotential_contDiff 0 φ hφ hs).differentiable (by simp) x')]
    congr 2
    funext x''
    exact vectorPotential_coord φ hφ hs x'' j
  have h2 : ∀ j, HasFDerivAt (fun x' => _root_.fderiv ℝ (pot (green 0) (fun y => φ y j)) x' (EuclideanSpace.single j 1))
      (∫ y, φ y j • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ (green 0) z (EuclideanSpace.single j 1)) (x - y)) x := fun j =>
    pot_second hG (hc j) (hsj j) hρ (fun y hy => hd y (tsupport_coord φ j hy)) _
  have h3 : HasFDerivAt (fun x' => ∑ j, _root_.fderiv ℝ (pot (green 0) (fun y => φ y j)) x' (EuclideanSpace.single j 1))
      (∑ j, ∫ y, φ y j • _root_.fderiv ℝ (fun z => _root_.fderiv ℝ (green 0) z (EuclideanSpace.single j 1)) (x - y)) x :=
    HasFDerivAt.fun_sum fun j _ => h2 j
  change _root_.fderiv ℝ (divergence (vectorPotential 0 φ)) x (EuclideanSpace.single i 1) = _
  rw [h1, h3.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · exact integrable_smul_kernel (fun z hz => ((hG.fderiv _) z hz).continuousAt_fderiv (by simp)) (hc j) (hsj j) hρ
      fun y hy => hd y (tsupport_coord φ j hy)

/-- The static kernel as an operator on `ℂ³`. -/
private noncomputable def staticKernel (z : Space3) : Vec3 →L[ℂ] Vec3 := Matrix.toEuclideanCLM (𝕜 := ℂ) (-hessian (green 0) z)

private theorem staticKernel_apply (z : Space3) (v : Vec3) :
    staticKernel z v = WithLp.toLp 2 ((-hessian (green 0) z).mulVec v) :=
  Matrix.toEuclideanCLM_toLp (-hessian (green 0) z) (WithLp.ofLp v)

private theorem staticKernel_measurable : StronglyMeasurable staticKernel :=
  (KernelBasics.matrix_toEuclideanCLM_continuous.measurable.comp (KernelBasics.hessian_measurable (green 0)).neg).stronglyMeasurable

private theorem staticKernel_continuousAt {z : Space3} (hz : z ≠ 0) : ContinuousAt staticKernel z := by
  have h1 : ContinuousAt (hessian (green 0)) z :=
    (KernelBasics.green_hessian_continuousOn 0).continuousAt (isOpen_ne.mem_nhds hz)
  exact KernelBasics.matrix_toEuclideanCLM_continuous.continuousAt.comp h1.neg

/-- The projection of a smooth current, away from the current, as an integral. -/
private theorem static_smooth (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    {x : Space3} {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ y ∈ tsupport φ, ρ ≤ dist x y) :
    -cgrad (divergence (vectorPotential 0 φ)) x = ∫ y, staticKernel (x - y) (φ y) := by
  have hc : ∀ j, Continuous fun y => φ y j := fun j => (EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).continuous.comp hφ.continuous
  have hsj : ∀ j, HasCompactSupport fun y => φ y j := fun j => hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_coord φ j)
  have hsub : Function.support (fun y => staticKernel (x - y) (φ y)) ⊆ Function.support φ := by
    intro y hy h0
    exact hy (by simp only [h0, map_zero])
  have hcont : Continuous fun y => staticKernel (x - y) (φ y) := by
    refine continuous_of_tsupport fun y hy => ?_
    have h1 : ContinuousAt (fun y => staticKernel (x - y)) y :=
      ContinuousAt.comp (f := fun y => x - y) (staticKernel_continuousAt (sub_ne_zero_of_far hρ (hd y (closure_mono hsub hy))))
        (continuous_const.sub continuous_id).continuousAt
    exact h1.clm_apply hφ.continuous.continuousAt
  have hint : Integrable fun y => staticKernel (x - y) (φ y) :=
    hcont.integrable_of_hasCompactSupport (hs.of_isClosed_subset (isClosed_tsupport _) (closure_mono hsub))
  have hkj : ∀ i j, Integrable fun y => φ y j • hessian (green 0) (x - y) i j := by
    intro i j
    refine integrable_smul_kernel (κ := fun z => hessian (green 0) z i j) (fun z hz => ?_) (hc j) (hsj j) hρ
      fun y hy => hd y (tsupport_coord φ j hy)
    exact continuousAt_pi.1 (continuousAt_pi.1
      ((KernelBasics.green_hessian_continuousOn 0).continuousAt (isOpen_ne.mem_nhds hz)) i) j
  ext i
  have h1 := (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).integral_comp_comm hint
  change -(cgrad (divergence (vectorPotential 0 φ)) x i) = (∫ y, staticKernel (x - y) (φ y)) i
  refine Eq.trans ?_ h1
  rw [cgrad_divergence_far φ hφ hs hρ hd i, ← integral_finsetSum _ fun j _ => hkj i j, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change -∑ j, φ y j • hessian (green 0) (x - y) i j = (staticKernel (x - y) (φ y)) i
  rw [staticKernel_apply]
  change _ = ∑ j, (-hessian (green 0) (x - y)) i j * φ y j
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.neg_apply, smul_eq_mul]
  ring

/-- An operator that vanishes on all smooth currents inside an open set is zero. -/
private theorem eq_zero_of_test {U B : Set Space3} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (D : Lp Vec3 2 (volume.restrict U) →L[ℂ] Lp Vec3 2 (volume.restrict B))
    (h : ∀ (φ : Space3 → Vec3) (Φ : Lp Vec3 2 (volume : Measure Space3)), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → Φ =ᵐ[volume] φ → D (restrictField U Φ) = 0) : D = 0 := by
  haveI : IsFiniteMeasure (volume.restrict U) := KernelBasics.finiteMeasure_restrict_of_bounded hb
  have key : ContinuousLinearMap.adjoint D = 0 := by
    ext1 w
    obtain ⟨u, hu⟩ : ∃ u, u = ContinuousLinearMap.adjoint D w := ⟨_, rfl⟩
    rw [← hu, ContinuousLinearMap.zero_apply]
    have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂(volume : Measure Space3), x ∈ U → (starRingEnd ℂ) (u x j) = 0 := by
      intro j
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => (starRingEnd ℂ) (u x j)) ?_ ?_
      · have h1 : Integrable (fun x => u x) (volume.restrict U) := (Lp.memLp u).integrable (by norm_num)
        have h2 : Integrable (fun x => u x j) (volume.restrict U) := (EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).integrable_comp h1
        have h3 : IntegrableOn (fun x => (starRingEnd ℂ) (u x j)) U volume := Complex.conjCLE.toContinuousLinearMap.integrable_comp h2
        exact h3.locallyIntegrableOn
      · intro g hg hgs hgU
        obtain ⟨φ, hφdef⟩ : ∃ φ : Space3 → Vec3, φ = fun y => (g y : ℂ) • EuclideanSpace.single j (1 : ℂ) := ⟨_, rfl⟩
        have hsub : Function.support φ ⊆ Function.support g := by
          intro y hy h0
          refine hy ?_
          rw [hφdef]
          change ((g y : ℝ) : ℂ) • _ = _
          rw [h0, Complex.ofReal_zero, zero_smul]
        have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
          rw [hφdef]
          exact (Complex.ofRealCLM.contDiff.comp hg).smul contDiff_const
        have hφs : HasCompactSupport φ := hgs.of_isClosed_subset (isClosed_tsupport _) (closure_mono hsub)
        obtain ⟨Φ, hΦ⟩ := smooth_current_global_Lp φ hφ hφs
        have h0 := h φ Φ hφ hφs ((closure_mono hsub).trans hgU) hΦ
        have h1 : ⟪u, restrictField U Φ⟫_ℂ = 0 := by
          rw [hu, ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_right]
        rw [L2.inner_def] at h1
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U), ← h1]
        · refine integral_congr_ae ?_
          filter_upwards [restrictField_coe U Φ, ae_restrict_of_ae hΦ] with x h2 h3
          rw [h2, h3, hφdef]
          change (g x : ℝ) • (starRingEnd ℂ) (u x j) = ⟪u x, (g x : ℂ) • EuclideanSpace.single j (1 : ℂ)⟫_ℂ
          rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, Complex.real_smul]
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hgU h'), zero_smul]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero Vec3 2 (volume.restrict U), ae_restrict_of_ae (ae_all_iff.2 hcomp), ae_restrict_mem hU.measurableSet]
      with x h1 h2 hx
    rw [h1]
    ext j
    have h3 := h2 j hx
    rwa [map_eq_zero] at h3
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun w => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, key, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left,
    inner_zero_right]

/-- The projection between an open set and a set away from it, for any operator that acts on smooth currents like the projection. -/
private theorem offdiag_open (P : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3))
    (hP : ∀ (φ : Space3 → Vec3) (Φ : Lp Vec3 2 (volume : Measure Space3)), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Φ =ᵐ[volume] φ → P Φ =ᵐ[volume] fun x => -cgrad (divergence (vectorPotential 0 φ)) x)
    {U B : Set Space3} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hB : MeasurableSet B) {ρ : ℝ} (hρ : 0 < ρ)
    (hfar : ∀ x ∈ B, ∀ y ∈ U, ρ ≤ dist x y) (T : Lp Vec3 2 (volume.restrict U) →L[ℂ] Lp Vec3 2 (volume.restrict B))
    (hT : ∀ f, T f =ᵐ[volume.restrict B] fun x => ∫ y in U, staticKernel (x - y) (f y)) (f : Lp Vec3 2 (volume.restrict U)) :
    restrictField B (P (ContinuousLinearMap.adjoint (restrictField U) f)) = T f := by
  have key : restrictField B ∘L P ∘L ContinuousLinearMap.adjoint (restrictField U) - T = 0 := by
    refine eq_zero_of_test hU hb _ ?_
    intro φ Φ hφ hs hsub hΦ
    rw [ContinuousLinearMap.sub_apply, sub_eq_zero]
    have h1 : ContinuousLinearMap.adjoint (restrictField U) (restrictField U Φ) = Φ := by
      refine Lp.ext ?_
      filter_upwards [adjoint_restrictField_coe U hU.measurableSet (restrictField U Φ), hΦ,
        (ae_restrict_iff' hU.measurableSet).1 (restrictField_coe U Φ)] with y hy1 hy2 hy3
      rw [hy1]
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy, hy3 hy]
      · rw [Set.indicator_of_notMem hy, hy2, image_eq_zero_of_notMem_tsupport fun h' => hy (hsub h')]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
    refine Lp.ext ?_
    filter_upwards [restrictField_coe B (P Φ), ae_restrict_of_ae (hP φ Φ hφ hs hΦ), hT (restrictField U Φ),
      ae_restrict_mem hB] with x h2 h3 h4 hx
    rw [h2, h3, h4, static_smooth φ hφ hs hρ fun y hy => hfar x hx y (hsub hy),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    · refine integral_congr_ae ?_
      filter_upwards [restrictField_coe U Φ, ae_restrict_of_ae hΦ] with y h5 h6
      rw [h5, h6]
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hsub h'), map_zero]
  have h1 := DFunLike.congr_fun key f
  change restrictField B (P (ContinuousLinearMap.adjoint (restrictField U) f)) - T f = 0 at h1
  exact sub_eq_zero.1 h1

/-- Extension by zero in two steps. -/
private theorem extend_twice {A U : Set Space3} (hA : MeasurableSet A) (hU : MeasurableSet U) (hAU : A ⊆ U)
    (f : Lp Vec3 2 (volume.restrict A)) :
    ContinuousLinearMap.adjoint (restrictField U) (transfer A U f) = ContinuousLinearMap.adjoint (restrictField A) f := by
  refine Lp.ext ?_
  filter_upwards [adjoint_restrictField_coe U hU (transfer A U f), adjoint_restrictField_coe A hA f,
    (ae_restrict_iff' hU).1 (transfer_coe A U hA f)] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, h3 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h' => hx (hAU h')]

/-- The operator with the static kernel between two sets at positive distance. -/
private theorem exists_static_operator (U B : Set Space3) (h : Apart U B) :
    ∃ T : Lp Vec3 2 (volume.restrict U) →L[ℂ] Lp Vec3 2 (volume.restrict B),
      ∀ f, T f =ᵐ[volume.restrict B] fun x => ∫ y in U, staticKernel (x - y) (f y) :=
  KernelBasics.exists_clm_integralOperator staticKernel staticKernel_measurable
    (fun r R hr => KernelBasics.continuousOn_shell_bound staticKernel (fun z hz => (staticKernel_continuousAt hz).continuousWithinAt) r R hr)
    U B h

private theorem static_hasMatrixKernel {U B : Set Space3} (T : Lp Vec3 2 (volume.restrict U) →L[ℂ] Lp Vec3 2 (volume.restrict B))
    (hT : ∀ f, T f =ᵐ[volume.restrict B] fun x => ∫ y in U, staticKernel (x - y) (f y)) :
    HasMatrixKernel (fun z => -hessian (green 0) z) T := by
  intro f
  refine (hT f).trans (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact staticKernel_apply (x - y) (f y)

/-- An open neighbourhood of the sources that still has positive distance from the receivers. -/
private theorem exists_open_apart {A B : Set Space3} (h : Apart A B) :
    ∃ (U : Set Space3) (ρ : ℝ), IsOpen U ∧ A ⊆ U ∧ 0 < ρ ∧ (∀ x ∈ B, ∀ y ∈ U, ρ ≤ dist x y) ∧ Apart U B := by
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  have hfar : ∀ x ∈ B, ∀ y ∈ Metric.thickening (ρ / 2) A, ρ / 2 ≤ dist x y := by
    intro x hx y hy
    rw [Metric.mem_thickening_iff] at hy
    obtain ⟨a, ha, hya⟩ := hy
    have h1 := hd a ha x hx
    have h2 := dist_triangle a y x
    rw [dist_comm a y, dist_comm y x] at h2
    linarith
  refine ⟨Metric.thickening (ρ / 2) A, ρ / 2, Metric.isOpen_thickening, Metric.self_subset_thickening (half_pos hρ) A, half_pos hρ, hfar,
    Metric.isOpen_thickening.measurableSet, h.measurable_right, h.bounded_left.thickening, h.bounded_right, ρ / 2, half_pos hρ,
    fun y hy x hx => ?_⟩
  rw [dist_comm]
  exact hfar x hx y hy

private theorem offdiag_smaller (P : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3))
    {A U B : Set Space3} (hA : MeasurableSet A) (hU : MeasurableSet U) (hB : MeasurableSet B) (hAU : A ⊆ U)
    (T : Lp Vec3 2 (volume.restrict U) →L[ℂ] Lp Vec3 2 (volume.restrict B))
    (key : ∀ f, restrictField B (P (ContinuousLinearMap.adjoint (restrictField U) f)) = T f) :
    transfer B B ∘L T ∘L transfer A U = restrictField B ∘L P ∘L ContinuousLinearMap.adjoint (restrictField A) := by
  refine ContinuousLinearMap.ext fun f => ?_
  change transfer B B (T (transfer A U f)) = restrictField B (P (ContinuousLinearMap.adjoint (restrictField A) f))
  exact (transfer_self B hB (T (transfer A U f))).trans ((key (transfer A U f)).symm.trans
    (congrArg (fun g => restrictField B (P g)) (extend_twice hA hU hAU f)))

private theorem offdiag_any (P : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3))
    (hP : ∀ (φ : Space3 → Vec3) (Φ : Lp Vec3 2 (volume : Measure Space3)), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Φ =ᵐ[volume] φ → P Φ =ᵐ[volume] fun x => -cgrad (divergence (vectorPotential 0 φ)) x)
    (A B : Set Space3) (h : Apart A B) :
    HasMatrixKernel (fun z => -hessian (green 0) z) (restrictField B ∘L P ∘L ContinuousLinearMap.adjoint (restrictField A)) := by
  obtain ⟨U, ρ, hU, hAU, hρ, hfar, hAp⟩ := exists_open_apart h
  obtain ⟨T, hT⟩ := exists_static_operator U B hAp
  rw [← offdiag_smaller P h.measurable_left hU.measurableSet h.measurable_right hAU T
    (offdiag_open P hP hU hAp.bounded_left h.measurable_right hρ hfar T hT)]
  exact (static_hasMatrixKernel T hT).compress h.measurable_right h.measurable_left h.measurable_right hAU subset_rfl

/-- From sources in `A` to receivers in `B`, two sets at positive distance. -/
theorem gradProj_offdiag (A B : Set Space3) (h : Apart A B) :
    HasMatrixKernel (fun z => -hessian (green 0) z) (restrictField B ∘L gradProj ∘L ContinuousLinearMap.adjoint (restrictField A)) :=
  offdiag_any gradProj (fun φ Φ hφ hs hΦ => gradProj_smooth φ hφ hs Φ hΦ) A B h

end MaxwellCapacity
