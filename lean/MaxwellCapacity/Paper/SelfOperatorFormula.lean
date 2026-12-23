/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SelfOperator.StaticPart

/-! For smooth currents inside the body the self-operator is `(I + k⁻² ∇∇·)(G * J)`. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- The restricted orthogonal projection occurring in the contact term. -/
private noncomputable def restrictedGradientProjection (C : Set Space3) :
    Lp Vec3 2 (volume.restrict C) →L[ℂ] Lp Vec3 2 (volume.restrict C) :=
  haveI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  restrictField C ∘L gradientFields.starProjection ∘L
    ContinuousLinearMap.adjoint (restrictField C)

/-- The static identity reduces to finding a global gradient field with the
correct representative and orthogonal residual. -/
private theorem restrictedGradientProjection_on_candidate
    (C : Set Space3) (J : Lp Vec3 2 (volume.restrict C))
    (v : Lp Vec3 2 (volume : Measure Space3))
    (hv : v ∈ gradientFields)
    (horth :
      ContinuousLinearMap.adjoint (restrictField C) J - v ∈ gradientFieldsᗮ)
    (f : Space3 → Vec3) (hvf : v =ᵐ[volume] f) :
    restrictedGradientProjection C J =ᵐ[volume.restrict C] f := by
  letI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  have heq : restrictedGradientProjection C J = restrictField C v := by
    change
      restrictField C
        (gradientFields.starProjection
          (ContinuousLinearMap.adjoint (restrictField C) J)) =
        restrictField C v
    rw [gradientFields.eq_starProjection_of_mem_orthogonal hv horth]
  rw [heq]
  exact (LpToLpRestrictCLM_coeFn ℂ C v).trans (ae_restrict_of_ae hvf)

private theorem selfOp_apply_decomposition (k : ℝ) (C : Set Space3)
    (J : Lp Vec3 2 (volume.restrict C)) :
    selfOp k C J =
      matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) J -
        ((k : ℂ) ^ 2)⁻¹ • restrictedGradientProjection C J := by
  rfl

private theorem current_eq_zero_off_body (C : Set Space3) (φ : Space3 → Vec3)
    (hsC : tsupport φ ⊆ interior C) (y : Space3) (hy : y ∉ C) :
    φ y = 0 := by
  by_contra hne
  have hy_support : y ∈ Function.support φ := hne
  have hy_tsupport : y ∈ tsupport φ := subset_closure hy_support
  exact hy (interior_subset (hsC hy_tsupport))

/-- On a current supported inside the body, the adjoint of restriction is its
global representative, extended by zero. This follows directly from the
integral formula for the `L²` inner product. -/
private theorem adjoint_restrictField_on_supported
    (C : Set Space3) (hC : MeasurableSet C)
    (φ : Space3 → Vec3) (hsC : tsupport φ ⊆ interior C)
    (J : Lp Vec3 2 (volume.restrict C))
    (hJ : J =ᵐ[volume.restrict C] φ)
    (Φ : Lp Vec3 2 (volume : Measure Space3))
    (hΦ : Φ =ᵐ[volume] φ) :
    ContinuousLinearMap.adjoint (restrictField C) J = Φ := by
  have hinner (w : Lp Vec3 2 (volume : Measure Space3)) :
      ⟪ContinuousLinearMap.adjoint (restrictField C) J, w⟫_ℂ =
        ⟪Φ, w⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    calc
      (∫ x, ⟪J x, (restrictField C w) x⟫_ℂ ∂volume.restrict C) =
          ∫ x, ⟪φ x, w x⟫_ℂ ∂volume.restrict C := by
        apply integral_congr_ae
        filter_upwards [hJ, LpToLpRestrictCLM_coeFn ℂ C w] with x hx hw
        change (restrictField C w) x = w x at hw
        rw [hx, hw]
      _ = ∫ x, ⟪φ x, w x⟫_ℂ := by
        rw [← integral_indicator hC]
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ C
        · simp [hx]
        · have hz : φ x = 0 := current_eq_zero_off_body C φ hsC x hx
          simp [hx, hz]
      _ = ∫ x, ⟪Φ x, w x⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [hΦ] with x hx
        rw [hx]
  first
  | exact ext_inner_right ℂ hinner
  | exact ext_inner_left ℂ hinner

/-- The source integral can be taken over all space because the current vanishes
outside the body. No integrability hypothesis is needed for this equality. -/
private theorem matrix_current_integral_restrict
    (C : Set Space3) (hC : MeasurableSet C) (φ : Space3 → Vec3)
    (hsC : tsupport φ ⊆ interior C)
    (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (x : Space3) :
    (∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (φ y)) ∂volume.restrict C) =
      ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (φ y)) := by
  rw [← integral_indicator hC]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ C
  · simp [hy]
  · have hzero : φ y = 0 := current_eq_zero_off_body C φ hsC y hy
    simp [hy, hzero]

/-- Pointwise matrix algebra separating the scalar Green term from the
regular Hessian term. -/
private theorem dyadicRegular_mulVec_formula
    (k : ℝ) (z : Space3) (v : Vec3) :
    WithLp.toLp 2 ((dyadicRegular k z).mulVec v) =
      green k z • v +
        ((k : ℂ) ^ 2)⁻¹ •
          WithLp.toLp 2
            ((hessian (fun z' => green k z' - green 0 z') z).mulVec v) := by
  ext i
  change
    ((dyadicRegular k z).mulVec v) i =
      green k z * v i +
        ((k : ℂ) ^ 2)⁻¹ *
          ((hessian (fun z' => green k z' - green 0 z') z).mulVec v) i
  simp [dyadicRegular, Matrix.mulVec, dotProduct, Matrix.one_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum,
    add_mul, mul_assoc, mul_ite, ite_mul]

/-! ### Functions with a weak singularity at the origin -/

section WeakSingularity

open Filter Topology

/-- Growth of order at most `‖z‖⁻ᵖ` at the origin, uniformly on bounded sets. -/
private def SingBound (p : ℕ) (f : Space3 → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Space3, z ≠ 0 → ‖z‖ ≤ R → ‖f z‖ ≤ A * ‖z‖⁻¹ ^ p

private theorem singBound_succ {p : ℕ} {f : Space3 → ℂ} (h : SingBound p f) :
    SingBound (p + 1) f := by
  intro R hR
  obtain ⟨A, hA, hb⟩ := h R hR
  refine ⟨A * R, by positivity, fun z hz hzR => (hb z hz hzR).trans ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : 1 ≤ R * ‖z‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hzpos]
    linarith
  calc
    A * ‖z‖⁻¹ ^ p = A * ‖z‖⁻¹ ^ p * 1 := (mul_one _).symm
    _ ≤ A * ‖z‖⁻¹ ^ p * (R * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = A * R * ‖z‖⁻¹ ^ (p + 1) := by
      rw [pow_succ]
      ring

private theorem inv_norm_sq_integrableOn (R : ℝ) :
    IntegrableOn (fun z : Space3 => ‖z‖⁻¹ ^ 2) (Metric.closedBall 0 R) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hm : Measurable (fun z : Space3 => ‖z‖⁻¹ ^ 2) := by fun_prop
  have h : LocallyIntegrable (fun z : Space3 => ‖z‖⁻¹ ^ 2) (volume : Measure Space3) := by
    refine locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure Space3))
      (C := (1 : ℝ)) (α := (2 : ℝ)) ?_ ?_ ?_ hm.aestronglyMeasurable
    · norm_num [hdim]
    · norm_num [hdim]
    · filter_upwards [] with z
      rw [Real.rpow_neg (norm_nonneg z), Real.rpow_two]
      simp
  exact h.integrableOn_isCompact (isCompact_closedBall _ _)

private theorem ae_ne_zero_space : ∀ᵐ z : Space3, z ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : Space3))

/-- A singularity of order two is integrable against a test function. -/
private theorem singBound_integrable {f ψ : Space3 → ℂ} (hf : Measurable f)
    (hb : SingBound 2 f) (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun z => f z * ψ z) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hψ
  obtain ⟨R, hR, hsub⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 (0 : Space3)
  obtain ⟨A, hA, hfb⟩ := hb R hR
  have hsupp : Function.support (fun z => f z * ψ z) ⊆ Metric.closedBall 0 R := by
    intro z hz
    refine hsub (subset_closure ?_)
    intro h0
    exact hz (by simp [h0])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine ((inv_norm_sq_integrableOn R).const_mul (A * C)).mono'
    (hf.mul hψ.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet,
    ae_restrict_of_ae ae_ne_zero_space] with z hzR hz0
  have hzn : ‖z‖ ≤ R := by simpa using hzR
  calc
    ‖f z * ψ z‖ = ‖f z‖ * ‖ψ z‖ := norm_mul _ _
    _ ≤ (A * ‖z‖⁻¹ ^ 2) * C :=
      mul_le_mul (hfb z hz0 hzn) (hC z) (norm_nonneg _) (by positivity)
    _ = A * C * ‖z‖⁻¹ ^ 2 := by ring

/-- Smooth cutoffs that vanish near the origin, with derivative at most `M / ‖z‖`. -/
private theorem exists_origin_cutoff (v : Space3) :
    ∃ (χ : ℕ → Space3 → ℂ) (M : ℝ), 0 ≤ M ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧
      (∀ n, χ n =ᶠ[𝓝 0] 0) ∧
      (∀ n z, ‖χ n z‖ ≤ 1) ∧
      (∀ n z, z ≠ 0 → ‖fderiv ℝ (χ n) z v‖ ≤ M * ‖z‖⁻¹) ∧
      (∀ z, z ≠ 0 → ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] 1) := by
  let b : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  obtain ⟨C, hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hbs.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let c : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hc : ∀ n, 0 < c n := fun n => by positivity
  let χ : ℕ → Space3 → ℂ := fun n z => ((1 - b (c n • z) : ℝ) : ℂ)
  have hsmul : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z : Space3 => c n • z) :=
    fun n => contDiff_const_smul (c n)
  refine ⟨χ, 2 * C * ‖v‖, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hbs.comp (hsmul n)))
  · intro n
    have ht : Tendsto (fun z : Space3 => c n • z) (𝓝 0) (𝓝 0) := by
      have := (hsmul n).continuous.tendsto (0 : Space3)
      simpa using this
    filter_upwards [ht.eventually b.eventuallyEq_one] with z hz
    simp only [χ, hz]
    simp
  · intro n z
    have h0 : 0 ≤ b (c n • z) := b.nonneg
    have h1 : b (c n • z) ≤ 1 := b.le_one
    simp only [χ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · intro n z hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hin : HasFDerivAt (fun w : Space3 => c n • w)
        (c n • ContinuousLinearMap.id ℝ Space3) z := (hasFDerivAt_id z).const_smul (c n)
    have hbd : HasFDerivAt (fun w : Space3 => b (c n • w))
        ((fderiv ℝ b (c n • z)).comp (c n • ContinuousLinearMap.id ℝ Space3)) z :=
      ((hbs.differentiable (by simp)) (c n • z)).hasFDerivAt.comp z hin
    have hχd : HasFDerivAt (χ n)
        (Complex.ofRealCLM.comp
          (-((fderiv ℝ b (c n • z)).comp (c n • ContinuousLinearMap.id ℝ Space3)))) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hbd.const_sub 1)
    have hval : ‖fderiv ℝ (χ n) z v‖ = c n * |fderiv ℝ b (c n • z) v| := by
      rw [hχd.fderiv]
      simp [abs_mul, abs_of_pos (hc n)]
    rw [hval]
    by_cases hlarge : c n • z ∈ tsupport (b : Space3 → ℝ)
    · rw [b.tsupport_eq] at hlarge
      have hle : c n * ‖z‖ ≤ 2 := by
        have h2 : ‖c n • z‖ ≤ 2 := by simpa using hlarge
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (hc n)] at h2
      have hle' : c n ≤ 2 * ‖z‖⁻¹ := by
        rwa [← div_eq_mul_inv, le_div_iff₀ hzpos]
      have hop : |fderiv ℝ b (c n • z) v| ≤ C * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ b (c n • z)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      calc
        c n * |fderiv ℝ b (c n • z) v| ≤ (2 * ‖z‖⁻¹) * (C * ‖v‖) :=
          mul_le_mul hle' hop (abs_nonneg _) (by positivity)
        _ = 2 * C * ‖v‖ * ‖z‖⁻¹ := by ring
    · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hlarge]
      simp only [ContinuousLinearMap.zero_apply, abs_zero, mul_zero]
      positivity
  · intro z hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖z‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnear : ∀ᶠ w : Space3 in 𝓝 z, ‖z‖ / 2 < ‖w‖ :=
      continuous_norm.continuousAt.eventually_const_lt (by linarith)
    filter_upwards [hnear] with w hw
    have hcn : 4 / ‖z‖ < c n := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [c]
      linarith
    have h4 : 4 < c n * ‖z‖ := by rwa [div_lt_iff₀ hzpos] at hcn
    have hfar : b.rOut ≤ dist (c n • w) 0 := by
      change (2 : ℝ) ≤ dist (c n • w) 0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hc n)]
      nlinarith [mul_lt_mul_of_pos_left hw (hc n)]
    simp only [χ, b.zero_of_le_dist hfar]
    simp

/-- Integration by parts across a weak singularity: no boundary term appears when the function
is `O(1 / ‖z‖)` and its derivative is `O(1 / ‖z‖²)`. -/
private theorem integral_mul_fderiv_of_singBound {f ψ : Space3 → ℂ} (v : Space3)
    (hf : Measurable f) (hfd : ∀ z, z ≠ 0 → DifferentiableAt ℝ f z)
    (hf1 : SingBound 1 f) (hf2 : SingBound 2 fun z => fderiv ℝ f z v)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) :
    ∫ z, f z * fderiv ℝ ψ z v = -∫ z, fderiv ℝ f z v * ψ z := by
  obtain ⟨χ, M, hM, hχs, hχ0, hχ1, hχd, hχe⟩ := exists_origin_cutoff v
  have hf2' : SingBound 2 f := singBound_succ hf1
  have hfm' : Measurable (fun z => fderiv ℝ f z v) := measurable_fderiv_apply_const ℝ f v
  have hψd : Continuous (fun z => fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsd : HasCompactSupport (fun z => fderiv ℝ ψ z v) := hs.fderiv_apply ℝ v
  -- integration by parts away from the origin
  have hηs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun z => χ n z * ψ z) := fun n => (hχs n).mul hψ
  have hηc : ∀ n, HasCompactSupport (fun z => χ n z * ψ z) := fun n => hs.mul_left
  have hstep : ∀ n, ∫ z, f z * fderiv ℝ (fun w => χ n w * ψ w) z v =
      -∫ z, fderiv ℝ f z v * (χ n z * ψ z) := by
    intro n
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (singBound_integrable hfm' hf2 (hηs n).continuous (hηc n))
      (singBound_integrable hf hf2'
        (((hηs n).continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hηc n).fderiv_apply ℝ v))
      (singBound_integrable hf hf2' (hηs n).continuous (hηc n)) ?_ ?_
    · intro z hz
      refine hfd z ?_
      rintro rfl
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
      filter_upwards [hχ0 n] with w hw
      simp [hw]
    · intro z _
      exact (hηs n).differentiable (by simp) z
  have hprod : ∀ n z, fderiv ℝ (fun w => χ n w * ψ w) z v =
      χ n z * fderiv ℝ ψ z v + ψ z * fderiv ℝ (χ n) z v := by
    intro n z
    rw [fderiv_fun_mul ((hχs n).differentiable (by simp) z) (hψ.differentiable (by simp) z)]
    simp
  -- the left side converges
  have hquot : SingBound 2 (fun z => ((‖z‖⁻¹ : ℝ) : ℂ) * f z) := by
    intro R hR
    obtain ⟨A, hA, hb⟩ := hf1 R hR
    refine ⟨A, hA, fun z hz hzR => ?_⟩
    have hn : ‖((‖z‖⁻¹ : ℝ) : ℂ)‖ = ‖z‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, hn]
    calc
      ‖z‖⁻¹ * ‖f z‖ ≤ ‖z‖⁻¹ * (A * ‖z‖⁻¹ ^ 1) :=
        mul_le_mul_of_nonneg_left (hb z hz hzR) (by positivity)
      _ = A * ‖z‖⁻¹ ^ 2 := by ring
  have hquotm : Measurable (fun z => ((‖z‖⁻¹ : ℝ) : ℂ) * f z) :=
    (Complex.measurable_ofReal.comp measurable_norm.inv).mul hf
  have hlim1 : Tendsto (fun n => ∫ z, f z * fderiv ℝ (fun w => χ n w * ψ w) z v) atTop
      (𝓝 (∫ z, f z * fderiv ℝ ψ z v)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖f z * fderiv ℝ ψ z v‖ + M * ‖((‖z‖⁻¹ : ℝ) : ℂ) * f z * ψ z‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hf.mul (((hηs n).continuous_fderiv (by simp)).clm_apply
        continuous_const).measurable).aestronglyMeasurable
    · exact (singBound_integrable hf hf2' hψd hsd).norm.add
        ((singBound_integrable hquotm hquot hψ.continuous hs).norm.const_mul M)
    · intro n
      filter_upwards [ae_ne_zero_space] with z hz
      have hn : ‖((‖z‖⁻¹ : ℝ) : ℂ)‖ = ‖z‖⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hprod n z, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc
          ‖f z * (χ n z * fderiv ℝ ψ z v)‖ = ‖χ n z‖ * ‖f z * fderiv ℝ ψ z v‖ := by
            simp only [norm_mul]
            ring
          _ ≤ 1 * ‖f z * fderiv ℝ ψ z v‖ :=
            mul_le_mul_of_nonneg_right (hχ1 n z) (norm_nonneg _)
          _ = ‖f z * fderiv ℝ ψ z v‖ := one_mul _
      · calc
          ‖f z * (ψ z * fderiv ℝ (χ n) z v)‖ =
              ‖fderiv ℝ (χ n) z v‖ * (‖f z‖ * ‖ψ z‖) := by
            simp only [norm_mul]
            ring
          _ ≤ (M * ‖z‖⁻¹) * (‖f z‖ * ‖ψ z‖) :=
            mul_le_mul_of_nonneg_right (hχd n z hz) (by positivity)
          _ = M * ‖((‖z‖⁻¹ : ℝ) : ℂ) * f z * ψ z‖ := by
            rw [norm_mul, norm_mul, hn]
            ring
    · filter_upwards [ae_ne_zero_space] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχe z hz] with n hn
      have h1 : fderiv ℝ (χ n) z = 0 := by
        rw [hn.fderiv_eq]
        exact fderiv_const_apply (1 : ℂ)
      rw [hprod n z, hn.eq_of_nhds, h1]
      simp
  -- the right side converges
  have hlim2 : Tendsto (fun n => ∫ z, fderiv ℝ f z v * (χ n z * ψ z)) atTop
      (𝓝 (∫ z, fderiv ℝ f z v * ψ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖fderiv ℝ f z v * ψ z‖) ?_ ?_ ?_ ?_
    · intro n
      exact (hfm'.mul (hηs n).continuous.measurable).aestronglyMeasurable
    · exact (singBound_integrable hfm' hf2 hψ.continuous hs).norm
    · intro n
      filter_upwards [] with z
      calc
        ‖fderiv ℝ f z v * (χ n z * ψ z)‖ = ‖χ n z‖ * ‖fderiv ℝ f z v * ψ z‖ := by
          simp only [norm_mul]
          ring
        _ ≤ 1 * ‖fderiv ℝ f z v * ψ z‖ :=
          mul_le_mul_of_nonneg_right (hχ1 n z) (norm_nonneg _)
        _ = ‖fderiv ℝ f z v * ψ z‖ := one_mul _
    · filter_upwards [ae_ne_zero_space] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχe z hz] with n hn
      rw [hn.eq_of_nhds]
      simp
  refine tendsto_nhds_unique hlim1 ?_
  simp only [hstep]
  exact hlim2.neg

/-! ### Smooth functions of the distance -/

private theorem norm_hasFDerivAt {z : Space3} (hz : z ≠ 0) :
    HasFDerivAt (fun w : Space3 => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  have he : (fun w : Space3 => √(‖w‖ ^ 2)) = fun w => ‖w‖ :=
    funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [he, Real.sqrt_sq (norm_nonneg z)] at h
  convert h using 1
  ext u
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  norm_num

/-- The direction cosine `⟪z, v⟫ / ‖z‖`. -/
private noncomputable def cosine (v z : Space3) : ℝ := ‖z‖⁻¹ * ⟪z, v⟫_ℝ

private theorem abs_cosine_le (v z : Space3) : |cosine v z| ≤ ‖v‖ := by
  by_cases hz : z = 0
  · simp [cosine, hz]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [cosine, abs_mul, abs_of_pos (inv_pos.mpr hzpos)]
    calc
      ‖z‖⁻¹ * |⟪z, v⟫_ℝ| ≤ ‖z‖⁻¹ * (‖z‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by positivity)
      _ = ‖v‖ := by field_simp

private theorem cosine_hasFDerivAt (v : Space3) {z : Space3} (hz : z ≠ 0) :
    HasFDerivAt (cosine v)
      (‖z‖⁻¹ • innerSL ℝ v + ⟪z, v⟫_ℝ • (-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z)) z := by
  have hzne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hinv : HasFDerivAt (fun w : Space3 => ‖w‖⁻¹)
      ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
    (hasDerivAt_inv hzne).comp_hasFDerivAt z (norm_hasFDerivAt hz)
  have hinner : HasFDerivAt (fun w : Space3 => ⟪w, v⟫_ℝ) (innerSL ℝ v) z := by
    have h := (innerSL ℝ v).hasFDerivAt (x := z)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact real_inner_comm v w
  exact hinv.mul hinner

private theorem abs_fderiv_cosine_le (u v : Space3) {z : Space3} (hz : z ≠ 0) :
    |fderiv ℝ (cosine v) z u| ≤ 2 * ‖u‖ * ‖v‖ * ‖z‖⁻¹ := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hval : fderiv ℝ (cosine v) z u =
      ‖z‖⁻¹ * ⟪v, u⟫_ℝ - ‖z‖⁻¹ * (cosine v z * cosine u z) := by
    rw [(cosine_hasFDerivAt v hz).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, cosine]
    field_simp
    ring
  rw [hval]
  have h1 : |⟪v, u⟫_ℝ| ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
  have h2 : |cosine v z * cosine u z| ≤ ‖v‖ * ‖u‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_cosine_le v z) (abs_cosine_le u z) (abs_nonneg _) (norm_nonneg _)
  calc
    |‖z‖⁻¹ * ⟪v, u⟫_ℝ - ‖z‖⁻¹ * (cosine v z * cosine u z)| =
        ‖z‖⁻¹ * |⟪v, u⟫_ℝ - cosine v z * cosine u z| := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hzpos)]
    _ ≤ ‖z‖⁻¹ * (‖v‖ * ‖u‖ + ‖v‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = 2 * ‖u‖ * ‖v‖ * ‖z‖⁻¹ := by ring

private theorem comp_norm_hasFDerivAt {h : ℝ → ℂ} (hh : Differentiable ℝ h) {z : Space3}
    (hz : z ≠ 0) :
    HasFDerivAt (fun w : Space3 => h ‖w‖)
      ((‖z‖⁻¹ • innerSL ℝ z).smulRight (deriv h ‖z‖)) z := by
  have he : (‖z‖⁻¹ • innerSL ℝ z).smulRight (deriv h ‖z‖) =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv h ‖z‖)).comp (‖z‖⁻¹ • innerSL ℝ z) :=
    ContinuousLinearMap.ext fun u => by simp [mul_assoc]
  rw [he]
  exact (hh ‖z‖).hasDerivAt.hasFDerivAt.comp z (norm_hasFDerivAt hz)

private theorem comp_norm_fderiv_apply {h : ℝ → ℂ} (hh : Differentiable ℝ h) (v : Space3)
    {z : Space3} (hz : z ≠ 0) :
    fderiv ℝ (fun w : Space3 => h ‖w‖) z v = cosine v z • deriv h ‖z‖ := by
  rw [(comp_norm_hasFDerivAt hh hz).fderiv]
  simp [cosine, mul_smul]

/-- A continuous function of the distance is bounded on bounded sets. -/
private theorem comp_norm_bound {h : ℝ → ℂ} (hh : Continuous h) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space3, ‖z‖ ≤ R → ‖h ‖z‖‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hh.continuousOn
  exact ⟨max C 0, le_max_right _ _,
    fun z hz => (hC ‖z‖ ⟨norm_nonneg z, hz⟩).trans (le_max_left _ _)⟩

/-- Two derivatives of a smooth function of the distance: the first is bounded, the second is
`O(1 / ‖z‖)`. The function may have any value at the origin. -/
private theorem radial_singBound {g : Space3 → ℂ} {h : ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hgh : ∀ z, z ≠ 0 → g z = h ‖z‖) :
    (∀ z, z ≠ 0 → DifferentiableAt ℝ g z) ∧ SingBound 1 g ∧
    (∀ v z, z ≠ 0 → DifferentiableAt ℝ (fun w => fderiv ℝ g w v) z) ∧
    (∀ v, SingBound 1 fun z => fderiv ℝ g z v) ∧
    ∀ u v, SingBound 2 fun z => fderiv ℝ (fun w => fderiv ℝ g w v) z u := by
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hh'd : Differentiable ℝ (deriv h) := hh'.differentiable (by simp)
  have hh'' : Continuous (deriv (deriv h)) := hh'.continuous_deriv (by simp)
  have hnear : ∀ z : Space3, z ≠ 0 → ∀ᶠ w in 𝓝 z, w ≠ 0 :=
    fun z hz => isOpen_compl_singleton.mem_nhds hz
  have hge : ∀ z, z ≠ 0 → g =ᶠ[𝓝 z] fun w => h ‖w‖ := by
    intro z hz
    filter_upwards [hnear z hz] with w hw
    exact hgh w hw
  have hD : ∀ v z, z ≠ 0 → fderiv ℝ g z v = cosine v z • deriv h ‖z‖ := by
    intro v z hz
    rw [(hge z hz).fderiv_eq, comp_norm_fderiv_apply hhd v hz]
  have hDe : ∀ v z, z ≠ 0 →
      (fun w => fderiv ℝ g w v) =ᶠ[𝓝 z] fun w => cosine v w • deriv h ‖w‖ := by
    intro v z hz
    filter_upwards [hnear z hz] with w hw
    exact hD v w hw
  have hD2 : ∀ v z, z ≠ 0 →
      HasFDerivAt (fun w => cosine v w • deriv h ‖w‖)
        (cosine v z • (‖z‖⁻¹ • innerSL ℝ z).smulRight (deriv (deriv h) ‖z‖) +
          (fderiv ℝ (cosine v) z).smulRight (deriv h ‖z‖)) z := by
    intro v z hz
    exact (cosine_hasFDerivAt v hz).differentiableAt.hasFDerivAt.smul
      (comp_norm_hasFDerivAt hh'd hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (comp_norm_hasFDerivAt hhd hz).differentiableAt.congr_of_eventuallyEq (hge z hz)
  · refine singBound_succ (p := 0) ?_
    intro R _
    obtain ⟨C, hC0, hC⟩ := comp_norm_bound hhd.continuous R
    refine ⟨C, hC0, fun z hz hzR => ?_⟩
    rw [hgh z hz, pow_zero, mul_one]
    exact hC z hzR
  · intro v z hz
    exact (hD2 v z hz).differentiableAt.congr_of_eventuallyEq (hDe v z hz)
  · intro v
    refine singBound_succ (p := 0) ?_
    intro R _
    obtain ⟨C, hC0, hC⟩ := comp_norm_bound hh'd.continuous R
    refine ⟨‖v‖ * C, by positivity, fun z hz hzR => ?_⟩
    beta_reduce
    rw [hD v z hz, pow_zero, mul_one, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_cosine_le v z) (hC z hzR) (norm_nonneg _) (norm_nonneg _)
  · intro u v
    refine singBound_succ (p := 1) ?_
    intro R hR
    obtain ⟨C1, hC10, hC1⟩ := comp_norm_bound hh'd.continuous R
    obtain ⟨C2, hC20, hC2⟩ := comp_norm_bound hh'' R
    refine ⟨‖u‖ * ‖v‖ * C2 * R + 2 * ‖u‖ * ‖v‖ * C1, by positivity, fun z hz hzR => ?_⟩
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : 1 ≤ R * ‖z‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hzpos]
      linarith
    have hval : fderiv ℝ (fun w => fderiv ℝ g w v) z u =
        cosine v z • cosine u z • deriv (deriv h) ‖z‖ +
          fderiv ℝ (cosine v) z u • deriv h ‖z‖ := by
      rw [(hDe v z hz).fderiv_eq, (hD2 v z hz).fderiv]
      simp [cosine, mul_smul]
    have ha : ‖cosine v z • cosine u z • deriv (deriv h) ‖z‖‖ ≤ ‖u‖ * ‖v‖ * C2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |cosine v z| * (|cosine u z| * ‖deriv (deriv h) ‖z‖‖) ≤ ‖v‖ * (‖u‖ * C2) :=
          mul_le_mul (abs_cosine_le v z)
            (mul_le_mul (abs_cosine_le u z) (hC2 z hzR) (norm_nonneg _) (norm_nonneg _))
            (by positivity) (norm_nonneg _)
        _ = ‖u‖ * ‖v‖ * C2 := by ring
    have hb : ‖fderiv ℝ (cosine v) z u • deriv h ‖z‖‖ ≤ 2 * ‖u‖ * ‖v‖ * ‖z‖⁻¹ * C1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_fderiv_cosine_le u v hz) (hC1 z hzR) (norm_nonneg _)
        (by positivity)
    beta_reduce
    rw [hval, pow_one]
    calc
      ‖cosine v z • cosine u z • deriv (deriv h) ‖z‖ + fderiv ℝ (cosine v) z u • deriv h ‖z‖‖ ≤
          ‖u‖ * ‖v‖ * C2 + 2 * ‖u‖ * ‖v‖ * ‖z‖⁻¹ * C1 := (norm_add_le _ _).trans (add_le_add ha hb)
      _ ≤ ‖u‖ * ‖v‖ * C2 * (R * ‖z‖⁻¹) + 2 * ‖u‖ * ‖v‖ * ‖z‖⁻¹ * C1 := by
        refine add_le_add ?_ le_rfl
        exact le_mul_of_one_le_right (by positivity) h1
      _ = (‖u‖ * ‖v‖ * C2 * R + 2 * ‖u‖ * ‖v‖ * C1) * ‖z‖⁻¹ := by ring

/-- `(e^{ikr} - 1) / (4πr)` extends to a smooth function of `r ∈ ℝ`. -/
private theorem exists_regular_profile (k : ℝ) :
    ∃ h : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ z : Space3, z ≠ 0 → green k z - green 0 z = h ‖z‖ := by
  let E : ℂ → ℂ := fun w => cexp (I * k * w)
  have hE : Differentiable ℂ E := by
    intro w
    fun_prop
  have hS : Differentiable ℂ (dslope E 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hE.differentiableOn
  have hSs : ContDiff ℝ (⊤ : ℕ∞) (dslope E 0) := (hS.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  refine ⟨fun r => dslope E 0 (r : ℂ) / (4 * Real.pi),
    (hSs.comp Complex.ofRealCLM.contDiff).div_const _, fun z hz => ?_⟩
  have hzne : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  change _ = dslope E 0 (‖z‖ : ℂ) / (4 * Real.pi)
  rw [dslope_of_ne E hzne, slope_def_field]
  simp only [green, outgoing, E, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_zero]
  ring

/-- One entry of the regular Hessian against a scalar test function: integrability, and both
derivatives moved onto the test function. -/
private theorem regular_hessian_entry (k : ℝ) (i j : Fin 3) {ψ : Space3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun z => hessian (fun w => green k w - green 0 w) z i j * ψ z) ∧
    ∫ z, hessian (fun w => green k w - green 0 w) z i j * ψ z =
      ∫ z, (green k z - green 0 z) *
        fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) := by
  obtain ⟨h, hh, hgh⟩ := exists_regular_profile k
  obtain ⟨hgd, hg1, hg1d, hg1b, hg2⟩ :=
    radial_singBound (g := fun z => green k z - green 0 z) hh hgh
  have hgm : Measurable (fun z => green k z - green 0 z) :=
    (green_measurable_for_convolution k).sub (green_measurable_for_convolution 0)
  have hψi : ContDiff ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ ψ w (EuclideanSpace.single i 1)) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 := integral_mul_fderiv_of_singBound (EuclideanSpace.single i 1)
    (measurable_fderiv_apply_const ℝ _ (EuclideanSpace.single j 1))
    (hg1d (EuclideanSpace.single j 1)) (hg1b (EuclideanSpace.single j 1))
    (hg2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hψ hs
  have h2 := integral_mul_fderiv_of_singBound (EuclideanSpace.single j 1) hgm hgd hg1
    (singBound_succ (hg1b (EuclideanSpace.single j 1))) hψi (hs.fderiv_apply ℝ _)
  refine ⟨singBound_integrable (measurable_fderiv_apply_const ℝ _ (EuclideanSpace.single i 1))
    (hg2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hψ.continuous hs, ?_⟩
  rw [h2, h1, neg_neg]
  rfl

end WeakSingularity

/-- Directional derivative of one component of a reflected field. -/
private theorem fderiv_reflected_component {F : Space3 → Vec3} (hF : Differentiable ℝ F)
    (x : Space3) (j : Fin 3) (w v : Space3) :
    fderiv ℝ (fun w' => F (x - w') j) w v = -(fderiv ℝ F (x - w) v) j := by
  have hsub : HasFDerivAt (fun w' : Space3 => x - w') (-ContinuousLinearMap.id ℝ Space3) w :=
    (hasFDerivAt_id w).const_sub x
  have h : HasFDerivAt (fun w' => F (x - w') j)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).comp
        ((fderiv ℝ F (x - w)).comp (-ContinuousLinearMap.id ℝ Space3))) w :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp w
      ((hF (x - w)).hasFDerivAt.comp w hsub)
  rw [h.fderiv]
  simp

private theorem second_fderiv_symm {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (y u v : Space3) :
    fderiv ℝ (fun y' => fderiv ℝ φ y' u) y v = fderiv ℝ (fun y' => fderiv ℝ φ y' v) y u := by
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) y := hφ'.differentiable (by simp) y
  have h (a b : Space3) :
      fderiv ℝ (fun y' => fderiv ℝ φ y' a) y b = fderiv ℝ (fderiv ℝ φ) y b a := by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [h, h]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) v u

private theorem directional_contDiff {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (v : Space3) : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ y v) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

/-- Both derivatives of `∇ ∇·` can be put on the current. -/
private theorem cgrad_divergence_vectorPotential
    (k : ℝ) (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) (i : Fin 3) :
    cgrad (divergence (vectorPotential k φ)) x i =
      ∑ j, vectorPotential k
        (fun y => fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) y
          (EuclideanSpace.single i 1)) x j := by
  have hφj (j : Fin 3) := directional_contDiff hφ (EuclideanSpace.single j 1)
  have hsj (j : Fin 3) : HasCompactSupport (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) :=
    hs.fderiv_apply ℝ _
  have hdiv : divergence (vectorPotential k φ) = fun x' =>
      ∑ j, vectorPotential k (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x' j := by
    funext x'
    unfold divergence
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vectorPotential_fderiv_apply k φ hφ hs]
  have hd : HasFDerivAt
      (fun x' => ∑ j, vectorPotential k
        (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x' j)
      (∑ j, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).comp
        (fderiv ℝ (vectorPotential k
          (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))) x)) x :=
    HasFDerivAt.fun_sum fun j _ =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp x
        ((vectorPotential_contDiff k _ (hφj j) (hsj j)).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (divergence (vectorPotential k φ)) x (EuclideanSpace.single i 1) = _
  rw [hdiv, hd.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (fderiv ℝ (vectorPotential k _) x (EuclideanSpace.single i 1)) j = _
  rw [vectorPotential_fderiv_apply k _ (hφj j) (hsj j)]

/-- One matrix entry of the regular Hessian, in the source variable. -/
private theorem regular_hessian_entry_source
    (k : ℝ) (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) (i j : Fin 3) :
    Integrable (fun y => hessian (fun z => green k z - green 0 z) (x - y) i j * φ y j) ∧
    ∫ y, hessian (fun z => green k z - green 0 z) (x - y) i j * φ y j =
      ∫ y, (green k (x - y) - green 0 (x - y)) *
        fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) y
          (EuclideanSpace.single i 1) j := by
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun w => φ (x - w) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).contDiff.comp
      (hφ.comp (contDiff_const.sub contDiff_id))
  have hθs : HasCompactSupport (fun w => φ (x - w) j) :=
    (hs.comp_homeomorph (IsometryEquiv.subLeft x).toHomeomorph).comp_left
      (g := fun v : Vec3 => v j) rfl
  obtain ⟨hint, heq⟩ := regular_hessian_entry k i j hθ hθs
  have hsecond (z : Space3) :
      fderiv ℝ (fun w => fderiv ℝ (fun w' => φ (x - w') j) w (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) (x - z)
          (EuclideanSpace.single i 1) j := by
    have h1 : (fun w => fderiv ℝ (fun w' => φ (x - w') j) w (EuclideanSpace.single i 1)) =
        fun w => -((fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) (x - w) j) :=
      funext fun w => fderiv_reflected_component (hφ.differentiable (by simp)) x j w _
    rw [h1, fderiv_fun_neg, ContinuousLinearMap.neg_apply,
      fderiv_reflected_component ((directional_contDiff hφ _).differentiable (by simp)) x j z,
      neg_neg, second_fderiv_symm hφ]
  refine ⟨by simpa only [sub_sub_cancel] using hint.comp_sub_left x, ?_⟩
  calc
    ∫ y, hessian (fun z => green k z - green 0 z) (x - y) i j * φ y j =
        ∫ z, hessian (fun w => green k w - green 0 w) z i j * φ (x - z) j := by
      rw [← integral_sub_left_eq_self
        (fun z => hessian (fun w => green k w - green 0 w) z i j * φ (x - z) j) volume x]
      simp only [sub_sub_cancel]
    _ = ∫ z, (green k z - green 0 z) *
          fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) (x - z)
            (EuclideanSpace.single i 1) j := by
      rw [heq]
      simp only [hsecond]
    _ = ∫ y, (green k (x - y) - green 0 (x - y)) *
          fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) y
            (EuclideanSpace.single i 1) j := by
      rw [← integral_sub_left_eq_self
        (fun z => (green k z - green 0 z) *
          fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) (x - z)
            (EuclideanSpace.single i 1) j) volume x]
      simp only [sub_sub_cancel]

/-- The remaining regular-kernel analytic input: integrability of the
regular Hessian and transfer of its two derivatives through convolution.
Integrability of the scalar Green summand is handled separately. -/
private theorem regular_green_hessian_integrability_and_transfer
    (k : ℝ) (hk : 0 < k) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (x : Space3) :
    Integrable (fun y =>
      WithLp.toLp 2
        ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec (φ y))) ∧
    (∫ y, WithLp.toLp 2
      ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec (φ y))) =
      cgrad (divergence (vectorPotential k φ)) x -
        cgrad (divergence (vectorPotential 0 φ)) x := by
  have hint (i : Fin 3) : Integrable (fun y =>
      (WithLp.toLp 2
        ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec (φ y)) : Vec3) i) := by
    change Integrable fun y =>
      ∑ j, hessian (fun z => green k z - green 0 z) (x - y) i j * φ y j
    exact integrable_finsetSum _ fun j _ => (regular_hessian_entry_source k φ hφ hs x i j).1
  refine ⟨Integrable.of_eval_piLp hint, ?_⟩
  ext i
  rw [eval_integral_piLp hint i, PiLp.sub_apply,
    cgrad_divergence_vectorPotential k φ hφ hs x i,
    cgrad_divergence_vectorPotential 0 φ hφ hs x i, ← Finset.sum_sub_distrib]
  change ∫ y, ∑ j, hessian (fun z => green k z - green 0 z) (x - y) i j * φ y j = _
  rw [integral_finsetSum _ fun j _ => (regular_hessian_entry_source k φ hφ hs x i j).1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD := directional_contDiff (directional_contDiff hφ (EuclideanSpace.single j 1))
    (EuclideanSpace.single i 1)
  have hDs : HasCompactSupport (fun y =>
      fderiv ℝ (fun y' => fderiv ℝ φ y' (EuclideanSpace.single j 1)) y
        (EuclideanSpace.single i 1)) := (hs.fderiv_apply ℝ _).fderiv_apply ℝ _
  rw [(regular_hessian_entry_source k φ hφ hs x i j).2, ← PiLp.sub_apply,
    vectorPotential_sub_eq_regular_integral k _ hD hDs x,
    eval_integral_piLp (fun l => (regular_green_integrable_on_current k _ hD hDs x).eval_piLp l) j]
  rfl

/-- The analytic input for the regular part: integrability of both summands
and transfer of the regular Hessian through convolution.

The scalar Green term and the factor `k⁻²` are handled separately by
linearity of the integral. -/
private theorem regular_green_hessian_convolution
    (k : ℝ) (hk : 0 < k) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (x : Space3) :
    Integrable (fun y => green k (x - y) • φ y) ∧
    Integrable (fun y =>
      WithLp.toLp 2
        ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec (φ y))) ∧
    (∫ y, WithLp.toLp 2
      ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec (φ y))) =
      cgrad (divergence (vectorPotential k φ)) x -
        cgrad (divergence (vectorPotential 0 φ)) x := by
  obtain ⟨hhessian, htransfer⟩ :=
    regular_green_hessian_integrability_and_transfer k hk φ hφ hs x
  exact ⟨vectorPotential_integrable k φ hφ hs x, hhessian, htransfer⟩

/-- Analytic regular-part identity: transfer the two derivatives of `Gₖ - G₀`
through convolution with the smooth compactly supported current. -/
private theorem regular_green_integral_formula
    (k : ℝ) (hk : 0 < k) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (x : Space3) :
    (∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (φ y))) =
      vectorPotential k φ x +
        ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x -
        ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential 0 φ)) x := by
  obtain ⟨hgreen, hhessian, htransfer⟩ :=
    regular_green_hessian_convolution k hk φ hφ hs x
  have hscaled :
      Integrable (fun y =>
        ((k : ℂ) ^ 2)⁻¹ •
          WithLp.toLp 2
            ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec
              (φ y))) := by
    first
    | exact hhessian.smul _
    | exact
        (ContinuousLinearMap.lsmul ℝ ℂ (((k : ℂ) ^ 2)⁻¹) :
          Vec3 →L[ℝ] Vec3).integrable_comp hhessian
  calc
    (∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (φ y))) =
        ∫ y, (green k (x - y) • φ y +
          ((k : ℂ) ^ 2)⁻¹ •
            WithLp.toLp 2
              ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec
                (φ y))) := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact dyadicRegular_mulVec_formula k (x - y) (φ y)
    _ = vectorPotential k φ x +
        ((k : ℂ) ^ 2)⁻¹ •
          (∫ y, WithLp.toLp 2
            ((hessian (fun z => green k z - green 0 z) (x - y)).mulVec
              (φ y))) := by
      simpa only [vectorPotential, integral_smul] using
        (integral_add hgreen hscaled)
    _ = vectorPotential k φ x +
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x -
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential 0 φ)) x := by
      rw [htransfer, smul_sub]
      abel

/-- Analytic static-part identity: the Newtonian gradient is minus the
orthogonal projection of the zero-extended current onto gradient fields. -/
private theorem restrictedGradientProjection_on_smooth
    (C : Set Space3) (hC : MeasurableSet C)
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (hsC : tsupport φ ⊆ interior C)
    (J : Lp Vec3 2 (volume.restrict C)) (hJ : J =ᵐ[volume.restrict C] φ) :
    restrictedGradientProjection C J =ᵐ[volume.restrict C]
      fun x => -cgrad (divergence (vectorPotential 0 φ)) x := by
  obtain ⟨Φ, v, hΦ, hvf, hv, horth⟩ :=
    newtonian_gradient_decomposition φ hφ hs
  have hext : ContinuousLinearMap.adjoint (restrictField C) J = Φ :=
    adjoint_restrictField_on_supported C hC φ hsC J hJ Φ hΦ
  have horth' :
      ContinuousLinearMap.adjoint (restrictField C) J - v ∈ gradientFieldsᗮ := by
    rw [hext]
    exact horth
  exact restrictedGradientProjection_on_candidate C J v hv horth'
    (fun x => -cgrad (divergence (vectorPotential 0 φ)) x) hvf

private theorem matrixOp_dyadicRegular_on_smooth
    (k : ℝ) (hk : 0 < k) (C : Set Space3) (hC : MeasurableSet C)
    (hb : Bornology.IsBounded C)
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (hsC : tsupport φ ⊆ interior C)
    (J : Lp Vec3 2 (volume.restrict C)) (hJ : J =ᵐ[volume.restrict C] φ) :
    matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) J
      =ᵐ[volume.restrict C] fun x =>
        vectorPotential k φ x +
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x -
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential 0 φ)) x := by
  have hkernel := (selfOp_properties k hk C hC hb).1 J
  have hreplace (x : Space3) :
      (∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (J y))
        ∂volume.restrict C) =
      ∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (φ y))
        ∂volume.restrict C := by
    apply integral_congr_ae
    filter_upwards [hJ] with y hy
    rw [hy]
  filter_upwards [hkernel] with x hx
  calc
    (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) J) x =
        ∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (J y))
          ∂volume.restrict C := hx
    _ = ∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (φ y))
          ∂volume.restrict C := hreplace x
    _ = ∫ y, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (φ y)) :=
      matrix_current_integral_restrict C hC φ hsC (dyadicRegular k) x
    _ = vectorPotential k φ x +
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x -
          ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential 0 φ)) x :=
      regular_green_integral_formula k hk φ hφ hs x

/-- For `k > 0` and a bounded measurable body the self-operator is, on smooth currents with compact support inside the body,
the printed formula `S J = (I + k⁻² ∇∇·)(G * J)`, with its contact term. -/
theorem selfOp_eq_dyadic_operator (k : ℝ) (hk : 0 < k) (C : Set Space3) (hC : MeasurableSet C) (hb : Bornology.IsBounded C)
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (hsC : tsupport φ ⊆ interior C)
    (J : Lp Vec3 2 (volume.restrict C)) (hJ : J =ᵐ[volume.restrict C] φ) :
    selfOp k C J =ᵐ[volume.restrict C] fun x =>
      vectorPotential k φ x + ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x := by
  have hregular :=
    matrixOp_dyadicRegular_on_smooth k hk C hC hb φ hφ hs hsC J hJ
  have hstatic :=
    restrictedGradientProjection_on_smooth C hC φ hφ hs hsC J hJ
  rw [selfOp_apply_decomposition]
  filter_upwards
      [Lp.coeFn_sub
        (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) J)
        (((k : ℂ) ^ 2)⁻¹ • restrictedGradientProjection C J),
       Lp.coeFn_smul ((k : ℂ) ^ 2)⁻¹ (restrictedGradientProjection C J),
       hregular, hstatic] with x hsub hsmul hreg hstat
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [hreg, hstat]
  simp only [smul_neg, sub_neg_eq_add]
  abel

end MaxwellCapacity
