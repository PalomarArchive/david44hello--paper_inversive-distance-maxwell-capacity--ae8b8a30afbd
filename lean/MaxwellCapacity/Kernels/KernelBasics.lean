/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs

/-! Integral operators with bounded kernels, and the two kernels away from the origin. -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace MaxwellCapacity

/-- The scalar kernel as an operator on `ℂ`. -/
noncomputable def scalarKernel (k : ℝ) (z : Space3) : ℂ →L[ℂ] ℂ := green k z • ContinuousLinearMap.id ℂ ℂ

/-- The dyadic kernel as an operator on `ℂ³`. -/
noncomputable def dyadicKernel (k : ℝ) (z : Space3) : Vec3 →L[ℂ] Vec3 := Matrix.toEuclideanCLM (𝕜 := ℂ) (dyadic k z)

namespace KernelBasics

theorem green_measurable (k : ℝ) : Measurable (green k) := by
  unfold green outgoing
  fun_prop

/-- Total Fréchet derivatives give measurable Hessian entries, including at
points where the original function is not differentiable. -/
theorem hessian_measurable (g : Space3 → ℂ) :
    Measurable (hessian g) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  refine measurable_pi_iff.mpr (fun j => ?_)
  exact measurable_fderiv_apply_const ℝ
    (fun z' => fderiv ℝ g z' (EuclideanSpace.single j 1))
    (EuclideanSpace.single i 1)

theorem dyadic_measurable (k : ℝ) :
    Measurable (dyadic k) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  refine measurable_pi_iff.mpr (fun j => ?_)
  have hh : Measurable (fun z : Space3 => hessian (green k) z i j) :=
    measurable_pi_iff.mp
      (measurable_pi_iff.mp (hessian_measurable (green k)) i) j
  change Measurable (fun z : Space3 =>
    green k z * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
      ((k : ℂ) ^ 2)⁻¹ * hessian (green k) z i j)
  exact ((green_measurable k).mul measurable_const).add
    (measurable_const.mul hh)

theorem matrix_toEuclideanCLM_continuous :
    Continuous
      (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
        Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
  let L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Vec3 →L[ℂ] Vec3) :=
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℂ) M
      map_add' := by
        intro A B
        first
        | exact map_add (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) A B
        | ext v i
          change (∑ j, (A i j + B i j) * v j) =
            (∑ j, A i j * v j) + ∑ j, B i j * v j
          simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        first
        | exact map_smul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) c A
        | ext v i
          change (∑ j, (c * A i j) * v j) =
            c * ∑ j, A i j * v j
          simp only [Finset.mul_sum, mul_assoc] }
  exact L.continuous_of_finiteDimensional

/-- The matrix-to-operator map is continuous because its domain is
finite-dimensional. -/
theorem dyadicKernel_stronglyMeasurable (k : ℝ) :
    StronglyMeasurable (dyadicKernel k) := by
  exact
    (matrix_toEuclideanCLM_continuous.measurable.comp
      (dyadic_measurable k)).stronglyMeasurable

theorem green_norm_eq (k : ℝ) (z : Space3) :
    ‖green k z‖ = (1 / ‖z‖) / (4 * Real.pi) := by
  have he : ‖cexp (I * (k : ℂ) * (‖z‖ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hn : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    simp
  have hp : ‖(4 : ℂ) * (Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [norm_mul]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  change
    ‖cexp (I * (k : ℂ) * (‖z‖ : ℂ)) /
      (‖z‖ : ℂ) / (4 * (Real.pi : ℂ))‖ =
      (1 / ‖z‖) / (4 * Real.pi)
  rw [norm_div, norm_div, he, hn, hp]

theorem green_shell_bound (k : ℝ) (ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖green k z‖ ≤ C := by
  refine ⟨(1 / ρ) / (4 * Real.pi), ?_⟩
  intro z hz _
  rw [green_norm_eq]
  exact div_le_div_of_nonneg_right
    (one_div_le_one_div_of_le hρ hz) (by positivity)

theorem green_contDiffAt (k : ℝ) {z : Space3} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (green k) z := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Space3 => ‖w‖) z :=
    contDiffAt_norm ℝ hz
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 => (‖w‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
  have harg : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 => I * (k : ℂ) * (‖w‖ : ℂ)) z :=
    contDiffAt_const.mul hc
  have he : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 => cexp (I * (k : ℂ) * (‖w‖ : ℂ))) z :=
    harg.cexp
  have ha : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 => (‖w‖ * (4 * Real.pi))⁻¹) z := by
    apply (hn.mul contDiffAt_const).inv
    exact mul_ne_zero (norm_ne_zero_iff.mpr hz) (by positivity)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 =>
        (‖w‖ * (4 * Real.pi))⁻¹ •
          cexp (I * (k : ℂ) * (‖w‖ : ℂ))) z :=
    ha.smul he
  have hEq : green k =
      (fun w : Space3 =>
        (‖w‖ * (4 * Real.pi))⁻¹ •
          cexp (I * (k : ℂ) * (‖w‖ : ℂ))) := by
    funext w
    simp [green, outgoing, Algebra.smul_def, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  rw [hEq]
  exact hs

theorem green_continuousOn (k : ℝ) :
    ContinuousOn (green k) {z : Space3 | z ≠ 0} := by
  intro z hz
  exact (green_contDiffAt k hz).continuousAt.continuousWithinAt

/-- Smoothness away from the origin implies continuity of the two
evaluated Fréchet derivatives. -/
theorem green_hessian_continuousOn (k : ℝ) :
    ContinuousOn (hessian (green k)) {z : Space3 | z ≠ 0} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_pi.2 (fun i => ?_)
  refine continuousAt_pi.2 (fun j => ?_)
  change ContinuousAt
    (fun w : Space3 =>
      fderiv ℝ
        (fun w' => fderiv ℝ (green k) w' (EuclideanSpace.single j 1))
        w (EuclideanSpace.single i 1)) z
  have hD : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (green k)) z :=
    (green_contDiffAt k hz).fderiv_right (by simp)
  have hDj : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Space3 =>
        fderiv ℝ (green k) w (EuclideanSpace.single j 1)) z :=
    hD.clm_apply contDiffAt_const
  exact (hDj.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem dyadicKernel_continuousOn (k : ℝ) :
    ContinuousOn (dyadicKernel k) {z : Space3 | z ≠ 0} := by
  have hm : ContinuousOn (dyadic k) {z : Space3 | z ≠ 0} := by
    have hc : ContinuousOn
        (fun _ : Space3 => ((k : ℂ) ^ 2)⁻¹)
        {z : Space3 | z ≠ 0} :=
      continuousOn_const
    unfold dyadic
    exact ((green_continuousOn k).smul continuousOn_const).add
      (hc.smul (green_hessian_continuousOn k))
  exact matrix_toEuclideanCLM_continuous.comp_continuousOn hm

/-- Compact shells turn continuity away from zero into uniform bounds. -/
theorem continuousOn_shell_bound
    {F : Type*} [NormedAddCommGroup F]
    (κ : Space3 → F)
    (hκ : ContinuousOn κ {z : Space3 | z ≠ 0})
    (ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖κ z‖ ≤ C := by
  let S : Set Space3 := {z | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hclosed : IsClosed S := by
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hcompact : IsCompact S := by
    refine (isCompact_closedBall (0 : Space3) R).of_isClosed_subset hclosed ?_
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hsub : S ⊆ {z : Space3 | z ≠ 0} := by
    intro z hz hzero
    have hlower := hz.1
    rw [hzero, norm_zero] at hlower
    exact (not_le_of_gt hρ) hlower
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image (hκ.mono hsub).norm
  refine ⟨C, ?_⟩
  intro z hz hR
  exact hC ⟨z, ⟨hz, hR⟩, rfl⟩

theorem dyadicKernel_shell_bound
    (k : ℝ) (ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R →
      ‖dyadicKernel k z‖ ≤ C :=
  continuousOn_shell_bound (dyadicKernel k)
    (dyadicKernel_continuousOn k) ρ R hρ

theorem dyadicKernel_apply (k : ℝ) (z : Space3) (v : Vec3) :
    dyadicKernel k z v =
      WithLp.toLp 2 ((dyadic k z).mulVec v) := by
  exact Matrix.toEuclideanCLM_toLp (dyadic k z) (WithLp.ofLp v)

theorem finiteMeasure_restrict_of_subset_closedBall
    {A : Set Space3} {x₀ : Space3} {R : ℝ}
    (hA : A ⊆ Metric.closedBall x₀ R) :
    IsFiniteMeasure (volume.restrict A) := by
  constructor
  have hfinite : volume A < ⊤ :=
    (measure_mono hA).trans_lt (isCompact_closedBall x₀ R).measure_lt_top
  simpa only [Measure.restrict_apply_univ] using hfinite

theorem finiteMeasure_restrict_of_bounded
    {A : Set Space3} (hA : Bornology.IsBounded A) :
    IsFiniteMeasure (volume.restrict A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : Space3)
  exact finiteMeasure_restrict_of_subset_closedBall hR

/-- Shell bounds give one uniform nonnegative bound on all differences
between two apart bounded sets. -/
theorem kernel_bound_on_apart
    {F : Type*} [NormedAddCommGroup F]
    (κ : Space3 → F)
    (hκb : ∀ ρ R : ℝ, 0 < ρ →
      ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖κ z‖ ≤ C)
    (P Q : Set Space3) (hPQ : Apart P Q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Q, ∀ y ∈ P, ‖κ (x - y)‖ ≤ C := by
  obtain ⟨ρ, hρ, hsep⟩ := hPQ.dist_pos
  obtain ⟨RP, hRP⟩ := hPQ.bounded_left.subset_closedBall (0 : Space3)
  obtain ⟨RQ, hRQ⟩ := hPQ.bounded_right.subset_closedBall (0 : Space3)
  obtain ⟨C, hC⟩ := hκb ρ (RP + RQ) hρ
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx y hy
  have hlower : ρ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hsep y hy x hx
  have hxnorm : ‖x‖ ≤ RQ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRQ hx
  have hynorm : ‖y‖ ≤ RP := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRP hy
  have hupper : ‖x - y‖ ≤ RP + RQ := by
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ RP + RQ := by linarith
  exact (hC (x - y) hlower hupper).trans (le_max_left _ _)

/-- Integration in the source variable preserves strong measurability. -/
theorem scalar_kernel_integral_stronglyMeasurable
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    {μ : Measure Space3} [SFinite μ]
    (f : Space3 → ℂ) (hfm : StronglyMeasurable f) :
    StronglyMeasurable
      (fun x : Space3 => ∫ y, κ (x - y) * f y ∂μ) := by
  have hm : StronglyMeasurable
      (fun p : Space3 × Space3 => κ (p.1 - p.2) * f p.2) :=
    (hκm.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hfm.comp_measurable measurable_snd)
  exact hm.integral_prod_right'

/-- The bounded kernel times an integrable source is integrable for almost
every receiver. -/
theorem scalar_kernel_integrable_ae
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    {μ ν : Measure Space3}
    (C : ℝ)
    (hbound : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C)
    (f : Space3 → ℂ) (hfm : StronglyMeasurable f)
    (hfi : Integrable f μ) :
    ∀ᵐ x ∂ν, Integrable (fun y => κ (x - y) * f y) μ := by
  filter_upwards [hbound] with x hx
  have hm : StronglyMeasurable (fun y : Space3 => κ (x - y) * f y) :=
    (hκm.comp_measurable (measurable_const.sub measurable_id)).mul hfm
  refine (hfi.norm.const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hx] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- A bounded kernel sends an integrable source to an `L²` function when the
receiver measure is finite. This assertion does not yet estimate its `L²` norm. -/
theorem scalar_kernel_integral_memLp
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    {μ ν : Measure Space3} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ)
    (hbound : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C)
    (f : Space3 → ℂ) (hfm : StronglyMeasurable f)
    (hfi : Integrable f μ) :
    MemLp (fun x : Space3 => ∫ y, κ (x - y) * f y ∂μ) 2 ν := by
  have hm : StronglyMeasurable
      (fun x : Space3 => ∫ y, κ (x - y) * f y ∂μ) :=
    scalar_kernel_integral_stronglyMeasurable κ hκm f hfm
  have hki : ∀ᵐ x ∂ν, Integrable (fun y => κ (x - y) * f y) μ :=
    scalar_kernel_integrable_ae κ hκm C hbound f hfm hfi
  refine MemLp.of_bound hm.aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂μ) ?_
  filter_upwards [hbound, hki] with x hx hix
  have hdom : ∀ᵐ y ∂μ, ‖κ (x - y) * f y‖ ≤ C * ‖f y‖ := by
    filter_upwards [hx] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc
    ‖∫ y, κ (x - y) * f y ∂μ‖ ≤
        ∫ y, ‖κ (x - y) * f y‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ :=
      integral_mono_ae hix.norm (hfi.norm.const_mul C) hdom
    _ = C * ∫ y, ‖f y‖ ∂μ := integral_const_mul C _

/-- The remaining source-variable estimate is independent of the kernel:
Cauchy--Schwarz against the constant function `1`. -/
theorem scalar_source_integral_norm_bound
    {μ : Measure Space3} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) :
    (∫ y, ‖f y‖ ∂μ) ≤
      Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
  have hfi : Integrable (fun y : Space3 => f y) μ :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hcomp :
      eLpNorm (fun y : Space3 => f y) 1 μ ≤
        eLpNorm (fun y : Space3 => f y) 2 μ *
          (μ Set.univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.aestronglyMeasurable f) using 1 <;> norm_num
  have hfne : eLpNorm (fun y : Space3 => f y) 2 μ ≠ ⊤ :=
    Lp.eLpNorm_ne_top f
  have hμne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hfinite :
      eLpNorm (fun y : Space3 => f y) 2 μ *
        (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfinite hcomp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  calc
    (∫ y, ‖f y‖ ∂μ) = ‖hfi.toL1 (fun y => f y)‖ :=
      (L1.norm_of_fun_eq_integral_norm hfi).symm
    _ = (eLpNorm (fun y : Space3 => f y) 1 μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae hfi.coeFn_toL1)
    _ ≤ (eLpNorm (fun y : Space3 => f y) 2 μ).toReal *
        (μ Set.univ).toReal ^ (1 / 2 : ℝ) := hreal
    _ = Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
      change ‖f‖ * (μ Set.univ).toReal ^ (1 / 2 : ℝ) =
        Real.sqrt ((μ Set.univ).toReal) * ‖f‖
      rw [Real.sqrt_eq_rpow, mul_comm]

/-- The operator norm estimate follows from the source-variable
Cauchy--Schwarz estimate and the receiver-variable constant bound. -/
theorem scalar_kernel_integral_norm_bound
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    {μ ν : Measure Space3} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν)
    (hg : g =ᵐ[ν] fun x => ∫ y, κ (x - y) * f y ∂μ) :
    ‖g‖ ≤
      (C * Real.sqrt ((μ Set.univ).toReal) *
        Real.sqrt ((ν Set.univ).toReal)) * ‖f‖ := by
  have hfi : Integrable (fun y : Space3 => f y) μ :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hki : ∀ᵐ x ∂ν, Integrable (fun y => κ (x - y) * f y) μ :=
    scalar_kernel_integrable_ae κ hκm C hbound
      (fun y => f y) (Lp.stronglyMeasurable f) hfi
  have hsource := scalar_source_integral_norm_bound f
  let B : ℝ := C * (Real.sqrt ((μ Set.univ).toReal) * ‖f‖)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hgb : ∀ᵐ x ∂ν, ‖g x‖ ≤ B := by
    filter_upwards [hg, hbound, hki] with x hgx hbx hix
    have hdom : ∀ᵐ y ∂μ, ‖κ (x - y) * f y‖ ≤ C * ‖f y‖ := by
      filter_upwards [hbx] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    rw [hgx]
    calc
      ‖∫ y, κ (x - y) * f y ∂μ‖ ≤
          ∫ y, ‖κ (x - y) * f y‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * ‖f y‖ ∂μ :=
        integral_mono_ae hix.norm (hfi.norm.const_mul C) hdom
      _ = C * ∫ y, ‖f y‖ ∂μ := integral_const_mul C _
      _ ≤ C * (Real.sqrt ((μ Set.univ).toReal) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hsource hC
      _ = B := rfl
  have hmass : (measureUnivNNReal ν : ℝ) = (ν Set.univ).toReal := by
    simpa only [ENNReal.coe_toReal] using
      congrArg ENNReal.toReal (coe_measureUnivNNReal ν)
  have hout : ‖g‖ ≤ B * Real.sqrt ((ν Set.univ).toReal) := by
    simpa [Real.sqrt_eq_rpow, one_div, hmass, mul_comm] using
      (Lp.norm_le_of_ae_bound (f := g) hB hgb)
  calc
    ‖g‖ ≤ B * Real.sqrt ((ν Set.univ).toReal) := hout
    _ = (C * Real.sqrt ((μ Set.univ).toReal) *
        Real.sqrt ((ν Set.univ).toReal)) * ‖f‖ := by
      dsimp [B]
      ring

/-- The finite-measure analytic construction, with the geometric estimates
already supplied as an almost-everywhere uniform bound. -/
theorem exists_scalar_integralOperator_of_ae_bound
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    {μ ν : Measure Space3} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
      HasScalarKernel (μ := μ) (ν := ν) κ T := by
  classical
  have hfm (f : Lp ℂ 2 μ) :
      StronglyMeasurable (fun y : Space3 => f y) :=
    Lp.stronglyMeasurable f
  have hfi (f : Lp ℂ 2 μ) :
      Integrable (fun y : Space3 => f y) μ := by
    exact memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hki (f : Lp ℂ 2 μ) :
      ∀ᵐ x ∂ν, Integrable (fun y => κ (x - y) * f y) μ :=
    scalar_kernel_integrable_ae κ hκm C hbound
      (fun y => f y) (hfm f) (hfi f)
  have hmem (f : Lp ℂ 2 μ) :
      MemLp (fun x : Space3 => ∫ y, κ (x - y) * f y ∂μ) 2 ν :=
    scalar_kernel_integral_memLp κ hκm C hbound
      (fun y => f y) (hfm f) (hfi f)
  let F : Lp ℂ 2 μ → Lp ℂ 2 ν :=
    fun f => (hmem f).toLp (fun x => ∫ y, κ (x - y) * f y ∂μ)
  have hF (f : Lp ℂ 2 μ) :
      F f =ᵐ[ν] fun x => ∫ y, κ (x - y) * f y ∂μ :=
    (hmem f).coeFn_toLp
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g,
          Lp.coeFn_add (F f) (F g), hki f, hki g] with
          x hsum hfout hgout hadd hif hig
        calc
          (F (f + g)) x =
              ∫ y, κ (x - y) * (f + g) y ∂μ := hsum
          _ = ∫ y, (κ (x - y) * f y + κ (x - y) * g y) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with y hy
            rw [hy]
            exact mul_add _ _ _
          _ = (∫ y, κ (x - y) * f y ∂μ) +
              ∫ y, κ (x - y) * g y ∂μ :=
            integral_add hif hig
          _ = (F f) x + (F g) x := by rw [hfout, hgout]
          _ = (F f + F g) x := hadd.symm
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f,
          Lp.coeFn_smul c (F f)] with x hsmulout hfout hsmul
        calc
          (F (c • f)) x =
              ∫ y, κ (x - y) * (c • f) y ∂μ := hsmulout
          _ = ∫ y, c * (κ (x - y) * f y) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with y hy
            rw [hy]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          _ = c * ∫ y, κ (x - y) * f y ∂μ :=
            integral_const_mul c _
          _ = c * (F f) x := by rw [hfout]
          _ = (c • F f) x := by
            simpa only [Pi.smul_apply, smul_eq_mul] using hsmul.symm }
  let B : ℝ :=
    C * Real.sqrt ((μ Set.univ).toReal) *
      Real.sqrt ((ν Set.univ).toReal)
  have hLbound (f : Lp ℂ 2 μ) : ‖L f‖ ≤ B * ‖f‖ :=
    scalar_kernel_integral_norm_bound κ hκm C hC hbound f (F f) (hF f)
  refine ⟨L.mkContinuous B hLbound, ?_⟩
  intro f
  exact hF f

/-- A bounded measurable scalar kernel on every shell defines a bounded
integral operator between apart bounded sets. -/
theorem exists_scalar_integralOperator
    (κ : Space3 → ℂ) (hκm : StronglyMeasurable κ)
    (hκb : ∀ ρ R : ℝ, 0 < ρ →
      ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖κ z‖ ≤ C)
    (P Q : Set Space3) (hPQ : Apart P Q) :
    ∃ T : Lp ℂ 2 (volume.restrict P) →L[ℂ] Lp ℂ 2 (volume.restrict Q),
      HasScalarKernel (μ := volume.restrict P) (ν := volume.restrict Q) κ T := by
  letI : IsFiniteMeasure (volume.restrict P) :=
    finiteMeasure_restrict_of_bounded hPQ.bounded_left
  letI : IsFiniteMeasure (volume.restrict Q) :=
    finiteMeasure_restrict_of_bounded hPQ.bounded_right
  obtain ⟨C, hC, hbound⟩ := kernel_bound_on_apart κ hκb P Q hPQ
  refine exists_scalar_integralOperator_of_ae_bound κ hκm
    (μ := volume.restrict P) (ν := volume.restrict Q) C hC ?_
  filter_upwards [ae_restrict_mem hPQ.measurable_right] with x hx
  filter_upwards [ae_restrict_mem hPQ.measurable_left] with y hy
  exact hbound x hx y hy

theorem scalarOp_hasScalarKernel
    {κ : Space3 → ℂ} {μ ν : Measure Space3}
    (h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
      HasScalarKernel (μ := μ) (ν := ν) κ T) :
    HasScalarKernel (μ := μ) (ν := ν) κ (scalarOp κ μ ν) := by
  classical
  unfold scalarOp
  rw [dif_pos h]
  exact h.choose_spec

theorem hasScalarKernel_smul
    {μ ν : Measure Space3} {κ : Space3 → ℂ}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν}
    (c : ℂ) (hT : HasScalarKernel (μ := μ) (ν := ν) κ T) :
    HasScalarKernel (μ := μ) (ν := ν) (fun z => c * κ z) (c • T) := by
  intro f
  filter_upwards [Lp.coeFn_smul c (T f), hT f] with x hx hTx
  calc
    ((c • T) f) x = c * (T f) x := by
      simpa only [ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] using hx
    _ = c * ∫ y, κ (x - y) * f y ∂μ := by rw [hTx]
    _ = ∫ y, (c * κ (x - y)) * f y ∂μ := by
      rw [← integral_const_mul]
      simp only [mul_assoc]

/-- The source estimate also holds for vector-valued sources. -/
theorem vector_source_integral_norm_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : Measure Space3} [IsFiniteMeasure μ]
    (f : Lp E 2 μ) :
    (∫ y, ‖f y‖ ∂μ) ≤
      Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
  have hfi : Integrable (fun y : Space3 => f y) μ :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hcomp :
      eLpNorm (fun y : Space3 => f y) 1 μ ≤
        eLpNorm (fun y : Space3 => f y) 2 μ *
          (μ Set.univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.aestronglyMeasurable f) using 1 <;> norm_num
  have hfne : eLpNorm (fun y : Space3 => f y) 2 μ ≠ ⊤ :=
    Lp.eLpNorm_ne_top f
  have hμne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hfinite :
      eLpNorm (fun y : Space3 => f y) 2 μ *
        (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfinite hcomp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  calc
    (∫ y, ‖f y‖ ∂μ) = ‖hfi.toL1 (fun y => f y)‖ :=
      (L1.norm_of_fun_eq_integral_norm hfi).symm
    _ = (eLpNorm (fun y : Space3 => f y) 1 μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae hfi.coeFn_toL1)
    _ ≤ (eLpNorm (fun y : Space3 => f y) 2 μ).toReal *
        (μ Set.univ).toReal ^ (1 / 2 : ℝ) := hreal
    _ = Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
      change ‖f‖ * (μ Set.univ).toReal ^ (1 / 2 : ℝ) =
        Real.sqrt ((μ Set.univ).toReal) * ‖f‖
      rw [Real.sqrt_eq_rpow, mul_comm]

/-- A bounded strongly measurable operator-valued kernel defines a bounded
integral operator between finite-measure `L²` spaces. -/
theorem exists_clm_integralOperator_of_ae_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (κ : Space3 → E →L[ℂ] E) (hκm : StronglyMeasurable κ)
    {μ ν : Measure Space3} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C) :
    ∃ T : Lp E 2 μ →L[ℂ] Lp E 2 ν,
      ∀ f : Lp E 2 μ,
        T f =ᵐ[ν] fun x => ∫ y, κ (x - y) (f y) ∂μ := by
  classical
  have hEval : Continuous
      (fun p : (E →L[ℂ] E) × E => p.1 p.2) := by
    fun_prop
  have hfi (f : Lp E 2 μ) :
      Integrable (fun y : Space3 => f y) μ :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hki (f : Lp E 2 μ) :
      ∀ᵐ x ∂ν, Integrable (fun y => κ (x - y) (f y)) μ := by
    filter_upwards [hbound] with x hx
    have hkm : StronglyMeasurable (fun y : Space3 => κ (x - y)) :=
      hκm.comp_measurable (measurable_const.sub measurable_id)
    have hm : StronglyMeasurable
        (fun y : Space3 => κ (x - y) (f y)) :=
      hEval.comp_stronglyMeasurable
        (hkm.prodMk (Lp.stronglyMeasurable f))
    refine ((hfi f).norm.const_mul C).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hx] with y hy
    exact ((κ (x - y)).le_opNorm (f y)).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have him (f : Lp E 2 μ) :
      StronglyMeasurable
        (fun x : Space3 => ∫ y, κ (x - y) (f y) ∂μ) := by
    have hkm : StronglyMeasurable
        (fun p : Space3 × Space3 => κ (p.1 - p.2)) :=
      hκm.comp_measurable (measurable_fst.sub measurable_snd)
    have hm : StronglyMeasurable
        (fun p : Space3 × Space3 => κ (p.1 - p.2) (f p.2)) :=
      hEval.comp_stronglyMeasurable
        (hkm.prodMk
          ((Lp.stronglyMeasurable f).comp_measurable measurable_snd))
    exact hm.integral_prod_right'
  have hib (f : Lp E 2 μ) :
      ∀ᵐ x ∂ν, ‖∫ y, κ (x - y) (f y) ∂μ‖ ≤
        C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
    filter_upwards [hbound, hki f] with x hx hix
    have hdom : ∀ᵐ y ∂μ, ‖κ (x - y) (f y)‖ ≤ C * ‖f y‖ := by
      filter_upwards [hx] with y hy
      exact ((κ (x - y)).le_opNorm (f y)).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    calc
      ‖∫ y, κ (x - y) (f y) ∂μ‖ ≤
          ∫ y, ‖κ (x - y) (f y)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * ‖f y‖ ∂μ :=
        integral_mono_ae hix.norm ((hfi f).norm.const_mul C) hdom
      _ = C * ∫ y, ‖f y‖ ∂μ := integral_const_mul C _
      _ ≤ C * (Real.sqrt ((μ Set.univ).toReal) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (vector_source_integral_norm_bound f) hC
      _ = C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by ring
  have hmem (f : Lp E 2 μ) :
      MemLp (fun x : Space3 => ∫ y, κ (x - y) (f y) ∂μ) 2 ν :=
    MemLp.of_bound (him f).aestronglyMeasurable
      (C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖) (hib f)
  let F : Lp E 2 μ → Lp E 2 ν :=
    fun f => (hmem f).toLp (fun x => ∫ y, κ (x - y) (f y) ∂μ)
  have hF (f : Lp E 2 μ) :
      F f =ᵐ[ν] fun x => ∫ y, κ (x - y) (f y) ∂μ :=
    (hmem f).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℂ] Lp E 2 ν :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g,
          Lp.coeFn_add (F f) (F g), hki f, hki g] with
          x hsum hfout hgout hadd hif hig
        calc
          (F (f + g)) x =
              ∫ y, κ (x - y) ((f + g) y) ∂μ := hsum
          _ = ∫ y, (κ (x - y) (f y) + κ (x - y) (g y)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with y hy
            rw [hy]
            exact map_add _ _ _
          _ = (∫ y, κ (x - y) (f y) ∂μ) +
              ∫ y, κ (x - y) (g y) ∂μ :=
            integral_add hif hig
          _ = (F f) x + (F g) x := by rw [hfout, hgout]
          _ = (F f + F g) x := hadd.symm
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f,
          Lp.coeFn_smul c (F f)] with x hsmulout hfout hsmul
        calc
          (F (c • f)) x =
              ∫ y, κ (x - y) ((c • f) y) ∂μ := hsmulout
          _ = ∫ y, c • κ (x - y) (f y) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with y hy
            rw [hy]
            simp only [Pi.smul_apply, map_smul]
          _ = c • ∫ y, κ (x - y) (f y) ∂μ :=
            integral_smul c _
          _ = c • (F f) x := by rw [hfout]
          _ = (c • F f) x := by
            simpa only [Pi.smul_apply] using hsmul.symm }
  let B : ℝ :=
    C * Real.sqrt ((μ Set.univ).toReal) *
      Real.sqrt ((ν Set.univ).toReal)
  have hmass : (measureUnivNNReal ν : ℝ) = (ν Set.univ).toReal := by
    simpa only [ENNReal.coe_toReal] using
      congrArg ENNReal.toReal (coe_measureUnivNNReal ν)
  have hLbound (f : Lp E 2 μ) : ‖L f‖ ≤ B * ‖f‖ := by
    have hgb : ∀ᵐ x ∂ν, ‖F f x‖ ≤
        C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖ := by
      filter_upwards [hF f, hib f] with x hx hbx
      rw [hx]
      exact hbx
    have hout : ‖F f‖ ≤
        (C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖) *
          Real.sqrt ((ν Set.univ).toReal) := by
      simpa [Real.sqrt_eq_rpow, one_div, hmass, mul_comm] using
        (Lp.norm_le_of_ae_bound (f := F f)
          (by positivity :
            0 ≤ C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖) hgb)
    calc
      ‖L f‖ = ‖F f‖ := rfl
      _ ≤ (C * Real.sqrt ((μ Set.univ).toReal) * ‖f‖) *
          Real.sqrt ((ν Set.univ).toReal) := hout
      _ = B * ‖f‖ := by dsimp [B]; ring
  refine ⟨L.mkContinuous B hLbound, ?_⟩
  intro f
  exact hF f

theorem exists_clm_integralOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (κ : Space3 → E →L[ℂ] E) (hκm : StronglyMeasurable κ)
    (hκb : ∀ ρ R : ℝ, 0 < ρ →
      ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖κ z‖ ≤ C)
    (P Q : Set Space3) (hPQ : Apart P Q) :
    ∃ T : Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q),
      ∀ f : Lp E 2 (volume.restrict P),
        T f =ᵐ[volume.restrict Q]
          fun x => ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := by
  letI : IsFiniteMeasure (volume.restrict P) :=
    finiteMeasure_restrict_of_bounded hPQ.bounded_left
  letI : IsFiniteMeasure (volume.restrict Q) :=
    finiteMeasure_restrict_of_bounded hPQ.bounded_right
  obtain ⟨C, hC, hbound⟩ := kernel_bound_on_apart κ hκb P Q hPQ
  refine exists_clm_integralOperator_of_ae_bound κ hκm
    (μ := volume.restrict P) (ν := volume.restrict Q) C hC ?_
  filter_upwards [ae_restrict_mem hPQ.measurable_right] with x hx
  filter_upwards [ae_restrict_mem hPQ.measurable_left] with y hy
  exact hbound x hx y hy

theorem matrixOp_hasMatrixKernel
    {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {μ ν : Measure Space3}
    (h : ∃ T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      HasMatrixKernel (μ := μ) (ν := ν) κ T) :
    HasMatrixKernel (μ := μ) (ν := ν) κ (matrixOp κ μ ν) := by
  classical
  unfold matrixOp
  rw [dif_pos h]
  exact h.choose_spec

end KernelBasics

end MaxwellCapacity
