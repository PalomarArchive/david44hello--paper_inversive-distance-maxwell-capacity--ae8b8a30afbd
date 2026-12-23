/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumRules
public import MaxwellCapacity.Waves.Transport

/-! Integral operators with bounded kernels: existence, uniqueness, scaling and rigid motions. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

open KernelBasics Transport

private theorem norm_le_sum_three (w : Vec3) : ‖w‖ ≤ ‖w 0‖ + ‖w 1‖ + ‖w 2‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 := norm_nonneg (w 0)
  have h1 := norm_nonneg (w 1)
  have h2 := norm_nonneg (w 2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]

private theorem norm_toEuclideanCLM_le (A : Matrix (Fin 3) (Fin 3) ℂ) (C : ℝ) (hC : ∀ i j, ‖A i j‖ ≤ C) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A : Vec3 →L[ℂ] Vec3)‖ ≤ 9 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v) i‖ ≤ 3 * C * ‖v‖ := by
    intro i
    have h2 : (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) i = ∑ j, A i j * v j := rfl
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖A i j * v j‖ ≤ ∑ _j : Fin 3, C * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hC i j) (PiLp.norm_apply_le v j) (norm_nonneg _) hC0
      _ = 3 * C * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h3 := norm_le_sum_three (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)
  have h4 := h1 0
  have h5 := h1 1
  have h6 := h1 2
  linarith

section
variable {μ ν : Measure Space3} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem hasScalarKernel_scalarOp (κ : Space3 → ℂ) (hκ : Measurable κ) (C : ℝ)
    (hC : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C) : HasScalarKernel κ (scalarOp κ μ ν) := by
  refine scalarOp_hasScalarKernel
    (exists_scalar_integralOperator_of_ae_bound κ hκ.stronglyMeasurable (max C 0) (le_max_right _ _) ?_)
  filter_upwards [hC] with x hx
  filter_upwards [hx] with y hy
  exact hy.trans (le_max_left _ _)

theorem hasMatrixKernel_matrixOp (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j) (C : ℝ)
    (hC : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ∀ i j, ‖κ (x - y) i j‖ ≤ C) : HasMatrixKernel κ (matrixOp κ μ ν) := by
  refine matrixOp_hasMatrixKernel ?_
  have hm : StronglyMeasurable fun z => (Matrix.toEuclideanCLM (𝕜 := ℂ) (κ z) : Vec3 →L[ℂ] Vec3) := by
    have h1 : Measurable κ := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hκ i j
    exact (matrix_toEuclideanCLM_continuous.measurable.comp h1).stronglyMeasurable
  obtain ⟨T, hT⟩ := exists_clm_integralOperator_of_ae_bound (fun z => (Matrix.toEuclideanCLM (𝕜 := ℂ) (κ z) : Vec3 →L[ℂ] Vec3)) hm
    (μ := μ) (ν := ν) (max (9 * C) 0) (le_max_right _ _) (by
      filter_upwards [hC] with x hx
      filter_upwards [hx] with y hy
      exact (norm_toEuclideanCLM_le _ C hy).trans (le_max_left _ _))
  exact ⟨T, fun f => (hT f).trans (Filter.Eventually.of_forall fun x => rfl)⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem HasScalarKernel.unique {κ : Space3 → ℂ} {T T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} (h : HasScalarKernel κ T)
    (h' : HasScalarKernel κ T') : T = T' :=
  ContinuousLinearMap.ext fun f => Lp.ext ((h f).trans (h' f).symm)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem HasMatrixKernel.unique {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {T T' : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν}
    (h : HasMatrixKernel κ T) (h' : HasMatrixKernel κ T') : T = T' :=
  ContinuousLinearMap.ext fun f => Lp.ext ((h f).trans (h' f).symm)
end

theorem measurable_outgoing (k : ℝ) : Measurable (outgoing k) := by
  unfold outgoing
  fun_prop

theorem measurable_dyadic (k : ℝ) (i j : Fin 3) : Measurable fun z => dyadic k z i j :=
  measurable_pi_iff.1 (measurable_pi_iff.1 (dyadic_measurable k) i) j

/-- Away from the origin both kernels are bounded. -/
theorem exists_bound_outgoing (k ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖outgoing k z‖ ≤ C := by
  refine ⟨1 / ρ, fun z hz _ => ?_⟩
  have he : ‖cexp (I * (k : ℂ) * (‖z‖ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [outgoing, norm_div, he, Complex.norm_real, norm_norm]
  exact one_div_le_one_div_of_le hρ hz

theorem exists_bound_dyadic (k ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ i j, ‖dyadic k z i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := dyadicKernel_shell_bound k ρ R hρ
  refine ⟨C, fun z h1 h2 i j => le_trans ?_ (hC z h1 h2)⟩
  have h3 : dyadicKernel k z (EuclideanSpace.single j 1) i = dyadic k z i j := by
    rw [dyadicKernel_apply]
    change (dyadic k z).mulVec (Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← h3]
  refine (PiLp.norm_apply_le _ i).trans (((dyadicKernel k z).le_opNorm _).trans_eq ?_)
  rw [PiLp.norm_single, norm_one, mul_one]

/-! ### Scaling of the measures -/

private theorem memLp_scale {μ : Measure Space3} (α : ℝ) (f : Lp ℂ 2 μ) :
    MemLp (fun x => (((√α)⁻¹ : ℝ) : ℂ) * f x) 2 (ENNReal.ofReal α • μ) :=
  ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).const_mul _

private theorem ae_scale {μ : Measure Space3} {α : ℝ} (hα : 0 < α) {p : Space3 → Prop} :
    (∀ᵐ x ∂(ENNReal.ofReal α • μ), p x) ↔ ∀ᵐ x ∂μ, p x :=
  Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hα).ne'

private noncomputable def scaleLin (μ : Measure Space3) (α : ℝ) (hα : 0 < α) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (ENNReal.ofReal α • μ) where
  toFun f := (memLp_scale α f).toLp
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_scale α (f + g)), MemLp.coeFn_toLp (memLp_scale α f), MemLp.coeFn_toLp (memLp_scale α g),
      Lp.coeFn_add ((memLp_scale α f).toLp) ((memLp_scale α g).toLp), (ae_scale hα).2 (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
  map_smul' z f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_scale α (z • f)), MemLp.coeFn_toLp (memLp_scale α f),
      Lp.coeFn_smul z ((memLp_scale α f).toLp), (ae_scale hα).2 (Lp.coeFn_smul z f)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private theorem scaleLin_coe (μ : Measure Space3) (α : ℝ) (hα : 0 < α) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, scaleLin μ α hα f x = (((√α)⁻¹ : ℝ) : ℂ) * f x :=
  (ae_scale hα).1 (MemLp.coeFn_toLp (memLp_scale α f))

private theorem scaleLin_inner (μ : Measure Space3) (α : ℝ) (hα : 0 < α) (f g : Lp ℂ 2 μ) :
    ⟪scaleLin μ α hα f, scaleLin μ α hα g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, integral_smul_measure, ENNReal.toReal_ofReal hα.le, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [scaleLin_coe μ α hα f, scaleLin_coe μ α hα g] with x h1 h2
  have h3 : ((α : ℝ) : ℂ) * ((((√α)⁻¹ : ℝ) : ℂ) * (((√α)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hα.le, mul_inv_cancel₀ hα.ne', Complex.ofReal_one]
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
  linear_combination ((starRingEnd ℂ) (f x) * g x) * h3

private noncomputable def scaleLp (μ : Measure Space3) (α : ℝ) (hα : 0 < α) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal α • μ) :=
  LinearIsometryEquiv.ofSurjective ((scaleLin μ α hα).isometryOfInner (scaleLin_inner μ α hα)) (by
    intro g
    have h1 : MemLp (fun x => ((√α : ℝ) : ℂ) * g x) 2 μ := by
      have h2 := (Lp.memLp g).smul_measure (c := (ENNReal.ofReal α)⁻¹) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hα).ne')
      rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top, one_smul] at h2
      exact h2.const_mul _
    refine ⟨h1.toLp, ?_⟩
    change scaleLin μ α hα h1.toLp = g
    refine Lp.ext ((ae_scale hα).2 ?_)
    filter_upwards [scaleLin_coe μ α hα h1.toLp, MemLp.coeFn_toLp h1] with x h3 h4
    rw [h3, h4, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul])

private theorem scaleLp_coe (μ : Measure Space3) (α : ℝ) (hα : 0 < α) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, scaleLp μ α hα f x = (((√α)⁻¹ : ℝ) : ℂ) * f x := scaleLin_coe μ α hα f

/-- Other multiples of the measures and a constant factor in the kernel. -/
theorem snum_scalarOp_smul (κ : Space3 → ℂ) (hκ : Measurable κ) (μ ν : Measure Space3) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (C : ℝ) (hC : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖κ (x - y)‖ ≤ C) (z : ℂ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    snum (scalarOp (fun x => z * κ x) (ENNReal.ofReal α • μ) (ENNReal.ofReal β • ν)) n =
      ‖z‖ * √(α * β) * snum (scalarOp κ μ ν) n := by
  haveI : IsFiniteMeasure (ENNReal.ofReal α • μ) := Measure.smul_finite μ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal β • ν) := Measure.smul_finite ν ENNReal.ofReal_ne_top
  have hC' : ∀ᵐ x ∂(ENNReal.ofReal β • ν), ∀ᵐ y ∂(ENNReal.ofReal α • μ), ‖z * κ (x - y)‖ ≤ ‖z‖ * C := by
    rw [ae_scale hβ]
    filter_upwards [hC] with x hx
    rw [ae_scale hα]
    filter_upwards [hx] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have h1 := hasScalarKernel_scalarOp (fun x => z * κ x) (measurable_const.mul hκ) (‖z‖ * C) hC'
  have h2 := hasScalarKernel_scalarOp κ hκ C hC
  have hab : √α * √β = √(α * β) := (Real.sqrt_mul hα.le β).symm
  have key : ∀ f, scalarOp (fun x => z * κ x) (ENNReal.ofReal α • μ) (ENNReal.ofReal β • ν) (scaleLp μ α hα f) =
      scaleLp ν β hβ (((z * (√(α * β) : ℝ)) • scalarOp κ μ ν) f) := by
    intro f
    refine Lp.ext ((ae_scale hβ).2 ?_)
    filter_upwards [(ae_scale hβ).1 (h1 (scaleLp μ α hα f)), scaleLp_coe ν β hβ (((z * (√(α * β) : ℝ)) • scalarOp κ μ ν) f),
      Lp.coeFn_smul (z * (√(α * β) : ℝ)) (scalarOp κ μ ν f), h2 f] with x h3 h4 h5 h6
    rw [h3, h4, ContinuousLinearMap.smul_apply, h5, Pi.smul_apply, h6, integral_smul_measure, ENNReal.toReal_ofReal hα.le]
    have h7 : ∫ y, z * κ (x - y) * scaleLp μ α hα f y ∂μ = (z * (((√α)⁻¹ : ℝ) : ℂ)) * ∫ y, κ (x - y) * f y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [scaleLp_coe μ α hα f] with y hy
      rw [hy]
      ring
    rw [h7, Complex.real_smul, smul_eq_mul, ← hab]
    have h8 : ((α : ℝ) : ℂ) * (((√α)⁻¹ : ℝ) : ℂ) = ((√α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← div_eq_mul_inv, Real.div_sqrt]
    have h9 : (((√β)⁻¹ : ℝ) : ℂ) * ((√β : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    rw [Complex.ofReal_mul]
    linear_combination (z * ∫ y, κ (x - y) * f y ∂μ) * h8 - (z * ((√α : ℝ) : ℂ) * ∫ y, κ (x - y) * f y ∂μ) * h9
  rw [snum_conj (scaleLp μ α hα) (scaleLp ν β hβ) _ _ key n, snum_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-! ### Rigid motions -/

/-- The area measure under a rigid motion, and an isometry that moves two points to the third axis. -/
theorem sphereArea_map_isometry (e : Space3 ≃ᵢ Space3) (c : Space3) (r : ℝ) :
    (sphereArea c r).map e = sphereArea (e c) r := sphereArea_map e c r

theorem exists_isometry_to_axis (ca cb : Space3) :
    ∃ e : Space3 ≃ᵢ Space3, e ca = 0 ∧ e cb = dist ca cb • EuclideanSpace.single 2 1 := by
  obtain ⟨w, hw⟩ : ∃ w : Space3, w = dist ca cb • EuclideanSpace.single 2 1 := ⟨_, rfl⟩
  have hnorm : ‖cb - ca‖ = ‖w‖ := by
    rw [hw, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  refine ⟨(IsometryEquiv.subRight ca).trans (Submodule.reflection (ℝ ∙ (cb - ca - w))ᗮ).toIsometryEquiv, ?_, ?_⟩
  · change Submodule.reflection (ℝ ∙ (cb - ca - w))ᗮ (ca - ca) = 0
    rw [sub_self, map_zero]
  · change Submodule.reflection (ℝ ∙ (cb - ca - w))ᗮ (cb - ca) = _
    rw [Submodule.reflection_sub hnorm, hw]

end MaxwellCapacity
