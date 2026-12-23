/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.GravityDefs

/-! The Möbius map of the unit ball: involution, conformal factor, change of variables in the ball and on the sphere. -/

@[expose] public section

open MeasureTheory

namespace MaxwellCapacity

section
variable {s : ℝ}

open scoped InnerProductSpace ENNReal

private lemma norm_axis3 : ‖axis3‖ = 1 := by simp [axis3]

private lemma inner_axis3_self : ⟪axis3, axis3⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_axis3, one_pow]

private lemma abs_inner_axis3 (y : Space3) : |⟪axis3, y⟫_ℝ| ≤ ‖y‖ := by
  simpa [norm_axis3] using abs_real_inner_le_norm axis3 y

private lemma one_sub_sq_pos (hs : 0 < s) (hs1 : s < 1) : 0 < 1 - s ^ 2 := by nlinarith

private lemma rad_pos (hs : 0 < s) (hs1 : s < 1) : 0 < √(1 - s ^ 2) / s :=
  div_pos (Real.sqrt_pos.2 (one_sub_sq_pos hs hs1)) hs

private lemma rad_sq (hs : 0 < s) (hs1 : s < 1) : (√(1 - s ^ 2) / s) ^ 2 = s⁻¹ ^ 2 - 1 := by
  rw [div_pow, Real.sq_sqrt (one_sub_sq_pos hs hs1).le]
  field_simp

private lemma norm_center (hs : 0 < s) : ‖s⁻¹ • axis3‖ = s⁻¹ := by
  rw [norm_smul, norm_axis3, Real.norm_of_nonneg (inv_pos.2 hs).le, mul_one]

private lemma dist_center_sq (hs : 0 < s) (y : Space3) :
    dist y (s⁻¹ • axis3) ^ 2 = ‖y‖ ^ 2 - 2 * s⁻¹ * ⟪axis3, y⟫_ℝ + s⁻¹ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_center hs, inner_smul_right, real_inner_comm]
  ring

private lemma dist_center_ge (hs : 0 < s) (y : Space3) (hy : ‖y‖ ≤ 1) : s⁻¹ - 1 ≤ dist y (s⁻¹ • axis3) := by
  have h := norm_sub_norm_le (s⁻¹ • axis3) y
  rw [norm_center hs] at h
  rw [dist_comm, dist_eq_norm]
  linarith

private lemma dist_center_le (hs : 0 < s) (y : Space3) (hy : ‖y‖ ≤ 1) : dist y (s⁻¹ • axis3) ≤ s⁻¹ + 1 := by
  have h := norm_sub_le y (s⁻¹ • axis3)
  rw [norm_center hs] at h
  rw [dist_eq_norm]
  linarith

private lemma dist_center_pos (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : 0 < dist y (s⁻¹ • axis3) := by
  have h := dist_center_ge hs y hy
  have h1 := (one_lt_inv₀ hs).2 hs1
  linarith

private lemma ne_center (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : y ≠ s⁻¹ • axis3 :=
  dist_pos.1 (dist_center_pos hs hs1 y hy)

private lemma mobFactor_pos (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : 0 < mobFactor s y :=
  div_pos (rad_pos hs hs1) (dist_center_pos hs hs1 y hy)

private lemma mobFactor_sq_mul (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) :
    mobFactor s y ^ 2 * dist y (s⁻¹ • axis3) ^ 2 = s⁻¹ ^ 2 - 1 := by
  have h := (dist_center_pos hs hs1 y hy).ne'
  rw [mobFactor, div_pow _ (dist y _), div_mul_cancel₀ _ (pow_ne_zero 2 h), rad_sq hs hs1]

private lemma mob_eq (s : ℝ) (y : Space3) : mob s y = mobFactor s y ^ 2 • (y - s⁻¹ • axis3) + s⁻¹ • axis3 := rfl

theorem mob_mob (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : mob s (mob s y) = y :=
  EuclideanGeometry.inversion_inversion _ (rad_pos hs hs1).ne' y

theorem mobFactor_mob (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : mobFactor s (mob s y) * mobFactor s y = 1 := by
  have h1 := (dist_center_pos hs hs1 y hy).ne'
  have h2 := (rad_pos hs hs1).ne'
  rw [mobFactor, mobFactor, mob, EuclideanGeometry.dist_inversion_center]
  generalize √(1 - s ^ 2) / s = R at *
  generalize dist y (s⁻¹ • axis3) = d at *
  field_simp

/-- `1 - |mob y|² = c(y)² (1 - |y|²)`. -/
theorem one_sub_norm_mob_sq (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) :
    1 - ‖mob s y‖ ^ 2 = mobFactor s y ^ 2 * (1 - ‖y‖ ^ 2) := by
  have h1 := mobFactor_sq_mul hs hs1 y hy
  have h2 := dist_center_sq hs y
  have h3 : ‖mob s y‖ ^ 2 = (mobFactor s y ^ 2) ^ 2 * dist y (s⁻¹ • axis3) ^ 2 +
      2 * mobFactor s y ^ 2 * (s⁻¹ * ⟪axis3, y⟫_ℝ - s⁻¹ ^ 2) + s⁻¹ ^ 2 := by
    rw [mob_eq, norm_add_sq_real, norm_center hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dist_eq_norm,
      inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, norm_center hs, inner_smul_right, real_inner_comm]
    simp only [conj_trivial]
    ring
  rw [h3]
  linear_combination (1 - mobFactor s y ^ 2) * h1 - mobFactor s y ^ 2 * h2

theorem norm_mob_le (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : ‖mob s y‖ ≤ 1 := by
  have h := one_sub_norm_mob_sq hs hs1 y hy
  have h1 : 0 ≤ mobFactor s y ^ 2 * (1 - ‖y‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg y])
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

theorem norm_mob_lt (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ < 1) : ‖mob s y‖ < 1 := by
  have h := one_sub_norm_mob_sq hs hs1 y hy.le
  have h1 : 0 < mobFactor s y ^ 2 * (1 - ‖y‖ ^ 2) :=
    mul_pos (pow_pos (mobFactor_pos hs hs1 y hy.le) 2) (by nlinarith [norm_nonneg y])
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith)

theorem mobFactor_bounds (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) :
    √((1 - s) / (1 + s)) ≤ mobFactor s y ∧ mobFactor s y ≤ √((1 + s) / (1 - s)) := by
  have hc := mobFactor_pos hs hs1 y hy
  have h1 := mobFactor_sq_mul hs hs1 y hy
  have h2 : 1 - s ≤ s * dist y (s⁻¹ • axis3) := by
    have h := mul_le_mul_of_nonneg_left (dist_center_ge hs y hy) hs.le
    rwa [mul_sub, mul_inv_cancel₀ hs.ne', mul_one] at h
  have h3 : s * dist y (s⁻¹ • axis3) ≤ 1 + s := by
    have h := mul_le_mul_of_nonneg_left (dist_center_le hs y hy) hs.le
    rwa [mul_add, mul_inv_cancel₀ hs.ne', mul_one] at h
  have h4 : mobFactor s y ^ 2 * (s * dist y (s⁻¹ • axis3)) ^ 2 = (1 - s) * (1 + s) := by
    have h : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    linear_combination s ^ 2 * h1 + (s * s⁻¹ + 1) * h
  generalize s * dist y (s⁻¹ • axis3) = d at *
  have hc2 : 0 < mobFactor s y ^ 2 := by positivity
  have hs2 : 0 < 1 - s := by linarith
  have hs3 : 0 < 1 + s := by linarith
  constructor
  · refine Real.sqrt_le_iff.2 ⟨hc.le, ?_⟩
    rw [div_le_iff₀ hs3]
    have h5 : d ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h6 := mul_le_mul_of_nonneg_left h5 hc2.le
    refine le_of_mul_le_mul_right ?_ hs3
    nlinarith
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hs2]
    have h5 : (1 - s) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hs2.le h2 2
    have h6 := mul_le_mul_of_nonneg_left h5 hc2.le
    refine le_of_mul_le_mul_right ?_ hs2
    nlinarith

theorem measurable_mobFactor (s : ℝ) : Measurable (mobFactor s) :=
  measurable_const.div (measurable_id.dist measurable_const)

theorem measurable_mob (s : ℝ) : Measurable (mob s) :=
  (((measurable_mobFactor s).pow_const 2).smul (measurable_id.sub_const _)).add_const _

theorem continuousOn_mobFactor (hs : 0 < s) (hs1 : s < 1) : ContinuousOn (mobFactor s) (Metric.closedBall 0 1) :=
  continuousOn_const.div (continuous_id.dist continuous_const).continuousOn fun y hy =>
    (dist_center_pos hs hs1 y (mem_closedBall_zero_iff.1 hy)).ne'

theorem continuousOn_mob (hs : 0 < s) (hs1 : s < 1) : ContinuousOn (mob s) (Metric.closedBall 0 1) :=
  (((continuousOn_mobFactor hs hs1).pow 2).smul (continuousOn_id.sub continuousOn_const)).add continuousOn_const

private lemma mob_image_ball (hs : 0 < s) (hs1 : s < 1) :
    mob s '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  ext y
  simp only [Set.mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact norm_mob_le hs hs1 x hx
  · intro hy
    exact ⟨mob s y, norm_mob_le hs hs1 y hy, mob_mob hs hs1 y hy⟩

private lemma abs_det_smul_reflection (c : ℝ) (K : Submodule ℝ Space3) :
    |(c ^ 2 • (K.reflection : Space3 →L[ℝ] Space3)).det| = c ^ 6 := by
  have h1 : (c ^ 2 • (K.reflection : Space3 →L[ℝ] Space3)).det =
      LinearMap.det (c ^ 2 • K.reflection.toLinearMap) := rfl
  rw [h1, LinearMap.det_smul, K.det_reflection, abs_mul, abs_neg_one_pow, mul_one, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg (sq_nonneg c) 3)]
  ring

theorem integral_mob_ball (hs : 0 < s) (hs1 : s < 1) (F : Space3 → ℝ) (hF : Measurable F)
    (hF1 : ∃ C, ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) :
    ∫ y in Metric.closedBall (0 : Space3) 1, mobFactor s y ^ 6 * F (mob s y) = ∫ y in Metric.closedBall (0 : Space3) 1, F y := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Space3) (s := Metric.closedBall 0 1) (f := mob s)
    (f' := fun y => mobFactor s y ^ 2 • ((ℝ ∙ (y - s⁻¹ • axis3))ᗮ.reflection : Space3 →L[ℝ] Space3))
    measurableSet_closedBall
    (fun y hy => (EuclideanGeometry.hasFDerivAt_inversion
      (ne_center hs hs1 y (mem_closedBall_zero_iff.1 hy))).hasFDerivWithinAt)
    (EuclideanGeometry.inversion_injective _ (rad_pos hs hs1).ne').injOn F
  rw [mob_image_ball hs hs1] at h
  rw [h]
  simp only [abs_det_smul_reflection, smul_eq_mul]

/-! The sphere. The map `boost` is a Lorentz boost of the light cone `{(|x|, x)}` followed by a reflection. It is an involution,
its Jacobian is `|boost x| / |x|`, it is homogeneous of degree one, and on the unit sphere it is a multiple of `mob`. -/

private noncomputable def boost (a b : ℝ) (x : Space3) : Space3 := x + (b * ‖x‖ - (a + 1) * ⟪axis3, x⟫_ℝ) • axis3

private noncomputable def boostN (a b : ℝ) (x : Space3) : ℝ := a * ‖x‖ - b * ⟪axis3, x⟫_ℝ

section boost
variable {a b : ℝ}

private lemma inner_boost (x : Space3) : ⟪axis3, boost a b x⟫_ℝ = b * ‖x‖ - a * ⟪axis3, x⟫_ℝ := by
  rw [boost, inner_add_right, inner_smul_right, inner_axis3_self]
  ring

private lemma boostN_pos (hb : 0 ≤ b) (hab : b < a) (x : Space3) (hx : x ≠ 0) : 0 < boostN a b x := by
  have h1 := norm_pos_iff.2 hx
  have h2 := le_of_abs_le (abs_inner_axis3 x)
  have h3 := mul_le_mul_of_nonneg_left h2 hb
  have h4 := mul_lt_mul_of_pos_right hab h1
  rw [boostN]
  linarith

private lemma boostN_nonneg (hb : 0 ≤ b) (hab : b < a) (x : Space3) : 0 ≤ boostN a b x := by
  by_cases hx : x = 0
  · simp [boostN, hx]
  · exact (boostN_pos hb hab x hx).le

private lemma norm_boost (hb : 0 ≤ b) (hab : b < a) (h1 : a ^ 2 - b ^ 2 = 1) (x : Space3) : ‖boost a b x‖ = boostN a b x := by
  refine (pow_left_inj₀ (norm_nonneg _) (boostN_nonneg hb hab x) two_ne_zero).1 ?_
  rw [boost, norm_add_sq_real, norm_smul, norm_axis3, inner_smul_right, real_inner_comm axis3 x, mul_one, Real.norm_eq_abs,
    sq_abs, boostN]
  linear_combination (⟪axis3, x⟫_ℝ ^ 2 - ‖x‖ ^ 2) * h1

private lemma boost_boost (hb : 0 ≤ b) (hab : b < a) (h1 : a ^ 2 - b ^ 2 = 1) (x : Space3) : boost a b (boost a b x) = x := by
  have h : boost a b (boost a b x) = boost a b x + (b * boostN a b x - (a + 1) * (b * ‖x‖ - a * ⟪axis3, x⟫_ℝ)) • axis3 := by
    rw [← norm_boost hb hab h1, ← inner_boost]
    rfl
  rw [h, boost, add_assoc, ← add_smul]
  have h2 : b * ‖x‖ - (a + 1) * ⟪axis3, x⟫_ℝ + (b * boostN a b x - (a + 1) * (b * ‖x‖ - a * ⟪axis3, x⟫_ℝ)) = 0 := by
    rw [boostN]
    linear_combination ⟪axis3, x⟫_ℝ * h1
  rw [h2, zero_smul, add_zero]

private lemma boost_smul (r : ℝ) (hr : 0 ≤ r) (x : Space3) : boost a b (r • x) = r • boost a b x := by
  rw [boost, boost, norm_smul, inner_smul_right, Real.norm_of_nonneg hr, smul_add, smul_smul]
  congr 2
  ring

private lemma boostN_smul (r : ℝ) (hr : 0 ≤ r) (x : Space3) : boostN a b (r • x) = r * boostN a b x := by
  rw [boostN, boostN, norm_smul, inner_smul_right, Real.norm_of_nonneg hr]
  ring

private noncomputable def boostF (a b : ℝ) (x : Space3) : Space3 →L[ℝ] ℝ :=
  (b * ‖x‖⁻¹) • innerSL ℝ x - (a + 1) • innerSL ℝ axis3

private lemma hasFDerivAt_norm' (x : Space3) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext v
  have h1 := norm_ne_zero_iff.2 hx
  simp
  field_simp

private lemma hasFDerivAt_boost (x : Space3) (hx : x ≠ 0) :
    HasFDerivAt (boost a b) (ContinuousLinearMap.id ℝ Space3 + (boostF a b x).smulRight axis3) x := by
  have h1 := ((hasFDerivAt_norm' x hx).const_mul b).sub (((innerSL ℝ axis3).hasFDerivAt (x := x)).const_mul (a + 1))
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) x).add (h1.smul_const axis3)
  have h3 : boostF a b x = b • (‖x‖⁻¹ • innerSL ℝ x) - (a + 1) • innerSL ℝ axis3 := by
    rw [boostF, smul_smul]
  rw [h3]
  exact h2

private lemma abs_det_boost (hb : 0 ≤ b) (hab : b < a) (x : Space3) (hx : x ≠ 0) :
    |(ContinuousLinearMap.id ℝ Space3 + (boostF a b x).smulRight axis3).det| = boostN a b x / ‖x‖ := by
  have h1 : (ContinuousLinearMap.id ℝ Space3 + (boostF a b x).smulRight axis3).det =
      LinearMap.det (LinearMap.transvection (boostF a b x).toLinearMap axis3) := rfl
  have hx1 := norm_ne_zero_iff.2 hx
  have h2 : 1 + (boostF a b x).toLinearMap axis3 = -(boostN a b x / ‖x‖) := by
    simp only [boostF, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_axis3_self, boostN, real_inner_comm axis3 x]
    field_simp
    ring
  rw [h1, LinearMap.transvection.det, h2, abs_neg,
    abs_of_nonneg (div_nonneg (boostN_nonneg hb hab x) (norm_nonneg x))]

private lemma measurable_boost (a b : ℝ) : Measurable (boost a b) := by
  unfold boost
  fun_prop

private lemma measurable_boostN (a b : ℝ) : Measurable (boostN a b) := by
  unfold boostN
  fun_prop

/-- Integral over a star-shaped body with the radial function `1 / K`, in polar coordinates. -/
private lemma lintegral_cone (H : Space3 → ℝ≥0∞) (hH : Measurable H) (K : Space3 → ℝ) (hK : Measurable K)
    (hK1 : ∀ θ : Space3, ‖θ‖ = 1 → 0 < K θ) :
    ∫⁻ x in ({0}ᶜ : Set Space3), {x : Space3 | ‖x‖ * K (‖x‖⁻¹ • x) < 1}.indicator (fun x => H (‖x‖⁻¹ • x)) x =
      ∫⁻ θ : Metric.sphere (0 : Space3) 1, H θ * ENNReal.ofReal ((K θ)⁻¹ ^ 3 / 3) ∂(volume : Measure Space3).toSphere := by
  let g : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    {p : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ) | (p.2 : ℝ) * K p.1 < 1}.indicator (fun p => H p.1)
  have hg : Measurable g := by
    refine Measurable.indicator (hH.comp (measurable_subtype_coe.comp measurable_fst)) (measurableSet_lt ?_ measurable_const)
    exact (measurable_subtype_coe.comp measurable_snd).mul (hK.comp (measurable_subtype_coe.comp measurable_fst))
  have h1 := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
  rw [← lintegral_subtype_comap (measurableSet_singleton _).compl]
  refine Eq.trans (lintegral_congr fun x => ?_) (h1.trans ?_)
  · simp only [g, Set.indicator, Set.mem_setOf_eq, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
  · rw [lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr fun θ => ?_
    have hθ : 0 < K θ := hK1 θ (mem_sphere_zero_iff_norm.1 θ.2)
    have h2 : (fun r => g (θ, r)) = (Set.Iio (⟨(K θ)⁻¹, inv_pos.2 hθ⟩ : Set.Ioi (0 : ℝ))).indicator (fun _ => H θ) := by
      ext r
      have h3 : ((r : ℝ) * K θ < 1) ↔ r ∈ Set.Iio (⟨(K θ)⁻¹, inv_pos.2 hθ⟩ : Set.Ioi (0 : ℝ)) := by
        have h4 : (r : ℝ) < (K θ)⁻¹ ↔ (r : ℝ) * K θ < 1 := by rw [← one_div, lt_div_iff₀ hθ]
        exact h4.symm
      simp only [g, Set.indicator, Set.mem_setOf_eq, h3]
    rw [h2, lintegral_indicator_const measurableSet_Iio, finrank_euclideanSpace_fin, Measure.volumeIoiPow_apply_Iio]
    congr 2
    norm_num

private lemma boost_image (hb : 0 ≤ b) (hab : b < a) (h1 : a ^ 2 - b ^ 2 = 1) :
    boost a b '' ({0}ᶜ : Set Space3) = {0}ᶜ := by
  have h : ∀ x : Space3, x ≠ 0 → boost a b x ≠ 0 := fun x hx =>
    norm_pos_iff.1 (by rw [norm_boost hb hab h1]; exact boostN_pos hb hab x hx)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h x hx
  · intro hy
    exact ⟨boost a b y, h y hy, boost_boost hb hab h1 y⟩

private lemma boost_integrand (hb : 0 ≤ b) (hab : b < a) (h1 : a ^ 2 - b ^ 2 = 1) (f : Space3 → ℝ≥0∞) (x : Space3)
    (hx : x ≠ 0) :
    ENNReal.ofReal |(ContinuousLinearMap.id ℝ Space3 + (boostF a b x).smulRight axis3).det| *
        {y : Space3 | ‖y‖ * 1 < 1}.indicator (fun y => f (‖y‖⁻¹ • y)) (boost a b x) =
      {x : Space3 | ‖x‖ * boostN a b (‖x‖⁻¹ • x) < 1}.indicator (fun x => ENNReal.ofReal (boostN a b (‖x‖⁻¹ • x)) *
        f ((boostN a b (‖x‖⁻¹ • x))⁻¹ • boost a b (‖x‖⁻¹ • x))) x := by
  have hx1 := norm_pos_iff.2 hx
  have hx2 : 0 ≤ ‖x‖⁻¹ := (inv_pos.2 hx1).le
  have h2 : ‖x‖ * (‖x‖⁻¹ * boostN a b x) = boostN a b x := by
    rw [← mul_assoc, mul_inv_cancel₀ hx1.ne', one_mul]
  have h3 : (‖x‖⁻¹ * boostN a b x)⁻¹ • ‖x‖⁻¹ • boost a b x = (boostN a b x)⁻¹ • boost a b x := by
    rw [smul_smul, mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hx1.ne', one_mul]
  simp only [Set.indicator, Set.mem_setOf_eq, abs_det_boost hb hab x hx, norm_boost hb hab h1, boostN_smul _ hx2,
    boost_smul _ hx2, h2, h3, mul_one, mul_ite, mul_zero, div_eq_inv_mul]

private lemma lintegral_sphere_boost (hb : 0 ≤ b) (hab : b < a) (h1 : a ^ 2 - b ^ 2 = 1) (f : Space3 → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ θ : Metric.sphere (0 : Space3) 1, ENNReal.ofReal ((boostN a b θ)⁻¹ ^ 2) * f ((boostN a b θ)⁻¹ • boost a b θ)
        ∂(volume : Measure Space3).toSphere =
      ∫⁻ θ : Metric.sphere (0 : Space3) 1, f θ ∂(volume : Measure Space3).toSphere := by
  have hN := measurable_boostN a b
  have hM : Measurable fun x : Space3 => f ((boostN a b x)⁻¹ • boost a b x) :=
    hf.comp (hN.inv.smul (measurable_boost a b))
  have hinj : Set.InjOn (boost a b) ({0}ᶜ : Set Space3) :=
    (Function.LeftInverse.injective (boost_boost hb hab h1)).injOn
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Space3) (measurableSet_singleton 0).compl
    (fun x hx => (hasFDerivAt_boost (a := a) (b := b) x hx).hasFDerivWithinAt) hinj
    ({y : Space3 | ‖y‖ * 1 < 1}.indicator (fun y => f (‖y‖⁻¹ • y)))
  rw [boost_image hb hab h1, lintegral_cone f hf (fun _ => 1) measurable_const (fun _ _ => one_pos),
    setLIntegral_congr_fun (measurableSet_singleton 0).compl (fun x hx => boost_integrand hb hab h1 f x hx),
    lintegral_cone (fun x => ENNReal.ofReal (boostN a b x) * f ((boostN a b x)⁻¹ • boost a b x))
      (hN.ennreal_ofReal.mul hM) (boostN a b) hN
      (fun θ hθ => boostN_pos hb hab θ (norm_pos_iff.1 (by rw [hθ]; exact one_pos)))] at h
  have h2 : ∀ θ : Metric.sphere (0 : Space3) 1, ENNReal.ofReal (boostN a b θ) * f ((boostN a b θ)⁻¹ • boost a b θ) *
      ENNReal.ofReal ((boostN a b θ)⁻¹ ^ 3 / 3) =
      ENNReal.ofReal ((boostN a b θ)⁻¹ ^ 2) * f ((boostN a b θ)⁻¹ • boost a b θ) * ENNReal.ofReal ((1 : ℝ)⁻¹ ^ 3 / 3) := by
    intro θ
    have hθ : ‖(θ : Space3)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have h3 : 0 < boostN a b θ := boostN_pos hb hab θ (norm_pos_iff.1 (by rw [hθ]; exact one_pos))
    rw [mul_right_comm, mul_right_comm (ENNReal.ofReal ((boostN a b θ)⁻¹ ^ 2)), ← ENNReal.ofReal_mul h3.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have hm1 : Measurable fun θ : Metric.sphere (0 : Space3) 1 => f θ := hf.comp measurable_subtype_coe
  have hm2 : Measurable fun θ : Metric.sphere (0 : Space3) 1 =>
      ENNReal.ofReal ((boostN a b θ)⁻¹ ^ 2) * f ((boostN a b θ)⁻¹ • boost a b θ) :=
    ((hN.inv.pow_const 2).ennreal_ofReal.mul hM).comp measurable_subtype_coe
  rw [lintegral_congr h2, lintegral_mul_const _ hm1, lintegral_mul_const _ hm2] at h
  exact ((ENNReal.mul_left_inj (by norm_num) ENNReal.ofReal_ne_top).1 h).symm

end boost

private lemma mob_sphere (hs : 0 < s) (hs1 : s < 1) (θ : Space3) (hθ : ‖θ‖ = 1) :
    mobFactor s θ ^ 2 = (boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ)⁻¹ ∧
      mob s θ = (boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ)⁻¹ •
        boost ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ := by
  have hs2 := (one_sub_sq_pos hs hs1).ne'
  have hs0 := hs.ne'
  have h1 := mobFactor_sq_mul hs hs1 θ hθ.le
  have h2 := dist_center_sq hs θ
  have hu : s⁻¹ ^ 2 - 1 ≠ 0 := by
    rw [← rad_sq hs hs1]
    exact pow_ne_zero 2 (rad_pos hs hs1).ne'
  have h3 : boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ * (s⁻¹ ^ 2 - 1) = dist θ (s⁻¹ • axis3) ^ 2 := by
    rw [h2, boostN, hθ]
    field_simp
    ring
  have h4 : mobFactor s θ ^ 2 * boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ = 1 := by
    refine mul_right_cancel₀ hu ?_
    rw [mul_assoc, h3, h1, one_mul]
  have h5 : s⁻¹ + (2 * s / (1 - s ^ 2) * ‖θ‖ - ((1 + s ^ 2) / (1 - s ^ 2) + 1) * ⟪axis3, θ⟫_ℝ) =
      s⁻¹ * boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ := by
    rw [boostN, hθ]
    field_simp
    ring
  have h6 := eq_inv_of_mul_eq_one_left h4
  refine ⟨h6, ?_⟩
  rw [← h6, mob_eq, boost]
  generalize 2 * s / (1 - s ^ 2) * ‖θ‖ - ((1 + s ^ 2) / (1 - s ^ 2) + 1) * ⟪axis3, θ⟫_ℝ = k at *
  generalize boostN ((1 + s ^ 2) / (1 - s ^ 2)) (2 * s / (1 - s ^ 2)) θ = N at *
  have h7 : mobFactor s θ ^ 2 * k = s⁻¹ - mobFactor s θ ^ 2 * s⁻¹ := by
    linear_combination mobFactor s θ ^ 2 * h5 + s⁻¹ * h4
  rw [smul_add, smul_smul, h7]
  module

private lemma lintegral_mob_sphere (hs : 0 < s) (hs1 : s < 1) (f : Space3 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ : Metric.sphere (0 : Space3) 1, ENNReal.ofReal (mobFactor s θ ^ 4) * f (mob s θ) ∂(volume : Measure Space3).toSphere =
      ∫⁻ θ : Metric.sphere (0 : Space3) 1, f θ ∂(volume : Measure Space3).toSphere := by
  have hs2 := one_sub_sq_pos hs hs1
  have hb : 0 ≤ 2 * s / (1 - s ^ 2) := by positivity
  have hab : 2 * s / (1 - s ^ 2) < (1 + s ^ 2) / (1 - s ^ 2) :=
    div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos (sub_pos.2 hs1)]) hs2
  have h1 : ((1 + s ^ 2) / (1 - s ^ 2)) ^ 2 - (2 * s / (1 - s ^ 2)) ^ 2 = 1 := by
    have h := hs2.ne'
    field_simp
    ring
  rw [← lintegral_sphere_boost hb hab h1 f hf]
  refine lintegral_congr fun θ => ?_
  obtain ⟨h2, h3⟩ := mob_sphere hs hs1 θ (mem_sphere_zero_iff_norm.1 θ.2)
  have h4 : mobFactor s θ ^ 4 = (mobFactor s θ ^ 2) ^ 2 := by ring
  rw [h4, h2, h3]

theorem integral_mob_sphere (hs : 0 < s) (hs1 : s < 1) (F : Space3 → ℝ) (hF : Measurable F)
    (hF1 : ∃ C, ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) :
    ∫ θ : Metric.sphere (0 : Space3) 1, mobFactor s θ ^ 4 * F (mob s θ) ∂sphereMeasure =
      ∫ θ : Metric.sphere (0 : Space3) 1, F θ ∂sphereMeasure := by
  have hm : Measurable fun θ : Metric.sphere (0 : Space3) 1 => mob s θ := (measurable_mob s).comp measurable_subtype_coe
  have hw : Measurable fun θ : Metric.sphere (0 : Space3) 1 => ENNReal.ofReal (mobFactor s θ ^ 4) :=
    (((measurable_mobFactor s).comp measurable_subtype_coe).pow_const 4).ennreal_ofReal
  have h1 : Measure.map (fun θ : Metric.sphere (0 : Space3) 1 => mob s θ)
      ((volume : Measure Space3).toSphere.withDensity fun θ => ENNReal.ofReal (mobFactor s θ ^ 4)) =
      Measure.map (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) (volume : Measure Space3).toSphere := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hm, lintegral_map hf measurable_subtype_coe]
    exact (lintegral_withDensity_eq_lintegral_mul _ hw (hf.comp hm)).trans (lintegral_mob_sphere hs hs1 f hf)
  have h2 := integral_map (μ := (volume : Measure Space3).toSphere) measurable_subtype_coe.aemeasurable
    hF.aestronglyMeasurable
  rw [← h1, integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
  have h3 : ∀ θ : Metric.sphere (0 : Space3) 1, (ENNReal.ofReal (mobFactor s θ ^ 4)).toReal • F (mob s θ) =
      mobFactor s θ ^ 4 * F (mob s θ) := fun θ => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [h3] at h2
  rw [sphereMeasure, integral_smul_measure, integral_smul_measure, h2]

end

end MaxwellCapacity
