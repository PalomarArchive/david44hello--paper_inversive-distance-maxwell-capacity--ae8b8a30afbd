/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelOps
public import MaxwellCapacity.Waves.ApertureDefs

/-! Rigid motions bring two spheres or balls into the facing position. -/

@[expose] public section

open MeasureTheory Complex
open scoped InnerProductSpace

namespace MaxwellCapacity

open Transport

/-! ### The reflection -/

private theorem mirror_mirror (d : ℝ) (x : Space3) : mirror d (mirror d x) = x := by
  ext i
  fin_cases i <;> simp [mirror]

private theorem dist_mirror (d : ℝ) (x y : Space3) : dist (mirror d x) (mirror d y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [mirror, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_sub_left]

private noncomputable def mirrorIso (d : ℝ) : Space3 ≃ᵢ Space3 where
  toFun := mirror d
  invFun := mirror d
  left_inv := mirror_mirror d
  right_inv := mirror_mirror d
  isometry_toFun := Isometry.of_dist_eq (dist_mirror d)

private theorem mirror_zero (d : ℝ) : mirror d 0 = d • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [mirror]

/-- The linear part of the reflection. -/
private theorem exists_mirror_linear (d : ℝ) : ∃ N : Space3 ≃ₗᵢ[ℝ] Space3, (∀ x, mirror d x - mirror d 0 = N x) ∧ (∀ x, N (N x) = x) ∧
    ∀ v : Vec3, rotVec N v = mirrorVec v := by
  obtain ⟨N, hN⟩ := exists_linear_part (mirrorIso d)
  have h1 : ∀ x, mirror d x - mirror d 0 = N x := fun x => by
    have h := hN 0 x
    rw [sub_zero] at h
    exact h
  have h2 : ∀ x, N x = !₂[x 0, x 1, -x 2] := by
    intro x
    rw [← h1]
    ext i
    fin_cases i <;> simp [mirror]
  refine ⟨N, h1, fun x => ?_, fun v => ?_⟩
  · rw [h2, h2]
    ext i
    fin_cases i <;> simp
  · rw [rotVec_apply, mirrorVec]
    congr 1
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [rotMat, Matrix.of_apply, h2]
    fin_cases i <;> simp

/-! ### The two maps of the spheres -/

/-- The maps `g` and `j` that carry the standard position to the given one. -/
private theorem exists_maps (ca cb : Space3) : ∃ (e g j : Space3 ≃ᵢ Space3), g 0 = ca ∧ j 0 = cb ∧ (∀ x, e (g x) = x) ∧
    (∀ x, e (j x) = mirror (dist ca cb) x) := by
  obtain ⟨e, h1, h2⟩ := exists_isometry_to_axis ca cb
  refine ⟨e, e.symm, (mirrorIso (dist ca cb)).trans e.symm, ?_, ?_, fun x => e.apply_symm_apply x, fun x => ?_⟩
  · rw [← h1, e.symm_apply_apply]
  · change e.symm (mirror (dist ca cb) 0) = cb
    rw [mirror_zero, ← h2, e.symm_apply_apply]
  · change e (e.symm (mirror (dist ca cb) x)) = _
    rw [e.apply_symm_apply]

private theorem preserving_sphere (g : Space3 ≃ᵢ Space3) (c : Space3) (hg : g 0 = c) (r : ℝ) :
    MeasurePreserving g.toHomeomorph.toMeasurableEquiv (sphereArea 0 r) (sphereArea c r) :=
  ⟨g.continuous.measurable, by
    rw [← hg]
    exact sphereArea_map_isometry g 0 r⟩

private theorem preserving_volume (g : Space3 ≃ᵢ Space3) : MeasurePreserving g volume volume := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part g
  have h1 : (g : Space3 → Space3) = (fun y => y + g 0) ∘ Λ := by
    funext y
    have := hΛ 0 y
    rw [sub_zero] at this
    simp only [Function.comp_apply, ← this, sub_add_cancel]
  rw [h1]
  exact (measurePreserving_add_right volume (g 0)).comp Λ.measurePreserving

private theorem preserving_ball (g : Space3 ≃ᵢ Space3) (c : Space3) (hg : g 0 = c) (r : ℝ) :
    MeasurePreserving g.toHomeomorph.toMeasurableEquiv (ballVol 0 r) (ballVol c r) := by
  have h1 : g ⁻¹' Metric.closedBall c r = Metric.closedBall 0 r := by
    ext x
    rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, ← hg, g.dist_eq]
  have h2 := (preserving_volume g).restrict_preimage (s := Metric.closedBall c r) Metric.isClosed_closedBall.measurableSet
  rw [h1] at h2
  exact h2

/-! ### Bounds of the kernels -/

private theorem isFinite_sphere (c : Space3) (r : ℝ) : IsFiniteMeasure (sphereArea c r) := by
  unfold sphereArea
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem isFinite_ball (c : Space3) (r : ℝ) : IsFiniteMeasure (ballVol c r) :=
  isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_ne_top

private theorem ae_sphere (c : Space3) (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂sphereArea c r, dist x c ≤ r := by
  unfold sphereArea
  refine Measure.ae_smul_measure ?_ _
  have h1 : Measurable fun θ : Metric.sphere (0 : Space3) 1 => c + r • (θ : Space3) := by fun_prop
  rw [ae_map_iff h1.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  refine Filter.Eventually.of_forall fun θ => ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one, Real.norm_of_nonneg hr.le]

private theorem ae_ball (c : Space3) (r : ℝ) : ∀ᵐ x ∂ballVol c r, dist x c ≤ r := by
  filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall (x := c) (ε := r)).measurableSet] with x hx
  exact hx

private theorem ae_separated (a b : ℝ) (ca cb : Space3) {μ ν : Measure Space3}
    (hμ : ∀ᵐ y ∂μ, dist y ca ≤ a) (hν : ∀ᵐ x ∂ν, dist x cb ≤ b) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, dist ca cb - a - b ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ dist ca cb + a + b := by
  filter_upwards [hν] with x hx
  filter_upwards [hμ] with y hy
  rw [← dist_eq_norm]
  have h1 := dist_triangle4 ca y x cb
  have h2 := dist_triangle4 x cb ca y
  rw [dist_comm ca y, dist_comm y x] at h1
  rw [dist_comm cb ca, dist_comm ca y] at h2
  constructor <;> linarith

private theorem scalar_kernel (k a b : ℝ) (ca cb : Space3) (hd : a + b < dist ca cb) {μ ν : Measure Space3} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ y ∂μ, dist y ca ≤ a) (hν : ∀ᵐ x ∂ν, dist x cb ≤ b) :
    HasScalarKernel (outgoing k) (scalarOp (outgoing k) μ ν) := by
  obtain ⟨C, hC⟩ := exists_bound_outgoing k (dist ca cb - a - b) (dist ca cb + a + b) (by linarith)
  refine hasScalarKernel_scalarOp (outgoing k) (measurable_outgoing k) C ?_
  filter_upwards [ae_separated a b ca cb hμ hν] with x hx
  filter_upwards [hx] with y hy
  exact hC _ hy.1 hy.2

private theorem green_kernel (k a b : ℝ) (ca cb : Space3) (hd : a + b < dist ca cb) {μ ν : Measure Space3} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ y ∂μ, dist y ca ≤ a) (hν : ∀ᵐ x ∂ν, dist x cb ≤ b) :
    HasScalarKernel (green k) (scalarOp (green k) μ ν) := by
  obtain ⟨C, hC⟩ := exists_bound_outgoing k (dist ca cb - a - b) (dist ca cb + a + b) (by linarith)
  refine hasScalarKernel_scalarOp (green k) (KernelBasics.green_measurable k) (C / (4 * Real.pi)) ?_
  filter_upwards [ae_separated a b ca cb hμ hν] with x hx
  filter_upwards [hx] with y hy
  have h1 : ‖(4 * (Real.pi : ℂ))‖ = 4 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [green, norm_div, h1]
  exact div_le_div_of_nonneg_right (hC _ hy.1 hy.2) (by positivity)

private theorem matrix_kernel (k a b : ℝ) (ca cb : Space3) (hd : a + b < dist ca cb) {μ ν : Measure Space3} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ y ∂μ, dist y ca ≤ a) (hν : ∀ᵐ x ∂ν, dist x cb ≤ b) :
    HasMatrixKernel (dyadic k) (maxwellOp k μ ν) := by
  obtain ⟨C, hC⟩ := exists_bound_dyadic k (dist ca cb - a - b) (dist ca cb + a + b) (by linarith)
  refine hasMatrixKernel_matrixOp (dyadic k) (measurable_dyadic k) C ?_
  filter_upwards [ae_separated a b ca cb hμ hν] with x hx
  filter_upwards [hx] with y hy
  exact hC _ hy.1 hy.2

/-! ### The scalar cases -/

private theorem facing_scalar (k : ℝ) (ca cb : Space3) {μ₀ ν₀ μ ν : Measure Space3} (e g j : Space3 ≃ᵢ Space3)
    (heg : ∀ x, e (g x) = x) (hej : ∀ x, e (j x) = mirror (dist ca cb) x)
    (hg : MeasurePreserving g.toHomeomorph.toMeasurableEquiv μ₀ μ) (hj : MeasurePreserving j.toHomeomorph.toMeasurableEquiv ν₀ ν)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hT : HasScalarKernel (outgoing k) T) :
    ∃ K : Lp ℂ 2 μ₀ →L[ℂ] Lp ℂ 2 ν₀,
      (∀ f, K f =ᵐ[ν₀] fun x => ∫ y, outgoing k (mirror (dist ca cb) x - y) * f y ∂μ₀) ∧ ∀ n, snum T n = snum K n := by
  refine ⟨(moveLp _ hj).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    (moveLp _ hg).symm.toContinuousLinearEquiv.toContinuousLinearMap, fun f => ?_, fun n => ?_⟩
  · obtain ⟨f', rfl⟩ := (moveLp _ hg).surjective f
    change moveLp _ hj (T ((moveLp _ hg).symm (moveLp _ hg f'))) =ᵐ[ν₀] _
    rw [LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [moveLp_coe _ hj (T f'), hj.quasiMeasurePreserving.ae (hT f')] with x h1 h2
    rw [h1, h2, ← hg.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae ?_
    filter_upwards [moveLp_coe _ hg f'] with y hy
    rw [hy]
    change outgoing k (j x - g y) * f' (g y) = _ * f' (g y)
    have h3 : ‖j x - g y‖ = ‖mirror (dist ca cb) x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← e.dist_eq, hej, heg]
    rw [outgoing, outgoing, h3]
  · refine snum_conj (moveLp _ hg).symm (moveLp _ hj).symm _ _ (fun x => ?_) n
    change T ((moveLp _ hg).symm x) = (moveLp _ hj).symm (moveLp _ hj (T ((moveLp _ hg).symm x)))
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- The two scalar cases: spheres and balls. -/
theorem facing_scalar_sphere (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    ∃ K : Lp ℂ 2 (sphereArea 0 a) →L[ℂ] Lp ℂ 2 (sphereArea 0 b),
      (∀ f, K f =ᵐ[sphereArea 0 b] fun x => ∫ y, outgoing k (mirror (dist ca cb) x - y) * f y ∂sphereArea 0 a) ∧
      ∀ n, snum (scalarOp (outgoing k) (sphereArea ca a) (sphereArea cb b)) n = snum K n := by
  haveI := isFinite_sphere ca a
  haveI := isFinite_sphere cb b
  obtain ⟨e, g, j, h1, h2, h3, h4⟩ := exists_maps ca cb
  exact facing_scalar k ca cb e g j h3 h4 (preserving_sphere g ca h1 a) (preserving_sphere j cb h2 b) _
    (scalar_kernel k a b ca cb hd (ae_sphere ca a ha) (ae_sphere cb b hb))

theorem facing_scalar_ball (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    ∃ K : Lp ℂ 2 (ballVol 0 a) →L[ℂ] Lp ℂ 2 (ballVol 0 b),
      (∀ f, K f =ᵐ[ballVol 0 b] fun x => ∫ y, outgoing k (mirror (dist ca cb) x - y) * f y ∂ballVol 0 a) ∧
      ∀ n, snum (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b)) n = snum K n := by
  haveI := isFinite_ball ca a
  haveI := isFinite_ball cb b
  obtain ⟨e, g, j, h1, h2, h3, h4⟩ := exists_maps ca cb
  exact facing_scalar k ca cb e g j h3 h4 (preserving_ball g ca h1 a) (preserving_ball j cb h2 b) _
    (scalar_kernel k a b ca cb hd (ae_ball ca a) (ae_ball cb b))

/-! ### The vector cases -/

private theorem ae_iff_of_preserving {μ ν : Measure Space3} (e : Space3 ≃ᵐ Space3) (h : MeasurePreserving e μ ν)
    {p : Space3 → Prop} : (∀ᵐ x ∂ν, p x) ↔ ∀ᵐ y ∂μ, p (e y) := by
  rw [← h.map_eq]
  exact e.measurableEmbedding.ae_map_iff

private theorem facing_maxwell (k : ℝ) (ca cb : Space3) {μ₀ ν₀ μ ν : Measure Space3} (e g j : Space3 ≃ᵢ Space3)
    (hg0 : g 0 = ca) (hj0 : j 0 = cb) (heg : ∀ x, e (g x) = x) (hej : ∀ x, e (j x) = mirror (dist ca cb) x)
    (hg : MeasurePreserving g.toHomeomorph.toMeasurableEquiv μ₀ μ) (hj : MeasurePreserving j.toHomeomorph.toMeasurableEquiv ν₀ ν)
    (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν) (hT : HasMatrixKernel (dyadic k) T) :
    ∃ (U : Lp Vec3 2 μ₀ ≃ₗᵢ[ℂ] Lp Vec3 2 μ) (W : Lp Vec3 2 ν ≃ₗᵢ[ℂ] Lp Vec3 2 ν₀),
      (∀ f, W (T (U f)) =ᵐ[ν₀] fun x =>
        mirrorVec (∫ y, WithLp.toLp 2 ((dyadic k (mirror (dist ca cb) x - y)).mulVec (f y)) ∂μ₀)) ∧
      (∀ f : Lp Vec3 2 μ₀, (∀ᵐ x ∂μ₀, ∑ i, ((x i - (0 : Space3) i : ℝ) : ℂ) * f x i = 0) ↔
        ∀ᵐ x ∂μ, ∑ i, ((x i - ca i : ℝ) : ℂ) * U f x i = 0) ∧
      ∀ h : Lp Vec3 2 ν, (∀ᵐ x ∂ν, ∑ i, ((x i - cb i : ℝ) : ℂ) * h x i = 0) ↔
        ∀ᵐ x ∂ν₀, ∑ i, ((x i - (0 : Space3) i : ℝ) : ℂ) * W h x i = 0 := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part e
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_mirror_linear (dist ca cb)
  obtain ⟨R, hR⟩ : ∃ R, R = rotVec Λ := ⟨_, rfl⟩
  have hU : ∀ f : Lp Vec3 2 μ₀, ∀ᵐ y ∂μ₀, (moveLp _ hg).symm (mapLp μ₀ R.symm f) (g y) = R.symm (f y) := by
    intro f
    filter_upwards [moveLp_coe _ hg ((moveLp _ hg).symm (mapLp μ₀ R.symm f)), mapLp_coe μ₀ R.symm f] with y h1 h2
    rw [LinearIsometryEquiv.apply_symm_apply, h2] at h1
    exact h1.symm
  have hW : ∀ h : Lp Vec3 2 ν, ∀ᵐ x ∂ν₀, mapLp ν₀ (rotVec N) (mapLp ν₀ R (moveLp _ hj h)) x = rotVec N (R (h (j x))) := by
    intro h
    filter_upwards [mapLp_coe ν₀ (rotVec N) (mapLp ν₀ R (moveLp _ hj h)), mapLp_coe ν₀ R (moveLp _ hj h), moveLp_coe _ hj h]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  refine ⟨(mapLp μ₀ R.symm).trans (moveLp _ hg).symm, ((moveLp _ hj).trans (mapLp ν₀ R)).trans (mapLp ν₀ (rotVec N)),
    fun f => ?_, fun f => ?_, fun h => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply]
    filter_upwards [hW (T ((moveLp _ hg).symm (mapLp μ₀ R.symm f))),
      hj.quasiMeasurePreserving.ae (hT ((moveLp _ hg).symm (mapLp μ₀ R.symm f)))] with x h1 h2
    have h2' : T ((moveLp _ hg).symm (mapLp μ₀ R.symm f)) (j x) =
      ∫ y, WithLp.toLp 2 ((dyadic k (j x - y)).mulVec ((moveLp _ hg).symm (mapLp μ₀ R.symm f) y)) ∂μ := h2
    rw [h1, hN3, h2', ← hg.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    congr 1
    refine (R.toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hU f] with y hy
    change R (WithLp.toLp 2 ((dyadic k (j x - g y)).mulVec ((moveLp _ hg).symm (mapLp μ₀ R.symm f) (g y)))) = _
    rw [hy, hR, rotVec_dyadic, ← hR, R.apply_symm_apply, ← hΛ, hej, heg]
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [ae_iff_of_preserving _ hg]
    refine Filter.eventually_congr ?_
    filter_upwards [hU f] with y hy
    change _ ↔ ∑ i, ((g y i - ca i : ℝ) : ℂ) * (moveLp _ hg).symm (mapLp μ₀ R.symm f) (g y) i = 0
    have h1 : Λ (g y - ca) = y := by
      rw [← hΛ, heg, ← hg0, heg, sub_zero]
    have h2 := rot_bilinear Λ (g y - ca) (R.symm (f y))
    rw [h1, ← hR, R.apply_symm_apply] at h2
    rw [hy]
    simp only [PiLp.sub_apply] at h2
    rw [← h2]
    simp
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [ae_iff_of_preserving _ hj]
    refine Filter.eventually_congr ?_
    filter_upwards [hW h] with x hx
    change ∑ i, ((j x i - cb i : ℝ) : ℂ) * h (j x) i = 0 ↔ _
    have h1 : Λ (j x - cb) = N x := by
      have h0 : e cb = mirror (dist ca cb) 0 := by
        conv_lhs => rw [← hj0]
        exact hej 0
      rw [← hΛ, hej, h0, hN1]
    have h2 := rot_bilinear Λ (j x - cb) (h (j x))
    have h3 := rot_bilinear N (N x) (R (h (j x)))
    rw [h1, ← hR] at h2
    rw [hN2] at h3
    simp only [PiLp.sub_apply] at h2
    rw [hx, ← h2, ← h3]
    simp

theorem facing_maxwell_ball (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    ∃ (U : Lp Vec3 2 (ballVol 0 a) ≃ₗᵢ[ℂ] Lp Vec3 2 (ballVol ca a)) (W : Lp Vec3 2 (ballVol cb b) ≃ₗᵢ[ℂ] Lp Vec3 2 (ballVol 0 b)),
      ∀ f, W (maxwellOp k (ballVol ca a) (ballVol cb b) (U f)) =ᵐ[ballVol 0 b] fun x =>
        mirrorVec (∫ y, WithLp.toLp 2 ((dyadic k (mirror (dist ca cb) x - y)).mulVec (f y)) ∂ballVol 0 a) := by
  haveI := isFinite_ball ca a
  haveI := isFinite_ball cb b
  obtain ⟨e, g, j, h1, h2, h3, h4⟩ := exists_maps ca cb
  obtain ⟨U, W, h5, _, _⟩ := facing_maxwell k ca cb e g j h1 h2 h3 h4 (preserving_ball g ca h1 a) (preserving_ball j cb h2 b) _
    (matrix_kernel k a b ca cb hd (ae_ball ca a) (ae_ball cb b))
  exact ⟨U, W, h5⟩

/-- For spheres the unitary maps also respect the tangential fields. -/
theorem facing_maxwell_sphere (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    ∃ (U : Lp Vec3 2 (sphereArea 0 a) ≃ₗᵢ[ℂ] Lp Vec3 2 (sphereArea ca a))
      (W : Lp Vec3 2 (sphereArea cb b) ≃ₗᵢ[ℂ] Lp Vec3 2 (sphereArea 0 b)),
      (∀ f, W (maxwellOp k (sphereArea ca a) (sphereArea cb b) (U f)) =ᵐ[sphereArea 0 b] fun x =>
        mirrorVec (∫ y, WithLp.toLp 2 ((dyadic k (mirror (dist ca cb) x - y)).mulVec (f y)) ∂sphereArea 0 a)) ∧
      (∀ f, f ∈ tangential 0 a ↔ U f ∈ tangential ca a) ∧ ∀ g, g ∈ tangential cb b ↔ W g ∈ tangential 0 b := by
  haveI := isFinite_sphere ca a
  haveI := isFinite_sphere cb b
  obtain ⟨e, g, j, h1, h2, h3, h4⟩ := exists_maps ca cb
  exact facing_maxwell k ca cb e g j h1 h2 h3 h4 (preserving_sphere g ca h1 a) (preserving_sphere j cb h2 b) _
    (matrix_kernel k a b ca cb hd (ae_sphere ca a ha) (ae_sphere cb b hb))

/-- The kernels have bounded operators for spheres and balls that do not touch. -/
theorem hasKernels (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    HasScalarKernel (outgoing k) (scalarOp (outgoing k) (sphereArea ca a) (sphereArea cb b)) ∧
    HasScalarKernel (outgoing k) (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b)) ∧
    HasScalarKernel (green k) (scalarOp (green k) (ballVol ca a) (ballVol cb b)) ∧
    HasMatrixKernel (dyadic k) (maxwellOp k (ballVol ca a) (ballVol cb b)) ∧
    HasMatrixKernel (dyadic k) (maxwellOp k (sphereArea ca a) (sphereArea cb b)) := by
  haveI := isFinite_sphere ca a
  haveI := isFinite_sphere cb b
  haveI := isFinite_ball ca a
  haveI := isFinite_ball cb b
  exact ⟨scalar_kernel k a b ca cb hd (ae_sphere ca a ha) (ae_sphere cb b hb), scalar_kernel k a b ca cb hd (ae_ball ca a) (ae_ball cb b),
    green_kernel k a b ca cb hd (ae_ball ca a) (ae_ball cb b), matrix_kernel k a b ca cb hd (ae_ball ca a) (ae_ball cb b),
    matrix_kernel k a b ca cb hd (ae_sphere ca a ha) (ae_sphere cb b hb)⟩

end MaxwellCapacity
