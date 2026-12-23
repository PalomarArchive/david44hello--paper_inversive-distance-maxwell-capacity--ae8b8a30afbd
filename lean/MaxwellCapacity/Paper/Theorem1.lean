/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.TheoremOne

/-! Theorem 1, and tools for Theorem 2: unitary maps and restrictions to subspaces. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- A constant factor does not change the slope of the logarithms. -/
theorem slope_const_mul (s s' : ℕ → ℝ) (c h : ℝ) (hc : 0 < c) (hs : ∀ n, s' n = c * s n) (hpos : ∀ n, 0 < s n)
    (h1 : Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1)) atTop (𝓝 h)) :
    (∀ n, 0 < s' n) ∧ Tendsto (fun n : ℕ => -Real.log (s' n) / √((n : ℝ) + 1)) atTop (𝓝 h) := by
  refine ⟨fun n => by rw [hs]; exact mul_pos hc (hpos n), ?_⟩
  have h2 : Tendsto (fun n : ℕ => -Real.log c / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [hs, Real.log_mul hc.ne' (hpos n).ne']
  ring

/-- From the slope to the counting function, multiplicity one. -/
theorem count_of_slope_one (s : ℕ → ℝ) (hs : Antitone s) (hpos : ∀ n, 0 < s n) (h : ℝ) (hh : 0 < h)
    (h1 : Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1)) atTop (𝓝 h)) :
    Tendsto (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop (𝓝 (ENNReal.ofReal (1 / h ^ 2))) := by
  refine count_of_slope s hs hpos h hh ?_
  have hr : Tendsto (fun n : ℕ => √((n : ℝ) + 1) / √(n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => √(1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_one_div_atTop_nhds_zero_nat).sqrt
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have h2 := h1.mul hr
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Almost every point of the area measure lies on the sphere. -/
theorem ae_mem_sphere (c : Space3) (a : ℝ) (ha : 0 < a) : ∀ᵐ x ∂sphereArea c a, dist x c = a := by
  unfold sphereArea
  refine Measure.ae_smul_measure ?_ _
  have hm : Measurable fun θ : Metric.sphere (0 : Space3) 1 => c + a • (θ : Space3) := by fun_prop
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine Eventually.of_forall fun θ => ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ha.le]

/-- A sphere has positive area. -/
theorem sphereArea_univ_ne_zero (c : Space3) (r : ℝ) (hr : 0 < r) : sphereArea c r Set.univ ≠ 0 := by
  have hm : Measurable fun θ : Metric.sphere (0 : Space3) 1 => c + r • (θ : Space3) := by fun_prop
  rw [sphereArea, Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, smul_eq_mul]
  refine mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' fun h => ?_
  exact Measure.toSphere_ne_zero (volume : Measure Space3) (Measure.measure_univ_eq_zero.1 h)

/-- On two spheres that do not touch the outgoing kernel is bounded. -/
theorem ae_bound_outgoing (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    ∃ C, ∀ᵐ x ∂sphereArea cb b, ∀ᵐ y ∂sphereArea ca a, ‖outgoing k (x - y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_outgoing k (dist ca cb - a - b) (dist ca cb + a + b) (by linarith)
  refine ⟨C, ?_⟩
  filter_upwards [ae_mem_sphere cb b hb] with x hx
  filter_upwards [ae_mem_sphere ca a ha] with y hy
  have h1 : dist ca cb ≤ a + dist x y + b := by
    have := dist_triangle4 ca y x cb
    rwa [dist_comm ca y, hy, dist_comm y x, hx] at this
  have h2 : dist x y ≤ b + dist ca cb + a := by
    have := dist_triangle4 x cb ca y
    rwa [hx, dist_comm cb ca, dist_comm ca y, hy] at this
  exact hC _ (by rw [← dist_eq_norm]; linarith) (by rw [← dist_eq_norm]; linarith)

/-- **Theorem 1.** Scalar kernel `e^{ik|x-y|} / |x-y|` between the spheres of two disjoint closed balls of positive radii,
any `k ≥ 0`. A constant factor `z ≠ 0` and other positive multiples `α`, `β` of the normalized surface measures change
nothing. Exchanging source and receiver is the same theorem with the two spheres exchanged. -/
theorem theorem1 (k : ℝ) (hk : 0 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb)
    (z : ℂ) (hz : z ≠ 0) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    let μ := ENNReal.ofReal α • sphereMean ca a
    let ν := ENNReal.ofReal β • sphereMean cb b
    let K := scalarOp (fun x => z * outgoing k x) μ ν
    let h := inversiveDist a b (dist ca cb)
    0 < h ∧ HasScalarKernel (fun x => z * outgoing k x) K ∧ (∀ n, 0 < snum K n) ∧
      Tendsto (fun n : ℕ => -Real.log (snum K n) / √((n : ℝ) + 1)) atTop (𝓝 h) ∧
      Tendsto (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop (𝓝 (ENNReal.ofReal (1 / h ^ 2))) := by
  intro μ ν K h
  haveI := isFiniteMeasure_sphereArea ca a
  haveI := isFiniteMeasure_sphereArea cb b
  have hh : 0 < h := inversiveDist_pos a b _ ha hb hd
  obtain ⟨C, hC⟩ := ae_bound_outgoing k a b ha hb ca cb hd
  -- the measures are positive multiples of the area measures
  have key : ∀ (c : Space3) (r : ℝ), 0 < r → ∀ γ : ℝ, 0 < γ → ∃ γ' : ℝ, 0 < γ' ∧
      ENNReal.ofReal γ • sphereMean c r = ENNReal.ofReal γ' • sphereArea c r := by
    intro c r hr γ hγ
    haveI := isFiniteMeasure_sphereArea c r
    have h0 : 0 < (sphereArea c r Set.univ).toReal :=
      ENNReal.toReal_pos (sphereArea_univ_ne_zero c r hr) (measure_ne_top _ _)
    refine ⟨γ / (sphereArea c r Set.univ).toReal, div_pos hγ h0, ?_⟩
    rw [sphereMean, smul_smul, ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
  obtain ⟨α', hα', hμ⟩ := key ca a ha α hα
  obtain ⟨β', hβ', hν⟩ := key cb b hb β hβ
  have hμ' : μ = ENNReal.ofReal α' • sphereArea ca a := hμ
  have hν' : ν = ENNReal.ofReal β' • sphereArea cb b := hν
  have hs : ∀ n, snum K n = ‖z‖ * √(α' * β') * snum (scalarOp (outgoing k) (sphereArea ca a) (sphereArea cb b)) n := by
    intro n
    change snum (scalarOp (fun x => z * outgoing k x) μ ν) n = _
    rw [hμ', hν']
    exact snum_scalarOp_smul (outgoing k) (measurable_outgoing k) _ _ C hC z α' β' hα' hβ' n
  have h0 := slope_scalar_sphere k hk a b ha hb ca cb hd
  have h1 := slope_const_mul _ _ _ _ (mul_pos (norm_pos_iff.mpr hz) (Real.sqrt_pos.mpr (mul_pos hα' hβ'))) hs h0.1 h0.2
  refine ⟨hh, ?_, h1.1, h1.2, count_of_slope_one _ (snum_antitone K) h1.1 h hh h1.2⟩
  change HasScalarKernel (fun x => z * outgoing k x) (scalarOp (fun x => z * outgoing k x) μ ν)
  rw [hμ', hν']
  haveI : IsFiniteMeasure (ENNReal.ofReal α' • sphereArea ca a) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal β' • sphereArea cb b) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine hasScalarKernel_scalarOp _ ((measurable_const (a := z)).mul (measurable_outgoing k)) (‖z‖ * C) ?_
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [hC] with x hx
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [hx] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg z)

/-- A unitary map has norm at most one. -/
theorem norm_unitary_le_one {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : G ≃ₗᵢ[ℂ] H) : ‖(V : G →L[ℂ] H)‖ ≤ 1 := V.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Unitary maps do not change the singular numbers. -/
theorem snum_unitary {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] (T : E →L[ℂ] F)
    (U : E' ≃ₗᵢ[ℂ] E) (W : F ≃ₗᵢ[ℂ] F') :
    snum ((W : F →L[ℂ] F') ∘L T ∘L (U : E' →L[ℂ] E)) = snum T := by
  funext n
  have h1 := norm_unitary_le_one U
  have h2 := norm_unitary_le_one W
  have h3 := norm_unitary_le_one U.symm
  have h4 := norm_unitary_le_one W.symm
  apply le_antisymm
  · have h0 := snum_nonneg T n
    calc _ ≤ ‖(W : F →L[ℂ] F')‖ * snum T n * ‖(U : E' →L[ℂ] E)‖ := snum_comp_comp_le _ _ _ _
      _ ≤ 1 * snum T n * 1 := by gcongr
      _ = snum T n := by ring
  · set S := (W : F →L[ℂ] F') ∘L T ∘L (U : E' →L[ℂ] E) with hS
    have h : T = (W.symm : F' →L[ℂ] F) ∘L S ∘L (U.symm : E →L[ℂ] E') := by
      ext x; simp [hS]
    have h0 := snum_nonneg S n
    calc snum T n = snum ((W.symm : F' →L[ℂ] F) ∘L S ∘L (U.symm : E →L[ℂ] E')) n := by rw [← h]
      _ ≤ ‖(W.symm : F' →L[ℂ] F)‖ * snum S n * ‖(U.symm : E →L[ℂ] E')‖ := snum_comp_comp_le _ _ _ _
      _ ≤ 1 * snum S n * 1 := by gcongr
      _ = snum S n := by ring

/-- The three laws only depend on the singular numbers. -/
theorem HasSlope.congr_snum {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    {K : E →L[ℂ] F} {K' : E' →L[ℂ] F'} {p : ℕ} (hp : 0 < p) {h : ℝ} (hh : 0 < h) (hs : snum K = snum K') (h' : HasSlope K' p h) :
    HasSlope K p h :=
  hasSlope_of_slope K p hp h hh (by rw [hs]; exact h'.1) (by rw [hs]; exact h'.2.1)

/-- Restriction of the wave form to subspaces of sources and receivers. -/
theorem HasWaveForm.restrict {X Y X' Y' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X'] [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']
    [CompleteSpace Y'] {k d : ℝ} {e p : ℕ} {σ : Fin p → ℂ} {φ : Fin p → X → ℝ → ℝ → ℂ} {ψ : Fin p → Y → ℝ → ℝ → ℂ}
    {K : X →L[ℂ] Y} (h : HasWaveForm k d e p σ φ ψ K) (A : X' →L[ℂ] X) (B : Y' →L[ℂ] Y) :
    HasWaveForm k d e p σ (fun s x => φ s (A x)) (fun s y => ψ s (B y)) (ContinuousLinearMap.adjoint B ∘L K ∘L A) := by
  intro T₀ hT
  obtain ⟨K', hK', hform⟩ := h T₀ hT
  refine ⟨ContinuousLinearMap.adjoint B ∘L K' ∘L A, ?_, fun x y => ?_⟩
  · intro Λ
    have hC : 0 < ‖B‖ * ‖A‖ + 1 := by positivity
    have h2 : Tendsto (fun n : ℕ => Real.exp (-√(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (‖B‖ * ‖A‖ + 1) by positivity))
    filter_upwards [hK' (Λ + 1), h3] with n hn hn3
    have h4 := snum_comp_comp_le (ContinuousLinearMap.adjoint B) K' A n
    rw [LinearIsometryEquiv.norm_map] at h4
    have h5 := snum_nonneg K' n
    calc _ ≤ ‖B‖ * snum K' n * ‖A‖ := h4
      _ = (‖B‖ * ‖A‖) * snum K' n := by ring
      _ ≤ (‖B‖ * ‖A‖ + 1) * Real.exp (-((Λ + 1) * √(n : ℝ))) := by gcongr; linarith
      _ = (‖B‖ * ‖A‖ + 1) * Real.exp (-√(n : ℝ)) * Real.exp (-(Λ * √(n : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (‖B‖ * ‖A‖ + 1) * (1 / (‖B‖ * ‖A‖ + 1)) * Real.exp (-(Λ * √(n : ℝ))) := by gcongr
      _ = Real.exp (-(Λ * √(n : ℝ))) := by field_simp
  · rw [← hform (A x) (B y)]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, map_sub,
      ContinuousLinearMap.adjoint_inner_right]

end MaxwellCapacity
