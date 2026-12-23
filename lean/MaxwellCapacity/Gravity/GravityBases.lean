/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.MobMap
public import MaxwellCapacity.Harmonics.RealHarm

/-! The uniform distributions on the unit sphere and on the unit ball as bases for cell perturbations. -/

@[expose] public section

open MeasureTheory

namespace MaxwellCapacity

/-! ### Moments on the sphere -/

private theorem isProb_sphereMeasure : IsProbabilityMeasure sphereMeasure := ⟨sphereMeasure_univ⟩

private theorem integrable_sphere (f : Space3 → ℝ) (hf : Continuous f) :
    Integrable (fun θ : Metric.sphere (0 : Space3) 1 => f θ) sphereMeasure := by
  haveI := isProb_sphereMeasure
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The powers of a real linear form. -/
private theorem integral_sphere_form_pow (w : Fin 3 → ℝ) (n : ℕ) :
    ∫ θ : Metric.sphere (0 : Space3) 1, (∑ i, w i * (θ : Space3) i) ^ n ∂sphereMeasure =
      if Even n then (∑ i, w i ^ 2) ^ (n / 2) / ((n : ℝ) + 1) else 0 := by
  have h := integral_sphere_cdot_pow (fun i => (w i : ℂ)) n
  have h1 : ∀ θ : Metric.sphere (0 : Space3) 1, cdot (fun i => (w i : ℂ)) (θ : Space3) ^ n =
      (((∑ i, w i * (θ : Space3) i) ^ n : ℝ) : ℂ) := by
    intro θ
    simp [cdot]
  simp_rw [h1] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  split_ifs <;> simp

private theorem sphere_center (i : Fin 3) :
    ∫ θ : Metric.sphere (0 : Space3) 1, (θ : Space3) i ∂sphereMeasure = 0 := by
  have h := integral_sphere_form_pow (Pi.single i 1) 1
  simpa [Pi.single_apply] using h

private theorem sphere_second (i j : Fin 3) :
    ∫ θ : Metric.sphere (0 : Space3) 1, (θ : Space3) i * (θ : Space3) j ∂sphereMeasure = if i = j then 1 / 3 else 0 := by
  have hp := integral_sphere_form_pow (Pi.single i 1 + Pi.single j 1) 2
  have hm := integral_sphere_form_pow (Pi.single i 1 - Pi.single j 1) 2
  have e1 : ∀ θ : Metric.sphere (0 : Space3) 1, ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) k * (θ : Space3) k =
      (θ : Space3) i + (θ : Space3) j := by
    intro θ
    simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have e2 : ∀ θ : Metric.sphere (0 : Space3) 1, ∑ k, (Pi.single i 1 - Pi.single j 1 : Fin 3 → ℝ) k * (θ : Space3) k =
      (θ : Space3) i - (θ : Space3) j := by
    intro θ
    simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
  simp_rw [e1] at hp
  simp_rw [e2] at hm
  have h3 : ∀ θ : Metric.sphere (0 : Space3) 1, (θ : Space3) i * (θ : Space3) j =
      1 / 4 * (((θ : Space3) i + (θ : Space3) j) ^ 2 - ((θ : Space3) i - (θ : Space3) j) ^ 2) := by
    intro θ
    ring
  simp_rw [h3]
  rw [integral_const_mul, integral_sub (integrable_sphere (fun y => (y i + y j) ^ 2) (by fun_prop))
    (integrable_sphere (fun y => (y i - y j) ^ 2) (by fun_prop)), hp, hm]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> norm_num

/-! ### Homogeneous functions on the ball -/

/-- The area of the unit sphere. -/
private noncomputable def kap : ℝ := (volume : Measure Space3).toSphere.real Set.univ

private theorem kap_pos : 0 < kap := by
  unfold kap
  rw [Measure.toSphere_real_apply_univ]
  have h : 0 < (volume : Measure Space3).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h3 : Module.finrank ℝ Space3 = 3 := by simp
  rw [h3]
  positivity

private theorem integral_toSphere (f : Metric.sphere (0 : Space3) 1 → ℝ) :
    ∫ θ, f θ ∂(volume : Measure Space3).toSphere = kap * ∫ θ, f θ ∂sphereMeasure := by
  have h := kap_pos
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
  change _ = kap * kap⁻¹ * _
  rw [mul_inv_cancel₀ h.ne', one_mul]

private theorem integral_radial (l : ℕ) :
    ∫ r : Set.Ioi (0 : ℝ), (if (r : ℝ) ≤ 1 then (r : ℝ) ^ l else 0) ∂Measure.volumeIoiPow 2 = 1 / ((l : ℝ) + 3) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      fun a : ℝ => Real.toNNReal (a ^ 2) • (if a ≤ 1 then a ^ l else 0)]
  have h1 : ∀ a : ℝ, Real.toNNReal (a ^ 2) • (if a ≤ 1 then a ^ l else 0) = (Set.Iic (1 : ℝ)).indicator (fun a => a ^ (l + 2)) a := by
    intro a
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg a)]
    by_cases ha : a ≤ 1
    · simp [ha, pow_add, mul_comm]
    · simp [ha]
  simp_rw [h1]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  push_cast
  simp
  ring

private theorem integral_ball_homog (h : Space3 → ℝ) (l : ℕ) (hh : ∀ r : ℝ, 0 < r → ∀ x, h (r • x) = r ^ l * h x) :
    ∫ y in Metric.closedBall (0 : Space3) 1, h y =
      kap / ((l : ℝ) + 3) * ∫ θ : Metric.sphere (0 : Space3) 1, h θ ∂sphereMeasure := by
  have h3 : Module.finrank ℝ Space3 - 1 = 2 := by simp
  have key := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)
    (fun p : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ) => h p.1 * (if (p.2 : ℝ) ≤ 1 then (p.2 : ℝ) ^ l else 0))
  rw [h3] at key
  calc ∫ y in Metric.closedBall (0 : Space3) 1, h y
      = ∫ y, (Metric.closedBall (0 : Space3) 1).indicator h y := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ y in ({0}ᶜ : Set Space3), (Metric.closedBall (0 : Space3) 1).indicator h y := by rw [restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set Space3), (Metric.closedBall (0 : Space3) 1).indicator h (x : Space3)
          ∂((volume : Measure Space3).comap Subtype.val) :=
        (integral_subtype_comap (measurableSet_singleton _).compl _).symm
    _ = ∫ p : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ), h p.1 * (if (p.2 : ℝ) ≤ 1 then (p.2 : ℝ) ^ l else 0)
          ∂((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) key
        have hx : 0 < ‖(x : Space3)‖ := norm_pos_iff.2 x.2
        have hx1 : (x : Space3) = ‖(x : Space3)‖ • (‖(x : Space3)‖⁻¹ • (x : Space3)) := by
          rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
        have hx2 : h x = ‖(x : Space3)‖ ^ l * h (‖(x : Space3)‖⁻¹ • (x : Space3)) := by
          rw [← hh _ hx, ← hx1]
        by_cases hb : ‖(x : Space3)‖ ≤ 1
        · simp [Set.indicator, hb, hx2, mul_comm]
        · simp [Set.indicator, hb]
    _ = _ := by
        rw [integral_prod_mul (fun θ : Metric.sphere (0 : Space3) 1 => h θ)
          (fun r : Set.Ioi (0 : ℝ) => if (r : ℝ) ≤ 1 then (r : ℝ) ^ l else 0), integral_radial, integral_toSphere]
        ring

/-! ### Weights of cells -/

open Classical in
/-- The weight `c(y)^k` on the points of the ball that `mob s` sends to `Q`. -/
private noncomputable def cellWeight (s : ℝ) (k : ℕ) (Q : Set Space3) (y : Space3) : ℝ :=
  if ‖y‖ ≤ 1 ∧ mob s y ∈ Q then mobFactor s y ^ k else 0

private theorem mobFactor_nonneg {s : ℝ} (hs : 0 < s) (y : Space3) : 0 ≤ mobFactor s y := by
  unfold mobFactor
  positivity

private theorem measurable_cellWeight (s : ℝ) (k : ℕ) {Q : Set Space3} (hQ : MeasurableSet Q) :
    Measurable (cellWeight s k Q) := by
  unfold cellWeight
  refine Measurable.ite ?_ ((measurable_mobFactor s).pow_const k) measurable_const
  exact (measurableSet_le measurable_norm measurable_const).inter (measurable_mob s hQ)

private theorem cellWeight_nonneg {s : ℝ} (hs : 0 < s) (k : ℕ) (Q : Set Space3) (y : Space3) : 0 ≤ cellWeight s k Q y := by
  unfold cellWeight
  split_ifs
  · exact pow_nonneg (mobFactor_nonneg hs y) k
  · exact le_rfl

private theorem sum_cellWeight_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (k : ℕ) {N : ℕ} (Q : Fin N → Set Space3)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (y : Space3) :
    ∑ i, cellWeight s k (Q i) y ≤ √((1 + s) / (1 - s)) ^ k := by
  by_cases h : ∃ i, ‖y‖ ≤ 1 ∧ mob s y ∈ Q i
  · obtain ⟨i, hy, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · unfold cellWeight
      rw [if_pos ⟨hy, hi⟩]
      exact pow_le_pow_left₀ (mobFactor_nonneg hs y) (mobFactor_bounds hs hs1 y hy).2 k
    · intro j _ hj
      unfold cellWeight
      exact if_neg fun hc => Set.disjoint_left.1 (hQ j i hj) hc.2 hi
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · have h0 : ∀ i, cellWeight s k (Q i) y = 0 := by
      intro i
      unfold cellWeight
      exact if_neg fun hc => h ⟨i, hc⟩
    simp only [h0, Finset.sum_const_zero]
    positivity

private theorem cellWeight_mul {s : ℝ} (k : ℕ) (Q : Set Space3) (f : Space3 → ℝ) (y : Space3) (hy : ‖y‖ ≤ 1) :
    cellWeight s k Q y * (mobFactor s y * f (mob s y)) = mobFactor s y ^ (k + 1) * Q.indicator f (mob s y) := by
  unfold cellWeight
  by_cases h : mob s y ∈ Q
  · rw [if_pos ⟨hy, h⟩, Set.indicator_of_mem h]
    ring
  · rw [if_neg fun hc => h hc.2, Set.indicator_of_notMem h]
    ring

private theorem indicator_sharm_bound (j : ℕ) (Q : Set Space3) :
    ∃ C, ∀ y : Space3, ‖y‖ ≤ 1 → |Q.indicator (sharm j) y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn (continuous_sharm j).continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have h1 : ‖sharm j y‖ ≤ C := hC y (by simpa using hy)
  exact (norm_indicator_le_norm_self (sharm j) y).trans h1

/-- The points of space over a subset of the sphere. -/
private theorem measurableSet_coe {ω : Set (Metric.sphere (0 : Space3) 1)} (hω : MeasurableSet ω) :
    MeasurableSet ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω) :=
  (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).measurableSet_image.2 hω

private theorem disjoint_coe {ω ω' : Set (Metric.sphere (0 : Space3) 1)} (h : Disjoint ω ω') :
    Disjoint ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω)
      ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω') :=
  (Set.disjoint_image_iff Subtype.val_injective).2 h

private theorem integral_indicator_coe {ω : Set (Metric.sphere (0 : Space3) 1)} (hω : MeasurableSet ω) (f : Space3 → ℝ) :
    ∫ θ : Metric.sphere (0 : Space3) 1,
      ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω).indicator f (θ : Space3) ∂sphereMeasure =
      ∫ θ in ω, f (θ : Space3) ∂sphereMeasure := by
  rw [← integral_indicator hω]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  by_cases h : θ ∈ ω
  · have h' : (θ : Space3) ∈ (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω := ⟨θ, h, rfl⟩
    simp only [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : (θ : Space3) ∉ (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω := by
      rintro ⟨θ', h1, h2⟩
      exact h (Subtype.val_injective h2 ▸ h1)
    simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-! ### The two bases -/

theorem isBase_sphere (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    IsBase s 0 (sphereMeasure.map fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) := by
  haveI := isProb_sphereMeasure
  have hemb : MeasurableEmbedding (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  haveI hprob : IsProbabilityMeasure (sphereMeasure.map fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) :=
    (Measure.isProbabilityMeasure_map_iff hemb.measurable.aemeasurable).2 inferInstance
  refine ⟨inferInstance, ?_, ?_, ?_, ⟨1 / 3, by norm_num, ?_⟩, ?_⟩
  · rw [hemb.map_apply]
    convert measure_empty (μ := sphereMeasure)
    ext θ
    simp
  · simp
  · intro i
    rw [hemb.integral_map]
    exact sphere_center i
  · intro i j
    rw [hemb.integral_map]
    exact sphere_second i j
  · refine ⟨√((1 + s) / (1 - s)) ^ 3, 1, fun _ => 1, one_pos, fun j => by simp, ?_⟩
    intro N ω hω hd
    refine ⟨fun i => cellWeight s 3 ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω i),
      fun i => measurable_cellWeight s 3 (measurableSet_coe (hω i)), fun i y => cellWeight_nonneg hs 3 _ y,
      fun y => sum_cellWeight_le hs hs1 3 _ (fun i j hij => disjoint_coe (hd i j hij)) y, ?_⟩
    intro i j
    rw [hemb.integral_map, one_mul, ← integral_indicator_coe (hω i),
      ← integral_mob_sphere hs hs1 _ ((continuous_sharm j).measurable.indicator (measurableSet_coe (hω i)))
        (indicator_sharm_bound j _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    exact cellWeight_mul 3 _ (sharm j) θ (by simp)

/-- The cone over a subset of the sphere. -/
private def coneOver (ω : Set (Metric.sphere (0 : Space3) 1)) : Set Space3 :=
  (fun y : Space3 => ‖y‖⁻¹ • y) ⁻¹' ((fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω)

private theorem measurableSet_coneOver {ω : Set (Metric.sphere (0 : Space3) 1)} (hω : MeasurableSet ω) :
    MeasurableSet (coneOver ω) :=
  (measurable_norm.inv.smul measurable_id) (measurableSet_coe hω)

private theorem smul_mem_coneOver {ω : Set (Metric.sphere (0 : Space3) 1)} {r : ℝ} (hr : 0 < r) (x : Space3) :
    r • x ∈ coneOver ω ↔ x ∈ coneOver ω := by
  have h : ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  simp only [coneOver, Set.mem_preimage, h]

private theorem coe_mem_coneOver {ω : Set (Metric.sphere (0 : Space3) 1)} (θ : Metric.sphere (0 : Space3) 1) :
    (θ : Space3) ∈ coneOver ω ↔ (θ : Space3) ∈ (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)) '' ω := by
  have h : ‖(θ : Space3)‖ = 1 := by simp
  simp only [coneOver, Set.mem_preimage, h, inv_one, one_smul]

private theorem integral_ball_coneOver {ω : Set (Metric.sphere (0 : Space3) 1)} (hω : MeasurableSet ω) (j : ℕ) :
    ∫ y in Metric.closedBall (0 : Space3) 1, (coneOver ω).indicator (sharm j) y =
      kap / ((Nat.sqrt j : ℝ) + 3) * ∫ θ in ω, sharm j (θ : Space3) ∂sphereMeasure := by
  rw [integral_ball_homog _ (Nat.sqrt j), ← integral_indicator_coe hω]
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases h : (θ : Space3) ∈ coneOver ω
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem ((coe_mem_coneOver θ).1 h)]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h ((coe_mem_coneOver θ).2 hc)]
  · intro r hr x
    by_cases h : x ∈ coneOver ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((smul_mem_coneOver hr x).2 h), sharm_smul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h ((smul_mem_coneOver hr x).1 hc), mul_zero]

theorem isBase_ball (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    IsBase s 1 ((volume : Measure Space3).restrict (Metric.closedBall 0 1)) := by
  have hk := kap_pos
  refine ⟨⟨?_⟩, ?_, ?_, ?_, ⟨kap / 15, by positivity, ?_⟩, ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  · rw [Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty]
  · rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  · intro i
    rw [integral_ball_homog (fun y => y i) 1 (fun r _ x => by simp), sphere_center, mul_zero]
  · intro i j
    rw [integral_ball_homog (fun y => y i * y j) 2 (fun r _ x => by simp; ring), sphere_second]
    split_ifs
    · push_cast
      ring
    · simp
  · refine ⟨√((1 + s) / (1 - s)) ^ 5, kap / 3, fun j => kap / ((Nat.sqrt j : ℝ) + 3), by positivity, ?_, ?_⟩
    · intro j
      have hl : (0 : ℝ) ≤ Nat.sqrt j := Nat.cast_nonneg _
      rw [pow_one, div_div]
      exact div_le_div_of_nonneg_left hk.le (by positivity) (by linarith)
    intro N ω hω hd
    refine ⟨fun i => cellWeight s 5 (coneOver (ω i)),
      fun i => measurable_cellWeight s 5 (measurableSet_coneOver (hω i)), fun i y => cellWeight_nonneg hs 5 _ y,
      fun y => sum_cellWeight_le hs hs1 5 _ (fun i j hij => (disjoint_coe (hd i j hij)).preimage _) y, ?_⟩
    intro i j
    rw [← integral_ball_coneOver (hω i),
      ← integral_mob_ball hs hs1 _ ((continuous_sharm j).measurable.indicator (measurableSet_coneOver (hω i)))
        (indicator_sharm_bound j _)]
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    exact cellWeight_mul 5 _ (sharm j) y (by simpa using hy)

end MaxwellCapacity
