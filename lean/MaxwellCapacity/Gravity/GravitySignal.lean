/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.SignalOp
public import MaxwellCapacity.Harmonics.RealHarm

/-! The signal of a mass distribution on the receiving sphere, as an operator applied to its moments. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MaxwellCapacity

/-! ### The area measure in terms of the normalized measure of the unit sphere -/

/-- The parametrization of the sphere with center `c` and radius `b` by the unit sphere. -/
private noncomputable def emb (c : Space3) (b : ℝ) (θ : Metric.sphere (0 : Space3) 1) : Space3 := c + b • (θ : Space3)

private lemma toSphere_univ_eq : (volume : Measure Space3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three, finrank_euclideanSpace_fin,
    ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

private lemma isProb_sphere : IsProbabilityMeasure sphereMeasure := ⟨by
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul, toSphere_univ_eq, ENNReal.inv_mul_cancel]
  · simp [Real.pi_pos]
  · exact ENNReal.ofReal_ne_top⟩

attribute [local instance] isProb_sphere

private lemma toSphere_eq : (volume : Measure Space3).toSphere = ENNReal.ofReal (4 * Real.pi) • sphereMeasure := by
  rw [sphereMeasure, toSphere_univ_eq, smul_smul, ENNReal.mul_inv_cancel, one_smul]
  · simp [Real.pi_pos]
  · exact ENNReal.ofReal_ne_top

private lemma continuous_emb (c : Space3) (b : ℝ) : Continuous (emb c b) := by
  unfold emb
  fun_prop

private lemma area_eq (c : Space3) (b : ℝ) :
    sphereArea c b = ENNReal.ofReal (4 * Real.pi * b ^ 2) • sphereMeasure.map (emb c b) := by
  have h : sphereArea c b = ENNReal.ofReal (b ^ 2) • (volume : Measure Space3).toSphere.map (emb c b) := rfl
  rw [h, toSphere_eq, Measure.map_smul _ (continuous_emb c b).measurable.aemeasurable, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (b ^ 2)]

private lemma measurableEmbedding_emb (c : Space3) (b : ℝ) (hb : 0 < b) : MeasurableEmbedding (emb c b) := by
  have h2 : Function.Injective (emb c b) := by
    intro θ θ' h
    have h' : b • (θ : Space3) = b • (θ' : Space3) := add_left_cancel h
    exact Subtype.ext (smul_right_injective Space3 hb.ne' h')
  exact ((continuous_emb c b).isClosedEmbedding h2).measurableEmbedding

private lemma ae_area (c : Space3) (b : ℝ) (hb : 0 < b) {p : Space3 → Prop} :
    (∀ᵐ x ∂sphereArea c b, p x) ↔ ∀ᵐ θ ∂sphereMeasure, p (emb c b θ) := by
  have h : ENNReal.ofReal (4 * Real.pi * b ^ 2) ≠ 0 := by
    have : 0 < 4 * Real.pi * b ^ 2 := by positivity
    simpa using this
  rw [area_eq, Measure.ae_ennreal_smul_measure_iff h, (measurableEmbedding_emb c b hb).ae_map_iff]

private lemma integral_area (c : Space3) (b : ℝ) (hb : 0 < b) (f : Space3 → ℝ) :
    ∫ x, f x ∂sphereArea c b = 4 * Real.pi * b ^ 2 * ∫ θ, f (emb c b θ) ∂sphereMeasure := by
  rw [area_eq, integral_smul_measure, (measurableEmbedding_emb c b hb).integral_map,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma isFinite_area (c : Space3) (b : ℝ) : IsFiniteMeasure (sphereArea c b) := by
  rw [area_eq]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

attribute [local instance] isFinite_area

private lemma memLp_comp_emb (c : Space3) (b : ℝ) (hb : 0 < b) {f : Space3 → ℝ} (hf : MemLp f 2 (sphereArea c b)) :
    MemLp (fun θ => f (emb c b θ)) 2 sphereMeasure := by
  have h0 : 0 < 4 * Real.pi * b ^ 2 := by positivity
  have h1 : sphereMeasure.map (emb c b) = (ENNReal.ofReal (4 * Real.pi * b ^ 2))⁻¹ • sphereArea c b := by
    rw [area_eq, smul_smul, ENNReal.inv_mul_cancel (by simpa using h0) ENNReal.ofReal_ne_top, one_smul]
  have h2 : MemLp f 2 (sphereMeasure.map (emb c b)) := by
    rw [h1]
    exact hf.smul_measure (ENNReal.inv_ne_top.2 (by simpa using h0))
  exact (measurableEmbedding_emb c b hb).memLp_map_measure_iff.1 h2

/-! ### The basis of the receiving sphere -/

private noncomputable def rfun (c : Space3) (b : ℝ) (j : ℕ) (x : Space3) : ℝ :=
  (√(4 * Real.pi) * b)⁻¹ * sharm j (b⁻¹ • (x - c))

private lemma rfun_emb (c : Space3) (b : ℝ) (hb : 0 < b) (j : ℕ) (θ : Metric.sphere (0 : Space3) 1) :
    rfun c b j (emb c b θ) = (√(4 * Real.pi) * b)⁻¹ * sharm j (θ : Space3) := by
  rw [rfun, emb, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

private lemma rfun_memLp (c : Space3) (b : ℝ) (hb : 0 < b) (j : ℕ) : MemLp (rfun c b j) 2 (sphereArea c b) := by
  have h1 : Continuous (rfun c b j) := by
    unfold rfun
    exact continuous_const.mul ((continuous_sharm j).comp (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (h1.comp (continuous_emb c b)).continuousOn
  refine MemLp.of_bound h1.aestronglyMeasurable C ?_
  rw [ae_area c b hb]
  exact Filter.Eventually.of_forall fun θ => hC θ (Set.mem_univ _)

private noncomputable def rvec (c : Space3) (b : ℝ) (hb : 0 < b) (j : ℕ) : Lp ℝ 2 (sphereArea c b) :=
  (rfun_memLp c b hb j).toLp

private lemma rvec_ae (c : Space3) (b : ℝ) (hb : 0 < b) (j : ℕ) : rvec c b hb j =ᵐ[sphereArea c b] rfun c b j :=
  (rfun_memLp c b hb j).coeFn_toLp

private lemma inner_rfun (c : Space3) (b : ℝ) (hb : 0 < b) (j : ℕ) (f : Lp ℝ 2 (sphereArea c b)) :
    ⟪rvec c b hb j, f⟫_ℝ =
      √(4 * Real.pi) * b * ∫ θ : Metric.sphere (0 : Space3) 1, sharm j (θ : Space3) * f (emb c b θ) ∂sphereMeasure := by
  have h1 : ⟪rvec c b hb j, f⟫_ℝ = ∫ x, rfun c b j x * f x ∂sphereArea c b := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rvec_ae c b hb j] with x hx
    rw [hx]
    simp [mul_comm]
  have hk : 0 < √(4 * Real.pi) * b := by positivity
  rw [h1, integral_area c b hb]
  simp only [rfun_emb c b hb, mul_assoc (√(4 * Real.pi) * b)⁻¹]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  rw [mul_inv_eq_iff_eq_mul₀ hk.ne', mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), sq]

private lemma orthonormal_rfun (c : Space3) (b : ℝ) (hb : 0 < b) :
    Orthonormal ℝ (rvec c b hb) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_rfun c b hb]
  have h1 : ∀ᵐ θ ∂sphereMeasure, rvec c b hb j (emb c b θ) = rfun c b j (emb c b θ) :=
    (ae_area c b hb).1 (rvec_ae c b hb j)
  have h2 : ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * rvec c b hb j (emb c b θ) ∂sphereMeasure =
      ∫ θ : Metric.sphere (0 : Space3) 1, (√(4 * Real.pi) * b)⁻¹ * (sharm i (θ : Space3) * sharm j (θ : Space3)) ∂sphereMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with θ hθ
    rw [hθ, rfun_emb c b hb]
    ring
  have hk : 0 < √(4 * Real.pi) * b := by positivity
  rw [h2, integral_const_mul, sharm_orthonormal, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

private lemma total_rfun (c : Space3) (b : ℝ) (hb : 0 < b) :
    (Submodule.span ℝ (Set.range (rvec c b hb)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hk : 0 < √(4 * Real.pi) * b := by positivity
  have h1 : ∀ j, ∫ θ : Metric.sphere (0 : Space3) 1, sharm j (θ : Space3) * f (emb c b θ) ∂sphereMeasure = 0 := by
    intro j
    have h2 := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [inner_rfun c b hb] at h2
    exact (mul_eq_zero.1 h2).resolve_left hk.ne'
  have hm := memLp_comp_emb c b hb (Lp.memLp f)
  have h3 : hm.toLp = 0 := by
    refine sharm_total _ fun j => ?_
    rw [← h1 j]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with θ hθ
    rw [hθ]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine (ae_area c b hb).2 ?_
  filter_upwards [hm.coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.1 h3] with θ h4 h5
  rw [← h4, h5]
  rfl

/-- The harmonics on the sphere with center `c` and radius `b`, normalized, are an orthonormal basis. -/
theorem exists_receiver_basis (c : Space3) (b : ℝ) (hb : 0 < b) :
    ∃ U : Seq2 ≃ₗᵢ[ℝ] Lp ℝ 2 (sphereArea c b), ∀ (f : Lp ℝ 2 (sphereArea c b)) (j : ℕ),
      U.symm f j = √(4 * Real.pi) * b * ∫ θ : Metric.sphere (0 : Space3) 1, sharm j (θ : Space3) * f (c + b • (θ : Space3)) ∂sphereMeasure := by
  refine ⟨(HilbertBasis.mkOfOrthogonalEqBot (orthonormal_rfun c b hb) (total_rfun c b hb)).repr.symm, fun f j => ?_⟩
  rw [LinearIsometryEquiv.symm_symm, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot, inner_rfun c b hb]
  rfl

/-! ### The kernel -/

private noncomputable def ker (c : Space3) (b : ℝ) (x y : Space3) : ℝ := ⟪y - x, b⁻¹ • (x - c)⟫_ℝ / ‖y - x‖ ^ 3

private lemma measurable_ker (c : Space3) (b : ℝ) : Measurable (Function.uncurry (ker c b)) := by
  show Measurable fun p : Space3 × Space3 => ⟪p.2 - p.1, b⁻¹ • (p.1 - c)⟫_ℝ / ‖p.2 - p.1‖ ^ 3
  fun_prop

private lemma ker_emb (c : Space3) (b : ℝ) (hb : 0 < b) (θ : Metric.sphere (0 : Space3) 1) (y : Space3) :
    ker c b (emb c b θ) y = ⟪y - emb c b θ, (θ : Space3)⟫_ℝ / ‖y - emb c b θ‖ ^ 3 := by
  have h : b⁻¹ • (emb c b θ - c) = (θ : Space3) := by
    rw [emb, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  rw [ker, h]

private lemma norm_axis3 : ‖axis3‖ = 1 := by simp [axis3]

private lemma ker_bound (a b d : ℝ) (hb : 0 < b) (hd : a + b < d) (θ : Metric.sphere (0 : Space3) 1) (y : Space3)
    (hy : ‖y‖ ≤ a) : ‖ker (d • axis3) b (emb (d • axis3) b θ) y‖ ≤ ((d - a - b) ^ 2)⁻¹ := by
  have hθ : ‖(θ : Space3)‖ = 1 := by simpa using θ.2
  have ha : 0 ≤ a := (norm_nonneg y).trans hy
  have hdn : ‖d • axis3‖ = d := by rw [norm_smul, norm_axis3, mul_one, Real.norm_of_nonneg (by linarith)]
  have hbn : ‖b • (θ : Space3)‖ = b := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hb.le]
  have h1 : d - a - b ≤ ‖y - emb (d • axis3) b θ‖ := by
    have h2 : d • axis3 = (y - b • (θ : Space3)) - (y - emb (d • axis3) b θ) := by
      rw [emb]
      abel
    have h3 : ‖d • axis3‖ ≤ ‖y‖ + ‖b • (θ : Space3)‖ + ‖y - emb (d • axis3) b θ‖ := by
      conv_lhs => rw [h2]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    rw [hdn, hbn] at h3
    linarith
  rw [ker_emb _ _ hb]
  set r := ‖y - emb (d • axis3) b θ‖ with hr
  have hδ : 0 < d - a - b := by linarith
  have hr0 : 0 < r := hδ.trans_le h1
  have h4 : ‖⟪y - emb (d • axis3) b θ, (θ : Space3)⟫_ℝ‖ ≤ r := by
    have := norm_inner_le_norm (𝕜 := ℝ) (y - emb (d • axis3) b θ) (θ : Space3)
    rwa [hθ, mul_one] at this
  rw [norm_div, norm_pow, Real.norm_of_nonneg hr0.le]
  calc _ ≤ r / r ^ 3 := by gcongr
    _ = (r ^ 2)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

private lemma ae_ball {a : ℝ} {μ : Measure Space3} (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) : ∀ᵐ y ∂μ, ‖y‖ ≤ a := by
  have h : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := mem_ae_iff.2 hμ
  filter_upwards [h] with y hy
  simpa using hy

private lemma accelClass_ae {c : Space3} {b : ℝ} {μ : Measure Space3}
    (h : MemLp (normalAcceleration c b μ) 2 (sphereArea c b)) :
    accelClass c b μ =ᵐ[sphereArea c b] normalAcceleration c b μ := by
  unfold accelClass
  split_ifs with h'
  · exact h'.coeFn_toLp
  · exact absurd h h'

section
variable (a b d : ℝ)

theorem memLp_normalAcceleration (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) : MemLp (normalAcceleration (d • axis3) b μ) 2 (sphereArea (d • axis3) b) := by
  have hm : StronglyMeasurable (normalAcceleration (d • axis3) b μ) :=
    (measurable_ker (d • axis3) b).stronglyMeasurable.integral_prod_right (ν := μ)
  refine MemLp.of_bound hm.aestronglyMeasurable (((d - a - b) ^ 2)⁻¹ * μ.real Set.univ) ?_
  rw [ae_area _ _ hb]
  refine Filter.Eventually.of_forall fun θ => ?_
  refine norm_integral_le_of_norm_le_const (f := ker (d • axis3) b (emb (d • axis3) b θ)) ?_
  filter_upwards [ae_ball hμ] with y hy using ker_bound a b d hb hd θ y hy

private lemma integrable_ker_mul (hb : 0 < b) (hd : a + b < d) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (g : Space3 → ℝ) (hg : Integrable g (sphereArea (d • axis3) b)) :
    Integrable (Function.uncurry fun x y => g x * ker (d • axis3) b x y) ((sphereArea (d • axis3) b).prod μ) := by
  have h1 : ∀ᵐ x ∂sphereArea (d • axis3) b, ∀ y, ‖y‖ ≤ a → ‖ker (d • axis3) b x y‖ ≤ ((d - a - b) ^ 2)⁻¹ :=
    (ae_area _ _ hb).2 (Filter.Eventually.of_forall fun θ y hy => ker_bound a b d hb hd θ y hy)
  have h2 : ∀ᵐ p ∂(sphereArea (d • axis3) b).prod μ, ‖Function.uncurry (ker (d • axis3) b) p‖ ≤ ((d - a - b) ^ 2)⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae (ae_ball hμ)] with p h3 h4
    exact h3 _ h4
  refine ((hg.comp_fst μ).bdd_mul (measurable_ker (d • axis3) b).aestronglyMeasurable h2).congr ?_
  exact Filter.Eventually.of_forall fun p => mul_comm _ _

theorem exists_measurable_reading (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (g : Lp ℝ 2 (sphereArea (d • axis3) b)) :
    ∃ A : Measure Space3 → ℝ, Measurable A ∧ ∀ μ : Measure Space3, IsFiniteMeasure μ → μ (Metric.closedBall 0 a)ᶜ = 0 →
      ⟪g, accelClass (d • axis3) b μ⟫_ℝ = A μ := by
  let F : Space3 → ℝ := fun y => ∫ x, g x * ker (d • axis3) b x y ∂sphereArea (d • axis3) b
  have hF : StronglyMeasurable F := by
    have h1 : StronglyMeasurable (Function.uncurry fun y x => g x * ker (d • axis3) b x y) :=
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd).mul
        ((measurable_ker (d • axis3) b).comp measurable_swap).stronglyMeasurable
    exact h1.integral_prod_right
  refine ⟨fun μ => (∫⁻ y, .ofReal (F y) ∂μ).toReal - (∫⁻ y, .ofReal (-F y) ∂μ).toReal, ?_, ?_⟩
  · exact (Measure.measurable_lintegral hF.measurable.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hF.measurable.neg.ennreal_ofReal).ennreal_toReal
  · intro μ hfin hμ
    have hmem := memLp_normalAcceleration a b d ha hb hd μ hμ
    have hint := integrable_ker_mul a b d hb hd μ hμ g ((Lp.memLp g).integrable (by norm_num))
    have hFi : Integrable F μ := hint.integral_prod_right
    show _ = (∫⁻ y, .ofReal (F y) ∂μ).toReal - (∫⁻ y, .ofReal (-F y) ∂μ).toReal
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi]
    calc ⟪g, accelClass (d • axis3) b μ⟫_ℝ = ∫ x, g x * normalAcceleration (d • axis3) b μ x ∂sphereArea (d • axis3) b := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [accelClass_ae hmem] with x hx
          rw [hx]
          simp [mul_comm]
      _ = ∫ x, ∫ y, g x * ker (d • axis3) b x y ∂μ ∂sphereArea (d • axis3) b := by
          congr 1
          ext x
          rw [integral_const_mul]
          rfl
      _ = ∫ y, F y ∂μ := integral_integral_swap hint
end

/-! ### The moments of one degree -/

private noncomputable def mfun (s : ℝ) (j : ℕ) (y : Space3) : ℝ := mobFactor s y * sharm j (mob s y)

private lemma measurable_mfun (s : ℝ) (j : ℕ) : Measurable (mfun s j) :=
  (measurable_mobFactor s).mul ((continuous_sharm j).measurable.comp (measurable_mob s))

private lemma sum_sq_mfun {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) (l : ℕ) :
    ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), mfun s j y ^ 2 ≤ (1 + s) / (1 - s) * (2 * l + 1) := by
  obtain ⟨h1, h2⟩ := mobFactor_bounds hs hs1 y hy
  have h3 : 0 ≤ (1 + s) / (1 - s) := div_nonneg (by linarith) (by linarith)
  have h4 : mobFactor s y ^ 2 ≤ (1 + s) / (1 - s) := by
    rw [← Real.sq_sqrt h3]
    exact pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans h1) h2 2
  calc _ = mobFactor s y ^ 2 * ((2 * l + 1) * ‖mob s y‖ ^ (2 * l)) := by
        rw [← sum_sq_sharm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mfun, mul_pow]
    _ ≤ (1 + s) / (1 - s) * ((2 * l + 1) * 1) := by
        have h5 : ‖mob s y‖ ^ (2 * l) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_mob_le hs hs1 y hy)
        gcongr
    _ = _ := by rw [mul_one]

private lemma mfun_sq_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    mfun s j y ^ 2 ≤ (1 + s) / (1 - s) * (2 * Nat.sqrt j + 1) := by
  refine le_trans ?_ (sum_sq_mfun hs hs1 y hy (Nat.sqrt j))
  refine Finset.single_le_sum (f := fun j => mfun s j y ^ 2) (fun i _ => sq_nonneg _) ?_
  rw [Finset.mem_Ico]
  exact ⟨Nat.sqrt_le' j, Nat.lt_succ_sqrt' j⟩

private lemma norm_inv_smul_le {a : ℝ} (ha : 0 < a) {y : Space3} (hy : ‖y‖ ≤ a) : ‖a⁻¹ • y‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha, mul_one]
  exact hy

private lemma sq_integral_le {μ : Measure Space3} [IsFiniteMeasure μ] {f : Space3 → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y ^ 2) μ) : (∫ y, f y ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ y, f y ^ 2 ∂μ := by
  set m := μ.real Set.univ with hm
  set I := ∫ y, f y ∂μ with hI
  have hm0 : 0 ≤ m := measureReal_nonneg
  rcases hm0.eq_or_lt with h0 | h0
  · have h1 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff).1 h0.symm
    have h2 : I = 0 := by rw [hI, h1, integral_zero_measure]
    rw [h2, ← h0]
    simp
  · have h1 : 0 ≤ ∫ y, (I - m * f y) ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
    have h2 : ∫ y, (I - m * f y) ^ 2 ∂μ = m * I ^ 2 - 2 * I * m * I + m ^ 2 * ∫ y, f y ^ 2 ∂μ := by
      have h3 : (fun y => (I - m * f y) ^ 2) = fun y => (I ^ 2 - 2 * I * m * f y) + m ^ 2 * f y ^ 2 := by
        ext y
        ring
      have h5 : ∫ y, ((I ^ 2 - 2 * I * m * f y) + m ^ 2 * f y ^ 2) ∂μ =
          ∫ y, (I ^ 2 - 2 * I * m * f y) ∂μ + ∫ y, m ^ 2 * f y ^ 2 ∂μ :=
        integral_add ((integrable_const _).sub (hf.const_mul _)) (hf2.const_mul _)
      have h6 : ∫ y, (I ^ 2 - 2 * I * m * f y) ∂μ = ∫ _, I ^ 2 ∂μ - ∫ y, 2 * I * m * f y ∂μ :=
        integral_sub (integrable_const _) (hf.const_mul _)
      rw [h3, h5, h6, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
    rw [h2] at h1
    have h4 : 0 ≤ m * (m * ∫ y, f y ^ 2 ∂μ - I ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h4 h0]

private lemma ae_mfun_sq_le {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) {μ : Measure Space3}
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (j : ℕ) :
    ∀ᵐ y ∂μ, mfun s j (a⁻¹ • y) ^ 2 ≤ (1 + s) / (1 - s) * (2 * Nat.sqrt j + 1) := by
  filter_upwards [ae_ball hμ] with y hy using mfun_sq_le hs hs1 _ (norm_inv_smul_le ha hy) j

private lemma measurable_mfun_smul (s a : ℝ) (j : ℕ) : Measurable fun y : Space3 => mfun s j (a⁻¹ • y) :=
  (measurable_mfun s j).comp (measurable_const_smul a⁻¹)

private lemma integrable_mfun {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) {μ : Measure Space3} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (j : ℕ) : Integrable (fun y => mfun s j (a⁻¹ • y)) μ := by
  refine Integrable.of_bound (measurable_mfun_smul s a j).aestronglyMeasurable
    √((1 + s) / (1 - s) * (2 * Nat.sqrt j + 1)) ?_
  filter_upwards [ae_mfun_sq_le hs hs1 ha hμ j] with y hy
  exact Real.abs_le_sqrt hy

private lemma integrable_mfun_sq {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) {μ : Measure Space3} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (j : ℕ) : Integrable (fun y => mfun s j (a⁻¹ • y) ^ 2) μ := by
  refine Integrable.of_bound ((measurable_mfun_smul s a j).pow_const 2).aestronglyMeasurable
    ((1 + s) / (1 - s) * (2 * Nat.sqrt j + 1)) ?_
  filter_upwards [ae_mfun_sq_le hs hs1 ha hμ j] with y hy
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- The moments of one degree. -/
theorem sum_sq_sourceMoment_le (s a M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ μ : Measure Space3, μ (Metric.closedBall 0 a)ᶜ = 0 → μ Set.univ ≤ ENNReal.ofReal M →
      ∀ l : ℕ, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), sourceMoment s a μ j ^ 2 ≤ C * (l + 1) := by
  refine ⟨M * ((1 + s) / (1 - s) * 2 * M), fun μ hμ hμM l => ?_⟩
  haveI : IsFiniteMeasure μ := ⟨hμM.trans_lt ENNReal.ofReal_lt_top⟩
  have hK : 0 ≤ (1 + s) / (1 - s) := div_nonneg (by linarith) (by linarith)
  have hm : μ.real Set.univ ≤ M := ENNReal.toReal_le_of_le_ofReal hM hμM
  have hm0 : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have h1 : ∫ y, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), mfun s j (a⁻¹ • y) ^ 2 ∂μ ≤
      (1 + s) / (1 - s) * (2 * l + 1) * μ.real Set.univ := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
    filter_upwards [ae_ball hμ] with y hy
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact sum_sq_mfun hs hs1 _ (norm_inv_smul_le ha hy) l
  calc ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), sourceMoment s a μ j ^ 2
      ≤ ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), μ.real Set.univ * ∫ y, mfun s j (a⁻¹ • y) ^ 2 ∂μ :=
        Finset.sum_le_sum fun j _ => sq_integral_le (integrable_mfun hs hs1 ha hμ j) (integrable_mfun_sq hs hs1 ha hμ j)
    _ = μ.real Set.univ * ∫ y, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), mfun s j (a⁻¹ • y) ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun j _ => integrable_mfun_sq hs hs1 ha hμ j, Finset.mul_sum]
    _ ≤ M * ((1 + s) / (1 - s) * (2 * l + 1) * M) := by
        refine mul_le_mul hm (h1.trans (by gcongr)) (integral_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _) hM
    _ ≤ M * ((1 + s) / (1 - s) * (2 * (l + 1)) * M) := by
        gcongr
        linarith
    _ = _ := by ring

/-! ### The signal -/

private lemma summable_sqrt_exp {h : ℝ} (hh : 0 < h) :
    Summable fun j : ℕ => Real.exp (-(h * Nat.sqrt j)) * (2 * Nat.sqrt j + 1) := by
  have h1 : Summable fun j : ℕ => 240 * Real.exp h / h ^ 5 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Nat.sqrt j : ℝ) + 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
    have h3 : j + 1 ≤ (Nat.sqrt j + 1) ^ 2 := Nat.lt_succ_sqrt' j
    rw [ht]
    exact_mod_cast h3
  have h3 : (h * t) ^ 5 / 120 ≤ Real.exp (h * t) := by
    have h4 := Real.pow_div_factorial_le_exp (h * t) (by positivity) 5
    have h5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rwa [h5] at h4
  have h4 : Real.exp (-(h * Nat.sqrt j)) = Real.exp h / Real.exp (h * t) := by
    rw [← Real.exp_sub, ht]
    congr 1
    ring
  have h5 : (2 * Nat.sqrt j + 1 : ℝ) ≤ 2 * t := by rw [ht]; linarith
  calc _ = Real.exp h / Real.exp (h * t) * (2 * Nat.sqrt j + 1) := by rw [h4]
    _ ≤ Real.exp h / ((h * t) ^ 5 / 120) * (2 * t) := by gcongr
    _ = 240 * Real.exp h / h ^ 5 * (1 / (t ^ 2) ^ 2) := by
        field_simp <;> ring
    _ ≤ _ := by gcongr

private noncomputable def bnd (h s : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(h * Nat.sqrt j)) * √((1 + s) / (1 - s) * (2 * Nat.sqrt j + 1))

private lemma summable_bnd_sq {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs1 : s < 1) : Summable fun j => bnd h s j ^ 2 := by
  have hK : 0 ≤ (1 + s) / (1 - s) := div_nonneg (by linarith) (by linarith)
  have h1 : (fun j => bnd h s j ^ 2) =
      fun j : ℕ => (1 + s) / (1 - s) * (Real.exp (-(2 * h * Nat.sqrt j)) * (2 * Nat.sqrt j + 1)) := by
    ext j
    have h2 : Real.exp (-(h * Nat.sqrt j)) ^ 2 = Real.exp (-(2 * h * Nat.sqrt j)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [bnd, mul_pow, Real.sq_sqrt (mul_nonneg hK (by positivity)), h2]
    ring
  rw [h1]
  exact (summable_sqrt_exp (by positivity)).mul_left _

private lemma memlp_of_bound {B f : ℕ → ℝ} (hB : Summable fun j => B j ^ 2) (hf : ∀ j, |f j| ≤ B j) :
    Memℓp (E := fun _ : ℕ => ℝ) f 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  exact Summable.of_nonneg_of_le (fun j => by positivity) (fun j => pow_le_pow_left₀ (norm_nonneg _) (hf j) 2) hB

private lemma summable_sq (t : Seq2) : Summable fun j => t j ^ 2 := by
  have h := (lp.memℓp t).summable (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h

private lemma exists_row (T : Seq2 →L[ℝ] Seq2) (i : ℕ) : ∃ t : Seq2, ∀ w : Seq2, T w i = ∑' j, t j * w j := by
  refine ⟨ContinuousLinearMap.adjoint T (lp.single 2 i (1 : ℝ)), fun w => ?_⟩
  have h1 : T w i = ⟪(lp.single 2 i (1 : ℝ) : Seq2), T w⟫_ℝ := by
    rw [lp.inner_single_left]
    simp
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
  exact tsum_congr fun j => mul_comm _ _

/-- A bounded operator commutes with the integral of a dominated family of sequences. -/
private lemma integral_apply (T : Seq2 →L[ℝ] Seq2) (i : ℕ) {μ : Measure Space3} [IsFiniteMeasure μ] {B : ℕ → ℝ}
    (hB : Summable fun j => B j ^ 2) (φ : ℕ → Space3 → ℝ) (hφm : ∀ j, Measurable (φ j))
    (hφ : ∀ᵐ y ∂μ, ∀ j, |φ j y| ≤ B j) (G : Space3 → ℝ)
    (hG : ∀ᵐ y ∂μ, ∃ W : Seq2, (∀ j, W j = φ j y) ∧ G y = T W i) (w : Seq2) (hw : ∀ j, w j = ∫ y, φ j y ∂μ) :
    ∫ y, G y ∂μ = T w i := by
  obtain ⟨t, ht⟩ := exists_row T i
  have h1 : ∀ j, ∀ᵐ y ∂μ, ‖t j * φ j y‖ ≤ |t j| * B j := by
    intro j
    filter_upwards [hφ] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  have h2 : ∀ j, Integrable (fun y => t j * φ j y) μ := fun j =>
    Integrable.of_bound ((hφm j).const_mul _).aestronglyMeasurable _ (h1 j)
  have h3 : Summable fun j => ∫ y, ‖t j * φ j y‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) (fun j => ?_)
      (((summable_sq t).add hB).mul_right (μ.real Set.univ))
    have h4 : ‖∫ y, ‖t j * φ j y‖ ∂μ‖ ≤ (|t j| * B j) * μ.real Set.univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [h1 j] with y hy
      rwa [norm_norm]
    refine (Real.le_norm_self _).trans (h4.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    nlinarith [sq_nonneg (|t j| - B j), sq_abs (t j), sq_nonneg (t j), sq_nonneg (B j)]
  have h5 := (hasSum_integral_of_summable_integral_norm h2 h3).tsum_eq
  calc ∫ y, G y ∂μ = ∫ y, ∑' j, t j * φ j y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hG] with y hy
        obtain ⟨W, hW, hGy⟩ := hy
        rw [hGy, ht]
        exact tsum_congr fun j => by rw [hW]
    _ = ∑' j, ∫ y, t j * φ j y ∂μ := h5.symm
    _ = T w i := by
        rw [ht]
        exact tsum_congr fun j => by rw [integral_const_mul, hw]

private noncomputable def wfun (h s a : ℝ) (j : ℕ) (y : Space3) : ℝ :=
  Real.exp (-(h * Nat.sqrt j)) * mfun s j (a⁻¹ • y)

private lemma abs_wfun_le {h s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (y : Space3) (hy : ‖y‖ ≤ a) (j : ℕ) :
    |wfun h s a j y| ≤ bnd h s j := by
  rw [wfun, bnd, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (mfun_sq_le hs hs1 _ (norm_inv_smul_le ha hy) j)) (Real.exp_pos _).le

private lemma integrable_sharm_sphere (i : ℕ) :
    Integrable (fun θ : Metric.sphere (0 : Space3) 1 => sharm i (θ : Space3)) sphereMeasure := by
  have h1 : Continuous fun θ : Metric.sphere (0 : Space3) 1 => sharm i (θ : Space3) :=
    (continuous_sharm i).comp continuous_subtype_val
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  exact Integrable.of_bound h1.aestronglyMeasurable C (Filter.Eventually.of_forall fun θ => hC θ (Set.mem_univ _))

private lemma measurable_ker_emb (c : Space3) (b : ℝ) :
    Measurable fun p : Metric.sphere (0 : Space3) 1 × Space3 => ker c b (emb c b p.1) p.2 := by
  have h1 : Measurable (emb c b) := (continuous_emb c b).measurable
  simp only [ker]
  fun_prop

private lemma ae_ker_bound (a b d : ℝ) (hb : 0 < b) (hd : a + b < d) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) :
    ∀ᵐ p ∂sphereMeasure.prod μ, ‖ker (d • axis3) b (emb (d • axis3) b p.1) p.2‖ ≤ ((d - a - b) ^ 2)⁻¹ := by
  have h1 : ∀ᵐ p ∂sphereMeasure.prod μ, ‖p.2‖ ≤ a := Measure.quasiMeasurePreserving_snd.ae (ae_ball hμ)
  exact h1.mono fun p h4 => ker_bound a b d hb hd p.1 p.2 h4

private lemma integrable_ker_sphere (a b d : ℝ) (hb : 0 < b) (hd : a + b < d) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (i : ℕ) :
    Integrable (Function.uncurry fun (θ : Metric.sphere (0 : Space3) 1) y =>
      sharm i (θ : Space3) * ker (d • axis3) b (emb (d • axis3) b θ) y) (sphereMeasure.prod μ) := by
  have h3 := ((integrable_sharm_sphere i).comp_fst μ).bdd_mul (measurable_ker_emb (d • axis3) b).aestronglyMeasurable
    (ae_ker_bound a b d hb hd μ hμ)
  have h4 : (Function.uncurry fun (θ : Metric.sphere (0 : Space3) 1) y =>
      sharm i (θ : Space3) * ker (d • axis3) b (emb (d • axis3) b θ) y) =
      fun p => ker (d • axis3) b (emb (d • axis3) b p.1) p.2 * sharm i (p.1 : Space3) := by
    ext ⟨θ, y⟩
    exact mul_comm (sharm i (θ : Space3)) (ker (d • axis3) b (emb (d • axis3) b θ) y)
  rw [h4]
  exact h3

/-- The coefficients of the normal acceleration as an iterated integral. -/
private lemma integral_accelClass (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (μ : Measure Space3)
    [IsFiniteMeasure μ] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (i : ℕ) :
    ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * accelClass (d • axis3) b μ (d • axis3 + b • (θ : Space3)) ∂sphereMeasure =
      ∫ y, ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * ker (d • axis3) b (emb (d • axis3) b θ) y ∂sphereMeasure ∂μ := by
  rw [← integral_integral_swap (integrable_ker_sphere a b d hb hd μ hμ i)]
  refine integral_congr_ae ?_
  have h1 := (ae_area _ _ hb).1 (accelClass_ae (memLp_normalAcceleration a b d ha hb hd μ hμ))
  filter_upwards [h1] with θ hθ
  rw [integral_const_mul]
  exact congrArg (sharm i (θ : Space3) * ·) hθ

section
variable (a b d : ℝ)

theorem exists_signal (θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) :
    ∃ (S R : Seq2 →L[ℝ] Lp ℝ 2 (sphereArea (d • axis3) b)) (z : Seq2),
      (∀ μ : Measure Space3, IsFiniteMeasure μ → μ (Metric.closedBall 0 a)ᶜ = 0 →
        ∃ w : Seq2, (∀ j, w j = Real.exp (-((θa + θb) * Nat.sqrt j)) * sourceMoment (Real.exp (-θa)) a μ j) ∧
          accelClass (d • axis3) b μ = S w) ∧
      ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q := by
  have hs0 : 0 < Real.exp (-θa) := Real.exp_pos _
  have hs1 : Real.exp (-θa) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hd' : a + b < d := by
    have h1 : 1 < Real.cosh θa := Real.one_lt_cosh.2 hθa.ne'
    have h2 : 1 < Real.cosh θb := Real.one_lt_cosh.2 hθb.ne'
    nlinarith
  obtain ⟨S₀, R₀, z, hS, hR⟩ := exists_signalOp a b d θa θb ha hb hθa hθb hd hs
  obtain ⟨U, hU⟩ := exists_receiver_basis (d • axis3) b hb
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = √(4 * Real.pi) * b := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  let V : Seq2 →L[ℝ] Lp ℝ 2 (sphereArea (d • axis3) b) := U.toContinuousLinearEquiv
  refine ⟨κ • (V ∘L S₀), κ⁻¹ • (V ∘L R₀), z, ?_, ?_⟩
  · intro μ hfin hμ
    have hB := summable_bnd_sq (h := θa + θb) (by linarith) hs0 hs1
    have hwm : ∀ j, Measurable (wfun (θa + θb) (Real.exp (-θa)) a j) := fun j =>
      (measurable_mfun_smul (Real.exp (-θa)) a j).const_mul _
    have hwb : ∀ᵐ y ∂μ, ∀ j, |wfun (θa + θb) (Real.exp (-θa)) a j y| ≤ bnd (θa + θb) (Real.exp (-θa)) j := by
      filter_upwards [ae_ball hμ] with y hy using abs_wfun_le hs0 hs1 ha y hy
    have hwi : ∀ j, Real.exp (-((θa + θb) * Nat.sqrt j)) * sourceMoment (Real.exp (-θa)) a μ j =
        ∫ y, wfun (θa + θb) (Real.exp (-θa)) a j y ∂μ := fun j => (integral_const_mul _ _).symm
    have hmem : Memℓp (E := fun _ : ℕ => ℝ)
        (fun j => Real.exp (-((θa + θb) * Nat.sqrt j)) * sourceMoment (Real.exp (-θa)) a μ j) 2 := by
      refine memlp_of_bound (B := fun j => bnd (θa + θb) (Real.exp (-θa)) j * μ.real Set.univ) ?_ fun j => ?_
      · simp only [mul_pow]
        exact hB.mul_right _
      · rw [hwi]
        have h1 : ∀ᵐ y ∂μ, ‖wfun (θa + θb) (Real.exp (-θa)) a j y‖ ≤ bnd (θa + θb) (Real.exp (-θa)) j := by
          filter_upwards [hwb] with y hy using hy j
        exact norm_integral_le_of_norm_le_const h1
    let w : Seq2 := ⟨_, hmem⟩
    refine ⟨w, fun j => rfl, ?_⟩
    have key : U.symm (accelClass (d • axis3) b μ) = κ • S₀ w := by
      refine lp.ext (funext fun i => ?_)
      rw [hU, integral_accelClass a b d ha hb hd' μ hμ i, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hκ]
      congr 1
      refine integral_apply S₀ i hB _ hwm hwb _ ?_ w hwi
      filter_upwards [ae_ball hμ] with y hy
      refine ⟨⟨_, memlp_of_bound hB (abs_wfun_le hs0 hs1 ha y hy)⟩, fun j => rfl, ?_⟩
      rw [hS (a⁻¹ • y) (norm_inv_smul_le ha hy) _ fun j => rfl, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      exact congrArg (sharm i (θ : Space3) * ·) (ker_emb (d • axis3) b hb θ y)
    calc accelClass (d • axis3) b μ = U (U.symm (accelClass (d • axis3) b μ)) := (U.apply_symm_apply _).symm
      _ = U (κ • S₀ w) := by rw [key]
      _ = κ • U (S₀ w) := map_smul _ _ _
      _ = _ := rfl
  · intro q hq
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪(κ • (V ∘L S₀)) v, (κ⁻¹ • (V ∘L R₀)) q⟫_ℝ = ⟪S₀ v, R₀ q⟫_ℝ := by
      show ⟪κ • U (S₀ v), κ⁻¹ • U (R₀ q)⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right, U.inner_map_map, ← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right, hR q hq]
end

theorem gravityCapacity_eq_arrayCapacity (Adm : Measure Space3 → Prop) (c : Space3) (b σ : ℝ) (r : ℕ∞)
    (h : ∀ μ, Adm μ → MemLp (normalAcceleration c b μ) 2 (sphereArea c b)) :
    gravityCapacity Adm c b σ r = arrayCapacity Adm (accelClass c b) σ r := by
  unfold gravityCapacity arrayCapacity
  refine iSup_congr fun n => iSup_congr fun hn => iSup_congr fun f => iSup_congr fun hf => iSup_congr fun π =>
    iSup_congr fun hπ => iSup_congr fun hA => ?_
  congr 1
  unfold realChannelLaw
  haveI : IsProbabilityMeasure (realNoise n σ) := by
    unfold realNoise
    infer_instance
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ q ∂π.prod (realNoise n σ), Adm q.1 := Measure.quasiMeasurePreserving_fst.ae hA
  filter_upwards [h1] with q hq
  have h2 : (fun i => ∫ x, f i x * normalAcceleration c b q.1 x ∂sphereArea c b) = fun i => ⟪f i, accelClass c b q.1⟫_ℝ := by
    ext i
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [accelClass_ae (h _ hq)] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h2]

end MaxwellCapacity
