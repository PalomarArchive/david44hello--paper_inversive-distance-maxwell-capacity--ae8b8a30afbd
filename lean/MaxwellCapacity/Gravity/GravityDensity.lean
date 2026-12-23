/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.MobMap
public import MaxwellCapacity.Harmonics.RealHarm

/-! The moments of a bounded density decay by one more power of the degree.

The proof tests the moments against `Q = ∑ b j * sharm j` in the unit ball. The harmonics are orthogonal in the ball for every
radial weight, and the weight `(1 - r)² + 1/J²` gives the bound. -/

@[expose] public section

open MeasureTheory

namespace MaxwellCapacity

/-! ### Polar coordinates -/

/-- The area of the unit sphere. -/
private noncomputable def sphArea : ℝ := (volume : Measure Space3).toSphere.real Set.univ

private lemma sphArea_nonneg : 0 ≤ sphArea := measureReal_nonneg

private lemma integral_toSphere (f : Metric.sphere (0 : Space3) 1 → ℝ) :
    ∫ θ, f θ ∂(volume : Measure Space3).toSphere = sphArea * ∫ θ, f θ ∂sphereMeasure := by
  have h0 : (volume : Measure Space3).toSphere Set.univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  have h1 : (volume : Measure Space3).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [sphereMeasure, integral_smul_measure, sphArea, Measure.real, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, h1⟩), one_mul]

private lemma integral_volumeIoiPow (g : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow 2) = ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ ↦ Real.toNNReal (a ^ 2) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma sharm_polar (k : ℕ) (x : ({(0 : Space3)}ᶜ : Set Space3)) :
    sharm k x.1 = ‖x.1‖ ^ Nat.sqrt k * sharm k ((homeomorphUnitSphereProd Space3 x).1 : Space3) := by
  have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  rw [← sharm_smul, homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]

private lemma integral_radial_mul (φ : ℝ → ℝ) (i j : ℕ) :
    ∫ y : Space3, φ ‖y‖ * (sharm i y * sharm j y) =
      (sphArea * if i = j then 1 else 0) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (φ r * r ^ (Nat.sqrt i + Nat.sqrt j)) := by
  have hp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hfin : Module.finrank ℝ Space3 - 1 = 2 := by simp
  rw [hfin] at hp
  calc ∫ y : Space3, φ ‖y‖ * (sharm i y * sharm j y)
      = ∫ x : ({(0 : Space3)}ᶜ : Set Space3), φ ‖x.1‖ * (sharm i x.1 * sharm j x.1)
          ∂(Measure.comap Subtype.val volume) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x : Space3 => φ ‖x‖ * (sharm i x * sharm j x), restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0 : Space3) 1 × Set.Ioi (0 : ℝ),
          (sharm i p.1 * sharm j p.1) * (φ p.2 * (p.2 : ℝ) ^ (Nat.sqrt i + Nat.sqrt j))
          ∂((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [homeomorphUnitSphereProd_apply_snd_coe]
        rw [sharm_polar i x, sharm_polar j x, pow_add]
        ring
    _ = _ := by
        rw [integral_prod_mul (fun θ : Metric.sphere (0 : Space3) 1 => sharm i θ * sharm j θ)
          (fun r : Set.Ioi (0 : ℝ) => φ r * (r : ℝ) ^ (Nat.sqrt i + Nat.sqrt j)), integral_toSphere, sharm_orthonormal,
          integral_volumeIoiPow (fun r => φ r * r ^ (Nat.sqrt i + Nat.sqrt j))]

private lemma integral_Ioi_indicator (φ g : ℝ → ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ((Set.Iic 1).indicator φ r * g r) = ∫ r in (0 : ℝ)..1, r ^ 2 * (φ r * g r) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases h0 : 0 < r <;> by_cases h1 : r ≤ 1 <;> simp [Set.indicator, h0, h1]

private lemma ball_indicator (φ : ℝ → ℝ) (g : Space3 → ℝ) :
    ∫ y in Metric.closedBall (0 : Space3) 1, φ ‖y‖ * g y = ∫ y : Space3, (Set.Iic (1 : ℝ)).indicator φ ‖y‖ * g y := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases h1 : ‖y‖ ≤ 1 <;> simp [Set.indicator, h1]

private lemma ball_radial_mul (φ : ℝ → ℝ) (i j : ℕ) :
    ∫ y in Metric.closedBall (0 : Space3) 1, φ ‖y‖ * (sharm i y * sharm j y) =
      (sphArea * if i = j then 1 else 0) * ∫ r in (0 : ℝ)..1, r ^ 2 * (φ r * r ^ (Nat.sqrt i + Nat.sqrt j)) := by
  rw [ball_indicator φ fun y => sharm i y * sharm j y, integral_radial_mul, integral_Ioi_indicator]

private lemma ball_radial (φ : ℝ → ℝ) :
    ∫ y in Metric.closedBall (0 : Space3) 1, φ ‖y‖ = sphArea * ∫ r in (0 : ℝ)..1, r ^ 2 * φ r := by
  have h1 := ball_indicator φ fun _ => 1
  have h2 := integral_Ioi_indicator φ fun _ => 1
  simp only [mul_one] at h1 h2
  rw [h1, integral_fun_norm_addHaar volume ((Set.Iic (1 : ℝ)).indicator φ), sphArea, Measure.toSphere_real_apply_univ, ← h2]
  simp [mul_assoc]

/-! ### The two radial integrals -/

private lemma radial_weight (δ : ℝ) (l : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ 2 * (((1 - r) ^ 2 + δ ^ 2) * r ^ (l + l)) =
      (1 + δ ^ 2) / (2 * l + 3) - 2 / (2 * l + 4) + 1 / (2 * l + 5) := by
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun r : ℝ => (1 + δ ^ 2) / (2 * l + 3) * r ^ (2 * l + 3) - 2 / (2 * l + 4) * r ^ (2 * l + 4)
        + 1 / (2 * l + 5) * r ^ (2 * l + 5)) (r ^ 2 * (((1 - r) ^ 2 + δ ^ 2) * r ^ (l + l))) r := by
    intro r _
    have h3 := (hasDerivAt_pow (2 * l + 3) r).const_mul ((1 + δ ^ 2) / (2 * l + 3))
    have h4 := (hasDerivAt_pow (2 * l + 4) r).const_mul (2 / (2 * (l : ℝ) + 4))
    have h5 := (hasDerivAt_pow (2 * l + 5) r).const_mul (1 / (2 * (l : ℝ) + 5))
    convert! (h3.sub h4).add h5 using 1
    have e3 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
    have e4 : (2 * (l : ℝ) + 4) ≠ 0 := by positivity
    have e5 : (2 * (l : ℝ) + 5) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, show 2 * l + 3 - 1 = 2 * l + 2 from rfl, show 2 * l + 4 - 1 = 2 * l + 3 from rfl,
      show 2 * l + 5 - 1 = 2 * l + 4 from rfl]
    push_cast
    rw [← two_mul]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private lemma radial_weight_le {δ J : ℝ} {l : ℕ} (hδ : δ * J = 1) (hl : (l : ℝ) + 1 ≤ J) :
    ((l : ℝ) + 1) ^ 4 * ∫ r in (0 : ℝ)..1, r ^ 2 * (((1 - r) ^ 2 + δ ^ 2) * r ^ (l + l)) ≤ J := by
  rw [radial_weight]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (l : ℝ) + 1 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hx0 : 0 < x := by linarith
  have hl' : (l : ℝ) = x - 1 := by linarith
  rw [hl'] at hl ⊢
  have hJ : 0 < J := by linarith
  have hδ0 : 0 < δ := by
    by_contra hcon
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hcon)) hJ.le]
  have hxδ : (x * δ) ^ 2 ≤ 1 := by
    have h1 : x * δ ≤ 1 := by nlinarith
    exact pow_le_one₀ (by positivity) h1
  have e : (1 + δ ^ 2) / (2 * (x - 1) + 3) - 2 / (2 * (x - 1) + 4) + 1 / (2 * (x - 1) + 5) =
      2 / ((2 * x + 1) * (2 * x + 2) * (2 * x + 3)) + δ ^ 2 / (2 * x + 1) := by
    rw [show 2 * (x - 1) + 3 = 2 * x + 1 by ring, show 2 * (x - 1) + 4 = 2 * x + 2 by ring,
      show 2 * (x - 1) + 5 = 2 * x + 3 by ring]
    field_simp
    ring
  have h1 : x ^ 4 * (2 / ((2 * x + 1) * (2 * x + 2) * (2 * x + 3))) ≤ x / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hx0 2, pow_pos hx0 3, pow_pos hx0 4]
  have h2 : x ^ 4 * (δ ^ 2 / (2 * x + 1)) ≤ x / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxδ (pow_pos hx0 2).le]
  rw [show x - 1 + 1 = x by ring, e, mul_add]
  linarith

private lemma radial_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in (0 : ℝ)..1, r ^ 2 * ((1 - r) ^ 2 + δ ^ 2)⁻¹ ≤ 2 * δ⁻¹ := by
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => 2 * (1 - r + δ)⁻¹) (2 * ((1 - r + δ) ^ 2)⁻¹) r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have h0 : 1 - r + δ ≠ 0 := by linarith [hr.2]
    have h1 : HasDerivAt (fun r : ℝ => 1 - r + δ) (-1) r := by
      simpa using ((hasDerivAt_id r).const_sub 1).add_const δ
    convert! (h1.inv h0).const_mul 2 using 1
    field_simp
  have hc : ContinuousOn (fun r : ℝ => 2 * ((1 - r + δ) ^ 2)⁻¹) (Set.uIcc 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact pow_ne_zero 2 (by linarith [hr.2])
  have hc' : Continuous fun r : ℝ => r ^ 2 * ((1 - r) ^ 2 + δ ^ 2)⁻¹ :=
    (continuous_id.pow 2).mul (Continuous.inv₀ (by fun_prop) fun r => by positivity)
  calc ∫ r in (0 : ℝ)..1, r ^ 2 * ((1 - r) ^ 2 + δ ^ 2)⁻¹
      ≤ ∫ r in (0 : ℝ)..1, 2 * ((1 - r + δ) ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hc'.intervalIntegrable _ _) hc.intervalIntegrable fun r hr => ?_
        have h0 : 0 < 1 - r + δ := by linarith [hr.2]
        have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (1 - r - δ), mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 - r + δ))]
    _ = 2 * δ⁻¹ - 2 * (1 + δ)⁻¹ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable]
        simp
    _ ≤ 2 * δ⁻¹ := by
        have : 0 ≤ (1 + δ)⁻¹ := by positivity
        linarith

/-! ### The estimate in the unit ball -/

private lemma integrableOn_unitBall {g : Space3 → ℝ} (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    IntegrableOn g (Metric.closedBall 0 1) :=
  hg.integrableOn_compact (isCompact_closedBall _ _)

private lemma continuous_harmSum (b : ℕ → ℝ) (S : Finset ℕ) : Continuous fun y : Space3 => ∑ j ∈ S, b j * sharm j y :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_sharm j)

/-- The harmonics are orthogonal in the ball with the weight `(1 - r)² + δ²`. -/
private lemma weighted_sq (δ : ℝ) (b : ℕ → ℝ) (S : Finset ℕ) :
    ∫ y in Metric.closedBall (0 : Space3) 1, ((1 - ‖y‖) ^ 2 + δ ^ 2) * (∑ j ∈ S, b j * sharm j y) ^ 2 =
      ∑ j ∈ S, b j ^ 2 *
        (sphArea * ∫ r in (0 : ℝ)..1, r ^ 2 * (((1 - r) ^ 2 + δ ^ 2) * r ^ (Nat.sqrt j + Nat.sqrt j))) := by
  have hc : ∀ i j, IntegrableOn (fun y : Space3 => b i * b j * (((1 - ‖y‖) ^ 2 + δ ^ 2) * (sharm i y * sharm j y)))
      (Metric.closedBall 0 1) := by
    intro i j
    have h1 := continuous_sharm i
    have h2 := continuous_sharm j
    exact integrableOn_unitBall (Continuous.continuousOn (by fun_prop))
  have h : ∀ y : Space3, ((1 - ‖y‖) ^ 2 + δ ^ 2) * (∑ j ∈ S, b j * sharm j y) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, b i * b j * (((1 - ‖y‖) ^ 2 + δ ^ 2) * (sharm i y * sharm j y)) := by
    intro y
    rw [sq (∑ j ∈ S, b j * sharm j y), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae (ae_of_all _ h), integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hc i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => hc i j, Finset.sum_eq_single i]
  · rw [integral_const_mul, ball_radial_mul (fun r => (1 - r) ^ 2 + δ ^ 2)]
    simp only [if_true]
    ring
  · intro j _ hj
    rw [integral_const_mul, ball_radial_mul (fun r => (1 - r) ^ 2 + δ ^ 2)]
    simp [hj.symm]
  · exact fun h => absurd hi h

private lemma young_weight {w K : ℝ} (hw : 0 < w) (hK : 0 < K) (M q : ℝ) :
    M * |q| ≤ (2 * K)⁻¹ * (w * q ^ 2) + K * M ^ 2 / 2 * w⁻¹ := by
  have h : (2 * K)⁻¹ * (w * q ^ 2) + K * M ^ 2 / 2 * w⁻¹ - M * |q| = (w * |q| - K * M) ^ 2 / (2 * K * w) := by
    rw [← sq_abs q]
    field_simp
    ring
  have h2 : 0 ≤ (w * |q| - K * M) ^ 2 / (2 * K * w) := by positivity
  linarith

private lemma ball_estimate {M : ℝ} {J : ℕ} (hJ : 1 ≤ J) (m : ℕ → ℝ)
    (h : ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 ≤
      M * ∫ y in Metric.closedBall (0 : Space3) 1,
        |∑ j ∈ Finset.range (J ^ 2), ((Nat.sqrt j : ℝ) + 1) ^ 4 * m j * sharm j y|) :
    ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 ≤
      2 * sphArea * (sphArea + 1) * M ^ 2 * J ^ 2 := by
  have hA := sphArea_nonneg
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (J : ℝ)⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδJ : δ * J = 1 := by rw [hδ]; exact inv_mul_cancel₀ hJ0.ne'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (sphArea + 1) * J := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun j => ((Nat.sqrt j : ℝ) + 1) ^ 4 * m j := ⟨_, rfl⟩
  have hbj : ∀ j, ((Nat.sqrt j : ℝ) + 1) ^ 4 * m j = b j := fun j => by rw [hb]
  simp only [hbj] at h
  have hQ := continuous_harmSum b (Finset.range (J ^ 2))
  have hw : ∀ y : Space3, 0 < (1 - ‖y‖) ^ 2 + δ ^ 2 := fun y => by positivity
  have hi1 : IntegrableOn (fun y : Space3 => (2 * K)⁻¹ * (((1 - ‖y‖) ^ 2 + δ ^ 2) *
      (∑ j ∈ Finset.range (J ^ 2), b j * sharm j y) ^ 2)) (Metric.closedBall 0 1) :=
    integrableOn_unitBall (Continuous.continuousOn (by fun_prop))
  have hi2 : IntegrableOn (fun y : Space3 => K * M ^ 2 / 2 * ((1 - ‖y‖) ^ 2 + δ ^ 2)⁻¹) (Metric.closedBall 0 1) :=
    integrableOn_unitBall (Continuous.continuousOn
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => (hw y).ne')))
  have hi3 : IntegrableOn (fun y : Space3 => M * |∑ j ∈ Finset.range (J ^ 2), b j * sharm j y|) (Metric.closedBall 0 1) :=
    integrableOn_unitBall (continuous_const.mul hQ.abs).continuousOn
  have h1 : M * ∫ y in Metric.closedBall (0 : Space3) 1, |∑ j ∈ Finset.range (J ^ 2), b j * sharm j y| ≤
      (2 * K)⁻¹ * (∫ y in Metric.closedBall (0 : Space3) 1, ((1 - ‖y‖) ^ 2 + δ ^ 2) *
        (∑ j ∈ Finset.range (J ^ 2), b j * sharm j y) ^ 2) +
      K * M ^ 2 / 2 * ∫ y in Metric.closedBall (0 : Space3) 1, ((1 - ‖y‖) ^ 2 + δ ^ 2)⁻¹ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    exact integral_mono hi3 (hi1.add hi2) fun y => young_weight (hw y) hK0 M _
  have h2 : ∫ y in Metric.closedBall (0 : Space3) 1, ((1 - ‖y‖) ^ 2 + δ ^ 2)⁻¹ ≤ sphArea * (2 * J) := by
    rw [ball_radial fun r => ((1 - r) ^ 2 + δ ^ 2)⁻¹]
    refine mul_le_mul_of_nonneg_left ((radial_inv_le hδ0).trans ?_) hA
    rw [hδ, inv_inv]
  have h3 : ∫ y in Metric.closedBall (0 : Space3) 1, ((1 - ‖y‖) ^ 2 + δ ^ 2) *
        (∑ j ∈ Finset.range (J ^ 2), b j * sharm j y) ^ 2 ≤
      K * ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 := by
    rw [weighted_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hl : (Nat.sqrt j : ℝ) + 1 ≤ J := by exact_mod_cast Nat.sqrt_lt'.2 (Finset.mem_range.1 hj)
    have h4 := mul_le_mul_of_nonneg_left (radial_weight_le hδJ hl)
      (mul_nonneg hA (sq_nonneg (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j)))
    have h5 : 0 ≤ (J : ℝ) * (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 := by positivity
    rw [← hbj, hK]
    calc _ = sphArea * (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 * (((Nat.sqrt j : ℝ) + 1) ^ 4 *
          ∫ r in (0 : ℝ)..1, r ^ 2 * (((1 - r) ^ 2 + δ ^ 2) * r ^ (Nat.sqrt j + Nat.sqrt j))) := by ring
      _ ≤ sphArea * (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2 * J := h4
      _ ≤ _ := by linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (by positivity : 0 ≤ 2 * K))
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K * M ^ 2 / 2)
  have h8 : (2 * K)⁻¹ * (K * ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2) =
      (∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * m j) ^ 2) / 2 := by
    field_simp
  have h9 : K * M ^ 2 / 2 * (sphArea * (2 * J)) = (2 * sphArea * (sphArea + 1) * M ^ 2 * J ^ 2) / 2 := by
    rw [hK]; ring
  linarith

/-! ### From the measure to the unit ball -/

private lemma mobFactor_nonneg {s : ℝ} (hs : 0 < s) (y : Space3) : 0 ≤ mobFactor s y :=
  div_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.le) dist_nonneg

private lemma continuousOn_pull {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {g : Space3 → ℝ} (hg : Continuous g) :
    ContinuousOn (fun y => mobFactor s y * g (mob s y)) (Metric.closedBall 0 1) :=
  (continuousOn_mobFactor hs hs1).mul (hg.comp_continuousOn (continuousOn_mob hs hs1))

open scoped Pointwise in
private lemma source_le {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) {μ : Measure Space3} (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hμB : μ ≤ ENNReal.ofReal B • volume) {g : Space3 → ℝ} (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    Integrable (fun y => g (a⁻¹ • y)) μ ∧ ((∀ y, 0 ≤ g y) →
      ∫ y, g (a⁻¹ • y) ∂μ ≤ B * (a ^ 3 * ∫ y in Metric.closedBall (0 : Space3) 1, g y)) := by
  have hr : μ.restrict (Metric.closedBall 0 a) = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ)
  have hle : μ ≤ ENNReal.ofReal B • (volume : Measure Space3).restrict (Metric.closedBall 0 a) := by
    rw [← Measure.restrict_smul]
    conv_lhs => rw [← hr]
    exact Measure.restrict_mono_measure hμB _
  have hball : a⁻¹ • Metric.closedBall (0 : Space3) a = Metric.closedBall 0 1 := by
    rw [smul_closedBall _ _ ha.le, smul_zero, Real.norm_of_nonneg (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne']
  have hca : ContinuousOn (fun y : Space3 => g (a⁻¹ • y)) (Metric.closedBall 0 a) :=
    hg.comp (continuous_const_smul _).continuousOn fun y hy => hball ▸ Set.smul_mem_smul_set hy
  have hi : Integrable (fun y : Space3 => g (a⁻¹ • y))
      (ENNReal.ofReal B • (volume : Measure Space3).restrict (Metric.closedBall 0 a)) :=
    Integrable.smul_measure (hca.integrableOn_compact (isCompact_closedBall _ _)) ENNReal.ofReal_ne_top
  refine ⟨hi.mono_measure hle, fun h0 => (integral_mono_measure hle (ae_of_all _ fun y => h0 _) hi).trans_eq ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul,
    Measure.setIntegral_comp_smul_of_pos volume g _ (inv_pos.2 ha), hball, smul_eq_mul]
  simp

private lemma mob_change {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {Q : Space3 → ℝ} (hQ : Continuous Q) :
    ∫ y in Metric.closedBall (0 : Space3) 1, mobFactor s y * |Q (mob s y)| ≤
      √((1 + s) / (1 - s)) ^ 5 * ∫ y in Metric.closedBall (0 : Space3) 1, |Q y| := by
  have hcF : ContinuousOn (fun y => mobFactor s y ^ 5 * |Q y|) (Metric.closedBall 0 1) :=
    ((continuousOn_mobFactor hs hs1).pow 5).mul hQ.abs.continuousOn
  have hF : Measurable fun y => mobFactor s y ^ 5 * |Q y| :=
    ((measurable_mobFactor s).pow_const 5).mul hQ.abs.measurable
  have hF1 : ∃ C, ∀ y : Space3, ‖y‖ ≤ 1 → abs (mobFactor s y ^ 5 * abs (Q y)) ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn hcF
    exact ⟨C, fun y hy => hC y (mem_closedBall_zero_iff.2 hy)⟩
  have h1 : ∫ y in Metric.closedBall (0 : Space3) 1, mobFactor s y * |Q (mob s y)| =
      ∫ y in Metric.closedBall (0 : Space3) 1, mobFactor s y ^ 6 * (mobFactor s (mob s y) ^ 5 * |Q (mob s y)|) := by
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun y hy => ?_
    have h := mobFactor_mob hs hs1 y (mem_closedBall_zero_iff.1 hy)
    calc mobFactor s y * |Q (mob s y)| = mobFactor s y * (mobFactor s (mob s y) * mobFactor s y) ^ 5 * |Q (mob s y)| := by
          rw [h]; ring
      _ = mobFactor s y ^ 6 * (mobFactor s (mob s y) ^ 5 * |Q (mob s y)|) := by ring
  rw [h1, integral_mob_ball hs hs1 (fun y => mobFactor s y ^ 5 * |Q y|) hF hF1, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_unitBall hcF)
    (integrableOn_unitBall (continuous_const.mul hQ.abs).continuousOn) Metric.isClosed_closedBall.measurableSet fun y hy => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mobFactor_nonneg hs y)
    (mobFactor_bounds hs hs1 y (mem_closedBall_zero_iff.1 hy)).2 5) (abs_nonneg _)

private lemma pairing_le {s a B : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hB : 0 ≤ B) {μ : Measure Space3}
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hμB : μ ≤ ENNReal.ofReal B • volume) (b : ℕ → ℝ) (S : Finset ℕ) :
    ∑ j ∈ S, b j * sourceMoment s a μ j ≤
      B * a ^ 3 * √((1 + s) / (1 - s)) ^ 5 * ∫ y in Metric.closedBall (0 : Space3) 1, |∑ j ∈ S, b j * sharm j y| := by
  have hQ := continuous_harmSum b S
  have hint : ∀ j, Integrable (fun y => mobFactor s (a⁻¹ • y) * sharm j (mob s (a⁻¹ • y))) μ := fun j =>
    (source_le ha hB hμ hμB (continuousOn_pull hs hs1 (continuous_sharm j))).1
  obtain ⟨habs, hbd⟩ := source_le ha hB hμ hμB (continuousOn_pull hs hs1 hQ.abs)
  have h1 : ∑ j ∈ S, b j * sourceMoment s a μ j =
      ∫ y, mobFactor s (a⁻¹ • y) * ∑ j ∈ S, b j * sharm j (mob s (a⁻¹ • y)) ∂μ := by
    simp only [sourceMoment, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hint j).const_mul (b j)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  calc _ ≤ ∫ y, mobFactor s (a⁻¹ • y) * |∑ j ∈ S, b j * sharm j (mob s (a⁻¹ • y))| ∂μ :=
        integral_mono (source_le ha hB hμ hμB (continuousOn_pull hs hs1 hQ)).1 habs
          fun y => mul_le_mul_of_nonneg_left (le_abs_self _) (mobFactor_nonneg hs _)
    _ ≤ B * (a ^ 3 * ∫ y in Metric.closedBall (0 : Space3) 1, mobFactor s y * |∑ j ∈ S, b j * sharm j (mob s y)|) :=
        hbd fun y => mul_nonneg (mobFactor_nonneg hs y) (abs_nonneg _)
    _ ≤ B * (a ^ 3 * (√((1 + s) / (1 - s)) ^ 5 *
          ∫ y in Metric.closedBall (0 : Space3) 1, |∑ j ∈ S, b j * sharm j y|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mob_change hs hs1 hQ) (by positivity)) hB
    _ = _ := by ring

theorem sum_weighted_sourceMoment_le (s a B : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ μ : Measure Space3, μ (Metric.closedBall 0 a)ᶜ = 0 → μ ≤ ENNReal.ofReal B • volume →
      ∀ J : ℕ, 1 ≤ J → ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ 2 * sourceMoment s a μ j) ^ 2 ≤ C * J ^ 2 := by
  refine ⟨2 * sphArea * (sphArea + 1) * (B * a ^ 3 * √((1 + s) / (1 - s)) ^ 5) ^ 2, fun μ hμ hμB J hJ => ?_⟩
  refine ball_estimate hJ (sourceMoment s a μ) (le_trans (le_of_eq ?_)
    (pairing_le hs hs1 ha hB hμ hμB (fun j => ((Nat.sqrt j : ℝ) + 1) ^ 4 * sourceMoment s a μ j) (Finset.range (J ^ 2))))
  exact Finset.sum_congr rfl fun j _ => by ring

end MaxwellCapacity
