/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.Cells
public import MaxwellCapacity.Harmonics.MobMap
public import MaxwellCapacity.Harmonics.RealHarm

/-! Admissible mass distributions with `O(J²)` free parameters. -/

@[expose] public section

open MeasureTheory

namespace MaxwellCapacity

/-! ### Integrals over the closed unit ball -/

private lemma finite_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  haveI : NeZero ((volume : Measure E3).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  infer_instance

private lemma ae_ball {ν : Measure Space3} (h : ν (Metric.closedBall 0 1)ᶜ = 0) : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 := by
  have h1 : ∀ᵐ y ∂ν, y ∈ Metric.closedBall (0 : Space3) 1 := by
    rw [ae_iff]
    exact h
  filter_upwards [h1] with y hy
  simpa using hy

private lemma integrable_of_ball {E : Type*} [NormedAddCommGroup E] {ν : Measure Space3} [IsFiniteMeasure ν]
    (h : ν (Metric.closedBall 0 1)ᶜ = 0) {f : Space3 → E} (hf : AEStronglyMeasurable f ν) {K : ℝ}
    (hK : ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ K) : Integrable f ν :=
  Integrable.of_bound hf K ((ae_ball h).mono hK)

private lemma phi_bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (j : ℕ) :
    ∃ K : ℝ, ∀ y : Space3, ‖y‖ ≤ 1 → ‖mobFactor s y * sharm j (mob s y)‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Space3) 1).exists_bound_of_continuousOn
    ((continuousOn_mobFactor hs hs1).mul ((continuous_sharm j).comp_continuousOn (continuousOn_mob hs hs1)))
  exact ⟨K, fun y hy => hK y (by simpa using hy)⟩

private lemma phi_meas (s : ℝ) (j : ℕ) : Measurable fun y : Space3 => mobFactor s y * sharm j (mob s y) :=
  (measurable_mobFactor s).mul ((continuous_sharm j).measurable.comp (measurable_mob s))

/-! ### The four functions `1, y₁, y₂, y₃` -/

private noncomputable def lin4 (k : Fin 4) (y : Space3) : ℝ := (Fin.cons 1 (fun i => y i) : Fin 4 → ℝ) k

private lemma lin4_zero (y : Space3) : lin4 0 y = 1 := rfl

private lemma lin4_succ (i : Fin 3) (y : Space3) : lin4 i.succ y = y i := rfl

private lemma measurable_lin4 (k : Fin 4) : Measurable (lin4 k) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact measurable_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma abs_lin4_le (k : Fin 4) {y : Space3} (hy : ‖y‖ ≤ 1) : |lin4 k y| ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [lin4_zero]
  · rw [lin4_succ]
    exact (PiLp.norm_apply_le y i).trans hy

private lemma lin4_orth {s : ℝ} {p : ℕ} {ν : Measure Space3} (hν : IsBase s p ν) :
    ∃ d : Fin 4 → ℝ, (∀ k, 0 < d k) ∧ ∀ k l, ∫ y, lin4 k y * lin4 l y ∂ν = if k = l then d k else 0 := by
  obtain ⟨t, ht, htt⟩ := hν.second
  refine ⟨Fin.cons (ν.real Set.univ) (fun _ => t), ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hν.pos
    · exact ht
  · intro k l
    refine Fin.cases ?_ (fun i => ?_) k
    · refine Fin.cases ?_ (fun j => ?_) l
      · simp [lin4_zero]
      · simp only [lin4_zero, lin4_succ, one_mul, hν.center j]
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j => ?_) l
      · simp only [lin4_zero, lin4_succ, mul_one, hν.center i]
        rw [ite_eq_right (Fin.succ_ne_zero i)]
      · simp only [lin4_succ, htt i j, Fin.succ_inj, Fin.cons_succ]

/-- Corrections that make a family of weights orthogonal to `1, y₁, y₂, y₃`. -/
private lemma exists_corrections {s : ℝ} {p : ℕ} {ν : Measure Space3} (hν : IsBase s p ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ) (N : ℕ) (g : Fin N → Space3 → ℝ), (∀ i, Measurable (g i)) → (∀ i y, 0 ≤ g i y) →
      (∀ y, ∑ i, g i y ≤ C) →
      ∃ A : Fin N → Fin 4 → ℝ, (∀ i k, ∫ y, (g i y + ∑ l, A i l * lin4 l y) * lin4 k y ∂ν = 0) ∧
        ∀ y, ‖y‖ ≤ 1 → ∑ i, |g i y + ∑ l, A i l * lin4 l y| ≤ K * C := by
  haveI := hν.finite
  obtain ⟨d, hd, hdd⟩ := lin4_orth hν
  have hV := hν.pos
  refine ⟨1 + ∑ k, ν.real Set.univ / d k, ?_, ?_⟩
  · have : 0 ≤ ∑ k, ν.real Set.univ / d k := Finset.sum_nonneg fun k _ => (div_pos hV (hd k)).le
    linarith
  intro C N g hg hg0 hgC
  have hle : ∀ i y, g i y ≤ C := fun i y =>
    (Finset.single_le_sum (f := fun i => g i y) (fun i _ => hg0 i y) (Finset.mem_univ i)).trans (hgC y)
  have hgl : ∀ i k y, ‖y‖ ≤ 1 → |g i y * lin4 k y| ≤ g i y := by
    intro i k y hy
    rw [abs_mul, abs_of_nonneg (hg0 i y)]
    exact mul_le_of_le_one_right (hg0 i y) (abs_lin4_le k hy)
  have hgi : ∀ i k, Integrable (fun y => g i y * lin4 k y) ν := fun i k =>
    integrable_of_ball hν.support ((hg i).mul (measurable_lin4 k)).aestronglyMeasurable (K := C)
      fun y hy => (hgl i k y hy).trans (hle i y)
  have hgint : ∀ i, Integrable (g i) ν := fun i =>
    integrable_of_ball hν.support (hg i).aestronglyMeasurable (K := C)
      fun y _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i y)]; exact hle i y
  have hll : ∀ l k, Integrable (fun y => lin4 l y * lin4 k y) ν := fun l k =>
    integrable_of_ball hν.support ((measurable_lin4 l).mul (measurable_lin4 k)).aestronglyMeasurable (K := 1)
      fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (abs_lin4_le l hy) (abs_nonneg _) (abs_lin4_le k hy)
  refine ⟨fun i k => -(∫ y, g i y * lin4 k y ∂ν) / d k, ?_, ?_⟩
  · intro i k
    have h1 : ∀ y, (g i y + ∑ l, -(∫ y, g i y * lin4 l y ∂ν) / d l * lin4 l y) * lin4 k y =
        g i y * lin4 k y + ∑ l, -(∫ y, g i y * lin4 l y ∂ν) / d l * (lin4 l y * lin4 k y) := by
      intro y
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [integral_add (hgi i k) (integrable_finsetSum _ fun l _ => (hll l k).const_mul _),
      integral_finsetSum _ (fun l _ => (hll l k).const_mul _)]
    simp_rw [integral_const_mul, hdd]
    have := (hd k).ne'
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    field_simp
    ring
  · intro y hy
    have hA : ∀ k, ∑ i, |-(∫ y, g i y * lin4 k y ∂ν) / d k| ≤ ν.real Set.univ / d k * C := by
      intro k
      have h1 : ∀ i, |-(∫ y, g i y * lin4 k y ∂ν) / d k| ≤ (∫ y, g i y ∂ν) / d k := by
        intro i
        rw [abs_div, abs_neg, abs_of_pos (hd k)]
        refine div_le_div_of_nonneg_right ?_ (hd k).le
        refine (norm_integral_le_integral_norm fun y => g i y * lin4 k y).trans ?_
        exact integral_mono_ae (hgi i k).norm (hgint i) ((ae_ball hν.support).mono fun y hy => hgl i k y hy)
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hgint i), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (hd k).le
      calc ∫ y, ∑ i, g i y ∂ν ≤ ∫ _, C ∂ν :=
            integral_mono (integrable_finsetSum _ fun i _ => hgint i) (integrable_const C) fun y => hgC y
        _ = ν.real Set.univ * C := by simp
    calc ∑ i, |g i y + ∑ l, -(∫ y, g i y * lin4 l y ∂ν) / d l * lin4 l y|
        ≤ ∑ i, (g i y + ∑ l, |-(∫ y, g i y * lin4 l y ∂ν) / d l|) := by
          refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (hg0 i y)]
          refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_lin4_le l hy)
      _ = ∑ i, g i y + ∑ l, ∑ i, |-(∫ y, g i y * lin4 l y ∂ν) / d l| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ C + ∑ l, ν.real Set.univ / d l * C := add_le_add (hgC y) (Finset.sum_le_sum fun l _ => hA l)
      _ = (1 + ∑ k, ν.real Set.univ / d k) * C := by rw [add_mul, one_mul, Finset.sum_mul]

/-! ### The mass distributions -/

private noncomputable def rho {N : ℕ} (m : ℝ) (B : Fin N → Space3 → ℝ) (c : Fin N → ℝ) (y : Space3) : ℝ :=
  m + ∑ i, c i * B i y

private noncomputable def symb {N : ℕ} (ν : Measure Space3) (a m : ℝ) (B : Fin N → Space3 → ℝ) (c : Fin N → ℝ) :
    Measure Space3 :=
  (ν.withDensity fun y => ENNReal.ofReal (rho m B c y)).map fun y => a • y

section
variable {N : ℕ} {ν : Measure Space3} {a m : ℝ} {B : Fin N → Space3 → ℝ}

private lemma measurable_rho₂ (hB : ∀ i, Measurable (B i)) :
    Measurable fun q : (Fin N → ℝ) × Space3 => rho m B q.1 q.2 := by
  unfold rho
  refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact ((measurable_pi_apply i).comp measurable_fst).mul ((hB i).comp measurable_snd)

private lemma measurable_rho (hB : ∀ i, Measurable (B i)) (c : Fin N → ℝ) : Measurable (rho m B c) :=
  (measurable_rho₂ hB).comp measurable_prodMk_left

private lemma measurable_symb [IsFiniteMeasure ν] (hB : ∀ i, Measurable (B i)) : Measurable (symb ν a m B) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hm : Measurable fun y : Space3 => a • y := measurable_const_smul a
  have h1 : ∀ c, symb ν a m B c E = ∫⁻ y in (fun y : Space3 => a • y) ⁻¹' E, ENNReal.ofReal (rho m B c y) ∂ν := by
    intro c
    rw [symb, Measure.map_apply hm hE, withDensity_apply _ (hm hE)]
  simp_rw [h1]
  exact Measurable.lintegral_prod_right' (f := fun q : (Fin N → ℝ) × Space3 => ENNReal.ofReal (rho m B q.1 q.2))
    (measurable_rho₂ hB).ennreal_ofReal

private lemma integral_symb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ha : a ≠ 0)
    (hB : ∀ i, Measurable (B i)) {c : Fin N → ℝ} (h0 : ∀ᵐ y ∂ν, 0 ≤ rho m B c y) (F : Space3 → E) :
    ∫ y, F y ∂symb ν a m B c = ∫ y, rho m B c y • F (a • y) ∂ν := by
  rw [symb, (measurableEmbedding_const_smul₀ ha).integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_rho hB c).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h0] with y hy
  simp only [ENNReal.toReal_ofReal hy]

private lemma rho_bounds {D ε η : ℝ} (hD : ∀ y, ‖y‖ ≤ 1 → ∑ i, |B i y| ≤ D) (hε : 0 ≤ ε) (h1 : ε * D ≤ m)
    (h2 : ε * D ≤ η) {c : Fin N → ℝ} (hc : ∀ i, |c i| ≤ ε) {y : Space3} (hy : ‖y‖ ≤ 1) :
    0 ≤ rho m B c y ∧ rho m B c y ≤ m + η := by
  have h3 : |∑ i, c i * B i y| ≤ ε * D := by
    calc |∑ i, c i * B i y| ≤ ∑ i, |c i * B i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ε * |B i y| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
      _ = ε * ∑ i, |B i y| := by rw [Finset.mul_sum]
      _ ≤ ε * D := mul_le_mul_of_nonneg_left (hD y hy) hε
  have h4 := abs_le.1 h3
  unfold rho
  constructor <;> linarith [h4.1, h4.2]

private lemma integral_rho_mul [IsFiniteMeasure ν] (h : ν (Metric.closedBall 0 1)ᶜ = 0) (hB : ∀ i, Measurable (B i))
    {D : ℝ} (hD : ∀ y, ‖y‖ ≤ 1 → ∑ i, |B i y| ≤ D) (c : Fin N → ℝ) {f : Space3 → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ K) :
    ∫ y, rho m B c y * f y ∂ν = m * ∫ y, f y ∂ν + ∑ i, c i * ∫ y, B i y * f y ∂ν := by
  have h1 : Integrable f ν := integrable_of_ball h hf.aestronglyMeasurable hK
  have h2 : ∀ i, Integrable (fun y => B i y * f y) ν := fun i =>
    integrable_of_ball h ((hB i).mul hf).aestronglyMeasurable (K := D * K) fun y hy => by
      have h3 : |B i y| ≤ D :=
        (Finset.single_le_sum (f := fun i => |B i y|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (hD y hy)
      rw [norm_mul]
      exact mul_le_mul h3 (hK y hy) (norm_nonneg _) ((abs_nonneg _).trans h3)
  have h3 : ∀ y, rho m B c y * f y = m * f y + ∑ i, c i * (B i y * f y) := by
    intro y
    rw [rho, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h3]
  rw [integral_add (h1.const_mul m) (integrable_finsetSum _ fun i _ => (h2 i).const_mul _),
    integral_finsetSum _ (fun i _ => (h2 i).const_mul _)]
  simp_rw [integral_const_mul]

private lemma symb_le {η : ℝ} (h : ν (Metric.closedBall 0 1)ᶜ = 0) {c : Fin N → ℝ}
    (hc : ∀ y, ‖y‖ ≤ 1 → rho m B c y ≤ m + η) :
    symb ν a m B c ≤ ENNReal.ofReal (m + η) • ν.map (fun y => a • y) := by
  have hm : Measurable fun y : Space3 => a • y := measurable_const_smul a
  rw [← Measure.map_smul, ← withDensity_const]
  · refine Measure.map_mono (withDensity_mono ?_) hm
    filter_upwards [ae_ball h] with y hy
    exact ENNReal.ofReal_le_ofReal (hc y hy)
  · exact hm.aemeasurable

private lemma isMassSymbol_symb {s : ℝ} {p : ℕ} (hν : IsBase s p ν) (ha : 0 < a) {M D : ℝ}
    (hm : m * ν.real Set.univ = M) (hB : ∀ i, Measurable (B i)) (hD : ∀ y, ‖y‖ ≤ 1 → ∑ i, |B i y| ≤ D)
    (hB0 : ∀ i k, ∫ y, B i y * lin4 k y ∂ν = 0) {c : Fin N → ℝ} (h0 : ∀ y, ‖y‖ ≤ 1 → 0 ≤ rho m B c y) :
    IsMassSymbol 0 a M (symb ν a m B c) := by
  haveI := hν.finite
  have hsm : Measurable fun y : Space3 => a • y := measurable_const_smul a
  have h0' : ∀ᵐ y ∂ν, 0 ≤ rho m B c y := (ae_ball hν.support).mono h0
  have hint : ∀ k, ∫ y, rho m B c y * lin4 k y ∂ν = m * ∫ y, lin4 k y ∂ν := by
    intro k
    rw [integral_rho_mul hν.support hB hD c (measurable_lin4 k) (fun y hy => abs_lin4_le k hy)]
    simp [hB0]
  have hbd : ∀ y, ‖y‖ ≤ 1 → |rho m B c y| ≤ |m| + (∑ i, |c i|) * D := by
    intro y hy
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun i => |B i y|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (hD y hy)
  refine ⟨?_, ?_, ?_⟩
  · rw [symb, Measure.map_apply hsm Metric.isClosed_closedBall.measurableSet.compl]
    refine withDensity_absolutelyContinuous _ _ ?_
    refine measure_mono_null ?_ hν.support
    intro y hy
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hy
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  · rw [symb, Measure.map_apply hsm MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_of_ball hν.support (measurable_rho hB c).aestronglyMeasurable hbd) h0']
    have h1 := hint 0
    simp only [lin4_zero, mul_one] at h1
    rw [h1, ← hm]
    simp
  · simp only [sub_zero]
    rw [integral_symb ha.ne' hB h0']
    have hI : Integrable (fun y : Space3 => rho m B c y • a • y) ν := by
      refine integrable_of_ball hν.support ((measurable_rho hB c).smul hsm).aestronglyMeasurable
        (K := (|m| + (∑ i, |c i|) * D) * a) fun y hy => ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul (hbd y hy) (mul_le_of_le_one_right ha.le hy) (by positivity) ((abs_nonneg _).trans (hbd y hy))
    ext i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : Space3 →L[ℝ] ℝ).integral_comp_comm hI
    have h2 := hint i.succ
    simp only [lin4_succ, hν.center i, mul_zero] at h2
    change (EuclideanSpace.proj (𝕜 := ℝ) i : Space3 →L[ℝ] ℝ) _ = 0
    rw [← h1]
    have h3 : ∀ y : Space3, (EuclideanSpace.proj (𝕜 := ℝ) i : Space3 →L[ℝ] ℝ) (rho m B c y • a • y) =
        a * (rho m B c y * y i) := by
      intro y
      simp
      ring
    simp_rw [h3]
    rw [integral_const_mul, h2, mul_zero]

private lemma sourceMoment_symb {s : ℝ} (hs : 0 < s) (hs1 : s < 1) [IsFiniteMeasure ν]
    (h : ν (Metric.closedBall 0 1)ᶜ = 0) (ha : 0 < a) {D : ℝ} (hB : ∀ i, Measurable (B i))
    (hD : ∀ y, ‖y‖ ≤ 1 → ∑ i, |B i y| ≤ D) {c : Fin N → ℝ} (h0 : ∀ y, ‖y‖ ≤ 1 → 0 ≤ rho m B c y) (j : ℕ) :
    sourceMoment s a (symb ν a m B c) j = m * ∫ y, mobFactor s y * sharm j (mob s y) ∂ν +
      ∑ i, c i * ∫ y, B i y * (mobFactor s y * sharm j (mob s y)) ∂ν := by
  obtain ⟨K, hK⟩ := phi_bound hs hs1 j
  rw [sourceMoment, integral_symb ha.ne' hB ((ae_ball h).mono h0)]
  simp only [inv_smul_smul₀ ha.ne', smul_eq_mul]
  exact integral_rho_mul h hB hD c (phi_meas s j) hK

end

/-! ### The lower bound -/

private lemma lower_bound {J N p : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {γ : ℕ → ℝ}
    (hγ : ∀ j, c₂ / ((Nat.sqrt j : ℝ) + 1) ^ p ≤ γ j) (ω : Fin N → Set (Metric.sphere (0 : Space3) 1))
    (hω : ∀ q : ℕ → ℝ, c₁ / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 ≤
        ∑ i, (∫ θ in ω i, ∑ j ∈ Finset.range (J ^ 2), q j * sharm j (θ : E3) ∂sphereMeasure) ^ 2) (q : ℕ → ℝ) :
    c₁ * c₂ ^ 2 / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), (q j / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 ≤
      ∑ i, (∑ j ∈ Finset.range (J ^ 2), q j * (γ j * ∫ θ in ω i, sharm j (θ : Space3) ∂sphereMeasure)) ^ 2 := by
  haveI := finite_sphereMeasure
  have h1 := hω fun j => q j * γ j
  have h2 : ∀ i, ∫ θ in ω i, ∑ j ∈ Finset.range (J ^ 2), q j * γ j * sharm j (θ : Space3) ∂sphereMeasure =
      ∑ j ∈ Finset.range (J ^ 2), q j * (γ j * ∫ θ in ω i, sharm j (θ : Space3) ∂sphereMeasure) := by
    intro i
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, mul_assoc]
    · intro j _
      exact ((continuous_const.mul ((continuous_sharm j).comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  simp_rw [h2] at h1
  refine le_trans ?_ h1
  rw [mul_div_right_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 : 0 ≤ c₂ / ((Nat.sqrt j : ℝ) + 1) ^ p := by positivity
  calc c₂ ^ 2 * (q j / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 = q j ^ 2 * (c₂ / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 := by ring
    _ ≤ q j ^ 2 * γ j ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 (hγ j) 2) (sq_nonneg _)
    _ = (q j * γ j) ^ 2 := by ring

/-- Mass `M`, center of mass `0`, density at most `M / ν(univ) + η` with respect to the base `ν` (moved to the ball of radius `a`). -/
theorem exists_cell_symbols (s a M η : ℝ) (p : ℕ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hM : 0 < M) (hη : 0 < η)
    (ν : Measure Space3) (hν : IsBase s p ν) :
    ∃ (ε c₀ : ℝ) (C : ℕ), 0 < ε ∧ 0 < c₀ ∧ ∀ J : ℕ, 1 ≤ J →
      ∃ (N : ℕ) (x : (Fin N → ℝ) → Measure Space3) (v₀ : ℕ → ℝ) (W : Fin N → ℕ → ℝ) (Z : Fin 4 → ℕ → ℝ),
        N ≤ C * J ^ 2 ∧ Measurable x ∧
        (∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → IsMassSymbol 0 a M (x c) ∧
          x c ≤ ENNReal.ofReal (M / ν.real Set.univ + η) • ν.map (fun y => a • y) ∧
          ∀ j, sourceMoment s a (x c) j = v₀ j + ∑ i, c i * W i j) ∧
        ∀ q : ℕ → ℝ, (∀ k, ∑ j ∈ Finset.range (J ^ 2), q j * Z k j = 0) →
          c₀ / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), (q j / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 ≤
            ∑ i, (∑ j ∈ Finset.range (J ^ 2), q j * W i j) ^ 2 := by
  haveI := hν.finite
  obtain ⟨C₂, c₂, γ, hc₂, hγ, hcells⟩ := hν.cells
  obtain ⟨C₁, c₁, hc₁, hsamp⟩ := exists_sampling_cells
  obtain ⟨K, hK, hcorr⟩ := exists_corrections hν
  have hV := hν.pos
  have hm : 0 < M / ν.real Set.univ := div_pos hM hV
  set m : ℝ := M / ν.real Set.univ with hmdef
  set D : ℝ := K * max C₂ 1 with hDdef
  have hD0 : 0 < D := mul_pos hK (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hε : 0 < min m η / D := div_pos (lt_min hm hη) hD0
  have hεD : min m η / D * D = min m η := div_mul_cancel₀ _ hD0.ne'
  refine ⟨min m η / D, c₁ * c₂ ^ 2, C₁, hε, by positivity, fun J hJ => ?_⟩
  obtain ⟨N, ω, hN, hωm, hωd, hωs⟩ := hsamp J hJ
  obtain ⟨g, hg, hg0, hgC, hgm⟩ := hcells N ω hωm hωd
  obtain ⟨A, hA0, hAD⟩ := hcorr (max C₂ 1) N g hg hg0 fun y => (hgC y).trans (le_max_left _ _)
  set B : Fin N → Space3 → ℝ := fun i y => g i y + ∑ l, A i l * lin4 l y with hBdef
  have hB : ∀ i, Measurable (B i) := fun i =>
    (hg i).add (Finset.measurable_fun_sum _ fun l _ => (measurable_lin4 l).const_mul _)
  have hBD : ∀ y, ‖y‖ ≤ 1 → ∑ i, |B i y| ≤ D := hAD
  have hbounds : ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ min m η / D) → ∀ y : Space3, ‖y‖ ≤ 1 →
      0 ≤ rho m B c y ∧ rho m B c y ≤ m + η := fun c hc y hy =>
    rho_bounds hBD hε.le (hεD.trans_le (min_le_left _ _)) (hεD.trans_le (min_le_right _ _)) hc hy
  refine ⟨N, symb ν a m B, fun j => m * ∫ y, mobFactor s y * sharm j (mob s y) ∂ν,
    fun i j => ∫ y, B i y * (mobFactor s y * sharm j (mob s y)) ∂ν,
    fun k j => ∫ y, lin4 k y * (mobFactor s y * sharm j (mob s y)) ∂ν, hN, measurable_symb hB, ?_, ?_⟩
  · intro c hc
    refine ⟨isMassSymbol_symb hν ha (div_mul_cancel₀ _ hV.ne') hB hBD hA0 fun y hy => (hbounds c hc y hy).1,
      symb_le hν.support fun y hy => (hbounds c hc y hy).2, fun j => ?_⟩
    exact sourceMoment_symb hs hs1 hν.support ha hB hBD (fun y hy => (hbounds c hc y hy).1) j
  · intro q hq
    refine (lower_bound hc₁ hc₂ hγ ω hωs q).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hW : ∀ j, ∫ y, B i y * (mobFactor s y * sharm j (mob s y)) ∂ν =
        γ j * ∫ θ in ω i, sharm j (θ : Space3) ∂sphereMeasure +
          ∑ k, A i k * ∫ y, lin4 k y * (mobFactor s y * sharm j (mob s y)) ∂ν := by
      intro j
      obtain ⟨L, hL⟩ := phi_bound hs hs1 j
      have h1 : Integrable (fun y => g i y * (mobFactor s y * sharm j (mob s y))) ν := by
        refine integrable_of_ball hν.support ((hg i).mul (phi_meas s j)).aestronglyMeasurable (K := C₂ * L) fun y hy => ?_
        have h2 : g i y ≤ C₂ :=
          (Finset.single_le_sum (f := fun i => g i y) (fun i _ => hg0 i y) (Finset.mem_univ i)).trans (hgC y)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 i y)]
        exact mul_le_mul h2 (hL y hy) (norm_nonneg _) ((hg0 i y).trans h2)
      have h3 : ∀ k, Integrable (fun y => lin4 k y * (mobFactor s y * sharm j (mob s y))) ν := fun k => by
        refine integrable_of_ball hν.support ((measurable_lin4 k).mul (phi_meas s j)).aestronglyMeasurable
          (K := 1 * L) fun y hy => ?_
        rw [norm_mul]
        exact mul_le_mul (abs_lin4_le k hy) (hL y hy) (norm_nonneg _) zero_le_one
      have h4 : ∀ y, B i y * (mobFactor s y * sharm j (mob s y)) = g i y * (mobFactor s y * sharm j (mob s y)) +
          ∑ k, A i k * (lin4 k y * (mobFactor s y * sharm j (mob s y))) := by
        intro y
        rw [hBdef]
        simp only
        rw [add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h4]
      rw [integral_add h1 (integrable_finsetSum _ fun k _ => (h3 k).const_mul _),
        integral_finsetSum _ (fun k _ => (h3 k).const_mul _), hgm i j]
      simp_rw [integral_const_mul]
    simp_rw [hW, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h5 : ∑ k, ∑ j ∈ Finset.range (J ^ 2), q j * (A i k * ∫ y, lin4 k y * (mobFactor s y * sharm j (mob s y)) ∂ν) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← mul_zero (A i k), ← hq k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h5, add_zero]

end MaxwellCapacity
