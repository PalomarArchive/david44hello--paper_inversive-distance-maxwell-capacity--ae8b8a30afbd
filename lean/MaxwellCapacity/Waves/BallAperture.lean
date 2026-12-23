/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.SphereAperture

/-! Solid balls: scalar densities and electric currents are full apertures. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal

namespace MaxwellCapacity

private theorem ballAperture_ballVol_finite (c : Space3) (r : ℝ) :
    IsFiniteMeasure (ballVol c r) := by
  constructor
  simpa [ballVol] using
    (isCompact_closedBall c r).measure_lt_top (μ := (volume : Measure Space3))

private theorem ballAperture_ballVol_supported (a : ℝ) :
    ballVol 0 a (Metric.closedBall 0 a)ᶜ = 0 := by
  have hmeas : MeasurableSet (Metric.closedBall (0 : Space3) a) :=
    (isCompact_closedBall (0 : Space3) a).isClosed.measurableSet
  simp [ballVol, Measure.restrict_apply, hmeas.compl]

private theorem ballAperture_modeSum_zero (k r t α : ℝ) :
    modeSum k r (0 : HarmSeq) t α = 0 := by
  simp [modeSum]

private theorem ballAperture_wv_lamSq (k t α : ℝ) :
    -(wv k t α 0 ^ 2 + wv k t α 1 ^ 2) =
      ((t ^ 2 + k ^ 2 : ℝ) : ℂ) := by
  have htrig :
      (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    have hreal : Real.cos α ^ 2 + Real.sin α ^ 2 = (1 : ℝ) := by
      nlinarith [Real.sin_sq_add_cos_sq α]
    exact_mod_cast hreal
  have hsqrt :
      ((Real.sqrt (t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 =
        ((t ^ 2 + k ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast
      (Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg k)))
  change
    -((I * ((Real.sqrt (t ^ 2 + k ^ 2) : ℝ) : ℂ) *
          (Real.cos α : ℂ)) ^ 2 +
      (I * ((Real.sqrt (t ^ 2 + k ^ 2) : ℝ) : ℂ) *
          (Real.sin α : ℂ)) ^ 2) = _
  calc
    _ = ((Real.sqrt (t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 *
        ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) := by
      simp only [mul_pow, Complex.I_sq]
      ring
    _ = _ := by rw [htrig, mul_one, hsqrt]

private theorem ballAperture_wv_cone (k t α : ℝ) :
    ∑ i, wv k t α i ^ 2 = -(k : ℂ) ^ 2 := by
  have hxy := ballAperture_wv_lamSq k t α
  push_cast at hxy
  simp only [Fin.sum_univ_three]
  change
    wv k t α 0 ^ 2 + wv k t α 1 ^ 2 + (t : ℂ) ^ 2 =
      -(k : ℂ) ^ 2
  linear_combination -hxy

private theorem ballAperture_finite_range_comp
    (E F : HarmSeq →L[ℂ] HarmSeq)
    (hF : FiniteDimensional ℂ
      (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq))) :
    FiniteDimensional ℂ
      (LinearMap.range
        ((E.comp F : HarmSeq →L[ℂ] HarmSeq) :
          HarmSeq →ₗ[ℂ] HarmSeq)) := by
  letI : FiniteDimensional ℂ
      (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) := hF
  let G : LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq) →ₗ[ℂ] HarmSeq :=
    (E : HarmSeq →ₗ[ℂ] HarmSeq).comp
      (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)).subtype
  have hG : FiniteDimensional ℂ (LinearMap.range G) := by
    infer_instance
  have hRange :
      LinearMap.range
        ((E.comp F : HarmSeq →L[ℂ] HarmSeq) :
          HarmSeq →ₗ[ℂ] HarmSeq) =
        LinearMap.range G := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨F x, ⟨x, rfl⟩⟩, rfl⟩
    · rintro ⟨y, hy⟩
      rcases y.property with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change E (F x) = z
      change E (y : HarmSeq) = z at hy
      exact (congrArg E (show F x = (y : HarmSeq) from hx)).trans hy
  rw [hRange]
  exact hG

/-- The translated smearing kernel vanishes outside the target ball. -/
private theorem ballAperture_kernel_zero
    (a b : ℝ) (η : Space3 → ℝ)
    (hη : tsupport η ⊆ Metric.closedBall 0 (b - a))
    (y x : Space3) (hy : y ∈ Metric.closedBall 0 a)
    (hx : x ∉ Metric.closedBall 0 b) :
    η (y - x) = 0 := by
  by_contra hne
  have hz : y - x ∈ tsupport η :=
    subset_closure (show y - x ∈ Function.support η from hne)
  have hzball := hη hz
  have hy' : ‖y‖ ≤ a := by
    simpa [Metric.mem_closedBall] using hy
  have hz' : ‖y - x‖ ≤ b - a := by
    simpa [Metric.mem_closedBall] using hzball
  have hx' : b < ‖x‖ := by
    simpa [Metric.mem_closedBall] using hx
  have hnorm : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
    calc
      ‖x‖ = ‖y - (y - x)‖ := by simp
      _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
  linarith

/-- Remove the ball restriction and make the measure-preserving substitution `x = y - z`. -/
private theorem ballAperture_kernel_integral
    (a b : ℝ) (η : Space3 → ℝ)
    (hη : tsupport η ⊆ Metric.closedBall 0 (b - a))
    (y : Space3) (hy : y ∈ Metric.closedBall 0 a)
    (g : Space3 → ℂ) :
    (∫ x, (η (y - x) : ℂ) * g x ∂ballVol 0 b) =
      ∫ z, (η z : ℂ) * g (y - z) := by
  have hball : MeasurableSet (Metric.closedBall (0 : Space3) b) :=
    (isCompact_closedBall (0 : Space3) b).isClosed.measurableSet
  calc
    (∫ x, (η (y - x) : ℂ) * g x ∂ballVol 0 b) =
        ∫ x, (η (y - x) : ℂ) * g x := by
      change
        (∫ x in Metric.closedBall (0 : Space3) b,
          (η (y - x) : ℂ) * g x) = _
      rw [← integral_indicator hball]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Metric.closedBall (0 : Space3) b
      · simp [hx]
      · simp [hx, ballAperture_kernel_zero a b η hη y x hy hx]
    _ = ∫ z, (η z : ℂ) * g (y - z) := by
      simpa using
        (integral_sub_left_eq_self
          (fun z : Space3 => (η z : ℂ) * g (y - z))
          (volume : Measure Space3) y)

/-- The finite-measure `L² → L¹` estimate, without specifying its constant. -/
private theorem ballAperture_integral_norm_bound
    (μ : Measure Space3) [IsFiniteMeasure μ] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Lp ℂ 2 μ,
      (∫ y, ‖f y‖ ∂μ) ≤ A * ‖f‖ := by
  let M : ℝ≥0∞ :=
    μ Set.univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hM : M ≠ ∞ := by
    dsimp [M]
    norm_num <;> finiteness
  refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro f
  have hf : AEStronglyMeasurable (f : Space3 → ℂ) μ :=
    (Lp.memLp f).aestronglyMeasurable
  have hle :
      eLpNorm (f : Space3 → ℂ) 1 μ ≤
        eLpNorm (f : Space3 → ℂ) 2 μ * M :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hreal :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hM) hle
  rw [ENNReal.toReal_mul] at hreal
  calc
    (∫ y, ‖f y‖ ∂μ) =
        (eLpNorm (f : Space3 → ℂ) 1 μ).toReal := by
      rw [integral_norm_eq_lintegral_enorm hf,
        eLpNorm_one_eq_lintegral_enorm hf]
    _ ≤ (eLpNorm (f : Space3 → ℂ) 2 μ).toReal * M.toReal := hreal
    _ = M.toReal * ‖f‖ := by
      rw [Lp.norm_def]
      ring

/-- A uniformly bounded continuous kernel between finite measures defines an `L²` map.
Only the construction and its a.e. formula are needed here; the transpose formula is
proved separately below. -/
private theorem ballAperture_bounded_kernel_map
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Space3 → Space3 → ℂ)
    (hK : Continuous (Function.uncurry K))
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖K x y‖ ≤ C) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
      ∀ f : Lp ℂ 2 μ,
        S f =ᵐ[ν] fun x => ∫ y, K x y * f y ∂μ := by
  classical
  obtain ⟨A, hA, hAf⟩ := ballAperture_integral_norm_bound μ
  let T : Lp ℂ 2 μ → Space3 → ℂ :=
    fun f x => ∫ y, K x y * f y ∂μ
  have hKx (x : Space3) : Continuous (fun y => K x y) := by
    exact hK.comp (continuous_const.prodMk continuous_id)
  have hInt (f : Lp ℂ 2 μ) (x : Space3) :
      Integrable (fun y => K x y * f y) μ := by
    exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul
      (hKx x).aestronglyMeasurable
      (Filter.Eventually.of_forall (hC x))
  have hTmeas (f : Lp ℂ 2 μ) :
      AEStronglyMeasurable (T f) ν := by
    have hprod :
        AEStronglyMeasurable
          (fun p : Space3 × Space3 => K p.1 p.2 * f p.2)
          (ν.prod μ) :=
      hK.aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable.comp_snd
    exact hprod.integral_prod_right'
  have hTbound (f : Lp ℂ 2 μ) (x : Space3) :
      ‖T f x‖ ≤ (C * A) * ‖f‖ := by
    have hfint : Integrable (f : Space3 → ℂ) μ :=
      (Lp.memLp f).integrable (by norm_num)
    calc
      ‖T f x‖ ≤ ∫ y, ‖K x y * f y‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * ‖f y‖ ∂μ := by
        apply integral_mono (hInt f x).norm (hfint.norm.const_mul C)
        intro y
        change ‖K x y * f y‖ ≤ C * ‖f y‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
      _ = C * (∫ y, ‖f y‖ ∂μ) := by
        rw [integral_const_mul]
      _ ≤ C * (A * ‖f‖) :=
        mul_le_mul_of_nonneg_left (hAf f) hC0
      _ = (C * A) * ‖f‖ := by ring
  have hTlp (f : Lp ℂ 2 μ) : MemLp (T f) 2 ν :=
    MemLp.of_bound (hTmeas f) ((C * A) * ‖f‖)
      (Filter.Eventually.of_forall (hTbound f))
  let S₀ : Lp ℂ 2 μ → Lp ℂ 2 ν :=
    fun f => (hTlp f).toLp (T f)
  have hS₀ (f : Lp ℂ 2 μ) : S₀ f =ᵐ[ν] T f :=
    (hTlp f).coeFn_toLp
  have hTadd (f g : Lp ℂ 2 μ) (x : Space3) :
      T (f + g) x = T f x + T g x := by
    change
      (∫ y, K x y * (f + g) y ∂μ) =
        (∫ y, K x y * f y ∂μ) + ∫ y, K x y * g y ∂μ
    calc
      _ = ∫ y, (K x y * f y + K x y * g y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy]
        exact mul_add _ _ _
      _ = _ := integral_add (hInt f x) (hInt g x)
  have hTsmul (z : ℂ) (f : Lp ℂ 2 μ) (x : Space3) :
      T (z • f) x = z * T f x := by
    change
      (∫ y, K x y * (z • f) y ∂μ) =
        z * ∫ y, K x y * f y ∂μ
    calc
      _ = ∫ y, z * (K x y * f y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z f] with y hy
        rw [hy]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [integral_const_mul]
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := S₀
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards
          [hS₀ (f + g), hS₀ f, hS₀ g,
            Lp.coeFn_add (S₀ f) (S₀ g)] with x hfg hf hg hadd
        rw [hfg, hadd]
        change T (f + g) x = S₀ f x + S₀ g x
        rw [hf, hg]
        exact hTadd f g x
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards
          [hS₀ (z • f), hS₀ f,
            Lp.coeFn_smul z (S₀ f)] with x hzf hf hz
        change S₀ (z • f) x = (z • S₀ f) x
        rw [hzf, hz]
        change T (z • f) x = z * S₀ f x
        rw [hf]
        exact hTsmul z f x }
  let M : ℝ :=
    (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hLbound (f : Lp ℂ 2 μ) :
      ‖L f‖ ≤ (M * (C * A)) * ‖f‖ := by
    have hbnd : ∀ᵐ x ∂ν, ‖L f x‖ ≤ (C * A) * ‖f‖ := by
      filter_upwards [hS₀ f] with x hx
      change ‖S₀ f x‖ ≤ _
      rw [hx]
      exact hTbound f x
    calc
      ‖L f‖ ≤ M * ((C * A) * ‖f‖) := by
        simpa [M, one_div, mul_comm, mul_left_comm, mul_assoc] using
          (Lp.norm_le_of_ae_bound
            (mul_nonneg (mul_nonneg hC0 hA) (norm_nonneg f)) hbnd)
      _ = (M * (C * A)) * ‖f‖ := by ring
  refine ⟨L.mkContinuous (M * (C * A)) hLbound, ?_⟩
  intro f
  exact hS₀ f

/-- Analytic core of smearing: a compactly supported continuous kernel induces a bounded
`L²` operator, and its transpose is given by the reversed iterated integral. -/
private theorem ballAperture_kernel_operator
    (b : ℝ) (μ : Measure Space3) [IsFiniteMeasure μ]
    (η : Space3 → ℝ) (hη : Continuous η) (hηcompact : HasCompactSupport η) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (ballVol 0 b),
      ∀ (f : Lp ℂ 2 μ) (g : Space3 → ℂ), Continuous g →
        (∫ x, g x * S f x ∂ballVol 0 b) =
          ∫ y, (∫ x, (η (y - x) : ℂ) * g x ∂ballVol 0 b) * f y ∂μ := by
  letI : IsFiniteMeasure (ballVol 0 b) :=
    ballAperture_ballVol_finite 0 b
  have hbounded :
      BddAbove ((fun z : Space3 => ‖η z‖) '' tsupport η) :=
    ((show IsCompact (tsupport η) from hηcompact).image hη.norm).bddAbove
  rcases hbounded with ⟨C, hC⟩
  have hηbound : ∀ z : Space3, ‖(η z : ℂ)‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ tsupport η
    · have hzbound : ‖η z‖ ≤ C := hC ⟨z, hz, rfl⟩
      simpa using hzbound.trans (le_max_left C 0)
    · have heq : η z = 0 := by
        by_contra hne
        exact hz (subset_closure
          (show z ∈ Function.support η from hne))
      simpa [heq] using (le_max_right C (0 : ℝ))
  let K : Space3 → Space3 → ℂ := fun x y => (η (y - x) : ℂ)
  have hK : Continuous (Function.uncurry K) := by
    dsimp [K, Function.uncurry]
    fun_prop
  have hKbound : ∀ x y, ‖K x y‖ ≤ max C 0 := by
    intro x y
    exact hηbound (y - x)
  obtain ⟨S, hS⟩ :=
    ballAperture_bounded_kernel_map μ (ballVol 0 b) K hK
      (max C 0) (le_max_right C 0) hKbound
  have hνae :
      ∀ᵐ x ∂ballVol 0 b, x ∈ Metric.closedBall (0 : Space3) b := by
    rw [ae_iff]
    exact ballAperture_ballVol_supported b
  refine ⟨S, ?_⟩
  intro f g hg
  have hfint : Integrable (f : Space3 → ℂ) μ :=
    (Lp.memLp f).integrable (by norm_num)
  rcases ((isCompact_closedBall (0 : Space3) b).image hg.norm).bddAbove with
    ⟨G, hG⟩
  have hgLp : MemLp g 1 (ballVol 0 b) := by
    apply MemLp.of_bound hg.aestronglyMeasurable (max G 0)
    filter_upwards [hνae] with x hx
    exact (hG ⟨x, hx, rfl⟩).trans (le_max_left G 0)
  have hgint : Integrable g (ballVol 0 b) :=
    memLp_one_iff_integrable.mp hgLp
  have hprod :
      Integrable (fun p : Space3 × Space3 => g p.1 * f p.2)
        ((ballVol 0 b).prod μ) := by
    first
    | exact hgint.mul_prod hfint
    | simpa only [smul_eq_mul] using hgint.smul_prod hfint
  have hint :=
    hprod.bdd_mul hK.aestronglyMeasurable
      (Filter.Eventually.of_forall
        (fun p : Space3 × Space3 => hKbound p.1 p.2))
  have hint' :
      Integrable
        (fun p : Space3 × Space3 => g p.1 * (K p.1 p.2 * f p.2))
        ((ballVol 0 b).prod μ) := by
    simpa only [Function.uncurry, mul_left_comm] using hint
  change
    (∫ x, g x * S f x ∂ballVol 0 b) =
      ∫ y, (∫ x, K x y * g x ∂ballVol 0 b) * f y ∂μ
  calc
    (∫ x, g x * S f x ∂ballVol 0 b) =
        ∫ x, g x * (∫ y, K x y * f y ∂μ) ∂ballVol 0 b := by
      apply integral_congr_ae
      filter_upwards [hS f] with x hx
      rw [hx]
    _ = ∫ x, ∫ y, g x * (K x y * f y) ∂μ ∂ballVol 0 b := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul]
    _ = ∫ y, ∫ x, g x * (K x y * f y) ∂ballVol 0 b ∂μ :=
      integral_integral_swap hint'
    _ = ∫ y, (∫ x, K x y * g x ∂ballVol 0 b) * f y ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

/-- Smearing: a density in a small ball has the same amplitudes as a square-integrable volume density in a larger ball. -/
theorem exists_smear (k a b : ℝ) (hab : a < b) (hb : 0 < b) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (ballVol 0 b), ∀ f t α, 0 < t → scalarAmp k (ballVol 0 b) (S f) t α = scalarAmp k μ f t α := by
  obtain ⟨η, hηsmooth, hηsupport, hηrep⟩ :=
    exists_reproducing_bump (-(k ^ 2)) (b - a) (sub_pos.mpr hab)
  have hηcompact : HasCompactSupport η := by
    change IsCompact (tsupport η)
    exact
      (isCompact_closedBall (0 : Space3) (b - a)).of_isClosed_subset
        isClosed_closure hηsupport
  obtain ⟨S, hS⟩ :=
    ballAperture_kernel_operator b μ η hηsmooth.continuous hηcompact
  have hμae : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := by
    rw [ae_iff]
    exact hμ
  refine ⟨S, ?_⟩
  intro f t α ht
  have hg : Continuous (planeWave (wv k t α)) := by
    unfold planeWave cdot
    fun_prop
  unfold scalarAmp
  rw [hS f (planeWave (wv k t α)) hg]
  apply integral_congr_ae
  filter_upwards [hμae] with y hy
  rw [ballAperture_kernel_integral a b η hηsupport y hy
    (planeWave (wv k t α))]
  have hw :
      ∑ i, wv k t α i ^ 2 = ((-(k ^ 2) : ℝ) : ℂ) := by
    simpa using ballAperture_wv_cone k t α
  rw [hηrep (wv k t α) hw y]

theorem aperture_ball_scalar (k a : ℝ) (ha : 0 < a) : IsAperture k a 0 1 (fun _ => scalarAmp k (ballVol 0 a)) := by
  classical
  letI : IsFiniteMeasure (ballVol 0 a) :=
    ballAperture_ballVol_finite 0 a
  constructor
  · intro r har s
    obtain ⟨C, hC⟩ :=
      exists_modes_of_density k a r har (ha.trans har)
        (ballVol 0 a) (ballAperture_ballVol_supported a)
        (1 : MvPolynomial (Fin 3) ℂ)
    refine ⟨C, ?_⟩
    intro f t α ht
    simpa using hC f t α ht
  · intro r' r hr' hr'a har
    obtain ⟨a₁, hr'a₁, ha₁a⟩ := exists_between hr'a
    have ha₁ : 0 < a₁ := hr'.trans hr'a₁
    letI : IsFiniteMeasure (sphereArea 0 a₁) :=
      isFiniteMeasure_sphereArea 0 a₁
    obtain ⟨B₁, F₁, hF₁, hfull₁⟩ :=
      (aperture_sphere_scalar k a₁ ha₁).full r' r
        hr' hr'a₁ (ha₁a.trans har)
    obtain ⟨S, hS⟩ :=
      exists_smear k a₁ a ha₁a ha (sphereArea 0 a₁)
        (sphereArea_compl_closedBall a₁ ha₁)
    refine ⟨(fun s => S.comp (B₁ s)), F₁, hF₁, ?_⟩
    intro s s' c t α ht
    change
      scalarAmp k (ballVol 0 a) (S (B₁ s' c)) t α = _
    rw [hS (B₁ s' c) t α ht]
    exact hfull₁ s s' c t α ht

private theorem ballAperture_polynomial (k : ℝ) (s : Fin 2) (i : Fin 3) :
    ∃ q : MvPolynomial (Fin 3) ℂ,
      ∀ w, MvPolynomial.eval w q = pol k s w i := by
  classical
  fin_cases s <;> fin_cases i
  · refine ⟨MvPolynomial.X 1, ?_⟩
    intro w
    simp [pol, polOne]
  · refine ⟨-MvPolynomial.X 0, ?_⟩
    intro w
    simp [pol, polOne]
  · refine ⟨0, ?_⟩
    intro w
    simp [pol, polOne]
  · refine ⟨(MvPolynomial.X 2 * MvPolynomial.X 0) *
        MvPolynomial.C ((k : ℂ)⁻¹), ?_⟩
    intro w
    simp [pol, polTwo, div_eq_mul_inv]
  · refine ⟨(MvPolynomial.X 2 * MvPolynomial.X 1) *
        MvPolynomial.C ((k : ℂ)⁻¹), ?_⟩
    intro w
    simp [pol, polTwo, div_eq_mul_inv]
  · refine ⟨-(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
        MvPolynomial.C ((k : ℂ)⁻¹), ?_⟩
    intro w
    simp [pol, polTwo, div_eq_mul_inv]

/-- Coordinate projections of vector-valued `L²` functions, with their a.e. formulas. -/
private theorem ballAperture_current_components (μ : Measure Space3) :
    ∃ P : Fin 3 → Lp Vec3 2 μ →L[ℂ] Lp ℂ 2 μ,
      ∀ (i : Fin 3) (f : Lp Vec3 2 μ),
        P i f =ᵐ[μ] fun y => f y i := by
  let coord (i : Fin 3) : Vec3 →ₗ[ℂ] ℂ :=
    { toFun := fun v => v i
      map_add' := by
        intro v w
        rfl
      map_smul' := by
        intro z v
        rfl }
  let coordL (i : Fin 3) : Vec3 →L[ℂ] ℂ :=
    (coord i).toContinuousLinearMap
  refine ⟨fun i => (coordL i).compLpL 2 μ, ?_⟩
  intro i f
  exact (coordL i).coeFn_compLp f

/-- The polarization amplitudes of the currents on a measure in the closed ball of radius `a` are mode sums for every larger
radius. -/
theorem exists_modes_of_current (k a r : ℝ) (hk : 0 < k) (har : a < r) (hr : 0 < r) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (s : Fin 2) :
    ∃ C : Lp Vec3 2 μ →L[ℂ] HarmSeq, ∀ f t α, 0 < t → polAmp k μ s f t α = modeSum k r (C f) t α := by
  classical
  obtain ⟨P, hP⟩ := ballAperture_current_components μ
  choose q hq using fun i : Fin 3 => ballAperture_polynomial k s i
  choose C hC using fun i : Fin 3 =>
    exists_modes_of_density k a r har hr μ hμ (q i)
  have hfield (i : Fin 3) (f : Lp Vec3 2 μ) (t α : ℝ) :
      fieldAmp k μ f i t α = scalarAmp k μ (P i f) t α := by
    unfold fieldAmp scalarAmp
    apply integral_congr_ae
    filter_upwards [hP i f] with y hy
    rw [hy]
  refine ⟨(C 0).comp (P 0) + (C 1).comp (P 1) +
      (C 2).comp (P 2), ?_⟩
  intro f t α ht
  change
    (∑ i, pol k s (wv k t α) i * fieldAmp k μ f i t α) =
      modeSum k r
        (C 0 (P 0 f) + C 1 (P 1 f) + C 2 (P 2 f)) t α
  rw [modeSum_add k r hr, modeSum_add k r hr]
  rw [← hC 0 (P 0 f) t α ht, ← hC 1 (P 1 f) t α ht,
    ← hC 2 (P 2 f) t α ht]
  simp only [Fin.sum_univ_three]
  rw [hq 0 (wv k t α), hq 1 (wv k t α), hq 2 (wv k t α)]
  rw [hfield 0 f t α, hfield 1 f t α, hfield 2 f t α]

theorem aperture_ball_maxwell (k a : ℝ) (hk : 0 < k) (ha : 0 < a) : IsAperture k a 1 2 (polAmp k (ballVol 0 a)) := by
  classical
  letI : IsFiniteMeasure (ballVol 0 a) :=
    ballAperture_ballVol_finite 0 a
  constructor
  · intro r har s
    exact exists_modes_of_current k a r hk har (ha.trans har)
      (ballVol 0 a) (ballAperture_ballVol_supported a) s
  · intro r' r hr' hr'a har
    obtain ⟨a₁, hr'a₁, ha₁a⟩ := exists_between hr'a
    obtain ⟨r₁, har₁, hr₁r⟩ := exists_between har
    have ha₁ : 0 < a₁ := hr'.trans hr'a₁
    have hr₁ : 0 < r₁ := ha.trans har₁
    letI : IsFiniteMeasure (sphereArea 0 a₁) :=
      isFiniteMeasure_sphereArea 0 a₁
    obtain ⟨B₁, F₁, hF₁, hfull₁⟩ :=
      (aperture_sphere_scalar k a₁ ha₁).full r' r₁
        hr' hr'a₁ (ha₁a.trans har₁)
    obtain ⟨D₁, D₂, hDebye⟩ :=
      exists_debye_current k a₁ a hk ha₁a ha
        (sphereArea 0 a₁) (sphereArea_compl_closedBall a₁ ha₁)
    obtain ⟨E, hE⟩ := exists_lamSq_shift k r₁ r hr₁ hr₁r
    let D : Fin 2 →
        Lp ℂ 2 (sphereArea 0 a₁) →L[ℂ] Lp Vec3 2 (ballVol 0 a) :=
      fun s => if s = 0 then D₁ else D₂
    have hD (s s' : Fin 2) (f : Lp ℂ 2 (sphereArea 0 a₁))
        (t α : ℝ) :
        polAmp k (ballVol 0 a) s (D s' f) t α =
          if s = s' then
            ((t ^ 2 + k ^ 2 : ℝ) : ℂ) *
              scalarAmp k (sphereArea 0 a₁) f t α
          else 0 := by
      have hd := hDebye f (wv k t α) (ballAperture_wv_cone k t α)
      simp only [ballAperture_wv_lamSq k t α] at hd
      fin_cases s <;> fin_cases s'
      · simpa [D, polAmp, pol, fieldAmp, scalarAmp] using hd.1
      · simpa [D, polAmp, pol, fieldAmp, scalarAmp] using hd.2.2.1
      · simpa [D, polAmp, pol, fieldAmp, scalarAmp] using hd.2.1
      · simpa [D, polAmp, pol, fieldAmp, scalarAmp] using hd.2.2.2
    let B : Fin 2 → HarmSeq →L[ℂ] Lp Vec3 2 (ballVol 0 a) :=
      fun s => (D s).comp (B₁ 0)
    let F : Fin 2 → Fin 2 → HarmSeq →L[ℂ] HarmSeq :=
      fun s s' => if s = s' then E.comp (F₁ 0 0) else 0
    refine ⟨B, F, ?_, ?_⟩
    · intro s s'
      by_cases h : s = s'
      · have hFs : F s s' = E.comp (F₁ 0 0) := by
          change (if s = s' then E.comp (F₁ 0 0) else 0) = _
          exact if_pos h
        rw [hFs]
        exact ballAperture_finite_range_comp E (F₁ 0 0) (hF₁ 0 0)
      · have hFs : F s s' = 0 := by
          change (if s = s' then E.comp (F₁ 0 0) else 0) = _
          exact if_neg h
        rw [hFs]
        change FiniteDimensional ℂ
          (LinearMap.range (0 : HarmSeq →ₗ[ℂ] HarmSeq))
        rw [LinearMap.range_zero]
        infer_instance
    · intro s s' c t α ht
      have hsphere :
          scalarAmp k (sphereArea 0 a₁) (B₁ 0 c) t α =
            modeSum k r' c t α +
              modeSum k r₁ (F₁ 0 0 c) t α := by
        simpa using hfull₁ 0 0 c t α ht
      change
        polAmp k (ballVol 0 a) s (D s' (B₁ 0 c)) t α = _
      rw [hD s s' (B₁ 0 c) t α]
      by_cases h : s = s'
      · simp only [F, if_pos h, ContinuousLinearMap.comp_apply, pow_one]
        rw [hsphere, mul_add, hE (F₁ 0 0 c) t α ht]
      · simp [F, h, ballAperture_modeSum_zero]

end MaxwellCapacity
