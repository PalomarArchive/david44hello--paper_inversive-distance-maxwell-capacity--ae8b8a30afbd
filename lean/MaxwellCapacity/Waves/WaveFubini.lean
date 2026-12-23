/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.ApertureDefs

/-! Fubini's theorem for superpositions of plane waves between two finite measures. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace MaxwellCapacity

private theorem measurable_planeWave {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Fin 3 → ℂ) (hw : Measurable w) :
    Measurable fun p : E3 × Ω => planeWave (w p.2) p.1 := by
  unfold planeWave cdot
  refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
  refine Measurable.mul ?_ ?_
  · exact ((measurable_pi_iff.1 hw) i).comp measurable_snd
  · have h : Continuous fun x : E3 => ((x i : ℝ) : ℂ) := by fun_prop
    exact h.measurable.comp measurable_fst

/-- The kernel `∫ ρ(ω) conj(e^{w'(ω)·x}) e^{w(ω)·y} dω` acts through the amplitudes of the two densities. `G` dominates the
integrand on the two balls. -/
theorem wave_fubini {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω) [SFinite τ] (μ ν : Measure Space3) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (a b : ℝ) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (w w' : Ω → Fin 3 → ℂ) (hw : Measurable w) (hw' : Measurable w') (ρ : Ω → ℂ) (hρ : Measurable ρ) (G : Ω → ℝ)
    (hG : Integrable G τ) (hbound : ∀ᵐ ω ∂τ, ∀ x ∈ Metric.closedBall (0 : Space3) b, ∀ y ∈ Metric.closedBall (0 : Space3) a,
      ‖ρ ω‖ * (‖planeWave (w' ω) x‖ * ‖planeWave (w ω) y‖) ≤ G ω)
    (f g : Space3 → ℂ) (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun ω => ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) * ∫ y, planeWave (w ω) y * f y ∂μ)) τ ∧
    ∫ x, conj (g x) * ∫ y, (∫ ω, ρ ω * (conj (planeWave (w' ω) x) * planeWave (w ω) y) ∂τ) * f y ∂μ ∂ν =
      ∫ ω, ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) * ∫ y, planeWave (w ω) y * f y ∂μ) ∂τ := by
  obtain ⟨H, hH⟩ : ∃ H : (Space3 × Space3) × Ω → ℂ, H = fun q => conj (g q.1.1) * f q.1.2 *
      (ρ q.2 * (conj (planeWave (w' q.2) q.1.1) * planeWave (w q.2) q.1.2)) := ⟨_, rfl⟩
  have hball : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Metric.closedBall (0 : Space3) b ∧ p.2 ∈ Metric.closedBall (0 : Space3) a := by
    have h1 : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : Space3) b := hν
    have h2 : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := hμ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4
    exact ⟨h3, h4⟩
  have hmeas : AEStronglyMeasurable H ((ν.prod μ).prod τ) := by
    rw [hH]
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) (AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ ?_))
    · exact Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_fst.comp_fst
    · exact hf.aestronglyMeasurable.comp_snd.comp_fst
    · exact (hρ.comp measurable_snd).aestronglyMeasurable
    · have h1 : Measurable fun q : (Space3 × Space3) × Ω => ((q.1.1, q.2) : Space3 × Ω) := by fun_prop
      have h := (measurable_planeWave w' hw').comp h1
      exact (Complex.continuous_conj.measurable.comp h).aestronglyMeasurable
    · have h1 : Measurable fun q : (Space3 × Space3) × Ω => ((q.1.2, q.2) : Space3 × Ω) := by fun_prop
      have h := (measurable_planeWave w hw).comp h1
      exact h.aestronglyMeasurable
  have hint : Integrable H ((ν.prod μ).prod τ) := by
    refine Integrable.mono' ((hg.norm.mul_prod hf.norm).mul_prod hG) hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hball, Measure.quasiMeasurePreserving_snd.ae hbound] with q h1 h2
    rw [hH]
    simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (h2 _ h1.1 _ h1.2) (by positivity)
  have hinner : ∀ ω, ∫ p, H (p, ω) ∂(ν.prod μ) =
      ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) * ∫ y, planeWave (w ω) y * f y ∂μ) := by
    intro ω
    rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul, hH]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul]
    ring
  refine ⟨hint.integral_prod_right.congr (Filter.Eventually.of_forall hinner), ?_⟩
  calc _ = ∫ x, ∫ y, ∫ ω, H ((x, y), ω) ∂τ ∂μ ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hH]
        rw [integral_const_mul]
        ring
    _ = ∫ p, ∫ ω, H (p, ω) ∂τ ∂(ν.prod μ) := (integral_prod _ hint.integral_prod_left).symm
    _ = ∫ ω, ∫ p, H (p, ω) ∂(ν.prod μ) ∂τ := integral_integral_swap hint
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hinner)

theorem norm_planeWave_wv (k t α : ℝ) (y : Space3) : ‖planeWave (wv k t α) y‖ = Real.exp (t * y 2) := by
  rw [planeWave, Complex.norm_exp]
  congr 1
  simp only [cdot, wv, waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp

theorem norm_planeWave_wv_le (k t α r : ℝ) (ht : 0 ≤ t) (y : Space3) (hy : y ∈ Metric.closedBall (0 : Space3) r) :
    ‖planeWave (wv k t α) y‖ ≤ Real.exp (t * r) := by
  rw [norm_planeWave_wv]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht)
  have h1 : ‖y‖ ≤ r := by simpa using hy
  exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y 2)).trans h1)

theorem measurable_wv (k : ℝ) : Measurable fun q : ℝ × ℝ => wv k q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold wv waveVec
  fin_cases i <;> simp <;> fun_prop

/-- Exponential decay with a polynomial factor is integrable for the high waves. -/
theorem integrable_ampHigh_exp (T₀ c : ℝ) (hT : 0 < T₀) (hc : 0 < c) (n : ℕ) :
    Integrable (fun q : ℝ × ℝ => q.1 ^ n * Real.exp (-(c * q.1))) (ampHigh T₀) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := c) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) one_pos hc
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  have h2 : Integrable (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (volume.restrict (Ioi T₀)) :=
    h1.mono_set (Ioi_subset_Ioi hT.le)
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h3 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := integrable_const _
  refine (h2.mul_prod h3).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [mul_one]

end MaxwellCapacity
