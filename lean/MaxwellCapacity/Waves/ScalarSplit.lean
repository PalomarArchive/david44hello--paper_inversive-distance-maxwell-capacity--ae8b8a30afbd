/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.TaylorRank
public import MaxwellCapacity.Waves.ApertureDefs
public import MaxwellCapacity.Waves.Sommerfeld
public import MaxwellCapacity.Waves.WaveFubini

/-! The scalar kernel between facing measures in wave form. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

/-! ### Amplitude operators of bounded families of plane waves -/

private theorem measurable_pw {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Fin 3 → ℂ) (hw : Measurable w) :
    Measurable fun p : Ω × Space3 => planeWave (w p.1) p.2 := by
  unfold planeWave cdot
  refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
  refine Measurable.mul ?_ ?_
  · exact ((measurable_pi_iff.1 hw) i).comp measurable_fst
  · have h : Continuous fun x : E3 => ((x i : ℝ) : ℂ) := by fun_prop
    exact h.measurable.comp measurable_snd

private theorem norm_pw_le (w : Fin 3 → ℂ) (W a : ℝ) (hW : ∀ i, ‖w i‖ ≤ W) (y : Space3)
    (hy : y ∈ Metric.closedBall (0 : Space3) a) : ‖planeWave w y‖ ≤ Real.exp (3 * (W * a)) := by
  have h0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  have h1 : ‖y‖ ≤ a := by simpa using hy
  rw [planeWave, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  unfold cdot
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ i ∈ Finset.univ, ‖w i * ((y i : ℝ) : ℂ)‖ ≤ W * a := by
    intro i _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hW i) ((PiLp.norm_apply_le y i).trans h1) (norm_nonneg _) h0
  refine (Finset.sum_le_sum h2).trans ?_
  simp

private theorem exists_l1_bound (μ : Measure Space3) [IsFiniteMeasure μ] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℂ 2 μ, ∫ y, ‖f y‖ ∂μ ≤ M * ‖f‖ := by
  refine ⟨(μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)).toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have hf : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable f
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) one_le_two hf
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm hf, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ?_) h
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)

private theorem exists_ampOp {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω) [IsFiniteMeasure τ]
    (μ : Measure Space3) [IsFiniteMeasure μ] (a : ℝ) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w) (W : ℝ) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (ρ : Ω → ℂ) (hρ : Measurable ρ) (R : ℝ) (hR : ∀ ω, ‖ρ ω‖ ≤ R) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 τ, ∀ f : Lp ℂ 2 μ, S f =ᵐ[τ] fun ω => ρ ω * ∫ y, planeWave (w ω) y * f y ∂μ := by
  obtain ⟨M, hM0, hM⟩ := exists_l1_bound μ
  have hball : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := hμ
  have hE : 0 ≤ Real.exp (3 * (W * a)) := (Real.exp_pos _).le
  have hint : ∀ (f : Lp ℂ 2 μ) ω, Integrable (fun y => planeWave (w ω) y * f y) μ := by
    intro f ω
    refine Integrable.bdd_mul (c := Real.exp (3 * (W * a))) ((Lp.memLp f).integrable one_le_two) ?_ ?_
    · exact ((measurable_pw w hw).comp (measurable_prodMk_left (x := ω))).aestronglyMeasurable
    · filter_upwards [hball] with y hy using norm_pw_le _ W a (hW ω) y hy
  have hbd : ∀ (f : Lp ℂ 2 μ) ω, ‖ρ ω * ∫ y, planeWave (w ω) y * f y ∂μ‖ ≤ |R| * (Real.exp (3 * (W * a)) * (M * ‖f‖)) := by
    intro f ω
    rw [norm_mul]
    refine mul_le_mul ((hR ω).trans (le_abs_self R)) ?_ (norm_nonneg _) (abs_nonneg R)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM f) hE)
    rw [← integral_const_mul]
    refine integral_mono_ae (hint f ω).norm (((Lp.memLp f).integrable one_le_two).norm.const_mul _) ?_
    filter_upwards [hball] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_pw_le _ W a (hW ω) y hy) (norm_nonneg _)
  have hmeas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun ω => ρ ω * ∫ y, planeWave (w ω) y * f y ∂μ) τ := by
    intro f
    refine (hρ.stronglyMeasurable.mul ?_).aestronglyMeasurable
    have h : StronglyMeasurable fun p : Ω × Space3 => planeWave (w p.1) p.2 * f p.2 :=
      (measurable_pw w hw).stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
    exact h.integral_prod_right'
  have hmem : ∀ f : Lp ℂ 2 μ, MemLp (fun ω => ρ ω * ∫ y, planeWave (w ω) y * f y ∂μ) 2 τ := fun f =>
    MemLp.of_bound (hmeas f) _ (Filter.Eventually.of_forall (hbd f))
  let S₀ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 τ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Pi.add_apply]
        rw [← mul_add, ← integral_add (hint f ω) (hint g ω)]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, ← integral_const_mul c]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  refine ⟨S₀.mkContinuous ((measureUnivNNReal τ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * (|R| * (Real.exp (3 * (W * a)) * M))) ?_,
    fun f => (hmem f).coeFn_toLp⟩
  intro f
  have h := Lp.norm_le_of_ae_bound (μ := τ) (p := 2) (f := (hmem f).toLp _)
    (C := |R| * (Real.exp (3 * (W * a)) * (M * ‖f‖))) (by positivity) (by
      filter_upwards [(hmem f).coeFn_toLp] with ω hω
      rw [hω]
      exact hbd f ω)
  refine h.trans (le_of_eq ?_)
  ring

/-- The operator with the kernel `∫ ρ(ω) e^{v'(ω)·x'}^* e^{v(ω)·y} dω`, wave vectors in a bounded set, is negligible. -/
theorem isNegligible_boundedWaves {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω) [IsFiniteMeasure τ]
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0) (w w' : Ω → Fin 3 → ℂ) (hw : Measurable w) (hw' : Measurable w') (W : ℝ)
    (hW : ∀ ω i, ‖w ω i‖ ≤ W) (hW' : ∀ ω i, ‖w' ω i‖ ≤ W) (κ κ' : ℂ) (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (hκ' : ∀ ω, ∑ i, w' ω i ^ 2 = κ') (ρ : Ω → ℂ) (hρ : Measurable ρ) (R : ℝ) (hR : ∀ ω, ‖ρ ω‖ ≤ R) :
    ∃ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν, IsNegligible (snum L) ∧ ∀ f g, ⟪g, L f⟫_ℂ =
      ∫ ω, ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) * ∫ y, planeWave (w ω) y * f y ∂μ) ∂τ := by
  obtain ⟨S, hS⟩ := exists_ampOp τ μ a hμ w hw W hW (fun _ => 1) measurable_const 1 (by simp)
  obtain ⟨S', hS'⟩ := exists_ampOp τ ν b hν w' hw' W hW' (fun ω => conj (ρ ω))
    (Complex.continuous_conj.measurable.comp hρ) R (fun ω => by simpa using hR ω)
  have hS1 : ∀ f : Lp ℂ 2 μ, S f =ᵐ[τ] fun ω => ∫ y, planeWave (w ω) y * f y ∂μ := by
    intro f
    filter_upwards [hS f] with ω h
    rw [h, one_mul]
  obtain ⟨C, q, hC, hq, hb⟩ := snum_boundedWaves_le τ μ a hμ w hw W hW κ hκ S hS1
  refine ⟨ContinuousLinearMap.adjoint S' ∘L S, ?_, ?_⟩
  · refine isNegligible_of_factorial _ (snum_antitone _) 1
      (‖ContinuousLinearMap.adjoint S'‖ * C * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)‖) q fun J => ?_
    have h1 := snum_comp_comp_le (ContinuousLinearMap.adjoint S') S (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) ((J + 1) * (J + 2))
    rw [ContinuousLinearMap.comp_id] at h1
    rw [one_mul]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb J) (norm_nonneg (ContinuousLinearMap.adjoint S')))
      (norm_nonneg (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)))
    refine h2.trans (le_of_eq ?_)
    ring
  · intro f g
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hS1 f, hS' g] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply', map_mul, Complex.conj_conj, mul_assoc]

/-! ### One family for all waves: evanescent for `t > 0`, propagating for `-k < t ≤ 0` -/

private noncomputable def vert (t : ℝ) : ℂ := if 0 < t then (t : ℂ) else I * t

private noncomputable def phase_local (t : ℝ) : ℂ := if 0 < t then 1 else I

private noncomputable def transv (k t : ℝ) : ℝ := √(k ^ 2 + t * |t|)

private noncomputable def allW (k : ℝ) (q : ℝ × ℝ) : Fin 3 → ℂ := waveVec (transv k q.1 : ℝ) (vert q.1) q.2

private noncomputable def allW' (k : ℝ) (q : ℝ × ℝ) : Fin 3 → ℂ := waveVec (transv k q.1 : ℝ) (conj (vert q.1)) q.2

private noncomputable def allRho (d : ℝ) (q : ℝ × ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * (phase_local q.1 * cexp (-(vert q.1 * d)))

private noncomputable def allM (k : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (-k))).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

private noncomputable def lowM (k T₀ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-k) T₀)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

private theorem vert_pos {t : ℝ} (ht : 0 < t) : vert t = t := by simp [vert, ht]

private theorem vert_nonpos {t : ℝ} (ht : t ≤ 0) : vert t = I * t := by simp [vert, not_lt.2 ht]

private theorem phase_pos {t : ℝ} (ht : 0 < t) : phase_local t = 1 := by simp [phase_local, ht]

private theorem phase_nonpos {t : ℝ} (ht : t ≤ 0) : phase_local t = I := by simp [phase_local, not_lt.2 ht]

private theorem transv_pos (k : ℝ) {t : ℝ} (ht : 0 < t) : transv k t = √(t ^ 2 + k ^ 2) := by
  rw [transv, abs_of_pos ht]
  congr 1
  ring

private theorem transv_nonpos (k : ℝ) {t : ℝ} (ht : t ≤ 0) : transv k t = √(k ^ 2 - t ^ 2) := by
  rw [transv, abs_of_nonpos ht]
  congr 1
  ring

private theorem norm_phase (t : ℝ) : ‖phase_local t‖ = 1 := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [phase_pos ht, norm_one]
  · rw [phase_nonpos ht, Complex.norm_I]

private theorem norm_vert (t : ℝ) : ‖vert t‖ = |t| := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [vert_pos ht, Complex.norm_real, Real.norm_eq_abs]
  · rw [vert_nonpos ht, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem vert_sq (t : ℝ) : vert t ^ 2 = ((t * |t| : ℝ) : ℂ) := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [vert_pos ht, abs_of_pos ht]
    push_cast
    ring
  · rw [vert_nonpos ht, abs_of_nonpos ht, mul_pow, Complex.I_sq]
    push_cast
    ring

private theorem measurable_vert : Measurable vert := by
  unfold vert
  exact Measurable.ite measurableSet_Ioi Complex.measurable_ofReal (Complex.measurable_ofReal.const_mul I)

private theorem measurable_phase : Measurable phase_local := by
  unfold phase_local
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem measurable_transv (k : ℝ) : Measurable (transv k) := by
  have h : Continuous (transv k) := by
    unfold transv
    fun_prop
  exact h.measurable

private theorem measurable_waveVec (lam v : ℝ × ℝ → ℂ) (hlam : Measurable lam) (hv : Measurable v) :
    Measurable fun q : ℝ × ℝ => waveVec (lam q) (v q) q.2 := by
  have hc : Measurable fun q : ℝ × ℝ => ((Real.cos q.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_cos.comp measurable_snd)
  have hs : Measurable fun q : ℝ × ℝ => ((Real.sin q.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_sin.comp measurable_snd)
  refine measurable_pi_iff.2 fun i => ?_
  unfold waveVec
  fin_cases i
  · exact (hlam.const_mul I).mul hc
  · exact (hlam.const_mul I).mul hs
  · exact hv

private theorem measurable_allW (k : ℝ) : Measurable (allW k) :=
  measurable_waveVec _ _ (Complex.measurable_ofReal.comp ((measurable_transv k).comp measurable_fst))
    (measurable_vert.comp measurable_fst)

private theorem measurable_allW' (k : ℝ) : Measurable (allW' k) :=
  measurable_waveVec _ _ (Complex.measurable_ofReal.comp ((measurable_transv k).comp measurable_fst))
    (Complex.continuous_conj.measurable.comp (measurable_vert.comp measurable_fst))

private theorem measurable_allRho (d : ℝ) : Measurable (allRho d) := by
  have h1 : Measurable fun q : ℝ × ℝ => vert q.1 := measurable_vert.comp measurable_fst
  have h2 : Measurable fun q : ℝ × ℝ => phase_local q.1 := measurable_phase.comp measurable_fst
  exact (h2.mul (Complex.measurable_exp.comp (h1.mul_const (d : ℂ)).neg)).const_mul _

private theorem planeWave_mirror_gen (lam : ℝ) (v : ℂ) (α d : ℝ) (x y : Space3) :
    planeWave (-(waveVec lam v α)) (mirror d x - y) =
      cexp (-(v * d)) * (conj (planeWave (waveVec lam (conj v) α) x) * planeWave (waveVec lam v α) y) := by
  rw [planeWave, planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [cdot, waveVec, mirror, Fin.sum_univ_three, Pi.neg_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  push_cast
  ring

private theorem allRho_mul (k d : ℝ) (q : ℝ × ℝ) (x y : Space3) :
    allRho d q * (conj (planeWave (allW' k q) x) * planeWave (allW k q) y) =
      (1 / (2 * (Real.pi : ℂ))) * (phase_local q.1 * planeWave (-(allW k q)) (mirror d x - y)) := by
  unfold allRho allW allW'
  rw [planeWave_mirror_gen]
  ring

private theorem norm_wave_le (k c : ℝ) (hc : 0 < c) (q : ℝ × ℝ) (X : Space3) (hX : c ≤ X 2) :
    ‖phase_local q.1 * planeWave (-(allW k q)) X‖ ≤ Real.exp (-(c * q.1)) := by
  rw [norm_mul, norm_phase, one_mul, planeWave, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h : (cdot (-(allW k q)) X).re = -((vert q.1).re * X 2) := by
    simp only [cdot, allW, waveVec, Fin.sum_univ_three, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    simp
  rw [h]
  rcases lt_or_ge 0 q.1 with ht | ht
  · rw [vert_pos ht, Complex.ofReal_re]
    have h1 := mul_le_mul_of_nonneg_left hX ht.le
    linarith
  · have h0 : (vert q.1).re = 0 := by simp [vert_nonpos ht]
    have h1 := mul_nonneg hc.le (neg_nonneg.2 ht)
    rw [h0]
    linarith

private theorem integrable_allM_exp (k c : ℝ) (hc : 0 < c) :
    Integrable (fun q : ℝ × ℝ => Real.exp (-(c * q.1))) (allM k) := by
  have h2 : Integrable (fun t : ℝ => Real.exp (-(c * t))) (volume.restrict (Ioi (-k))) := by
    have h : Integrable (fun t : ℝ => Real.exp (-c * t)) (volume.restrict (Ioi (-k))) := exp_neg_integrableOn_Ioi (-k) hc
    simpa only [neg_mul] using h
  have h3 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := integrable_const _
  refine (h2.mul_prod h3).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [mul_one]

/-- The outgoing kernel as one integral over all waves. -/
private theorem outgoing_eq (k : ℝ) (hk : 0 ≤ k) (X : Space3) (hX : 0 < X 2) :
    outgoing k X = ∫ q, (1 / (2 * (Real.pi : ℂ))) * (phase_local q.1 * planeWave (-(allW k q)) X) ∂allM k := by
  have hm : Measurable fun q : ℝ × ℝ => phase_local q.1 * planeWave (-(allW k q)) X := by
    have h1 := (measurable_pw (fun q : ℝ × ℝ => -(allW k q)) (measurable_allW k).neg).comp
      (measurable_prodMk_right (y := X) : Measurable fun q : ℝ × ℝ => (q, X))
    exact (measurable_phase.comp measurable_fst).mul h1
  have hint : Integrable (fun q : ℝ × ℝ => phase_local q.1 * planeWave (-(allW k q)) X) (allM k) :=
    Integrable.mono' (integrable_allM_exp k (X 2) hX) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => norm_wave_le k (X 2) hX q X le_rfl)
  have hs : ∀ α : ℝ, IntegrableOn (fun t : ℝ => phase_local t * planeWave (-(allW k (t, α))) X) (Ioi (-k)) := by
    intro α
    refine Integrable.mono' (exp_neg_integrableOn_Ioi (-k) hX)
      (hm.comp (measurable_prodMk_right (y := α))).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h := norm_wave_le k (X 2) hX (t, α) X le_rfl
    simpa only [neg_mul] using h
  have h0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hk' : -k ≤ 0 := neg_nonpos.2 hk
  rw [integral_const_mul, allM, integral_prod_symm _ hint, outgoing, helmholtz_plane_waves k hk X hX,
    intervalIntegral.integral_of_le h0]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
  simp only
  rw [← Ioc_union_Ioi_eq_Ioi hk', setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((hs α).mono_set Ioc_subset_Ioi_self) ((hs α).mono_set (Ioi_subset_Ioi hk')), add_comm]
  congr 1
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := k)
      (fun t : ℝ => planeWave (-(waveVec (√(k ^ 2 - t ^ 2) : ℝ) (I * t) α)) X)
    simp only [neg_sq, Complex.ofReal_neg, mul_neg, neg_zero] at h
    rw [h, intervalIntegral.integral_of_le hk', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [allW]
    rw [phase_nonpos ht.2, vert_nonpos ht.2, transv_nonpos k ht.2]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    simp only [allW]
    rw [phase_pos ht', vert_pos ht', transv_pos k ht', one_mul]

private theorem coord_le (r : ℝ) (x : Space3) (hx : x ∈ Metric.closedBall (0 : Space3) r) : x 2 ≤ r := by
  have h1 : ‖x‖ ≤ r := by simpa using hx
  exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x 2)).trans h1)

private theorem gap_le (a b d : ℝ) (x y : Space3) (hx : x ∈ Metric.closedBall (0 : Space3) b)
    (hy : y ∈ Metric.closedBall (0 : Space3) a) : d - a - b ≤ (mirror d x - y) 2 := by
  have h1 := coord_le b x hx
  have h2 := coord_le a y hy
  have h : (mirror d x - y) 2 = d - x 2 - y 2 := by simp [mirror]
  rw [h]
  linarith

/-- The form of the whole operator as one integral over all waves. -/
private theorem inner_eq_all (k a b d : ℝ) (hk : 0 ≤ k) (hd : a + b < d) (μ ν : Measure Space3) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hK : ∀ f, K f =ᵐ[ν] fun x => ∫ y, outgoing k (mirror d x - y) * f y ∂μ)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    Integrable (fun q => allRho d q * (conj (∫ x, planeWave (allW' k q) x * g x ∂ν) * ∫ y, planeWave (allW k q) y * f y ∂μ))
      (allM k) ∧
    ⟪g, K f⟫_ℂ = ∫ q, allRho d q * (conj (∫ x, planeWave (allW' k q) x * g x ∂ν) *
      ∫ y, planeWave (allW k q) y * f y ∂μ) ∂allM k := by
  have hc : 0 < d - a - b := by linarith
  haveI : SFinite (allM k) := by
    unfold allM
    infer_instance
  obtain ⟨h1, h2⟩ := wave_fubini (allM k) μ ν a b hμ hν (allW k) (allW' k) (measurable_allW k) (measurable_allW' k)
    (allRho d) (measurable_allRho d) (fun q => ‖(1 / (2 * (Real.pi : ℂ)))‖ * Real.exp (-((d - a - b) * q.1)))
    ((integrable_allM_exp k _ hc).const_mul _) (Filter.Eventually.of_forall fun q x hx y hy => by
      have h : ‖allRho d q‖ * (‖planeWave (allW' k q) x‖ * ‖planeWave (allW k q) y‖) =
          ‖allRho d q * (conj (planeWave (allW' k q) x) * planeWave (allW k q) y)‖ := by
        rw [norm_mul, norm_mul, RCLike.norm_conj]
      rw [h, allRho_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_wave_le k _ hc q _ (gap_le a b d x y hx hy)) (norm_nonneg _))
    f g ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two)
  refine ⟨h1, ?_⟩
  rw [← h2, L2.inner_def]
  refine integral_congr_ae ?_
  have hballν : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : Space3) b := hν
  have hballμ : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := hμ
  filter_upwards [hK f, hballν] with x hx hxb
  rw [RCLike.inner_apply', hx]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hballμ] with y hy
  rw [outgoing_eq k hk _ (hc.trans_le (gap_le a b d x y hxb hy))]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => (allRho_mul k d q x y).symm)

/-! ### The low waves -/

private theorem sum_waveVec_sq (lam : ℝ) (v : ℂ) (α : ℝ) : ∑ i, waveVec lam v α i ^ 2 = v ^ 2 - (lam : ℂ) ^ 2 := by
  have h : ((Real.cos α : ℝ) : ℂ) ^ 2 + ((Real.sin α : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  simp only [waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((lam : ℂ) ^ 2 * I ^ 2) * h + (lam : ℂ) ^ 2 * Complex.I_sq

private theorem transv_sq (k t : ℝ) (hk : 0 ≤ k) (ht : -k ≤ t) :
    (transv k t : ℂ) ^ 2 = (k : ℂ) ^ 2 + ((t * |t| : ℝ) : ℂ) := by
  have h : 0 ≤ k ^ 2 + t * |t| := by
    rcases le_total 0 t with h0 | h0
    · positivity
    · rw [abs_of_nonpos h0]
      nlinarith
  rw [transv, ← Complex.ofReal_pow, Real.sq_sqrt h]
  push_cast
  ring

private theorem cone_allW (k : ℝ) (hk : 0 ≤ k) (q : ℝ × ℝ) (hq : -k ≤ q.1) : ∑ i, allW k q i ^ 2 = -(k : ℂ) ^ 2 := by
  rw [allW, sum_waveVec_sq, vert_sq, transv_sq k q.1 hk hq]
  ring

private theorem cone_allW' (k : ℝ) (hk : 0 ≤ k) (q : ℝ × ℝ) (hq : -k ≤ q.1) : ∑ i, allW' k q i ^ 2 = -(k : ℂ) ^ 2 := by
  rw [allW', sum_waveVec_sq, ← map_pow, vert_sq, Complex.conj_ofReal, transv_sq k q.1 hk hq]
  ring

private theorem norm_waveVec_le (lam : ℝ) (v : ℂ) (α W : ℝ) (h1 : |lam| ≤ W) (h2 : ‖v‖ ≤ W) (i : Fin 3) :
    ‖waveVec lam v α i‖ ≤ W := by
  have h3 : ∀ s : ℝ, |s| ≤ 1 → ‖I * (lam : ℂ) * (s : ℂ)‖ ≤ W := by
    intro s hs
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans h1
  unfold waveVec
  fin_cases i
  · exact h3 _ (Real.abs_cos_le_one α)
  · exact h3 _ (Real.abs_sin_le_one α)
  · exact h2

private theorem abs_transv_le (k T₀ t : ℝ) (hk : 0 ≤ k) (hT : 0 < T₀) (h2 : t ≤ T₀) : |transv k t| ≤ k + T₀ := by
  rw [transv, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have hkT : 0 ≤ k * T₀ := mul_nonneg hk hT.le
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    nlinarith
  · rw [abs_of_nonpos h0]
    nlinarith [sq_nonneg t, sq_nonneg T₀]

private theorem norm_vert_le (k T₀ t : ℝ) (hk : 0 ≤ k) (hT : 0 < T₀) (h1 : -k ≤ t) (h2 : t ≤ T₀) : ‖vert t‖ ≤ k + T₀ := by
  rw [norm_vert, abs_le]
  constructor <;> linarith

private theorem norm_allRho_le (d W : ℝ) (q : ℝ × ℝ) (h : ‖vert q.1‖ ≤ W) :
    ‖allRho d q‖ ≤ ‖(1 / (2 * (Real.pi : ℂ)))‖ * Real.exp (W * |d|) := by
  rw [allRho, norm_mul, norm_mul, norm_phase, one_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)) (norm_nonneg _)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg d)

private theorem allM_split (k T₀ : ℝ) (hk : 0 ≤ k) (hT : 0 < T₀) : allM k = lowM k T₀ + ampHigh T₀ := by
  have h : -k ≤ T₀ := by linarith
  rw [allM, lowM, ampHigh, ← Measure.add_prod, ← Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi h]

/-- For the high waves the family is the one of the definition of the amplitudes. -/
private theorem high_integrand (k d : ℝ) (μ ν : Measure Space3) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) (q : ℝ × ℝ) (hq : 0 < q.1) :
    allRho d q * (conj (∫ x, planeWave (allW' k q) x * g x ∂ν) * ∫ y, planeWave (allW k q) y * f y ∂μ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 0 : ℝ) : ℂ) *
        (conj (scalarAmp k ν g q.1 q.2) * scalarAmp k μ f q.1 q.2)) := by
  have h1 : allW k q = wv k q.1 q.2 := by rw [allW, wv, vert_pos hq, transv_pos k hq]
  have h2 : allW' k q = wv k q.1 q.2 := by rw [allW', wv, vert_pos hq, transv_pos k hq, Complex.conj_ofReal]
  have h3 : allRho d q = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.exp (-(q.1 * d)) : ℝ) : ℂ) := by
    rw [allRho, vert_pos hq, phase_pos hq, one_mul]
    push_cast
    rfl
  rw [h1, h2, h3, pow_zero, div_one, scalarAmp, scalarAmp, mul_assoc]

theorem scalar_split (k a b d : ℝ) (hk : 0 ≤ k) (hd : a + b < d) (μ ν : Measure Space3) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hK : ∀ f, K f =ᵐ[ν] fun x => ∫ y, outgoing k (mirror d x - y) * f y ∂μ) :
    HasWaveForm k d 0 1 (fun _ => ((1 / (2 * Real.pi) : ℝ) : ℂ)) (fun _ => scalarAmp k μ) (fun _ => scalarAmp k ν) K := by
  intro T₀ hT
  obtain ⟨clip, hclip⟩ : ∃ clip : ℝ × ℝ → ℝ × ℝ, clip = fun q => (max (-k) (min T₀ q.1), q.2) := ⟨_, rfl⟩
  have hmeas : Measurable clip := by
    rw [hclip]
    exact (measurable_const.max (measurable_const.min measurable_fst)).prodMk measurable_snd
  have hc1 : ∀ q, -k ≤ (clip q).1 := by
    intro q
    rw [hclip]
    exact le_max_left _ _
  have hc2 : ∀ q, (clip q).1 ≤ T₀ := by
    intro q
    rw [hclip]
    exact max_le (by linarith) (min_le_left _ _)
  have hv : ∀ q, ‖vert (clip q).1‖ ≤ k + T₀ := fun q => norm_vert_le k T₀ _ hk hT (hc1 q) (hc2 q)
  have ht : ∀ q, |transv k (clip q).1| ≤ k + T₀ := fun q => abs_transv_le k T₀ _ hk hT (hc2 q)
  haveI : IsFiniteMeasure (lowM k T₀) := by
    unfold lowM
    infer_instance
  obtain ⟨K', hK', hform⟩ := isNegligible_boundedWaves (lowM k T₀) μ ν a b hμ hν (fun q => allW k (clip q))
    (fun q => allW' k (clip q)) ((measurable_allW k).comp hmeas) ((measurable_allW' k).comp hmeas) (k + T₀)
    (fun q i => norm_waveVec_le _ _ _ _ (ht q) (hv q) i)
    (fun q i => norm_waveVec_le _ _ _ _ (ht q) (by rw [RCLike.norm_conj]; exact hv q) i) (-(k : ℂ) ^ 2) (-(k : ℂ) ^ 2)
    (fun q => cone_allW k hk _ (hc1 q)) (fun q => cone_allW' k hk _ (hc1 q)) (fun q => allRho d (clip q))
    ((measurable_allRho d).comp hmeas) _ (fun q => norm_allRho_le d (k + T₀) _ (hv q))
  refine ⟨K', hK', fun f g => ?_⟩
  obtain ⟨h1, h2⟩ := inner_eq_all k a b d hk hd μ ν hμ hν K hK f g
  rw [allM_split k T₀ hk hT] at h1 h2
  rw [integral_add_measure h1.left_of_add_measure h1.right_of_add_measure] at h2
  have hmemlow : ∀ᵐ q ∂lowM k T₀, q.1 ∈ Ioc (-k) T₀ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hmemhigh : ∀ᵐ q ∂ampHigh T₀, q.1 ∈ Ioi T₀ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hlow : ⟪g, K' f⟫_ℂ = ∫ q, allRho d q * (conj (∫ x, planeWave (allW' k q) x * g x ∂ν) *
      ∫ y, planeWave (allW k q) y * f y ∂μ) ∂lowM k T₀ := by
    rw [hform]
    refine integral_congr_ae ?_
    filter_upwards [hmemlow] with q hq
    have h : clip q = q := by
      rw [hclip]
      simp only [min_eq_right hq.2, max_eq_right hq.1.le]
    rw [h]
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, h2, hlow, add_sub_cancel_left, Fin.sum_univ_one, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hmemhigh] with q hq
  exact high_integrand k d μ ν f g q (hT.trans hq)

end MaxwellCapacity
