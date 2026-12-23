/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.ApertureDefs
public import MaxwellCapacity.Waves.Sommerfeld

/-! The dyadic kernel as a superposition of plane waves. -/

@[expose] public noncomputable section

open MeasureTheory Set Complex
open scoped Topology

set_option maxHeartbeats 800000

namespace MaxwellCapacity

private def evanescentPart (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ)
    (x : Space3) (α : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ρ (wv k t α) * planeWave (-(wv k t α)) x

private def propagatingPart (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ)
    (x : Space3) (α : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..k,
    ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) *
      planeWave (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x

private def angularPart (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ)
    (x : Space3) (α : ℝ) : ℂ :=
  evanescentPart k ρ x α + I * propagatingPart k ρ x α

private def waveIntegral (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ)
    (x : Space3) : ℂ :=
  ∫ α in (0 : ℝ)..(2 * Real.pi), angularPart k ρ x α

/-- Integrability needed for addition of two weighted superpositions. -/
private def WaveIntegrable (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ)
    (x : Space3) : Prop :=
  (∀ α : ℝ, Integrable
    (fun t => ρ (wv k t α) * planeWave (-(wv k t α)) x)
    (volume.restrict (Ioi (0 : ℝ)))) ∧
  (∀ α : ℝ, IntervalIntegrable
    (fun u =>
      ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) *
        planeWave (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x)
    volume 0 k) ∧
  IntervalIntegrable (fun α => angularPart k ρ x α)
    volume 0 (2 * Real.pi)

private theorem angularPart_const_mul (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (c : ℂ) (α : ℝ) :
    angularPart k (fun w => c * ρ w) x α =
      c * angularPart k ρ x α := by
  unfold angularPart evanescentPart propagatingPart
  simp_rw [mul_assoc, integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

private theorem waveIntegral_const_mul (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (c : ℂ) :
    waveIntegral k (fun w => c * ρ w) x =
      c * waveIntegral k ρ x := by
  unfold waveIntegral
  simp_rw [angularPart_const_mul]
  rw [intervalIntegral.integral_const_mul]

private theorem waveIntegrable_const_mul (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (c : ℂ)
    (hρ : WaveIntegrable k ρ x) :
    WaveIntegrable k (fun w => c * ρ w) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro α
    simpa only [mul_assoc] using (hρ.1 α).const_mul c
  · intro α
    simpa only [mul_assoc] using (hρ.2.1 α).const_mul c
  · change IntervalIntegrable
      (fun α => angularPart k (fun w => c * ρ w) x α)
      volume 0 (2 * Real.pi)
    simp_rw [angularPart_const_mul]
    exact hρ.2.2.const_mul c

private theorem waveIntegral_add (k : ℝ)
    (ρ σ : (Fin 3 → ℂ) → ℂ) (x : Space3)
    (hρ : WaveIntegrable k ρ x) (hσ : WaveIntegrable k σ x) :
    waveIntegral k (fun w => ρ w + σ w) x =
      waveIntegral k ρ x + waveIntegral k σ x := by
  have hadd : ∀ α : ℝ,
      angularPart k (fun w => ρ w + σ w) x α =
        angularPart k ρ x α + angularPart k σ x α := by
    intro α
    unfold angularPart evanescentPart propagatingPart
    simp_rw [add_mul]
    rw [integral_add (hρ.1 α) (hσ.1 α),
      intervalIntegral.integral_add (hρ.2.1 α) (hσ.2.1 α)]
    ring
  unfold waveIntegral
  simp_rw [hadd]
  exact intervalIntegral.integral_add hρ.2.2 hσ.2.2

private theorem waveIntegral_linearCombination (k : ℝ)
    (ρ σ : (Fin 3 → ℂ) → ℂ) (x : Space3) (c d : ℂ)
    (hρ : WaveIntegrable k ρ x) (hσ : WaveIntegrable k σ x) :
    waveIntegral k (fun w => c * ρ w + d * σ w) x =
      c * waveIntegral k ρ x + d * waveIntegral k σ x := by
  calc
    _ = waveIntegral k (fun w => c * ρ w) x +
        waveIntegral k (fun w => d * σ w) x :=
      waveIntegral_add k (fun w => c * ρ w) (fun w => d * σ w) x
        (waveIntegrable_const_mul k ρ x c hρ)
        (waveIntegrable_const_mul k σ x d hσ)
    _ = _ := by
      rw [waveIntegral_const_mul, waveIntegral_const_mul]

private theorem continuous_planeWave_wavevector (x : Space3) :
    Continuous (fun w : Fin 3 → ℂ => planeWave w x) := by
  unfold planeWave cdot
  fun_prop

private theorem continuous_planeWave_joint :
    Continuous (fun q : (Fin 3 → ℂ) × Space3 =>
      planeWave q.1 q.2) := by
  unfold planeWave cdot
  fun_prop

private theorem continuous_wv_vertical (k α : ℝ) :
    Continuous (fun t : ℝ => wv k t α) := by
  apply continuous_pi
  intro l
  fin_cases l <;> simp [wv, waveVec] <;> fun_prop

private theorem continuous_wv_angular (k t : ℝ) :
    Continuous (fun α : ℝ => wv k t α) := by
  apply continuous_pi
  intro l
  fin_cases l <;> simp [wv, waveVec] <;> fun_prop

/-- The propagating inner integral is integrable for every continuous weight. -/
private theorem propagating_inner_integrable (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (hρ : Continuous ρ) :
    ∀ α : ℝ, IntervalIntegrable
      (fun u =>
        ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) *
          planeWave
            (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x)
      volume 0 k := by
  intro α
  have hw : Continuous (fun u : ℝ =>
      waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) := by
    apply continuous_pi
    intro l
    fin_cases l <;> simp [waveVec] <;> fun_prop
  have hexp : Continuous (fun u : ℝ =>
      planeWave
        (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x) :=
    (continuous_planeWave_wavevector x).comp hw.neg
  exact ((hρ.comp hw).mul hexp).intervalIntegrable 0 k

/-- Evanescent plane waves have exactly the required vertical exponential decay. -/
private theorem norm_planeWave_neg_wv (k t α : ℝ) (x : Space3) :
    ‖planeWave (-(wv k t α)) x‖ = Real.exp (-(t * x 2)) := by
  simp [planeWave, Complex.norm_exp, cdot, wv, waveVec,
    Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]

/-- Every component of the evanescent wave vector has at most linear growth. -/
private theorem norm_wv_le (k t α : ℝ) (ht : 0 ≤ t) (i : Fin 3) :
    ‖wv k t α i‖ ≤ t + |k| := by
  have hsqrt : √(t ^ 2 + k ^ 2) ≤ t + |k| := by
    have hsquare :
        (√(t ^ 2 + k ^ 2)) ^ 2 = t ^ 2 + k ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg k))
    have habs : |k| ^ 2 = k ^ 2 := sq_abs k
    have hcross : 0 ≤ t * |k| := mul_nonneg ht (abs_nonneg k)
    have hright : 0 ≤ t + |k| := add_nonneg ht (abs_nonneg k)
    have hleft : 0 ≤ √(t ^ 2 + k ^ 2) := Real.sqrt_nonneg _
    nlinarith
  fin_cases i
  · calc
      ‖wv k t α 0‖ = √(t ^ 2 + k ^ 2) * |Real.cos α| := by
        change
          ‖I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ)‖ = _
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg (t ^ 2 + k ^ 2)), one_mul]
      _ ≤ √(t ^ 2 + k ^ 2) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one α)
      _ ≤ t + |k| := hsqrt
  · calc
      ‖wv k t α 1‖ = √(t ^ 2 + k ^ 2) * |Real.sin α| := by
        change
          ‖I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ)‖ = _
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg (t ^ 2 + k ^ 2)), one_mul]
      _ ≤ √(t ^ 2 + k ^ 2) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one α)
      _ ≤ t + |k| := hsqrt
  · calc
      ‖wv k t α 2‖ = t := by
        simp [wv, waveVec, Real.norm_eq_abs, abs_of_nonneg ht]
      _ ≤ t + |k| := le_add_of_nonneg_right (abs_nonneg k)

private theorem norm_wv_mul_le (k t α : ℝ) (ht : 0 ≤ t)
    (i j : Fin 3) :
    ‖wv k t α i * wv k t α j‖ ≤ (t + |k|) ^ 2 := by
  rw [norm_mul, pow_two]
  exact mul_le_mul (norm_wv_le k t α ht i) (norm_wv_le k t α ht j)
    (norm_nonneg _) (add_nonneg ht (abs_nonneg k))

/-- Polynomial factors are integrable against positive exponential decay. -/
private theorem integrable_power_exp_decay (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Integrable
      (fun t : ℝ => t ^ n * Real.exp (-(t * δ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h :
      IntegrableOn
        (fun t : ℝ => t ^ (n : ℝ) * Real.exp (-δ * t ^ (1 : ℝ)))
        (Ioi (0 : ℝ)) := by
    first
    | exact Real.integrableOn_rpow_mul_exp_neg_mul_rpow
        hn (by norm_num) hδ
    | exact integrableOn_rpow_mul_exp_neg_mul_rpow
        hn (by norm_num) hδ
  have hfun :
      (fun t : ℝ => t ^ (n : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) =
        (fun t : ℝ => t ^ n * Real.exp (-(t * δ))) := by
    funext t
    simp only [Real.rpow_natCast, Real.rpow_one]
    congr 2
    ring
  rw [hfun] at h
  exact h

private theorem integrable_quadratic_exp_decay (k δ : ℝ) (hδ : 0 < δ) :
    Integrable
      (fun t : ℝ => (t + |k|) ^ 2 * Real.exp (-(t * δ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have h0 := integrable_power_exp_decay δ hδ 0
  have h1 := integrable_power_exp_decay δ hδ 1
  have h2 := integrable_power_exp_decay δ hδ 2
  have h :=
    (h2.add (h1.const_mul (2 * |k|))).add (h0.const_mul (|k| ^ 2))
  apply h.congr
  filter_upwards [] with t
  simp only [Pi.add_apply]
  ring

private theorem evanescent_scalar_integrable (k α : ℝ)
    (x : Space3) (hx : 0 < x 2) :
    Integrable
      (fun t : ℝ => planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hw : Continuous (fun t : ℝ => wv k t α) :=
    continuous_wv_vertical k α
  have hf : Continuous (fun t : ℝ => planeWave (-(wv k t α)) x) :=
    (continuous_planeWave_wavevector x).comp hw.neg
  have hdecay := integrable_power_exp_decay (x 2) hx 0
  simp only [pow_zero, one_mul] at hdecay
  refine hdecay.mono' hf.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [norm_planeWave_neg_wv]

private theorem evanescent_quadratic_integrable (k α : ℝ)
    (x : Space3) (hx : 0 < x 2) (i j : Fin 3) :
    Integrable
      (fun t : ℝ =>
        (wv k t α i * wv k t α j) * planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hw : Continuous (fun t : ℝ => wv k t α) :=
    continuous_wv_vertical k α
  have hρ : Continuous (fun w : Fin 3 → ℂ => w i * w j) := by
    fun_prop
  have hf : Continuous (fun t : ℝ =>
      (wv k t α i * wv k t α j) * planeWave (-(wv k t α)) x) :=
    (hρ.comp hw).mul ((continuous_planeWave_wavevector x).comp hw.neg)
  have hbound := integrable_quadratic_exp_decay k (x 2) hx
  refine hbound.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_planeWave_neg_wv]
  exact mul_le_mul_of_nonneg_right
    (norm_wv_mul_le k t α (le_of_lt ht) i j) (Real.exp_nonneg _)

/-- An angularly uniform integrable bound gives continuity of the evanescent part. -/
private theorem evanescentPart_continuous_of_bound (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (hρ : Continuous ρ)
    (B : ℝ → ℝ)
    (hB : Integrable
      (fun t : ℝ => B t * Real.exp (-(t * x 2)))
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t : ℝ, 0 < t → ∀ α : ℝ, ‖ρ (wv k t α)‖ ≤ B t) :
    Continuous (evanescentPart k ρ x) := by
  have hvertical : ∀ α : ℝ, Continuous
      (fun t : ℝ => ρ (wv k t α) * planeWave (-(wv k t α)) x) := by
    intro α
    have hw := continuous_wv_vertical k α
    exact (hρ.comp hw).mul
      ((continuous_planeWave_wavevector x).comp hw.neg)
  have hangular : ∀ t : ℝ, Continuous
      (fun α : ℝ => ρ (wv k t α) * planeWave (-(wv k t α)) x) := by
    intro t
    have hw := continuous_wv_angular k t
    exact (hρ.comp hw).mul
      ((continuous_planeWave_wavevector x).comp hw.neg)
  rw [continuous_iff_continuousAt]
  intro α₀
  change ContinuousAt
    (fun α : ℝ =>
      ∫ t in Ioi (0 : ℝ),
        ρ (wv k t α) * planeWave (-(wv k t α)) x) α₀
  apply continuousAt_of_dominated
    (bound := fun t : ℝ => B t * Real.exp (-(t * x 2)))
  · filter_upwards [] with α
    exact (hvertical α).aestronglyMeasurable
  · filter_upwards [] with α
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_planeWave_neg_wv]
    exact mul_le_mul_of_nonneg_right
      (hbound t ht α) (Real.exp_nonneg _)
  · exact hB
  · filter_upwards [] with t
    exact (hangular t).continuousAt

/-- The propagating part depends continuously on the azimuth. -/
private theorem propagatingPart_continuous (k : ℝ) (hk : 0 ≤ k)
    (ρ : (Fin 3 → ℂ) → ℂ) (x : Space3) (hρ : Continuous ρ) :
    Continuous (propagatingPart k ρ x) := by
  have hw : Continuous (fun q : ℝ × ℝ =>
      waveVec (√(k ^ 2 - q.2 ^ 2) : ℝ) (-(I * q.2)) q.1) := by
    apply continuous_pi
    intro l
    fin_cases l <;> simp [waveVec] <;> fun_prop
  have hf : Continuous (fun q : ℝ × ℝ =>
      ρ (waveVec (√(k ^ 2 - q.2 ^ 2) : ℝ) (-(I * q.2)) q.1) *
        planeWave
          (-(waveVec (√(k ^ 2 - q.2 ^ 2) : ℝ) (-(I * q.2)) q.1)) x) :=
    (hρ.comp hw).mul
      ((continuous_planeWave_wavevector x).comp hw.neg)
  have hset : Continuous (fun α : ℝ =>
      ∫ u in Icc (0 : ℝ) k,
        ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) *
          planeWave
            (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  change Continuous (fun α : ℝ => propagatingPart k ρ x α)
  simpa only [propagatingPart, intervalIntegral.integral_of_le hk,
    integral_Icc_eq_integral_Ioc] using hset

private theorem green_eq_waveIntegral (k : ℝ) (hk : 0 ≤ k)
    (x : Space3) (hx : 0 < x 2) :
    green k x =
      ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ) *
        waveIntegral k (fun _ => 1) x := by
  have hs :
      outgoing k x =
        (1 / (2 * (Real.pi : ℂ))) *
          waveIntegral k (fun _ => 1) x := by
    simpa only [outgoing, waveIntegral, angularPart,
      evanescentPart, propagatingPart, one_mul, wv] using
      helmholtz_plane_waves k hk x hx
  unfold green
  rw [hs]
  have hp : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hp] <;> ring

private theorem green_eventuallyEq_waveIntegral (k : ℝ) (hk : 0 ≤ k)
    (x : Space3) (hx : 0 < x 2) :
    green k =ᶠ[𝓝 x]
      (fun y =>
        ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ) *
          waveIntegral k (fun _ => 1) y) := by
  have hcoord : Continuous (fun y : Space3 => y 2) := by
    fun_prop
  have hopen : IsOpen {y : Space3 | 0 < y 2} :=
    isOpen_lt continuous_const hcoord
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact green_eq_waveIntegral k hk y hy

private theorem hessian_congr_nhds {f g : Space3 → ℂ} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) (i j : Fin 3) :
    hessian f x i j = hessian g x i j := by
  have hfirst :
      (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) := by
    filter_upwards [h.eventually_nhds] with y hy
    have hy' : f =ᶠ[𝓝 y] g := hy
    have hd : fderiv ℝ f y = fderiv ℝ g y := by
      first
      | exact hy'.fderiv_eq
      | exact hy'.fderiv_eq ℝ
    exact congrArg
      (fun A : Space3 →L[ℝ] ℂ => A (EuclideanSpace.single j (1 : ℝ))) hd
  have hsecond :
      fderiv ℝ
          (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x =
        fderiv ℝ
          (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x := by
    first
    | exact hfirst.fderiv_eq
    | exact hfirst.fderiv_eq ℝ
  change
    fderiv ℝ
        (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ
        (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ))
  rw [hsecond]

/-- The scalar and quadratic weights have integrable inner and outer integrals. -/
private theorem wave_integrability (k : ℝ) (hk : 0 ≤ k)
    (x : Space3) (hx : 0 < x 2) (i j : Fin 3) :
    WaveIntegrable k (fun _ => 1) x ∧
      WaveIntegrable k (fun w => w i * w j) x := by
  have hprop_scalar :=
    propagating_inner_integrable k (fun _ => (1 : ℂ)) x continuous_const
  have hquad : Continuous (fun w : Fin 3 → ℂ => w i * w j) := by
    fun_prop
  have hprop_quadratic :=
    propagating_inner_integrable k (fun w => w i * w j) x hquad
  have hev_scalar : ∀ α : ℝ, Integrable
      (fun t => (1 : ℂ) * planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro α
    simpa only [one_mul] using evanescent_scalar_integrable k α x hx
  have hev_quadratic : ∀ α : ℝ, Integrable
      (fun t =>
        (wv k t α i * wv k t α j) * planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro α
    exact evanescent_quadratic_integrable k α x hx i j
  suffices h :
      IntervalIntegrable
        (fun α => angularPart k (fun _ => 1) x α)
        volume 0 (2 * Real.pi) ∧
      IntervalIntegrable
        (fun α => angularPart k (fun w => w i * w j) x α)
        volume 0 (2 * Real.pi) by
    exact ⟨⟨hev_scalar, hprop_scalar, h.1⟩,
      ⟨hev_quadratic, hprop_quadratic, h.2⟩⟩
  have hevan_scalar :
      Continuous (evanescentPart k (fun _ => 1) x) := by
    refine evanescentPart_continuous_of_bound k (fun _ => 1) x
      continuous_const (fun _ => 1) ?_ ?_
    · simpa only [pow_zero, one_mul] using
        integrable_power_exp_decay (x 2) hx 0
    · intro t ht α
      simp
  have hevan_quadratic :
      Continuous (evanescentPart k (fun w => w i * w j) x) := by
    refine evanescentPart_continuous_of_bound k
      (fun w => w i * w j) x hquad (fun t => (t + |k|) ^ 2) ?_ ?_
    · exact integrable_quadratic_exp_decay k (x 2) hx
    · intro t ht α
      exact norm_wv_mul_le k t α ht.le i j
  have hprop_scalar_cont :
      Continuous (propagatingPart k (fun _ => 1) x) :=
    propagatingPart_continuous k hk (fun _ => 1) x continuous_const
  have hprop_quadratic_cont :
      Continuous (propagatingPart k (fun w => w i * w j) x) :=
    propagatingPart_continuous k hk (fun w => w i * w j) x hquad
  have hang_scalar :
      Continuous (fun α => angularPart k (fun _ => 1) x α) := by
    unfold angularPart
    exact hevan_scalar.add (continuous_const.mul hprop_scalar_cont)
  have hang_quadratic :
      Continuous (fun α => angularPart k (fun w => w i * w j) x α) := by
    unfold angularPart
    exact hevan_quadratic.add (continuous_const.mul hprop_quadratic_cont)
  exact ⟨hang_scalar.intervalIntegrable 0 (2 * Real.pi),
    hang_quadratic.intervalIntegrable 0 (2 * Real.pi)⟩

private theorem integrable_affine_exp_decay (k δ : ℝ) (hδ : 0 < δ) :
    Integrable
      (fun t : ℝ => (1 + t + |k|) * Real.exp (-(t * δ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have h0 := integrable_power_exp_decay δ hδ 0
  have h1 := integrable_power_exp_decay δ hδ 1
  have h := h1.add (h0.const_mul (1 + |k|))
  apply h.congr
  filter_upwards [] with t
  simp only [Pi.add_apply]
  ring

/-- A bound uniform in the point on any fixed upper half space. -/
private theorem norm_weighted_evanescent_le (k : ℝ)
    (ρ : (Fin 3 → ℂ) → ℂ) (C δ : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
      ‖ρ (wv k t α)‖ ≤ C * (1 + t + |k|))
    (x : Space3) (hx : δ ≤ x 2) (t α : ℝ) (ht : 0 ≤ t) :
    ‖ρ (wv k t α) * planeWave (-(wv k t α)) x‖ ≤
      (C * (1 + t + |k|)) * Real.exp (-(t * δ)) := by
  rw [norm_mul, norm_planeWave_neg_wv]
  have hexp :
      Real.exp (-(t * x 2)) ≤ Real.exp (-(t * δ)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left hx ht)
  exact mul_le_mul (hbound t ht α) hexp (Real.exp_nonneg _)
    (mul_nonneg hC
      (add_nonneg (add_nonneg (by norm_num) ht) (abs_nonneg k)))

/-- All three integrals exist for a continuous weight of at most linear growth. -/
private theorem waveIntegrable_of_linear_bound (k : ℝ) (hk : 0 ≤ k)
    (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
      ‖ρ (wv k t α)‖ ≤ C * (1 + t + |k|))
    (x : Space3) (hx : 0 < x 2) :
    WaveIntegrable k ρ x := by
  have hB : Integrable
      (fun t : ℝ =>
        (C * (1 + t + |k|)) * Real.exp (-(t * x 2)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    simpa only [mul_assoc] using
      (integrable_affine_exp_decay k (x 2) hx).const_mul C
  refine ⟨?_, propagating_inner_integrable k ρ x hρ, ?_⟩
  · intro α
    have hw := continuous_wv_vertical k α
    have hf : Continuous
        (fun t : ℝ => ρ (wv k t α) * planeWave (-(wv k t α)) x) :=
      (hρ.comp hw).mul
        ((continuous_planeWave_wavevector x).comp hw.neg)
    refine hB.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_weighted_evanescent_le k ρ C (x 2) hC hbound
      x le_rfl t α ht.le
  · have he : Continuous (evanescentPart k ρ x) := by
      refine evanescentPart_continuous_of_bound k ρ x hρ
        (fun t => C * (1 + t + |k|)) hB ?_
      intro t ht α
      exact hbound t ht.le α
    have hp : Continuous (propagatingPart k ρ x) :=
      propagatingPart_continuous k hk ρ x hρ
    change IntervalIntegrable
      (fun α => evanescentPart k ρ x α + I * propagatingPart k ρ x α)
      volume 0 (2 * Real.pi)
    exact (he.add (continuous_const.mul hp)).intervalIntegrable
      0 (2 * Real.pi)

/-- A complex coordinate, regarded as a real continuous linear functional. -/
private def coordinateCLM (i : Fin 3) : Space3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i)

/-- The real continuous linear map underlying `cdot`. -/
private def cdotCLM (w : Fin 3 → ℂ) : Space3 →L[ℝ] ℂ :=
  ∑ i, w i • coordinateCLM i

private theorem cdotCLM_apply (w : Fin 3 → ℂ) (x : Space3) :
    cdotCLM w x = cdot w x := by
  unfold cdotCLM cdot
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

private theorem cdotCLM_single (w : Fin 3 → ℂ) (j : Fin 3) :
    cdotCLM w (EuclideanSpace.single j (1 : ℝ)) = w j := by
  rw [cdotCLM_apply]
  fin_cases j <;>
    simp [cdot, EuclideanSpace.single, Fin.sum_univ_succ]

private theorem continuous_cdotCLM :
    Continuous (fun w : Fin 3 → ℂ => cdotCLM w) := by
  unfold cdotCLM
  fun_prop

/-- Keeping the coordinate operator norms symbolic avoids needing their exact values. -/
private def coordinateNormSum : ℝ :=
  ∑ i : Fin 3, ‖coordinateCLM i‖

private theorem coordinateNormSum_nonneg : 0 ≤ coordinateNormSum := by
  exact Finset.sum_nonneg (fun i hi => norm_nonneg (coordinateCLM i))

private theorem norm_cdotCLM_le (w : Fin 3 → ℂ) :
    ‖cdotCLM w‖ ≤ ∑ i : Fin 3, ‖w i‖ * ‖coordinateCLM i‖ := by
  calc
    ‖cdotCLM w‖ ≤ ∑ i : Fin 3, ‖w i • coordinateCLM i‖ := by
      unfold cdotCLM
      exact norm_sum_le _ _
    _ = _ := by
      simp only [norm_smul]

private theorem norm_cdotCLM_neg_wv_le (k t α : ℝ) (ht : 0 ≤ t) :
    ‖cdotCLM (-(wv k t α))‖ ≤ (t + |k|) * coordinateNormSum := by
  calc
    _ ≤ ∑ i : Fin 3, ‖(-(wv k t α)) i‖ * ‖coordinateCLM i‖ :=
      norm_cdotCLM_le _
    _ ≤ ∑ i : Fin 3, (t + |k|) * ‖coordinateCLM i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [Pi.neg_apply, norm_neg] using norm_wv_le k t α ht i
    _ = (t + |k|) * coordinateNormSum := by
      unfold coordinateNormSum
      rw [Finset.mul_sum]

/-- The spatial derivative of a weighted negative-wave-vector plane wave. -/
private def weightedWaveFDeriv (ρ : (Fin 3 → ℂ) → ℂ)
    (w : Fin 3 → ℂ) (x : Space3) : Space3 →L[ℝ] ℂ :=
  (ρ w * planeWave (-w) x) • cdotCLM (-w)

private theorem hasFDerivAt_weighted_planeWave
    (ρ : (Fin 3 → ℂ) → ℂ) (w : Fin 3 → ℂ) (x : Space3) :
    HasFDerivAt
      (fun y : Space3 => ρ w * planeWave (-w) y)
      (weightedWaveFDeriv ρ w x) x := by
  have hlin :
      HasFDerivAt (fun y : Space3 => cdot (-w) y) (cdotCLM (-w)) x := by
    have hfun :
        (fun y : Space3 => cdot (-w) y) =
          (fun y : Space3 => cdotCLM (-w) y) := by
      funext y
      exact (cdotCLM_apply (-w) y).symm
    rw [hfun]
    exact (cdotCLM (-w)).hasFDerivAt
  have hexp :
      HasFDerivAt (fun y : Space3 => planeWave (-w) y)
        (planeWave (-w) x • cdotCLM (-w)) x := by
    first
    | simpa only [planeWave] using hlin.cexp
    | have he :=
        ((Complex.hasDerivAt_exp (cdot (-w) x)).hasFDerivAt.restrictScalars ℝ).comp
          x hlin
      convert he using 1 <;>
        ext v <;>
        simp [planeWave, ContinuousLinearMap.comp_apply, mul_comm]
  simpa only [weightedWaveFDeriv, smul_smul] using hexp.const_mul (ρ w)

private theorem weightedWaveFDeriv_single
    (ρ : (Fin 3 → ℂ) → ℂ) (w : Fin 3 → ℂ)
    (x : Space3) (j : Fin 3) :
    weightedWaveFDeriv ρ w x (EuclideanSpace.single j (1 : ℝ)) =
      (-w j * ρ w) * planeWave (-w) x := by
  unfold weightedWaveFDeriv
  rw [ContinuousLinearMap.smul_apply, cdotCLM_single]
  change (ρ w * planeWave (-w) x) * (-w j) =
    (-w j * ρ w) * planeWave (-w) x
  ring

private theorem continuous_weightedWaveFDeriv
    (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ) (x : Space3) :
    Continuous (fun w : Fin 3 → ℂ => weightedWaveFDeriv ρ w x) := by
  unfold weightedWaveFDeriv
  exact
    (hρ.mul ((continuous_planeWave_wavevector x).comp continuous_neg)).smul
      (continuous_cdotCLM.comp continuous_neg)

private theorem continuous_weightedWaveFDeriv_joint
    (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ) :
    Continuous (fun q : (Fin 3 → ℂ) × Space3 =>
      weightedWaveFDeriv ρ q.1 q.2) := by
  unfold weightedWaveFDeriv
  exact
    ((hρ.comp continuous_fst).mul
      (continuous_planeWave_joint.comp
        (continuous_fst.neg.prodMk continuous_snd))).smul
      (continuous_cdotCLM.comp continuous_fst.neg)

private theorem integrable_shifted_quadratic_exp_decay
    (k δ : ℝ) (hδ : 0 < δ) :
    Integrable
      (fun t : ℝ => (1 + t + |k|) ^ 2 * Real.exp (-(t * δ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have h0 := integrable_power_exp_decay δ hδ 0
  have h1 := integrable_power_exp_decay δ hδ 1
  have h2 := integrable_power_exp_decay δ hδ 2
  have h :=
    (h2.add (h1.const_mul (2 * (1 + |k|)))).add
      (h0.const_mul ((1 + |k|) ^ 2))
  apply h.congr
  filter_upwards [] with t
  simp only [Pi.add_apply]
  ring

/-- The full Fréchet derivative has an integrable bound uniform in the azimuth
and in the point of a fixed upper half space. -/
private theorem norm_weightedWaveFDeriv_evanescent_le
    (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (C δ : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
      ‖ρ (wv k t α)‖ ≤ C * (1 + t + |k|))
    (x : Space3) (hx : δ ≤ x 2) (t α : ℝ) (ht : 0 ≤ t) :
    ‖weightedWaveFDeriv ρ (wv k t α) x‖ ≤
      (C * coordinateNormSum) *
        ((1 + t + |k|) ^ 2 * Real.exp (-(t * δ))) := by
  have hD : 0 ≤ coordinateNormSum := coordinateNormSum_nonneg
  have hA : 0 ≤ 1 + t + |k| := by
    positivity
  have hweight :=
    norm_weighted_evanescent_le k ρ C δ hC hbound x hx t α ht
  have hlinear := norm_cdotCLM_neg_wv_le k t α ht
  unfold weightedWaveFDeriv
  rw [norm_smul]
  calc
    _ ≤ ((C * (1 + t + |k|)) * Real.exp (-(t * δ))) *
        ((t + |k|) * coordinateNormSum) :=
      mul_le_mul hweight hlinear (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC hA) (Real.exp_nonneg _))
    _ ≤ ((C * (1 + t + |k|)) * Real.exp (-(t * δ))) *
        ((1 + t + |k|) * coordinateNormSum) := by
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_right _ hD
        linarith
      · positivity
    _ = _ := by
      ring

/-- An arbitrary integrable majorant suffices for integrability of the
operator-valued evanescent derivative. -/
private theorem evanescent_fderiv_integrable_of_bound
    (k α : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3) (B : ℝ → ℝ)
    (hB : Integrable B (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ β : ℝ,
      ‖weightedWaveFDeriv ρ (wv k t β) x‖ ≤ B t) :
    Integrable
      (fun t : ℝ => weightedWaveFDeriv ρ (wv k t α) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hf :
      Continuous (fun t : ℝ => weightedWaveFDeriv ρ (wv k t α) x) :=
    (continuous_weightedWaveFDeriv ρ hρ x).comp
      (continuous_wv_vertical k α)
  refine hB.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hbound t ht.le α

/-- The integrated evanescent derivative is continuous in the azimuth,
using the same azimuth-independent majorant. -/
private theorem evanescent_fderiv_integral_continuous_of_bound
    (k : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3) (B : ℝ → ℝ)
    (hB : Integrable B (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ β : ℝ,
      ‖weightedWaveFDeriv ρ (wv k t β) x‖ ≤ B t) :
    Continuous (fun α : ℝ =>
      ∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) := by
  rw [continuous_iff_continuousAt]
  intro α₀
  apply continuousAt_of_dominated (bound := B)
  · filter_upwards [] with α
    exact
      ((continuous_weightedWaveFDeriv ρ hρ x).comp
        (continuous_wv_vertical k α)).aestronglyMeasurable
  · filter_upwards [] with α
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht.le α
  · exact hB
  · filter_upwards [] with t
    exact
      ((continuous_weightedWaveFDeriv ρ hρ x).comp
        (continuous_wv_angular k t)).continuousAt

/-- Spatial differentiation of one evanescent inner integral. -/
private theorem evanescentPart_hasFDerivAt_of_dominated
    (k α : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3)
    (hInt : Integrable
      (fun t : ℝ => ρ (wv k t α) * planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))))
    (δ : ℝ) (hδx : δ < x 2)
    (B : ℝ → ℝ)
    (hB : Integrable B (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ y : Space3, δ ≤ y 2 → ∀ t β : ℝ, 0 ≤ t →
      ‖weightedWaveFDeriv ρ (wv k t β) y‖ ≤ B t) :
    HasFDerivAt
      (fun y : Space3 => evanescentPart k ρ y α)
      (∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) x := by
  have hcoord : Continuous (fun y : Space3 => y 2) := by
    fun_prop
  have hneighbourhood : {y : Space3 | δ < y 2} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hcoord).mem_nhds hδx
  have hDxbound : ∀ t : ℝ, 0 ≤ t → ∀ β : ℝ,
      ‖weightedWaveFDeriv ρ (wv k t β) x‖ ≤ B t := by
    intro t ht β
    exact hbound x hδx.le t β ht
  have hDint : Integrable
      (fun t : ℝ => weightedWaveFDeriv ρ (wv k t α) x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    evanescent_fderiv_integrable_of_bound k α ρ hρ x B hB hDxbound
  change HasFDerivAt
    (fun y : Space3 =>
      ∫ t in Ioi (0 : ℝ),
        ρ (wv k t α) * planeWave (-(wv k t α)) y)
    _ x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t =>
      ρ (wv k t α) * planeWave (-(wv k t α)) y)
    (F' := fun y t => weightedWaveFDeriv ρ (wv k t α) y)
    (bound := B)
    hneighbourhood ?_ hInt hDint.aestronglyMeasurable ?_ hB ?_
  · filter_upwards [] with y
    have hw := continuous_wv_vertical k α
    exact
      ((hρ.comp hw).mul
        ((continuous_planeWave_wavevector y).comp hw.neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have hy' : δ < y 2 := hy
    exact hbound y hy'.le t α ht.le
  · filter_upwards [] with t
    intro y hy
    exact hasFDerivAt_weighted_planeWave ρ (wv k t α) y

/-- Evaluation of the evanescent derivative inserts one negative component. -/
private theorem evanescentPart_fderiv_single_of_dominated
    (k α : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3)
    (hInt : Integrable
      (fun t : ℝ => ρ (wv k t α) * planeWave (-(wv k t α)) x)
      (volume.restrict (Ioi (0 : ℝ))))
    (δ : ℝ) (hδx : δ < x 2)
    (B : ℝ → ℝ)
    (hB : Integrable B (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ y : Space3, δ ≤ y 2 → ∀ t β : ℝ, 0 ≤ t →
      ‖weightedWaveFDeriv ρ (wv k t β) y‖ ≤ B t)
    (j : Fin 3) :
    fderiv ℝ (fun y : Space3 => evanescentPart k ρ y α) x
        (EuclideanSpace.single j (1 : ℝ)) =
      evanescentPart k (fun w => -w j * ρ w) x α := by
  have hd :=
    evanescentPart_hasFDerivAt_of_dominated
      k α ρ hρ x hInt δ hδx B hB hbound
  have hDxbound : ∀ t : ℝ, 0 ≤ t → ∀ β : ℝ,
      ‖weightedWaveFDeriv ρ (wv k t β) x‖ ≤ B t := by
    intro t ht β
    exact hbound x hδx.le t β ht
  have hDint : Integrable
      (fun t : ℝ => weightedWaveFDeriv ρ (wv k t α) x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    evanescent_fderiv_integrable_of_bound k α ρ hρ x B hB hDxbound
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hDint]
  unfold evanescentPart
  apply integral_congr_ae
  filter_upwards [] with t
  exact weightedWaveFDeriv_single ρ (wv k t α) x j

/-- On a finite interval, a jointly continuous derivative has a constant
majorant on a compact spatial neighbourhood. -/
private theorem intervalIntegral_hasFDerivAt_of_continuous
    (F : Space3 → ℝ → ℂ)
    (D : Space3 → ℝ → Space3 →L[ℝ] ℂ)
    (a b : ℝ) (x : Space3)
    (hF : ∀ y : Space3, Continuous (F y))
    (hD : Continuous (fun q : Space3 × ℝ => D q.1 q.2))
    (hDiff : ∀ y : Space3, ∀ t : ℝ,
      HasFDerivAt (fun z : Space3 => F z t) (D y t) y) :
    HasFDerivAt
      (fun y : Space3 => ∫ t in a..b, F y t)
      (∫ t in a..b, D x t) x := by
  have hK : IsCompact
      ((Metric.closedBall x (1 : ℝ)) ×ˢ
        Icc (min a b) (max a b)) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ :=
    hK.exists_bound_of_continuousOn hD.continuousOn
  have hDx : Continuous (D x) :=
    hD.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := F) (F' := D) (s := Metric.ball x 1)
    (bound := fun _ : ℝ => M)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1))
    ?_ ((hF x).intervalIntegrable a b)
    hDx.aestronglyMeasurable ?_
    ((continuous_const : Continuous (fun _ : ℝ => M)).intervalIntegrable a b)
    ?_
  · filter_upwards [] with y
    exact (hF y).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    change min a b < t ∧ t ≤ max a b at ht
    exact hM (y, t)
      ⟨Metric.ball_subset_closedBall hy, ht.1.le, ht.2⟩
  · filter_upwards [] with t
    intro y hy
    exact hDiff y t

/-- Evaluation commutes with an interval integral of continuous linear maps. -/
private theorem intervalIntegral_clm_apply
    (F : ℝ → Space3 →L[ℝ] ℂ) (a b : ℝ)
    (hF : IntervalIntegrable F volume a b) (v : Space3) :
    (∫ t in a..b, F t) v = ∫ t in a..b, F t v := by
  change
    ((∫ t in Ioc a b, F t) - (∫ t in Ioc b a, F t)) v =
      (∫ t in Ioc a b, F t v) - (∫ t in Ioc b a, F t v)
  rw [ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.integral_apply hF.1,
    ContinuousLinearMap.integral_apply hF.2]

/-- Spatial differentiation of the propagating inner integral. -/
private theorem propagatingPart_hasFDerivAt
    (k α : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3) :
    HasFDerivAt
      (fun y : Space3 => propagatingPart k ρ y α)
      (∫ u in (0 : ℝ)..k,
        weightedWaveFDeriv ρ
          (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) x) x := by
  let v : ℝ → Fin 3 → ℂ :=
    fun u => waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α
  have hv : Continuous v := by
    apply continuous_pi
    intro l
    fin_cases l <;> simp [v, waveVec] <;> fun_prop
  have hF : ∀ y : Space3, Continuous
      (fun u : ℝ => ρ (v u) * planeWave (-(v u)) y) := by
    intro y
    exact (hρ.comp hv).mul
      ((continuous_planeWave_wavevector y).comp hv.neg)
  have hD : Continuous (fun q : Space3 × ℝ =>
      weightedWaveFDeriv ρ (v q.2) q.1) :=
    (continuous_weightedWaveFDeriv_joint ρ hρ).comp
      ((hv.comp continuous_snd).prodMk continuous_fst)
  change HasFDerivAt
    (fun y : Space3 =>
      ∫ u in (0 : ℝ)..k, ρ (v u) * planeWave (-(v u)) y)
    (∫ u in (0 : ℝ)..k, weightedWaveFDeriv ρ (v u) x) x
  exact intervalIntegral_hasFDerivAt_of_continuous
    (fun y u => ρ (v u) * planeWave (-(v u)) y)
    (fun y u => weightedWaveFDeriv ρ (v u) y)
    0 k x hF hD
    (fun y u => hasFDerivAt_weighted_planeWave ρ (v u) y)

/-- Evaluation of the propagating derivative inserts one negative component. -/
private theorem propagatingPart_fderiv_single
    (k α : ℝ) (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3) (j : Fin 3) :
    fderiv ℝ (fun y : Space3 => propagatingPart k ρ y α) x
        (EuclideanSpace.single j (1 : ℝ)) =
      propagatingPart k (fun w => -w j * ρ w) x α := by
  have hd := propagatingPart_hasFDerivAt k α ρ hρ x
  have hv : Continuous (fun u : ℝ =>
      waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) := by
    apply continuous_pi
    intro l
    fin_cases l <;> simp [waveVec] <;> fun_prop
  have hDcont : Continuous (fun u : ℝ =>
      weightedWaveFDeriv ρ
        (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) x) :=
    (continuous_weightedWaveFDeriv ρ hρ x).comp hv
  rw [hd.fderiv,
    intervalIntegral_clm_apply _ _ _
      (hDcont.intervalIntegrable 0 k) (EuclideanSpace.single j (1 : ℝ))]
  unfold propagatingPart
  simp_rw [weightedWaveFDeriv_single]

/-- The remaining analytic interchange: the evanescent derivative has an
azimuth-independent integrable majorant on a neighbourhood half space.
The propagating parameter domain is compact. -/
private theorem waveIntegral_fderiv_of_dominated
    (k : ℝ) (hk : 0 ≤ k)
    (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (x : Space3) (hx : 0 < x 2)
    (hIntAll : ∀ y : Space3, 0 < y 2 → WaveIntegrable k ρ y)
    (δ : ℝ) (hδ : 0 < δ) (hδx : δ < x 2)
    (B : ℝ → ℝ)
    (hB : Integrable B (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ y : Space3, δ ≤ y 2 → ∀ t α : ℝ, 0 ≤ t →
      ‖weightedWaveFDeriv ρ (wv k t α) y‖ ≤ B t)
    (j : Fin 3) :
    fderiv ℝ (waveIntegral k ρ) x (EuclideanSpace.single j (1 : ℝ)) =
      waveIntegral k (fun w => -w j * ρ w) x := by
  have hInt : WaveIntegrable k ρ x := hIntAll x hx
  have hDxbound : ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
      ‖weightedWaveFDeriv ρ (wv k t α) x‖ ≤ B t := by
    intro t ht α
    exact hbound x hδx.le t α ht
  have hDint : ∀ α : ℝ, Integrable
      (fun t : ℝ => weightedWaveFDeriv ρ (wv k t α) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro α
    exact evanescent_fderiv_integrable_of_bound
      k α ρ hρ x B hB hDxbound
  have hDcont : Continuous (fun α : ℝ =>
      ∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) :=
    evanescent_fderiv_integral_continuous_of_bound
      k ρ hρ x B hB hDxbound
  have hDouter : IntervalIntegrable
      (fun α : ℝ =>
        ∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x)
      volume 0 (2 * Real.pi) :=
    hDcont.intervalIntegrable 0 (2 * Real.pi)
  have hevan_hasFDerivAt : ∀ α : ℝ,
      HasFDerivAt
        (fun y : Space3 => evanescentPart k ρ y α)
        (∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) x := by
    intro α
    exact evanescentPart_hasFDerivAt_of_dominated
      k α ρ hρ x (hInt.1 α) δ hδx B hB hbound
  have hevan_fderiv_single : ∀ α : ℝ,
      fderiv ℝ (fun y : Space3 => evanescentPart k ρ y α) x
          (EuclideanSpace.single j (1 : ℝ)) =
        evanescentPart k (fun w => -w j * ρ w) x α := by
    intro α
    exact evanescentPart_fderiv_single_of_dominated
      k α ρ hρ x (hInt.1 α) δ hδx B hB hbound j
  have hevan_derivative_bound :
      ∀ y : Space3, δ ≤ y 2 → ∀ α : ℝ,
        ‖∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) y‖ ≤
          ∫ t in Ioi (0 : ℝ), B t := by
    intro y hy α
    apply norm_integral_le_of_norm_le hB
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound y hy t α ht.le
  have hprop_hasFDerivAt : ∀ α : ℝ,
      HasFDerivAt
        (fun y : Space3 => propagatingPart k ρ y α)
        (∫ u in (0 : ℝ)..k,
          weightedWaveFDeriv ρ
            (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) x) x := by
    intro α
    exact propagatingPart_hasFDerivAt k α ρ hρ x
  have hprop_fderiv_single : ∀ α : ℝ,
      fderiv ℝ (fun y : Space3 => propagatingPart k ρ y α) x
          (EuclideanSpace.single j (1 : ℝ)) =
        propagatingPart k (fun w => -w j * ρ w) x α := by
    intro α
    exact propagatingPart_fderiv_single k α ρ hρ x j
  -- the derivative of the inner part, as a function of the point and of the azimuth
  obtain ⟨P, hP⟩ : ∃ P : Space3 → ℝ → Space3 →L[ℝ] ℂ, P = fun y α =>
      ∫ u in (0 : ℝ)..k, weightedWaveFDeriv ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) y := ⟨_, rfl⟩
  have hPcont : Continuous (fun q : Space3 × ℝ => P q.1 q.2) := by
    rw [hP]
    have hv : Continuous (fun p : (Space3 × ℝ) × ℝ =>
        waveVec (√(k ^ 2 - p.2 ^ 2) : ℝ) (-(I * p.2)) p.1.2) := by
      apply continuous_pi
      intro l
      fin_cases l <;> simp [waveVec] <;> fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : Space3 × ℝ) (u : ℝ) => weightedWaveFDeriv ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) q.2) q.1)
      ((continuous_weightedWaveFDeriv_joint ρ hρ).comp (hv.prodMk (continuous_fst.comp continuous_fst))) 0 k
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (1 : ℝ)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    hPcont.continuousOn
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcoord : Continuous (fun y : Space3 => y 2) := by
    fun_prop
  have hneighbourhood : {y : Space3 | δ < y 2} ∩ Metric.ball x 1 ∈ 𝓝 x :=
    Filter.inter_mem ((isOpen_lt continuous_const hcoord).mem_nhds hδx) (Metric.ball_mem_nhds x one_pos)
  have hangular : ∀ y : Space3, δ < y 2 → ∀ α : ℝ, HasFDerivAt (fun z : Space3 => angularPart k ρ z α)
      ((∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) y) + I • P y α) y := by
    intro y hy α
    have h1 := evanescentPart_hasFDerivAt_of_dominated k α ρ hρ y ((hIntAll y (hδ.trans hy)).1 α) δ hy B hB hbound
    have h2 := (propagatingPart_hasFDerivAt k α ρ hρ y).const_mul I
    rw [hP]
    exact h1.add h2
  have hFx : Continuous (fun α : ℝ => (∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) + I • P x α) :=
    hDcont.add ((hPcont.comp (continuous_const.prodMk continuous_id)).const_smul I)
  have hmain : HasFDerivAt (waveIntegral k ρ)
      (∫ α in (0 : ℝ)..(2 * Real.pi), ((∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) + I • P x α)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := fun y α => angularPart k ρ y α)
      (F' := fun y α => (∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) y) + I • P y α)
      (bound := fun _ : ℝ => (∫ t in Ioi (0 : ℝ), B t) + M) hneighbourhood ?_ hInt.2.2 hFx.aestronglyMeasurable ?_
      ((continuous_const : Continuous (fun _ : ℝ => (∫ t in Ioi (0 : ℝ), B t) + M)).intervalIntegrable _ _) ?_
    · filter_upwards [hneighbourhood] with y hy
      exact (intervalIntegrable_iff.1 (hIntAll y (hδ.trans hy.1)).2.2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα y hy
      rw [uIoc_of_le h2pi] at hα
      refine (norm_add_le _ _).trans (add_le_add (hevan_derivative_bound y (le_of_lt hy.1) α) ?_)
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hM (y, α) ⟨Metric.ball_subset_closedBall hy.2, hα.1.le, hα.2⟩
    · filter_upwards [] with α y hy
      exact hangular y hy.1 α
  rw [hmain.fderiv, intervalIntegral_clm_apply _ _ _ (hFx.intervalIntegrable _ _) (EuclideanSpace.single j (1 : ℝ))]
  unfold waveIntegral
  refine intervalIntegral.integral_congr fun α _ => ?_
  have h1 := hevan_fderiv_single α
  have h2 := hprop_fderiv_single α
  rw [(hevan_hasFDerivAt α).fderiv] at h1
  rw [(hprop_hasFDerivAt α).fderiv] at h2
  change (∫ t in Ioi (0 : ℝ), weightedWaveFDeriv ρ (wv k t α) x) (EuclideanSpace.single j (1 : ℝ)) +
    I * (P x α (EuclideanSpace.single j (1 : ℝ))) = angularPart k (fun w => -w j * ρ w) x α
  rw [h1, hP]
  change _ + I * ((∫ u in (0 : ℝ)..k, weightedWaveFDeriv ρ (waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α) x)
    (EuclideanSpace.single j (1 : ℝ))) = _
  rw [h2]
  rfl

/-- One differentiation inserts a negative wave-vector component.
Only weights of at most linear growth are needed for the Hessian calculation. -/
private theorem waveIntegral_fderiv_of_linear_bound
    (k : ℝ) (hk : 0 ≤ k)
    (ρ : (Fin 3 → ℂ) → ℂ) (hρ : Continuous ρ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
      ‖ρ (wv k t α)‖ ≤ C * (1 + t + |k|))
    (x : Space3) (hx : 0 < x 2) (j : Fin 3) :
    fderiv ℝ (waveIntegral k ρ) x (EuclideanSpace.single j (1 : ℝ)) =
      waveIntegral k (fun w => -w j * ρ w) x := by
  have hδ : 0 < x 2 / 2 := half_pos hx
  have hδx : x 2 / 2 < x 2 := by
    linarith
  refine waveIntegral_fderiv_of_dominated k hk ρ hρ x hx
    (fun y hy => waveIntegrable_of_linear_bound k hk ρ hρ C hC hbound y hy)
    (x 2 / 2) hδ hδx
    (fun t : ℝ =>
      (C * coordinateNormSum) *
        ((1 + t + |k|) ^ 2 * Real.exp (-(t * (x 2 / 2)))))
    ?_ ?_ j
  · exact
      (integrable_shifted_quadratic_exp_decay k (x 2 / 2) hδ).const_mul
        (C * coordinateNormSum)
  · intro y hy t α ht
    exact norm_weightedWaveFDeriv_evanescent_le
      k ρ C (x 2 / 2) hC hbound y hy t α ht

/-- Differentiating the scalar superposition twice inserts the quadratic weight. -/
private theorem waveIntegral_hessian (k : ℝ) (hk : 0 ≤ k)
    (x : Space3) (hx : 0 < x 2) (c : ℂ) (i j : Fin 3) :
    hessian (fun y => c * waveIntegral k (fun _ => 1) y) x i j =
      c * waveIntegral k (fun w => w i * w j) x := by
  have hconstant :
      (fun y : Space3 => c * waveIntegral k (fun _ => 1) y) =
        waveIntegral k (fun _ => c) := by
    funext y
    simpa only [mul_one] using
      (waveIntegral_const_mul k (fun _ => (1 : ℂ)) y c).symm
  have hconstant_bound :
      ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
        ‖(fun _ : Fin 3 → ℂ => c) (wv k t α)‖ ≤
          ‖c‖ * (1 + t + |k|) := by
    intro t ht α
    change ‖c‖ ≤ ‖c‖ * (1 + t + |k|)
    have habs : 0 ≤ |k| := abs_nonneg k
    calc
      _ = ‖c‖ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg c)
  have hlinear_cont :
      Continuous (fun w : Fin 3 → ℂ => -w j * c) := by
    fun_prop
  have hlinear_bound :
      ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ,
        ‖(fun w : Fin 3 → ℂ => -w j * c) (wv k t α)‖ ≤
          ‖c‖ * (1 + t + |k|) := by
    intro t ht α
    change ‖-(wv k t α j) * c‖ ≤ ‖c‖ * (1 + t + |k|)
    rw [norm_mul, norm_neg]
    calc
      _ ≤ (t + |k|) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (norm_wv_le k t α ht j) (norm_nonneg c)
      _ = ‖c‖ * (t + |k|) := mul_comm _ _
      _ ≤ ‖c‖ * (1 + t + |k|) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg c)
  have hfirst :
      (fun y : Space3 =>
        fderiv ℝ (waveIntegral k (fun _ => c)) y
          (EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 x]
        waveIntegral k (fun w => -w j * c) := by
    have hcoord : Continuous (fun y : Space3 => y 2) := by
      fun_prop
    have hopen : IsOpen {y : Space3 | 0 < y 2} :=
      isOpen_lt continuous_const hcoord
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact waveIntegral_fderiv_of_linear_bound k hk
      (fun _ => c) continuous_const ‖c‖ (norm_nonneg c)
      hconstant_bound y hy j
  have hd :
      fderiv ℝ
          (fun y : Space3 =>
            fderiv ℝ (waveIntegral k (fun _ => c)) y
              (EuclideanSpace.single j (1 : ℝ))) x =
        fderiv ℝ (waveIntegral k (fun w => -w j * c)) x := by
    first
    | exact hfirst.fderiv_eq
    | exact hfirst.fderiv_eq ℝ
  rw [hconstant]
  change
    fderiv ℝ
        (fun y : Space3 =>
          fderiv ℝ (waveIntegral k (fun _ => c)) y
            (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      c * waveIntegral k (fun w => w i * w j) x
  rw [hd]
  calc
    _ = waveIntegral k (fun w => -w i * (-w j * c)) x :=
      waveIntegral_fderiv_of_linear_bound k hk
        (fun w => -w j * c) hlinear_cont ‖c‖ (norm_nonneg c)
        hlinear_bound x hx i
    _ = waveIntegral k (fun w => c * (w i * w j)) x := by
      apply congrArg (fun ρ => waveIntegral k ρ x)
      funext w
      ring
    _ = _ := waveIntegral_const_mul k (fun w => w i * w j) x c

theorem dyadic_plane_waves (k : ℝ) (hk : 0 < k) (x : Space3) (hx : 0 < x 2) (i j : Fin 3) :
    dyadic k x i j = ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((∫ t in Ioi (0 : ℝ), ((if i = j then 1 else 0) + wv k t α i * wv k t α j / (k : ℂ) ^ 2) * planeWave (-(wv k t α)) x) +
        I * ∫ u in (0 : ℝ)..k, ((if i = j then 1 else 0) +
          waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α i * waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α j / (k : ℂ) ^ 2) *
            planeWave (-(waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * u)) α)) x) := by
  classical
  let c : ℂ := ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)
  let δ : ℂ := if i = j then 1 else 0
  let b : ℂ := ((k : ℂ) ^ 2)⁻¹
  change dyadic k x i j =
    c * waveIntegral k (fun w => δ + w i * w j / (k : ℂ) ^ 2) x
  have hgreen :
      green k x = c * waveIntegral k (fun _ => 1) x :=
    green_eq_waveIntegral k hk.le x hx
  have heq :
      green k =ᶠ[𝓝 x]
        (fun y => c * waveIntegral k (fun _ => 1) y) :=
    green_eventuallyEq_waveIntegral k hk.le x hx
  have hhessian :
      hessian (green k) x i j =
        c * waveIntegral k (fun w => w i * w j) x := by
    calc
      _ = hessian (fun y => c * waveIntegral k (fun _ => 1) y) x i j :=
        hessian_congr_nhds heq i j
      _ = _ := waveIntegral_hessian k hk.le x hx c i j
  obtain ⟨hscalar, hquadratic⟩ :=
    wave_integrability k hk.le x hx i j
  have hprojector :
      waveIntegral k (fun w => δ + w i * w j / (k : ℂ) ^ 2) x =
        δ * waveIntegral k (fun _ => 1) x +
          b * waveIntegral k (fun w => w i * w j) x := by
    calc
      _ = waveIntegral k
          (fun w => δ * (1 : ℂ) + b * (w i * w j)) x := by
        apply congrArg (fun ρ => waveIntegral k ρ x)
        funext w
        dsimp only [b]
        simp only [div_eq_mul_inv, mul_one]
        ring
      _ = _ :=
        waveIntegral_linearCombination k (fun _ => 1)
          (fun w => w i * w j) x δ b hscalar hquadratic
  have hentry :
      dyadic k x i j =
        green k x * δ + b * hessian (green k) x i j := by
    simp [dyadic, δ, b, Matrix.one_apply, smul_eq_mul]
  rw [hentry, hgreen, hhessian, hprojector]
  ring

end MaxwellCapacity
