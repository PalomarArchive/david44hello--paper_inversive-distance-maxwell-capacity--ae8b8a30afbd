/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.SphereInt

/-! The coefficients of a plane wave on a sphere. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat ComplexConjugate

namespace MaxwellCapacity

private theorem hc_cdot_real_smul (w : Fin 3 → ℂ) (a : ℝ) (x : E3) :
    cdot w (a • x) = (a : ℂ) * cdot w x := by
  unfold cdot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change w j * ((a * x j : ℝ) : ℂ) =
    (a : ℂ) * (w j * (x j : ℂ))
  rw [Complex.ofReal_mul]
  ring

private theorem hc_planeWave_real_smul (w : Fin 3 → ℂ) (a : ℝ) (x : E3) :
    planeWave w (a • x) =
      planeWave (fun j => (a : ℂ) * w j) x := by
  unfold planeWave
  congr 1
  rw [hc_cdot_real_smul]
  simp only [cdot, Finset.mul_sum, mul_assoc]

private theorem hc_conj_cdot (w : Fin 3 → ℂ) (x : E3) :
    conj (cdot w x) = cdot (fun j => conj (w j)) x := by
  unfold cdot
  simp only [map_sum, map_mul, Complex.conj_ofReal]

private theorem hc_conj_waveVec (β : ℝ) :
    (fun j => conj (waveVec 1 1 β j)) = waveVec (-1) 1 β := by
  funext j
  fin_cases j <;>
    dsimp [waveVec] <;>
    simp only [map_mul, map_one, map_neg, Complex.conj_I,
      Complex.conj_ofReal] <;>
    ring

private theorem hc_conj_cdot_waveVec (β : ℝ) (x : E3) :
    conj (cdot (waveVec 1 1 β) x) =
      cdot (waveVec (-1) 1 β) x := by
  rw [hc_conj_cdot, hc_conj_waveVec]

private theorem hc_intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    conj (∫ β in a..b, f β) = ∫ β in a..b, conj (f β) := by
  simp only [intervalIntegral, map_sub, integral_conj]

private theorem hc_conj_exp_fourier (m : ℤ) (β : ℝ) :
    conj (cexp (-(I * m * β))) = cexp (I * m * β) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, map_intCast,
    Complex.conj_ofReal] <;> ring

/-- Conjugating the defining Fourier integral replaces its null vector
and reverses the sign in its exponential. -/
private theorem hc_conj_harm (m : ℤ) (i : ℕ) (x : E3) :
    conj (harm m i x) =
      (√(((2 * deg m i + 1) * i ! *
        (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
        ((1 / (2 * (Real.pi : ℂ))) *
          ∫ β in (0 : ℝ)..(2 * Real.pi),
            cdot (waveVec (-1) 1 β) x ^ (deg m i) /
              ((deg m i)! : ℂ) * cexp (I * m * β)) := by
  simp only [harm, map_mul, map_div₀, map_one, map_ofNat,
    map_natCast, Complex.conj_ofReal, hc_intervalIntegral_conj,
    map_pow, hc_conj_cdot_waveVec, hc_conj_exp_fourier]

private theorem hc_waveVec_sq_sum (lam t : ℂ) (α : ℝ) :
    (∑ j, waveVec lam t α j ^ 2) = t ^ 2 - lam ^ 2 := by
  have htrig :
      (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast (Real.cos_sq_add_sin_sq α)
  calc
    (∑ j, waveVec lam t α j ^ 2) =
        (I * lam * (Real.cos α : ℂ)) ^ 2 +
          (I * lam * (Real.sin α : ℂ)) ^ 2 + t ^ 2 := by
            simp [waveVec, Fin.sum_univ_succ, add_assoc]
    _ = -(lam ^ 2) *
          ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) + t ^ 2 := by
            simp only [mul_pow, I_sq]
            ring
    _ = t ^ 2 - lam ^ 2 := by
      rw [htrig]
      ring

private theorem hc_waveVec_physical_sq_sum (k t α : ℝ) :
    (∑ j, waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j ^ 2) =
      -(k : ℂ) ^ 2 := by
  rw [hc_waveVec_sq_sum]
  have hs :
      ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 =
        (t : ℂ) ^ 2 + (k : ℂ) ^ 2 := by
    exact_mod_cast
      (Real.sq_sqrt
        (show 0 ≤ t ^ 2 + k ^ 2 from
          add_nonneg (sq_nonneg t) (sq_nonneg k)))
  rw [hs]
  ring

private theorem hc_conj_waveVec_null (β : ℝ) :
    (∑ j, waveVec (-1) 1 β j ^ 2) = 0 := by
  rw [hc_waveVec_sq_sum]
  norm_cast

private theorem hc_waveVec_pair (lam t : ℂ) (α β : ℝ) :
    (∑ j, waveVec lam t α j * waveVec (-1) 1 β j) =
      t + lam * (Real.cos (α - β) : ℂ) := by
  have htrig :
      (Real.cos (α - β) : ℂ) =
        (Real.cos α : ℂ) * (Real.cos β : ℂ) +
          (Real.sin α : ℂ) * (Real.sin β : ℂ) := by
    exact_mod_cast (Real.cos_sub α β)
  calc
    (∑ j, waveVec lam t α j * waveVec (-1) 1 β j) =
        -(I ^ 2) * lam *
          ((Real.cos α : ℂ) * (Real.cos β : ℂ) +
            (Real.sin α : ℂ) * (Real.sin β : ℂ)) + t := by
              simp [waveVec, Fin.sum_univ_succ] <;>
                ring_nf <;> simp [I_sq] <;> ring
    _ = t + lam * (Real.cos (α - β) : ℂ) := by
      rw [I_sq, htrig]
      ring

private theorem hc_scaled_waveVec_pair
    (lam t : ℂ) (α β r : ℝ) :
    (∑ j,
      ((r : ℂ) * waveVec lam t α j) * waveVec (-1) 1 β j) =
      (r : ℂ) * (t + lam * (Real.cos (α - β) : ℂ)) := by
  calc
    (∑ j,
      ((r : ℂ) * waveVec lam t α j) * waveVec (-1) 1 β j) =
        (r : ℂ) *
          ∑ j, waveVec lam t α j * waveVec (-1) 1 β j := by
            simp only [Finset.mul_sum, mul_assoc]
    _ = (r : ℂ) * (t + lam * (Real.cos (α - β) : ℂ)) := by
      rw [hc_waveVec_pair]

private theorem hc_scaled_waveVec_sq_sum (k t α r : ℝ) :
    (∑ j,
      ((r : ℂ) *
        waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j) ^ 2) =
      -((k : ℂ) ^ 2 * (r : ℂ) ^ 2) := by
  calc
    (∑ j,
      ((r : ℂ) *
        waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j) ^ 2) =
        (r : ℂ) ^ 2 *
          ∑ j, waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j ^ 2 := by
            simp only [mul_pow, Finset.mul_sum]
    _ = -((k : ℂ) ^ 2 * (r : ℂ) ^ 2) := by
      rw [hc_waveVec_physical_sq_sum]
      ring

/-- Move the real radial series into `ℂ` and factor out its fixed factorial. -/
private theorem hc_radialFactor_series (l : ℕ) (y : ℝ) :
    (radialFactor l y : ℂ) =
      ((2 * l + 1)! : ℂ) *
        ∑' n : ℕ,
          ((l + n).choose n : ℂ) * (-(y : ℂ)) ^ n /
            ((2 * l + 2 * n + 1)! : ℂ) := by
  unfold radialFactor
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  ring

/-- The series appearing in the mixed-moment formula is the radial factor. -/
private theorem hc_physical_radial_series (l : ℕ) (k r : ℝ) :
    (∑' n : ℕ,
      ((l + n).choose n : ℂ) *
        (-((k : ℂ) ^ 2 * (r : ℂ) ^ 2)) ^ n /
          ((2 * l + 2 * n + 1)! : ℂ)) =
      (radialFactor l ((k * r) ^ 2) : ℂ) /
        ((2 * l + 1)! : ℂ) := by
  have hfac : ((2 * l + 1)! : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2 * l + 1))
  have hy :
      -(((k * r) ^ 2 : ℝ) : ℂ) =
        -((k : ℂ) ^ 2 * (r : ℂ) ^ 2) := by
    push_cast
    ring
  have hrad := hc_radialFactor_series l ((k * r) ^ 2)
  rw [hy] at hrad
  apply (eq_div_iff hfac).2
  rw [mul_comm]
  exact hrad.symm

/-- Evaluate the sphere integral needed after exchanging the two integrals. -/
private theorem hc_sphere_mixed_moment
    (k t α r β : ℝ) (l : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      planeWave
          (fun j =>
            (r : ℂ) *
              waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
          (θ : E3) *
        cdot (waveVec (-1) 1 β) (θ : E3) ^ l ∂sphereMeasure) =
      (l ! : ℂ) *
          (2 * (r : ℂ) *
            ((t : ℂ) +
              ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                (Real.cos (α - β) : ℂ))) ^ l *
          (radialFactor l ((k * r) ^ 2) : ℂ) /
        ((2 * l + 1)! : ℂ) := by
  rw [integral_sphere_planeWave_mul_cdot_pow _ _
    (hc_conj_waveVec_null β) l]
  rw [hc_scaled_waveVec_sq_sum, hc_scaled_waveVec_pair,
    hc_physical_radial_series]
  simp only [mul_assoc, mul_div_assoc]

/-- Cancel the factorial in the defining harmonic integrand and separate
the radial power from the angular polynomial. -/
private theorem hc_sphere_mixed_normalized
    (k t α r β : ℝ) (m : ℤ) (l : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      (cdot (waveVec (-1) 1 β) (θ : E3) ^ l /
          (l ! : ℂ) * cexp (I * m * β)) *
        planeWave
          (fun j =>
            (r : ℂ) *
              waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
          (θ : E3) ∂sphereMeasure) =
      ((r : ℂ) ^ l * (radialFactor l ((k * r) ^ 2) : ℂ) /
          ((2 * l + 1)! : ℂ)) *
        (cexp (I * m * β) *
          (2 * (t : ℂ) +
            2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
              (Real.cos (α - β) : ℂ)) ^ l) := by
  have hfac : (l ! : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero l)
  have hfac' : ((2 * l + 1)! : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2 * l + 1))
  have hpow :
      (2 * (r : ℂ) *
        ((t : ℂ) +
          ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
            (Real.cos (α - β) : ℂ))) ^ l =
      (r : ℂ) ^ l *
        (2 * (t : ℂ) +
          2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
            (Real.cos (α - β) : ℂ)) ^ l := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = (cexp (I * m * β) / (l ! : ℂ)) *
        (∫ θ : Metric.sphere (0 : E3) 1,
          planeWave
              (fun j =>
                (r : ℂ) *
                  waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
              (θ : E3) *
            cdot (waveVec (-1) 1 β) (θ : E3) ^ l ∂sphereMeasure) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with θ
      ring
    _ = _ := by
      rw [hc_sphere_mixed_moment, hpow]
      field_simp [hfac, hfac'] <;> ring

/-- Fubini for a sphere integral and an ordered interval, with the exact
product-integrability hypothesis needed below. -/
private theorem hc_sphere_interval_swap_of_integrable
    (a b : ℝ) (hab : a ≤ b)
    (f : Metric.sphere (0 : E3) 1 → ℝ → ℂ)
    (hF : Integrable (Function.uncurry f)
      (sphereMeasure.prod (volume.restrict (Set.Ioc a b)))) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      (∫ β in a..b, f θ β) ∂sphereMeasure) =
      ∫ β in a..b,
        ∫ θ : Metric.sphere (0 : E3) 1, f θ β ∂sphereMeasure := by
  letI : IsFiniteMeasure sphereMeasure :=
    ⟨by
      rw [sphereMeasure_univ]
      exact ENNReal.one_lt_top⟩
  simp only [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap hF

/-- After Fubini and the mixed-moment formula, only a scalar angular
Fourier integral remains. Product integrability is kept explicit. -/
private theorem hc_planeWave_fourier_reduction_of_integrable
    (k t α r : ℝ) (m : ℤ) (i : ℕ)
    (hF : Integrable
      (fun p : Metric.sphere (0 : E3) 1 × ℝ =>
        (cdot (waveVec (-1) 1 p.2) (p.1 : E3) ^ deg m i /
            ((deg m i)! : ℂ) * cexp (I * m * p.2)) *
          planeWave
            (fun j =>
              (r : ℂ) *
                waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
            (p.1 : E3))
      (sphereMeasure.prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harm m i (θ : E3)) *
        planeWave
          (fun j =>
            (r : ℂ) *
              waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
          (θ : E3) ∂sphereMeasure) =
      (√(((2 * deg m i + 1) * i ! *
          (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
        (1 / (2 * (Real.pi : ℂ))) *
        ((r : ℂ) ^ deg m i *
            (radialFactor (deg m i) ((k * r) ^ 2) : ℂ) /
          ((2 * deg m i + 1)! : ℂ)) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * (t : ℂ) +
              2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                (Real.cos (α - β) : ℂ)) ^ deg m i) := by
  let w : Fin 3 → ℂ := fun j =>
    (r : ℂ) * waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j
  let f : Metric.sphere (0 : E3) 1 → ℝ → ℂ := fun θ β =>
    (cdot (waveVec (-1) 1 β) (θ : E3) ^ deg m i /
        ((deg m i)! : ℂ) * cexp (I * m * β)) *
      planeWave w (θ : E3)
  let C : ℂ :=
    (√(((2 * deg m i + 1) * i ! *
        (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
      (1 / (2 * (Real.pi : ℂ)))
  let A : ℂ :=
    (r : ℂ) ^ deg m i *
        (radialFactor (deg m i) ((k * r) ^ 2) : ℂ) /
      ((2 * deg m i + 1)! : ℂ)
  let g : ℝ → ℂ := fun β =>
    cexp (I * m * β) *
      (2 * (t : ℂ) +
        2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
          (Real.cos (α - β) : ℂ)) ^ deg m i
  have hF' : Integrable (Function.uncurry f)
      (sphereMeasure.prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := hF
  have hpoint (θ : Metric.sphere (0 : E3) 1) :
      conj (harm m i (θ : E3)) * planeWave w (θ : E3) =
        C * ∫ β in (0 : ℝ)..(2 * Real.pi), f θ β := by
    dsimp only [C, f]
    rw [hc_conj_harm, intervalIntegral.integral_mul_const]
    ring
  have hinner :
      (fun β : ℝ =>
        ∫ θ : Metric.sphere (0 : E3) 1, f θ β ∂sphereMeasure) =
      (fun β : ℝ => A * g β) := by
    funext β
    simpa only [f, w, A, g] using
      (hc_sphere_mixed_normalized k t α r β m (deg m i))
  calc
    _ = C * (∫ θ : Metric.sphere (0 : E3) 1,
        (∫ β in (0 : ℝ)..(2 * Real.pi), f θ β) ∂sphereMeasure) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with θ
      exact hpoint θ
    _ = C * (∫ β in (0 : ℝ)..(2 * Real.pi),
        ∫ θ : Metric.sphere (0 : E3) 1, f θ β ∂sphereMeasure) := by
      rw [hc_sphere_interval_swap_of_integrable
        0 (2 * Real.pi) (by positivity) f hF']
    _ = C * (∫ β in (0 : ℝ)..(2 * Real.pi), A * g β) := by
      rw [hinner]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      dsimp only [C, A, g]
      ring

/-- A continuous function is integrable on the sphere times a bounded interval. -/
private theorem hc_sphere_interval_integrable
    (a b : ℝ)
    (f : Metric.sphere (0 : E3) 1 × ℝ → ℂ)
    (hf : Continuous f) :
    Integrable f
      (sphereMeasure.prod (volume.restrict (Set.Ioc a b))) := by
  letI : IsFiniteMeasure sphereMeasure :=
    ⟨by
      rw [sphereMeasure_univ]
      exact ENNReal.one_lt_top⟩
  letI : CompactSpace (Metric.sphere (0 : E3) 1) := by
    first
    | infer_instance
    | exact (isCompact_sphere (0 : E3) 1).compactSpace
    | exact (Metric.isCompact_sphere (0 : E3) 1).compactSpace
  have hK :
      IsCompact
        ((Set.univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ Set.Icc a b) :=
    isCompact_univ.prod isCompact_Icc
  have hI :
      IntegrableOn f
        ((Set.univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ Set.Icc a b)
        (sphereMeasure.prod volume) := by
    first
    | exact hK.integrableOn_of_continuousOn hf.continuousOn
    | exact hf.continuousOn.integrableOn_compact hK
    | exact ContinuousOn.integrableOn_compact hK hf.continuousOn
  have hsub :
      ((Set.univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ Set.Ioc a b) ⊆
        ((Set.univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ Set.Icc a b) := by
    rintro ⟨θ, β⟩ ⟨hθ, hβ⟩
    exact ⟨hθ, hβ.1.le, hβ.2⟩
  have hI' := hI.mono_set hsub
  change Integrable f
    ((sphereMeasure.prod volume).restrict
      ((Set.univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ Set.Ioc a b)) at hI'
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hI'
  exact hI'

/-- Product integrability for the harmonic Fourier integrand. -/
private theorem hc_planeWave_fourier_integrable
    (k t α r : ℝ) (m : ℤ) (i : ℕ) :
    Integrable
      (fun p : Metric.sphere (0 : E3) 1 × ℝ =>
        (cdot (waveVec (-1) 1 p.2) (p.1 : E3) ^ deg m i /
            ((deg m i)! : ℂ) * cexp (I * m * p.2)) *
          planeWave
            (fun j =>
              (r : ℂ) *
                waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
            (p.1 : E3))
      (sphereMeasure.prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
  apply hc_sphere_interval_integrable
  simp [planeWave, cdot, waveVec, Fin.sum_univ_succ] <;> fun_prop

private theorem hc_betaLM_pos (r : ℝ) (hr : 0 < r) (l μ : ℕ) :
    0 < betaLM r l μ := by
  unfold betaLM
  apply div_pos (pow_pos hr l)
  apply Real.sqrt_pos.2
  positivity

private theorem hc_TEntry_mul_beta (k r : ℝ) (hr : 0 < r)
    (l μ q : ℕ) :
    TEntry k r l μ q * betaLM r (l - 2 * q) μ =
      cLMQ l μ q * k ^ (2 * q) * betaLM r l μ := by
  have hb : betaLM r (l - 2 * q) μ ≠ 0 :=
    ne_of_gt (hc_betaLM_pos r hr (l - 2 * q) μ)
  unfold TEntry
  rw [mul_assoc, div_mul_cancel₀ _ hb]

private theorem hc_triangular_sum (k t r : ℝ) (hr : 0 < r)
    (m : ℤ) (i : ℕ) :
    (∑ q ∈ Finset.range (i / 2 + 1),
      TEntry k r (deg m i) m.natAbs q *
        betaLM r (deg m i - 2 * q) m.natAbs * t ^ (i - 2 * q)) =
      betaLM r (deg m i) m.natAbs *
        ∑ q ∈ Finset.range (i / 2 + 1),
          cLMQ (deg m i) m.natAbs q *
            k ^ (2 * q) * t ^ (i - 2 * q) := by
  simp_rw [hc_TEntry_mul_beta k r hr]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem hc_choose_factorials (n q : ℕ) (hq : q ≤ n) :
    (n.choose q : ℝ) * (q ! : ℝ) * ((n - q)! : ℝ) = (n ! : ℝ) := by
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hq)

/-- The factorial identity relating the Fourier binomial coefficients to `cLMQ`. -/
private theorem hc_cLMQ_choose (i μ q : ℕ) (hq : 2 * q ≤ i) :
    ((2 * (i + μ) + 1)! : ℝ) * cLMQ (i + μ) μ q =
      (((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) *
        (((i + μ).choose q : ℝ) *
          ((2 * (i + μ) - 2 * q).choose (i - 2 * q) : ℝ)) := by
  have hq₁ : q ≤ i + μ := by omega
  have hq₂ : i - 2 * q ≤ 2 * (i + μ) - 2 * q := by omega
  have hsub :
      2 * (i + μ) - 2 * q - (i - 2 * q) = i + 2 * μ := by
    omega
  have h₁ := hc_choose_factorials (i + μ) q hq₁
  have h₂ := hc_choose_factorials
    (2 * (i + μ) - 2 * q) (i - 2 * q) hq₂
  rw [hsub] at h₂
  have hf : ((2 * (i + μ))! : ℝ) ≠ 0 := by positivity
  have hqf : (q ! : ℝ) ≠ 0 := by positivity
  have hlf : ((i + μ - q)! : ℝ) ≠ 0 := by positivity
  have hif : ((i - 2 * q)! : ℝ) ≠ 0 := by positivity
  unfold cLMQ
  simp only [Nat.add_sub_cancel, Nat.cast_mul]
  rw [Nat.factorial_succ, Nat.cast_mul]
  rw [← h₁, ← h₂]
  field_simp [hf, hqf, hlf, hif] <;> ring

/-- Absorb the harmonic normalization and the radial factorial, coefficient by coefficient. -/
private theorem hc_normalized_choose (i μ q : ℕ) (hq : 2 * q ≤ i) :
    √(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) *
        (((i + μ).choose q : ℝ) *
          ((2 * (i + μ) - 2 * q).choose (i - 2 * q) : ℝ)) /
        ((2 * (i + μ) + 1)! : ℝ) =
      cLMQ (i + μ) μ q /
        √(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) := by
  let A : ℝ :=
    (((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ)
  let B : ℝ :=
    ((i + μ).choose q : ℝ) *
      ((2 * (i + μ) - 2 * q).choose (i - 2 * q) : ℝ)
  let F : ℝ := ((2 * (i + μ) + 1)! : ℝ)
  change √A * B / F = cLMQ (i + μ) μ q / √A
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hs : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hn : √A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hF : F ≠ 0 := by
    dsimp [F]
    positivity
  apply (div_eq_div_iff hF hn).2
  calc
    (√A * B) * √A = √A ^ 2 * B := by ring
    _ = A * B := by rw [hs]
    _ = F * cLMQ (i + μ) μ q :=
      (hc_cLMQ_choose i μ q hq).symm
    _ = cLMQ (i + μ) μ q * F := mul_comm _ _

/-- Normalize the whole finite Fourier coefficient sum. -/
private theorem hc_binomial_sum_normalization
    (k t r : ℝ) (i μ : ℕ) :
    (√(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) *
        r ^ (i + μ) / ((2 * (i + μ) + 1)! : ℝ)) *
        (∑ q ∈ Finset.range (i / 2 + 1),
          ((i + μ).choose q : ℝ) *
            ((2 * (i + μ) - 2 * q).choose (i - 2 * q) : ℝ) *
            k ^ (2 * q) * t ^ (i - 2 * q)) =
      betaLM r (i + μ) μ *
        ∑ q ∈ Finset.range (i / 2 + 1),
          cLMQ (i + μ) μ q * k ^ (2 * q) * t ^ (i - 2 * q) := by
  have hβ :
      betaLM r (i + μ) μ =
        r ^ (i + μ) /
          √(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) := by
    simp only [betaLM, Nat.add_sub_cancel,
      show i + μ + μ = i + 2 * μ by omega]
  rw [hβ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q < i / 2 + 1 := Finset.mem_range.mp hq
  have hq₂ : 2 * q ≤ i := by omega
  calc
    _ =
        (√(((2 * (i + μ) + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) *
            (((i + μ).choose q : ℝ) *
              ((2 * (i + μ) - 2 * q).choose (i - 2 * q) : ℝ)) /
            ((2 * (i + μ) + 1)! : ℝ)) *
          (r ^ (i + μ) * (k ^ (2 * q) * t ^ (i - 2 * q))) := by
            ring
    _ = _ := by
      rw [hc_normalized_choose i μ q hq₂]
      ring

/-- An integral Fourier frequency has period `2π`. -/
private theorem hc_exp_fourier_periodic (m : ℤ) :
    Function.Periodic (fun β : ℝ => cexp (I * m * β))
      (2 * Real.pi) := by
  have hturn :
      cexp (I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * I) by
      push_cast
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  intro β
  change cexp (I * (m : ℂ) * ((β + 2 * Real.pi : ℝ) : ℂ)) =
    cexp (I * (m : ℂ) * (β : ℂ))
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, hturn, mul_one]

/-- Translate the angular variable and use periodicity to remove the azimuth. -/
private theorem hc_angular_shift
    (lam t : ℂ) (α : ℝ) (m : ℤ) (l : ℕ) :
    (∫ β in (0 : ℝ)..(2 * Real.pi),
      cexp (I * m * β) *
        (2 * t + 2 * lam * (Real.cos (α - β) : ℂ)) ^ l) =
      cexp (I * m * α) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * t + 2 * lam * (Real.cos β : ℂ)) ^ l) := by
  let f : ℝ → ℂ := fun β =>
    cexp (I * m * β) *
      (2 * t + 2 * lam * (Real.cos β : ℂ)) ^ l
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro β
    have he :
        cexp (I * (m : ℂ) * ((β + 2 * Real.pi : ℝ) : ℂ)) =
          cexp (I * (m : ℂ) * (β : ℂ)) :=
      (hc_exp_fourier_periodic m) β
    dsimp only [f]
    rw [he, Real.cos_add_two_pi]
  have hpoint (β : ℝ) :
      cexp (I * m * β) *
          (2 * t + 2 * lam * (Real.cos (α - β) : ℂ)) ^ l =
        cexp (I * m * α) * f (β + -α) := by
    have he :
        cexp (I * m * β) =
          cexp (I * m * α) * cexp (I * m * (β + -α)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hc : Real.cos (α - β) = Real.cos (β + -α) := by
      rw [show α - β = -(β + -α) by ring, Real.cos_neg]
    dsimp only [f]
    rw [he, hc]
    simp only [Complex.ofReal_add, Complex.ofReal_neg] <;> ring
  calc
    _ = ∫ β in (0 : ℝ)..(2 * Real.pi),
        cexp (I * m * α) * f (β + -α) := by
      apply intervalIntegral.integral_congr
      intro β _
      exact hpoint β
    _ = cexp (I * m * α) *
        (∫ β in (0 : ℝ)..(2 * Real.pi), f (β + -α)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = cexp (I * m * α) *
        (∫ β in (-α)..(-α + 2 * Real.pi), f β) := by
      congr 1
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
    _ = cexp (I * m * α) *
        (∫ β in (0 : ℝ)..(2 * Real.pi), f β) := by
      congr 1
      simpa only [zero_add] using hp.intervalIntegral_add_eq (-α) 0
    _ = _ := rfl

/-- Orthogonality of integral exponential frequencies, with normalized measure. -/
private theorem hc_fourier_average_exp (n : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi), cexp (I * n * β)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have hπ : 2 * (Real.pi : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have hint :
        (∫ β in (0 : ℝ)..(2 * Real.pi), (1 : ℂ)) =
          2 * (Real.pi : ℂ) := by
      rw [intervalIntegral.integral_const]
      apply Complex.ext <;> simp
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      if_pos rfl]
    rw [hint]
    exact div_mul_cancel₀ (1 : ℂ) hπ
  · rw [if_neg hn]
    have hc : I * (n : ℂ) ≠ 0 := by
      apply mul_ne_zero I_ne_zero
      exact_mod_cast hn
    first
    | rw [intervalIntegral.integral_exp_mul_complex hc]
    | rw [integral_exp_mul_complex hc]
    have hturn :
        cexp (I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      simpa using (hc_exp_fourier_periodic n) 0
    rw [hturn]
    simp

/-- The pair of opposite exponential frequencies is twice the cosine. -/
private theorem hc_exp_cos_pair (β : ℝ) :
    cexp (I * (β : ℂ)) + cexp (-(I * (β : ℂ))) =
      2 * (Real.cos β : ℂ) := by
  have hplus :
      cexp (I * (β : ℂ)) =
        Complex.cos (β : ℂ) + Complex.sin (β : ℂ) * I := by
    rw [show I * (β : ℂ) = (β : ℂ) * I by ring,
      Complex.exp_mul_I]
  have hminus :
      cexp (-(I * (β : ℂ))) =
        Complex.cos (β : ℂ) - Complex.sin (β : ℂ) * I := by
    rw [show -(I * (β : ℂ)) = (-(β : ℂ)) * I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hplus, hminus, Complex.ofReal_cos]
  ring

/-- Combine the three frequencies appearing in the double binomial expansion. -/
private theorem hc_exp_fourier_product
    (m : ℤ) (b c : ℕ) (β : ℝ) :
    cexp (I * m * β) *
        cexp (I * (β : ℂ)) ^ b *
        cexp (-(I * (β : ℂ))) ^ c =
      cexp (I * (m + (b : ℤ) - (c : ℤ)) * β) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Real weight of a term in the Laurent expansion of
`(2t + λ(z + z⁻¹))^l`. -/
private noncomputable def hc_laurentWeight
    (l a b : ℕ) (lam t : ℝ) : ℝ :=
  (l.choose a : ℝ) * (a.choose b : ℝ) *
    (2 * t) ^ (l - a) * lam ^ a

/-- A double use of the binomial theorem gives a finite Fourier expansion. -/
private theorem hc_angular_laurent_expansion
    (lam t : ℝ) (m : ℤ) (l : ℕ) (β : ℝ) :
    cexp (I * m * β) *
        (2 * (t : ℂ) + 2 * (lam : ℂ) * (Real.cos β : ℂ)) ^ l =
      ∑ a ∈ Finset.range (l + 1),
        ∑ b ∈ Finset.range (a + 1),
          (hc_laurentWeight l a b lam t : ℂ) *
            cexp (I * (m + (b : ℤ) - ((a - b : ℕ) : ℤ)) * β) := by
  let u : ℂ := cexp (I * (β : ℂ))
  let v : ℂ := cexp (-(I * (β : ℂ)))
  have hbase :
      2 * (t : ℂ) + 2 * (lam : ℂ) * (Real.cos β : ℂ) =
        (lam : ℂ) * (u + v) + 2 * (t : ℂ) := by
    dsimp only [u, v]
    rw [hc_exp_cos_pair]
    ring
  rw [hbase, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_pow, add_pow]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (hc_laurentWeight l a b lam t : ℂ) *
        (cexp (I * m * β) * u ^ b * v ^ (a - b)) := by
      dsimp only [hc_laurentWeight]
      push_cast
      ring
    _ = _ := by
      dsimp only [u, v]
      rw [hc_exp_fourier_product]

/-- Integration of the finite Laurent expansion selects its constant frequency. -/
private theorem hc_angular_laurent_average
    (lam t : ℝ) (m : ℤ) (l : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * (t : ℂ) + 2 * (lam : ℂ) * (Real.cos β : ℂ)) ^ l) =
      ∑ a ∈ Finset.range (l + 1),
        ∑ b ∈ Finset.range (a + 1),
          if m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0 then
            (hc_laurentWeight l a b lam t : ℂ)
          else 0 := by
  simp_rw [hc_angular_laurent_expansion lam t m l]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_const_mul]
      calc
        _ = (hc_laurentWeight l a b lam t : ℂ) *
            ((1 / (2 * (Real.pi : ℂ))) *
              (∫ β in (0 : ℝ)..(2 * Real.pi),
                cexp (I * (m + (b : ℤ) -
                  ((a - b : ℕ) : ℤ)) * β))) := by
          ring
        _ = _ := by
          have hav :=
            hc_fourier_average_exp
              (m + (b : ℤ) - ((a - b : ℕ) : ℤ))
          rw [Int.cast_sub, Int.cast_add] at hav
          rw [hav]
          split_ifs <;> simp
    · intro b _
      apply Continuous.intervalIntegrable
      fun_prop
  · intro a _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The selected frequency, written as a condition on natural numbers.
For `m ≥ 0` the inner sum is reflected, `b ↦ a - b`. -/
private theorem hc_laurent_inner_sum
    (lam t : ℝ) (m : ℤ) (l a : ℕ) (hal : a ≤ l) :
    (∑ b ∈ Finset.range (a + 1),
        if m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0 then
          hc_laurentWeight l a b lam t
        else 0) =
      ∑ b ∈ Finset.range (a + 1),
        if l + m.natAbs = (l - a) + 2 * b then
          hc_laurentWeight l a b lam t
        else 0 := by
  by_cases hm : m < 0
  · apply Finset.sum_congr rfl
    intro b hb
    have hba : b < a + 1 := Finset.mem_range.mp hb
    have hiff :
        (m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0) ↔
          (l + m.natAbs = (l - a) + 2 * b) := by
      omega
    simp only [hiff]
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro b hb
    have hba : b < a + 1 := Finset.mem_range.mp hb
    have hidx : a + 1 - 1 - b = a - b := by omega
    have hiff :
        (m + ((a - b : ℕ) : ℤ) - ((a - (a - b) : ℕ) : ℤ) = 0) ↔
          (l + m.natAbs = (l - a) + 2 * b) := by
      omega
    have hw : hc_laurentWeight l a (a - b) lam t =
        hc_laurentWeight l a b lam t := by
      unfold hc_laurentWeight
      rw [Nat.choose_symm (Nat.le_of_lt_succ hba)]
    rw [hidx, hw]
    simp only [hiff]

/-- The coefficients of `(λ(X² + 1) + 2tX)^l` by a double binomial expansion. -/
private theorem hc_laurent_poly_coeff
    (lam t : ℝ) (l n : ℕ) :
    ((Polynomial.C lam * (Polynomial.X ^ 2 + 1) +
        Polynomial.C (2 * t) * Polynomial.X) ^ l : Polynomial ℝ).coeff n =
      ∑ a ∈ Finset.range (l + 1),
        ∑ b ∈ Finset.range (a + 1),
          if n = (l - a) + 2 * b then
            hc_laurentWeight l a b lam t
          else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  have hterm :
      ((Polynomial.C lam * (Polynomial.X ^ 2 + 1)) ^ a *
          (Polynomial.C (2 * t) * Polynomial.X) ^ (l - a) *
          (l.choose a : Polynomial ℝ) : Polynomial ℝ) =
        ∑ b ∈ Finset.range (a + 1),
          Polynomial.C (hc_laurentWeight l a b lam t) *
            Polynomial.X ^ ((l - a) + 2 * b) := by
    rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    unfold hc_laurentWeight
    simp only [map_mul, map_pow, map_natCast, one_pow, mul_one]
    ring
  rw [hterm, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  rw [Polynomial.coeff_C_mul_X_pow]

/-- The coefficients of a power of a linear polynomial. -/
private theorem hc_linear_pow_coeff (lam t : ℝ) (N j : ℕ) :
    ((Polynomial.C lam * Polynomial.X + Polynomial.C t) ^ N :
        Polynomial ℝ).coeff j =
      lam ^ j * t ^ (N - j) * (N.choose j : ℝ) := by
  have hexp :
      ((Polynomial.C lam * Polynomial.X + Polynomial.C t) ^ N :
          Polynomial ℝ) =
        ∑ c ∈ Finset.range (N + 1),
          Polynomial.C (lam ^ c * t ^ (N - c) * (N.choose c : ℝ)) *
            Polynomial.X ^ c := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro c _
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · have hNj : N < j := by
      rw [Finset.mem_range] at hj
      omega
    rw [Nat.choose_eq_zero_of_lt hNj]
    simp

/-- Completing the square: `λ(λ(X² + 1) + 2tX) = (λX + t)² + k²`. -/
private theorem hc_laurent_poly_square
    (lam k t : ℝ) (hsq : lam ^ 2 = t ^ 2 + k ^ 2) (l : ℕ) :
    (Polynomial.C (lam ^ l) *
        (Polynomial.C lam * (Polynomial.X ^ 2 + 1) +
          Polynomial.C (2 * t) * Polynomial.X) ^ l : Polynomial ℝ) =
      ∑ q ∈ Finset.range (l + 1),
        Polynomial.C ((l.choose q : ℝ) * k ^ (2 * q)) *
          (Polynomial.C lam * Polynomial.X + Polynomial.C t) ^
            (2 * (l - q)) := by
  have hC : (Polynomial.C lam ^ 2 : Polynomial ℝ) =
      Polynomial.C t ^ 2 + Polynomial.C k ^ 2 := by
    rw [← map_pow, hsq, map_add, map_pow, map_pow]
  have hbase :
      (Polynomial.C lam *
          (Polynomial.C lam * (Polynomial.X ^ 2 + 1) +
            Polynomial.C (2 * t) * Polynomial.X) : Polynomial ℝ) =
        Polynomial.C k ^ 2 +
          (Polynomial.C lam * Polynomial.X + Polynomial.C t) ^ 2 := by
    have htwo : (Polynomial.C (2 * t) : Polynomial ℝ) =
        2 * Polynomial.C t := by
      rw [map_mul]
      rfl
    rw [htwo]
    linear_combination hC
  rw [map_pow, ← mul_pow, hbase, add_pow]
  apply Finset.sum_congr rfl
  intro q _
  simp only [map_mul, map_pow, map_natCast, pow_mul]
  ring

/-- The remaining purely finite coefficient identity.
There are no integrals or complex-valued functions in this statement. -/
private theorem hc_laurent_coefficient_binomial_nonzero
    (k t : ℝ) (m : ℤ) (i : ℕ)
    (hpos : 0 < deg m i)
    (hlam : √(t ^ 2 + k ^ 2) ≠ 0) :
    (∑ a ∈ Finset.range (deg m i + 1),
      ∑ b ∈ Finset.range (a + 1),
        if m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0 then
          hc_laurentWeight (deg m i) a b (√(t ^ 2 + k ^ 2)) t
        else 0) =
      √(t ^ 2 + k ^ 2) ^ m.natAbs *
        ∑ q ∈ Finset.range (i / 2 + 1),
          ((deg m i).choose q : ℝ) *
            ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
            k ^ (2 * q) * t ^ (i - 2 * q) := by
  have hsq : √(t ^ 2 + k ^ 2) ^ 2 = t ^ 2 + k ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg k))
  generalize √(t ^ 2 + k ^ 2) = lam at hlam hsq ⊢
  have hl : deg m i = i + m.natAbs := rfl
  generalize deg m i = l at hl hpos ⊢
  have hleft :
      (∑ a ∈ Finset.range (l + 1),
        ∑ b ∈ Finset.range (a + 1),
          if m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0 then
            hc_laurentWeight l a b lam t
          else 0) =
        ((Polynomial.C lam * (Polynomial.X ^ 2 + 1) +
          Polynomial.C (2 * t) * Polynomial.X) ^ l :
            Polynomial ℝ).coeff (l + m.natAbs) := by
    rw [hc_laurent_poly_coeff]
    apply Finset.sum_congr rfl
    intro a ha
    exact hc_laurent_inner_sum lam t m l a
      (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
  rw [hleft]
  apply mul_left_cancel₀ (pow_ne_zero l hlam)
  rw [← Polynomial.coeff_C_mul, hc_laurent_poly_square lam k t hsq l,
    Polynomial.finsetSum_coeff, ← mul_assoc, ← pow_add, Finset.mul_sum]
  symm
  have hsub : Finset.range (i / 2 + 1) ⊆ Finset.range (l + 1) := by
    intro q hq
    rw [Finset.mem_range] at hq ⊢
    omega
  apply Finset.sum_subset_zero_on_sdiff hsub
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hq
    rw [Polynomial.coeff_C_mul, hc_linear_pow_coeff,
      Nat.choose_eq_zero_of_lt (show 2 * (l - q) < l + m.natAbs by omega)]
    simp
  · intro q hq
    rw [Finset.mem_range] at hq
    have hchoose : (2 * l - 2 * q).choose (i - 2 * q) =
        (2 * (l - q)).choose (l + m.natAbs) := by
      rw [show 2 * l - 2 * q = 2 * (l - q) by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have hexp : 2 * (l - q) - (l + m.natAbs) = i - 2 * q := by omega
    rw [Polynomial.coeff_C_mul, hc_linear_pow_coeff, hchoose, hexp]
    ring

/-- The remaining coefficient-extraction identity, with zero azimuth and
nonzero transverse length. -/
private theorem hc_angular_fourier_centered_nonzero
    (k t : ℝ) (m : ℤ) (i : ℕ)
    (hpos : 0 < deg m i)
    (hlam : √(t ^ 2 + k ^ 2) ≠ 0) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * (t : ℂ) +
              2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                (Real.cos β : ℂ)) ^ deg m i) =
      ((√(t ^ 2 + k ^ 2) ^ m.natAbs *
        ∑ q ∈ Finset.range (i / 2 + 1),
          ((deg m i).choose q : ℝ) *
            ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
            k ^ (2 * q) * t ^ (i - 2 * q) : ℝ) : ℂ) := by
  rw [hc_angular_laurent_average]
  calc
    _ = ((∑ a ∈ Finset.range (deg m i + 1),
          ∑ b ∈ Finset.range (a + 1),
            if m + (b : ℤ) - ((a - b : ℕ) : ℤ) = 0 then
              hc_laurentWeight (deg m i) a b (√(t ^ 2 + k ^ 2)) t
            else 0 : ℝ) : ℂ) := by
      push_cast <;> simp only [apply_ite, Complex.ofReal_zero]
    _ = _ := congrArg (fun x : ℝ => (x : ℂ))
      (hc_laurent_coefficient_binomial_nonzero k t m i hpos hlam)

/-- The centered positive-degree identity also includes the degenerate
case `λ = 0`, where both physical parameters vanish. -/
private theorem hc_angular_fourier_centered
    (k t : ℝ) (m : ℤ) (i : ℕ)
    (hpos : 0 < deg m i) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * (t : ℂ) +
              2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                (Real.cos β : ℂ)) ^ deg m i) =
      ((√(t ^ 2 + k ^ 2) ^ m.natAbs *
        ∑ q ∈ Finset.range (i / 2 + 1),
          ((deg m i).choose q : ℝ) *
            ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
            k ^ (2 * q) * t ^ (i - 2 * q) : ℝ) : ℂ) := by
  by_cases hlam : √(t ^ 2 + k ^ 2) = 0
  · have hs := Real.sq_sqrt
      (show 0 ≤ t ^ 2 + k ^ 2 from
        add_nonneg (sq_nonneg t) (sq_nonneg k))
    rw [hlam] at hs
    have ht : t = 0 := by
      nlinarith [sq_nonneg k]
    have hk : k = 0 := by
      nlinarith [sq_nonneg t]
    subst t
    subst k
    have hdeg : deg m i ≠ 0 := Nat.ne_of_gt hpos
    by_cases hm : m.natAbs = 0
    · have hi : i ≠ 0 := by
        intro hi
        apply hdeg
        simp [deg, hi, hm]
      have hsum :
          (∑ q ∈ Finset.range (i / 2 + 1),
            ((deg m i).choose q : ℝ) *
              ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
              (0 : ℝ) ^ (2 * q) * (0 : ℝ) ^ (i - 2 * q)) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        by_cases hq : q = 0
        · subst q
          simp [hi]
        · have htwo : 2 * q ≠ 0 := by omega
          simp [htwo]
      rw [hsum]
      simp [hdeg]
    · simp [hdeg, hm]
  · exact hc_angular_fourier_centered_nonzero k t m i hpos hlam

/-- The scalar angular Fourier identity, independent of the sphere integral
and of all radial and harmonic normalization factors. -/
private theorem hc_angular_fourier_binomial
    (k t α : ℝ) (m : ℤ) (i : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          cexp (I * m * β) *
            (2 * (t : ℂ) +
              2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                (Real.cos (α - β) : ℂ)) ^ deg m i) =
      cexp (I * m * α) *
        ((√(t ^ 2 + k ^ 2) ^ m.natAbs *
          ∑ q ∈ Finset.range (i / 2 + 1),
            ((deg m i).choose q : ℝ) *
              ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
              k ^ (2 * q) * t ^ (i - 2 * q) : ℝ) : ℂ) := by
  by_cases hdeg : deg m i = 0
  · have hsum : i + m.natAbs = 0 := hdeg
    have hi : i = 0 := by omega
    have hmabs : m.natAbs = 0 := by omega
    have hm : m = 0 := by simpa using hmabs
    subst m
    subst i
    have hπ : 2 * (Real.pi : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have hint :
        (∫ β in (0 : ℝ)..(2 * Real.pi), (1 : ℂ)) =
          2 * (Real.pi : ℂ) := by
      rw [intervalIntegral.integral_const]
      apply Complex.ext <;> simp
    calc
      _ = (1 / (2 * (Real.pi : ℂ))) *
          (∫ β in (0 : ℝ)..(2 * Real.pi), (1 : ℂ)) := by
            simp [deg]
      _ = 1 := by
        rw [hint]
        exact div_mul_cancel₀ (1 : ℂ) hπ
      _ = _ := by simp [deg]
  · have hpos : 0 < deg m i := Nat.pos_of_ne_zero hdeg
    rw [hc_angular_shift]
    calc
      _ = cexp (I * m * α) *
          ((1 / (2 * (Real.pi : ℂ))) *
            (∫ β in (0 : ℝ)..(2 * Real.pi),
              cexp (I * m * β) *
                (2 * (t : ℂ) +
                  2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                    (Real.cos β : ℂ)) ^ deg m i)) := by
        ring
      _ = _ := by
        rw [hc_angular_fourier_centered k t m i hpos]

/--
The analytic/Fourier step, expressed with binomial coefficients before
the factorial normalization is absorbed into `betaLM` and `cLMQ`.
The degree-zero case follows directly from the plane-wave sphere integral.
-/
private theorem hc_planeWave_binomial
    (k t α r : ℝ) (hr : 0 < r) (m : ℤ) (i : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, conj (harm m i (θ : E3)) *
        planeWave
          (fun j =>
            (r : ℂ) *
              waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
          (θ : E3) ∂sphereMeasure =
      cexp (I * m * α) *
        ((radialFactor (deg m i) ((k * r) ^ 2) *
          √(t ^ 2 + k ^ 2) ^ m.natAbs *
          ((√(((2 * deg m i + 1) * i ! *
                (i + 2 * m.natAbs)! : ℕ) : ℝ) *
              r ^ deg m i / ((2 * deg m i + 1)! : ℝ)) *
            ∑ q ∈ Finset.range (i / 2 + 1),
              ((deg m i).choose q : ℝ) *
                ((2 * deg m i - 2 * q).choose (i - 2 * q) : ℝ) *
                k ^ (2 * q) * t ^ (i - 2 * q)) : ℝ) : ℂ) := by
  rw [hc_planeWave_fourier_reduction_of_integrable k t α r m i
    (hc_planeWave_fourier_integrable k t α r m i)]
  calc
    _ =
        ((√(((2 * deg m i + 1) * i ! *
            (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
          ((r : ℂ) ^ deg m i *
              (radialFactor (deg m i) ((k * r) ^ 2) : ℂ) /
            ((2 * deg m i + 1)! : ℂ))) *
        ((1 / (2 * (Real.pi : ℂ))) *
          (∫ β in (0 : ℝ)..(2 * Real.pi),
            cexp (I * m * β) *
              (2 * (t : ℂ) +
                2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) *
                  (Real.cos (α - β) : ℂ)) ^ deg m i)) := by
      ring
    _ = _ := by
      rw [hc_angular_fourier_binomial k t α m i]
      push_cast
      ring

/--
The remaining analytic/Fourier identity. The wave has been rescaled to the
unit sphere, and the triangular coefficients have been cancelled and factored.
-/
private theorem harm_coef_planeWave_reduced
    (k t α r : ℝ) (hr : 0 < r) (m : ℤ) (i : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, conj (harm m i (θ : E3)) *
        planeWave
          (fun j =>
            (r : ℂ) *
              waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α j)
          (θ : E3) ∂sphereMeasure =
      cexp (I * m * α) *
        ((radialFactor (deg m i) ((k * r) ^ 2) *
          √(t ^ 2 + k ^ 2) ^ m.natAbs *
          (betaLM r (deg m i) m.natAbs *
            ∑ q ∈ Finset.range (i / 2 + 1),
              cLMQ (deg m i) m.natAbs q *
                k ^ (2 * q) * t ^ (i - 2 * q)) : ℝ) : ℂ) := by
  have hnorm := hc_binomial_sum_normalization k t r i m.natAbs
  simpa only [deg, hnorm] using
    (hc_planeWave_binomial k t α r hr m i)

/-- The coefficient of `e^{w·x}`, `w = (i λ cos α, i λ sin α, t)`, `λ² = t² + k²`, on the sphere of radius `r`. -/
theorem harm_coef_planeWave (k t α r : ℝ) (hr : 0 < r) (m : ℤ) (i : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, conj (harm m i (θ : E3)) *
        planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α) (r • (θ : E3)) ∂sphereMeasure =
      cexp (I * m * α) * ((radialFactor (deg m i) ((k * r) ^ 2) * √(t ^ 2 + k ^ 2) ^ m.natAbs *
        ∑ q ∈ Finset.range (i / 2 + 1), TEntry k r (deg m i) m.natAbs q *
          betaLM r (deg m i - 2 * q) m.natAbs * t ^ (i - 2 * q) : ℝ) : ℂ) := by
  rw [hc_triangular_sum k t r hr m i]
  simpa only [hc_planeWave_real_smul] using
    (harm_coef_planeWave_reduced k t α r hr m i)

end MaxwellCapacity
