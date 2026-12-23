/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.SphereInt

/-! Orthonormality of the solid harmonics on the unit sphere. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat ComplexConjugate

namespace MaxwellCapacity

private theorem cdot_real_smul (w : Fin 3 → ℂ) (r : ℝ) (x : E3) :
    cdot w (r • x) = (r : ℂ) * cdot w x := by
  change (∑ j : Fin 3, w j * ((r * x j : ℝ) : ℂ)) =
    (r : ℂ) * ∑ j : Fin 3, w j * (x j : ℂ)
  simp only [Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem conj_cdot (w : Fin 3 → ℂ) (x : E3) :
    conj (cdot w x) = cdot (fun j => conj (w j)) x := by
  simp [cdot]

private theorem waveVec_null (α : ℝ) :
    (∑ j : Fin 3, waveVec 1 1 α j ^ 2) = 0 := by
  have htrig :
      (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  rw [Fin.sum_univ_three]
  change
    (I * 1 * (Real.cos α : ℂ)) ^ 2 +
      (I * 1 * (Real.sin α : ℂ)) ^ 2 + (1 : ℂ) ^ 2 = 0
  simp only [mul_one, mul_pow, Complex.I_sq, one_pow]
  linear_combination -htrig

private theorem waveVec_conj_null (α : ℝ) :
    (∑ j : Fin 3, conj (waveVec 1 1 α j) ^ 2) = 0 := by
  simpa only [map_sum, map_pow, map_zero] using
    congrArg conj (waveVec_null α)

private theorem waveVec_conj_mul (α β : ℝ) :
    (∑ j : Fin 3, conj (waveVec 1 1 α j) * waveVec 1 1 β j) =
      1 + (Real.cos (α - β) : ℂ) := by
  rw [Fin.sum_univ_three]
  change
    conj (I * 1 * (Real.cos α : ℂ)) * (I * 1 * (Real.cos β : ℂ)) +
      conj (I * 1 * (Real.sin α : ℂ)) * (I * 1 * (Real.sin β : ℂ)) +
      conj (1 : ℂ) * 1 =
        1 + (Real.cos (α - β) : ℂ)
  simp only [mul_one, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal,
    Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem integral_sphere_wave_mixed (α β : ℝ) (l l' : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1,
        conj (cdot (waveVec 1 1 α) (θ : E3)) ^ l *
          cdot (waveVec 1 1 β) (θ : E3) ^ l' ∂sphereMeasure =
      if l = l' then
        (l ! : ℂ) ^ 2 * (2 + 2 * (Real.cos (α - β) : ℂ)) ^ l /
          ((2 * l + 1)! : ℂ)
      else 0 := by
  simpa only [conj_cdot, waveVec_conj_mul, mul_add, mul_one] using
    integral_sphere_cdot_pow_mul_cdot_pow
      (fun j => conj (waveVec 1 1 α j)) (waveVec 1 1 β)
      (waveVec_conj_null α) (waveVec_null β) l l'

private theorem integral_exp_int (n : ℤ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      cexp (I * (n : ℂ) * (α : ℂ))) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    have hc : I * (n : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast hn
    have hend :
        cexp ((I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      calc
        cexp ((I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) =
            cexp ((n : ℂ) * (2 * (Real.pi : ℂ) * I)) := by
              congr 1
              push_cast
              ring
        _ = 1 := Complex.exp_int_mul_two_pi_mul_I n
    have hderiv (x : ℝ) :
        HasDerivAt
          (fun t : ℝ =>
            cexp ((I * (n : ℂ)) * (t : ℂ)) / (I * (n : ℂ)))
          (cexp ((I * (n : ℂ)) * (x : ℂ))) x := by
      have hreal :
          HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
        simpa only [Complex.ofRealCLM_apply] using!
          (Complex.ofRealCLM.hasDerivAt (x := x))
      have hlin :
          HasDerivAt
            (fun t : ℝ => (I * (n : ℂ)) * (t : ℂ))
            (I * (n : ℂ)) x := by
        simpa using hreal.const_mul (I * (n : ℂ))
      have he :
          HasDerivAt
            (fun t : ℝ => cexp ((I * (n : ℂ)) * (t : ℂ)))
            (cexp ((I * (n : ℂ)) * (x : ℂ)) * (I * (n : ℂ))) x := by
        first
        | simpa only [mul_comm] using hlin.cexp
        | simpa only [mul_comm] using
            (Complex.hasDerivAt_exp _).comp x hlin
      convert he.div_const (I * (n : ℂ)) using 1 <;> simp [hc]
    have hcont :
        Continuous (fun α : ℝ => cexp (I * (n : ℂ) * (α : ℂ))) := by
      fun_prop
    have hFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x (_ : x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) => hderiv x)
        (hcont.intervalIntegrable _ _)
    simpa only [hend, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self] using hFTC

private theorem normalized_integral_exp_int (n : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          cexp (I * (n : ℂ) * (α : ℂ))) =
      if n = 0 then 1 else 0 := by
  have hp : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_int]
  by_cases hn : n = 0
  · simp only [if_pos hn, one_div, inv_mul_cancel₀ hp]
  · simp only [if_neg hn, mul_zero]

/-- The elementary factorization used to expand the angular kernel. -/
private theorem cosine_kernel_factorization (α : ℝ) :
    2 + 2 * (Real.cos α : ℂ) =
      cexp (-(I * (α : ℂ))) *
        (1 + cexp (I * (α : ℂ))) ^ 2 := by
  have hpos :
      cexp (I * (α : ℂ)) =
        (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
    rw [mul_comm I (α : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hneg :
      cexp (-(I * (α : ℂ))) =
        (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
    have harg : -(I * (α : ℂ)) = ((-α : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have htrig :
      (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  rw [hpos, hneg]
  linear_combination
    -((Real.cos α : ℂ) + 2 + (Real.sin α : ℂ) * I) * htrig +
      (((Real.cos α : ℂ) + 2) * (Real.sin α : ℂ) ^ 2 +
        (Real.sin α : ℂ) ^ 3 * I) * Complex.I_sq

private theorem cosine_kernel_pow_factorization (l : ℕ) (α : ℝ) :
    (2 + 2 * (Real.cos α : ℂ)) ^ l =
      cexp (-(I * (l : ℂ) * (α : ℂ))) *
        (1 + cexp (I * (α : ℂ))) ^ (2 * l) := by
  calc
    (2 + 2 * (Real.cos α : ℂ)) ^ l =
        cexp (-(I * (α : ℂ))) ^ l *
          (1 + cexp (I * (α : ℂ))) ^ (2 * l) := by
      rw [cosine_kernel_factorization, mul_pow, pow_mul]
    _ = _ := by
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      ring

theorem harm_continuous (m : ℤ) (i : ℕ) : Continuous (harm m i) := by
  have hw (j : Fin 3) :
      Continuous (fun α : ℝ => waveVec 1 1 α j) := by
    fin_cases j <;> simp [waveVec] <;> fun_prop
  have hx (j : Fin 3) :
      Continuous (fun p : E3 × ℝ => (p.1 j : ℂ)) := by
    first
    | exact Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
    | fun_prop
  have hd :
      Continuous (fun p : E3 × ℝ => cdot (waveVec 1 1 p.2) p.1) := by
    unfold cdot
    exact continuous_finset_sum _ fun j _ =>
      ((hw j).comp continuous_snd).mul (hx j)
  have he :
      Continuous (fun p : E3 × ℝ => cexp (-(I * m * p.2))) := by
    fun_prop
  have hf :
      Continuous (fun p : E3 × ℝ =>
        cdot (waveVec 1 1 p.2) p.1 ^ deg m i / ((deg m i)! : ℂ) *
          cexp (-(I * m * p.2))) :=
    ((hd.pow _).div_const _).mul he
  have hi :
      Continuous (fun x : E3 =>
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          cdot (waveVec 1 1 α) x ^ deg m i / ((deg m i)! : ℂ) *
            cexp (-(I * m * α))) := by
    exact
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hf (0 : ℝ) (2 * Real.pi)
  unfold harm
  exact continuous_const.mul (continuous_const.mul hi)

theorem harm_smul (m : ℤ) (i : ℕ) (r : ℝ) (x : E3) : harm m i (r • x) = (r : ℂ) ^ deg m i * harm m i x := by
  have hα (α : ℝ) :
      cdot (waveVec 1 1 α) (r • x) ^ deg m i / ((deg m i)! : ℂ) *
          cexp (-(I * m * α)) =
        (r : ℂ) ^ deg m i *
          (cdot (waveVec 1 1 α) x ^ deg m i / ((deg m i)! : ℂ) *
            cexp (-(I * m * α))) := by
    rw [cdot_real_smul, mul_pow]
    ring
  unfold harm
  simp_rw [hα]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The real normalization factor, separated from the generating integral. -/
private noncomputable def harmScale (m : ℤ) (i : ℕ) : ℝ :=
  √(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ)

/-- The generating Fourier coefficient before multiplication by `harmScale`. -/
private noncomputable def harmFourier (m : ℤ) (i : ℕ) (x : E3) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      cdot (waveVec 1 1 α) x ^ deg m i / ((deg m i)! : ℂ) *
        cexp (-(I * m * α))

private theorem harm_eq_scale_mul_fourier (m : ℤ) (i : ℕ) (x : E3) :
    harm m i x = (harmScale m i : ℂ) * harmFourier m i x := by
  rfl

private theorem harmScale_normalization (m : ℤ) (i : ℕ) :
    (harmScale m i : ℂ) ^ 2 *
        ((2 * deg m i).choose i : ℂ) / ((2 * deg m i + 1)! : ℂ) = 1 := by
  have hi : i ≤ 2 * deg m i := by
    unfold deg
    omega
  have hsub : 2 * deg m i - i = i + 2 * m.natAbs := by
    unfold deg
    omega
  have hchoose :
      (2 * deg m i).choose i * i ! * (i + 2 * m.natAbs)! =
        (2 * deg m i)! := by
    have hc := Nat.choose_mul_factorial_mul_factorial hi
    rw [hsub] at hc
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc
  have hfactorNat :
      ((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)!) *
          (2 * deg m i).choose i =
        (2 * deg m i + 1)! := by
    calc
      ((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)!) *
            (2 * deg m i).choose i =
          (2 * deg m i + 1) *
            ((2 * deg m i).choose i * i ! * (i + 2 * m.natAbs)!) := by
              ring
      _ = (2 * deg m i + 1) * (2 * deg m i)! := by rw [hchoose]
      _ = (2 * deg m i + 1)! := (Nat.factorial_succ _).symm
  have hfactor :
      (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℂ) *
          ((2 * deg m i).choose i : ℂ) =
        ((2 * deg m i + 1)! : ℂ) := by
    exact_mod_cast hfactorNat
  have hsReal :
      harmScale m i ^ 2 =
        (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) := by
    unfold harmScale
    exact Real.sq_sqrt (by positivity)
  have hs :
      (harmScale m i : ℂ) ^ 2 =
        (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℂ) := by
    exact_mod_cast hsReal
  rw [hs, hfactor]
  apply div_self
  exact_mod_cast Nat.factorial_ne_zero (2 * deg m i + 1)

private theorem harm_inner_factor (m m' : ℤ) (i i' : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harm m i (θ : E3)) * harm m' i' (θ : E3) ∂sphereMeasure) =
      (harmScale m i : ℂ) * (harmScale m' i' : ℂ) *
        ∫ θ : Metric.sphere (0 : E3) 1,
          conj (harmFourier m i (θ : E3)) *
            harmFourier m' i' (θ : E3) ∂sphereMeasure := by
  calc
    (∫ θ : Metric.sphere (0 : E3) 1,
        conj (harm m i (θ : E3)) * harm m' i' (θ : E3) ∂sphereMeasure) =
        ∫ θ : Metric.sphere (0 : E3) 1,
          ((harmScale m i : ℂ) * (harmScale m' i' : ℂ)) *
            (conj (harmFourier m i (θ : E3)) *
              harmFourier m' i' (θ : E3)) ∂sphereMeasure := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [harm_eq_scale_mul_fourier, harm_eq_scale_mul_fourier]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by rw [integral_const_mul]

/-- The normalized mean of an integer exponential mode. -/
private noncomputable def integerModeMean (n : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      cexp (I * (n : ℂ) * (α : ℂ))

private theorem integerModeMean_eq (n : ℤ) :
    integerModeMean n = if n = 0 then 1 else 0 := by
  exact normalized_integral_exp_int n

private theorem frequency_mean_product (m m' : ℤ) (l s : ℕ) :
    integerModeMean (m + (s : ℤ) - (l : ℤ)) *
        integerModeMean ((l : ℤ) - m' - (s : ℤ)) =
      if m + (s : ℤ) = (l : ℤ) ∧ m' + (s : ℤ) = (l : ℤ) then
        1
      else 0 := by
  have ha :
      m + (s : ℤ) - (l : ℤ) = 0 ↔ m + (s : ℤ) = (l : ℤ) :=
    sub_eq_zero
  have hb :
      (l : ℤ) - m' - (s : ℤ) = 0 ↔ m' + (s : ℤ) = (l : ℤ) := by
    omega
  rw [integerModeMean_eq, integerModeMean_eq]
  simp only [ha, hb]
  by_cases h : m + (s : ℤ) = (l : ℤ) <;>
    by_cases h' : m' + (s : ℤ) = (l : ℤ) <;>
      simp [h, h']

/-- The selected binomial index is `i`, or its symmetric partner. -/
private theorem frequency_choose (m : ℤ) (i s : ℕ)
    (hs : m + (s : ℤ) = (deg m i : ℤ)) :
    (2 * deg m i).choose s = (2 * deg m i).choose i := by
  cases m with
  | ofNat n =>
      have hsi : s = i := by
        change (n : ℤ) + (s : ℤ) = ((i + n : ℕ) : ℤ) at hs
        omega
      subst s
      rfl
  | negSucc n =>
      have hsi : s = 2 * deg (Int.negSucc n) i - i := by
        change Int.negSucc n + (s : ℤ) =
          ((i + (n + 1) : ℕ) : ℤ) at hs
        change s = 2 * (i + (n + 1)) - i
        omega
      rw [hsi]
      apply Nat.choose_symm
      change i ≤ 2 * (i + (n + 1))
      omega

private theorem frequency_index_exists (m : ℤ) (i : ℕ) :
    ∃ s : ℕ, s < 2 * deg m i + 1 ∧
      m + (s : ℤ) = (deg m i : ℤ) := by
  cases m with
  | ofNat n =>
      refine ⟨i, ?_, ?_⟩
      · change i < 2 * (i + n) + 1
        omega
      · change (n : ℤ) + (i : ℤ) = ((i + n : ℕ) : ℤ)
        omega
  | negSucc n =>
      refine ⟨i + 2 * (n + 1), ?_, ?_⟩
      · change i + 2 * (n + 1) < 2 * (i + (n + 1)) + 1
        omega
      · change Int.negSucc n + ((i + 2 * (n + 1) : ℕ) : ℤ) =
          ((i + (n + 1) : ℕ) : ℤ)
        omega

private theorem harmonic_frequency_sum (m m' : ℤ) (i : ℕ) :
    (∑ s ∈ Finset.range (2 * deg m i + 1),
      if m + (s : ℤ) = (deg m i : ℤ) ∧
          m' + (s : ℤ) = (deg m i : ℤ) then
        ((2 * deg m i).choose s : ℂ)
      else 0) =
      if m = m' then ((2 * deg m i).choose i : ℂ) else 0 := by
  by_cases hm : m = m'
  · subst m'
    rw [if_pos (rfl : m = m)]
    obtain ⟨s, hs, hfreq⟩ := frequency_index_exists m i
    rw [Finset.sum_eq_single s]
    · rw [if_pos ⟨hfreq, hfreq⟩]
      exact_mod_cast frequency_choose m i s hfreq
    · intro b hb hbs
      apply if_neg
      rintro ⟨hbFreq, _⟩
      have hbs' : b = s := by omega
      exact hbs hbs'
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hs))
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro s hs
    apply if_neg
    rintro ⟨h₁, h₂⟩
    apply hm
    omega

/-- Both angular means together select exactly one binomial coefficient. -/
private theorem harmonic_frequency_mean_sum (m m' : ℤ) (i : ℕ) :
    (∑ s ∈ Finset.range (2 * deg m i + 1),
      ((2 * deg m i).choose s : ℂ) *
        integerModeMean (m + (s : ℤ) - (deg m i : ℤ)) *
        integerModeMean ((deg m i : ℤ) - m' - (s : ℤ))) =
      if m = m' then ((2 * deg m i).choose i : ℂ) else 0 := by
  calc
    (∑ s ∈ Finset.range (2 * deg m i + 1),
        ((2 * deg m i).choose s : ℂ) *
          integerModeMean (m + (s : ℤ) - (deg m i : ℤ)) *
          integerModeMean ((deg m i : ℤ) - m' - (s : ℤ))) =
        ∑ s ∈ Finset.range (2 * deg m i + 1),
          if m + (s : ℤ) = (deg m i : ℤ) ∧
              m' + (s : ℤ) = (deg m i : ℤ) then
            ((2 * deg m i).choose s : ℂ)
          else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [mul_assoc, frequency_mean_product]
      by_cases h :
          m + (s : ℤ) = (deg m i : ℤ) ∧
            m' + (s : ℤ) = (deg m i : ℤ) <;>
        simp [h]
    _ = _ := harmonic_frequency_sum m m' i

/-- Normalized integration over one angular period. -/
private noncomputable def angularMean (f : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ α in (0 : ℝ)..(2 * Real.pi), f α

private theorem angularMean_const_mul (c : ℂ) (f : ℝ → ℂ) :
    angularMean (fun α => c * f α) = c * angularMean f := by
  unfold angularMean
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem angularMean_mul_const (f : ℝ → ℂ) (c : ℂ) :
    angularMean (fun α => f α * c) = angularMean f * c := by
  have hcomm : (fun α => f α * c) = (fun α => c * f α) := by
    funext α
    exact mul_comm _ _
  calc
    angularMean (fun α => f α * c) =
        angularMean (fun α => c * f α) := congrArg angularMean hcomm
    _ = c * angularMean f := angularMean_const_mul c f
    _ = angularMean f * c := mul_comm _ _

private theorem angularMean_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ k ∈ s, Continuous (f k)) :
    angularMean (fun α => ∑ k ∈ s, f k α) =
      ∑ k ∈ s, angularMean (f k) := by
  have hsum :
      (∫ α in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ s, f k α) =
        ∑ k ∈ s, (∫ α in (0 : ℝ)..(2 * Real.pi), f k α) := by
    apply intervalIntegral.integral_finsetSum
    intro k hk
    exact (hf k hk).intervalIntegrable _ _
  unfold angularMean
  rw [hsum, Finset.mul_sum]

/-- The binomial expansion of the cosine kernel as a finite Fourier series. -/
private theorem cosine_kernel_fourier (l : ℕ) (α : ℝ) :
    (2 + 2 * (Real.cos α : ℂ)) ^ l =
      ∑ s ∈ Finset.range (2 * l + 1),
        ((2 * l).choose s : ℂ) *
          cexp (I * ((s : ℂ) - (l : ℂ)) * (α : ℂ)) := by
  rw [cosine_kernel_pow_factorization,
    add_comm (1 : ℂ) (cexp (I * (α : ℂ))), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [one_pow, mul_one]
  rw [← Complex.exp_nat_mul]
  calc
    cexp (-(I * (l : ℂ) * (α : ℂ))) *
        (cexp ((s : ℂ) * (I * (α : ℂ))) * ((2 * l).choose s : ℂ)) =
      ((2 * l).choose s : ℂ) *
        (cexp (-(I * (l : ℂ) * (α : ℂ))) *
          cexp ((s : ℂ) * (I * (α : ℂ)))) := by
            ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2 <;> ring

/-- Including the two Fourier weights separates the two angular variables. -/
private theorem cosine_kernel_modes (m m' : ℤ) (l : ℕ) (α β : ℝ) :
    cexp (I * (m : ℂ) * (α : ℂ)) *
        cexp (-(I * (m' : ℂ) * (β : ℂ))) *
        (2 + 2 * (Real.cos (α - β) : ℂ)) ^ l =
      ∑ s ∈ Finset.range (2 * l + 1),
        ((2 * l).choose s : ℂ) *
          cexp (I * ((m + (s : ℤ) - (l : ℤ) : ℤ) : ℂ) * (α : ℂ)) *
          cexp (I * (((l : ℤ) - m' - (s : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
  rw [cosine_kernel_fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hexp :
      cexp (I * (m : ℂ) * (α : ℂ)) *
          cexp (-(I * (m' : ℂ) * (β : ℂ))) *
          cexp (I * ((s : ℂ) - (l : ℂ)) * ((α - β : ℝ) : ℂ)) =
        cexp (I * ((m + (s : ℤ) - (l : ℤ) : ℤ) : ℂ) * (α : ℂ)) *
          cexp (I * (((l : ℤ) - m' - (s : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    cexp (I * (m : ℂ) * (α : ℂ)) *
          cexp (-(I * (m' : ℂ) * (β : ℂ))) *
          (((2 * l).choose s : ℂ) *
            cexp (I * ((s : ℂ) - (l : ℂ)) * ((α - β : ℝ) : ℂ))) =
        ((2 * l).choose s : ℂ) *
          (cexp (I * (m : ℂ) * (α : ℂ)) *
            cexp (-(I * (m' : ℂ) * (β : ℂ))) *
            cexp (I * ((s : ℂ) - (l : ℂ)) * ((α - β : ℝ) : ℂ))) := by
              ring
    _ = _ := by
      rw [hexp]
      ring

/-- The angular kernel integral is the finite sum of products of mode means. -/
private theorem angularMean_kernel_modes (m m' : ℤ) (l : ℕ) :
    angularMean (fun α =>
      angularMean (fun β =>
        cexp (I * (m : ℂ) * (α : ℂ)) *
          cexp (-(I * (m' : ℂ) * (β : ℂ))) *
          (2 + 2 * (Real.cos (α - β) : ℂ)) ^ l)) =
      ∑ s ∈ Finset.range (2 * l + 1),
        ((2 * l).choose s : ℂ) *
          integerModeMean (m + (s : ℤ) - (l : ℤ)) *
          integerModeMean ((l : ℤ) - m' - (s : ℤ)) := by
  have hpoint (α : ℝ) :
      angularMean (fun β =>
        cexp (I * (m : ℂ) * (α : ℂ)) *
          cexp (-(I * (m' : ℂ) * (β : ℂ))) *
          (2 + 2 * (Real.cos (α - β) : ℂ)) ^ l) =
        ∑ s ∈ Finset.range (2 * l + 1),
          ((2 * l).choose s : ℂ) *
            cexp (I * ((m + (s : ℤ) - (l : ℤ) : ℤ) : ℂ) * (α : ℂ)) *
            integerModeMean ((l : ℤ) - m' - (s : ℤ)) := by
    simp_rw [cosine_kernel_modes]
    rw [angularMean_sum]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [angularMean_const_mul]
      rfl
    · intro s hs
      fun_prop
  simp_rw [hpoint]
  rw [angularMean_sum]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [angularMean_mul_const, angularMean_const_mul]
    rfl
  · intro s hs
    fun_prop

/-- The linear form of the null vector `ζ_α` depends continuously on the
angle and on the point. -/
private theorem cdot_waveVec_continuous {X : Type*} [TopologicalSpace X]
    (a : X → ℝ) (x : X → E3) (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun p => cdot (waveVec 1 1 (a p)) (x p)) := by
  have hw (j : Fin 3) :
      Continuous (fun α : ℝ => waveVec 1 1 α j) := by
    fin_cases j <;> simp [waveVec] <;> fun_prop
  have hxj (j : Fin 3) : Continuous (fun p => (x p j : ℂ)) := by
    fun_prop
  unfold cdot
  exact continuous_finset_sum _ fun j _ => ((hw j).comp ha).mul (hxj j)

/-- The angular mean of a jointly continuous family is continuous. -/
private theorem angularMean_continuous {X : Type*} [TopologicalSpace X]
    (F : X → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => angularMean (F x)) := by
  unfold angularMean
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF (0 : ℝ) (2 * Real.pi))

/-- Fubini for the sphere integral and one angular mean. -/
private theorem integral_sphere_angularMean
    (F : ℝ → Metric.sphere (0 : E3) 1 → ℂ)
    (hF : Continuous (Function.uncurry F)) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      angularMean (fun α => F α θ) ∂sphereMeasure) =
      angularMean (fun α => ∫ θ, F α θ ∂sphereMeasure) := by
  haveI : CompactSpace (Metric.sphere (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hcompact :
      IntegrableOn (Function.uncurry F)
        (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ˢ
          (Set.univ : Set (Metric.sphere (0 : E3) 1)))
        ((volume : Measure ℝ).prod sphereMeasure) :=
    hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)
  have hint :
      Integrable (Function.uncurry F)
        (((volume : Measure ℝ).restrict
          (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod sphereMeasure) := by
    have h := hcompact.mono_set
      (Set.prod_mono (Set.uIoc_subset_uIcc (a := (0 : ℝ))
        (b := 2 * Real.pi)) (Set.Subset.refl _))
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  unfold angularMean
  rw [integral_const_mul, intervalIntegral_integral_swap hint]

private theorem conj_angularMean (f : ℝ → ℂ) :
    conj (angularMean f) = angularMean (fun α => conj (f α)) := by
  unfold angularMean
  rw [intervalIntegral.intervalIntegral_conj]
  simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]

/-- The integrand of the double angular mean, before the sphere integral. -/
private noncomputable def pairIntegrand (m m' : ℤ) (l l' : ℕ)
    (α β : ℝ) (x : E3) : ℂ :=
  cexp (I * (m : ℂ) * (α : ℂ)) * cexp (-(I * (m' : ℂ) * (β : ℂ))) /
      ((l ! : ℂ) * (l' ! : ℂ)) *
    (conj (cdot (waveVec 1 1 α) x) ^ l * cdot (waveVec 1 1 β) x ^ l')

private theorem pairIntegrand_continuous {X : Type*} [TopologicalSpace X]
    (m m' : ℤ) (l l' : ℕ) (a b : X → ℝ) (x : X → E3)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun p => pairIntegrand m m' l l' (a p) (b p) (x p)) := by
  have hα := cdot_waveVec_continuous a x ha hx
  have hβ := cdot_waveVec_continuous b x hb hx
  have he : Continuous (fun p =>
      cexp (I * (m : ℂ) * (a p : ℂ)) *
        cexp (-(I * (m' : ℂ) * (b p : ℂ)))) := by
    fun_prop
  unfold pairIntegrand
  exact (he.div_const _).mul
    (((Complex.continuous_conj.comp hα).pow _).mul (hβ.pow _))

/-- The product of two Fourier coefficients is a double angular mean. -/
private theorem harmFourier_mul_eq (m m' : ℤ) (i i' : ℕ) (x : E3) :
    conj (harmFourier m i x) * harmFourier m' i' x =
      angularMean (fun α => angularMean (fun β =>
        pairIntegrand m m' (deg m i) (deg m' i') α β x)) := by
  have hleft : conj (harmFourier m i x) =
      angularMean (fun α =>
        conj (cdot (waveVec 1 1 α) x) ^ deg m i / ((deg m i)! : ℂ) *
          cexp (I * (m : ℂ) * (α : ℂ))) := by
    change conj (angularMean _) = _
    rw [conj_angularMean]
    congr 1
    funext α
    simp only [map_mul, map_div₀, map_pow, map_natCast, ← Complex.exp_conj,
      map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal, neg_mul,
      neg_neg]
  rw [hleft, ← angularMean_mul_const]
  congr 1
  funext α
  change _ * angularMean _ = _
  rw [← angularMean_const_mul]
  congr 1
  funext β
  unfold pairIntegrand
  ring

/-- The sphere integral of the integrand is the cosine kernel. -/
private theorem integral_sphere_pairIntegrand (m m' : ℤ) (l l' : ℕ) (α β : ℝ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      pairIntegrand m m' l l' α β (θ : E3) ∂sphereMeasure) =
      if l = l' then
        (1 / ((2 * l + 1)! : ℂ)) *
          (cexp (I * (m : ℂ) * (α : ℂ)) *
            cexp (-(I * (m' : ℂ) * (β : ℂ))) *
            (2 + 2 * (Real.cos (α - β) : ℂ)) ^ l)
      else 0 := by
  unfold pairIntegrand
  rw [integral_const_mul, integral_sphere_wave_mixed]
  by_cases hl : l = l'
  · subst l'
    rw [if_pos rfl, if_pos rfl]
    have hf : (l ! : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero l
    have hg : ((2 * l + 1)! : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * l + 1)
    field_simp
  · rw [if_neg hl, if_neg hl, mul_zero]

/-- Conjugation and Fubini move the sphere integral inside the two
angular means. -/
private theorem harmFourier_inner_swap (m m' : ℤ) (i i' : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harmFourier m i (θ : E3)) *
        harmFourier m' i' (θ : E3) ∂sphereMeasure) =
      angularMean (fun α => angularMean (fun β =>
        ∫ θ : Metric.sphere (0 : E3) 1,
          pairIntegrand m m' (deg m i) (deg m' i') α β (θ : E3)
            ∂sphereMeasure)) := by
  simp_rw [harmFourier_mul_eq]
  rw [integral_sphere_angularMean (fun α θ => angularMean (fun β =>
    pairIntegrand m m' (deg m i) (deg m' i') α β (θ : E3)))]
  · congr 1
    funext α
    exact integral_sphere_angularMean (fun β θ =>
      pairIntegrand m m' (deg m i) (deg m' i') α β (θ : E3))
      (pairIntegrand_continuous m m' (deg m i) (deg m' i')
        (fun _ : ℝ × Metric.sphere (0 : E3) 1 => α) (fun p => p.1)
        (fun p => (p.2 : E3)) continuous_const continuous_fst
        (continuous_subtype_val.comp continuous_snd))
  · exact angularMean_continuous
      (fun (p : ℝ × Metric.sphere (0 : E3) 1) (β : ℝ) =>
        pairIntegrand m m' (deg m i) (deg m' i') p.1 β (p.2 : E3))
      (pairIntegrand_continuous m m' (deg m i) (deg m' i')
        (fun q : (ℝ × Metric.sphere (0 : E3) 1) × ℝ => q.1.1)
        (fun q => q.2) (fun q => (q.1.2 : E3))
        (continuous_fst.comp continuous_fst) continuous_snd
        (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)))

/-- The analytic reduction: conjugation and Fubini move the
sphere integral inside the angular means; the mixed sphere moment then
gives the cosine kernel and cancels the two degree factorials. -/
private theorem harmFourier_inner_kernel (m m' : ℤ) (i i' : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harmFourier m i (θ : E3)) *
        harmFourier m' i' (θ : E3) ∂sphereMeasure) =
      if deg m i = deg m' i' then
        angularMean (fun α =>
          angularMean (fun β =>
            cexp (I * (m : ℂ) * (α : ℂ)) *
              cexp (-(I * (m' : ℂ) * (β : ℂ))) *
              (2 + 2 * (Real.cos (α - β) : ℂ)) ^ deg m i)) /
          ((2 * deg m i + 1)! : ℂ)
      else 0 := by
  rw [harmFourier_inner_swap]
  simp_rw [integral_sphere_pairIntegrand]
  by_cases hl : deg m i = deg m' i'
  · simp only [if_pos hl, angularMean_const_mul]
    ring
  · simp only [if_neg hl]
    simp [angularMean]

/-- The remaining analytic reduction: conjugation, Fubini, mixed sphere
moments, and expansion of the cosine kernel into separated integer modes.
The means on the right are evaluated independently above. -/
private theorem harmFourier_inner_modes (m m' : ℤ) (i i' : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harmFourier m i (θ : E3)) *
        harmFourier m' i' (θ : E3) ∂sphereMeasure) =
      if deg m i = deg m' i' then
        (∑ s ∈ Finset.range (2 * deg m i + 1),
          ((2 * deg m i).choose s : ℂ) *
            integerModeMean (m + (s : ℤ) - (deg m i : ℤ)) *
            integerModeMean ((deg m i : ℤ) - m' - (s : ℤ))) /
          ((2 * deg m i + 1)! : ℂ)
      else 0 := by
  rw [harmFourier_inner_kernel, angularMean_kernel_modes]

/-- Mixed sphere moments and integer Fourier orthogonality give a
binomial coefficient. -/
private theorem harmFourier_inner (m m' : ℤ) (i i' : ℕ) :
    (∫ θ : Metric.sphere (0 : E3) 1,
      conj (harmFourier m i (θ : E3)) *
        harmFourier m' i' (θ : E3) ∂sphereMeasure) =
      if m = m' ∧ deg m i = deg m' i' then
        ((2 * deg m i).choose i : ℂ) / ((2 * deg m i + 1)! : ℂ)
      else 0 := by
  rw [harmFourier_inner_modes, harmonic_frequency_mean_sum]
  by_cases hd : deg m i = deg m' i' <;>
    by_cases hm : m = m' <;>
      simp [hd, hm]

theorem harm_orthonormal (m m' : ℤ) (i i' : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, conj (harm m i (θ : E3)) * harm m' i' (θ : E3) ∂sphereMeasure =
      if m = m' ∧ i = i' then 1 else 0 := by
  rw [harm_inner_factor, harmFourier_inner]
  by_cases h : m = m' ∧ i = i'
  · rcases h with ⟨hm, hi⟩
    subst m'
    subst i'
    rw [if_pos (show m = m ∧ deg m i = deg m i from ⟨rfl, rfl⟩),
      if_pos (show m = m ∧ i = i from ⟨rfl, rfl⟩)]
    simpa only [pow_two, mul_div_assoc] using harmScale_normalization m i
  · have hd : ¬ (m = m' ∧ deg m i = deg m' i') := by
      rintro ⟨hm, hi⟩
      apply h
      refine ⟨hm, ?_⟩
      subst m'
      unfold deg at hi
      exact Nat.add_right_cancel hi
    rw [if_neg hd, if_neg h, mul_zero]

end MaxwellCapacity
