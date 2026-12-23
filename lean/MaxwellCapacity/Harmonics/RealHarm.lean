/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.GravityDefs
public import MaxwellCapacity.Harmonics.HarmGenerating
public import MaxwellCapacity.Harmonics.HarmOrth
public import MaxwellCapacity.Harmonics.HarmTotal

/-! Properties of the real solid harmonics `sharm j`. -/

@[expose] public section

open MeasureTheory Complex MvPolynomial
open scoped Nat

namespace MaxwellCapacity

/-! ### The index -/

private lemma natAbs_hOrd_le (j : ℕ) : (hOrd j).natAbs ≤ Nat.sqrt j := by
  have h1 := Nat.sqrt_le' j
  have h2 := Nat.lt_succ_sqrt' j
  unfold hOrd
  generalize Nat.sqrt j = l at *
  have h3 : j ≤ l ^ 2 + 2 * l := by
    rw [Nat.succ_eq_add_one] at h2
    nlinarith
  have e : ((l : ℤ)) ^ 2 = ((l ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [e]
  generalize l ^ 2 = s at *
  omega

theorem hNum_add_natAbs_hOrd (j : ℕ) : hNum j + (hOrd j).natAbs = Nat.sqrt j :=
  Nat.sub_add_cancel (natAbs_hOrd_le j)

private lemma cast_hIdx (m : ℤ) (i : ℕ) :
    ((hIdx m i : ℕ) : ℤ) = ((i + m.natAbs : ℕ) : ℤ) ^ 2 + ((i + m.natAbs : ℕ) : ℤ) + m := by
  unfold hIdx
  rw [Int.toNat_of_nonneg]
  · push_cast; ring
  · generalize (i + m.natAbs) ^ 2 = s
    omega

private lemma sqrt_hIdx (m : ℤ) (i : ℕ) : Nat.sqrt (hIdx m i) = i + m.natAbs := by
  symm
  rw [Nat.eq_sqrt']
  have h := cast_hIdx m i
  have hm : m.natAbs ≤ i + m.natAbs := Nat.le_add_left _ _
  generalize i + m.natAbs = l at *
  have e : ((l : ℤ)) ^ 2 = ((l ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  have e2 : (l + 1) ^ 2 = l ^ 2 + 2 * l + 1 := by ring
  rw [e] at h
  rw [e2]
  generalize l ^ 2 = s at *
  omega

theorem hIdx_hOrd_hNum (j : ℕ) : hIdx (hOrd j) (hNum j) = j := by
  have h := cast_hIdx (hOrd j) (hNum j)
  rw [hNum_add_natAbs_hOrd] at h
  have h2 : hOrd j = (j : ℤ) - (Nat.sqrt j : ℤ) ^ 2 - Nat.sqrt j := rfl
  have : ((hIdx (hOrd j) (hNum j) : ℕ) : ℤ) = (j : ℤ) := by rw [h]; linarith
  exact_mod_cast this

theorem hOrd_hIdx (m : ℤ) (i : ℕ) : hOrd (hIdx m i) = m := by
  unfold hOrd
  rw [sqrt_hIdx, cast_hIdx]
  ring

theorem hNum_hIdx (m : ℤ) (i : ℕ) : hNum (hIdx m i) = i := by
  unfold hNum
  rw [hOrd_hIdx, sqrt_hIdx]
  omega

/-! ### One formula for the three cases -/

/-- The factor of `harm |m| i` in the real harmonic of order `m`. -/
private noncomputable def hc (m : ℤ) : ℂ :=
  if m = 0 then 1
  else if 0 < m then ((√2 : ℝ) : ℂ) * (-I) ^ m.natAbs
  else ((√2 : ℝ) : ℂ) * (-I) * (-I) ^ m.natAbs

private lemma sharm_eq (j : ℕ) (x : Space3) :
    sharm j x = (hc (hOrd j) * harm ((hOrd j).natAbs : ℤ) (hNum j) x).re := by
  unfold sharm hc
  split_ifs with h1 h2
  · simp [h1]
  · rw [mul_assoc, Complex.re_ofReal_mul]
  · rw [mul_assoc, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    simp

private lemma continuous_harm3 (m : ℤ) (i : ℕ) : Continuous (fun x : Space3 => harm m i x) :=
  harm_continuous m i

theorem continuous_sharm (j : ℕ) : Continuous (sharm j) := by
  have h : sharm j = fun x => (hc (hOrd j) * harm ((hOrd j).natAbs : ℤ) (hNum j) x).re :=
    funext (sharm_eq j)
  rw [h]
  exact Complex.continuous_re.comp (continuous_const.mul (continuous_harm3 _ _))

theorem sharm_smul (j : ℕ) (r : ℝ) (x : Space3) : sharm j (r • x) = r ^ Nat.sqrt j * sharm j x := by
  have hd : deg ((hOrd j).natAbs : ℤ) (hNum j) = Nat.sqrt j := by
    unfold deg
    rw [Int.natAbs_natCast]
    exact hNum_add_natAbs_hOrd j
  rw [sharm_eq, sharm_eq, harm_smul, hd, ← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-! ### Conjugation -/

private lemma cdot_waveVec (α : ℝ) (x : E3) : cdot (waveVec 1 1 α) x =
    I * ((Real.cos α : ℝ) : ℂ) * (x 0 : ℂ) + I * ((Real.sin α : ℝ) : ℂ) * (x 1 : ℂ) + (x 2 : ℂ) := by
  simp only [cdot, waveVec, Fin.sum_univ_three]
  simp

private lemma conj_cdot_waveVec (α : ℝ) (x : E3) :
    (starRingEnd ℂ) (cdot (waveVec 1 1 α) x) = cdot (waveVec 1 1 (α + Real.pi)) x := by
  rw [cdot_waveVec, cdot_waveVec, Real.cos_add_pi, Real.sin_add_pi]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma cexp_int_pi (m : ℤ) : cexp (m * (Real.pi * I)) = (-1) ^ m.natAbs := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
    norm_num

/-- The integrand of `harm m i x`. -/
private noncomputable def hG (m : ℤ) (l : ℕ) (x : E3) (α : ℝ) : ℂ :=
  cdot (waveVec 1 1 α) x ^ l / (l ! : ℂ) * cexp (-(I * m * α))

private lemma conj_hG (m : ℤ) (l : ℕ) (x : E3) (α : ℝ) :
    (starRingEnd ℂ) (hG m l x α) = (-1) ^ m.natAbs * hG (-m) l x (α + Real.pi) := by
  unfold hG
  rw [map_mul, map_div₀, map_pow, conj_cdot_waveVec, ← Complex.exp_conj]
  have e1 : (starRingEnd ℂ) (-(I * m * α)) = I * m * α := by simp
  have e2 : cexp (-(I * ((-m : ℤ) : ℂ) * ((α + Real.pi : ℝ) : ℂ))) = cexp (I * m * α) * (-1) ^ m.natAbs := by
    rw [← cexp_int_pi, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : ((-1 : ℂ)) ^ m.natAbs * (-1) ^ m.natAbs = 1 := by
    rw [← mul_pow]; norm_num
  rw [e1, e2, map_natCast]
  linear_combination (-(cdot (waveVec 1 1 (α + Real.pi)) x ^ l / (l ! : ℂ) * cexp (I * m * α))) * e3

private lemma periodic_hG (m : ℤ) (l : ℕ) (x : E3) : Function.Periodic (hG m l x) (2 * Real.pi) := by
  intro α
  unfold hG
  have e1 : waveVec 1 1 (α + 2 * Real.pi) = waveVec 1 1 α := by
    simp only [waveVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have e2 : cexp (-(I * m * ((α + 2 * Real.pi : ℝ) : ℂ))) = cexp (-(I * m * α)) := by
    have : -(I * m * ((α + 2 * Real.pi : ℝ) : ℂ)) = -(I * m * α) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e1, e2]

private lemma conj_harm (m : ℤ) (i : ℕ) (x : E3) :
    (starRingEnd ℂ) (harm m i x) = (-1) ^ m.natAbs * harm (-m) i x := by
  have hd : deg (-m) i = deg m i := by simp [deg]
  have hint : (starRingEnd ℂ) (∫ α in (0 : ℝ)..(2 * Real.pi), hG m (deg m i) x α) =
      (-1) ^ m.natAbs * ∫ α in (0 : ℝ)..(2 * Real.pi), hG (-m) (deg m i) x α := by
    rw [← intervalIntegral.intervalIntegral_conj]
    simp_rw [conj_hG]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right (fun α => hG (-m) (deg m i) x α)]
    have h := (periodic_hG (-m) (deg m i) x).intervalIntegral_add_eq (0 + Real.pi) 0
    rw [zero_add (2 * Real.pi)] at h
    rw [← h]
    congr 1
    ring
  have h1 : harm m i x = (√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi), hG m (deg m i) x α) := rfl
  have h2 : harm (-m) i x = (√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi), hG (-m) (deg m i) x α) := by
    unfold harm hG
    rw [hd, Int.natAbs_neg]
  rw [h1, h2, map_mul, map_mul, hint, Complex.conj_ofReal]
  have e : (starRingEnd ℂ) (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    have e1 : 1 / (2 * (Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, Complex.conj_ofReal]
  rw [e]
  ring

/-! ### Orthonormality -/

private instance : IsFiniteMeasure sphereMeasure :=
  ⟨by rw [sphereMeasure_univ]; exact ENNReal.one_lt_top⟩

private lemma continuous_harmS (m : ℤ) (i : ℕ) :
    Continuous (fun θ : Metric.sphere (0 : E3) 1 => harm m i (θ : E3)) :=
  (harm_continuous m i).comp continuous_subtype_val

private lemma integrable_sphere {f : Metric.sphere (0 : E3) 1 → ℂ} (hf : Continuous f) :
    Integrable f sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_harm_mul_harm (μ ν i i' : ℕ) :
    ∫ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * harm (ν : ℤ) i' (θ : E3) ∂sphereMeasure =
      if μ = 0 ∧ ν = 0 ∧ i = i' then 1 else 0 := by
  have h : ∀ θ : Metric.sphere (0 : E3) 1, harm (μ : ℤ) i (θ : E3) * harm (ν : ℤ) i' (θ : E3) =
      (-1) ^ μ * ((starRingEnd ℂ) (harm (-(μ : ℤ)) i (θ : E3)) * harm (ν : ℤ) i' (θ : E3)) := by
    intro θ
    have h1 := conj_harm (-(μ : ℤ)) i (θ : E3)
    rw [Int.natAbs_neg, Int.natAbs_natCast, neg_neg] at h1
    have e3 : ((-1 : ℂ)) ^ μ * (-1) ^ μ = 1 := by
      rw [← mul_pow]; norm_num
    rw [h1]
    linear_combination (-(harm (μ : ℤ) i (θ : E3) * harm (ν : ℤ) i' (θ : E3))) * e3
  simp_rw [h]
  rw [integral_const_mul, harm_orthonormal]
  by_cases h0 : μ = 0 ∧ ν = 0 ∧ i = i'
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    simp
  · have : ¬ (-(μ : ℤ) = (ν : ℤ) ∧ i = i') := by
      rintro ⟨h1, h2⟩
      exact h0 ⟨by omega, by omega, h2⟩
    simp only [h0, this, if_false, mul_zero]

private lemma conj_negI_pow (n : ℕ) : (starRingEnd ℂ) ((-I) ^ n) * (-I) ^ n = 1 := by
  rw [map_pow, ← mul_pow]
  simp

private lemma sqrt2_sq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma hc_pos (n : ℕ) (hn : 0 < n) : hc (n : ℤ) = ((√2 : ℝ) : ℂ) * (-I) ^ n := by
  unfold hc
  have h1 : ¬ ((n : ℤ) = 0) := by omega
  have h2 : 0 < (n : ℤ) := by omega
  simp only [h1, h2, if_true, if_false, Int.natAbs_natCast]

private lemma hc_neg (n : ℕ) (hn : 0 < n) : hc (-(n : ℤ)) = ((√2 : ℝ) : ℂ) * (-I) * (-I) ^ n := by
  unfold hc
  have h1 : ¬ (-(n : ℤ) = 0) := by omega
  have h2 : ¬ (0 < -(n : ℤ)) := by omega
  simp only [h1, h2, if_false, Int.natAbs_neg, Int.natAbs_natCast]

private lemma hc_zero : hc 0 = 1 := by simp [hc]

/-- The table of the products of the factors. -/
private lemma hc_table (m m' : ℤ) :
    (1 / 2 * ((starRingEnd ℂ) (hc m) * hc m' * (if m.natAbs = m'.natAbs then 1 else 0) +
      hc m * hc m' * (if m.natAbs = 0 ∧ m'.natAbs = 0 then 1 else 0))).re = if m = m' then 1 else 0 := by
  by_cases hab : m.natAbs = m'.natAbs
  · rcases Nat.eq_zero_or_pos m.natAbs with h0 | hpos
    · have hm : m = 0 := by omega
      have hm' : m' = 0 := by omega
      subst hm hm'
      simp [hc_zero]
      norm_num
    · have hn0 : ¬ (m.natAbs = 0 ∧ m'.natAbs = 0) := by omega
      have hu := conj_negI_pow m.natAbs
      have hs := sqrt2_sq
      have e1 : (if m.natAbs = m'.natAbs then (1 : ℂ) else 0) = 1 := by simp only [hab, if_true]
      have e2 : (if m.natAbs = 0 ∧ m'.natAbs = 0 then (1 : ℂ) else 0) = 0 := by simp only [hn0, if_false]
      rw [e1, e2, mul_one, mul_zero, add_zero]
      clear e1 e2
      generalize hn : m.natAbs = n at *
      have c1 : m = n ∨ m = -(n : ℤ) := by omega
      have c2 : m' = n ∨ m' = -(n : ℤ) := by omega
      rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
      · rw [hc_pos n hpos, map_mul, Complex.conj_ofReal]
        have : 1 / 2 * (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) ((-I) ^ n) * (((√2 : ℝ) : ℂ) * (-I) ^ n)) = 1 := by
          linear_combination (1 / 2 * (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ))) * hu + 1 / 2 * hs
        rw [this]; simp
      · rw [hc_pos n hpos, hc_neg n hpos, map_mul, Complex.conj_ofReal]
        have : 1 / 2 * (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) ((-I) ^ n) * (((√2 : ℝ) : ℂ) * (-I) * (-I) ^ n)) = -I := by
          linear_combination (-I / 2 * (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ))) * hu - I / 2 * hs
        have hne : ¬ ((n : ℤ) = -(n : ℤ)) := by omega
        rw [this]; simp [hne]
      · rw [hc_pos n hpos, hc_neg n hpos, map_mul, map_mul, Complex.conj_ofReal]
        have : 1 / 2 * (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) (-I) * (starRingEnd ℂ) ((-I) ^ n) * (((√2 : ℝ) : ℂ) * (-I) ^ n)) = I := by
          have : (starRingEnd ℂ) (-I) = I := by simp
          rw [this]
          linear_combination (I / 2 * (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ))) * hu + I / 2 * hs
        have hne : ¬ (-(n : ℤ) = (n : ℤ)) := by omega
        rw [this]; simp [hne]
      · rw [hc_neg n hpos, map_mul, map_mul, Complex.conj_ofReal]
        have : 1 / 2 * (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) (-I) * (starRingEnd ℂ) ((-I) ^ n) * (((√2 : ℝ) : ℂ) * (-I) * (-I) ^ n)) = 1 := by
          have : (starRingEnd ℂ) (-I) = I := by simp
          rw [this]
          linear_combination (-(I * I) / 2 * (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ))) * hu - (I * I) / 2 * hs - Complex.I_mul_I
        rw [this]; simp
  · have hne : m ≠ m' := fun h => hab (by rw [h])
    have hn0 : ¬ (m.natAbs = 0 ∧ m'.natAbs = 0) := by omega
    simp only [hab, hn0, hne, if_false, mul_zero, add_zero, Complex.zero_re]

private lemma re_mul_re (a b : ℂ) : a.re * b.re = (1 / 2 * ((starRingEnd ℂ) a * b + a * b)).re := by
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]
  simp
  ring

theorem sharm_orthonormal (i j : ℕ) :
    ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * sharm j (θ : Space3) ∂sphereMeasure = if i = j then 1 else 0 := by
  have hij : i = j ↔ hOrd i = hOrd j ∧ hNum i = hNum j := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← hIdx_hOrd_hNum i, ← hIdx_hOrd_hNum j, h1, h2]
  generalize hm : hOrd i = m at *
  generalize hm' : hOrd j = m' at *
  generalize hk : hNum i = k at *
  generalize hk' : hNum j = k' at *
  have h : ∀ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) * sharm j (θ : Space3) =
      Complex.reCLM (1 / 2 * ((starRingEnd ℂ) (hc m) * hc m' *
        ((starRingEnd ℂ) (harm (m.natAbs : ℤ) k (θ : E3)) * harm (m'.natAbs : ℤ) k' (θ : E3)) +
        hc m * hc m' * (harm (m.natAbs : ℤ) k (θ : E3) * harm (m'.natAbs : ℤ) k' (θ : E3)))) := by
    intro θ
    rw [sharm_eq, sharm_eq, hm, hm', hk, hk', re_mul_re, Complex.reCLM_apply, map_mul]
    congr 1
    ring
  simp_rw [h]
  have c1 : Continuous fun θ : Metric.sphere (0 : E3) 1 =>
      (starRingEnd ℂ) (harm (m.natAbs : ℤ) k (θ : E3)) * harm (m'.natAbs : ℤ) k' (θ : E3) :=
    (Complex.continuous_conj.comp (continuous_harmS _ _)).mul (continuous_harmS _ _)
  have c2 : Continuous fun θ : Metric.sphere (0 : E3) 1 =>
      harm (m.natAbs : ℤ) k (θ : E3) * harm (m'.natAbs : ℤ) k' (θ : E3) :=
    (continuous_harmS _ _).mul (continuous_harmS _ _)
  have c3 : Continuous fun θ : Metric.sphere (0 : E3) 1 => 1 / 2 * ((starRingEnd ℂ) (hc m) * hc m' *
        ((starRingEnd ℂ) (harm (m.natAbs : ℤ) k (θ : E3)) * harm (m'.natAbs : ℤ) k' (θ : E3)) +
        hc m * hc m' * (harm (m.natAbs : ℤ) k (θ : E3) * harm (m'.natAbs : ℤ) k' (θ : E3))) :=
    continuous_const.mul ((continuous_const.mul c1).add (continuous_const.mul c2))
  rw [ContinuousLinearMap.integral_comp_comm _ (integrable_sphere c3)]
  rw [integral_const_mul, integral_add ((integrable_sphere c1).const_mul _) ((integrable_sphere c2).const_mul _),
    integral_const_mul, integral_const_mul, harm_orthonormal, integral_harm_mul_harm, Complex.reCLM_apply]
  have ht := hc_table m m'
  by_cases hkk : k = k'
  · have e : (i = j) ↔ m = m' := by rw [hij]; simp [hkk]
    simp only [e, hkk, and_true, Nat.cast_inj]
    exact ht
  · have e : ¬ (i = j) := by rw [hij]; exact fun h => hkk h.2
    simp [e, hkk]

/-! ### Totality -/

theorem sharm_total (f : Lp ℝ 2 sphereMeasure)
    (hf : ∀ j, ∫ θ : Metric.sphere (0 : Space3) 1, sharm j (θ : Space3) * f θ ∂sphereMeasure = 0) : f = 0 := by
  have hfC : MemLp (fun θ => ((f θ : ℝ) : ℂ)) 2 sphereMeasure := (Lp.memLp f).ofReal
  have hf1 : Integrable (fun θ => ((f θ : ℝ) : ℂ)) sphereMeasure := hfC.integrable (by norm_num)
  have hint : ∀ (m : ℤ) (i : ℕ), Integrable
      (fun θ : Metric.sphere (0 : E3) 1 => harm m i (θ : E3) * ((f θ : ℝ) : ℂ)) sphereMeasure := by
    intro m i
    obtain ⟨c, hc⟩ := (isCompact_range (continuous_harmS m i)).isBounded.exists_norm_le
    exact hf1.bdd_mul (c := c) (continuous_harmS m i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => hc _ ⟨θ, rfl⟩)
  -- the real harmonics give the real parts
  have hre : ∀ (m : ℤ) (i : ℕ), (hc m * ∫ θ : Metric.sphere (0 : E3) 1,
      harm (m.natAbs : ℤ) i (θ : E3) * ((f θ : ℝ) : ℂ) ∂sphereMeasure).re = 0 := by
    intro m i
    have h := hf (hIdx m i)
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ ((hint _ _).const_mul _), ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [Complex.reCLM_apply]
    rw [sharm_eq, hOrd_hIdx, hNum_hIdx, ← mul_assoc, Complex.re_mul_ofReal]
  have hconj : ∀ (m : ℤ) (i : ℕ), ∫ θ : Metric.sphere (0 : E3) 1,
      (starRingEnd ℂ) (harm m i (θ : E3)) * ((f θ : ℝ) : ℂ) ∂sphereMeasure =
      (starRingEnd ℂ) (∫ θ : Metric.sphere (0 : E3) 1, harm m i (θ : E3) * ((f θ : ℝ) : ℂ) ∂sphereMeasure) := by
    intro m i
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_ofReal]
  have hzero : ∀ (n : ℕ) (i : ℕ), ∫ θ : Metric.sphere (0 : E3) 1,
      harm (n : ℤ) i (θ : E3) * ((f θ : ℝ) : ℂ) ∂sphereMeasure = 0 := by
    intro n i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := hre 0 i
      have h2 := hconj 0 i
      have h3 : ∀ x : E3, (starRingEnd ℂ) (harm 0 i x) = harm 0 i x := by
        intro x
        rw [conj_harm]; simp
      simp only [h3] at h2
      rw [hc_zero, one_mul] at h1
      have h4 := Complex.conj_eq_iff_im.mp h2.symm
      exact Complex.ext h1 h4
    · have h1 := hre (n : ℤ) i
      have h2 := hre (-(n : ℤ)) i
      rw [hc_pos n hn, Int.natAbs_natCast] at h1
      rw [hc_neg n hn, Int.natAbs_neg, Int.natAbs_natCast] at h2
      generalize (∫ θ : Metric.sphere (0 : E3) 1,
        harm (n : ℤ) i (θ : E3) * ((f θ : ℝ) : ℂ) ∂sphereMeasure) = z at *
      have h3 : ((√2 : ℝ) : ℂ) * (-I) * (-I) ^ n * z = -I * (((√2 : ℝ) : ℂ) * (-I) ^ n * z) := by ring
      rw [h3] at h2
      have h4 : ((√2 : ℝ) : ℂ) * (-I) ^ n * z = 0 := by
        apply Complex.ext h1
        simpa using h2
      have h5 : ((√2 : ℝ) : ℂ) * (-I) ^ n ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        · exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
      exact (mul_eq_zero.mp h4).resolve_left h5
  have hall : ∀ (m : ℤ) (i : ℕ), ∫ θ : Metric.sphere (0 : E3) 1,
      (starRingEnd ℂ) (harm m i (θ : E3)) * ((f θ : ℝ) : ℂ) ∂sphereMeasure = 0 := by
    intro m i
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [hconj, hzero, map_zero]
    · simp_rw [conj_harm, neg_neg, mul_assoc]
      rw [integral_const_mul, hzero, mul_zero]
  have hg := harm_total (hfC.toLp _) (by
    intro m i
    rw [← hall m i]
    refine integral_congr_ae ?_
    filter_upwards [hfC.coeFn_toLp] with θ hθ
    rw [hθ])
  rw [Lp.eq_zero_iff_ae_eq_zero] at hg ⊢
  filter_upwards [hg, hfC.coeFn_toLp] with θ h1 h2
  rw [h2] at h1
  simpa using h1

/-! ### The sum of squares -/

/-- The addition theorem on the diagonal. -/
theorem sum_sq_sharm (l : ℕ) (x : Space3) :
    ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), sharm j x ^ 2 = (2 * l + 1) * ‖x‖ ^ (2 * l) := by
  have hsum : ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), sharm j x ^ 2 =
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, (hc m * harm (m.natAbs : ℤ) (l - m.natAbs) x).re ^ 2 := by
    refine Finset.sum_nbij' hOrd (fun m => hIdx m (l - m.natAbs)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hs : l = Nat.sqrt j := Nat.eq_sqrt'.mpr (Finset.mem_Ico.mp hj)
      have := natAbs_hOrd_le j
      rw [Finset.mem_Icc]
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hs := sqrt_hIdx m (l - m.natAbs)
      have : l - m.natAbs + m.natAbs = l := by omega
      rw [this] at hs
      exact Finset.mem_Ico.mpr (Nat.eq_sqrt'.mp hs.symm)
    · intro j hj
      have hs : l = Nat.sqrt j := Nat.eq_sqrt'.mpr (Finset.mem_Ico.mp hj)
      have : l - (hOrd j).natAbs = hNum j := by rw [hs]; rfl
      simp only [this]
      exact hIdx_hOrd_hNum j
    · intro m _
      exact hOrd_hIdx m _
    · intro j hj
      have hs : l = Nat.sqrt j := Nat.eq_sqrt'.mpr (Finset.mem_Ico.mp hj)
      have : l - (hOrd j).natAbs = hNum j := by rw [hs]; rfl
      rw [this, sharm_eq]
  have hrefl : ∀ g : ℤ → ℝ, ∑ m ∈ Finset.Icc (-(l : ℤ)) l, g (-m) = ∑ m ∈ Finset.Icc (-(l : ℤ)) l, g m := by
    intro g
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at *; omega
    · intro m hm; rw [Finset.mem_Icc] at *; omega
    · intro m _; simp
    · intro m _; simp
    · intro m _; rfl
  have hnorm : ∀ (m : ℤ) (i : ℕ), ‖harm (-m) i x‖ = ‖harm m i x‖ := by
    intro m i
    have h := congrArg norm (conj_harm m i x)
    rw [RCLike.norm_conj, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
    exact h.symm
  have hpair : ∀ (m : ℤ) (i : ℕ), (hc m * harm (m.natAbs : ℤ) i x).re ^ 2 + (hc (-m) * harm ((-m).natAbs : ℤ) i x).re ^ 2 =
      ‖harm m i x‖ ^ 2 + ‖harm (-m) i x‖ ^ 2 := by
    have hpos : ∀ (n : ℕ) (i : ℕ), (hc n * harm (n : ℤ) i x).re ^ 2 + (hc (-(n : ℤ)) * harm (n : ℤ) i x).re ^ 2 =
        2 * ‖harm (n : ℤ) i x‖ ^ 2 := by
      intro n i
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h3 : (starRingEnd ℂ) (harm 0 i x) = harm 0 i x := by
          rw [conj_harm]; simp
        have h4 := Complex.conj_eq_iff_im.mp h3
        have h5 := Complex.sq_norm (harm 0 i x)
        rw [Complex.normSq_apply, h4] at h5
        simp only [Nat.cast_zero, neg_zero, hc_zero, one_mul]
        rw [h5]; ring
      · rw [hc_pos n hn, hc_neg n hn]
        have h3 : ((√2 : ℝ) : ℂ) * (-I) * (-I) ^ n * harm (n : ℤ) i x =
          ((√2 : ℝ) : ℂ) * (-I * ((-I) ^ n * harm (n : ℤ) i x)) := by ring
        rw [h3, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have h4 : ‖harm (n : ℤ) i x‖ = ‖(-I) ^ n * harm (n : ℤ) i x‖ := by simp
        rw [h4, Complex.sq_norm, Complex.normSq_apply]
        generalize (-I) ^ n * harm (n : ℤ) i x = z
        have h5 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h6 : (-I * z).re = z.im := by simp
        rw [h6, mul_pow, mul_pow, h5]
        ring
    intro m i
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [Int.natAbs_neg, Int.natAbs_natCast, hpos, hnorm]; ring
    · rw [neg_neg, Int.natAbs_neg, Int.natAbs_natCast, add_comm, hpos, hnorm]; ring
  rw [hsum, ← sum_norm_sq_harm l x]
  have h1 := hrefl fun m => (hc m * harm (m.natAbs : ℤ) (l - m.natAbs) x).re ^ 2
  have h2 := hrefl fun m => ‖harm m (l - m.natAbs) x‖ ^ 2
  have h3 : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ((hc m * harm (m.natAbs : ℤ) (l - m.natAbs) x).re ^ 2 +
      (hc (-m) * harm ((-m).natAbs : ℤ) (l - (-m).natAbs) x).re ^ 2) =
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, (‖harm m (l - m.natAbs) x‖ ^ 2 + ‖harm (-m) (l - (-m).natAbs) x‖ ^ 2) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : l - (-m).natAbs = l - m.natAbs := by rw [Int.natAbs_neg]
    rw [e]
    exact hpair m _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  linarith

/-! ### The polynomials -/

/-- The mean of an exponential over the circle is its mean over `K` equidistant points. -/
private lemma mean_exp (K : ℕ) (p : ℤ) (hp : p.natAbs < K) :
    1 / (2 * (Real.pi : ℂ)) * ∫ α in (0 : ℝ)..(2 * Real.pi), cexp (I * p * α) =
      1 / (K : ℂ) * ∑ k ∈ Finset.range K, cexp (I * p * ((2 * Real.pi * k / K : ℝ) : ℂ)) := by
  have hK : (K : ℂ) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact_mod_cast this
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases h0 : p = 0
  · subst h0
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  · have hpc : (I * p : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h0)
    have hl : ∫ α in (0 : ℝ)..(2 * Real.pi), cexp (I * p * α) = 0 := by
      rw [integral_exp_mul_complex hpc]
      have e : I * p * ((2 * Real.pi : ℝ) : ℂ) = (p : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      rw [e, Complex.exp_int_mul_two_pi_mul_I]
      simp
    have hr : ∑ k ∈ Finset.range K, cexp (I * p * ((2 * Real.pi * k / K : ℝ) : ℂ)) = 0 := by
      have e : ∀ k : ℕ, cexp (I * p * ((2 * Real.pi * k / K : ℝ) : ℂ)) = cexp ((p : ℂ) / K * (2 * Real.pi * I)) ^ k := by
        intro k
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      simp_rw [e]
      have h1 : cexp ((p : ℂ) / K * (2 * Real.pi * I)) ≠ 1 := by
        intro h
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
        have h2 : (p : ℂ) / K = n := mul_right_cancel₀ Complex.two_pi_I_ne_zero hn
        rw [div_eq_iff hK] at h2
        have h3 : p = n * K := by exact_mod_cast h2
        have h4 : p.natAbs = n.natAbs * K := by rw [h3, Int.natAbs_mul, Int.natAbs_natCast]
        have h5 : n.natAbs ≠ 0 := by
          intro h6
          rw [h6, zero_mul] at h4
          omega
        have h7 : 1 * K ≤ n.natAbs * K := Nat.mul_le_mul_right K (Nat.one_le_iff_ne_zero.mpr h5)
        omega
      rw [geom_sum_eq h1, ← Complex.exp_nat_mul]
      have e2 : (K : ℂ) * ((p : ℂ) / K * (2 * Real.pi * I)) = (p : ℂ) * (2 * Real.pi * I) := by
        field_simp
      rw [e2, Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [hl, hr, mul_zero, mul_zero]

/-- The integrand of `harm m i x` is a trigonometric polynomial. -/
private lemma exists_trig (m : ℤ) (l : ℕ) (x : E3) : ∃ a : ℕ → ℂ, ∀ α : ℝ,
    hG m l x α = ∑ n ∈ Finset.range (2 * l + 1), a n * cexp (I * (((n : ℤ) - l - m : ℤ) : ℂ) * α) := by
  set P : Polynomial ℂ := (Polynomial.C (x 2 : ℂ) * Polynomial.X +
    Polynomial.C ((I * x 0 + x 1) / 2) * Polynomial.X ^ 2 + Polynomial.C ((I * x 0 - x 1) / 2)) ^ l with hP
  have hdeg : P.natDegree < 2 * l + 1 := by
    have : P.natDegree ≤ l * 2 := by
      rw [hP]
      refine Polynomial.natDegree_pow_le_of_le l ?_
      compute_degree
    omega
  refine ⟨fun n => P.coeff n / (l ! : ℂ), fun α => ?_⟩
  have hw : cexp (I * α) ≠ 0 := Complex.exp_ne_zero _
  have hw' : cexp (-(I * α)) * cexp (I * α) = 1 := by
    rw [← Complex.exp_add]; simp
  have h1 : cdot (waveVec 1 1 α) x = cexp (-(I * α)) * (x 2 * cexp (I * α) +
      (I * x 0 + x 1) / 2 * cexp (I * α) ^ 2 + (I * x 0 - x 1) / 2) := by
    have hc : ((Real.cos α : ℝ) : ℂ) = (cexp (I * α) + cexp (-(I * α))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 2 <;> ring_nf
    have hs : ((Real.sin α : ℝ) : ℂ) = (cexp (-(I * α)) - cexp (I * α)) * I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      congr 3 <;> ring_nf
    rw [cdot_waveVec, hc, hs]
    generalize cexp (-(I * α)) = u at *
    generalize cexp (I * α) = w at *
    linear_combination (-(x 2 : ℂ) - (I * x 0 + x 1) / 2 * w) * hw' +
      ((u - w) / 2 * x 1) * Complex.I_mul_I
  have h2 : cdot (waveVec 1 1 α) x ^ l = cexp (-(I * α)) ^ l * P.eval (cexp (I * α)) := by
    rw [h1, mul_pow, hP]
    simp
  unfold hG
  rw [h2, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h3 : cexp (I * (((n : ℤ) - l - m : ℤ) : ℂ) * α) =
      cexp (-(I * α)) ^ l * cexp (I * α) ^ n * cexp (-(I * m * α)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3]
  ring

private lemma mean_hG (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) (x : E3) :
    1 / (2 * (Real.pi : ℂ)) * ∫ α in (0 : ℝ)..(2 * Real.pi), hG m l x α =
      1 / ((2 * l + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range (2 * l + 1), hG m l x (2 * Real.pi * k / (2 * l + 1 : ℕ)) := by
  obtain ⟨a, ha⟩ := exists_trig m l x
  simp_rw [ha]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum]
    have h := mean_exp (2 * l + 1) ((n : ℤ) - l - m) (by omega)
    linear_combination (a n) * h
  · intro n _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The linear form of a complex vector. -/
private noncomputable def linForm (z : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ := ∑ i, C (z i) * X i

private lemma eval_linForm (z : Fin 3 → ℂ) (x : E3) : eval (fun i => (x i : ℂ)) (linForm z) = cdot z x := by
  simp [linForm, cdot]

private lemma pderiv_linForm (z : Fin 3 → ℂ) (i : Fin 3) : pderiv i (linForm z) = C (z i) := by
  unfold linForm
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj
    rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma totalDegree_linForm_pow (z : Fin 3 → ℂ) (l : ℕ) : (linForm z ^ l).totalDegree ≤ l := by
  have h1 : (linForm z).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  calc (linForm z ^ l).totalDegree ≤ l * (linForm z).totalDegree := totalDegree_pow _ _
    _ ≤ l * 1 := Nat.mul_le_mul_left l h1
    _ = l := mul_one l

private lemma laplace_linForm_pow (z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (l : ℕ) :
    ∑ i, pderiv i (pderiv i (linForm z ^ l)) = 0 := by
  have h : ∀ i, pderiv i (pderiv i (linForm z ^ l)) =
      ((l : MvPolynomial (Fin 3) ℂ) * ((l - 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * linForm z ^ (l - 1 - 1)) * C (z i ^ 2) := by
    intro i
    have hl : (l : MvPolynomial (Fin 3) ℂ) = C (l : ℂ) := by simp
    rw [pderiv_pow, pderiv_linForm, mul_assoc, hl, pderiv_C_mul, mul_comm (linForm z ^ (l - 1)), pderiv_C_mul,
      pderiv_pow, pderiv_linForm, C_pow]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, ← map_sum, hz, map_zero, mul_zero]

private lemma waveVec_null (α : ℝ) : ∑ i, waveVec 1 1 α i ^ 2 = 0 := by
  have h : ((Real.sin α : ℝ) : ℂ) ^ 2 + ((Real.cos α : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  have hd : ∑ i, waveVec 1 1 α i ^ 2 = (I * ((Real.cos α : ℝ) : ℂ)) ^ 2 + (I * ((Real.sin α : ℝ) : ℂ)) ^ 2 + 1 := by
    simp only [waveVec, Fin.sum_univ_three]
    simp
  rw [hd]
  linear_combination (((Real.sin α : ℝ) : ℂ) ^ 2 + ((Real.cos α : ℝ) : ℂ) ^ 2) * Complex.I_mul_I - h

private lemma exists_poly_harm (m : ℤ) (i : ℕ) : ∃ Q : MvPolynomial (Fin 3) ℂ, Q.totalDegree ≤ deg m i ∧
    ∑ j, pderiv j (pderiv j Q) = 0 ∧ ∀ x : E3, harm m i x = eval (fun j => (x j : ℂ)) Q := by
  set l := deg m i with hl
  set node : ℕ → ℝ := fun k => 2 * Real.pi * k / (2 * l + 1 : ℕ) with hnode
  set c : ℕ → ℂ := fun k => (√(((2 * l + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) * (1 / ((2 * l + 1 : ℕ) : ℂ)) *
    (1 / (l ! : ℂ) * cexp (-(I * m * node k))) with hcdef
  refine ⟨∑ k ∈ Finset.range (2 * l + 1), C (c k) * linForm (waveVec 1 1 (node k)) ^ l, ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun k _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_linForm_pow _ _
  · simp_rw [map_sum, pderiv_C_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, laplace_linForm_pow _ (waveVec_null _), mul_zero]
  · intro x
    have h1 : harm m i x = (√(((2 * l + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi), hG m l x α) := rfl
    rw [h1, mean_hG m l (by rw [hl]; exact Nat.le_add_left _ _), map_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, eval_linForm, eval_C]
    simp only [hcdef, hG, hnode]
    ring

/-- Real and imaginary parts of the coefficients. -/
private lemma exists_re_im (Q : MvPolynomial (Fin 3) ℂ) : ∃ q r : MvPolynomial (Fin 3) ℝ,
    Q = map Complex.ofRealHom q + C I * map Complex.ofRealHom r ∧ q.totalDegree ≤ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, monomial d (Q.coeff d).re, ∑ d ∈ Q.support, monomial d (Q.coeff d).im, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial, map_monomial, C_mul_monomial, ← map_add]
    congr 1
    rw [Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, mul_comm]
    exact (Complex.re_add_im _).symm
  · refine totalDegree_finsetSum_le fun d hd => ?_
    exact (totalDegree_monomial_le d _).trans (le_totalDegree hd)

private lemma eval_map_ofReal (q : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    eval (fun i => (x i : ℂ)) (map Complex.ofRealHom q) = ((eval x q : ℝ) : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X, Complex.ofReal_mul]

/-- They are harmonic polynomials. -/
theorem exists_poly_sharm (j : ℕ) : ∃ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ Nat.sqrt j ∧
    ∑ i, pderiv i (pderiv i q) = 0 ∧ ∀ x : Space3, sharm j x = eval (fun i => x i) q := by
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_poly_harm ((hOrd j).natAbs : ℤ) (hNum j)
  have hd : deg ((hOrd j).natAbs : ℤ) (hNum j) = Nat.sqrt j := by
    unfold deg
    rw [Int.natAbs_natCast]
    exact hNum_add_natAbs_hOrd j
  rw [hd] at hQ1
  obtain ⟨q, r, hqr, hdeg⟩ := exists_re_im (C (hc (hOrd j)) * Q)
  refine ⟨q, ?_, ?_, ?_⟩
  · refine hdeg.trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    exact hQ1
  · have h1 : ∑ i, pderiv i (pderiv i (C (hc (hOrd j)) * Q)) = 0 := by
      simp_rw [pderiv_C_mul]
      rw [← Finset.mul_sum, hQ2, mul_zero]
    rw [hqr] at h1
    simp_rw [map_add, pderiv_C_mul, pderiv_map] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← map_sum] at h1
    ext d
    have h2 := congrArg (fun p => (p.coeff d).re) h1
    simpa [coeff_map, coeff_C_mul] using h2
  · intro x
    rw [sharm_eq, hQ3]
    have h1 : hc (hOrd j) * eval (fun i => (x i : ℂ)) Q = eval (fun i => (x i : ℂ)) (C (hc (hOrd j)) * Q) := by
      rw [map_mul, eval_C]
    rw [h1, hqr, map_add, map_mul, eval_C, eval_map_ofReal, eval_map_ofReal]
    simp

end MaxwellCapacity
