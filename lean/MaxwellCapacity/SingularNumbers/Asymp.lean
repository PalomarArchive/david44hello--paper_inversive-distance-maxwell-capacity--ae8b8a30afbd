/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! From partial sums of logarithms to the slope of a decreasing sequence, and from counting functions to capacity sums. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MaxwellCapacity

/-- The sum `∑ ln (1 + P s_j²)`. -/
noncomputable def capUpper (s : ℕ → ℝ) (P : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * s j ^ 2))

/-- The best value of `n ln (P / n) + 2 ∑_{j < n} ln s_j`. -/
noncomputable def capLower (s : ℕ → ℝ) (P : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (n * Real.log (P / n) + 2 * ∑ j ∈ Finset.range n, Real.log (s j))

private lemma negLog_monotone (s : ℕ → ℝ) (hs : Antitone s)
    (hpos : ∀ n, 0 < s n) :
    Monotone (fun n => -Real.log (s n)) := by
  intro i j hij
  exact neg_le_neg (Real.log_le_log (hpos j) (hs hij))

private lemma exp_neg_lt_iff_negLog_lt {a t : ℝ} (ha : 0 < a) :
    Real.exp (-t) < a ↔ -Real.log a < t := by
  constructor
  · intro h
    have hlog := Real.log_lt_log (Real.exp_pos (-t)) h
    rw [Real.log_exp] at hlog
    linarith
  · intro h
    have hlog : -t < Real.log a := by linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    simpa only [Real.exp_log ha] using hexp

private lemma countAbove_eq_negLog_count (s : ℕ → ℝ)
    (hpos : ∀ n, 0 < s n) (t : ℝ) :
    countAbove s t =
      ((Set.encard {n : ℕ | -Real.log (s n) < t} : ℕ∞) : ℝ≥0∞) := by
  have hsets :
      {n : ℕ | Real.exp (-t) < s n} =
        {n : ℕ | -Real.log (s n) < t} := by
    ext n
    exact exp_neg_lt_iff_negLog_lt (hpos n)
  unfold countAbove
  rw [hsets]

private lemma superlevel_initial_segment (s : ℕ → ℝ) (hs : Antitone s)
    (t : ℝ) {i j : ℕ} (hij : i ≤ j)
    (hj : Real.exp (-t) < s j) :
    Real.exp (-t) < s i := by
  exact lt_of_lt_of_le hj (hs hij)

private lemma monotone_count_le_of_le (b : ℕ → ℝ) (hb : Monotone b)
    {n : ℕ} {t : ℝ} (ht : t ≤ b n) :
    ((Set.encard {j : ℕ | b j < t} : ℕ∞) : ℝ≥0∞) ≤
      (n : ℝ≥0∞) := by
  have hsub :
      {j : ℕ | b j < t} ⊆ (Finset.range n : Set ℕ) := by
    intro j hj
    change j ∈ Finset.range n
    apply Finset.mem_range.mpr
    by_contra hjn
    have hnj : n ≤ j := by omega
    exact (not_lt_of_ge (ht.trans (hb hnj))) hj
  have hcard :
      Set.encard {j : ℕ | b j < t} ≤ (n : ℕ∞) := by
    calc
      _ ≤ Set.encard (Finset.range n : Set ℕ) := Set.encard_mono hsub
      _ = (n : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact_mod_cast hcard

private lemma le_monotone_count_of_lt (b : ℕ → ℝ) (hb : Monotone b)
    {n : ℕ} {t : ℝ} (ht : b n < t) :
    (n : ℝ≥0∞) ≤
      ((Set.encard {j : ℕ | b j < t} : ℕ∞) : ℝ≥0∞) := by
  have hsub :
      (Finset.range n : Set ℕ) ⊆ {j : ℕ | b j < t} := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    exact (hb hjn.le).trans_lt ht
  have hcard :
      (n : ℕ∞) ≤ Set.encard {j : ℕ | b j < t} := by
    calc
      (n : ℕ∞) = Set.encard (Finset.range n : Set ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
      _ ≤ _ := Set.encard_mono hsub
  exact_mod_cast hcard

private lemma tendsto_pos_mul_sqrt_nat (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => a * √(n : ℝ)) atTop atTop := by
  have hroot :
      Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply tendsto_atTop.2
  intro x
  filter_upwards [hroot.eventually (eventually_ge_atTop (x / a))] with n hn
  have hnx := (div_le_iff₀ ha).mp hn
  simpa only [mul_comm] using hnx

private lemma nat_div_scaled_sqrt_sq (n : ℕ) (hn : 0 < n)
    (a : ℝ) (ha : 0 < a) :
    (n : ℝ≥0∞) / ENNReal.ofReal ((a * √(n : ℝ)) ^ 2) =
      ENNReal.ofReal (1 / a ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : (a * √(n : ℝ)) ^ 2 = a ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    (n : ℝ≥0∞) / ENNReal.ofReal ((a * √(n : ℝ)) ^ 2) =
        ENNReal.ofReal ((n : ℝ) / (a ^ 2 * (n : ℝ))) := by
      rw [hsq, ENNReal.ofReal_div_of_pos
        (mul_pos (sq_pos_of_pos ha) hnR)]
      simp
    _ = ENNReal.ofReal (1 / a ^ 2) := by
      congr 1
      field_simp [ne_of_gt ha, ne_of_gt hnR] <;> ring

private lemma tendsto_floor_scaled_sq_div (a : ℝ) (ha : 0 < a) :
    Tendsto
      (fun t : ℝ =>
        (⌊(1 / a ^ 2) * t ^ 2⌋₊ : ℝ≥0∞) /
          ENNReal.ofReal (t ^ 2))
      atTop (𝓝 (ENNReal.ofReal (1 / a ^ 2))) := by
  have hpow :
      Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hreal :
      Tendsto
        (fun t : ℝ =>
          (⌊(1 / a ^ 2) * t ^ 2⌋₊ : ℝ) / t ^ 2)
        atTop (𝓝 (1 / a ^ 2)) :=
    (tendsto_nat_floor_mul_div_atTop
      (show (0 : ℝ) ≤ 1 / a ^ 2 by positivity)).comp hpow
  have hof :=
    (ENNReal.continuous_ofReal.tendsto (1 / a ^ 2)).comp hreal
  apply hof.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change ENNReal.ofReal
      ((⌊(1 / a ^ 2) * t ^ 2⌋₊ : ℝ) / t ^ 2) =
    (⌊(1 / a ^ 2) * t ^ 2⌋₊ : ℝ≥0∞) /
      ENNReal.ofReal (t ^ 2)
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
  simp

private lemma tendsto_ceil_scaled_sq_div (a : ℝ) (ha : 0 < a) :
    Tendsto
      (fun t : ℝ =>
        (⌈(1 / a ^ 2) * t ^ 2⌉₊ : ℝ≥0∞) /
          ENNReal.ofReal (t ^ 2))
      atTop (𝓝 (ENNReal.ofReal (1 / a ^ 2))) := by
  have hpow :
      Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hreal :
      Tendsto
        (fun t : ℝ =>
          (⌈(1 / a ^ 2) * t ^ 2⌉₊ : ℝ) / t ^ 2)
        atTop (𝓝 (1 / a ^ 2)) :=
    (tendsto_nat_ceil_mul_div_atTop
      (show (0 : ℝ) ≤ 1 / a ^ 2 by positivity)).comp hpow
  have hof :=
    (ENNReal.continuous_ofReal.tendsto (1 / a ^ 2)).comp hreal
  apply hof.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change ENNReal.ofReal
      ((⌈(1 / a ^ 2) * t ^ 2⌉₊ : ℝ) / t ^ 2) =
    (⌈(1 / a ^ 2) * t ^ 2⌉₊ : ℝ≥0∞) /
      ENNReal.ofReal (t ^ 2)
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
  simp

/-- The remaining counting argument for a monotone real sequence. -/
private theorem count_of_monotone_sqrt_slope (b : ℕ → ℝ) (hb : Monotone b)
    (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => b n / √(n : ℝ)) atTop (𝓝 L)) :
    Tendsto
      (fun t : ℝ =>
        ((Set.encard {n : ℕ | b n < t} : ℕ∞) : ℝ≥0∞) /
          ENNReal.ofReal (t ^ 2))
      atTop (𝓝 (ENNReal.ofReal (1 / L ^ 2))) := by
  have hpow :
      Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hlower (a : ℝ) (hLa : L < a) :
      ∀ᶠ t : ℝ in atTop,
        (⌊(1 / a ^ 2) * t ^ 2⌋₊ : ℝ≥0∞) /
            ENNReal.ofReal (t ^ 2) ≤
          ((Set.encard {n : ℕ | b n < t} : ℕ∞) : ℝ≥0∞) /
            ENNReal.ofReal (t ^ 2) := by
    have ha : 0 < a := hL.trans hLa
    let k : ℝ → ℕ := fun t => ⌊(1 / a ^ 2) * t ^ 2⌋₊
    have hquad :
        Tendsto (fun t : ℝ => (1 / a ^ 2) * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hpow
    have hk : Tendsto k atTop atTop :=
      (tendsto_nat_floor_atTop (α := ℝ)).comp hquad
    have htest :=
      hk.eventually (h.eventually (isOpen_Iio.mem_nhds hLa))
    filter_upwards [htest,
      hk.eventually (eventually_gt_atTop (0 : ℕ)),
      eventually_gt_atTop (0 : ℝ)] with t ht hn htpos
    have hnR : 0 < (k t : ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < √(k t : ℝ) := Real.sqrt_pos.mpr hnR
    have hfloor :
        (k t : ℝ) ≤ (1 / a ^ 2) * t ^ 2 :=
      Nat.floor_le (by positivity)
    have hcancel : a ^ 2 * ((1 / a ^ 2) * t ^ 2) = t ^ 2 := by
      field_simp [ne_of_gt ha] <;> ring
    have hscaled :=
      mul_le_mul_of_nonneg_left hfloor (sq_nonneg a)
    rw [hcancel] at hscaled
    have hroot : a * √(k t : ℝ) ≤ t := by
      apply (sq_le_sq₀
        (mul_nonneg ha.le (Real.sqrt_nonneg (k t : ℝ))) htpos.le).mp
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (k t))]
      exact hscaled
    have hbn : b (k t) < t :=
      ((div_lt_iff₀ hsqrt).mp ht).trans_le hroot
    have hcount := le_monotone_count_of_lt b hb hbn
    change (k t : ℝ≥0∞) / ENNReal.ofReal (t ^ 2) ≤
      ((Set.encard {n : ℕ | b n < t} : ℕ∞) : ℝ≥0∞) /
        ENNReal.ofReal (t ^ 2)
    simp only [div_eq_mul_inv]
    gcongr <;> exact hcount
  have hupper (a : ℝ) (ha : 0 < a) (haL : a < L) :
      ∀ᶠ t : ℝ in atTop,
        ((Set.encard {n : ℕ | b n < t} : ℕ∞) : ℝ≥0∞) /
            ENNReal.ofReal (t ^ 2) ≤
          (⌈(1 / a ^ 2) * t ^ 2⌉₊ : ℝ≥0∞) /
            ENNReal.ofReal (t ^ 2) := by
    let k : ℝ → ℕ := fun t => ⌈(1 / a ^ 2) * t ^ 2⌉₊
    have hquad :
        Tendsto (fun t : ℝ => (1 / a ^ 2) * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hpow
    have hk : Tendsto k atTop atTop :=
      (tendsto_nat_ceil_atTop (α := ℝ)).comp hquad
    have htest :=
      hk.eventually (h.eventually (isOpen_Ioi.mem_nhds haL))
    filter_upwards [htest,
      hk.eventually (eventually_gt_atTop (0 : ℕ)),
      eventually_gt_atTop (0 : ℝ)] with t ht hn htpos
    have hnR : 0 < (k t : ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < √(k t : ℝ) := Real.sqrt_pos.mpr hnR
    have hceil :
        (1 / a ^ 2) * t ^ 2 ≤ (k t : ℝ) :=
      Nat.le_ceil _
    have hcancel : a ^ 2 * ((1 / a ^ 2) * t ^ 2) = t ^ 2 := by
      field_simp [ne_of_gt ha] <;> ring
    have hscaled :=
      mul_le_mul_of_nonneg_left hceil (sq_nonneg a)
    rw [hcancel] at hscaled
    have hroot : t ≤ a * √(k t : ℝ) := by
      apply (sq_le_sq₀ htpos.le
        (mul_nonneg ha.le (Real.sqrt_nonneg (k t : ℝ)))).mp
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (k t))]
      exact hscaled
    have hbn : t ≤ b (k t) :=
      hroot.trans ((le_div_iff₀ hsqrt).mp ht.le)
    have hcount := monotone_count_le_of_le b hb hbn
    change
      ((Set.encard {n : ℕ | b n < t} : ℕ∞) : ℝ≥0∞) /
          ENNReal.ofReal (t ^ 2) ≤
        (k t : ℝ≥0∞) / ENNReal.ofReal (t ^ 2)
    simp only [div_eq_mul_inv]
    gcongr <;> exact hcount
  have hrealcont :
      Tendsto (fun a : ℝ => (1 : ℝ) / a ^ 2)
        (𝓝 L) (𝓝 (1 / L ^ 2)) :=
    tendsto_const_nhds.div (tendsto_id.pow 2)
      (ne_of_gt (sq_pos_of_pos hL))
  have hcont :
      Tendsto (fun a : ℝ => ENNReal.ofReal (1 / a ^ 2))
        (𝓝 L) (𝓝 (ENNReal.ofReal (1 / L ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto (1 / L ^ 2)).comp hrealcont
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    have he :
        ∀ᶠ a : ℝ in 𝓝 L, c < ENNReal.ofReal (1 / a ^ 2) :=
      hcont.eventually (isOpen_Ioi.mem_nhds hc)
    have he' :
        ∀ᶠ a : ℝ in 𝓝[>] L, c < ENNReal.ofReal (1 / a ^ 2) :=
      he.filter_mono nhdsWithin_le_nhds
    obtain ⟨a, hca, hLa⟩ := (he'.and self_mem_nhdsWithin).exists
    have ha : 0 < a := hL.trans hLa
    have hfloor :=
      (tendsto_floor_scaled_sq_div a ha).eventually
        (isOpen_Ioi.mem_nhds hca)
    filter_upwards [hfloor, hlower a hLa] with t ht hbound
    exact ht.trans_le hbound
  · intro c hc
    have he :
        ∀ᶠ a : ℝ in 𝓝 L, ENNReal.ofReal (1 / a ^ 2) < c :=
      hcont.eventually (isOpen_Iio.mem_nhds hc)
    have hepos : ∀ᶠ a : ℝ in 𝓝 L, 0 < a :=
      isOpen_Ioi.mem_nhds hL
    have he' :
        ∀ᶠ a : ℝ in 𝓝[<] L,
          ENNReal.ofReal (1 / a ^ 2) < c ∧ 0 < a :=
      (he.and hepos).filter_mono nhdsWithin_le_nhds
    obtain ⟨a, ⟨hac, ha⟩, haL⟩ :=
      (he'.and self_mem_nhdsWithin).exists
    have hceil :=
      (tendsto_ceil_scaled_sq_div a ha).eventually
        (isOpen_Iio.mem_nhds hac)
    filter_upwards [hceil, hupper a ha haL] with t ht hbound
    exact hbound.trans_lt ht

private lemma cubic_secant_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * a * (b ^ 2 - a ^ 2) ≤ 2 * (b ^ 3 - a ^ 3) ∧
      2 * (b ^ 3 - a ^ 3) ≤ 3 * b * (b ^ 2 - a ^ 2) := by
  constructor
  · have h := mul_nonneg (sq_nonneg (b - a))
      (show 0 ≤ 2 * b + a by linarith)
    nlinarith
  · have h := mul_nonneg (sq_nonneg (b - a))
      (show 0 ≤ b + 2 * a by linarith)
    nlinarith

private lemma sqrt_step_bounds (n : ℕ) :
    √(n : ℝ) ≤
        (2 / 3 : ℝ) * ((n : ℝ) + 1) * √((n : ℝ) + 1) -
          (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) ∧
      (2 / 3 : ℝ) * ((n : ℝ) + 1) * √((n : ℝ) + 1) -
          (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) ≤
        √((n : ℝ) + 1) := by
  have hsq0 : (√(n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hsq1 : (√((n : ℝ) + 1)) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hc0 : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
    rw [pow_succ, hsq0]
  have hc1 :
      (√((n : ℝ) + 1)) ^ 3 =
        ((n : ℝ) + 1) * √((n : ℝ) + 1) := by
    rw [pow_succ, hsq1]
  have h := cubic_secant_bounds
    (Real.sqrt_nonneg (n : ℝ))
    (Real.sqrt_nonneg ((n : ℝ) + 1))
  simp only [hsq0, hsq1, hc0, hc1] at h
  constructor <;> nlinarith [h.1, h.2]

private lemma sum_sqrt_real_bounds (n : ℕ) :
    (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) - √(n : ℝ) ≤
        (∑ j ∈ Finset.range n, √(j : ℝ)) ∧
      (∑ j ∈ Finset.range n, √(j : ℝ)) ≤
        (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      have hstep := sqrt_step_bounds n
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      constructor <;> nlinarith [ih.1, ih.2, hstep.1, hstep.2]

theorem count_of_slope (s : ℕ → ℝ) (hs : Antitone s) (hpos : ∀ n, 0 < s n) (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => -Real.log (s n) / √(n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop (𝓝 (ENNReal.ofReal (1 / L ^ 2))) := by
  have hc := count_of_monotone_sqrt_slope
    (fun n => -Real.log (s n)) (negLog_monotone s hs hpos) L hL h
  simpa only [countAbove_eq_negLog_count s hpos] using hc

/-- A strict eventual lower bound on the count gives an eventual square-root
upper bound on the underlying monotone sequence. -/
private lemma eventually_lt_sqrt_of_count_lower
    (b : ℕ → ℝ) (hb : Monotone b) (a : ℝ) (ha : 0 < a)
    (h : ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (1 / a ^ 2) <
        ((Set.encard {j : ℕ | b j < t} : ℕ∞) : ℝ≥0∞) /
          ENNReal.ofReal (t ^ 2)) :
    ∀ᶠ n : ℕ in atTop, b n < a * √(n : ℝ) := by
  have htest := (tendsto_pos_mul_sqrt_nat a ha).eventually h
  filter_upwards [htest, eventually_gt_atTop (0 : ℕ)] with n hn hnp
  by_contra hbn
  have hcount :=
    monotone_count_le_of_le b hb (le_of_not_gt hbn)
  have hdiv :
      ((Set.encard {j : ℕ | b j < a * √(n : ℝ)} : ℕ∞) : ℝ≥0∞) /
          ENNReal.ofReal ((a * √(n : ℝ)) ^ 2) ≤
        (n : ℝ≥0∞) / ENNReal.ofReal ((a * √(n : ℝ)) ^ 2) := by
    simp only [div_eq_mul_inv]
    gcongr <;> exact hcount
  rw [nat_div_scaled_sqrt_sq n hnp a ha] at hdiv
  exact (not_lt_of_ge hdiv) hn

/-- For a monotone sequence, finitely many exceptions to a square-root upper
bound can be absorbed into one nonnegative additive constant. -/
private lemma monotone_le_sqrt_add_constant
    (b : ℕ → ℝ) (hb : Monotone b) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ᶠ n : ℕ in atTop, b n ≤ a * √(n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, b n ≤ a * √(n : ℝ) + C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  have hC : 0 ≤ max (b N) 0 := le_max_right _ _
  refine ⟨max (b N) 0, hC, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_add_of_nonneg_right hC)
  · have hbn : b n ≤ b N := hb (by omega)
    have hNC : b N ≤ max (b N) 0 := le_max_left _ _
    have hroot : 0 ≤ a * √(n : ℝ) :=
      mul_nonneg ha (Real.sqrt_nonneg (n : ℝ))
    linarith

/-- The square-root majorant for negative logarithms gives a completely
explicit lower bound for each candidate in `capLower`. -/
private lemma sqrt_model_le_capLower
    (s : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (C : ℝ)
    (hbound : ∀ n : ℕ, -Real.log (s n) ≤ a * √(n : ℝ) + C)
    (P : ℝ) (n : ℕ) :
    ENNReal.ofReal
      ((n : ℝ) * Real.log (P / n) -
        (4 / 3 : ℝ) * a * (n : ℝ) * √(n : ℝ) -
        2 * C * (n : ℝ)) ≤
      capLower s P := by
  have hsum :
      -(∑ j ∈ Finset.range n, Real.log (s j)) ≤
        a * ((2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ)) +
          C * (n : ℝ) := by
    calc
      -(∑ j ∈ Finset.range n, Real.log (s j)) =
          ∑ j ∈ Finset.range n, -Real.log (s j) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ j ∈ Finset.range n, (a * √(j : ℝ) + C) :=
        Finset.sum_le_sum (fun j _ => hbound j)
      _ = a * (∑ j ∈ Finset.range n, √(j : ℝ)) +
          C * (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [mul_comm]
      _ ≤ a * ((2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ)) +
          C * (n : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_sqrt_real_bounds n).2 ha.le)
          le_rfl
  calc
    ENNReal.ofReal
        ((n : ℝ) * Real.log (P / n) -
          (4 / 3 : ℝ) * a * (n : ℝ) * √(n : ℝ) -
          2 * C * (n : ℝ)) ≤
        ENNReal.ofReal
          ((n : ℝ) * Real.log (P / n) +
            2 * ∑ j ∈ Finset.range n, Real.log (s j)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hsum]
    _ ≤ capLower s P := by
      unfold capLower
      exact le_iSup
        (fun k : ℕ =>
          ENNReal.ofReal
            ((k : ℝ) * Real.log (P / (k : ℝ)) +
              2 * ∑ j ∈ Finset.range k, Real.log (s j))) n

private lemma tendsto_floor_sq_div_sq :
    Tendsto (fun x : ℝ => (⌊x ^ 2⌋₊ : ℝ) / x ^ 2) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))

private lemma tendsto_sqrt_floor_sq_div :
    Tendsto (fun x : ℝ => √(⌊x ^ 2⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp tendsto_floor_sq_div_sq
  rw [Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change √((⌊x ^ 2⌋₊ : ℝ) / x ^ 2) = _
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hx.le]

private lemma tendsto_log_floor_sq_div :
    Tendsto (fun x : ℝ => Real.log (⌊x ^ 2⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => 2 * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Real.log_natCast_nonneg _) hx.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    have hfl : 0 < ⌊x ^ 2⌋₊ := Nat.floor_pos.2 hx2
    have hle : Real.log (⌊x ^ 2⌋₊ : ℝ) ≤ 2 * Real.log x := by
      calc
        Real.log (⌊x ^ 2⌋₊ : ℝ) ≤ Real.log (x ^ 2) :=
          Real.log_le_log (by exact_mod_cast hfl) (Nat.floor_le (by positivity))
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle hx0.le

private lemma lower_model_identity (a C L n S l : ℝ) (ha : a ≠ 0) (hL : L ≠ 0) :
    (n * (L - l) - (4 / 3 : ℝ) * a * n * S - 2 * C * n) / L ^ 3 =
      1 / (4 * a ^ 2) * (n / (L / (2 * a)) ^ 2) *
        (1 - 1 / (2 * a) * (l / (L / (2 * a))) - 2 / 3 * (S / (L / (2 * a))) -
          2 * C * L⁻¹) := by
  field_simp
  ring

private lemma tendsto_lower_model (a C : ℝ) (ha : 0 < a) :
    Tendsto
      (fun L : ℝ =>
        ((⌊(L / (2 * a)) ^ 2⌋₊ : ℝ) * (L - Real.log (⌊(L / (2 * a)) ^ 2⌋₊ : ℝ)) -
          (4 / 3 : ℝ) * a * (⌊(L / (2 * a)) ^ 2⌋₊ : ℝ) *
            √(⌊(L / (2 * a)) ^ 2⌋₊ : ℝ) -
          2 * C * (⌊(L / (2 * a)) ^ 2⌋₊ : ℝ)) / L ^ 3)
      atTop (𝓝 (1 / a ^ 2 / 12)) := by
  have hx : Tendsto (fun L : ℝ => L / (2 * a)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h1 := tendsto_floor_sq_div_sq.comp hx
  have h2 := tendsto_sqrt_floor_sq_div.comp hx
  have h3 := tendsto_log_floor_sq_div.comp hx
  have h4 : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (h1.const_mul (1 / (4 * a ^ 2))).mul
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub (h3.const_mul (1 / (2 * a)))).sub
      (h2.const_mul (2 / 3 : ℝ))).sub (h4.const_mul (2 * C)))
  have hlim : 1 / (4 * a ^ 2) * 1 *
      (1 - 1 / (2 * a) * 0 - 2 / 3 * 1 - 2 * C * 0) = 1 / a ^ 2 / 12 := by
    field_simp
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (lower_model_identity a C L _ _ _ ha.ne' hL.ne').symm

private lemma le_liminf_of_sqrt_model
    (F : ℝ → ℝ≥0∞) (a C : ℝ) (ha : 0 < a)
    (hF : ∀ (P : ℝ) (n : ℕ),
        ENNReal.ofReal
          ((n : ℝ) * Real.log (P / n) -
            (4 / 3 : ℝ) * a * (n : ℝ) * √(n : ℝ) -
            2 * C * (n : ℝ)) ≤ F P) :
    ENNReal.ofReal (1 / a ^ 2 / 12) ≤
      liminf (fun P : ℝ => F P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  have hG := (ENNReal.continuous_ofReal.tendsto (1 / a ^ 2 / 12)).comp
    ((tendsto_lower_model a C ha).comp Real.tendsto_log_atTop)
  rw [← hG.liminf_eq]
  refine liminf_le_liminf ?_
  have hx : Tendsto (fun P : ℝ => Real.log P / (2 * a)) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx.eventually_ge_atTop 1] with P hP hP1
  have hL : 0 < Real.log P := Real.log_pos hP
  have hfl : 0 < ⌊(Real.log P / (2 * a)) ^ 2⌋₊ :=
    Nat.floor_pos.2 (by nlinarith)
  have hflR : (0 : ℝ) < (⌊(Real.log P / (2 * a)) ^ 2⌋₊ : ℝ) := by exact_mod_cast hfl
  change ENNReal.ofReal (_ / Real.log P ^ 3) ≤ _
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.div_le_div_right
  have h := hF P ⌊(Real.log P / (2 * a)) ^ 2⌋₊
  rwa [Real.log_div (by positivity) hflR.ne'] at h

/-- The remaining lower-capacity calculation is a scalar model estimate.
For each admissible `a`, choose
`n = ⌊(Real.log P / (2 * a)) ^ 2⌋₊`.
Its normalized model value tends to `1 / (12 * a ^ 2)`;
then let `ENNReal.ofReal (1 / a ^ 2)` increase to `A`. -/
private theorem le_liminf_of_sqrt_models
    (F : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (hF : ∀ a : ℝ, 0 < a → ENNReal.ofReal (1 / a ^ 2) < A →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : ℝ) (n : ℕ),
        ENNReal.ofReal
          ((n : ℝ) * Real.log (P / n) -
            (4 / 3 : ℝ) * a * (n : ℝ) * √(n : ℝ) -
            2 * C * (n : ℝ)) ≤ F P) :
    A / 12 ≤
      liminf (fun P : ℝ => F P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  apply ENNReal.div_le_of_le_mul
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  obtain ⟨r, hbr, hrA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  refine hbr.le.trans ?_
  have hr : 0 < (r : ℝ) :=
    NNReal.coe_pos.2 (ENNReal.coe_pos.1 (bot_le.trans_lt hbr))
  have hsq : 1 / (1 / √(r : ℝ)) ^ 2 = (r : ℝ) := by
    rw [div_pow, Real.sq_sqrt hr.le]
    simp
  have ha : 0 < 1 / √(r : ℝ) := by positivity
  obtain ⟨C, -, hC⟩ := hF (1 / √(r : ℝ)) ha (by
    rw [hsq, ENNReal.ofReal_coe_nnreal]; exact hrA)
  have h := le_liminf_of_sqrt_model F _ C ha hC
  rw [hsq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal] at h
  have h12 : ENNReal.ofReal 12 = 12 := by simp
  rw [h12] at h
  exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 h

private lemma hasSum_ite_lt (N : ℕ) (f : ℕ → ℝ) :
    HasSum (fun j => if j < N then f j else 0) (∑ j ∈ Finset.range N, f j) := by
  have h : ∑ j ∈ Finset.range N, f j =
      ∑ j ∈ Finset.range N, (if j < N then f j else 0) :=
    Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_range.1 hj])
  rw [h]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hj' : ¬ j < N := by simpa using hj
  simp [hj']

private lemma log_one_add_exp_le_exp (y : ℝ) :
    Real.log (1 + Real.exp y) ≤ Real.exp y := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp y)
  linarith

private lemma log_one_add_exp_le_add_one {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + Real.exp y) ≤ y + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have h2 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  nlinarith

private lemma exp_neg_le_quartic {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) ≤ 24 / z ^ 4 := by
  have h := Real.pow_div_factorial_le_exp z hz.le 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos z) (by positivity)]
  rw [div_le_iff₀ (by norm_num)] at h
  linarith

/-- Pointwise majorant of `ln (1 + e^{L - 2 √(j+1) / β})`: the linear part below
the turning point, the constant `1` up to four times the turning point, and a
summable tail. Every part is nonnegative. -/
private lemma upper_term_bound (β L : ℝ) (hβ : 0 < β) (hL : 0 ≤ L) (j : ℕ) :
    0 ≤ (if j < ⌊(β * L / 2) ^ 2⌋₊ then L - 2 * (√((j : ℝ) + 1) / β) else 0) ∧
    Real.log (1 + Real.exp (L - 2 * (√((j : ℝ) + 1) / β))) ≤
      (if j < ⌊(β * L / 2) ^ 2⌋₊ then L - 2 * (√((j : ℝ) + 1) / β) else 0) +
        (if j < ⌈(β * L) ^ 2⌉₊ then 1 else 0) +
        24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hβL : 0 ≤ β * L := by positivity
  have htail : 0 ≤ 24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by positivity
  by_cases hN : j < ⌊(β * L / 2) ^ 2⌋₊
  · have hle : (j : ℝ) + 1 ≤ (β * L / 2) ^ 2 := by
      have h := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (β * L / 2) ^ 2)).1
        (Nat.succ_le_of_lt hN)
      push_cast at h
      exact h
    have hs : √((j : ℝ) + 1) ≤ β * L / 2 := Real.sqrt_le_iff.2 ⟨by positivity, hle⟩
    have hz : √((j : ℝ) + 1) / β ≤ L / 2 := by
      rw [div_le_iff₀ hβ]; linarith
    have hM : j < ⌈(β * L) ^ 2⌉₊ := by
      rw [Nat.lt_ceil]; nlinarith
    have hy : 0 ≤ L - 2 * (√((j : ℝ) + 1) / β) := by linarith
    simp only [hN, hM, if_true]
    refine ⟨hy, ?_⟩
    linarith [log_one_add_exp_le_add_one hy]
  · have hlt : (β * L / 2) ^ 2 < (j : ℝ) + 1 := by
      by_contra hcon
      apply hN
      apply Nat.lt_of_succ_le
      apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (β * L / 2) ^ 2)).2
      push_cast
      exact not_lt.1 hcon
    have hs : β * L / 2 ≤ √((j : ℝ) + 1) := Real.le_sqrt_of_sq_le hlt.le
    have hz : L / 2 ≤ √((j : ℝ) + 1) / β := by
      rw [le_div_iff₀ hβ]; linarith
    simp only [hN, if_false]
    refine ⟨le_rfl, ?_⟩
    have hexp := log_one_add_exp_le_exp (L - 2 * (√((j : ℝ) + 1) / β))
    by_cases hM : j < ⌈(β * L) ^ 2⌉₊
    · simp only [hM, if_true]
      have h1 : Real.exp (L - 2 * (√((j : ℝ) + 1) / β)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      linarith
    · simp only [hM, if_false]
      have hge : (β * L) ^ 2 ≤ (j : ℝ) + 1 := by
        have h := Nat.ceil_le.1 (not_lt.1 hM)
        linarith
      have hs' : β * L ≤ √((j : ℝ) + 1) := Real.le_sqrt_of_sq_le hge
      have hz' : L ≤ √((j : ℝ) + 1) / β := by
        rw [le_div_iff₀ hβ]; linarith
      have hpos : 0 < √((j : ℝ) + 1) / β := div_pos (Real.sqrt_pos.2 hj1) hβ
      have h1 : Real.exp (L - 2 * (√((j : ℝ) + 1) / β)) ≤
          Real.exp (-(√((j : ℝ) + 1) / β)) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 := exp_neg_le_quartic hpos
      have hsq : √((j : ℝ) + 1) ^ 4 = ((j : ℝ) + 1) ^ 2 := by
        have := Real.sq_sqrt hj1.le
        calc √((j : ℝ) + 1) ^ 4 = (√((j : ℝ) + 1) ^ 2) ^ 2 := by ring
          _ = _ := by rw [this]
      have h3 : 24 / (√((j : ℝ) + 1) / β) ^ 4 =
          24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
        rw [div_pow, hsq]
        field_simp
      linarith

private lemma summable_upper_tail (β : ℝ) :
    Summable (fun j : ℕ => 24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2)) := by
  have h : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have h' := (summable_nat_add_iff 1).2 h
  simpa only [Nat.cast_add, Nat.cast_one] using h'.mul_left (24 * β ^ 4)

/-- The explicit upper bound for the capacity sum. -/
private lemma capUpper_le_model (s : ℕ → ℝ) (hs : Antitone s) (hnn : ∀ n, 0 ≤ s n)
    (β : ℝ) (hβ : 0 < β) (j₀ : ℕ)
    (hj₀ : ∀ j : ℕ, j₀ ≤ j → s j ≤ Real.exp (-(√((j : ℝ) + 1) / β)))
    (L : ℝ) (hL : 0 ≤ L) :
    capUpper s (Real.exp L) ≤
      ENNReal.ofReal
        ((j₀ : ℝ) * (L + Real.log (1 + s 0 ^ 2)) +
          ((∑ j ∈ Finset.range ⌊(β * L / 2) ^ 2⌋₊, (L - 2 * (√((j : ℝ) + 1) / β))) +
            (⌈(β * L) ^ 2⌉₊ : ℝ) +
            ∑' j : ℕ, 24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2))) := by
  have hK : 0 ≤ Real.log (1 + s 0 ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (s 0)])
  have hA := hasSum_ite_lt j₀ (fun _ => L + Real.log (1 + s 0 ^ 2))
  have hB := hasSum_ite_lt ⌊(β * L / 2) ^ 2⌋₊ (fun j => L - 2 * (√((j : ℝ) + 1) / β))
  have hC := hasSum_ite_lt ⌈(β * L) ^ 2⌉₊ (fun _ => (1 : ℝ))
  have hD := (summable_upper_tail β).hasSum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hA hC
  have hsum := hA.add ((hB.add hC).add hD)
  have hterm : ∀ j : ℕ, 0 ≤ Real.log (1 + Real.exp L * s j ^ 2) ∧
      Real.log (1 + Real.exp L * s j ^ 2) ≤
      (if j < j₀ then L + Real.log (1 + s 0 ^ 2) else 0) +
        ((if j < ⌊(β * L / 2) ^ 2⌋₊ then L - 2 * (√((j : ℝ) + 1) / β) else 0) +
          (if j < ⌈(β * L) ^ 2⌉₊ then 1 else 0) +
          24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2)) := by
    intro j
    have hb := upper_term_bound β L hβ hL j
    have hP : 0 ≤ Real.exp L * s j ^ 2 := by positivity
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have hlog0 : 0 ≤ Real.log (1 + Real.exp (L - 2 * (√((j : ℝ) + 1) / β))) :=
      Real.log_nonneg (by linarith [Real.exp_pos (L - 2 * (√((j : ℝ) + 1) / β))])
    by_cases hj : j < j₀
    · simp only [hj, if_true]
      have hs0 : s j ^ 2 ≤ s 0 ^ 2 := pow_le_pow_left₀ (hnn j) (hs (Nat.zero_le j)) 2
      have h1 : 1 ≤ Real.exp L := Real.one_le_exp hL
      have hle : Real.log (1 + Real.exp L * s j ^ 2) ≤ L + Real.log (1 + s 0 ^ 2) := by
        calc
          Real.log (1 + Real.exp L * s j ^ 2) ≤
              Real.log (Real.exp L * (1 + s 0 ^ 2)) :=
            Real.log_le_log (by linarith) (by nlinarith)
          _ = L + Real.log (1 + s 0 ^ 2) := by
            rw [Real.log_mul (Real.exp_pos L).ne' (by positivity), Real.log_exp]
      linarith [hb.2]
    · simp only [hj, if_false, zero_add]
      refine le_trans (Real.log_le_log (by linarith) ?_) hb.2
      have hsj := pow_le_pow_left₀ (hnn j) (hj₀ j (not_lt.1 hj)) 2
      have he : Real.exp (L - 2 * (√((j : ℝ) + 1) / β)) =
          Real.exp L * Real.exp (-(√((j : ℝ) + 1) / β)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hsj (Real.exp_pos L).le
      linarith
  unfold capUpper
  rw [← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun j => (hterm j).1.trans (hterm j).2) hsum.summable]
  exact ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hterm j).2)

private lemma sum_upper_linear_le (β L : ℝ) (hβ : 0 < β) (n : ℕ) :
    (∑ j ∈ Finset.range n, (L - 2 * (√((j : ℝ) + 1) / β))) ≤
      (n : ℝ) * L - 2 / β * (2 / 3 * (n : ℝ) * √(n : ℝ) - √(n : ℝ)) := by
  have h1 : (∑ j ∈ Finset.range n, √(j : ℝ)) ≤
      ∑ j ∈ Finset.range n, √((j : ℝ) + 1) :=
    Finset.sum_le_sum (fun j _ => Real.sqrt_le_sqrt (by linarith))
  have h2 := (sum_sqrt_real_bounds n).1.trans h1
  have h3 : (∑ j ∈ Finset.range n, (L - 2 * (√((j : ℝ) + 1) / β))) =
      (n : ℝ) * L - 2 / β * ∑ j ∈ Finset.range n, √((j : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h3]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / β)
  linarith

private lemma upper_model_identity (β L n S J K T : ℝ) (hβ : β ≠ 0) (hL : L ≠ 0) :
    (J * (L + K) + ((n * L - 2 / β * (2 / 3 * n * S - S)) + ((β * L) ^ 2 + 1) + T)) / L ^ 3 =
      J * (L⁻¹ ^ 2 + K * L⁻¹ ^ 3) +
        (β ^ 2 / 4 * (n / (β * L / 2) ^ 2) -
            β ^ 2 / 6 * ((n / (β * L / 2) ^ 2) * (S / (β * L / 2))) +
            (S / (β * L / 2)) * L⁻¹ ^ 2 +
          (β ^ 2 * L⁻¹ + L⁻¹ ^ 3) + T * L⁻¹ ^ 3) := by
  field_simp
  ring

private lemma tendsto_upper_model (β J K T : ℝ) (hβ : 0 < β) :
    Tendsto
      (fun L : ℝ =>
        (J * (L + K) +
          (((⌊(β * L / 2) ^ 2⌋₊ : ℝ) * L -
              2 / β * (2 / 3 * (⌊(β * L / 2) ^ 2⌋₊ : ℝ) * √(⌊(β * L / 2) ^ 2⌋₊ : ℝ) -
                √(⌊(β * L / 2) ^ 2⌋₊ : ℝ))) +
            ((β * L) ^ 2 + 1) + T)) / L ^ 3)
      atTop (𝓝 (β ^ 2 / 12)) := by
  have hx : Tendsto (fun L : ℝ => β * L / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hβ).atTop_div_const (by norm_num)
  have h1 := tendsto_floor_sq_div_sq.comp hx
  have h2 := tendsto_sqrt_floor_sq_div.comp hx
  have h4 : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((h4.pow 2).add ((h4.pow 3).const_mul K)).const_mul J).add
    (((((h1.const_mul (β ^ 2 / 4)).sub ((h1.mul h2).const_mul (β ^ 2 / 6))).add
      (h2.mul (h4.pow 2))).add ((h4.const_mul (β ^ 2)).add (h4.pow 3))).add
        ((h4.pow 3).const_mul T))
  have hlim : J * ((0 : ℝ) ^ 2 + K * 0 ^ 3) +
      (β ^ 2 / 4 * 1 - β ^ 2 / 6 * (1 * 1) + 1 * 0 ^ 2 + (β ^ 2 * 0 + 0 ^ 3) + T * 0 ^ 3) =
        β ^ 2 / 12 := by
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (upper_model_identity β L _ _ J K T hβ.ne' hL.ne').symm

/-- A strict eventual upper bound on the count gives an exponential bound on
almost all terms. -/
private lemma eventually_le_exp_of_count_upper (s : ℕ → ℝ) (hs : Antitone s)
    (β : ℝ) (hβ : 0 < β)
    (h : ∀ᶠ t : ℝ in atTop,
      countAbove s t / ENNReal.ofReal (t ^ 2) < ENNReal.ofReal (β ^ 2)) :
    ∀ᶠ j : ℕ in atTop, s j ≤ Real.exp (-(√((j : ℝ) + 1) / β)) := by
  have ht : Tendsto (fun j : ℕ => √((j : ℝ) + 1) / β) atTop atTop := by
    apply Tendsto.atTop_div_const hβ
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually h] with j hj
  by_contra hcon
  have hlt : Real.exp (-(√((j : ℝ) + 1) / β)) < s j := not_le.1 hcon
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hcount : ((j + 1 : ℕ) : ℝ≥0∞) ≤ countAbove s (√((j : ℝ) + 1) / β) := by
    have hcard : ((j + 1 : ℕ) : ℕ∞) ≤
        Set.encard {n : ℕ | Real.exp (-(√((j : ℝ) + 1) / β)) < s n} := by
      calc
        ((j + 1 : ℕ) : ℕ∞) = Set.encard (Finset.range (j + 1) : Set ℕ) := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
        _ ≤ _ := by
          apply Set.encard_mono
          intro i hi
          have hi' : i < j + 1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
          exact superlevel_initial_segment s hs _ (Nat.le_of_lt_succ hi') hlt
    unfold countAbove
    exact_mod_cast hcard
  have hsqpos : 0 < (√((j : ℝ) + 1) / β) ^ 2 := by positivity
  have hsq : β ^ 2 * (√((j : ℝ) + 1) / β) ^ 2 = ((j + 1 : ℕ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt hj1.le]
    push_cast
    field_simp
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hsqpos).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity), hsq,
    ENNReal.ofReal_natCast] at hj
  exact (not_lt_of_ge hcount) hj

private lemma limsup_capUpper_le_of_count (s : ℕ → ℝ) (hs : Antitone s)
    (hnn : ∀ n, 0 ≤ s n) (β : ℝ) (hβ : 0 < β)
    (h : ∀ᶠ t : ℝ in atTop,
      countAbove s t / ENNReal.ofReal (t ^ 2) < ENNReal.ofReal (β ^ 2)) :
    limsup (fun P : ℝ => capUpper s P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (β ^ 2 / 12) := by
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (eventually_le_exp_of_count_upper s hs β hβ h)
  have hG := (ENNReal.continuous_ofReal.tendsto (β ^ 2 / 12)).comp
    ((tendsto_upper_model β (j₀ : ℝ) (Real.log (1 + s 0 ^ 2))
      (∑' j : ℕ, 24 * β ^ 4 * (1 / ((j : ℝ) + 1) ^ 2)) hβ).comp Real.tendsto_log_atTop)
  rw [← hG.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  have hL : 0 < Real.log P := Real.log_pos hP
  change _ ≤ ENNReal.ofReal (_ / Real.log P ^ 3)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.div_le_div_right
  have hcap := capUpper_le_model s hs hnn β hβ j₀ hj₀ (Real.log P) hL.le
  rw [Real.exp_log (by linarith)] at hcap
  refine hcap.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := sum_upper_linear_le β (Real.log P) hβ ⌊(β * Real.log P / 2) ^ 2⌋₊
  have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (β * Real.log P) ^ 2)).le
  linarith

theorem limsup_capUpper_le (s : ℕ → ℝ) (hs : Antitone s) (hnn : ∀ n, 0 ≤ s n) :
    limsup (fun P : ℝ => capUpper s P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      limsup (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop / 12 := by
  by_cases htop :
      limsup (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop = ⊤
  · rw [htop,
      ENNReal.top_div_of_ne_top (by norm_num : (12 : ℝ≥0∞) ≠ ⊤)]
    exact le_top
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    obtain ⟨r, hUr, hrc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    refine le_trans ?_ hrc.le
    have hr : 0 < (r : ℝ) :=
      NNReal.coe_pos.2 (ENNReal.coe_pos.1 (bot_le.trans_lt hUr))
    have hsq : √(r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr.le
    have h := limsup_capUpper_le_of_count s hs hnn (√(r : ℝ)) (Real.sqrt_pos.2 hr) (by
      rw [hsq, ENNReal.ofReal_coe_nnreal]
      exact eventually_lt_of_limsup_lt hUr)
    rw [hsq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal] at h
    have h12 : ENNReal.ofReal 12 = 12 := by simp
    rw [h12] at h
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 h

theorem le_liminf_capLower (s : ℕ → ℝ) (hs : Antitone s) (hpos : ∀ n, 0 < s n) :
    liminf (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop / 12 ≤
      liminf (fun P : ℝ => capLower s P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  by_cases hzero :
      liminf (fun t : ℝ => countAbove s t / ENNReal.ofReal (t ^ 2)) atTop = 0
  · simp [hzero]
  · refine le_liminf_of_sqrt_models (capLower s) _ ?_
    intro a ha hA
    have he :
        ∀ᶠ t : ℝ in atTop,
          ENNReal.ofReal (1 / a ^ 2) <
            countAbove s t / ENNReal.ofReal (t ^ 2) :=
      eventually_lt_of_lt_liminf hA
    have he' :
        ∀ᶠ t : ℝ in atTop,
          ENNReal.ofReal (1 / a ^ 2) <
            ((Set.encard {j : ℕ | -Real.log (s j) < t} : ℕ∞) : ℝ≥0∞) /
              ENNReal.ofReal (t ^ 2) := by
      simpa only [countAbove_eq_negLog_count s hpos] using he
    have hbn := eventually_lt_sqrt_of_count_lower
      (fun n => -Real.log (s n)) (negLog_monotone s hs hpos) a ha he'
    obtain ⟨C, hC, hbound⟩ :=
      monotone_le_sqrt_add_constant
        (fun n => -Real.log (s n)) (negLog_monotone s hs hpos) a ha.le
        (hbn.mono (fun n hn => hn.le))
    refine ⟨C, hC, ?_⟩
    intro P n
    exact sqrt_model_le_capLower s a ha C hbound P n

end MaxwellCapacity
