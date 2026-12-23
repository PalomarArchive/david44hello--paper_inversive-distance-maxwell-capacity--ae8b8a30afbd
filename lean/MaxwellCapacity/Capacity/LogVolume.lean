/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapSums
public import MaxwellCapacity.Relays.NetworkDefs

/-! Log volumes and capacity. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MaxwellCapacity

/-! ### Sums of square roots -/

private theorem sqrt_step (n : ℕ) : 0 < √((n : ℝ) + 1) ∧ 0 ≤ √(n : ℝ) ∧ √((n : ℝ) + 1) ^ 2 = √(n : ℝ) ^ 2 + 1 ∧
    √(n : ℝ) ^ 2 = n ∧ √(n : ℝ) ≤ √((n : ℝ) + 1) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_nonneg _, ?_, Real.sq_sqrt h0, Real.sqrt_le_sqrt (by linarith)⟩
  rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]

private theorem sum_sqrt_lower (n : ℕ) : 2 / 3 * √(n : ℝ) ^ 3 ≤ ∑ j ∈ Finset.range n, √((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, _, _⟩ := sqrt_step n
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))) (by linarith : 0 ≤ √((n : ℝ) + 1) + 2 * √(n : ℝ))]

private theorem sum_sqrt_upper (n : ℕ) : ∑ j ∈ Finset.range n, √((j : ℝ) + 1) ≤ 2 / 3 * √(n : ℝ) ^ 3 + √(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, _, _⟩ := sqrt_step n
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))) (by linarith : 0 ≤ 2 * √((n : ℝ) + 1) + √(n : ℝ))]

private theorem tendsto_sum_sqrt : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, √((j : ℝ) + 1)) / √(n : ℝ) ^ 3) atTop
    (𝓝 (2 / 3)) := by
  have h1 : Tendsto (fun n : ℕ => 2 / 3 + (1 : ℝ) / n) atTop (𝓝 (2 / 3)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [le_div_iff₀ (by positivity)]
    exact sum_sqrt_lower n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [div_le_iff₀ (by positivity)]
    refine (sum_sqrt_upper n).trans_eq ?_
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : 1 / (n : ℝ) * √(n : ℝ) ^ 3 = √(n : ℝ) := by
      rw [pow_succ, hs2]
      field_simp
    rw [add_mul, h2]

private theorem tendsto_sum_of_slope (a : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun n : ℕ => a n / √((n : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, a j) / √(n : ℝ) ^ 3) atTop (𝓝 (2 / 3 * L)) := by
  have hpos : ∀ n : ℕ, 0 < √((n : ℝ) + 1) := fun n => (sqrt_step n).1
  have hlittle : (fun n : ℕ => a n - L * √((n : ℝ) + 1)) =o[atTop] fun n : ℕ => √((n : ℝ) + 1) := by
    rw [Asymptotics.isLittleO_iff_tendsto fun n hn => absurd hn (hpos n).ne']
    have h1 : Tendsto (fun n : ℕ => a n / √((n : ℝ) + 1) - L) atTop (𝓝 (L - L)) := h.sub_const L
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    have := (hpos n).ne'
    field_simp
  have htop : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, √((j : ℝ) + 1)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n => ?_) h1
    calc (n : ℝ) = ∑ _j ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [Real.one_le_sqrt]
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
  have hsum := hlittle.sum_range (fun n => (hpos n).le) htop
  have h2 : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (a j - L * √((j : ℝ) + 1))) / √(n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h3 := hsum.tendsto_div_nhds_zero.mul tendsto_sum_sqrt
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with n hn
    have := hn.ne'
    field_simp
  have h4 := h2.add (tendsto_sum_sqrt.const_mul L)
  rw [zero_add, mul_comm L] at h4
  refine h4.congr fun n => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### The logarithmic volume -/

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem cube_sqrt (n : ℕ) : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by
  rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem sqrt_two_third (h : ℝ) : 2 / 3 * (h / √2) = √2 / 3 * h := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ 0 := by positivity
  field_simp
  linear_combination -h * h2

theorem HasSlope.hasLogVolume {K : E →L[ℂ] F} {h : ℝ} (hK : HasSlope K 2 h) : HasLogVolume K h := by
  refine ⟨hK.1, fun ε hε => ?_⟩
  have h1 := tendsto_sum_of_slope _ _ hK.2.1
  rw [Nat.cast_ofNat, sqrt_two_third] at h1
  have h2 : √2 / 3 * h < √2 / 3 * (h + ε) := by
    have : 0 < √2 / 3 := by positivity
    nlinarith
  filter_upwards [h1.eventually (gt_mem_nhds h2), eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  rw [div_lt_iff₀ (by positivity), Finset.sum_neg_distrib, cube_sqrt] at hn
  linarith

theorem HasLogVolume.mono {K : E →L[ℂ] F} {h h' : ℝ} (hK : HasLogVolume K h) (hh : h ≤ h') : HasLogVolume K h' := by
  refine ⟨hK.1, fun ε hε => ?_⟩
  filter_upwards [hK.2 ε hε] with n hn
  refine le_trans ?_ hn
  have h1 : 0 ≤ √2 / 3 * ((n : ℝ) * √(n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hh h1]

/-! ### Lower bound for the capacity -/

/-- The number of channels that are used at the power `P`. -/
private noncomputable def channels (c P : ℝ) : ℕ := ⌊c * Real.log P ^ 2⌋₊

private theorem tendsto_channels (c : ℝ) (hc : 0 < c) :
    Tendsto (fun P : ℝ => (channels c P : ℝ) / Real.log P ^ 2) atTop (𝓝 c) := by
  have h1 : Tendsto (fun P : ℝ => Real.log P ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
  exact (tendsto_nat_floor_mul_div_atTop hc.le).comp h1

private theorem channels_atTop (c : ℝ) (hc : 0 < c) : Tendsto (channels c) atTop atTop := by
  have h1 : Tendsto (fun P : ℝ => Real.log P ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
  exact tendsto_nat_floor_atTop.comp (h1.const_mul_atTop hc)

private theorem tendsto_log_div_sqrt : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  refine h.congr fun x => ?_
  rw [Real.sqrt_eq_rpow]

private theorem tendsto_value (H : ℝ) (hH : 0 < H) :
    Tendsto (fun P : ℝ => ((channels (1 / (2 * H ^ 2)) P : ℝ) * Real.log (P / channels (1 / (2 * H ^ 2)) P) +
      2 * (-(√2 / 3) * H * channels (1 / (2 * H ^ 2)) P * √(channels (1 / (2 * H ^ 2)) P : ℝ))) / Real.log P ^ 3) atTop
      (𝓝 (1 / (6 * H ^ 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * H ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  rw [← hc]
  have h1 := tendsto_channels c hc0
  have h2 : Tendsto (fun P : ℝ => (channels c P : ℝ) / Real.log P ^ 2 * √((channels c P : ℝ) / Real.log P ^ 2)) atTop (𝓝 (c * √c)) :=
    h1.mul ((Real.continuous_sqrt.tendsto c).comp h1)
  have h3 : Tendsto (fun P : ℝ => Real.log (channels c P : ℝ) / √(channels c P : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_sqrt.comp (tendsto_natCast_atTop_atTop.comp (channels_atTop c hc0))
  have h4 := (h1.sub (h2.mul h3)).add (h2.const_mul (2 * (-(√2 / 3) * H)))
  have hsc : √c = 1 / (√2 * H) := by
    rw [hc, Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num), Real.sqrt_sq hH.le]
  have hlim : c - c * √c * 0 + 2 * (-(√2 / 3) * H) * (c * √c) = 1 / (6 * H ^ 2) := by
    rw [hsc, hc]
    have h2' : √2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hlim] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (channels_atTop c hc0).eventually_gt_atTop 0] with P hP hn
  have hL : 0 < Real.log P := Real.log_pos hP
  have hn' : (0 : ℝ) < channels c P := by exact_mod_cast hn
  have hs : 0 < √(channels c P : ℝ) := Real.sqrt_pos.2 hn'
  have hs2 : √(channels c P : ℝ) * √(channels c P : ℝ) = channels c P := Real.mul_self_sqrt hn'.le
  rw [Real.log_div (by linarith) hn'.ne', Real.sqrt_div hn'.le, Real.sqrt_sq hL.le]
  field_simp

theorem HasLogVolume.le_liminf_capacity {K : E →L[ℂ] F} {h : ℝ} (hh : 0 < h) (hK : HasLogVolume K h) :
    ENNReal.ofReal (1 / (6 * h ^ 2)) ≤ liminf (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  have key : ∀ ε > 0, ENNReal.ofReal (1 / (6 * (h + ε) ^ 2)) ≤
      liminf (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
    intro ε hε
    have hH : 0 < h + ε := by linarith
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_value (h + ε) hH)
    rw [← h1.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop 1, (channels_atTop (1 / (2 * (h + ε) ^ 2)) (by positivity)).eventually (hK.2 ε hε)]
      with P hP hn
    have hL : 0 < Real.log P := Real.log_pos hP
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal ?_).trans
      (ofReal_le_capacity K P (by linarith) (channels (1 / (2 * (h + ε) ^ 2)) P) fun j _ => hK.1 j)) _
    linarith
  have hcont : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 / (6 * (h + ε) ^ 2))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / (6 * h ^ 2)))) := by
    have h1 : ContinuousAt (fun ε : ℝ => 1 / (6 * (h + ε) ^ 2)) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp only [add_zero]
      positivity
    have h2 : Tendsto (fun ε : ℝ => 1 / (6 * (h + ε) ^ 2)) (𝓝[>] 0) (𝓝 (1 / (6 * h ^ 2))) := by
      have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [add_zero] using h3
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

/-! ### Upper bounds -/

/-- Convexity (Karamata): smaller products give a smaller capacity sum. -/
theorem tsum_log_le_of_prod_le (x y : ℕ → ℝ) (hx : Antitone x) (hy : Antitone y) (hx0 : ∀ n, 0 ≤ x n) (hy0 : ∀ n, 0 ≤ y n)
    (h : ∀ n, ∏ j ∈ Finset.range n, x j ≤ ∏ j ∈ Finset.range n, y j) (P : ℝ) (hP : 0 ≤ P) :
    ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * x j ^ 2)) ≤ ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * y j ^ 2)) :=
  tsum_log_one_add_le_of_prod_le P hP x y hx hx0 hy0 h

/-- A sequence of slope `h / √2` with a constant factor. -/
private theorem limsup_capUpper_slope (u : ℕ → ℝ) (A h : ℝ) (hh : 0 < h) (hA : 0 < A) (hu : Antitone u) (hu0 : ∀ n, 0 < u n)
    (hs : Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (h / √2))) :
    limsup (fun P : ℝ => capUpper (fun j => A * u j) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (1 / (6 * h ^ 2)) := by
  have hanti : Antitone fun j => A * u j := fun i j hij => mul_le_mul_of_nonneg_left (hu hij) hA.le
  have hpos : ∀ j, 0 < A * u j := fun j => mul_pos hA (hu0 j)
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => √((n : ℝ) + 1) / √(n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => √(1 + 1 / (n : ℝ))) atTop (𝓝 √(1 + 0)) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    rw [add_zero, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.sqrt_div (by linarith)]
    congr 1
    field_simp
  have hslope : Tendsto (fun n : ℕ => -Real.log (A * u n) / √(n : ℝ)) atTop (𝓝 (h / √2)) := by
    have h1 := (hsq.const_div_atTop (-Real.log A)).add (hs.mul hratio)
    rw [zero_add, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hn1 := (sqrt_step n).1
    rw [Real.log_mul hA.ne' (hu0 n).ne']
    field_simp
    ring
  have hcount := count_of_slope (fun j => A * u j) hanti hpos (h / √2) (by positivity) hslope
  refine (limsup_capUpper_le (fun j => A * u j) hanti fun j => (hpos j).le).trans ?_
  rw [hcount.limsup_eq]
  have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by simp
  rw [h12, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]
  field_simp
  norm_num

/-- Adding `1 / (ln P)³` does not change the bound. -/
private theorem limsup_one_add_le (c g : ℝ → ℝ≥0∞) (hc : ∀ P, 0 < P → c P ≤ 1 + g P) (B : ℝ≥0∞)
    (hg : limsup (fun P : ℝ => g P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤ B) :
    limsup (fun P : ℝ => c P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤ B := by
  refine le_trans (limsup_le_limsup (v := fun P : ℝ => (1 : ℝ≥0∞) / ENNReal.ofReal (Real.log P ^ 3) +
    g P / ENNReal.ofReal (Real.log P ^ 3)) ?_) ?_
  · filter_upwards [eventually_gt_atTop 0] with P hP
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (hc P hP) _
  · refine le_trans (le_of_eq ?_) hg
    exact ENNReal.limsup_add_of_left_tendsto_zero tendsto_one_div_log_cube _

private theorem capUpper_le_of_prod (K : E →L[ℂ] F) (u : ℕ → ℝ) (A : ℝ) (hA : 0 < A) (hu : Antitone u) (hu0 : ∀ n, 0 < u n)
    (hb : ∀ n, ∏ j ∈ Finset.range n, snum K j ≤ ∏ j ∈ Finset.range n, (A * u j)) (P : ℝ) (hP : 0 ≤ P) :
    capUpper (snum K) P ≤ capUpper (fun j => A * u j) P :=
  tsum_log_le_of_prod_le _ _ (snum_antitone K) (fun _ _ hij => mul_le_mul_of_nonneg_left (hu hij) hA.le) (snum_nonneg K)
    (fun j => (mul_pos hA (hu0 j)).le) hb P hP

/-- A whole family of operators whose products are bounded by one sequence of slope `h / √2`. -/
theorem limsup_iSup_capacity_le {ι : Type*} (K : ι → E →L[ℂ] F) (u : ℕ → ℝ) (A h : ℝ) (hh : 0 < h) (hA : 0 < A) (hu : Antitone u)
    (hu0 : ∀ n, 0 < u n) (hb : ∀ i n, ∏ j ∈ Finset.range n, snum (K i) j ≤ ∏ j ∈ Finset.range n, (A * u j))
    (hs : Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (h / √2))) :
    limsup (fun P : ℝ => (⨆ i, capacity (K i) P) / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤ ENNReal.ofReal (1 / (6 * h ^ 2)) := by
  refine limsup_one_add_le _ (capUpper fun j => A * u j) (fun P hP => ?_) _ (limsup_capUpper_slope u A h hh hA hu hu0 hs)
  exact iSup_le fun i => (capacity_le (K i) P hP).trans
    (add_le_add le_rfl (capUpper_le_of_prod (K i) u A hA hu hu0 (hb i) P hP.le))

private theorem capUpper_mono (s : ℕ → ℝ) {P P' : ℝ} (hP : 0 ≤ P) (h : P ≤ P') : capUpper s P ≤ capUpper s P' := by
  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  gcongr

private theorem capUpper_sum_le {ι : Type*} [DecidableEq ι] (K : ι → E →L[ℂ] F) (S : Finset ι) (P : ℝ) (hP : 0 ≤ P) :
    capUpper (snum (∑ i ∈ S, K i)) P ≤ ∑ i ∈ S, capUpper (snum (K i)) (4 ^ S.card * P) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have h0 : ∀ j, snum (0 : E →L[ℂ] F) j = 0 := fun j =>
      le_antisymm ((snum_le_norm _ j).trans_eq norm_zero) (snum_nonneg _ j)
    simp [capUpper, h0]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := tsum_log_snum_add_le (K a) (∑ i ∈ S, K i) P hP
    refine le_trans h1 (add_le_add ?_ ?_)
    · refine capUpper_mono (snum (K a)) (by positivity) ?_
      have : (1 : ℝ) ≤ 4 ^ S.card := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith
    · refine (ih (4 * P) (by positivity)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      ring

private theorem limsup_add_le_ennreal (u v : ℝ → ℝ≥0∞) :
    limsup (fun P => u P + v P) atTop ≤ limsup u atTop + limsup v atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hu : limsup u atTop ≠ ⊤ := (lt_of_le_of_lt le_self_add hfin).ne
  have hv : limsup v atTop ≠ ⊤ := (lt_of_le_of_lt le_add_self hfin).ne
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]
    exact (half_pos hε).ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2),
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2)] with P h1 h2
  refine (add_le_add h1.le h2.le).trans_eq ?_
  have h3 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) = ε := by
    rw [← ENNReal.coe_add, add_halves]
  rw [add_add_add_comm, h3]

private theorem limsup_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ → ℝ≥0∞) (B : ι → ℝ≥0∞)
    (h : ∀ i, limsup (f i) atTop ≤ B i) : limsup (fun P => ∑ i ∈ S, f i P) atTop ≤ ∑ i ∈ S, B i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (limsup_add_le_ennreal (f a) fun P => ∑ i ∈ S, f i P).trans (add_le_add (h a) ih)

/-- Finite sums of such operators: the coefficients add. -/
theorem limsup_capacity_sum_le {ι : Type*} [Fintype ι] (K : ι → E →L[ℂ] F) (u : ι → ℕ → ℝ) (A h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (hA : ∀ i, 0 < A i) (hu : ∀ i, Antitone (u i)) (hu0 : ∀ i n, 0 < u i n)
    (hb : ∀ i n, ∏ j ∈ Finset.range n, snum (K i) j ≤ ∏ j ∈ Finset.range n, (A i * u i j))
    (hs : ∀ i, Tendsto (fun n : ℕ => -Real.log (u i n) / √((n : ℝ) + 1)) atTop (𝓝 (h i / √2))) :
    limsup (fun P : ℝ => capacity (∑ i, K i) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (∑ i, 1 / (6 * h i ^ 2)) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = (Finset.univ : Finset ι).card := ⟨_, rfl⟩
  have hfour : ∀ (s : ℕ → ℝ) (P : ℝ), capUpper s (4 ^ r * P) = capUpper (fun j => 2 ^ r * s j) P := by
    intro s P
    refine tsum_congr fun j => ?_
    have h4 : (4 : ℝ) ^ r = (2 ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    congr 3
    ring
  refine limsup_one_add_le _ (fun P => ∑ i, capUpper (fun j => 2 ^ r * A i * u i j) P) (fun P hP => ?_) _ ?_
  · refine (capacity_le _ P hP).trans (add_le_add le_rfl ((capUpper_sum_le K Finset.univ P hP.le).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [← hr]
    refine (capUpper_le_of_prod (K i) (u i) (A i) (hA i) (hu i) (hu0 i) (hb i) (4 ^ r * P) (by positivity)).trans_eq ?_
    rw [hfour]
    simp only [mul_assoc]
  · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine limsup_sum_le _ _ _ fun i => ?_
    have h1 := limsup_capUpper_slope (u i) (2 ^ r * A i) (h i) (hh i) (mul_pos (by positivity) (hA i)) (hu i) (hu0 i) (hs i)
    simpa only [div_eq_mul_inv] using h1

end MaxwellCapacity
