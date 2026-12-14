/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.Basic

public section

namespace MaxwellCapacity

open Filter Asymptotics MeasureTheory
open scoped BigOperators

/-! ### Helper lemmas for gravitational shell sums and `captureCurve` -/

private lemma harmDeg_sq_add {N k : ℕ} (hk : k < 2 * N + 1) :
    harmDeg (N ^ 2 + k) = N := by
  unfold harmDeg
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith))
  · exact Nat.le_sqrt.mpr (by nlinarith)

private lemma sum_range_sq_harmDeg (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N ^ 2), f (harmDeg j) =
      ∑ l ∈ Finset.range N, ((2 * l + 1 : ℕ) : ℝ) * f l := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsq : (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
    rw [hsq, Finset.sum_range_add, ih]
    have hconst : ∀ k ∈ Finset.range (2 * N + 1), f (harmDeg (N ^ 2 + k)) = f N := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [harmDeg_sq_add hk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_succ]

private lemma sum_shell_linear (M h : ℝ) (N : ℕ) :
    ∑ l ∈ Finset.range N, ((2 * l + 1 : ℕ) : ℝ) * (M - h * (l : ℝ)) =
      M * (N : ℝ) ^ 2 - h * (4 * (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 - (N : ℝ)) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma gravTerm_eq_sub {L h κ : ℝ} {l : ℕ}
    (hle : h * (l : ℝ) ≤ L - κ * Real.log L) :
    gravTerm L h κ l = (L - κ * Real.log L) - h * (l : ℝ) := by
  unfold gravTerm
  have h0 : 0 ≤ L - h * (l : ℝ) - κ * Real.log L := by linarith
  rw [max_eq_right h0]
  ring

private lemma gravTerm_eq_zero {L h κ : ℝ} {l : ℕ}
    (hle : L - κ * Real.log L ≤ h * (l : ℝ)) :
    gravTerm L h κ l = 0 := by
  unfold gravTerm
  have h0 : L - h * (l : ℝ) - κ * Real.log L ≤ 0 := by linarith
  exact max_eq_left h0

private lemma gravTerm_nonneg (L h κ : ℝ) (l : ℕ) : 0 ≤ gravTerm L h κ l :=
  le_max_left _ _

private lemma gravCapSumInf_eq_shell_sum {L h κ : ℝ} (hh : 0 < h)
    (hM : 0 < L - κ * Real.log L) :
    let M := L - κ * Real.log L
    let K := Nat.floor (M / h) + 1
    gravCapSumInf L h κ =
      M * (K : ℝ) ^ 2 - h * (4 * (K : ℝ) ^ 3 - 3 * (K : ℝ) ^ 2 - (K : ℝ)) / 6 := by
  intro M K
  unfold gravCapSumInf
  have hzero : ∀ j : ℕ, j ∉ Finset.range (K ^ 2) → gravTerm L h κ (harmDeg j) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hK_le : K ≤ harmDeg j := by
      unfold harmDeg
      rw [Nat.le_sqrt]
      simpa [sq] using hj
    have hM_lt : M / h < (K : ℝ) := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one (M / h)
    have hM_le : M ≤ h * (harmDeg j : ℝ) := by
      have hK_real : (K : ℝ) ≤ (harmDeg j : ℝ) := by exact_mod_cast hK_le
      have h1 : M < (K : ℝ) * h := (div_lt_iff₀ hh).mp hM_lt
      nlinarith
    exact gravTerm_eq_zero hM_le
  rw [tsum_eq_sum hzero, sum_range_sq_harmDeg]
  have hpos : ∀ l ∈ Finset.range K, gravTerm L h κ l = M - h * (l : ℝ) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hl_le : l ≤ Nat.floor (M / h) := Nat.lt_succ_iff.mp hl
    have h1 : (l : ℝ) ≤ M / h := by
      exact le_trans (by exact_mod_cast hl_le) (Nat.floor_le (div_nonneg hM.le hh.le))
    have h2 : h * (l : ℝ) ≤ M := by
      have := (le_div_iff₀ hh).mp h1
      linarith
    exact gravTerm_eq_sub h2
  rw [Finset.sum_congr rfl (fun l hl => by rw [hpos l hl])]
  exact sum_shell_linear M h K

private lemma log_div_rpow_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun L : ℝ => Real.log L / L ^ p) atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero

private lemma log_div_id_tendsto_zero :
    Tendsto (fun L : ℝ => Real.log L / L) atTop (nhds 0) := by
  simpa [Real.rpow_one] using log_div_rpow_tendsto_zero (p := 1) zero_lt_one

private lemma log_sq_div_id_tendsto_zero :
    Tendsto (fun L : ℝ => (Real.log L) ^ 2 / L) atTop (nhds 0) := by
  have h := log_div_rpow_tendsto_zero (p := (1 / 2 : ℝ)) (by norm_num)
  have h2 := h.pow 2
  rw [zero_pow (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [div_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hL.le]
  norm_num

private lemma log_cube_div_sq_tendsto_zero :
    Tendsto (fun L : ℝ => (Real.log L) ^ 3 / L ^ 2) atTop (nhds 0) := by
  have h := log_div_rpow_tendsto_zero (p := (2 / 3 : ℝ)) (by norm_num)
  have h3 := h.pow 3
  rw [zero_pow (by norm_num)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [div_pow, ← Real.rpow_natCast (L ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hL.le]
  norm_num

/-! ### Main Lane B Theorems in `GravityBinary.lean` -/

theorem thm_6_1_gravity_radial_moment_ratio_proved (l : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ (l + 2) = 1 / ((l + 3 : ℕ) : ℝ) := by
  rw [integral_pow]
  have h1 : (1 : ℝ) ^ (l + 2 + 1) = 1 := one_pow _
  have h0 : (0 : ℝ) ^ (l + 2 + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
  rw [h1, h0, sub_zero]
  norm_cast

theorem thm_6_2_gravity_two_term_asymptotics_proved {h : ℝ} (hh : 0 < h) (κ : ℝ) :
    (fun L : ℝ => gravCapSumInf L h κ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2))
      =O[atTop] (fun L : ℝ => L ^ 2) := by
  have h_log_small : ∀ᶠ L : ℝ in atTop, |κ * Real.log L / L| ≤ 1 / 2 := by
    have ht : Tendsto (fun L : ℝ => κ * (Real.log L / L)) atTop (nhds 0) := by
      simpa using log_div_id_tendsto_zero.const_mul κ
    have hmem := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmem] with L hL
    rw [Real.dist_eq, sub_zero] at hL
    have : κ * Real.log L / L = κ * (Real.log L / L) := by ring
    rw [this]
    exact hL.le
  have h_log2 : ∀ᶠ L : ℝ in atTop, |(Real.log L) ^ 2 / L| ≤ 1 := by
    have hmem := log_sq_div_id_tendsto_zero.eventually
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hmem] with L hL
    rw [Real.dist_eq, sub_zero] at hL
    exact hL.le
  have h_log3 : ∀ᶠ L : ℝ in atTop, |(Real.log L) ^ 3 / L ^ 2| ≤ 1 := by
    have hmem := log_cube_div_sq_tendsto_zero.eventually
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hmem] with L hL
    rw [Real.dist_eq, sub_zero] at hL
    exact hL.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 / (8 * h) + 2 + 2 * h / 3 + (3 * κ ^ 2 + |κ| ^ 3) / (3 * h ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_log_small, h_log2, h_log3] with L hL1 hls hl2 hl3
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hM_bounds : L / 2 ≤ L - κ * Real.log L ∧ L - κ * Real.log L ≤ (3 / 2 : ℝ) * L := by
    have habs : |κ * Real.log L| ≤ L / 2 := by
      rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos] at hls
      linarith
    have h1 := abs_le.mp habs
    constructor <;> linarith
  set M := L - κ * Real.log L with hM_def
  have hM_pos : 0 < M := by linarith
  set K := Nat.floor (M / h) + 1 with hK_def
  have hsum := gravCapSumInf_eq_shell_sum hh hM_pos
  dsimp only at hsum
  rw [← hM_def, ← hK_def] at hsum
  set δ := (K : ℝ) - M / h with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def, hK_def]
    push_cast
    linarith [Nat.lt_floor_add_one (M / h)]
  have hδ_le : δ ≤ 1 := by
    rw [hδ_def, hK_def]
    push_cast
    linarith [Nat.floor_le (div_nonneg hM_pos.le hh.le)]
  have hK_eq : (K : ℝ) = M / h + δ := by linarith
  have hdiff1 : gravCapSumInf L h κ - M ^ 3 / (3 * h ^ 2) =
      M ^ 2 / (2 * h) + (δ + 1 / 6 - δ ^ 2) * M + h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6 := by
    rw [hsum, hK_eq]
    field_simp [hh.ne']
    ring
  have hdiff2 : M ^ 3 / (3 * h ^ 2) - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2) =
      (3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2) := by
    rw [hM_def]
    field_simp [hh.ne']
    ring
  have htotal : gravCapSumInf L h κ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2) =
      (M ^ 2 / (2 * h) + (δ + 1 / 6 - δ ^ 2) * M + h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6) +
      (3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2) := by
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L), htotal]
  have hb1 : |M ^ 2 / (2 * h)| ≤ (9 / (8 * h)) * L ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hM2 : M ^ 2 ≤ (9 / 4 : ℝ) * L ^ 2 := by
      have hsq1 : M ^ 2 ≤ ((3 / 2 : ℝ) * L) ^ 2 :=
        pow_le_pow_left₀ hM_pos.le hM_bounds.2 2
      linarith
    have h2h : 0 < 2 * h := by positivity
    rw [div_le_iff₀ h2h]
    have : (9 / (8 * h)) * L ^ 2 * (2 * h) = (9 / 4 : ℝ) * L ^ 2 := by field_simp [hh.ne']; ring
    linarith
  have hδ2_le : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le
  have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le
  have hδ3_nn : 0 ≤ δ ^ 3 := pow_nonneg hδ_pos.le 3
  have hb2 : |(δ + 1 / 6 - δ ^ 2) * M| ≤ 2 * L ^ 2 := by
    rw [abs_mul, abs_of_pos hM_pos]
    have hc : |δ + 1 / 6 - δ ^ 2| ≤ 4 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLpos.le hL1
    have hML : M ≤ (3 / 2 : ℝ) * L ^ 2 := by linarith [hM_bounds.2, hLL]
    calc |δ + 1 / 6 - δ ^ 2| * M ≤ (4 / 3 : ℝ) * ((3 / 2 : ℝ) * L ^ 2) :=
          mul_le_mul hc hML hM_pos.le (by norm_num)
      _ = 2 * L ^ 2 := by ring
  have hb3 : |h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6| ≤ (2 * h / 3) * L ^ 2 := by
    have hc : |3 * δ ^ 2 + δ - 4 * δ ^ 3| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1L : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    calc h * |3 * δ ^ 2 + δ - 4 * δ ^ 3| / 6 ≤ h * 4 / 6 := by linarith [mul_le_mul_of_nonneg_left hc hh.le]
      _ = (2 * h / 3) * 1 := by ring
      _ ≤ (2 * h / 3) * L ^ 2 := mul_le_mul_of_nonneg_left h1L (by positivity)
  have hb4 : |(3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| ≤
      ((3 * κ ^ 2 + |κ| ^ 3) / (3 * h ^ 2)) * L ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * h ^ 2)]
    have hnum1 : |3 * κ ^ 2 * L * (Real.log L) ^ 2| ≤ 3 * κ ^ 2 * L ^ 2 := by
      have hlog2L : |(Real.log L) ^ 2| ≤ L := by
        rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos] at hl2
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * κ ^ 2 * L)]
      calc 3 * κ ^ 2 * L * |(Real.log L) ^ 2|
          ≤ 3 * κ ^ 2 * L * L := mul_le_mul_of_nonneg_left hlog2L (by positivity)
        _ = 3 * κ ^ 2 * L ^ 2 := by ring
    have hnum2 : |κ ^ 3 * (Real.log L) ^ 3| ≤ |κ| ^ 3 * L ^ 2 := by
      have hlog3L : |(Real.log L) ^ 3| ≤ L ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < L ^ 2), div_le_iff₀ (by positivity)] at hl3
        linarith
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left hlog3L (pow_nonneg (abs_nonneg κ) 3)
    have htri : |3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3| ≤
        (3 * κ ^ 2 + |κ| ^ 3) * L ^ 2 := by
      calc |3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3|
          ≤ |3 * κ ^ 2 * L * (Real.log L) ^ 2| + |κ ^ 3 * (Real.log L) ^ 3| := abs_sub _ _
        _ ≤ 3 * κ ^ 2 * L ^ 2 + |κ| ^ 3 * L ^ 2 := add_le_add hnum1 hnum2
        _ = (3 * κ ^ 2 + |κ| ^ 3) * L ^ 2 := by ring
    rw [div_le_iff₀ (by positivity : 0 < 3 * h ^ 2)]
    have : ((3 * κ ^ 2 + |κ| ^ 3) / (3 * h ^ 2)) * L ^ 2 * (3 * h ^ 2) =
        (3 * κ ^ 2 + |κ| ^ 3) * L ^ 2 := by field_simp [hh.ne']
    linarith
  have htri_all :
      |(M ^ 2 / (2 * h) + (δ + 1 / 6 - δ ^ 2) * M + h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6) +
        (3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| ≤
      |M ^ 2 / (2 * h)| + |(δ + 1 / 6 - δ ^ 2) * M| + |h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6| +
        |(3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| := by
    calc _ ≤ |M ^ 2 / (2 * h) + (δ + 1 / 6 - δ ^ 2) * M + h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6| +
              |(3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| :=
          abs_add_le _ _
      _ ≤ (|M ^ 2 / (2 * h) + (δ + 1 / 6 - δ ^ 2) * M| + |h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6|) +
              |(3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|M ^ 2 / (2 * h)| + |(δ + 1 / 6 - δ ^ 2) * M| + |h * (3 * δ ^ 2 + δ - 4 * δ ^ 3) / 6|) +
              |(3 * κ ^ 2 * L * (Real.log L) ^ 2 - κ ^ 3 * (Real.log L) ^ 3) / (3 * h ^ 2)| := by
          gcongr; exact abs_add_le _ _
  linarith

private lemma gravCapSumR_shell_bounds {r : ℕ} {L h κ : ℝ} (hh : 0 < h)
    (hM : 0 < L - κ * Real.log L) :
    let M := L - κ * Real.log L
    let K := Nat.floor (M / h) + 1
    let N := min (Nat.sqrt r) K
    M * (N : ℝ) ^ 2 - h * (4 * (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 - (N : ℝ)) / 6 ≤
      gravCapSumR r L h κ ∧
    gravCapSumR r L h κ ≤
      M * (N : ℝ) ^ 2 - h * (4 * (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 - (N : ℝ)) / 6 +
        ((2 * N + 1 : ℕ) : ℝ) * M := by
  intro M K N
  have hN_le_K : N ≤ K := min_le_right _ _
  have hNsq_le_r : N ^ 2 ≤ r := by
    have h1 : N ≤ Nat.sqrt r := min_le_left _ _
    have h2 : N * N ≤ r := Nat.le_sqrt.mp h1
    simpa [sq] using h2
  have hshell_eq : ∑ j ∈ Finset.range (N ^ 2), gravTerm L h κ (harmDeg j) =
      M * (N : ℝ) ^ 2 - h * (4 * (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 - (N : ℝ)) / 6 := by
    rw [sum_range_sq_harmDeg]
    have hpos : ∀ l ∈ Finset.range N, gravTerm L h κ l = M - h * (l : ℝ) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hl_le : l ≤ Nat.floor (M / h) := Nat.lt_succ_iff.mp (lt_of_lt_of_le hl hN_le_K)
      have h1 : (l : ℝ) ≤ M / h :=
        le_trans (by exact_mod_cast hl_le) (Nat.floor_le (div_nonneg hM.le hh.le))
      have h2 : h * (l : ℝ) ≤ M := by
        have := (le_div_iff₀ hh).mp h1
        linarith
      exact gravTerm_eq_sub h2
    rw [Finset.sum_congr rfl (fun l hl => by rw [hpos l hl])]
    exact sum_shell_linear M h N
  constructor
  · rw [← hshell_eq]
    unfold gravCapSumR
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNsq_le_r)
      (fun j _ _ => gravTerm_nonneg L h κ (harmDeg j))
  · by_cases hNK : N = K
    · have hzero : ∀ j ∈ Finset.range r, j ∉ Finset.range (N ^ 2) →
          gravTerm L h κ (harmDeg j) = 0 := by
        intro j _ hj
        rw [Finset.mem_range, not_lt, hNK] at hj
        have hK_le : K ≤ harmDeg j := by
          unfold harmDeg; rw [Nat.le_sqrt]; simpa [sq] using hj
        have hM_lt : M / h < (K : ℝ) := by
          dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (M / h)
        have hM_le : M ≤ h * (harmDeg j : ℝ) := by
          have hKr : (K : ℝ) ≤ (harmDeg j : ℝ) := by exact_mod_cast hK_le
          have h1 : M < (K : ℝ) * h := (div_lt_iff₀ hh).mp hM_lt
          nlinarith
        exact gravTerm_eq_zero hM_le
      have heq : gravCapSumR r L h κ = ∑ j ∈ Finset.range (N ^ 2), gravTerm L h κ (harmDeg j) := by
        unfold gravCapSumR
        symm
        exact Finset.sum_subset (Finset.range_mono hNsq_le_r) hzero
      rw [heq, hshell_eq]
      have hnonneg : 0 ≤ ((2 * N + 1 : ℕ) : ℝ) * M := by positivity
      linarith
    · have hN_lt_K : N < K := lt_of_le_of_ne hN_le_K hNK
      have hN_eq : N = Nat.sqrt r := by
        rcases min_cases (Nat.sqrt r) K with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exact absurd h2 hNK
      have hr_lt : r < (N + 1) ^ 2 := by
        rw [hN_eq]
        have := Nat.lt_succ_sqrt r
        nlinarith
      have hle_succ : gravCapSumR r L h κ ≤
          ∑ j ∈ Finset.range ((N + 1) ^ 2), gravTerm L h κ (harmDeg j) := by
        unfold gravCapSumR
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le)
          (fun j _ _ => gravTerm_nonneg L h κ (harmDeg j))
      have hsplit : ∑ j ∈ Finset.range ((N + 1) ^ 2), gravTerm L h κ (harmDeg j) =
          (∑ j ∈ Finset.range (N ^ 2), gravTerm L h κ (harmDeg j)) +
            ((2 * N + 1 : ℕ) : ℝ) * gravTerm L h κ N := by
        rw [sum_range_sq_harmDeg, Finset.sum_range_succ, ← sum_range_sq_harmDeg]
      have hterm_le : gravTerm L h κ N ≤ M := by
        unfold gravTerm
        apply max_le hM.le
        have : 0 ≤ h * (N : ℝ) := by positivity
        linarith
      rw [hsplit, hshell_eq] at hle_succ
      have hnonneg : (0 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by positivity
      nlinarith

private lemma gravCapSumInf_div_lead_tendsto {h : ℝ} (hh : 0 < h) (κ : ℝ) :
    Tendsto (fun L : ℝ => gravCapSumInf L h κ / (L ^ 3 / (3 * h ^ 2))) atTop (nhds 1) := by
  have hO := thm_6_2_gravity_two_term_asymptotics_proved hh κ
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  have hrem : Tendsto (fun L : ℝ =>
      (gravCapSumInf L h κ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2)) /
        (L ^ 3 / (3 * h ^ 2))) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun L : ℝ => C * (3 * h ^ 2) / L) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact h1)
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with L hCL hL
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < L ^ 3 / (3 * h ^ 2))]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L)] at hCL
    have hC0 : 0 ≤ C := by
      have : 0 ≤ C * L ^ 2 := le_trans (abs_nonneg _) hCL
      nlinarith [sq_pos_of_pos hL]
    calc |gravCapSumInf L h κ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2)| /
            (L ^ 3 / (3 * h ^ 2))
        ≤ (C * L ^ 2) / (L ^ 3 / (3 * h ^ 2)) :=
          div_le_div_of_nonneg_right hCL (by positivity)
      _ = C * (3 * h ^ 2) / L := by field_simp [hL.ne', hh.ne']
  have hlog : Tendsto (fun L : ℝ =>
      (κ * L ^ 2 * Real.log L / h ^ 2) / (L ^ 3 / (3 * h ^ 2))) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℝ => 3 * κ * (Real.log L / L)) atTop (nhds 0) := by
      simpa using log_div_id_tendsto_zero.const_mul (3 * κ)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    field_simp [hL.ne', hh.ne']
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).add (hrem.sub hlog)
  simp only [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hden : L ^ 3 / (3 * h ^ 2) ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma hasDerivAt_captureCurve {t : ℝ} (ht : 0 < t) :
    HasDerivAt captureCurve (3 - 3 * t ^ ((1 : ℝ) / 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * t ^ (((3 : ℝ) / 2) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h3 := h1.sub (h2.const_mul (2 : ℝ))
  have hval : 3 - 2 * (((3 : ℝ) / 2) * t ^ (((3 : ℝ) / 2) - 1)) = 3 - 3 * t ^ ((1 : ℝ) / 2) := by
    have hexp : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp]
    ring
  rw [hval] at h3
  exact h3

private lemma hasDerivAt_deriv_captureCurve {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 3 - 3 * x ^ ((1 : ℝ) / 2))
      (-(3 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2)) t := by
  have h1 : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 t := hasDerivAt_const t (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * t ^ (((1 : ℝ) / 2) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h3 := h1.sub (h2.const_mul (3 : ℝ))
  have hval : 0 - 3 * (((1 : ℝ) / 2) * t ^ (((1 : ℝ) / 2) - 1)) =
      -(3 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) := by
    have hexp : ((1 : ℝ) / 2) - 1 = -(1 : ℝ) / 2 := by norm_num
    rw [hexp]
    ring
  rw [hval] at h3
  exact h3

private lemma continuousOn_captureCurve : ContinuousOn captureCurve (Set.Icc 0 1) := by
  unfold captureCurve
  refine ContinuousOn.sub (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.mul ?_)
  exact Continuous.continuousOn (Real.continuous_rpow_const (by norm_num))

theorem thm_6_3_gravity_array_capture_fraction_proved :
    (∀ (h κ t : ℝ) (r : ℝ → ℕ), 0 < h → t ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun L : ℝ => min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) atTop (nhds t) →
      Tendsto (fun L : ℝ => gravCapSumR (r L) L h κ / gravCapSumInf L h κ)
        atTop (nhds (captureCurve t))) ∧
    (captureCurve 0 = 0 ∧ captureCurve (1 / 4) = 1 / 2 ∧ captureCurve 1 = 1) ∧
    StrictMonoOn captureCurve (Set.Icc 0 1) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) captureCurve ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t < captureCurve t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h κ t r hh ht hr
    have hM_div : Tendsto (fun L : ℝ => (L - κ * Real.log L) / L) atTop (nhds 1) := by
      have h1 : Tendsto (fun L : ℝ => (1 : ℝ) - κ * (Real.log L / L)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (log_div_id_tendsto_zero.const_mul κ)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      field_simp [hL.ne']
    have hK_div : Tendsto (fun L : ℝ =>
        ((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L) atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hM_div
        (by
          have h2 : Tendsto (fun L : ℝ => (L - κ * Real.log L) / L + h / L) atTop (nhds 1) := by
            simpa using hM_div.add (tendsto_const_nhds.div_atTop tendsto_id)
          exact h2) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ),
            hM_div.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hMp
        have hM_pos : 0 < L - κ * Real.log L := (div_pos_iff_of_pos_right hL).mp hMp
        push_cast
        have h1 : (L - κ * Real.log L) / h < ↑⌊(L - κ * Real.log L) / h⌋₊ + 1 :=
          Nat.lt_floor_add_one _
        have h2 : L - κ * Real.log L ≤ (↑⌊(L - κ * Real.log L) / h⌋₊ + 1) * h := by
          have := (div_lt_iff₀ hh).mp h1
          linarith
        exact div_le_div_of_nonneg_right h2 hL.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ),
            hM_div.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hMp
        have hM_pos : 0 < L - κ * Real.log L := (div_pos_iff_of_pos_right hL).mp hMp
        push_cast
        have h1 : (↑⌊(L - κ * Real.log L) / h⌋₊ : ℝ) ≤ (L - κ * Real.log L) / h :=
          Nat.floor_le (div_nonneg hM_pos.le hh.le)
        have h2 : (↑⌊(L - κ * Real.log L) / h⌋₊ + 1) * h ≤ (L - κ * Real.log L) + h := by
          have := (le_div_iff₀ hh).mp h1
          linarith
        calc ((↑⌊(L - κ * Real.log L) / h⌋₊ + 1) * h) / L
            ≤ ((L - κ * Real.log L) + h) / L := div_le_div_of_nonneg_right h2 hL.le
          _ = (L - κ * Real.log L) / L + h / L := add_div _ _ _
    -- Let u L = (min (Nat.sqrt (r L)) (K L) : ℝ) * h / L. Show u L → Real.sqrt t.
    set u : ℝ → ℝ := fun L =>
      ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) * h / L
    have hu_tend : Tendsto u atTop (nhds (Real.sqrt t)) := by
      have hsq_tend : Tendsto (fun L : ℝ => Real.sqrt (min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)))
          atTop (nhds (Real.sqrt t)) :=
        (Real.continuous_sqrt.tendsto t).comp hr
      have hu_lo : Tendsto (fun L : ℝ =>
          min (Real.sqrt (min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) - h / L)
              (((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L - h / L))
          atTop (nhds (Real.sqrt t)) := by
        have h1 : Tendsto (fun L : ℝ =>
            Real.sqrt (min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) - h / L)
            atTop (nhds (Real.sqrt t)) := by
          simpa using hsq_tend.sub (tendsto_const_nhds.div_atTop tendsto_id)
        have h2 : Tendsto (fun L : ℝ =>
            ((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L - h / L)
            atTop (nhds 1) := by
          simpa using hK_div.sub (tendsto_const_nhds.div_atTop tendsto_id)
        have hmin_eq : min (Real.sqrt t) 1 = Real.sqrt t :=
          min_eq_left (Real.sqrt_le_one.mpr ht.2)
        simpa [hmin_eq] using h1.min h2
      have hu_hi' : Tendsto (fun L : ℝ =>
          Real.sqrt (min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) +
            |((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L - 1|)
          atTop (nhds (Real.sqrt t)) := by
        have habs : Tendsto (fun L : ℝ =>
            |((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L - 1|)
            atTop (nhds 0) := by
          have := (hK_div.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
          simpa using this
        simpa using hsq_tend.add habs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu_lo hu_hi' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        have hmin_div :
            u L = min ((Nat.sqrt (r L) : ℝ) * h / L)
              (((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L) := by
          dsimp only [u]
          rw [Nat.cast_min, min_mul_of_nonneg _ _ hh.le, div_eq_mul_inv,
              min_mul_of_nonneg _ _ (inv_nonneg.mpr hL.le), ← div_eq_mul_inv, ← div_eq_mul_inv]
        rw [hmin_div]
        apply le_min
        · have h1 : Real.sqrt (min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) ≤
              Real.sqrt ((r L : ℝ) * h ^ 2 / L ^ 2) :=
            Real.sqrt_le_sqrt (min_le_right _ _)
          have h2 : Real.sqrt ((r L : ℝ) * h ^ 2 / L ^ 2) =
              Real.sqrt (r L : ℝ) * h / L := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_sq hh.le, Real.sqrt_sq hL.le]
          have h3 : Real.sqrt (r L : ℝ) ≤ (Nat.sqrt (r L) : ℝ) + 1 := by
            have hlt : (r L : ℝ) < ((Nat.sqrt (r L) : ℝ) + 1) ^ 2 := by
              have := Nat.lt_succ_sqrt (r L)
              exact_mod_cast (by nlinarith : r L < (Nat.sqrt (r L) + 1) ^ 2)
            exact (Real.sqrt_le_left (by positivity)).mpr hlt.le
          have h4 : Real.sqrt (r L : ℝ) * h / L - h / L ≤ (Nat.sqrt (r L) : ℝ) * h / L := by
            rw [← sub_div, div_le_div_iff_of_pos_right hL]
            nlinarith
          exact le_trans (min_le_left _ _) (by linarith)
        · have hsub : ((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L - h / L ≤
              ((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L := by
            have : 0 ≤ h / L := by positivity
            linarith
          exact le_trans (min_le_right _ _) hsub
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        have hmin_div :
            u L = min ((Nat.sqrt (r L) : ℝ) * h / L)
              (((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L) := by
          dsimp only [u]
          rw [Nat.cast_min, min_mul_of_nonneg _ _ hh.le, div_eq_mul_inv,
              min_mul_of_nonneg _ _ (inv_nonneg.mpr hL.le), ← div_eq_mul_inv, ← div_eq_mul_inv]
        rw [hmin_div]
        have hsq_le : (Nat.sqrt (r L) : ℝ) * h / L ≤ Real.sqrt ((r L : ℝ) * h ^ 2 / L ^ 2) := by
          have h1 : (Nat.sqrt (r L) : ℝ) ≤ Real.sqrt (r L : ℝ) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            exact_mod_cast (by simpa [sq] using Nat.sqrt_le (r L))
          have h2 : Real.sqrt ((r L : ℝ) * h ^ 2 / L ^ 2) =
              Real.sqrt (r L : ℝ) * h / L := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_sq hh.le, Real.sqrt_sq hL.le]
          rw [h2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hh.le) hL.le
        set k_val := ((Nat.floor ((L - κ * Real.log L) / h) + 1 : ℕ) : ℝ) * h / L
        have hk_le : k_val ≤ 1 + |k_val - 1| := by
          linarith [le_abs_self (k_val - 1)]
        by_cases hcase : (r L : ℝ) * h ^ 2 / L ^ 2 ≤ 1
        · rw [min_eq_right hcase]
          exact le_trans (min_le_left _ _) (le_trans hsq_le (by linarith [abs_nonneg (k_val - 1)]))
        · push Not at hcase
          rw [min_eq_left hcase.le, Real.sqrt_one]
          exact le_trans (min_le_right _ _) hk_le
    -- Now show gravCapSumR (r L) L h κ / (L^3 / (3 h^2)) → captureCurve t
    have hnum_tend : Tendsto (fun L : ℝ => gravCapSumR (r L) L h κ / (L ^ 3 / (3 * h ^ 2)))
        atTop (nhds (captureCurve t)) := by
      have hcap_eq : 3 * (1 : ℝ) * (Real.sqrt t) ^ 2 - 2 * (Real.sqrt t) ^ 3 = captureCurve t := by
        unfold captureCurve
        have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.1
        have h32 : (Real.sqrt t) ^ 3 = t ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
          norm_num
        rw [hsq, h32]
        ring
      have hmain : Tendsto (fun L : ℝ =>
          3 * ((L - κ * Real.log L) / L) * (u L) ^ 2 - 2 * (u L) ^ 3 +
            (3 / 2 : ℝ) * (h / L) * (u L) ^ 2 + (1 / 2 : ℝ) * (h / L) ^ 2 * (u L))
          atTop (nhds (captureCurve t)) := by
        have h1 := ((hM_div.const_mul (3 : ℝ)).mul (hu_tend.pow 2)).sub
          ((hu_tend.pow 3).const_mul (2 : ℝ))
        have h2 := ((tendsto_const_nhds.div_atTop tendsto_id (a := h)).const_mul (3 / 2 : ℝ)).mul
          (hu_tend.pow 2)
        have h3 := (((tendsto_const_nhds.div_atTop tendsto_id (a := h)).pow 2).const_mul
          (1 / 2 : ℝ)).mul hu_tend
        have htot := (h1.add h2).add h3
        simp only [zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at htot
        rw [hcap_eq] at htot
        exact htot
      have herr : Tendsto (fun L : ℝ =>
          (6 * (h / L) * (u L) + 3 * (h / L) ^ 2) * ((L - κ * Real.log L) / L))
          atTop (nhds 0) := by
        have h1 := ((tendsto_const_nhds.div_atTop tendsto_id (a := h)).const_mul (6 : ℝ)).mul
          hu_tend
        have h2 := ((tendsto_const_nhds.div_atTop tendsto_id (a := h)).pow 2).const_mul (3 : ℝ)
        have htot := (h1.add h2).mul hM_div
        simpa using htot
      have hmain_hi : Tendsto (fun L : ℝ =>
          (3 * ((L - κ * Real.log L) / L) * (u L) ^ 2 - 2 * (u L) ^ 3 +
            (3 / 2 : ℝ) * (h / L) * (u L) ^ 2 + (1 / 2 : ℝ) * (h / L) ^ 2 * (u L)) +
          (6 * (h / L) * (u L) + 3 * (h / L) ^ 2) * ((L - κ * Real.log L) / L))
          atTop (nhds (captureCurve t)) := by
        simpa using hmain.add herr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hmain_hi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ),
            hM_div.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hMp
        have hM_pos : 0 < L - κ * Real.log L := (div_pos_iff_of_pos_right hL).mp hMp
        have hb := (gravCapSumR_shell_bounds (r := r L) hh hM_pos).1
        have hden : 0 < L ^ 3 / (3 * h ^ 2) := by positivity
        have hident :
            ((L - κ * Real.log L) *
              ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 2 -
              h * (4 * ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 3 -
                3 * ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 2 -
                ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ)) / 6) /
              (L ^ 3 / (3 * h ^ 2)) =
            3 * ((L - κ * Real.log L) / L) * (u L) ^ 2 - 2 * (u L) ^ 3 +
              (3 / 2 : ℝ) * (h / L) * (u L) ^ 2 + (1 / 2 : ℝ) * (h / L) ^ 2 * (u L) := by
          have huL : u L = ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) * h / L := rfl
          rw [huL]
          field_simp [hL.ne', hh.ne']
          ring
        rw [← hident]
        exact div_le_div_of_nonneg_right hb hden.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ),
            hM_div.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hMp
        have hM_pos : 0 < L - κ * Real.log L := (div_pos_iff_of_pos_right hL).mp hMp
        have hb := (gravCapSumR_shell_bounds (r := r L) hh hM_pos).2
        have hden : 0 < L ^ 3 / (3 * h ^ 2) := by positivity
        have hident :
            ((L - κ * Real.log L) *
              ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 2 -
              h * (4 * ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 3 -
                3 * ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) ^ 2 -
                ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ)) / 6 +
              ((2 * min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) + 1 : ℕ) : ℝ) *
                (L - κ * Real.log L)) /
              (L ^ 3 / (3 * h ^ 2)) =
            (3 * ((L - κ * Real.log L) / L) * (u L) ^ 2 - 2 * (u L) ^ 3 +
              (3 / 2 : ℝ) * (h / L) * (u L) ^ 2 + (1 / 2 : ℝ) * (h / L) ^ 2 * (u L)) +
            (6 * (h / L) * (u L) + 3 * (h / L) ^ 2) * ((L - κ * Real.log L) / L) := by
          have huL : u L = ((min (Nat.sqrt (r L)) (Nat.floor ((L - κ * Real.log L) / h) + 1) : ℕ) : ℝ) * h / L := rfl
          rw [huL]
          push_cast
          field_simp [hL.ne', hh.ne']
          ring
        rw [← hident]
        exact div_le_div_of_nonneg_right hb hden.le
    have hdiv := hnum_tend.div (gravCapSumInf_div_lead_tendsto hh κ) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hden : L ^ 3 / (3 * h ^ 2) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hden _ _
  · refine ⟨?_, ?_, ?_⟩
    · unfold captureCurve
      rw [Real.zero_rpow (by norm_num)]
      ring
    · unfold captureCurve
      have h14 : (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 8 := by
        have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      rw [h14]
      ring
    · unfold captureCurve
      rw [Real.one_rpow]
      ring
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_captureCurve
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_captureCurve hx.1).deriv]
    have hlt : x ^ ((1 : ℝ) / 2) < 1 := by
      have := Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num : (0 : ℝ) < 1 / 2)
      simpa using this
    linarith
  · apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) continuousOn_captureCurve
    intro x hx
    rw [interior_Icc] at hx
    have hderiv_eq : deriv captureCurve =ᶠ[nhds x] (fun y : ℝ => 3 - 3 * y ^ ((1 : ℝ) / 2)) := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      exact (hasDerivAt_captureCurve hy).deriv
    change deriv (deriv captureCurve) x < 0
    rw [hderiv_eq.deriv_eq, (hasDerivAt_deriv_captureCurve hx.1).deriv]
    have hpos : 0 < x ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hx.1 _
    linarith
  · intro t ht
    unfold captureCurve
    have h12 : t ^ ((3 : ℝ) / 2) = t * t ^ ((1 : ℝ) / 2) := by
      conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add ht.1,
        Real.rpow_one]
    have hlt : t ^ ((1 : ℝ) / 2) < 1 := by
      have := Real.rpow_lt_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) < 1 / 2)
      simpa using this
    rw [h12]
    nlinarith [ht.1]

theorem thm_6_4_variance_equalization_jensen_proved {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {x p : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) :
    (∀ i, (1 + x i * p i) / (1 + x i / (N : ℝ)) ≤ 1 + (N : ℝ) * p i) ∧
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, Real.log (1 + (N : ℝ) * p i) ≤
      ((N : ℝ) / 2) * Real.log (1 + ∑ i ∈ Finset.range m, p i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor
  · intro i
    have hden : 0 < 1 + x i / (N : ℝ) := by
      have := div_nonneg (hx i) hNpos.le
      linarith
    rw [div_le_iff₀ hden]
    have hmul : (1 + (N : ℝ) * p i) * (1 + x i / (N : ℝ)) - (1 + x i * p i) =
        x i / (N : ℝ) + (N : ℝ) * p i := by
      field_simp [hNpos.ne']
      ring
    have hnn : 0 ≤ x i / (N : ℝ) + (N : ℝ) * p i :=
      add_nonneg (div_nonneg (hx i) hNpos.le) (mul_nonneg hNpos.le (hp i))
    linarith
  · let q : ℕ → ℝ := fun i => if i < m then p i else 0
    have hq_nonneg : ∀ i, 0 ≤ q i := by
      intro i
      dsimp only [q]
      split_ifs
      · exact hp i
      · exact le_rfl
    have hsum_log : ∑ i ∈ Finset.range m, Real.log (1 + (N : ℝ) * p i) =
        ∑ i ∈ Finset.range N, Real.log (1 + (N : ℝ) * q i) := by
      symm
      calc ∑ i ∈ Finset.range N, Real.log (1 + (N : ℝ) * q i)
          = ∑ i ∈ Finset.range m, Real.log (1 + (N : ℝ) * q i) := by
              symm
              exact Finset.sum_subset (Finset.range_mono hm) (fun i _ hi => by
                rw [Finset.mem_range] at hi
                simp [q, hi])
        _ = ∑ i ∈ Finset.range m, Real.log (1 + (N : ℝ) * p i) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              simp [q, hi]
    have hsum_q : ∑ i ∈ Finset.range N, q i = ∑ i ∈ Finset.range m, p i := by
      calc ∑ i ∈ Finset.range N, q i
          = ∑ i ∈ Finset.range m, q i := by
              symm
              exact Finset.sum_subset (Finset.range_mono hm) (fun i _ hi => by
                rw [Finset.mem_range] at hi
                simp [q, hi])
        _ = ∑ i ∈ Finset.range m, p i := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              simp [q, hi]
    set S : ℝ := 1 + ∑ i ∈ Finset.range m, p i
    have hSpos : 0 < S := by
      have : 0 ≤ ∑ i ∈ Finset.range m, p i := Finset.sum_nonneg (fun i _ => hp i)
      linarith
    have hterm_le : ∀ i ∈ Finset.range N,
        Real.log (1 + (N : ℝ) * q i) - Real.log S ≤ (1 + (N : ℝ) * q i) / S - 1 := by
      intro i _
      have harg_pos : 0 < 1 + (N : ℝ) * q i := by
        have := mul_nonneg hNpos.le (hq_nonneg i)
        linarith
      rw [← Real.log_div harg_pos.ne' hSpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos harg_pos hSpos)
    have hsum_ineq := Finset.sum_le_sum hterm_le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_q] at hsum_ineq
    have hnum_eq : ((N : ℝ) + (N : ℝ) * ∑ i ∈ Finset.range m, p i) / S - (N : ℝ) = 0 := by
      have hfac : (N : ℝ) + (N : ℝ) * ∑ i ∈ Finset.range m, p i = (N : ℝ) * S := by
        dsimp only [S]
        ring
      rw [hfac, mul_div_cancel_right₀ _ hSpos.ne', sub_self]
    rw [hnum_eq, sub_nonpos] at hsum_ineq
    rw [hsum_log]
    linarith

theorem prop_6_1_binary_protocol_ceiling_proved :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, binaryEntropy p ≤ 1) ∧
    (binaryEntropy (1 / 2) = 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, binaryEntropy p = 1 → p = 1 / 2) ∧
    (∀ (a₀ a₁ v I p : ℝ) (n₀ : ℕ), 1 ≤ n₀ → 0 < v → p ∈ Set.Icc (0 : ℝ) 1 →
      let μ := (a₀ + a₁) / 2
      let Δ := |a₁ - a₀|
      ((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2 = Δ ^ 2 / 4 ∧
      (((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2) / (v / (n₀ : ℝ)) = (n₀ : ℝ) * Δ ^ 2 / (4 * v) ∧
      (I ≤ binaryEntropy p →
        I ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + (((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2) / (v / (n₀ : ℝ))) →
        I ≤ min 1 ((1 / 2 : ℝ) * Real.logb 2 (1 + (n₀ : ℝ) * Δ ^ 2 / (4 * v))))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH_le : ∀ p ∈ Set.Icc (0 : ℝ) 1, binaryEntropy p ≤ 1 := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · unfold binaryEntropy
      simp
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · unfold binaryEntropy
        simp
      · have h1p : 0 < 1 - p := by linarith
        have hident : (binaryEntropy p - 1) * Real.log 2 =
            p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) := by
          unfold binaryEntropy Real.logb
          rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
              Real.log_mul two_ne_zero hp0.ne',
              Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
              Real.log_mul two_ne_zero h1p.ne']
          field_simp [hlog2.ne']
          ring
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
        have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
        have hsum : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
          have ha := mul_le_mul_of_nonneg_left h1 hp0.le
          have hb := mul_le_mul_of_nonneg_left h2 h1p.le
          have hcancel : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
            field_simp [hp0.ne', h1p.ne']
            ring
          linarith
        have : (binaryEntropy p - 1) * Real.log 2 ≤ 0 := by linarith
        nlinarith
  have hH_half : binaryEntropy (1 / 2) = 1 := by
    unfold binaryEntropy Real.logb
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    field_simp [hlog2.ne']
    ring
  refine ⟨hH_le, hH_half, ?_, ?_⟩
  · intro p hp hEq
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · unfold binaryEntropy at hEq; simp at hEq
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · unfold binaryEntropy at hEq; simp at hEq
      · by_contra hne
        have h1p : 0 < 1 - p := by linarith
        have hne1 : 1 / (2 * p) ≠ 1 := by
          intro h1
          have : 2 * p = 1 := by
            have := (div_eq_one_iff_eq (show (2 : ℝ) * p ≠ 0 by positivity)).mp h1
            linarith
          exact hne (by linarith)
        have hident : (binaryEntropy p - 1) * Real.log 2 =
            p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) := by
          unfold binaryEntropy Real.logb
          rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
              Real.log_mul two_ne_zero hp0.ne',
              Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
              Real.log_mul two_ne_zero h1p.ne']
          field_simp [hlog2.ne']
          ring
        have h1 := Real.log_lt_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity) hne1
        have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
        have ha := mul_lt_mul_of_pos_left h1 hp0
        have hb := mul_le_mul_of_nonneg_left h2 h1p.le
        have hcancel : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
          field_simp [hp0.ne', h1p.ne']
          ring
        have hlt : (binaryEntropy p - 1) * Real.log 2 < 0 := by linarith
        rw [hEq, sub_self, zero_mul] at hlt
        exact lt_irrefl 0 hlt
  · intro a₀ a₁ v I p n₀ hn₀ hv hp
    dsimp only
    have hΔsq : |a₁ - a₀| ^ 2 = (a₁ - a₀) ^ 2 := sq_abs (a₁ - a₀)
    have h1 : ((a₀ - (a₀ + a₁) / 2) ^ 2 + (a₁ - (a₀ + a₁) / 2) ^ 2) / 2 = |a₁ - a₀| ^ 2 / 4 := by
      rw [hΔsq]
      ring
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
    have h2 : (((a₀ - (a₀ + a₁) / 2) ^ 2 + (a₁ - (a₀ + a₁) / 2) ^ 2) / 2) / (v / (n₀ : ℝ)) =
        (n₀ : ℝ) * |a₁ - a₀| ^ 2 / (4 * v) := by
      rw [h1]
      field_simp [hv.ne', hn₀_pos.ne']
    refine ⟨h1, h2, ?_⟩
    intro hI1 hI2
    rw [h2] at hI2
    exact le_min (hI1.trans (hH_le p hp)) hI2

end MaxwellCapacity
