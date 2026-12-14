/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

public section

namespace MaxwellCapacity

open Filter MeasureTheory
open scoped BigOperators Topology

/-! ### Shared `svCount` Helpers for Theorems 3.1 and 3.2 -/

private lemma svCount_antitone_spec {s : ℕ → ℝ} (hs_anti : Antitone s)
    (hs_tend : Tendsto s atTop (nhds 0)) (t : ℝ) :
    (∀ n < svCount s t, Real.exp (-t) < s n) ∧
    (∀ n, svCount s t ≤ n → s n ≤ Real.exp (-t)) := by
  have hfin : {n : ℕ | Real.exp (-t) < s n}.Finite := by
    have hev : ∀ᶠ n in atTop, s n < Real.exp (-t) :=
      hs_tend.eventually (gt_mem_nhds (Real.exp_pos (-t)))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra hge
    linarith [hN n (not_lt.mp hge), (show Real.exp (-t) < s n from hn)]
  have hdown : ∀ m n : ℕ, m ≤ n → n ∈ {k : ℕ | Real.exp (-t) < s k} →
      m ∈ {k : ℕ | Real.exp (-t) < s k} := fun m n hmn hn => lt_of_lt_of_le hn (hs_anti hmn)
  by_cases hne : {n : ℕ | Real.exp (-t) < s n}.Nonempty
  · let S := hfin.toFinset
    have hcard : S.card = svCount s t := by
      dsimp [svCount, S]
      rw [Set.ncard_eq_toFinset_card _ hfin]
    have hS_eq : S = Finset.range S.card := by
      have hsub : Finset.range S.card ⊆ S := by
        intro k hk
        rw [Finset.mem_range] at hk
        by_contra hkS
        have hS_sub : S ⊆ Finset.range k := by
          intro m hm
          rw [Finset.mem_range]
          by_contra hmk
          have hm' : m ∈ {n : ℕ | Real.exp (-t) < s n} := (hfin.mem_toFinset).mp hm
          exact hkS ((hfin.mem_toFinset).mpr (hdown k m (not_lt.mp hmk) hm'))
        have hle := Finset.card_le_card hS_sub
        rw [Finset.card_range] at hle
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
    constructor
    · intro n hn
      rw [← hcard] at hn
      have hmem : n ∈ S := hS_eq ▸ Finset.mem_range.mpr hn
      exact (hfin.mem_toFinset).mp hmem
    · intro n hn
      rw [← hcard] at hn
      by_contra hlt
      have hmem : n ∈ S := (hfin.mem_toFinset).mpr (not_le.mp hlt)
      rw [hS_eq, Finset.mem_range] at hmem
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : svCount s t = 0 := by simp [svCount, hne]
    rw [hzero]
    refine ⟨fun n hn => by omega, fun n _ => ?_⟩
    by_contra hlt
    exact (hne ▸ (not_le.mp hlt) : n ∈ (∅ : Set ℕ))

private lemma lt_svCount_iff_neg_log_lt {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n)
    (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0)) (n : ℕ) (t : ℝ) :
    n < svCount s t ↔ -Real.log (s n) < t := by
  have hspec := svCount_antitone_spec hs_anti hs_tend t
  constructor
  · intro hn
    have h1 := hspec.1 n hn
    have h2 := Real.log_lt_log (Real.exp_pos (-t)) h1
    rw [Real.log_exp] at h2
    linarith
  · intro hlt
    by_contra hge
    have h1 := hspec.2 n (not_lt.mp hge)
    have h2 := Real.log_le_log (hs_pos n) h1
    rw [Real.log_exp] at h2
    linarith

private lemma svCount_le_iff_le_neg_log {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n)
    (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0)) (n : ℕ) (t : ℝ) :
    svCount s t ≤ n ↔ t ≤ -Real.log (s n) := by
  rw [← not_lt, ← not_lt, lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend]

private lemma svCount_mono_of_tendsto {s : ℕ → ℝ} (hs_tend : Tendsto s atTop (nhds 0))
    {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : svCount s t₁ ≤ svCount s t₂ := by
  have hfin : {n : ℕ | Real.exp (-t₂) < s n}.Finite := by
    have hev := hs_tend.eventually (gt_mem_nhds (Real.exp_pos (-t₂)))
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    exact (Set.finite_lt_nat N).subset fun n hn => by
      by_contra hge; linarith [hN n (not_lt.mp hge), (show Real.exp (-t₂) < s n from hn)]
  exact Set.ncard_le_ncard (fun n hn => lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hn) hfin

/-! ### Theorem 3.1: Root-Index Slope Equivalence with Quadratic Counting -/

theorem thm_3_1_slope_iff_count_proved {s : ℕ → ℝ} {c : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds c) ↔
      Tendsto (fun t : ℝ => (svCount s t : ℝ) / t ^ 2) atTop (nhds (1 / c ^ 2)) := by
  constructor
  · intro hslope
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun x : ℝ => 1 / x ^ 2) c :=
      continuousAt_const.div ((continuous_pow 2).continuousAt) (by positivity)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hcont (ε / 2) (by linarith)
    let δ : ℝ := min (δ₀ / 2) (c / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hc_lo : 0 < c - δ := by have : δ ≤ c / 2 := min_le_right _ _; linarith
    have hc_hi : 0 < c + δ := by linarith
    have hup_c : 1 / (c - δ) ^ 2 < 1 / c ^ 2 + ε / 2 := by
      have hdist : dist (c - δ) c < δ₀ := by
        rw [Real.dist_eq, show c - δ - c = -δ by ring, abs_neg, abs_of_pos hδ]
        have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith
      have h := hδ₀_spec hdist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hlo_c : 1 / c ^ 2 - ε / 2 < 1 / (c + δ) ^ 2 := by
      have hdist : dist (c + δ) c < δ₀ := by
        rw [Real.dist_eq, show c + δ - c = δ by ring, abs_of_pos hδ]
        have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith
      have h := hδ₀_spec hdist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    rw [Metric.tendsto_atTop] at hslope
    obtain ⟨N₀, hN₀⟩ := hslope δ hδ
    have hbound : ∀ n : ℕ, N₀ ≤ n →
        (c - δ) * Real.sqrt ((n + 1 : ℕ) : ℝ) < -Real.log (s n) ∧
        -Real.log (s n) < (c + δ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have h := hN₀ n hn
      rw [Real.dist_eq, abs_lt] at h
      have hsq : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      constructor
      · have h1 : c - δ < (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by linarith
        rwa [lt_div_iff₀ hsq] at h1
      · have h2 : (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ) < c + δ := by linarith
        rwa [div_lt_iff₀ hsq] at h2
    let T₀ : ℝ := max 1 (max ((c + δ) * Real.sqrt ((N₀ + 2 : ℕ) : ℝ))
      (max (Real.sqrt (2 * ((N₀ + 2 : ℕ) : ℝ) / ε)) (Real.sqrt (4 / ε))))
    refine ⟨T₀, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_N0 : (c + δ) * Real.sqrt ((N₀ + 2 : ℕ) : ℝ) ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    have ht_eps1 : Real.sqrt (2 * ((N₀ + 2 : ℕ) : ℝ) / ε) ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
    have ht_eps2 : Real.sqrt (4 / ε) ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
    have ht2_pos : 0 < t ^ 2 := by positivity
    have hupper : (svCount s t : ℝ) / t ^ 2 < 1 / c ^ 2 + ε := by
      let m : ℕ := max N₀ (Nat.ceil ((t / (c - δ)) ^ 2))
      have hle_m : svCount s t ≤ m := by
        rw [svCount_le_iff_le_neg_log hs_pos hs_anti hs_tend]
        have hm1 : N₀ ≤ m := le_max_left _ _
        have hm2 : (t / (c - δ)) ^ 2 ≤ (m : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right N₀ _)
        have hsqrt_ge : t / (c - δ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_sq (show 0 ≤ t / (c - δ) by positivity)]
          apply Real.sqrt_le_sqrt
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          linarith
        have hb := (hbound m hm1).1
        have hmul : t ≤ (c - δ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hc_lo)
          rwa [mul_div_cancel₀ _ (ne_of_gt hc_lo)] at this
        linarith
      have hm_real : (m : ℝ) ≤ (N₀ : ℝ) + (t / (c - δ)) ^ 2 + 1 := by
        have hceil : (Nat.ceil ((t / (c - δ)) ^ 2) : ℝ) < (t / (c - δ)) ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hmax : (m : ℝ) ≤ (N₀ : ℝ) + (Nat.ceil ((t / (c - δ)) ^ 2) : ℝ) := by
          dsimp [m]
          by_cases h : N₀ ≤ Nat.ceil ((t / (c - δ)) ^ 2)
          · rw [max_eq_right h]; linarith [Nat.cast_nonneg (α := ℝ) N₀]
          · rw [max_eq_left (le_of_not_ge h)]
            linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((t / (c - δ)) ^ 2))]
        linarith
      have hdiv : (svCount s t : ℝ) / t ^ 2 ≤ ((N₀ : ℝ) + 1) / t ^ 2 + 1 / (c - δ) ^ 2 := by
        have h1 : (svCount s t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle_m
        rw [div_le_iff₀ ht2_pos]
        have : (((N₀ : ℝ) + 1) / t ^ 2 + 1 / (c - δ) ^ 2) * t ^ 2 =
            (N₀ : ℝ) + 1 + (t / (c - δ)) ^ 2 := by
          rw [div_pow]; field_simp [ne_of_gt ht2_pos, ne_of_gt hc_lo]
        linarith
      have htail : ((N₀ : ℝ) + 1) / t ^ 2 < ε / 2 := by
        have hsq : 2 * ((N₀ + 2 : ℕ) : ℝ) / ε ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_eps1 2
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [div_lt_iff₀ ht2_pos]
        have hN2 : (N₀ : ℝ) + 1 < ((N₀ + 2 : ℕ) : ℝ) := by push_cast; linarith
        have h3 : 2 * ((N₀ + 2 : ℕ) : ℝ) ≤ t ^ 2 * ε := (div_le_iff₀ hε).mp hsq
        linarith
      linarith
    have hlower : 1 / c ^ 2 - ε < (svCount s t : ℝ) / t ^ 2 := by
      let k : ℕ := Nat.floor ((t / (c + δ)) ^ 2)
      have hk_ge : N₀ + 2 ≤ k := by
        apply Nat.le_floor
        have h1 : Real.sqrt ((N₀ + 2 : ℕ) : ℝ) ≤ t / (c + δ) :=
          (le_div_iff₀ hc_hi).mpr (by linarith)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      let n : ℕ := k - 1
      have hn_N0 : N₀ ≤ n := by omega
      have hn1 : n + 1 = k := by omega
      have hlt_sv : n < svCount s t := by
        rw [lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend]
        have hb := (hbound n hn_N0).2
        have hk_le : (k : ℝ) ≤ (t / (c + δ)) ^ 2 := Nat.floor_le (by positivity)
        have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ t / (c + δ) := by
          rw [hn1, ← Real.sqrt_sq (show 0 ≤ t / (c + δ) by positivity)]
          exact Real.sqrt_le_sqrt hk_le
        have hmul : (c + δ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ t := by
          have := mul_le_mul_of_nonneg_left hsq (le_of_lt hc_hi)
          rwa [mul_div_cancel₀ _ (ne_of_gt hc_hi)] at this
        linarith
      have hsv_ge : (k : ℝ) ≤ (svCount s t : ℝ) := by
        have : k ≤ svCount s t := by omega
        exact_mod_cast this
      have hk_gt : (t / (c + δ)) ^ 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have hdiv : 1 / (c + δ) ^ 2 - 1 / t ^ 2 < (svCount s t : ℝ) / t ^ 2 := by
        rw [lt_div_iff₀ ht2_pos]
        have : (1 / (c + δ) ^ 2 - 1 / t ^ 2) * t ^ 2 = (t / (c + δ)) ^ 2 - 1 := by
          rw [div_pow]; field_simp [ne_of_gt ht2_pos, ne_of_gt hc_hi]
        linarith
      have htail : 1 / t ^ 2 < ε / 2 := by
        have hsq : 4 / ε ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_eps2 2
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [div_lt_iff₀ ht2_pos]
        have h3 : 4 ≤ t ^ 2 * ε := (div_le_iff₀ hε).mp hsq
        linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro hcount
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 2) (c / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hc_lo : 0 < c - δ := by have : δ ≤ c / 2 := min_le_right _ _; linarith
    have hc_hi : 0 < c + δ := by linarith
    let gap1 : ℝ := (1 / (c - δ) ^ 2 - 1 / c ^ 2) / 2
    let gap2 : ℝ := (1 / c ^ 2 - 1 / (c + δ) ^ 2) / 2
    have hgap1 : 0 < gap1 := by
      dsimp [gap1]
      have : 1 / c ^ 2 < 1 / (c - δ) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hgap2 : 0 < gap2 := by
      dsimp [gap2]
      have : 1 / (c + δ) ^ 2 < 1 / c ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    rw [Metric.tendsto_atTop] at hcount
    obtain ⟨T₁, hT₁⟩ := hcount (min gap1 gap2) (lt_min hgap1 hgap2)
    let T_req : ℝ := max 1 T₁
    let N₀ : ℕ := Nat.ceil ((T_req / (c - δ)) ^ 2) + 1
    refine ⟨N₀, fun n hn => ?_⟩
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hsqrt_ge : T_req / (c - δ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ T_req / (c - δ) by positivity)]
      apply Real.sqrt_le_sqrt
      have h1 : (T_req / (c - δ)) ^ 2 ≤ (Nat.ceil ((T_req / (c - δ)) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((T_req / (c - δ)) ^ 2) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil ((T_req / (c - δ)) ^ 2) ≤ n + 1 by omega)
      linarith
    let t₁ : ℝ := (c - δ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
    let t₂ : ℝ := (c + δ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
    have ht₁_ge : T₁ ≤ t₁ := by
      have h1 : T_req ≤ t₁ := by
        dsimp [t₁]
        have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hc_lo)
        rwa [mul_div_cancel₀ _ (ne_of_gt hc_lo)] at this
      exact le_trans (le_max_right _ _) h1
    have ht₂_ge : T₁ ≤ t₂ := by
      have : t₁ ≤ t₂ := by dsimp [t₁, t₂]; gcongr; linarith
      linarith
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
    have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
    have hlo : c - δ ≤ (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have hc1 := hT₁ t₁ ht₁_ge
      rw [Real.dist_eq, abs_lt] at hc1
      have hlt_real : (svCount s t₁ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        have h1 : (svCount s t₁ : ℝ) / t₁ ^ 2 < 1 / (c - δ) ^ 2 := by
          have : min gap1 gap2 ≤ gap1 := min_le_left _ _
          dsimp [gap1] at this; linarith
        have h2 := (div_lt_iff₀ (by positivity : 0 < t₁ ^ 2)).mp h1
        have h3 : 1 / (c - δ) ^ 2 * t₁ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
          dsimp [t₁]; rw [mul_pow, Real.sq_sqrt (le_of_lt hn1_pos)]
          field_simp [ne_of_gt hc_lo]
        linarith
      have hle_n : svCount s t₁ ≤ n := by
        have hnat : svCount s t₁ < n + 1 := by exact_mod_cast hlt_real
        omega
      have ht1_le := (svCount_le_iff_le_neg_log hs_pos hs_anti hs_tend n t₁).mp hle_n
      rw [le_div_iff₀ hsqrt_pos]
      exact ht1_le
    have hhi : (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ) < c + δ := by
      have hc2 := hT₁ t₂ ht₂_ge
      rw [Real.dist_eq, abs_lt] at hc2
      have hgt_real : ((n + 1 : ℕ) : ℝ) < (svCount s t₂ : ℝ) := by
        have h1 : 1 / (c + δ) ^ 2 < (svCount s t₂ : ℝ) / t₂ ^ 2 := by
          have : min gap1 gap2 ≤ gap2 := min_le_right _ _
          dsimp [gap2] at this; linarith
        have h2 := (lt_div_iff₀ (by positivity : 0 < t₂ ^ 2)).mp h1
        have h3 : 1 / (c + δ) ^ 2 * t₂ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
          dsimp [t₂]; rw [mul_pow, Real.sq_sqrt (le_of_lt hn1_pos)]
          field_simp [ne_of_gt hc_hi]
        linarith
      have hlt_n : n < svCount s t₂ := by
        have hnat : n + 1 < svCount s t₂ := by exact_mod_cast hgt_real
        omega
      have hlt_t2 := (lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend n t₂).mp hlt_n
      rw [div_lt_iff₀ hsqrt_pos]
      exact hlt_t2
    rw [Real.dist_eq, abs_lt]
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨by linarith, by linarith⟩

/-! ### Theorem 3.2: Universal High-SNR Water-Filling Capacity Conversion -/

private lemma sum_sq_finset_range (M : ℕ) :
    (6 : ℝ) * ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma summable_pow_mul_exp_neg_two (k : ℕ) :
    Summable (fun r : ℕ => (r : ℝ) ^ k * Real.exp (-2 * (r : ℝ))) := by
  have hcomp : ∀ᶠ r : ℕ in atTop, ‖(r : ℝ) ^ k * Real.exp (-2 * (r : ℝ))‖ ≤ (Real.exp (-1)) ^ r := by
    have htend : Tendsto (fun r : ℕ => (r : ℝ) ^ k * Real.exp (-(r : ℝ))) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : Real.exp (-2 * (r : ℝ)) = Real.exp (-(r : ℝ)) * (Real.exp (-1)) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hpow, ← mul_assoc]
    have hnn : 0 ≤ (Real.exp (-1)) ^ r := by positivity
    nlinarith
  have hgeom : Summable (fun r : ℕ => (Real.exp (-1)) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by norm_num))
  exact hgeom.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hcomp)

private lemma exp_two_mul_log {x : ℝ} (hx : 0 < x) :
    Real.exp (2 * Real.log x) = x ^ 2 := by
  have : (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x := by norm_num
  rw [this, Real.exp_nat_mul, Real.exp_log hx]

private lemma waterFillCap_le_tsum {s : ℕ → ℝ} {P : ℝ} (_hs_pos : ∀ n, 0 < s n)
    (hP : 0 ≤ P)
    (hsum_top : Summable (fun n : ℕ => Real.log (1 + P * (s n) ^ 2))) :
    waterFillCap s P ≤ ∑' n : ℕ, Real.log (1 + P * (s n) ^ 2) := by
  dsimp [waterFillCap]
  refine csSup_le ?_ ?_
  · refine ⟨0, fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp [hP]⟩, ?_⟩
    simp
  · rintro v ⟨p, ⟨hp_nn, hp_sum, hp_le⟩, rfl⟩
    have hle_pt : ∀ n : ℕ, Real.log (1 + p n * (s n) ^ 2) ≤ Real.log (1 + P * (s n) ^ 2) := by
      intro n
      have hpn : p n ≤ P := le_trans (hp_sum.le_tsum n (fun k _ => hp_nn k)) hp_le
      apply Real.log_le_log (by nlinarith [hp_nn n, sq_nonneg (s n)])
      have hsq : 0 ≤ (s n) ^ 2 := sq_nonneg (s n)
      nlinarith
    have hsum_p : Summable (fun n : ℕ => Real.log (1 + p n * (s n) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => Real.log_nonneg (by nlinarith [hp_nn n, sq_nonneg (s n)]))
        hle_pt hsum_top
    exact hsum_p.tsum_le_tsum hle_pt hsum_top

private lemma waterFillCap_ge_equal_alloc {s : ℕ → ℝ} {P : ℝ} (hs_pos : ∀ n, 0 < s n)
    (hs_anti : Antitone s) (hP : 0 ≤ P) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, Real.log (1 + (P / (N : ℝ)) * (s n) ^ 2) ≤ waterFillCap s P := by
  let p : ℕ → ℝ := fun n => if n < N then P / (N : ℝ) else 0
  have hp_alloc : IsPowerAlloc P p := by
    refine ⟨fun n => by dsimp [p]; split_ifs <;> positivity, ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
        dsimp [p]; rw [ite_eq_right_iff]; intro hlt; exact absurd (Finset.mem_range.mpr hlt) hn
    · rw [tsum_eq_sum (s := Finset.range N) fun n hn => by
        dsimp [p]; rw [ite_eq_right_iff]; intro hlt; exact absurd (Finset.mem_range.mpr hlt) hn]
      have hsum_eq : ∑ n ∈ Finset.range N, p n = ∑ _n ∈ Finset.range N, (P / (N : ℝ)) :=
        Finset.sum_congr rfl fun n hn => by dsimp [p]; exact ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mp hn) h)
      rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)]
  have hval : ∑' n : ℕ, Real.log (1 + p n * (s n) ^ 2) =
      ∑ n ∈ Finset.range N, Real.log (1 + (P / (N : ℝ)) * (s n) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn => by
      dsimp [p]; rw [ite_eq_right_iff.mpr (fun hlt => absurd (Finset.mem_range.mpr hlt) hn)]; simp]
    refine Finset.sum_congr rfl fun n hn => by
      dsimp [p]; rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mp hn) h)]
  have hbdd : BddAbove {v : ℝ | ∃ q : ℕ → ℝ, IsPowerAlloc P q ∧
      v = ∑' n, Real.log (1 + q n * (s n) ^ 2)} := by
    refine ⟨(s 0) ^ 2 * P, ?_⟩
    rintro v ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
    have hpt : ∀ n : ℕ, Real.log (1 + q n * (s n) ^ 2) ≤ (s 0) ^ 2 * q n := by
      intro n
      have h1 : Real.log (1 + q n * (s n) ^ 2) ≤ q n * (s n) ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + q n * (s n) ^ 2 by nlinarith [hq_nn n, sq_nonneg (s n)])]
      have h2 : (s n) ^ 2 ≤ (s 0) ^ 2 := by
        have := hs_anti (Nat.zero_le n); nlinarith [hs_pos n, hs_pos 0]
      nlinarith [hq_nn n]
    have hsum_q : Summable (fun n => Real.log (1 + q n * (s n) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => Real.log_nonneg (by nlinarith [hq_nn n, sq_nonneg (s n)]))
        hpt (hq_sum.mul_left _)
    calc
      ∑' n, Real.log (1 + q n * (s n) ^ 2)
          ≤ ∑' n, (s 0) ^ 2 * q n := hsum_q.tsum_le_tsum hpt (hq_sum.mul_left _)
      _ = (s 0) ^ 2 * ∑' n, q n := tsum_mul_left
      _ ≤ (s 0) ^ 2 * P := by gcongr
  rw [← hval]
  exact le_csSup hbdd ⟨p, hp_alloc, rfl⟩

private noncomputable def tailConst (C_glob : ℝ) : ℝ :=
  2 * C_glob * ((∑' r : ℕ, Real.exp (-2 * (r : ℝ))) +
    ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)))

private lemma log_Ico_shell_bound {s : ℕ → ℝ} {P : ℝ} {M : ℕ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hP_pos : 0 < P) :
    ∑ n ∈ Finset.Ico (svCount s (Real.log P / 2)) M, Real.log (1 + P * (s n) ^ 2) ≤
      ∑ r ∈ Finset.range (Nat.floor (-Real.log (s M) - Real.log P / 2) + 1),
        (svCount s (Real.log P / 2 + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ)) := by
  let T : ℝ := Real.log P / 2
  let N₁ : ℕ := svCount s T
  let R_max : ℕ := Nat.floor (-Real.log (s M) - T) + 1
  change ∑ n ∈ Finset.Ico N₁ M, Real.log (1 + P * (s n) ^ 2) ≤
      ∑ r ∈ Finset.range R_max, (svCount s (T + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ))
  let rOf : ℕ → ℕ := fun n => Nat.floor (-Real.log (s n) - T)
  have hr_lt : ∀ n ∈ Finset.Ico N₁ M, rOf n ∈ Finset.range R_max := by
    intro n hn
    rw [Finset.mem_range]
    have hlog_le : -Real.log (s n) - T ≤ -Real.log (s M) - T := by
      linarith [Real.log_le_log (hs_pos M) (hs_anti (le_of_lt (Finset.mem_Ico.mp hn).2))]
    have hfl : rOf n ≤ Nat.floor (-Real.log (s M) - T) := Nat.floor_mono hlog_le
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hr_lt]
  refine Finset.sum_le_sum fun r _ => ?_
  let F_r := (Finset.Ico N₁ M).filter (fun n => rOf n = r)
  have hcard : F_r.card ≤ svCount s (T + (r : ℝ) + 1) := by
    have hsub : F_r ⊆ Finset.range (svCount s (T + (r : ℝ) + 1)) := by
      intro n hn
      rw [Finset.mem_range, lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend]
      have hmem := Finset.mem_filter.mp hn
      have hlt : -Real.log (s n) - T < (rOf n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hmem.2] at hlt; linarith
    simpa using Finset.card_le_card hsub
  have hpt : ∀ n ∈ F_r, Real.log (1 + P * (s n) ^ 2) ≤ Real.exp (-2 * (r : ℝ)) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hT_le : T ≤ -Real.log (s n) :=
      (svCount_le_iff_le_neg_log hs_pos hs_anti hs_tend n T).mp (Finset.mem_Ico.mp hmem.1).1
    have hr_le : (r : ℝ) ≤ -Real.log (s n) - T := by
      rw [← hmem.2]; exact Nat.floor_le (by linarith)
    have hPs : P * (s n) ^ 2 ≤ Real.exp (-2 * (r : ℝ)) := by
      have hP_eq : P = Real.exp (2 * T) := by
        dsimp [T]; rw [show 2 * (Real.log P / 2) = Real.log P by ring, Real.exp_log hP_pos]
      rw [hP_eq, ← exp_two_mul_log (hs_pos n), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlog_le : Real.log (1 + P * (s n) ^ 2) ≤ P * (s n) ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + P * (s n) ^ 2 by positivity)]
    linarith
  calc
    ∑ n ∈ F_r, Real.log (1 + P * (s n) ^ 2)
        ≤ ∑ _n ∈ F_r, Real.exp (-2 * (r : ℝ)) := Finset.sum_le_sum hpt
    _ = (F_r.card : ℝ) * Real.exp (-2 * (r : ℝ)) := by simp
    _ ≤ (svCount s (T + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ)) := by gcongr

private lemma tsum_log_tail_bound {s : ℕ → ℝ} {C_glob : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hC_glob_pos : 0 < C_glob) (hN_glob : ∀ t : ℝ, 1 ≤ t → (svCount s t : ℝ) ≤ C_glob * t ^ 2) :
    0 ≤ tailConst C_glob ∧
    ∀ P : ℝ, Real.exp 2 ≤ P →
      Summable (fun n : ℕ => Real.log (1 + P * (s n) ^ 2)) ∧
      (∑' n : ℕ, Real.log (1 + P * (s n) ^ 2)) ≤
        (∑ n ∈ Finset.range (svCount s (Real.log P / 2)), Real.log (1 + P * (s n) ^ 2)) +
          tailConst C_glob * (Real.log P / 2) ^ 2 := by
  have hsum_e2_0 : Summable (fun r : ℕ => Real.exp (-2 * (r : ℝ))) := by
    simpa using summable_pow_mul_exp_neg_two 0
  have hsum_e2_2 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) := by
    have h0 := summable_pow_mul_exp_neg_two 0
    have h1 := summable_pow_mul_exp_neg_two 1
    have h2 := summable_pow_mul_exp_neg_two 2
    exact ((h2.add (h1.mul_left 2)).add h0).congr fun r => by ring
  have hA_tail_nn : 0 ≤ tailConst C_glob := by
    have h1 : 0 ≤ ∑' r : ℕ, Real.exp (-2 * (r : ℝ)) := tsum_nonneg fun r => by positivity
    have h2 : 0 ≤ ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) := tsum_nonneg fun r => by positivity
    dsimp [tailConst]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC_glob_pos)) (add_nonneg h1 h2)
  refine ⟨hA_tail_nn, ?_⟩
  intro P hP
  let T : ℝ := Real.log P / 2
  let N₁ : ℕ := svCount s T
  let A_tail : ℝ := tailConst C_glob
  have hT1 : 1 ≤ T := by
    have := Real.log_le_log (Real.exp_pos 2) hP; rw [Real.log_exp] at this; dsimp [T]; linarith
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP
  have hpt_r : ∀ r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) ≤
      (2 * T ^ 2) * Real.exp (-2 * (r : ℝ)) + 2 * (((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) := by
    intro r
    have hsq : (T + (r : ℝ) + 1) ^ 2 ≤ 2 * T ^ 2 + 2 * ((r : ℝ) + 1) ^ 2 := by
      have h0 : 0 ≤ (T - ((r : ℝ) + 1)) ^ 2 := sq_nonneg _
      linarith [show (T + (r : ℝ) + 1) ^ 2 + (T - ((r : ℝ) + 1)) ^ 2 =
        2 * T ^ 2 + 2 * ((r : ℝ) + 1) ^ 2 by ring]
    have he : 0 ≤ Real.exp (-2 * (r : ℝ)) := by positivity
    calc
      (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))
          ≤ (2 * T ^ 2 + 2 * ((r : ℝ) + 1) ^ 2) * Real.exp (-2 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq he
      _ = (2 * T ^ 2) * Real.exp (-2 * (r : ℝ)) + 2 * (((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) := by ring
  have hsum_r : Summable (fun r : ℕ => (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) :=
    Summable.of_nonneg_of_le (fun r => by positivity) hpt_r
      ((hsum_e2_0.mul_left (2 * T ^ 2)).add (hsum_e2_2.mul_left 2))
  have htsum_r_le : C_glob * (∑' r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) ≤ A_tail * T ^ 2 := by
    have hle := hsum_r.tsum_le_tsum hpt_r ((hsum_e2_0.mul_left (2 * T ^ 2)).add (hsum_e2_2.mul_left 2))
    rw [Summable.tsum_add (hsum_e2_0.mul_left _) (hsum_e2_2.mul_left _), tsum_mul_left, tsum_mul_left] at hle
    have hT2 : 1 ≤ T ^ 2 := by
      have : 1 * 1 ≤ T * T := mul_le_mul hT1 hT1 (by norm_num) (by linarith)
      linarith [sq T]
    have hs2 : 0 ≤ ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) := tsum_nonneg fun r => by positivity
    have h2s2 : 2 * (∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) ≤
        2 * T ^ 2 * (∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hT2 hs2
      linarith
    have hcomb : (∑' r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) ≤
        2 * ((∑' r : ℕ, Real.exp (-2 * (r : ℝ))) +
          ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) * T ^ 2 := by
      linarith
    calc
      C_glob * (∑' r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)))
          ≤ C_glob * (2 * ((∑' r : ℕ, Real.exp (-2 * (r : ℝ))) +
              ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ))) * T ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb (le_of_lt hC_glob_pos)
      _ = A_tail * T ^ 2 := by dsimp [A_tail, tailConst]; ring
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, Real.log (1 + P * (s n) ^ 2) ≤
        (∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2)) + A_tail * T ^ 2 := by
    intro M
    by_cases hMN : M ≤ N₁
    · have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => Real.log (1 + P * (s n) ^ 2))
        (Finset.range_mono hMN) (fun n _ _ => Real.log_nonneg (by nlinarith [hP_pos, sq_nonneg (s n)]))
      exact le_add_of_le_of_nonneg h1 (mul_nonneg hA_tail_nn (sq_nonneg T))
    · have hNM : N₁ ≤ M := le_of_not_ge hMN
      rw [← Finset.sum_range_add_sum_Ico _ hNM]
      let R_max : ℕ := Nat.floor (-Real.log (s M) - T) + 1
      have hshell : ∑ n ∈ Finset.Ico N₁ M, Real.log (1 + P * (s n) ^ 2) ≤
          ∑ r ∈ Finset.range R_max, (svCount s (T + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ)) :=
        log_Ico_shell_bound hs_pos hs_anti hs_tend hP_pos
      have hshell2 :
          ∑ r ∈ Finset.range R_max, (svCount s (T + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ)) ≤
            C_glob * ∑' r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) := by
        calc
          ∑ r ∈ Finset.range R_max, (svCount s (T + (r : ℝ) + 1) : ℝ) * Real.exp (-2 * (r : ℝ))
              ≤ ∑ r ∈ Finset.range R_max, (C_glob * (T + (r : ℝ) + 1) ^ 2) * Real.exp (-2 * (r : ℝ)) :=
                Finset.sum_le_sum fun r _ => by gcongr; exact hN_glob _ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          _ = C_glob * ∑ r ∈ Finset.range R_max, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ C_glob * ∑' r : ℕ, (T + (r : ℝ) + 1) ^ 2 * Real.exp (-2 * (r : ℝ)) := by
                gcongr; exact hsum_r.sum_le_tsum (Finset.range R_max) (fun r _ => by positivity)
      exact add_le_add le_rfl ((hshell.trans hshell2).trans htsum_r_le)
  have hsum : Summable (fun n : ℕ => Real.log (1 + P * (s n) ^ 2)) :=
    summable_of_sum_range_le (fun n => Real.log_nonneg (by nlinarith [hP_pos, sq_nonneg (s n)])) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Internal helper (also reused by `PaperHeadlines.lean` for Theorem 4's Weyl–Horn upper bound):
if `svCount s t / t^2 ≤ U + ε` eventually, then `∑'_n ln(1 + P * (s n)^2)` is summable for
all large `P` and satisfies `≤ (U / 12 + ε) * (ln P)^3`. -/
theorem tsum_log_one_add_mul_sq_upper {s : ℕ → ℝ} {U : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hU : 0 ≤ U)
    (h_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, (svCount s t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      Summable (fun n : ℕ => Real.log (1 + P * (s n) ^ 2)) ∧
      (∑' n : ℕ, Real.log (1 + P * (s n) ^ 2)) / (Real.log P) ^ 3 ≤ U / 12 + ε := by
  obtain ⟨T_glob, hT_glob⟩ := Filter.eventually_atTop.mp (h_up 1 (by norm_num))
  let C_glob : ℝ := max (U + 1) ((svCount s (max 1 T_glob) : ℝ) + 1)
  have hC_glob_pos : 0 < C_glob := by
    have : 1 ≤ (svCount s (max 1 T_glob) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (svCount s (max 1 T_glob))]
    exact lt_of_lt_of_le (by norm_num) (le_trans this (le_max_right _ _))
  have hN_glob : ∀ t : ℝ, 1 ≤ t → (svCount s t : ℝ) ≤ C_glob * t ^ 2 := by
    intro t ht1
    by_cases hge : T_glob ≤ t
    · have h1 : (svCount s t : ℝ) ≤ (U + 1) * t ^ 2 := (div_le_iff₀ (by positivity)).mp (hT_glob t hge)
      have h2 : U + 1 ≤ C_glob := le_max_left _ _
      nlinarith [sq_nonneg t]
    · have hmono : svCount s t ≤ svCount s (max 1 T_glob) :=
        svCount_mono_of_tendsto hs_tend (le_trans (le_of_not_ge hge) (le_max_right _ _))
      have hmono_r : (svCount s t : ℝ) ≤ (svCount s (max 1 T_glob) : ℝ) := by exact_mod_cast hmono
      have h1 : (svCount s t : ℝ) ≤ C_glob :=
        le_trans hmono_r (le_trans (by linarith) (le_max_right _ _))
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
  obtain ⟨hA_tail_nn, htail⟩ := tsum_log_tail_bound hs_pos hs_anti hs_tend hC_glob_pos hN_glob
  let A_tail : ℝ := tailConst C_glob
  -- Helper: active-mode M-bin Riemann upper bound
  have hactive_helper : ∀ (P : ℝ) (M : ℕ), Real.exp 2 ≤ P → 1 ≤ M →
      let T := Real.log P / 2
      let Δ := T / (M : ℝ)
      let N₁ := svCount s T
      let N_neg := svCount s 0
      let u_min := max 0 (Real.log (s 0))
      ∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2) ≤
        (N₁ : ℝ) * Real.log 2 + (N_neg : ℝ) * (2 * T + 2 * u_min) +
          2 * Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by
    intro P M hP hM1 T Δ N₁ N_neg u_min
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP
    have hT1 : 1 ≤ T := by
      have := Real.log_le_log (Real.exp_pos 2) hP; rw [Real.log_exp] at this; dsimp [T]; linarith
    have hlogP_eq : Real.log P = 2 * T := by dsimp [T]; ring
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    have hpt_log : ∀ n ∈ Finset.range N₁,
        Real.log (1 + P * (s n) ^ 2) ≤ 2 * (T + Real.log (s n)) + Real.log 2 := by
      intro n hn
      have hlt_T : -Real.log (s n) < T :=
        (lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend n T).mp (Finset.mem_range.mp hn)
      have hPs_eq : P * (s n) ^ 2 = Real.exp (2 * (T + Real.log (s n))) := by
        have hP_eq : P = Real.exp (2 * T) := by rw [← hlogP_eq, Real.exp_log hP_pos]
        rw [hP_eq, ← exp_two_mul_log (hs_pos n), ← Real.exp_add]; ring_nf
      have hPs_ge1 : 1 ≤ P * (s n) ^ 2 := by rw [hPs_eq]; exact Real.one_le_exp (by linarith)
      calc
        Real.log (1 + P * (s n) ^ 2) ≤ Real.log (2 * (P * (s n) ^ 2)) :=
          Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (P * (s n) ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = 2 * (T + Real.log (s n)) + Real.log 2 := by rw [hPs_eq, Real.log_exp]; ring
    have h1 : ∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2) ≤
        (N₁ : ℝ) * Real.log 2 + 2 * ∑ n ∈ Finset.range N₁, (T + Real.log (s n)) := by
      calc
        ∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2)
            ≤ ∑ n ∈ Finset.range N₁, (2 * (T + Real.log (s n)) + Real.log 2) := Finset.sum_le_sum hpt_log
        _ = 2 * ∑ n ∈ Finset.range N₁, (T + Real.log (s n)) + (N₁ : ℝ) * Real.log 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ = (N₁ : ℝ) * Real.log 2 + 2 * ∑ n ∈ Finset.range N₁, (T + Real.log (s n)) := by ring
    have hN_neg_le : N_neg ≤ N₁ := svCount_mono_of_tendsto hs_tend (by linarith)
    rw [← Finset.sum_range_add_sum_Ico (fun n => T + Real.log (s n)) hN_neg_le] at h1
    have hpart_neg : ∑ n ∈ Finset.range N_neg, (T + Real.log (s n)) ≤ (N_neg : ℝ) * (T + u_min) := by
      calc
        ∑ n ∈ Finset.range N_neg, (T + Real.log (s n))
            ≤ ∑ _n ∈ Finset.range N_neg, (T + u_min) := Finset.sum_le_sum fun n _ => by
              have := Real.log_le_log (hs_pos n) (hs_anti (Nat.zero_le n))
              linarith [le_max_right (0 : ℝ) (Real.log (s 0))]
        _ = (N_neg : ℝ) * (T + u_min) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart_pos :
        ∑ n ∈ Finset.Ico N_neg N₁, (T + Real.log (s n)) ≤
          Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by
      have hpt_ind : ∀ n ∈ Finset.Ico N_neg N₁,
          T + Real.log (s n) ≤
            Δ * ∑ j ∈ Finset.range M, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by
        intro n hn
        have hlo0 : 0 ≤ -Real.log (s n) :=
          (svCount_le_iff_le_neg_log hs_pos hs_anti hs_tend n 0).mp (Finset.mem_Ico.mp hn).1
        have hhiT : -Real.log (s n) < T :=
          (lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend n T).mp (Finset.mem_Ico.mp hn).2
        let k : ℕ := Nat.floor ((-Real.log (s n)) / Δ)
        have hk_lt_M : k < M := by
          have hdiv_lt : (-Real.log (s n)) / Δ < (M : ℝ) := by
            rw [div_lt_iff₀ hΔ_pos]; dsimp [Δ]; rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)]
          exact (Nat.floor_lt (by positivity)).mpr hdiv_lt
        have hk_le : (k : ℝ) * Δ ≤ -Real.log (s n) := by
          have := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (by positivity : 0 ≤ (-Real.log (s n)) / Δ))
          linarith
        have hsub : Finset.Ico k M ⊆
            (Finset.range M).filter (fun j => n < svCount s (((j + 1 : ℕ) : ℝ) * Δ)) := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_range, lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend]
          refine ⟨(Finset.mem_Ico.mp hj).2, ?_⟩
          have hlt' : -Real.log (s n) < ((k + 1 : ℕ) : ℝ) * Δ := by
            have := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one ((-Real.log (s n)) / Δ))
            push_cast; linarith
          have hj_ge : ((k + 1 : ℕ) : ℝ) * Δ ≤ ((j + 1 : ℕ) : ℝ) * Δ := by
            have hkj : ((k + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.mp hj).1
            exact mul_le_mul_of_nonneg_right hkj (le_of_lt hΔ_pos)
          linarith
        have hcard_ge : ((M - k : ℕ) : ℝ) ≤
            ∑ j ∈ Finset.range M, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
          have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; exact_mod_cast this
        have hT_eq : T = (M : ℝ) * Δ := by dsimp [Δ]; field_simp [ne_of_gt hM_pos]
        have hsub_eq : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk_lt_M)
        have hbound_T : T + Real.log (s n) ≤ ((M - k : ℕ) : ℝ) * Δ := by rw [hT_eq, hsub_eq]; nlinarith
        calc
          T + Real.log (s n) ≤ Δ * ((M - k : ℕ) : ℝ) := by linarith
          _ ≤ Δ * ∑ j ∈ Finset.range M, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by gcongr
      calc
        ∑ n ∈ Finset.Ico N_neg N₁, (T + Real.log (s n))
            ≤ ∑ n ∈ Finset.Ico N_neg N₁,
                (Δ * ∑ j ∈ Finset.range M, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0) :=
              Finset.sum_le_sum hpt_ind
        _ = Δ * ∑ j ∈ Finset.range M,
                ∑ n ∈ Finset.Ico N_neg N₁, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by
              gcongr with j _
              rw [Finset.sum_boole]
              have hsub : (Finset.Ico N_neg N₁).filter (fun n => n < svCount s (((j + 1 : ℕ) : ℝ) * Δ)) ⊆
                  Finset.range (svCount s (((j + 1 : ℕ) : ℝ) * Δ)) := fun n hn =>
                Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
              exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    linarith
  -- Main ε argument
  intro ε hε
  let M : ℕ := Nat.ceil (4 * (U + 2) / ε) + 2
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨T_env, hT_env⟩ := Filter.eventually_atTop.mp (h_up δ hδ)
  let N_neg : ℕ := svCount s 0
  let u_min : ℝ := max 0 (Real.log (s 0))
  have h_err_tend : Tendsto (fun T : ℝ =>
      (C_glob * Real.log 2 + A_tail) / (8 * T) +
      ((N_neg : ℝ) * 2) / (8 * T ^ 2) +
      ((N_neg : ℝ) * 2 * u_min) / (8 * T ^ 3)) atTop (nhds 0) := by
    have ha : Tendsto (fun T : ℝ => (C_glob * Real.log 2 + A_tail) / (8 * T)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    have hb : Tendsto (fun T : ℝ => ((N_neg : ℝ) * 2) / (8 * T ^ 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num)))
    have hc : Tendsto (fun T : ℝ => ((N_neg : ℝ) * 2 * u_min) / (8 * T ^ 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num)))
    simpa using (ha.add hb).add hc
  have hT_top : Tendsto (fun P : ℝ => Real.log P / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) Real.tendsto_log_atTop
  have h_err_ev := (h_err_tend.comp hT_top).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  have h_P_ev : ∀ᶠ P : ℝ in atTop, max (Real.exp 2) (Real.exp (2 * (M : ℝ) * max 1 T_env)) ≤ P :=
    Filter.eventually_ge_atTop _
  filter_upwards [h_err_ev, h_P_ev] with P herr hP
  have hP_e2 : Real.exp 2 ≤ P := le_trans (le_max_left _ _) hP
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP_e2
  let T : ℝ := Real.log P / 2
  have hT_ge_M : (M : ℝ) * max 1 T_env ≤ T := by
    have h1 := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hP)
    rw [Real.log_exp] at h1; dsimp [T]; linarith
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (M : ℝ) * max 1 T_env := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith [le_max_left (1 : ℝ) T_env]
    linarith
  have hlogP_eq : Real.log P = 2 * T := by dsimp [T]; ring
  have hlogP3 : (Real.log P) ^ 3 = 8 * T ^ 3 := by rw [hlogP_eq]; ring
  have h8T3_pos : 0 < 8 * T ^ 3 := by positivity
  let Δ : ℝ := T / (M : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_geT : T_env ≤ Δ := by
    dsimp [Δ]; rw [le_div_iff₀ hM_pos]
    have : (M : ℝ) * T_env ≤ (M : ℝ) * max 1 T_env := by gcongr; exact le_max_right _ _
    linarith
  obtain ⟨hsum_top, htsum_le⟩ := htail P hP_e2
  refine ⟨hsum_top, ?_⟩
  let N₁ : ℕ := svCount s T
  have hN₁_le : (N₁ : ℝ) ≤ C_glob * T ^ 2 := hN_glob T hT1
  have hactive := hactive_helper P M hP_e2 (by omega)
  have hriemann :
      2 * Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) ≤
        (U + δ) * (8 * T ^ 3) * (1 / 12 + 1 / (2 * (M : ℝ))) := by
    have hsum_le :
        ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) ≤
          (U + δ) * Δ ^ 2 * ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have h1 := hT_env (((j + 1 : ℕ) : ℝ) * Δ)
        (le_trans hΔ_geT (le_mul_of_one_le_left (le_of_lt hΔ_pos) hj1))
      have h2 := (div_le_iff₀ (by positivity : 0 < (((j + 1 : ℕ) : ℝ) * Δ) ^ 2)).mp h1
      rw [mul_pow] at h2; linarith
    have hsq := sum_sq_finset_range M
    have hsum_val : ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) ^ 2 =
        (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by linarith
    have hM_bound : ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / (24 * (M : ℝ) ^ 2) ≤
        1 / 12 + 1 / (2 * (M : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have hM2' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hrhs : (1 / 12 + 1 / (2 * (M : ℝ))) * (24 * (M : ℝ) ^ 2) =
          2 * (M : ℝ) ^ 2 + 12 * (M : ℝ) := by field_simp [ne_of_gt hM_pos]; ring
      rw [hrhs]; nlinarith
    calc
      2 * Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ)
          ≤ 2 * Δ * ((U + δ) * Δ ^ 2 * ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = (U + δ) * (8 * T ^ 3) * (((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / (24 * (M : ℝ) ^ 2)) := by
            rw [hsum_val]; dsimp [Δ]; field_simp [ne_of_gt hM_pos]; ring
      _ ≤ (U + δ) * (8 * T ^ 3) * (1 / 12 + 1 / (2 * (M : ℝ))) := by gcongr
  have hM_small : (U + δ) / (2 * (M : ℝ)) < ε / 4 := by
    have hM_gt : 4 * (U + 2) / ε < (M : ℝ) := by
      have h1 : 4 * (U + 2) / ε ≤ (Nat.ceil (4 * (U + 2) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (U + 2) / ε) : ℝ) + 2 = (M : ℝ) := by dsimp [M]; push_cast; ring
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have h3 : 4 * (U + 2) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    nlinarith
  have herr_scaled :
      (N₁ : ℝ) * Real.log 2 + (N_neg : ℝ) * (2 * T + 2 * u_min) + A_tail * T ^ 2 < (ε / 4) * (8 * T ^ 3) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (N₁ : ℝ) * Real.log 2 ≤ C_glob * T ^ 2 * Real.log 2 := by nlinarith
    have hrew : ((C_glob * Real.log 2 + A_tail) / (8 * T) +
        ((N_neg : ℝ) * 2) / (8 * T ^ 2) + ((N_neg : ℝ) * 2 * u_min) / (8 * T ^ 3)) * (8 * T ^ 3) =
        C_glob * T ^ 2 * Real.log 2 + (N_neg : ℝ) * (2 * T + 2 * u_min) + A_tail * T ^ 2 := by
      have hTne : T ≠ 0 := by linarith
      field_simp [hTne]; ring
    have h2 : ((C_glob * Real.log 2 + A_tail) / (8 * T) +
        ((N_neg : ℝ) * 2) / (8 * T ^ 2) + ((N_neg : ℝ) * 2 * u_min) / (8 * T ^ 3)) * (8 * T ^ 3) <
        (ε / 4) * (8 * T ^ 3) := by
      have herr' : (C_glob * Real.log 2 + A_tail) / (8 * T) +
          ((N_neg : ℝ) * 2) / (8 * T ^ 2) + ((N_neg : ℝ) * 2 * u_min) / (8 * T ^ 3) < ε / 4 := herr
      exact mul_lt_mul_of_pos_right herr' h8T3_pos
    linarith
  rw [hlogP3, div_le_iff₀ h8T3_pos]
  have hδ_eps : δ / 12 ≤ ε / 24 := by have : δ ≤ ε / 2 := min_le_left _ _; linarith
  have hmain : (U + δ) * (1 / 12 + 1 / (2 * (M : ℝ))) + ε / 4 ≤ U / 12 + ε := by
    have : (U + δ) * (1 / 12 + 1 / (2 * (M : ℝ))) = U / 12 + δ / 12 + (U + δ) / (2 * (M : ℝ)) := by ring
    linarith
  have hmul : ((U + δ) * (1 / 12 + 1 / (2 * (M : ℝ))) + ε / 4) * (8 * T ^ 3) ≤
      (U / 12 + ε) * (8 * T ^ 3) := by gcongr
  have htsum_le' : ∑' n : ℕ, Real.log (1 + P * (s n) ^ 2) ≤
      (∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2)) + A_tail * T ^ 2 := htsum_le
  have hactive' : ∑ n ∈ Finset.range N₁, Real.log (1 + P * (s n) ^ 2) ≤
      (N₁ : ℝ) * Real.log 2 + (N_neg : ℝ) * (2 * T + 2 * u_min) +
        2 * Δ * ∑ j ∈ Finset.range M, (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := hactive
  linarith [htsum_le', hactive', hriemann, herr_scaled, hmul]

private lemma waterFillCap_lower_asymp {s : ℕ → ℝ} {L U : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (h_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s t : ℝ) / t ^ 2 ∧ (svCount s t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      L / 12 - ε ≤ waterFillCap s P / (Real.log P) ^ 3 := by
  intro ε hε
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  by_cases hL0 : L - δ ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 2)] with P hP
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP
    have hL2 : 2 ≤ Real.log P := by
      have := Real.log_le_log (Real.exp_pos 2) hP; rwa [Real.log_exp] at this
    have hbdd : BddAbove {v : ℝ | ∃ q : ℕ → ℝ, IsPowerAlloc P q ∧
        v = ∑' n, Real.log (1 + q n * (s n) ^ 2)} := by
      refine ⟨(s 0) ^ 2 * P, ?_⟩
      rintro v ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
      have hpt : ∀ n, Real.log (1 + q n * (s n) ^ 2) ≤ (s 0) ^ 2 * q n := fun n => by
        have h1 : Real.log (1 + q n * (s n) ^ 2) ≤ q n * (s n) ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + q n * (s n) ^ 2 by nlinarith [hq_nn n, sq_nonneg (s n)])]
        have h2 : (s n) ^ 2 ≤ (s 0) ^ 2 := by nlinarith [hs_anti (Nat.zero_le n), hs_pos n, hs_pos 0]
        nlinarith [hq_nn n]
      have hsum_q := Summable.of_nonneg_of_le
        (fun n => Real.log_nonneg (by nlinarith [hq_nn n, sq_nonneg (s n)])) hpt (hq_sum.mul_left _)
      calc ∑' n, Real.log (1 + q n * (s n) ^ 2)
          ≤ ∑' n, (s 0) ^ 2 * q n := hsum_q.tsum_le_tsum hpt (hq_sum.mul_left _)
        _ = (s 0) ^ 2 * ∑' n, q n := tsum_mul_left
        _ ≤ (s 0) ^ 2 * P := by gcongr
    have hcap_nn : 0 ≤ waterFillCap s P :=
      le_csSup hbdd ⟨fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp [le_of_lt hP_pos]⟩, by simp⟩
    have hdiv_nn : 0 ≤ waterFillCap s P / (Real.log P) ^ 3 := div_nonneg hcap_nn (by positivity)
    have : L / 12 - ε ≤ 0 := by have : δ ≤ ε / 2 := min_le_left _ _; linarith
    linarith
  · have hLδ_pos : 0 < L - δ := lt_of_not_ge hL0
    have hU_nn : 0 ≤ U := le_trans hL hLU
    let M : ℕ := Nat.ceil (4 * (U + 2) / ε) + 2
    have hM2 : 2 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    obtain ⟨T_env, hT_env⟩ := Filter.eventually_atTop.mp (h_env δ hδ)
    let C_up : ℝ := U + 1
    have hC_pos : 0 < C_up := by dsimp [C_up]; linarith
    have hlog_err_tend : Tendsto (fun T : ℝ =>
        (C_up / 8) * (Real.log (C_up * T ^ 2 + 1) / T)) atTop (nhds 0) := by
      have hdom : Tendsto (fun T : ℝ => (|Real.log (C_up + 1)| + 2 * Real.log T) / T) atTop (nhds 0) := by
        have hlog1 : Tendsto (fun T : ℝ => Real.log T / T) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
        have h1 : Tendsto (fun T : ℝ => |Real.log (C_up + 1)| / T + 2 * (Real.log T / T))
            atTop (nhds (0 + 2 * 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add (hlog1.const_mul 2)
        simp only [mul_zero, add_zero] at h1
        refine h1.congr fun T => by ring
      have hinner : Tendsto (fun T : ℝ => Real.log (C_up * T ^ 2 + 1) / T) atTop (nhds 0) :=
        squeeze_zero'
          (Filter.eventually_atTop.mpr ⟨1, fun T hT => div_nonneg
            (Real.log_nonneg (by nlinarith [hC_pos, sq_nonneg T])) (by linarith)⟩)
          (Filter.eventually_atTop.mpr ⟨1, fun T hT => by
            have hTpos : 0 < T := by linarith
            have hle : C_up * T ^ 2 + 1 ≤ (C_up + 1) * T ^ 2 := by nlinarith
            have hlog := Real.log_le_log (by positivity) hle
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
            norm_num at hlog
            exact div_le_div_of_nonneg_right (by linarith [le_abs_self (Real.log (C_up + 1))]) (le_of_lt hTpos)⟩)
          hdom
      simpa using hinner.const_mul (C_up / 8)
    have hT_top : Tendsto (fun P : ℝ => Real.log P / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) Real.tendsto_log_atTop
    have h_err_ev := (hlog_err_tend.comp hT_top).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    have h_P_ev : ∀ᶠ P : ℝ in atTop, max (Real.exp 2) (Real.exp (2 * (M : ℝ) * max 1 T_env)) ≤ P :=
      Filter.eventually_ge_atTop _
    filter_upwards [h_err_ev, h_P_ev] with P herr hP
    have hP_e2 : Real.exp 2 ≤ P := le_trans (le_max_left _ _) hP
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP_e2
    let T : ℝ := Real.log P / 2
    have hT_ge_M : (M : ℝ) * max 1 T_env ≤ T := by
      have h1 := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hP)
      rw [Real.log_exp] at h1; dsimp [T]; linarith
    have hT1 : 1 ≤ T := by
      have : (1 : ℝ) ≤ (M : ℝ) * max 1 T_env := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        nlinarith [le_max_left (1 : ℝ) T_env]
      linarith
    have hlogP_eq : Real.log P = 2 * T := by dsimp [T]; ring
    have hlogP3 : (Real.log P) ^ 3 = 8 * T ^ 3 := by rw [hlogP_eq]; ring
    have h8T3_pos : 0 < 8 * T ^ 3 := by positivity
    let Δ : ℝ := T / (M : ℝ)
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    have hΔ_geT : T_env ≤ Δ := by
      dsimp [Δ]; rw [le_div_iff₀ hM_pos]
      have : (M : ℝ) * T_env ≤ (M : ℝ) * max 1 T_env := by gcongr; exact le_max_right _ _
      linarith
    let N₁ : ℕ := svCount s T
    have hT_ge_Tenv : T_env ≤ T := by
      have : Δ ≤ T := by dsimp [Δ]; exact div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ M by omega))
      linarith
    have hN₁_env := hT_env T hT_ge_Tenv
    have hN₁_pos : 1 ≤ N₁ := by
      have h2 : 0 < (N₁ : ℝ) := by
        have := (le_div_iff₀ (by positivity : 0 < T ^ 2)).mp hN₁_env.1
        nlinarith
      exact_mod_cast (show (0 : ℕ) < N₁ by exact_mod_cast h2)
    have hN₁_le : (N₁ : ℝ) ≤ C_up * T ^ 2 := by
      have := (div_le_iff₀ (by positivity : 0 < T ^ 2)).mp hN₁_env.2
      have hδ1 : δ ≤ 1 := min_le_right _ _
      dsimp [C_up]; nlinarith [sq_nonneg T]
    have hcap_ge := waterFillCap_ge_equal_alloc hs_pos hs_anti (le_of_lt hP_pos) N₁ hN₁_pos
    have hsum_lo :
        2 * (∑ n ∈ Finset.range N₁, (T + Real.log (s n))) - (N₁ : ℝ) * Real.log (N₁ : ℝ) ≤
          ∑ n ∈ Finset.range N₁, Real.log (1 + (P / (N₁ : ℝ)) * (s n) ^ 2) := by
      have hpt : ∀ n ∈ Finset.range N₁,
          2 * (T + Real.log (s n)) - Real.log (N₁ : ℝ) ≤
            Real.log (1 + (P / (N₁ : ℝ)) * (s n) ^ 2) := by
        intro n _
        have hN1_r : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
        have hsn_pos : 0 < s n := hs_pos n
        have hpos_term : 0 < (P / (N₁ : ℝ)) * (s n) ^ 2 := by positivity
        have h1 := Real.log_le_log hpos_term (show (P / (N₁ : ℝ)) * (s n) ^ 2 ≤ 1 + (P / (N₁ : ℝ)) * (s n) ^ 2 by linarith)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_div (ne_of_gt hP_pos) (ne_of_gt hN1_r),
          Real.log_pow] at h1
        norm_num at h1; linarith [hlogP_eq]
      calc
        2 * (∑ n ∈ Finset.range N₁, (T + Real.log (s n))) - (N₁ : ℝ) * Real.log (N₁ : ℝ)
            = ∑ n ∈ Finset.range N₁, (2 * (T + Real.log (s n)) - Real.log (N₁ : ℝ)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
        _ ≤ ∑ n ∈ Finset.range N₁, Real.log (1 + (P / (N₁ : ℝ)) * (s n) ^ 2) := Finset.sum_le_sum hpt
    have hsum_ge_grid :
        Δ * ∑ j ∈ Finset.range (M - 1), (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) ≤
          ∑ n ∈ Finset.range N₁, (T + Real.log (s n)) := by
      have hpt_lo : ∀ n ∈ Finset.range N₁,
          Δ * (∑ j ∈ Finset.range (M - 1),
            if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0) ≤ T + Real.log (s n) := by
        intro n hn
        have hT_eq : T = (M : ℝ) * Δ := by dsimp [Δ]; field_simp [ne_of_gt hM_pos]
        let S_n := (Finset.range (M - 1)).filter (fun j => n < svCount s (((j + 1 : ℕ) : ℝ) * Δ))
        rw [Finset.sum_boole]
        by_cases hSn : S_n.Nonempty
        · let j₀ := S_n.min' hSn
          have hj₀_mem : j₀ ∈ S_n := Finset.min'_mem S_n hSn
          have hj₀_lt : -Real.log (s n) < ((j₀ + 1 : ℕ) : ℝ) * Δ :=
            (lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend n _).mp (Finset.mem_filter.mp hj₀_mem).2
          have hsub : S_n ⊆ Finset.Ico j₀ (M - 1) := fun j hj =>
            Finset.mem_Ico.mpr ⟨Finset.min'_le S_n j hj, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
          have hcard_le : S_n.card ≤ M - 1 - j₀ := by
            simpa [Nat.card_Ico] using Finset.card_le_card hsub
          have hj₀_le : j₀ + 1 ≤ M := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1; omega
          have hcard_real : (S_n.card : ℝ) ≤ (M : ℝ) - ((j₀ + 1 : ℕ) : ℝ) := by
            have h1 : (S_n.card : ℝ) ≤ ((M - (j₀ + 1) : ℕ) : ℝ) := by
              exact_mod_cast (show S_n.card ≤ M - (j₀ + 1) by omega)
            rwa [Nat.cast_sub hj₀_le] at h1
          have hmul : Δ * (S_n.card : ℝ) ≤ Δ * ((M : ℝ) - ((j₀ + 1 : ℕ) : ℝ)) := by gcongr
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSn
          change Δ * (S_n.card : ℝ) ≤ T + Real.log (s n)
          rw [hSn, Finset.card_empty, Nat.cast_zero, mul_zero]
          have hlt_T : -Real.log (s n) < T :=
            (lt_svCount_iff_neg_log_lt hs_pos hs_anti hs_tend n T).mp (Finset.mem_range.mp hn)
          linarith
      calc
        Δ * ∑ j ∈ Finset.range (M - 1), (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ)
            = Δ * ∑ j ∈ Finset.range (M - 1),
                ∑ n ∈ Finset.range N₁, if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by
              congr 1; refine Finset.sum_congr rfl fun j hj => ?_
              have hleT : ((j + 1 : ℕ) : ℝ) * Δ ≤ T := by
                have hjM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
                  have := Finset.mem_range.mp hj; exact_mod_cast (show j + 1 ≤ M by omega)
                dsimp [Δ]
                have := mul_le_mul_of_nonneg_right hjM (show 0 ≤ T / (M : ℝ) by positivity)
                rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at this
              have hle_N1 : svCount s (((j + 1 : ℕ) : ℝ) * Δ) ≤ N₁ := svCount_mono_of_tendsto hs_tend hleT
              rw [Finset.sum_boole]
              have hfeq : (Finset.range N₁).filter (fun n => n < svCount s (((j + 1 : ℕ) : ℝ) * Δ)) =
                  Finset.range (svCount s (((j + 1 : ℕ) : ℝ) * Δ)) := by
                ext n; simp only [Finset.mem_filter, Finset.mem_range]
                exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle_N1, h⟩⟩
              rw [hfeq, Finset.card_range]
        _ = ∑ n ∈ Finset.range N₁,
              Δ * ∑ j ∈ Finset.range (M - 1), if n < svCount s (((j + 1 : ℕ) : ℝ) * Δ) then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ n ∈ Finset.range N₁, (T + Real.log (s n)) := Finset.sum_le_sum hpt_lo
    have hriemann_lo :
        (L - δ) * (8 * T ^ 3) * (1 / 12 - 1 / (2 * (M : ℝ))) ≤
          2 * Δ * ∑ j ∈ Finset.range (M - 1), (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by
      have hsum_ge :
          (L - δ) * Δ ^ 2 * ∑ j ∈ Finset.range (M - 1), ((j + 1 : ℕ) : ℝ) ^ 2 ≤
            ∑ j ∈ Finset.range (M - 1), (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        have h1 := (hT_env (((j + 1 : ℕ) : ℝ) * Δ)
          (le_trans hΔ_geT (le_mul_of_one_le_left (le_of_lt hΔ_pos) hj1))).1
        have h2 := (le_div_iff₀ (by positivity : 0 < (((j + 1 : ℕ) : ℝ) * Δ) ^ 2)).mp h1
        rw [mul_pow] at h2; linarith
      have hsq := sum_sq_finset_range (M - 1)
      have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ M by omega)
      have hsum_val : ∑ j ∈ Finset.range (M - 1), ((j + 1 : ℕ) : ℝ) ^ 2 =
          ((M : ℝ) - 1) * (M : ℝ) * (2 * (M : ℝ) - 1) / 6 := by rw [hM1_cast] at hsq; linarith
      have hM_bound :
          1 / 12 - 1 / (2 * (M : ℝ)) ≤ ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / (24 * (M : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hM2' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        have hlhs : (1 / 12 - 1 / (2 * (M : ℝ))) * (24 * (M : ℝ) ^ 2) =
            2 * (M : ℝ) ^ 2 - 12 * (M : ℝ) := by field_simp [ne_of_gt hM_pos]; ring
        rw [hlhs]; nlinarith
      calc
        (L - δ) * (8 * T ^ 3) * (1 / 12 - 1 / (2 * (M : ℝ)))
            ≤ (L - δ) * (8 * T ^ 3) * (((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / (24 * (M : ℝ) ^ 2)) := by gcongr
        _ = 2 * Δ * ((L - δ) * Δ ^ 2 * ∑ j ∈ Finset.range (M - 1), ((j + 1 : ℕ) : ℝ) ^ 2) := by
              rw [hsum_val]; dsimp [Δ]; field_simp [ne_of_gt hM_pos]; ring
        _ ≤ 2 * Δ * ∑ j ∈ Finset.range (M - 1), (svCount s (((j + 1 : ℕ) : ℝ) * Δ) : ℝ) := by gcongr
    have hN1_err : (N₁ : ℝ) * Real.log (N₁ : ℝ) < (ε / 4) * (8 * T ^ 3) := by
      have hN1_r : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
      have hlog1 : Real.log (N₁ : ℝ) ≤ Real.log (C_up * T ^ 2 + 1) :=
        Real.log_le_log hN1_r (by linarith)
      have hlogN1_nn : 0 ≤ Real.log (N₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hN₁_pos)
      have h1 : (N₁ : ℝ) * Real.log (N₁ : ℝ) ≤ C_up * T ^ 2 * Real.log (C_up * T ^ 2 + 1) :=
        mul_le_mul hN₁_le hlog1 hlogN1_nn (by positivity)
      have herr' : (C_up / 8) * (Real.log (C_up * T ^ 2 + 1) / T) < ε / 4 := herr
      have h2 := mul_lt_mul_of_pos_right herr' h8T3_pos
      have hrew : (C_up / 8) * (Real.log (C_up * T ^ 2 + 1) / T) * (8 * T ^ 3) =
          C_up * T ^ 2 * Real.log (C_up * T ^ 2 + 1) := by
        have hTne : T ≠ 0 := by linarith
        field_simp [hTne]
      linarith
    have hM_small : (L - δ) / (2 * (M : ℝ)) < ε / 4 := by
      have hM_gt : 4 * (U + 2) / ε < (M : ℝ) := by
        have h1 : 4 * (U + 2) / ε ≤ (Nat.ceil (4 * (U + 2) / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 * (U + 2) / ε) : ℝ) + 2 = (M : ℝ) := by dsimp [M]; push_cast; ring
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 4 * (U + 2) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
      have h4 : ε / 4 * (2 * (M : ℝ)) = (M : ℝ) * ε / 2 := by ring
      linarith [h3, h4, hLU, hδ, hL]
    rw [hlogP3, le_div_iff₀ h8T3_pos]
    have hδ_eps : δ / 12 ≤ ε / 24 := by have : δ ≤ ε / 2 := min_le_left _ _; linarith
    have hmain_lo : L / 12 - ε ≤ (L - δ) * (1 / 12 - 1 / (2 * (M : ℝ))) - ε / 4 := by
      have : (L - δ) * (1 / 12 - 1 / (2 * (M : ℝ))) = L / 12 - δ / 12 - (L - δ) / (2 * (M : ℝ)) := by ring
      linarith
    have hmul_lo : (L / 12 - ε) * (8 * T ^ 3) ≤
        ((L - δ) * (1 / 12 - 1 / (2 * (M : ℝ))) - ε / 4) * (8 * T ^ 3) := by gcongr
    linarith

theorem thm_3_2_waterfilling_capacity_asymptotics_proved {s : ℕ → ℝ} {L U : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (h_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s t : ℝ) / t ^ 2 ∧ (svCount s t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      L / 12 - ε ≤ waterFillCap s P / (Real.log P) ^ 3 ∧
      waterFillCap s P / (Real.log P) ^ 3 ≤ U / 12 + ε := by
  intro ε hε
  have hup := tsum_log_one_add_mul_sq_upper hs_pos hs_anti hs_tend (le_trans hL hLU)
    (fun δ hδ => (h_env δ hδ).mono fun t ht => ht.2) ε hε
  have hlo := waterFillCap_lower_asymp hs_pos hs_anti hs_tend hL hLU h_env ε hε
  filter_upwards [hlo, hup, Filter.eventually_ge_atTop (Real.exp 2)] with P hloP hupP hP
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 2) hP
  have hlogP_pos : 0 < Real.log P := by
    have := Real.log_le_log (Real.exp_pos 2) hP; rw [Real.log_exp] at this; linarith
  have hcap_le := waterFillCap_le_tsum hs_pos (le_of_lt hP_pos) hupP.1
  have hdiv_le : waterFillCap s P / (Real.log P) ^ 3 ≤
      (∑' n : ℕ, Real.log (1 + P * (s n) ^ 2)) / (Real.log P) ^ 3 :=
    div_le_div_of_nonneg_right hcap_le (by positivity)
  exact ⟨hloP, le_trans hdiv_le hupP.2⟩

/-! ### Theorem 4.1: Exact 2D Derjaguin Curvature Integral -/

private lemma integral_inv_one_add_sq_sq :
    (∫ t : ℝ, ((1 + t ^ 2)⁻¹) ^ 2) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun t => t / (2 * (1 + t ^ 2)) + Real.arctan t / 2
  have hderiv : ∀ t : ℝ, HasDerivAt F (((1 + t ^ 2)⁻¹) ^ 2) t := by
    intro t
    have hden_ne : 2 * (1 + t ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * (1 + x ^ 2)))
        ((1 * (2 * (1 + t ^ 2)) - t * (2 * (2 * t))) / (2 * (1 + t ^ 2)) ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ => 2 * (1 + x ^ 2)) (2 * (2 * t)) t := by
        have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        simpa using (hx2.const_add 1).const_mul 2
      exact (hasDerivAt_id t).div hd hden_ne
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan x / 2) ((1 / (1 + t ^ 2)) / 2) t :=
      (Real.hasDerivAt_arctan t).div_const 2
    convert h1.add h2 using 1
    field_simp [hden_ne, (by positivity : (1 + t ^ 2) ≠ 0)]
    ring
  have htop : Tendsto F atTop (nhds (Real.pi / 4)) := by
    have h1 : Tendsto (fun t : ℝ => t / (2 * (1 + t ^ 2))) atTop (nhds 0) := by
      have hdom : Tendsto (fun t : ℝ => 1 / (2 * t)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun t ht => by positivity⟩)
        (Filter.eventually_atTop.mpr ⟨1, fun t ht => by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith⟩) hdom
    have h2 : Tendsto (fun t : ℝ => Real.arctan t / 2) atTop (nhds (Real.pi / 2 / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2
    have hsum := h1.add h2
    have hval : (0 : ℝ) + Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rwa [hval] at hsum
  have hbot : Tendsto F atBot (nhds (-(Real.pi / 4))) := by
    have h1 : Tendsto (fun t : ℝ => t / (2 * (1 + t ^ 2))) atBot (nhds 0) := by
      have hneg : Tendsto (fun t : ℝ => (-t) / (2 * (1 + (-t) ^ 2))) atBot (nhds 0) := by
        have hdom : Tendsto (fun s : ℝ => s / (2 * (1 + s ^ 2))) atTop (nhds 0) := by
          have hd : Tendsto (fun s : ℝ => 1 / (2 * s)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
          exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun s hs => by positivity⟩)
            (Filter.eventually_atTop.mpr ⟨1, fun s hs => by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩) hd
        exact hdom.comp tendsto_neg_atBot_atTop
      have := hneg.neg
      simp only [neg_zero] at this
      refine this.congr fun t => by ring
    have h2 : Tendsto (fun t : ℝ => Real.arctan t / 2) atBot (nhds (-(Real.pi / 2) / 2)) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const 2
    have hsum := h1.add h2
    have hval : (0 : ℝ) + -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    rwa [hval] at hsum
  have hcont : Continuous (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) :=
    (Continuous.inv₀ (by fun_prop) fun t => by positivity).pow 2
  have hint : Integrable (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) := by
    refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    have hle1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    have hnn : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    nlinarith
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

private lemma integral_one_add_sq_rpow_neg_three_halves :
    (∫ s : ℝ, (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) = 2 := by
  let F : ℝ → ℝ := fun s => s / Real.sqrt (1 + s ^ 2)
  have hderiv : ∀ s : ℝ, HasDerivAt F ((1 + s ^ 2) ^ (-(3 / 2 : ℝ))) s := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hpos
    have hden : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add 1
      have h2 := h1.sqrt (ne_of_gt hpos)
      convert h2 using 1; field_simp [ne_of_gt hsq_pos]
    have hq := (hasDerivAt_id s).fun_div hden (ne_of_gt hsq_pos)
    refine hq.congr_deriv ?_
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hrpow : (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) = ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hpos), Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' (le_of_lt hpos) (by norm_num)]
      norm_num
    rw [hrpow]
    dsimp only [id]
    field_simp [ne_of_gt hsq_pos, ne_of_gt hpos]
    nlinarith [hsq]
  have htop : Tendsto F atTop (nhds 1) := by
    have h1 : Tendsto (fun s : ℝ => (Real.sqrt (1 + s⁻¹ ^ 2))⁻¹) atTop (nhds (Real.sqrt (1 + 0 ^ 2))⁻¹) := by
      have hinv : Tendsto (fun s : ℝ => s⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      exact ((Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hinv.pow 2))).inv₀ (by norm_num))
    norm_num at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun s hs => ?_⟩)
    dsimp [F]
    have hs_pos : 0 < s := by linarith
    have h1s : 1 + s ^ 2 = s ^ 2 * (1 + s⁻¹ ^ 2) := by field_simp [ne_of_gt hs_pos]; ring
    rw [h1s, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs_pos)]
    field_simp [ne_of_gt hs_pos, ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 1 + s⁻¹ ^ 2))]
  have hbot : Tendsto F atBot (nhds (-1)) := by
    have hneg : Tendsto (fun s : ℝ => F (-s)) atBot (nhds 1) := htop.comp tendsto_neg_atBot_atTop
    have := hneg.neg
    refine this.congr fun s => ?_
    dsimp [F]; rw [neg_sq]; ring
  have hcont : Continuous (fun s : ℝ => (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) :=
    Continuous.rpow_const (by fun_prop) fun s => Or.inl (by positivity)
  have hint : Integrable (fun s : ℝ => (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) := by
    refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _), Real.rpow_neg (le_of_lt hpos),
      inv_le_inv₀ (Real.rpow_pos_of_pos hpos _) hpos]
    calc
      1 + s ^ 2 = (1 + s ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + s ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg s]) (by norm_num)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

theorem thm_4_1_derjaguin_integral_exact_proved {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH_sym : H.IsSymm) (hH00 : 0 < H 0 0) (hHdet : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2) :
    Integrable (fun u : ℝ × ℝ => (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) volume ∧
    (1 / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) =
      1 / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)) := by
  let a : ℝ := H 0 0
  let b : ℝ := H 0 1
  let D : ℝ := H 0 0 * H 1 1 - H 0 1 ^ 2
  have hsym : H 1 0 = H 0 1 := by
    have := congrFun (congrFun hH_sym 0) 1
    simpa [Matrix.transpose_apply] using this
  have hquad : ∀ u : ℝ × ℝ,
      quadForm2 H u = a * (u.1 + (b / a) * u.2) ^ 2 + (D / a) * u.2 ^ 2 := by
    intro u
    dsimp [quadForm2, a, b, D]
    rw [hsym]
    field_simp [ne_of_gt hH00]
    ring
  have hinner_eval : ∀ u₂ : ℝ,
      let A := 1 + (D / (2 * a)) * u₂ ^ 2
      Integrable (fun u₁ : ℝ => (1 + (1 / 2 : ℝ) * quadForm2 H (u₁, u₂))⁻¹ ^ 2) volume ∧
      (∫ u₁ : ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H (u₁, u₂))⁻¹ ^ 2) =
        (Real.pi / 2) * Real.sqrt (2 / a) * A ^ (-(3 / 2 : ℝ)) := by
    intro u₂ A
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let c : ℝ := Real.sqrt (2 * A / a)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hshift : ∀ u₁ : ℝ,
        (1 + (1 / 2 : ℝ) * quadForm2 H (u₁, u₂))⁻¹ ^ 2 =
          A⁻¹ ^ 2 * ((1 + ((u₁ + (b / a) * u₂) / c) ^ 2)⁻¹) ^ 2 := by
      intro u₁
      rw [hquad (u₁, u₂)]
      have hc2 : c ^ 2 = 2 * A / a := Real.sq_sqrt (by positivity)
      have hinside : 1 + (1 / 2 : ℝ) * (a * (u₁ + b / a * u₂) ^ 2 + D / a * u₂ ^ 2) =
          A * (1 + ((u₁ + b / a * u₂) / c) ^ 2) := by
        rw [div_pow, hc2]
        have hpart : A * ((u₁ + b / a * u₂) ^ 2 / (2 * A / a)) =
            (1 / 2 : ℝ) * (a * (u₁ + b / a * u₂) ^ 2) := by
          field_simp [ne_of_gt hH00, ne_of_gt hA_pos]
        conv_rhs => rw [mul_add, mul_one, hpart]
        dsimp [A]
        ring
      rw [hinside, mul_inv, mul_pow]
    have hbase : Integrable (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) volume := by
      have hcont : Continuous (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) :=
        (Continuous.inv₀ (by fun_prop) fun t => by positivity).pow 2
      refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      have hle1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    have hcomp_int : Integrable (fun u₁ : ℝ => ((1 + ((u₁ + (b / a) * u₂) / c) ^ 2)⁻¹) ^ 2) volume := by
      have h1 : Integrable (fun x : ℝ => ((1 + (c⁻¹ * x) ^ 2)⁻¹) ^ 2) volume :=
        hbase.comp_mul_left' (inv_ne_zero (ne_of_gt hc_pos))
      have h2 := h1.comp_add_right ((b / a) * u₂)
      refine h2.congr (ae_of_all _ fun u₁ => by simp [div_eq_inv_mul])
    constructor
    · refine (hcomp_int.const_mul (A⁻¹ ^ 2)).congr (ae_of_all _ fun u₁ => (hshift u₁).symm)
    · have hcongr : (∫ u₁ : ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H (u₁, u₂))⁻¹ ^ 2) =
          A⁻¹ ^ 2 * ∫ u₁ : ℝ, ((1 + (c⁻¹ * (u₁ + (b / a) * u₂)) ^ 2)⁻¹) ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u₁ => ?_)
        dsimp only
        rw [hshift u₁, div_eq_inv_mul]
      rw [hcongr, integral_add_right_eq_self (f := fun x : ℝ => ((1 + (c⁻¹ * x) ^ 2)⁻¹) ^ 2) ((b / a) * u₂),
        Measure.integral_comp_mul_left (g := fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) c⁻¹,
        integral_inv_one_add_sq_sq, inv_inv, abs_of_pos hc_pos, smul_eq_mul]
      have hc_split : c = Real.sqrt (2 / a) * Real.sqrt A := by
        dsimp [c]
        rw [show 2 * A / a = (2 / a) * A by ring, Real.sqrt_mul (by positivity)]
      rw [hc_split]
      have hpowA : A⁻¹ ^ 2 * Real.sqrt A = A ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast A 2, ← Real.rpow_neg (le_of_lt hA_pos),
          ← Real.rpow_add hA_pos]
        norm_num
      have hrearr : A⁻¹ ^ 2 * (Real.sqrt (2 / a) * Real.sqrt A * (Real.pi / 2)) =
          (Real.pi / 2) * Real.sqrt (2 / a) * (A⁻¹ ^ 2 * Real.sqrt A) := by ring
      rw [hrearr, hpowA]
  let c₂ : ℝ := Real.sqrt (2 * a / D)
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
  have houter_base : Integrable (fun s : ℝ => (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) volume := by
    have hcont : Continuous (fun s : ℝ => (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) fun s => Or.inl (by positivity)
    refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _), Real.rpow_neg (le_of_lt hpos),
      inv_le_inv₀ (Real.rpow_pos_of_pos hpos _) hpos]
    calc
      1 + s ^ 2 = (1 + s ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + s ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg s]) (by norm_num)
  have houter_eq : ∀ u₂ : ℝ,
      (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + (c₂⁻¹ * u₂) ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro u₂
    congr 1
    have hc2 : c₂ ^ 2 = 2 * a / D := Real.sq_sqrt (by positivity)
    rw [mul_pow, inv_pow, hc2]
    field_simp [ne_of_gt hH00, ne_of_gt hHdet]
  have houter_int : Integrable (fun u₂ : ℝ => (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ))) volume :=
    (houter_base.comp_mul_left' (inv_ne_zero (ne_of_gt hc₂_pos))).congr
      (ae_of_all _ fun u₂ => (houter_eq u₂).symm)
  have houter_val : (∫ u₂ : ℝ, (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ))) = 2 * c₂ := by
    have h1 : (∫ u₂ : ℝ, (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ))) =
        ∫ u₂ : ℝ, (1 + (c₂⁻¹ * u₂) ^ 2) ^ (-(3 / 2 : ℝ)) :=
      integral_congr_ae (ae_of_all _ houter_eq)
    rw [h1, Measure.integral_comp_mul_left (g := fun s : ℝ => (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) c₂⁻¹,
      integral_one_add_sq_rpow_neg_three_halves, inv_inv, abs_of_pos hc₂_pos, smul_eq_mul]
    ring
  let g : ℝ × ℝ → ℝ := fun u => (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2
  have hg_cont : Continuous g := by
    dsimp [g, quadForm2]
    refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun u => ?_) 2
    rw [show H 0 0 * u.1 ^ 2 + (H 0 1 + H 1 0) * u.1 * u.2 + H 1 1 * u.2 ^ 2 = quadForm2 H u from rfl,
      hquad u]
    positivity
  have hg_nn : ∀ u : ℝ × ℝ, 0 ≤ g u := fun u => sq_nonneg _
  have hg_swap_int : Integrable (fun p : ℝ × ℝ => g (p.2, p.1)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.2, p.1)) (volume.prod volume) :=
      (hg_cont.comp continuous_swap).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun u₂ => (hinner_eval u₂).1, ?_⟩
    have hnorm_eq : (fun u₂ : ℝ => ∫ u₁ : ℝ, ‖g (u₁, u₂)‖) =
        fun u₂ : ℝ => (Real.pi / 2) * Real.sqrt (2 / a) * (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      ext u₂
      have h1 : (∫ u₁ : ℝ, ‖g (u₁, u₂)‖) = ∫ u₁ : ℝ, g (u₁, u₂) :=
        integral_congr_ae (ae_of_all _ fun u₁ => Real.norm_of_nonneg (hg_nn _))
      rw [h1]; exact (hinner_eval u₂).2
    rw [hnorm_eq]
    exact houter_int.const_mul _
  have hmp_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hg_int : Integrable g (volume.prod volume) := by
    have hcomp : g = (fun p : ℝ × ℝ => g (p.2, p.1)) ∘ Prod.swap := by ext ⟨x, y⟩; rfl
    rw [hcomp]
    exact (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hg_swap_int
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  refine ⟨by rwa [hvol_eq], ?_⟩
  have hswap_eq : (∫ u : ℝ × ℝ, g u) = ∫ p : ℝ × ℝ, g (p.2, p.1) := by
    rw [hvol_eq]
    have := hmp_swap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding) g
    exact this.symm
  rw [show (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) = ∫ u : ℝ × ℝ, g u from rfl,
    hswap_eq, hvol_eq, integral_prod _ hg_swap_int]
  have hinner_subst : (∫ u₂ : ℝ, ∫ u₁ : ℝ, g (u₁, u₂)) =
      (Real.pi / 2) * Real.sqrt (2 / a) * ∫ u₂ : ℝ, (1 + (D / (2 * a)) * u₂ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u₂ => (hinner_eval u₂).2)
  rw [hinner_subst, houter_val]
  have hsqrt_prod : Real.sqrt (2 / a) * c₂ = 2 / Real.sqrt D := by
    dsimp [c₂]
    rw [← Real.sqrt_mul (by positivity)]
    have ha_ne : a ≠ 0 := ne_of_gt hH00
    have hD_ne0 : D ≠ 0 := ne_of_gt hHdet
    have : 2 / a * (2 * a / D) = 4 / D := by field_simp [ha_ne, hD_ne0]; norm_num
    rw [this, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hD_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hHdet)
  calc
    1 / (4 * Real.pi) * (Real.pi / 2 * Real.sqrt (2 / a) * (2 * c₂))
        = 1 / 4 * (Real.sqrt (2 / a) * c₂) := by field_simp [hpi_ne]
    _ = 1 / 4 * (2 / Real.sqrt D) := by rw [hsqrt_prod]
    _ = 1 / (2 * Real.sqrt D) := by field_simp [hD_ne]; ring

/-! ### Theorem 4.2: Anisotropic Contact Orientation Ordering -/

theorem thm_4_2_anisotropic_orientation_ordering_proved :
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ,
      (Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det =
        (lam₁ + μ₁) * (lam₂ + μ₂) + (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2) ∧
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ, 0 ≤ lam₂ → lam₂ ≤ lam₁ → 0 ≤ μ₂ → μ₂ ≤ μ₁ → 0 < lam₂ + μ₂ →
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det) ^ (-(1 / 2 : ℝ)) ≤
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 0 * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 0).transpose).det) ^ (-(1 / 2 : ℝ))) ∧
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ, 0 ≤ lam₂ → lam₂ < lam₁ → 0 ≤ μ₂ → μ₂ < μ₁ → 0 < lam₂ + μ₂ →
      Real.sin θ ≠ 0 →
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det)
          ^ (-(1 / 2 : ℝ)) <
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 0 * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 0).transpose).det) ^ (-(1 / 2 : ℝ))) ∧
    (∀ (a b : ℝ) (p : ℕ), 0 < a → 0 < b →
      (p : ℝ) / (2 * Real.sqrt (((a⁻¹ + b⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) =
        (p : ℝ) * a * b / (2 * (a + b))) := by
  have hdet_id : ∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ,
      (Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det =
        (lam₁ + μ₁) * (lam₂ + μ₂) + (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2 := by
    intro lam₁ lam₂ μ₁ μ₂ θ
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      rotMat2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ite_true, ite_false,
      zero_ne_one, one_ne_zero]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    ring_nf
    linear_combination (lam₁ * μ₂ + lam₂ * μ₁ + μ₁ * μ₂ * (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1)) * hsc
  refine ⟨hdet_id, ?_, ?_, ?_⟩
  · intro lam₁ lam₂ μ₁ μ₂ θ hl2 hll hμ2 hμμ hsum
    rw [hdet_id lam₁ lam₂ μ₁ μ₂ θ, hdet_id lam₁ lam₂ μ₁ μ₂ 0, Real.sin_zero]
    have h0_pos : 0 < (lam₁ + μ₁) * (lam₂ + μ₂) := by nlinarith
    have hle : (lam₁ + μ₁) * (lam₂ + μ₂) ≤
        (lam₁ + μ₁) * (lam₂ + μ₂) + (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2 := by
      have ha : 0 ≤ lam₁ - lam₂ := by linarith
      have hb : 0 ≤ μ₁ - μ₂ := by linarith
      have h1 : 0 ≤ (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2 := by positivity
      linarith
    simpa using Real.rpow_le_rpow_of_nonpos h0_pos hle (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  · intro lam₁ lam₂ μ₁ μ₂ θ hl2 hll hμ2 hμμ hsum hsin
    rw [hdet_id lam₁ lam₂ μ₁ μ₂ θ, hdet_id lam₁ lam₂ μ₁ μ₂ 0, Real.sin_zero]
    have h0_pos : 0 < (lam₁ + μ₁) * (lam₂ + μ₂) := by nlinarith
    have hlt : (lam₁ + μ₁) * (lam₂ + μ₂) <
        (lam₁ + μ₁) * (lam₂ + μ₂) + (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2 := by
      have ha : 0 < lam₁ - lam₂ := by linarith
      have hb : 0 < μ₁ - μ₂ := by linarith
      have hs : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hsin
      have hpos : 0 < (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2 := by positivity
      linarith
    simpa using Real.rpow_lt_rpow_of_neg h0_pos hlt (by norm_num : (-(1 / 2 : ℝ)) < 0)
  · intro a b p ha hb
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.sqrt_sq (by positivity)]
    have hab : a + b ≠ 0 := by linarith
    field_simp [ne_of_gt ha, ne_of_gt hb, hab]
    ring

/-! ### Theorem 4.3: Maxwell `3 × 3` Evanescent Projector -/

theorem thm_4_3_maxwell_evanescent_projector_proved {ξ₁ ξ₂ k : ℝ}
    (hk : 0 < k) (hξ : k ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2) :
    let P := maxwellEvanescentProj ξ₁ ξ₂ k
    let w := evanescentVec ξ₁ ξ₂ k
    let γ := Real.sqrt (ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2)
    let u_perp : Fin 3 → ℂ := ![-(ξ₂ : ℂ), (ξ₁ : ℂ), 0]
    let v_ev : Fin 3 → ℂ :=
      ![Complex.I * (γ : ℂ) * (ξ₁ : ℂ), Complex.I * (γ : ℂ) * (ξ₂ : ℂ), ((ξ₁ ^ 2 + ξ₂ ^ 2 : ℝ) : ℂ)]
    let σ_ev : ℝ := (2 * (ξ₁ ^ 2 + ξ₂ ^ 2) - k ^ 2) / k ^ 2
    (∑ i : Fin 3, w i * w i = (k : ℂ) ^ 2) ∧
    (P * P = P) ∧
    (Matrix.trace P = 2) ∧
    (P.mulVec w = 0) ∧
    (P.mulVec u_perp = u_perp) ∧
    ((P.conjTranspose * P).mulVec u_perp = u_perp) ∧
    (1 ≤ σ_ev) ∧
    ((P.conjTranspose * P).mulVec v_ev = ((σ_ev ^ 2 : ℝ) : ℂ) • v_ev) := by
  intro P w γ u_perp v_ev σ_ev
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk)
  have hγ_sq : γ ^ 2 = ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hγ_sq_C : (γ : ℂ) ^ 2 = (ξ₁ : ℂ) ^ 2 + (ξ₂ : ℂ) ^ 2 - (k : ℂ) ^ 2 := by
    exact_mod_cast hγ_sq
  have hww : ∑ i : Fin 3, w i * w i = (k : ℂ) ^ 2 := by
    rw [Fin.sum_univ_three]
    dsimp [w, evanescentVec]
    have : Complex.I * (γ : ℂ) * (Complex.I * (γ : ℂ)) = -(γ : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, hγ_sq_C]
    ring
  have hP_entry : ∀ i j : Fin 3, P i j = (if i = j then (1 : ℂ) else 0) - ((k : ℂ) ^ 2)⁻¹ * (w i * w j) := by
    intro i j
    dsimp [P, maxwellEvanescentProj, w]
    simp [Matrix.one_apply]
  have hP_mulVec : ∀ x : Fin 3 → ℂ,
      P.mulVec x = fun i => x i - ((k : ℂ) ^ 2)⁻¹ * (∑ j : Fin 3, w j * x j) * w i := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, hP_entry, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin 3, (if i = j then (1 : ℂ) else 0) * x j = x i := by simp
    have h2 : ∑ j : Fin 3, ((k : ℂ) ^ 2)⁻¹ * (w i * w j) * x j =
        ((k : ℂ) ^ 2)⁻¹ * (∑ j : Fin 3, w j * x j) * w i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
  have hP_idem_vec : ∀ x : Fin 3 → ℂ, P.mulVec (P.mulVec x) = P.mulVec x := by
    intro x
    have hdot : ∑ j : Fin 3, w j * P.mulVec x j = 0 := by
      rw [hP_mulVec]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hpull : ∑ j : Fin 3, w j * (((k : ℂ) ^ 2)⁻¹ * (∑ r : Fin 3, w r * x r) * w j) =
          ((k : ℂ) ^ 2)⁻¹ * (∑ r : Fin 3, w r * x r) * (∑ j : Fin 3, w j * w j) := by
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hww]
      have hcancel : ((k : ℂ) ^ 2)⁻¹ * (∑ r : Fin 3, w r * x r) * (k : ℂ) ^ 2 =
          ∑ r : Fin 3, w r * x r := by
        field_simp [hk_ne]
      rw [hcancel, sub_self]
    rw [hP_mulVec (P.mulVec x)]
    ext i
    rw [hdot, mul_zero, zero_mul, sub_zero]
  have hP_idem : P * P = P := by
    ext i j
    have h := congrFun (hP_idem_vec (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single] using h
  have hPconj_mulVec : ∀ y : Fin 3 → ℂ,
      P.conjTranspose.mulVec y =
        fun i => y i - ((k : ℂ) ^ 2)⁻¹ * (∑ j : Fin 3, star (w j) * y j) * star (w i) := by
    intro y
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hP_entry, star_sub,
      star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin 3, (starRingEnd ℂ (if j = i then (1 : ℂ) else 0)) * y j = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2' : ∑ j : Fin 3, ((k : ℂ) ^ 2)⁻¹ * ((starRingEnd ℂ) (w j) * (starRingEnd ℂ) (w i)) * y j =
        ((k : ℂ) ^ 2)⁻¹ * (∑ j : Fin 3, (starRingEnd ℂ) (w j) * y j) * (starRingEnd ℂ) (w i) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← h2']
  have hPu : P.mulVec u_perp = u_perp := by
    rw [hP_mulVec]
    have hdot : ∑ j : Fin 3, w j * u_perp j = 0 := by
      rw [Fin.sum_univ_three]; dsimp [w, evanescentVec, u_perp]; ring
    ext i; rw [hdot, mul_zero, zero_mul, sub_zero]
  refine ⟨hww, hP_idem, ?_, ?_, hPu, ?_, ?_, ?_⟩
  · -- trace P = 2
    simp only [Matrix.trace, Matrix.diag_apply, hP_entry, ↓reduceIte, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [hww, inv_mul_cancel₀ (pow_ne_zero 2 hk_ne)]
    norm_num
  · -- P.mulVec w = 0
    rw [hP_mulVec]
    ext i
    rw [hww, inv_mul_cancel₀ (pow_ne_zero 2 hk_ne), one_mul, sub_self]
    rfl
  · -- (Pᴴ * P).mulVec u_perp = u_perp
    rw [← Matrix.mulVec_mulVec, hPu, hPconj_mulVec]
    have hdot : ∑ j : Fin 3, star (w j) * u_perp j = 0 := by
      rw [Fin.sum_univ_three]; dsimp [w, evanescentVec, u_perp]
      simp [Complex.conj_ofReal]; ring
    ext i; rw [hdot, mul_zero, zero_mul, sub_zero]
  · -- 1 ≤ σ_ev
    dsimp [σ_ev]
    rw [one_le_div (by positivity)]
    linarith
  · -- (Pᴴ * P).mulVec v_ev = σ_ev^2 • v_ev
    rw [← Matrix.mulVec_mulVec]
    have hPv : P.mulVec v_ev =
        fun i => if i = 2 then (σ_ev : ℂ) * v_ev 2 else -(σ_ev : ℂ) * v_ev i := by
      rw [hP_mulVec]
      have hγ_def : Real.sqrt (ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2) = γ := rfl
      have hdot : ∑ j : Fin 3, w j * v_ev j =
          2 * Complex.I * (γ : ℂ) * ((ξ₁ : ℂ) ^ 2 + (ξ₂ : ℂ) ^ 2) := by
        rw [Fin.sum_univ_three]; dsimp [w, evanescentVec, v_ev]; rw [hγ_def]; push_cast; ring
      ext i
      rw [hdot]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
        dsimp [w, evanescentVec, v_ev, σ_ev]
        push_cast; field_simp [hk_ne]; ring
      · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
        dsimp [w, evanescentVec, v_ev, σ_ev]
        push_cast; field_simp [hk_ne]; ring
      · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]
        dsimp [w, evanescentVec, v_ev, σ_ev]
        rw [hγ_def]; push_cast; field_simp [hk_ne]
        ring_nf
        rw [Complex.I_sq, hγ_sq_C]
        ring
    rw [hPv, hPconj_mulVec]
    have hγ_def : Real.sqrt (ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2) = γ := rfl
    have hdot2 : ∑ j : Fin 3, star (w j) *
        (if j = 2 then (σ_ev : ℂ) * v_ev 2 else -(σ_ev : ℂ) * v_ev j) =
        -2 * Complex.I * (γ : ℂ) * ((ξ₁ : ℂ) ^ 2 + (ξ₂ : ℂ) ^ 2) * (σ_ev : ℂ) := by
      rw [Fin.sum_univ_three]
      dsimp [w, evanescentVec, v_ev]
      rw [hγ_def]
      simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
      push_cast
      ring
    ext i
    rw [hdot2]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul]
      dsimp [w, evanescentVec, v_ev, σ_ev]
      simp only [Complex.conj_ofReal]
      push_cast; field_simp [hk_ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul]
      dsimp [w, evanescentVec, v_ev, σ_ev]
      simp only [Complex.conj_ofReal]
      push_cast; field_simp [hk_ne]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      dsimp [w, evanescentVec, v_ev, σ_ev]
      rw [hγ_def]
      simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
      push_cast; field_simp [hk_ne]
      ring_nf
      rw [Complex.I_sq, hγ_sq_C]
      ring

end MaxwellCapacity
