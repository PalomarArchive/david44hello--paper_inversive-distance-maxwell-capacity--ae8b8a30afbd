/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
public import MaxwellCapacity.Defs.Inputs
import MaxwellCapacity.Proofs.KelvinSommerfeld
import MaxwellCapacity.Proofs.CapacityCurvature
import MaxwellCapacity.Proofs.RelaysCore
import MaxwellCapacity.Proofs.RelaysNetwork
import MaxwellCapacity.Proofs.GravityBinary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace MaxwellCapacity

open Filter Asymptotics MeasureTheory
open scoped InnerProductSpace BigOperators Topology

/-! ### Auxiliary Lemmas for Model Witnesses and Headline Deductions -/

private lemma harmDeg_div_sqrt_tendsto :
    Tendsto (fun n : ℕ => (harmDeg n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => 1 - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ))
    (h := fun _ : ℕ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hsq_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsq_top)
    simpa using h1
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hlt : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by
      have h := Nat.lt_succ_sqrt n
      nlinarith
    have hge : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (harmDeg n : ℝ) + 1 := by
      dsimp [harmDeg]
      rw [← Real.sqrt_sq (show 0 ≤ (Nat.sqrt n : ℝ) + 1 by positivity)]
      apply Real.sqrt_le_sqrt
      have hreal : ((n + 1 : ℕ) : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
      push_cast at hreal ⊢; linarith
    rw [le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
    linarith
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : (Nat.sqrt n) ^ 2 ≤ n + 1 := by
      have := Nat.sqrt_le n; nlinarith
    have hle_sqrt : (harmDeg n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      dsimp [harmDeg]
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hle
    exact (div_le_one hpos).mpr hle_sqrt

private lemma exp_sqrt_seq_props {c : ℝ} (hc : 0 < c) :
    let s : ℕ → ℝ := fun n => Real.exp (-c * Real.sqrt ((n + 1 : ℕ) : ℝ))
    (∀ n, 0 < s n) ∧
    Antitone s ∧
    Tendsto s atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds c) ∧
    Tendsto (fun t : ℝ => (svCount s t : ℝ) / t ^ 2) atTop (nhds (1 / c ^ 2)) := by
  intro s
  have hpos : ∀ n, 0 < s n := fun n => Real.exp_pos _
  have hanti : Antitone s := by
    intro m n hmn
    dsimp [s]
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hmn)
    nlinarith
  have htend : Tendsto s atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) hsq)
  have hslope : Tendsto (fun n : ℕ => (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds c) := by
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp [s]
    rw [Real.log_exp, neg_mul, neg_neg, mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
  have hcount : Tendsto (fun t : ℝ => (svCount s t : ℝ) / t ^ 2) atTop (nhds (1 / c ^ 2)) :=
    (thm_3_1_slope_iff_count_proved hpos hanti htend hc).mp hslope
  exact ⟨hpos, hanti, htend, hslope, hcount⟩

private lemma exp_sqrt_sum_lower (c : ℝ) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      -(2 / 3 : ℝ) * c * (n : ℝ) * Real.sqrt (n : ℝ) - ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤
        ∑ j ∈ Finset.range n, (-c * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
  -- Use elementary integral upper bound: ∑_{j=0}^{n-1} √(j+1) ≤ (2/3) * (n + 1)^{3/2}
  have hsum_ub : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
        (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) +
            Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          (2 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) := by
        -- Square both sides: ((2n + 5)/3)^2 * (n + 1) ≤ (4/9) * (n + 2)^3
        have hlhs_nn : 0 ≤ (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) +
            Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
        have hrhs_nn : 0 ≤ (2 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ) := by positivity
        have hsq : ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) +
            Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
            ((2 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) ^ 2 := by
          have hs1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
          have hs2 : Real.sqrt ((n + 2 : ℕ) : ℝ) ^ 2 = ((n + 2 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
          have h1 : ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) +
              Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 =
              ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
          have h2 : ((2 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) ^ 2 =
              (4 / 9 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 2 : ℕ) : ℝ) ^ 2 := by ring
          rw [h1, h2, hs1, hs2]
          push_cast
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        nlinarith [sq_nonneg (((2 / 3 : ℝ) * ((n + 2 : ℕ) : ℝ) * Real.sqrt ((n + 2 : ℕ) : ℝ)) -
          ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)))]
      linarith
  -- Compare (n + 1)√(n + 1) / (n√n) → 1
  have hrat : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have ha : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at ha
      refine ha.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0]
    simpa using h1.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h1)
  intro ε hε
  filter_upwards [hrat.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + 3 * ε / (2 * c) by
      have : 0 < 3 * ε / (2 * c) := by positivity
      linarith)),
    Filter.eventually_ge_atTop 1] with n hratn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_div : Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := Real.sqrt_div (by positivity) (n : ℝ)
  rw [hsqrt_div] at hratn
  have hprod : ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      (1 + 3 * ε / (2 * c)) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hden : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    have h1 : (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) <
        1 + 3 * ε / (2 * c) := by
      convert hratn using 1; ring
    exact le_of_lt ((div_lt_iff₀ hden).mp h1)
  have hsum_eq : ∑ j ∈ Finset.range n, (-c * Real.sqrt ((j + 1 : ℕ) : ℝ)) =
      -c * ∑ j ∈ Finset.range n, Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
  rw [hsum_eq]
  have h1 := hsum_ub n
  have h2 : c * ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      ((2 / 3 : ℝ) * c + ε) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hrew : c * ((2 / 3 : ℝ) * ((1 + 3 * ε / (2 * c)) * ((n : ℝ) * Real.sqrt (n : ℝ)))) =
        ((2 / 3 : ℝ) * c + ε) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      field_simp [ne_of_gt hc]
    calc
      c * ((2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))
          = c * ((2 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))) := by ring
      _ ≤ c * ((2 / 3 : ℝ) * ((1 + 3 * ε / (2 * c)) * ((n : ℝ) * Real.sqrt (n : ℝ)))) := by gcongr
      _ = ((2 / 3 : ℝ) * c + ε) * ((n : ℝ) * Real.sqrt (n : ℝ)) := hrew
  nlinarith

private lemma waterFillCap_ge_log_vol {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s)
    {P : ℝ} (hP : 1 < P) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * (∑ j ∈ Finset.range n, Real.log (s j)) ≤
      waterFillCap s P := by
  let p : ℕ → ℝ := fun j => if j < n then P / (n : ℝ) else 0
  have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_alloc : IsPowerAlloc P p := by
    refine ⟨fun j => by dsimp [p]; split_ifs <;> positivity, ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range n) fun j hj => by
        dsimp [p]; exact ite_eq_right_iff.mpr fun h => absurd (Finset.mem_range.mpr h) hj
    · rw [tsum_eq_sum (s := Finset.range n) fun j hj => by
        dsimp [p]; exact ite_eq_right_iff.mpr fun h => absurd (Finset.mem_range.mpr h) hj]
      have : ∑ j ∈ Finset.range n, p j = ∑ _j ∈ Finset.range n, (P / (n : ℝ)) :=
        Finset.sum_congr rfl fun j hj => by
          dsimp [p]; exact ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hj) h
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hn_r)]
  have hbdd : BddAbove {v : ℝ | ∃ q : ℕ → ℝ, IsPowerAlloc P q ∧
      v = ∑' j, Real.log (1 + q j * (s j) ^ 2)} := by
    refine ⟨(s 0) ^ 2 * P, ?_⟩
    rintro v ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
    have hpt : ∀ j, Real.log (1 + q j * (s j) ^ 2) ≤ (s 0) ^ 2 * q j := fun j => by
      have h1 : Real.log (1 + q j * (s j) ^ 2) ≤ q j * (s j) ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + q j * (s j) ^ 2 by nlinarith [hq_nn j, sq_nonneg (s j)])]
      have h2 : (s j) ^ 2 ≤ (s 0) ^ 2 := by nlinarith [hs_anti (Nat.zero_le j), hs_pos j, hs_pos 0]
      nlinarith [hq_nn j]
    have hsum_q := Summable.of_nonneg_of_le
      (fun j => Real.log_nonneg (by nlinarith [hq_nn j, sq_nonneg (s j)])) hpt (hq_sum.mul_left _)
    calc ∑' j, Real.log (1 + q j * (s j) ^ 2)
        ≤ ∑' j, (s 0) ^ 2 * q j := hsum_q.tsum_le_tsum hpt (hq_sum.mul_left _)
      _ = (s 0) ^ 2 * ∑' j, q j := tsum_mul_left
      _ ≤ (s 0) ^ 2 * P := by gcongr
  have hval : ∑' j : ℕ, Real.log (1 + p j * (s j) ^ 2) =
      ∑ j ∈ Finset.range n, Real.log (1 + (P / (n : ℝ)) * (s j) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range n) fun j hj => by
      dsimp [p]; rw [ite_eq_right_iff.mpr fun h => absurd (Finset.mem_range.mpr h) hj]; simp]
    refine Finset.sum_congr rfl fun j hj => by
      dsimp [p]; rw [ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hj) h]
  have hge_sum : (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * (∑ j ∈ Finset.range n, Real.log (s j)) ≤
      ∑ j ∈ Finset.range n, Real.log (1 + (P / (n : ℝ)) * (s j) ^ 2) := by
    have hpt : ∀ j ∈ Finset.range n,
        Real.log (P / (n : ℝ)) + 2 * Real.log (s j) ≤
          Real.log (1 + (P / (n : ℝ)) * (s j) ^ 2) := by
      intro j _
      have hsj := hs_pos j
      have hpos : 0 < (P / (n : ℝ)) * (s j) ^ 2 := by positivity
      have h1 := Real.log_le_log hpos (show (P / (n : ℝ)) * (s j) ^ 2 ≤ 1 + (P / (n : ℝ)) * (s j) ^ 2 by linarith)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      norm_num at h1; linarith
    calc
      (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * (∑ j ∈ Finset.range n, Real.log (s j))
          = ∑ j ∈ Finset.range n, (Real.log (P / (n : ℝ)) + 2 * Real.log (s j)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range n, Real.log (1 + (P / (n : ℝ)) * (s j) ^ 2) := Finset.sum_le_sum hpt
  exact le_trans hge_sum (hval ▸ le_csSup hbdd ⟨p, hp_alloc, rfl⟩)

private lemma waterFillCap_mono_P {s : ℕ → ℝ} (hs_anti : Antitone s) (hs_nn : ∀ n, 0 ≤ s n)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) :
    waterFillCap s P₁ ≤ waterFillCap s P₂ := by
  dsimp [waterFillCap]
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨(s 0) ^ 2 * P₂, ?_⟩
    rintro v ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
    have hpt : ∀ n, Real.log (1 + q n * (s n) ^ 2) ≤ (s 0) ^ 2 * q n := fun n => by
      have h1 : Real.log (1 + q n * (s n) ^ 2) ≤ q n * (s n) ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + q n * (s n) ^ 2 by nlinarith [hq_nn n, sq_nonneg (s n)])]
      have h2 : (s n) ^ 2 ≤ (s 0) ^ 2 := by nlinarith [hs_anti (Nat.zero_le n), hs_nn n, hs_nn 0]
      nlinarith [hq_nn n]
    have hsum_q := Summable.of_nonneg_of_le
      (fun n => Real.log_nonneg (by nlinarith [hq_nn n, sq_nonneg (s n)])) hpt (hq_sum.mul_left _)
    calc ∑' n, Real.log (1 + q n * (s n) ^ 2)
        ≤ ∑' n, (s 0) ^ 2 * q n := hsum_q.tsum_le_tsum hpt (hq_sum.mul_left _)
      _ = (s 0) ^ 2 * ∑' n, q n := tsum_mul_left
      _ ≤ (s 0) ^ 2 * P₂ := by gcongr
  · exact ⟨0, fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp [hP₁]⟩, by simp⟩
  · rintro v ⟨p, ⟨hp_nn, hp_sum, hp_le⟩, rfl⟩
    exact ⟨p, ⟨hp_nn, hp_sum, le_trans hp_le hP⟩, rfl⟩

private def stdConjC : Conjugation ℂ where
  toFun :=
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' := fun c x => map_mul (starRingEnd ℂ) c x
      cont := Complex.continuous_conj }
  involutive := fun x => Complex.conj_conj x
  inner_conj := fun x y => by
    simp [RCLike.inner_apply, map_mul]

/-! ### Part II: Non-Vacuity Consistency Witnesses (`nv_*`) -/

theorem nv_scalar_helmholtz_input_proved :
    Nonempty (ScalarHelmholtzInput 1 1 (5 / 2) 1) := by
  let h : ℝ := inversiveDist 1 1 (5 / 2)
  have hh_pos : 0 < h := by
    have hh_eq : h = Real.log 4 := thm_2_2_near_field_tightening_4a_over_g_proved.2.2.2.1
    rw [hh_eq]; exact Real.log_pos (by norm_num)
  let s : ℕ → ℝ := fun n => Real.exp (-h * (harmDeg n : ℝ)) / (2 * (harmDeg n : ℝ) + 1)
  have hs_pos : ∀ n, 0 < s n := fun n => by dsimp [s]; positivity
  have hs_anti : Antitone s := by
    intro m n hmn
    dsimp [s]
    have hdeg : harmDeg m ≤ harmDeg n := Nat.sqrt_le_sqrt hmn
    have hdeg_r : (harmDeg m : ℝ) ≤ (harmDeg n : ℝ) := by exact_mod_cast hdeg
    have hnum : Real.exp (-h * (harmDeg n : ℝ)) ≤ Real.exp (-h * (harmDeg m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hden : 2 * (harmDeg m : ℝ) + 1 ≤ 2 * (harmDeg n : ℝ) + 1 := by linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hs_tend : Tendsto s atTop (nhds 0) := by
    have hdeg_top : Tendsto (fun n : ℕ => (harmDeg n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b ^ 2, fun n hn => (Nat.le_sqrt).mpr (by simpa [sq] using hn)⟩)
    refine squeeze_zero (fun n => le_of_lt (hs_pos n)) (fun n => ?_)
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (show -h < 0 by linarith) hdeg_top))
    dsimp [s]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (harmDeg n)])
  have hE_neg : IsNegligibleSV (fun _ : ℕ => (0 : ℝ)) := by
    refine ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, tendsto_const_nhds, fun Λ _ => ?_⟩
    have h0 : ∀ t : ℝ, svCount (fun _ : ℕ => (0 : ℝ)) (Λ * t) = 0 := by
      intro t
      have hempty : {n : ℕ | Real.exp (-(Λ * t)) < (0 : ℝ)} = ∅ := by
        ext n; simp [not_lt.mpr (le_of_lt (Real.exp_pos _))]
      simp [svCount, hempty]
    simp [h0]
  exact ⟨{
    ha := by norm_num
    hb := by norm_num
    hd := by norm_num
    hk := by norm_num
    s_k := s
    hs_k_pos := hs_pos
    hs_k_anti := hs_anti
    hs_k_tendsto := hs_tend
    s_0 := s
    hs_0_pos := hs_pos
    hs_0_anti := hs_anti
    hs_0_tendsto := hs_tend
    s_E := fun _ => 0
    hE_neg := hE_neg
    c_kelvin_lo := 1
    c_kelvin_hi := 1
    hc_kelvin_lo := by norm_num
    hc_kelvin_hi := by norm_num
    hs_0_bounds := fun n => by simp [s, h]
    c_fac_lo := 1
    c_fac_hi := 1
    hc_fac_lo := by norm_num
    hc_fac_hi := by norm_num
    h_weyl_upper := fun r₁ r₂ => by simpa using hs_anti (Nat.le_add_right r₁ r₂)
    h_weyl_lower := fun r₁ r₂ => by simpa using hs_anti (Nat.le_add_right r₁ r₂)
  }⟩

theorem nv_vector_maxwell_input_proved :
    Nonempty (VectorMaxwellInput 1 1 (5 / 2) 1 2) := by
  let h : ℝ := inversiveDist 1 1 (5 / 2)
  have hh_eq : h = Real.log 4 := thm_2_2_near_field_tightening_4a_over_g_proved.2.2.2.1
  have hh_pos : 0 < h := by rw [hh_eq]; exact Real.log_pos (by norm_num)
  have hc_pos : 0 < h / Real.sqrt 2 := by positivity
  obtain ⟨hs_pos, hs_anti, hs_tend, _, hs_count⟩ := exp_sqrt_seq_props hc_pos
  have hcount_val : 1 / (h / Real.sqrt 2) ^ 2 = (2 : ℝ) / h ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [ne_of_gt hh_pos]
  rw [hcount_val] at hs_count
  refine ⟨{
    ha := by norm_num
    hb := by norm_num
    hd := by norm_num
    hk := by norm_num
    hp := Or.inr rfl
    s := fun n => Real.exp (-(h / Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ))
    hs_pos := hs_pos
    hs_anti := hs_anti
    hs_tendsto := hs_tend
    h_collar_upper := fun ε hε => ?_
    h_collar_lower := fun ε hε => ?_
  }⟩
  · -- Pick a_hi = b_hi = 1 + δ with δ = min (ε/2) (1/8)
    let δ : ℝ := min (ε / 2) (1 / 8)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
    refine ⟨1 + δ, 1 + δ, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    -- inversiveDist (1+δ) (1+δ) (5/2) < h, so 2/h^2 < 2/h_hi^2
    have harg_lt : inversiveArg (1 + δ) (1 + δ) (5 / 2) < inversiveArg 1 1 (5 / 2) := by
      dsimp [inversiveArg]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have harg_gt1 : 1 < inversiveArg (1 + δ) (1 + δ) (5 / 2) := by
      dsimp [inversiveArg]; rw [one_lt_div (by positivity)]; nlinarith
    have hh_hi_pos : 0 < inversiveDist (1 + δ) (1 + δ) (5 / 2) := Real.arcosh_pos harg_gt1
    have hh_lt : inversiveDist (1 + δ) (1 + δ) (5 / 2) < h := by
      dsimp [h, inversiveDist]
      exact Real.strictMonoOn_arcosh (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) harg_lt
    have hinv_lt : (2 : ℝ) / h ^ 2 < (2 : ℝ) / (inversiveDist (1 + δ) (1 + δ) (5 / 2)) ^ 2 + ε := by
      have h1 : (2 : ℝ) / h ^ 2 < (2 : ℝ) / (inversiveDist (1 + δ) (1 + δ) (5 / 2)) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact (hs_count.eventually (gt_mem_nhds hinv_lt)).mono fun t ht => le_of_lt ht
  · -- Pick a_lo = b_lo = 1 - δ with δ = min (ε/2) (1/8)
    let δ : ℝ := min (ε / 2) (1 / 8)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
    refine ⟨1 - δ, 1 - δ, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    have h1d : 0 < 1 - δ := by linarith
    have harg_gt : inversiveArg 1 1 (5 / 2) < inversiveArg (1 - δ) (1 - δ) (5 / 2) := by
      dsimp [inversiveArg]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have harg1_gt1 : 1 < inversiveArg 1 1 (5 / 2) := by dsimp [inversiveArg]; norm_num
    have hh_gt : h < inversiveDist (1 - δ) (1 - δ) (5 / 2) := by
      dsimp [h, inversiveDist]
      exact Real.strictMonoOn_arcosh (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) harg_gt
    have hh_lo_pos : 0 < inversiveDist (1 - δ) (1 - δ) (5 / 2) := lt_trans hh_pos hh_gt
    have hinv_gt : (2 : ℝ) / (inversiveDist (1 - δ) (1 - δ) (5 / 2)) ^ 2 - ε < (2 : ℝ) / h ^ 2 := by
      have h1 : (2 : ℝ) / (inversiveDist (1 - δ) (1 - δ) (5 / 2)) ^ 2 < (2 : ℝ) / h ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact (hs_count.eventually (lt_mem_nhds hinv_gt)).mono fun t ht => le_of_lt ht

theorem nv_curvature_aperture_input_proved :
    Nonempty (CurvatureApertureInput (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hH_entry : ∀ i j : Fin 2, H i j = if i = j then (2 : ℝ) else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [H, Matrix.smul_apply, Matrix.one_apply] <;> norm_num
  have hH_sym : H.IsSymm := by
    ext i j; simp [hH_entry, eq_comm]
  have hH00 : 0 < H 0 0 := by rw [hH_entry]; norm_num
  have hHdet : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2 := by simp [hH_entry]
  have hderj := thm_4_1_derjaguin_integral_exact_proved hH_sym hH00 hHdet
  have hfull_val : ((2 : ℝ) / (4 * Real.pi)) *
      (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) = 1 / 2 := by
    have h1 := hderj.2
    have hdet4 : H 0 0 * H 1 1 - H 0 1 ^ 2 = 4 := by simp [hH_entry]; norm_num
    rw [hdet4] at h1
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4] at h1
    calc
      ((2 : ℝ) / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2)
          = 2 * ((1 / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2)) := by ring
      _ = 2 * (1 / (2 * 2)) := by rw [h1]
      _ = 1 / 2 := by norm_num
  -- For any R ≥ 1, bound the tail ∫_{u ∉ [-R,R]^2} (1 + u₁^2 + u₂^2)^{-2} ≤ 4 * π / R^2 (using C_ext = 4!)
  have htail_box : ∀ R : ℝ, 1 ≤ R →
      ((2 : ℝ) / (4 * Real.pi)) *
        (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) -
      ((2 : ℝ) / (4 * Real.pi)) *
        (∫ u : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) ≤ 4 / R ^ 2 := by
    intro R hR
    let f : ℝ × ℝ → ℝ := fun u => (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2
    have hf_nn : ∀ u, 0 ≤ f u := fun u => sq_nonneg _
    have hf_int : Integrable f volume := hderj.1
    let S := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hdiff : (∫ u, f u) - (∫ u in S, f u) = ∫ u in Sᶜ, f u := by
      have hadd := integral_add_compl hS_meas hf_int
      linarith
    rw [← mul_sub, hdiff]
    -- Sᶜ ⊆ {u | R ≤ |u.1|} ∪ {u | R ≤ |u.2|}
    -- Even simpler: on Sᶜ, f u ≤ (1 + R^2/2 + u.2^2/2)^{-2}? Use 1 + u₁^2 + u₂^2 ≥ (R^2 / 2) * (1 + ...)
    -- Actually on Sᶜ, |u.1| > R or |u.2| > R, so u.1^2 + u.2^2 ≥ R^2!
    --Wait: for ANY u ∈ Sᶜ, 1 + u.1^2 + u.2^2 ≥ R^2, so (1 + u.1^2 + u.2^2)^{-2} ≤ (1/R^2) * ... no, (1+|u|^2)^{-1} isn't integrable in 2D!
    -- Instead use 1 + u₁² + u₂² ≥ (1 + u₁²/2)(1 + u₂²/2) ... no: (1 + u₁² + u₂²) ≥ R * √(1 + u₁²) ? No, use exact Fubini on {u | R < |u.1|} ∪ {u | R < |u.2|}!
    -- On {u | R < |u.1|}: f u = (1 + u₁² + u₂²)⁻² ≤ (u₁² + u₂²)⁻²? Better: ∫_{u₂} (1 + u₁² + u₂²)⁻² du₂ ≤ π (1 + u₁²)⁻³/², and ∫_{|u₁| > R} (1 + u₁²)⁻³/² du₁ ≤ 2 ∫_R^∞ u₁⁻³ du₁ = 1/R²!
    have hf_eq : ∀ u : ℝ × ℝ, f u = (1 + u.1 ^ 2 + u.2 ^ 2)⁻¹ ^ 2 := by
      intro u; dsimp [f, quadForm2]; simp [hH_entry]; ring_nf
    -- Bound f u on Sᶜ by (1_{|u.1| > R} + 1_{|u.2| > R}) * f u
    have hsub : Sᶜ ⊆ {u : ℝ × ℝ | R < |u.1|} ∪ {u : ℝ × ℝ | R < |u.2|} := by
      intro u hu
      simp only [Set.mem_compl_iff, S, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with (h1 | h1) | (h2 | h2)
      · left; exact lt_of_lt_of_le (by linarith) (neg_le_abs u.1)
      · left; exact lt_of_lt_of_le h1 (le_abs_self u.1)
      · right; exact lt_of_lt_of_le (by linarith) (neg_le_abs u.2)
      · right; exact lt_of_lt_of_le h2 (le_abs_self u.2)
    have hA_meas : MeasurableSet {u : ℝ × ℝ | R < |u.1|} :=
      measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable
    have hB_meas : MeasurableSet {u : ℝ × ℝ | R < |u.2|} :=
      measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
    have hint_compl : (∫ u in Sᶜ, f u) ≤
        (∫ u in {u : ℝ × ℝ | R < |u.1|}, f u) + (∫ u in {u : ℝ × ℝ | R < |u.2|}, f u) := by
      have hAB_eq : {u : ℝ × ℝ | R < |u.1|} ∪ {u : ℝ × ℝ | R < |u.2|} =
          {u : ℝ × ℝ | R < |u.1|} ∪ ({u : ℝ × ℝ | R < |u.2|} \ {u : ℝ × ℝ | R < |u.1|}) :=
        Set.union_sdiff_self.symm
      have hdisjAB : Disjoint {u : ℝ × ℝ | R < |u.1|} ({u : ℝ × ℝ | R < |u.2|} \ {u : ℝ × ℝ | R < |u.1|}) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
      calc
        ∫ u in Sᶜ, f u ≤ ∫ u in {u : ℝ × ℝ | R < |u.1|} ∪ {u : ℝ × ℝ | R < |u.2|}, f u :=
          setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn) hsub.eventuallyLE
        _ = (∫ u in {u : ℝ × ℝ | R < |u.1|}, f u) +
              (∫ u in ({u : ℝ × ℝ | R < |u.2|} \ {u : ℝ × ℝ | R < |u.1|}), f u) := by
          rw [hAB_eq, setIntegral_union hdisjAB (hB_meas.diff hA_meas)
            hf_int.integrableOn hf_int.integrableOn]
        _ ≤ (∫ u in {u : ℝ × ℝ | R < |u.1|}, f u) + (∫ u in {u : ℝ × ℝ | R < |u.2|}, f u) :=
          add_le_add le_rfl (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn) Set.sdiff_subset.eventuallyLE)
    -- Symmetry of f under Prod.swap makes the two integrals equal
    have hsym_int : (∫ u in {u : ℝ × ℝ | R < |u.2|}, f u) = ∫ u in {u : ℝ × ℝ | R < |u.1|}, f u := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
        Measure.measurePreserving_swap
      have hpre : Prod.swap ⁻¹' {u : ℝ × ℝ | R < |u.1|} = {u : ℝ × ℝ | R < |u.2|} := rfl
      rw [← hpre, ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f _]
      refine setIntegral_congr_fun hA_meas fun u _ => ?_
      rw [hf_eq, hf_eq]; dsimp [Prod.swap]; ring_nf
    -- Evaluate/bound ∫_{|u.1| > R} f u via Fubini: for fixed u₁, ∫ u₂, (1 + u₁² + u₂²)⁻² ≤ π * (1 + u₁²)⁻³/² (actually = (π/2) * (1 + u₁²)⁻³/²)
    -- Even simpler: (1 + u₁² + u₂²)⁻² ≤ (R² + u₂²)⁻¹ * (u₁² + 0)⁻¹? Wait: (1 + u₁² + u₂²)² ≥ (u₁²)^2? No, ≥ 4 * u₁² * (1 + u₂²)?
    -- CHECK: for ANY x, y ∈ ℝ with |x| ≥ R ≥ 1:
    -- 1 + x² + y² ≥ (x² / 2) + (1 + y²) ≥ ... actually (1 + x² + y²)² = (1 + x²)² + 2(1+x²)y² + y⁴ ≥ x² * (1 + y²) ?
    -- YES!! EVEN BETTER: (1 + x² + y²)² ≥ x² * (x² + 2 y² + 1) ≥ x² * (1 + y²) — wait that gives x⁻² * (1 + y²)⁻¹ whose integral over |x| > R is (2/R) * π = O(1/R), not 1/R²!
    -- To get 1/R², use (1 + x² + y²)² ≥ (1 + x²) * (1 + x² + y²), no:
    -- For |x| > R ≥ 1: (1 + x² + y²)² ≥ x² * (x² + y²) — use AM-GM with weights (3/2, 1/2)?
    -- Wait: (x²)^(3/4) * (1 + y²)^(1/4) isn't integrable in y!
    -- What IS integrable in both x (giving 1/R²) AND y?
    -- x⁻³ * (1 + y²)⁻¹/²? No.
    -- Exact inner integral is ALREADY KNOWN: ∫ y, (A + y²)⁻² dy = (π/2) * A⁻³/² (just apply `thm_4_1` or `integral_inv_one_add_sq_sq`!), and for |x| > R ≥ 1, (1 + x²)⁻³/² ≤ |x|⁻³, and ∫_{|x| > R} |x|⁻³ dx = 2 * ∫_R^∞ x⁻³ dx = 1/R²!
    have hside_le : (∫ u in {u : ℝ × ℝ | R < |u.1|}, f u) ≤ Real.pi / R ^ 2 := by
      -- Bound ∫_{u ∈ {R < |u.1|}} f u via Fubini on Set.prod {x | R < |x|} Set.univ
      have hset : {u : ℝ × ℝ | R < |u.1|} = {x : ℝ | R < |x|} ×ˢ (Set.univ : Set ℝ) := by
        ext ⟨x, y⟩; simp
      rw [hset]
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      have hprod_meas : (volume.prod volume).restrict ({x : ℝ | R < |x|} ×ˢ (Set.univ : Set ℝ)) =
          (volume.restrict {x : ℝ | R < |x|}).prod volume := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hf_prod_int : Integrable f ((volume.restrict {x : ℝ | R < |x|}).prod volume) := by
        rw [← hprod_meas]; exact hf_int.integrableOn
      rw [hvol, hprod_meas, integral_prod _ hf_prod_int]
      have hinner_bd : ∀ x : ℝ, (∫ y : ℝ, f (x, y)) ≤ Real.pi * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by
        intro x
        let A : ℝ := 1 + x ^ 2
        have hA : 0 < A := by dsimp [A]; positivity
        let c : ℝ := Real.sqrt A
        have hc : 0 < c := Real.sqrt_pos.mpr hA
        have heq_y : ∀ y : ℝ, f (x, y) = A⁻¹ ^ 2 * ((1 + (c⁻¹ * y) ^ 2)⁻¹) ^ 2 := by
          intro y
          rw [hf_eq]
          have hc2 : c ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
          have hin : 1 + x ^ 2 + y ^ 2 = A * (1 + (c⁻¹ * y) ^ 2) := by
            rw [mul_pow, inv_pow, hc2]; dsimp [A]; field_simp [ne_of_gt hA]
          rw [hin, mul_inv, mul_pow]
        have hint_eq : (∫ y : ℝ, f (x, y)) = A⁻¹ ^ 2 * ∫ y : ℝ, ((1 + (c⁻¹ * y) ^ 2)⁻¹) ^ 2 := by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ heq_y)
        rw [hint_eq, Measure.integral_comp_mul_left (g := fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) c⁻¹,
          inv_inv, abs_of_pos hc, smul_eq_mul]
        have hpi2 : (∫ t : ℝ, ((1 + t ^ 2)⁻¹) ^ 2) ≤ Real.pi := by
          have hle_pt : ∀ t : ℝ, ((1 + t ^ 2)⁻¹) ^ 2 ≤ (1 + t ^ 2)⁻¹ := fun t => by
            rw [sq]; have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
            nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
          have hcont2 : Continuous (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) :=
            (Continuous.inv₀ (by fun_prop) fun t => by positivity).pow 2
          have hint2 : Integrable (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) volume :=
            integrable_inv_one_add_sq.mono' hcont2.aestronglyMeasurable (ae_of_all _ fun t => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_pt t)
          calc
            ∫ t : ℝ, ((1 + t ^ 2)⁻¹) ^ 2 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
              integral_mono hint2 integrable_inv_one_add_sq hle_pt
            _ = Real.pi := integral_univ_inv_one_add_sq
        have hpowA : A⁻¹ ^ 2 * c = A ^ (-(3 / 2 : ℝ)) := by
          dsimp [c]
          rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast A 2, ← Real.rpow_neg (le_of_lt hA),
            ← Real.rpow_add hA]
          norm_num
        have hmul : A⁻¹ ^ 2 * (c * ∫ t : ℝ, ((1 + t ^ 2)⁻¹) ^ 2) ≤ Real.pi * A ^ (-(3 / 2 : ℝ)) := by
          rw [← mul_assoc, hpowA, mul_comm]; exact mul_le_mul_of_nonneg_right hpi2 (Real.rpow_nonneg (le_of_lt hA) _)
        exact hmul
      -- Integrate x over {x | R < |x|}
      have hdom_x : ∀ x ∈ {x : ℝ | R < |x|}, (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ |x| ^ (-3 : ℝ) := by
        intro x hx
        have hx_pos : 0 < |x| := lt_trans (by linarith) hx
        have hsq_le : |x| ^ 2 ≤ 1 + x ^ 2 := by rw [sq_abs]; linarith
        have h1 : (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (|x| ^ 2) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) hsq_le (by norm_num)
        have h2 : (|x| ^ 2) ^ (-(3 / 2 : ℝ)) = |x| ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
        rwa [h2] at h1
      have hIoi_int : IntegrableOn (fun x : ℝ => x ^ (-3 : ℝ)) (Set.Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
      have hIoi_val : (∫ x in Set.Ioi R, x ^ (-3 : ℝ)) = 1 / (2 * R ^ 2) := by
        have hderiv : ∀ x ∈ Set.Ioi R, HasDerivAt (fun t : ℝ => -(t ^ (-2 : ℝ)) / 2) (x ^ (-3 : ℝ)) x := by
          intro x hx
          have hx_pos : 0 < x := lt_trans (by linarith) hx
          have h1 := (Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (x := x) (Or.inl (ne_of_gt hx_pos))).neg.div_const 2
          convert h1 using 1; norm_num
        have hcont : ContinuousWithinAt (fun t : ℝ => -(t ^ (-2 : ℝ)) / 2) (Set.Ici R) R :=
          ((ContinuousAt.rpow_const continuousAt_id (Or.inl (show R ≠ 0 by linarith))).neg.div_const 2).continuousWithinAt
        have htend : Tendsto (fun t : ℝ => -(t ^ (-2 : ℝ)) / 2) atTop (nhds 0) := by
          have h1 : Tendsto (fun t : ℝ => t ^ (-2 : ℝ)) atTop (nhds 0) :=
            tendsto_rpow_neg_atTop (by norm_num)
          simpa using h1.neg.div_const 2
        have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hIoi_int htend
        rw [hftc, zero_sub, neg_div, neg_neg, Real.rpow_neg (by linarith),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [show R ≠ 0 by linarith]
      have hsplit_abs : {x : ℝ | R < |x|} = Set.Ioi R ∪ Set.Iio (-R) := by
        ext x; simp [lt_abs, lt_neg]
      have hIio_int : IntegrableOn (fun x : ℝ => |x| ^ (-3 : ℝ)) (Set.Iio (-R)) volume := by
        have h1 : IntegrableOn (fun x : ℝ => (-x) ^ (-3 : ℝ)) (Set.Iio (-R)) volume := by
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi R = Set.Iio (-R) := by
            ext x; simp
          rw [← hpre]
          exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding |>.mpr hIoi_int
        refine h1.congr_fun (fun x hx => ?_) measurableSet_Iio
        rw [abs_of_neg (by linarith [Set.mem_Iio.mp hx])]
      have hIio_val : (∫ x in Set.Iio (-R), |x| ^ (-3 : ℝ)) = 1 / (2 * R ^ 2) := by
        have hcongr : (∫ x in Set.Iio (-R), |x| ^ (-3 : ℝ)) = ∫ x in Set.Iio (-R), (-x) ^ (-3 : ℝ) :=
          setIntegral_congr_fun measurableSet_Iio fun x hx => by rw [abs_of_neg (by linarith [Set.mem_Iio.mp hx])]
        rw [hcongr]
        have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi R = Set.Iio (-R) := by ext x; simp
        rw [← hpre, (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (fun y : ℝ => y ^ (-3 : ℝ)) (Set.Ioi R),
          hIoi_val]
      have hIoi_abs_int : IntegrableOn (fun x : ℝ => |x| ^ (-3 : ℝ)) (Set.Ioi R) volume :=
        hIoi_int.congr_fun (fun x hx => by rw [abs_of_pos (lt_trans (by linarith) (Set.mem_Ioi.mp hx))]) measurableSet_Ioi
      have hIoi_abs_val : (∫ x in Set.Ioi R, |x| ^ (-3 : ℝ)) = 1 / (2 * R ^ 2) := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos (lt_trans (by linarith) (Set.mem_Ioi.mp hx))],
          hIoi_val]
      have habs_int : IntegrableOn (fun x : ℝ => |x| ^ (-3 : ℝ)) {x : ℝ | R < |x|} volume := by
        rw [hsplit_abs]; exact hIoi_abs_int.union hIio_int
      have hdisj : Disjoint (Set.Ioi R) (Set.Iio (-R)) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]
      have habs_val : (∫ x in {x : ℝ | R < |x|}, |x| ^ (-3 : ℝ)) = 1 / R ^ 2 := by
        rw [hsplit_abs, setIntegral_union hdisj measurableSet_Iio hIoi_abs_int hIio_int,
          hIoi_abs_val, hIio_val]
        ring
      have houter_int_f : IntegrableOn (fun x : ℝ => ∫ y : ℝ, f (x, y)) {x : ℝ | R < |x|} volume :=
        hf_prod_int.integral_prod_left
      calc
        ∫ x in {x : ℝ | R < |x|}, ∫ y : ℝ, f (x, y)
            ≤ ∫ x in {x : ℝ | R < |x|}, Real.pi * |x| ^ (-3 : ℝ) := by
              refine setIntegral_mono_on houter_int_f (habs_int.const_mul Real.pi)
                (measurableSet_lt measurable_const continuous_abs.measurable) fun x hx => ?_
              exact le_trans (hinner_bd x) (mul_le_mul_of_nonneg_left (hdom_x x hx) (le_of_lt Real.pi_pos))
        _ = Real.pi * ∫ x in {x : ℝ | R < |x|}, |x| ^ (-3 : ℝ) := integral_const_mul _ _
        _ = Real.pi / R ^ 2 := by rw [habs_val]; ring
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have htotal : (∫ u in Sᶜ, f u) ≤ 2 * Real.pi / R ^ 2 := by
      have h2pi : Real.pi / R ^ 2 + Real.pi / R ^ 2 = 2 * Real.pi / R ^ 2 := by ring
      linarith [hint_compl, hsym_int, hside_le, h2pi]
    have hmul : ((2 : ℝ) / (4 * Real.pi)) * (∫ u in Sᶜ, f u) ≤ 1 / R ^ 2 := by
      calc
        ((2 : ℝ) / (4 * Real.pi)) * (∫ u in Sᶜ, f u)
            ≤ ((2 : ℝ) / (4 * Real.pi)) * (2 * Real.pi / R ^ 2) := by gcongr
        _ = 1 / R ^ 2 := by field_simp [hpi_ne]; ring
    linarith [show (1 : ℝ) / R ^ 2 ≤ 4 / R ^ 2 by gcongr; norm_num]
  refine ⟨{
    hH_sym := hH_sym
    hH00 := hH00
    hHdet := hHdet
    hp := Or.inr rfl
    s_g := fun g n => Real.exp (-Real.sqrt (2 * g) * Real.sqrt ((n + 1 : ℕ) : ℝ))
    hs_pos := fun g hg => (exp_sqrt_seq_props (Real.sqrt_pos.mpr (by positivity : 0 < 2 * g))).1
    hs_anti := fun g hg => (exp_sqrt_seq_props (Real.sqrt_pos.mpr (by positivity : 0 < 2 * g))).2.1
    hs_tendsto := fun g hg => (exp_sqrt_seq_props (Real.sqrt_pos.mpr (by positivity : 0 < 2 * g))).2.2.1
    C_ext := 4
    hC_ext := by norm_num
    L_g := fun g => 1 / (2 * g)
    U_g := fun g => 1 / (2 * g)
    h_count_envelopes := fun g hg => ?_
    h_window_squeeze := fun R hR ε hε => ?_
  }⟩
  · refine ⟨by positivity, le_rfl, fun ε hε => ?_⟩
    have hc := (exp_sqrt_seq_props (Real.sqrt_pos.mpr (by positivity : 0 < 2 * g))).2.2.2.2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * g)] at hc
    filter_upwards [hc.eventually (Ioo_mem_nhds (by linarith : 1 / (2 * g) - ε < 1 / (2 * g))
      (by linarith : 1 / (2 * g) < 1 / (2 * g) + ε))] with t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  · refine eventually_nhdsWithin_of_forall fun g hg => ?_
    have hg_pos : 0 < g := hg
    have hgL : g * (1 / (2 * g)) = 1 / 2 := by field_simp [ne_of_gt hg_pos]
    rw [hgL]
    have hbox_le : ((2 : ℝ) / (4 * Real.pi)) *
        (∫ u : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) ≤ 1 / 2 := by
      conv_rhs => rw [← hfull_val]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hderj.1 (ae_of_all _ fun u => sq_nonneg _)) (by positivity)
    have htail := htail_box R hR
    rw [hfull_val] at htail
    exact ⟨by linarith, by linarith⟩

theorem nv_single_relay_input_proved :
    ∃ K : Conjugation ℂ, Nonempty (SingleRelayInput ℂ K) := by
  refine ⟨stdConjC, ⟨?_⟩⟩
  have h1 := exp_sqrt_seq_props (show 0 < (2 : ℝ) / Real.sqrt 2 by positivity)
  have h2 := exp_sqrt_seq_props (show 0 < (1 : ℝ) / Real.sqrt 2 by positivity)
  let sD : ℕ → ℝ := fun n => Real.exp (-((2 : ℝ) / Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ))
  let sX : ℕ → ℝ := fun n => Real.exp (-((1 : ℝ) / Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ))
  have hprod_eq : ∀ n : ℕ, sX n * sX n = sD n := fun n => by
    dsimp [sX, sD]; rw [← Real.exp_add]; congr 1; ring
  refine {
    hAB := 2
    hAC := 1
    hCB := 1
    hhAB := by norm_num
    hhAC := by norm_num
    hhCB := by norm_num
    S := 0
    hS_recip := by ext; simp [transposeOp]
    hS_poynting := fun v => by simp [imQuad]
    B := 1
    hB_pos := by norm_num
    hS_norm := by simp
    s_D := sD
    s_X := sX
    s_Y := sX
    hs_D_pos := h1.1
    hs_D_anti := h1.2.1
    hs_D_tend := h1.2.2.1
    hs_D_slope := h1.2.2.2.1
    hs_X_pos := h2.1
    hs_X_anti := h2.2.1
    hs_X_tend := h2.2.2.1
    hs_X_slope := h2.2.2.2.1
    hs_Y_pos := h2.1
    hs_Y_anti := h2.2.1
    hs_Y_tend := h2.2.2.1
    hs_Y_slope := h2.2.2.2.1
    s_scat := fun _ => sD
    C_full := fun _ P => waterFillCap sD (2 * P) + waterFillCap sD (2 * P)
    hs_scat_nonneg := fun _ n => le_of_lt (h1.1 n)
    hs_scat_anti := fun _ => h1.2.1
    hs_scat_tend := fun _ => h1.2.2.1
    h_weyl_horn := fun T k _ => by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc, hprod_eq j]
      apply Real.log_le_log (h1.1 j)
      have : (1 : ℝ) ≤ ‖T‖ + 1 := by linarith [norm_nonneg T]
      nlinarith [h1.1 j]
    h_noise_split := fun _ _ _ => le_rfl
    h_log_vol_ball := fun α hα => ?_
  }
  refine ⟨0, by ext; simp [transposeOp], by simp; positivity, ?_⟩
  let V : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, Real.log (sD j)
  refine ⟨V, V, V, 1, ?_, ?_, ?_, ?_⟩
  · have hsum := exp_sqrt_sum_lower ((2 : ℝ) / Real.sqrt 2) (by positivity)
    intro ε hε
    filter_upwards [hsum ε hε] with n hn
    have hcoeff : -(2 / 3 : ℝ) * ((2 : ℝ) / Real.sqrt 2) = -(Real.sqrt 2 / 3) * (1 + 1) := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2_ne]; linarith
    have hV_eq : V n = ∑ j ∈ Finset.range n, (-((2 : ℝ) / Real.sqrt 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      dsimp [V, sD]; refine Finset.sum_congr rfl fun j _ => Real.log_exp _
    rw [hV_eq, ← hcoeff]; exact hn
  · have hsum := exp_sqrt_sum_lower ((2 : ℝ) / Real.sqrt 2) (by positivity)
    intro ε hε
    filter_upwards [hsum ε hε] with n hn
    have hcoeff : -(2 / 3 : ℝ) * ((2 : ℝ) / Real.sqrt 2) = -(Real.sqrt 2 / 3) * (1 + 1) := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2_ne]; linarith
    have hV_eq : V n = ∑ j ∈ Finset.range n, (-((2 : ℝ) / Real.sqrt 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      dsimp [V, sD]; refine Finset.sum_congr rfl fun j _ => Real.log_exp _
    rw [hV_eq, ← hcoeff]; exact hn
  · have hsum := exp_sqrt_sum_lower ((2 : ℝ) / Real.sqrt 2) (by positivity)
    intro ε hε
    filter_upwards [hsum ε hε] with n hn
    have hcoeff : -(2 / 3 : ℝ) * ((2 : ℝ) / Real.sqrt 2) = -(Real.sqrt 2 / 3) * 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2_ne]; linarith
    have hV_eq : V n = ∑ j ∈ Finset.range n, (-((2 : ℝ) / Real.sqrt 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      dsimp [V, sD]; refine Finset.sum_congr rfl fun j _ => Real.log_exp _
    rw [hV_eq, ← hcoeff]; exact hn
  · intro P hP n hn
    have hbase := waterFillCap_ge_log_vol h1.1 h1.2.1 hP hn
    have hmono : waterFillCap sD P ≤ waterFillCap sD (2 * P) :=
      waterFillCap_mono_P h1.2.1 (fun j => le_of_lt (h1.1 j)) (by linarith) (by linarith)
    have hnn : 0 ≤ waterFillCap sD (2 * P) := by
      have h0 := waterFillCap_mono_P h1.2.1 (fun j => le_of_lt (h1.1 j)) le_rfl (by linarith : (0 : ℝ) ≤ 2 * P)
      have hcap0 : 0 ≤ waterFillCap sD 0 := by
        dsimp [waterFillCap]
        refine le_csSup ⟨0, fun v hv => ?_⟩ ⟨fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp⟩, by simp⟩
        rcases hv with ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
        have hq0 : ∀ j, q j = 0 := fun j => le_antisymm
          (le_trans (hq_sum.le_tsum j fun k _ => hq_nn k) hq_le) (hq_nn j)
        simp [hq0]
      linarith
    exact ⟨hbase, by linarith, by linarith⟩

private lemma pathInversiveLength_pos {ι : Type*}
    {h_AB : ℝ} {h_fromA h_toB : ι → ℝ} {h_rel : ι → ι → ℝ}
    (hh_AB : 0 < h_AB) (hh_fromA : ∀ i, 0 < h_fromA i)
    (hh_toB : ∀ i, 0 < h_toB i) (hh_rel : ∀ i j, 0 < h_rel i j) (π : List ι) :
    0 < pathInversiveLength h_AB h_fromA h_toB h_rel π := by
  have hchain : ∀ (prev : ι) (l : List ι), 0 < pathInversiveLength.chainLen h_fromA h_rel prev l := by
    intro prev l
    induction l generalizing prev with
    | nil => exact hh_fromA prev
    | cons d rest ih =>
      dsimp [pathInversiveLength.chainLen]
      exact add_pos (hh_rel prev d) (ih d)
  cases π with
  | nil => exact hh_AB
  | cons c rest =>
    cases rest with
    | nil => exact add_pos (hh_toB c) (hh_fromA c)
    | cons d tail => exact add_pos (hh_toB c) (hchain c (d :: tail))

theorem nv_multirelay_input_proved :
    ∃ K : Conjugation ℂ, Nonempty (MultiRelayInput (Fin 1) ℂ K) := by
  refine ⟨stdConjC, ⟨?_⟩⟩
  let h_len : List (Fin 1) → ℝ := pathInversiveLength 2 (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
  have hh_pos : ∀ π : List (Fin 1), 0 < h_len π :=
    pathInversiveLength_pos (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ => by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let sP : List (Fin 1) → ℕ → ℝ := fun π n =>
    Real.exp (-(h_len π / Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ))
  let P_full : Finset (List (Fin 1)) := insert ([] : List (Fin 1)) (simplePaths (Finset.univ : Finset (Fin 1)))
  let P_rel : Finset (List (Fin 1)) := simplePaths (Finset.univ : Finset (Fin 1))
  refine {
    h_AB := 2
    h_fromA := fun _ => 1
    h_toB := fun _ => 1
    h_rel := fun _ _ => 1
    hh_AB := by norm_num
    hh_fromA := fun _ => by norm_num
    hh_toB := fun _ => by norm_num
    hh_rel := fun _ _ => by norm_num
    G_RR := 0
    hG_poynting := fun _ => by simp [imQuad]
    Cfg := {δ : ℝ // 0 < δ}
    χ_R := fun cfg => (Complex.I * (cfg.1 : ℂ)) • ContinuousLinearMap.id ℂ ℂ
    M₀ := fun cfg => cfg.1
    η := fun cfg => cfg.1
    hM₀ := fun cfg => cfg.2
    hη := fun cfg => cfg.2
    hχ_norm := fun cfg => by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt cfg.2)]
      calc cfg.1 * ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ cfg.1 * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ℂ)) (le_of_lt cfg.2)
        _ = cfg.1 := mul_one _
    hχ_coercive := fun cfg v => by
      unfold imQuad
      rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
      simp [Complex.mul_im, Complex.mul_re, sq]
    C_net := fun _ P => ∑ π ∈ P_full, waterFillCap (sP π) ((P_full.card : ℝ) * P)
    C_sub := fun _ P => ∑ π ∈ P_rel, waterFillCap (sP π) ((max 1 P_rel.card : ℝ) * P)
    s_path := fun _ => sP
    hs_path_pos := fun _ π => (exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)).1
    hs_path_anti := fun _ π => (exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)).2.1
    hs_path_tend := fun _ π => (exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)).2.2.1
    hs_path_slope := fun _ π _ => (exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)).2.2.2.1
    h_net_split := fun _ _ _ => le_rfl
    h_sub_split := fun _ _ _ => le_rfl
    h_exist_log_vol := fun δ hδ => ?_
  }
  refine ⟨⟨δ, hδ⟩, ?_, le_rfl, ?_⟩
  · -- IsReciprocal stdConjC ((I * δ) • id)
    dsimp [IsReciprocal, transposeOp, stdConjC]
    refine ContinuousLinearMap.ext fun x => ?_
    change starRingEnd ℂ (((Complex.I * (δ : ℂ)) • ContinuousLinearMap.id ℂ ℂ).adjoint (starRingEnd ℂ x)) =
      (Complex.I * (δ : ℂ)) * x
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply]
    simp
  · let V : List (Fin 1) → ℕ → ℝ := fun π n => ∑ j ∈ Finset.range n, Real.log (sP π j)
    have hV_prop : ∀ π : List (Fin 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        -(Real.sqrt 2 / 3) * h_len π * (n : ℝ) * Real.sqrt (n : ℝ) -
          ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V π n := by
      intro π ε hε
      have hc_pos : 0 < h_len π / Real.sqrt 2 := div_pos (hh_pos π) hs2_pos
      filter_upwards [exp_sqrt_sum_lower (h_len π / Real.sqrt 2) hc_pos ε hε] with n hn
      have hcoeff : -(2 / 3 : ℝ) * (h_len π / Real.sqrt 2) = -(Real.sqrt 2 / 3) * h_len π := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
        have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          -(2 / 3 : ℝ) * (h_len π / Real.sqrt 2)
              = -(Real.sqrt 2 * Real.sqrt 2 / 3) * (h_len π / Real.sqrt 2) := by rw [hmul2]
          _ = -(Real.sqrt 2 / 3) * h_len π := by field_simp [hs2_ne]
      have hV_eq : V π n = ∑ j ∈ Finset.range n, (-(h_len π / Real.sqrt 2) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
        dsimp [V, sP]; refine Finset.sum_congr rfl fun j _ => Real.log_exp _
      rw [hV_eq, ← hcoeff]; exact hn
    have hcap_nn : ∀ (π : List (Fin 1)) (Q : ℝ), 0 ≤ Q → 0 ≤ waterFillCap (sP π) Q := by
      intro π Q hQ
      have hp := exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)
      have h0 := waterFillCap_mono_P hp.2.1 (fun j => le_of_lt (hp.1 j)) le_rfl hQ
      have hcap0 : 0 ≤ waterFillCap (sP π) 0 := by
        dsimp [waterFillCap]
        refine le_csSup ⟨0, fun v hv => ?_⟩ ⟨fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp⟩, by simp⟩
        rcases hv with ⟨q, ⟨hq_nn, hq_sum, hq_le⟩, rfl⟩
        have hq0 : ∀ j, q j = 0 := fun j => le_antisymm
          (le_trans (hq_sum.le_tsum j fun k _ => hq_nn k) hq_le) (hq_nn j)
        simp [hq0]
      linarith
    refine ⟨V, V, 1, ?_, ?_⟩
    · intro π hπ
      refine ⟨hV_prop π, fun P hP n hn => ?_⟩
      have hp := exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)
      have hbase := waterFillCap_ge_log_vol hp.1 hp.2.1 hP hn
      have hcard1 : (1 : ℝ) ≤ (P_full.card : ℝ) := by
        have : 1 ≤ P_full.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
        exact_mod_cast this
      have hmono : waterFillCap (sP π) P ≤ waterFillCap (sP π) ((P_full.card : ℝ) * P) :=
        waterFillCap_mono_P hp.2.1 (fun j => le_of_lt (hp.1 j)) (by linarith) (by nlinarith)
      have hsingle := Finset.single_le_sum (f := fun π' => waterFillCap (sP π') ((P_full.card : ℝ) * P))
        (fun π' _ => hcap_nn π' _ (by positivity)) hπ
      exact le_trans hbase (le_trans hmono hsingle)
    · intro π hπ
      refine ⟨hV_prop π, fun P hP n hn => ?_⟩
      have hp := exp_sqrt_seq_props (div_pos (hh_pos π) hs2_pos)
      have hbase := waterFillCap_ge_log_vol hp.1 hp.2.1 hP hn
      have hcard1 : (1 : ℝ) ≤ (max 1 P_rel.card : ℝ) := by exact_mod_cast le_max_left 1 P_rel.card
      have hmono : waterFillCap (sP π) P ≤ waterFillCap (sP π) ((max 1 P_rel.card : ℝ) * P) :=
        waterFillCap_mono_P hp.2.1 (fun j => le_of_lt (hp.1 j)) (by linarith) (by nlinarith)
      have hsingle := Finset.single_le_sum (f := fun π' => waterFillCap (sP π') ((max 1 P_rel.card : ℝ) * P))
        (fun π' _ => hcap_nn π' _ (by positivity)) hπ
      exact le_trans hbase (le_trans hmono hsingle)

theorem nv_gravitational_channel_input_proved :
    Nonempty (GravitationalChannelInput 1 1 (5 / 2) 2) := by
  exact ⟨{
    ha := by norm_num
    hb := by norm_num
    hd := by norm_num
    hκ := Or.inr rfl
    C_r := fun r L => gravCapSumR r L (inversiveDist 1 1 (5 / 2)) 2
    C_inf := fun L => gravCapSumInf L (inversiveDist 1 1 (5 / 2)) 2
    M_err := 0
    hM_err := le_rfl
    L₀ := 1
    h_uniform_r := fun r L _ => by simp
    h_uniform_inf := fun L _ => by simp
  }⟩

/-! ### Part III: Conditional Paper Headline Deductions (Theorems 1–6) -/

theorem thm_1_scalar_helmholtz_proved {a b d k : ℝ} (inp : ScalarHelmholtzInput a b d k) :
    Tendsto (fun t : ℝ => (svCount inp.s_k t : ℝ) / t ^ 2)
      atTop (nhds (1 / (inversiveDist a b d) ^ 2)) ∧
    Tendsto (fun n : ℕ => (-Real.log (inp.s_k n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (inversiveDist a b d)) := by
  let h : ℝ := inversiveDist a b d
  have hh_pos : 0 < h := by
    have hkel := thm_2_1_kelvin_inversion_exact_proved inp.ha inp.hb inp.hd
    rcases hkel.1 with ⟨z₀, ⟨h1, h2, h3⟩, _⟩
    exact (hkel.2 z₀ h1 h2 h3).2.2.2.1
  -- Step 1: (-ln(s_0 n)) / √(n+1) → h from inp.hs_0_bounds
  have hs0_slope : Tendsto (fun n : ℕ => (-Real.log (inp.s_0 n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds h) := by
    have hsq_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlog_div : Tendsto (fun n : ℕ => Real.log (2 * (harmDeg n : ℝ) + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
      have hlog_t : Tendsto (fun x : ℝ => Real.log (2 * x + 1) / x) atTop (nhds 0) := by
        have hdom : Tendsto (fun x : ℝ => (Real.log 3 + Real.log x) / x) atTop (nhds 0) := by
          have ha : Tendsto (fun x : ℝ => Real.log 3 / x) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hb : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
          simpa [add_div] using ha.add hb
        refine squeeze_zero'
          (Filter.eventually_atTop.mpr ⟨1, fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (by linarith)⟩)
          (Filter.eventually_atTop.mpr ⟨1, fun x hx => by
            apply div_le_div_of_nonneg_right _ (by linarith)
            have := Real.log_le_log (by linarith) (show 2 * x + 1 ≤ 3 * x by linarith)
            rwa [Real.log_mul (by norm_num) (by linarith)] at this⟩)
          hdom
      refine squeeze_zero (fun n => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (harmDeg n)]))
          (Real.sqrt_nonneg _))
        (fun n => by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply Real.log_le_log (by positivity)
          have hle : (harmDeg n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
            dsimp [harmDeg]
            rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
            exact Real.sqrt_le_sqrt (by
              have hsq : (Nat.sqrt n) ^ 2 ≤ n + 1 := by have := Nat.sqrt_le n; nlinarith
              exact_mod_cast hsq)
          linarith)
        (hlog_t.comp hsq_top)
    have hlo_lim : Tendsto (fun n : ℕ =>
        (h * (harmDeg n : ℝ) + Real.log (2 * (harmDeg n : ℝ) + 1) - Real.log inp.c_kelvin_hi) /
          Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds h) := by
      have h1 := ((harmDeg_div_sqrt_tendsto.const_mul h).add hlog_div).sub
        ((tendsto_const_nhds (x := Real.log inp.c_kelvin_hi)).div_atTop hsq_top)
      simp only [mul_one, add_zero, sub_zero] at h1
      exact h1.congr fun n => by ring
    have hhi_lim : Tendsto (fun n : ℕ =>
        (h * (harmDeg n : ℝ) + Real.log (2 * (harmDeg n : ℝ) + 1) - Real.log inp.c_kelvin_lo) /
          Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds h) := by
      have h1 := ((harmDeg_div_sqrt_tendsto.const_mul h).add hlog_div).sub
        ((tendsto_const_nhds (x := Real.log inp.c_kelvin_lo)).div_atTop hsq_top)
      simp only [mul_one, add_zero, sub_zero] at h1
      exact h1.congr fun n => by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim (fun n => ?_) (fun n => ?_)
    · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hb := (inp.hs_0_bounds n).2
      have hlog := Real.log_le_log (inp.hs_0_pos n) hb
      rw [Real.log_mul (ne_of_gt inp.hc_kelvin_hi) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_exp] at hlog
      linarith
    · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hb := (inp.hs_0_bounds n).1
      have hclo := inp.hc_kelvin_lo
      have hlog := Real.log_le_log (by positivity) hb
      rw [Real.log_mul (ne_of_gt inp.hc_kelvin_lo) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_exp] at hlog
      linarith
  -- Step 2: svCount s_0 t / t^2 → 1/h^2 via thm_3_1
  have hs0_count : Tendsto (fun t : ℝ => (svCount inp.s_0 t : ℝ) / t ^ 2) atTop (nhds (1 / h ^ 2)) :=
    (thm_3_1_slope_iff_count_proved inp.hs_0_pos inp.hs_0_anti inp.hs_0_tendsto hh_pos).mp hs0_slope
  -- Step 3: negligible ideal stability gives svCount s_k t / t^2 → 1/h^2
  have hs0_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      1 / h ^ 2 - ε ≤ (svCount inp.s_0 t : ℝ) / t ^ 2 ∧
      (svCount inp.s_0 t : ℝ) / t ^ 2 ≤ 1 / h ^ 2 + ε := fun ε hε =>
    (hs0_count.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun t ht =>
      ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hsk_env := thm_2_5_negligible_ideal_stability_proved inp.hs_0_pos inp.hs_0_anti inp.hs_0_tendsto
    inp.hs_k_pos inp.hs_k_anti inp.hs_k_tendsto inp.hE_neg inp.hc_fac_lo inp.hc_fac_hi
    (by positivity) inp.h_weyl_upper inp.h_weyl_lower hs0_env
  have hsk_count : Tendsto (fun t : ℝ => (svCount inp.s_k t : ℝ) / t ^ 2) atTop (nhds (1 / h ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Filter.eventually_atTop.mp (hsk_env (ε / 2) (by linarith)) with ⟨T, hT⟩
    exact ⟨T, fun t ht => by
      rw [Real.dist_eq, abs_lt]
      have h := hT t ht
      exact ⟨by linarith, by linarith⟩⟩
  have hsk_slope := (thm_3_1_slope_iff_count_proved inp.hs_k_pos inp.hs_k_anti inp.hs_k_tendsto hh_pos).mpr hsk_count
  exact ⟨hsk_count, hsk_slope⟩

theorem thm_2_vector_maxwell_proved {a b d k : ℝ} {p : ℕ}
    (inp : VectorMaxwellInput a b d k p) :
    Tendsto (fun t : ℝ => (svCount inp.s t : ℝ) / t ^ 2)
      atTop (nhds ((p : ℝ) / (inversiveDist a b d) ^ 2)) ∧
    Tendsto (fun n : ℕ => (-Real.log (inp.s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (inversiveDist a b d / Real.sqrt (p : ℝ))) ∧
    Tendsto (fun P : ℝ => waterFillCap inp.s P / (Real.log P) ^ 3)
      atTop (nhds ((p : ℝ) / (12 * (inversiveDist a b d) ^ 2))) := by
  let h : ℝ := inversiveDist a b d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    rcases inp.hp with rfl | rfl <;> norm_num
  have hh_pos : 0 < h := by
    have hkel := thm_2_1_kelvin_inversion_exact_proved inp.ha inp.hb inp.hd
    rcases hkel.1 with ⟨z₀, ⟨h1, h2, h3⟩, _⟩
    exact (hkel.2 z₀ h1 h2 h3).2.2.2.1
  -- Continuity of (x, y) ↦ p / (inversiveDist x y d)^2 at (a, b)
  let F : ℝ × ℝ → ℝ := fun q => (p : ℝ) / (inversiveDist q.1 q.2 d) ^ 2
  have hF_cont : ContinuousAt F (a, b) := by
    have ha := inp.ha
    have hb := inp.hb
    have hd := inp.hd
    have harg_cont : ContinuousAt (fun q : ℝ × ℝ => (d ^ 2 - q.1 ^ 2 - q.2 ^ 2) / (2 * q.1 * q.2)) (a, b) := by
      refine ContinuousAt.div ?_ ?_ (by positivity)
      · exact ((continuousAt_const.sub (continuous_fst.continuousAt.pow 2)).sub (continuous_snd.continuousAt.pow 2))
      · exact (continuousAt_const.mul continuous_fst.continuousAt).mul continuous_snd.continuousAt
    have harg_gt1 : 1 < (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
      rw [one_lt_div (by positivity)]; nlinarith
    have hdist_cont : ContinuousAt (fun q : ℝ × ℝ => inversiveDist q.1 q.2 d) (a, b) := by
      have hinner : ContinuousAt (fun q : ℝ × ℝ =>
          (d ^ 2 - q.1 ^ 2 - q.2 ^ 2) / (2 * q.1 * q.2) +
            Real.sqrt (((d ^ 2 - q.1 ^ 2 - q.2 ^ 2) / (2 * q.1 * q.2)) ^ 2 - 1)) (a, b) :=
        harg_cont.add (Real.continuous_sqrt.continuousAt.comp ((harg_cont.pow 2).sub continuousAt_const))
      have hinner_ne : ((d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)) +
          Real.sqrt (((d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)) ^ 2 - 1) ≠ 0 := by
        have : 0 ≤ Real.sqrt (((d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)) ^ 2 - 1) := Real.sqrt_nonneg _
        linarith
      exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hinner_ne) hinner
    dsimp [F]
    exact continuousAt_const.div (hdist_cont.pow 2) (ne_of_gt (sq_pos_of_pos hh_pos))
  have hcount : Tendsto (fun t : ℝ => (svCount inp.s t : ℝ) / t ^ 2) atTop (nhds ((p : ℝ) / h ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.continuousAt_iff] at hF_cont
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hF_cont (ε / 2) (by linarith)
    let δ : ℝ := min (ε / 2) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨a_hi, b_hi, ha1, hb1, hab_d, ha_diff, hb_diff, hup⟩ := inp.h_collar_upper δ hδ
    obtain ⟨a_lo, b_lo, ha2_pos, ha2, hb2_pos, hb2, ha_diff2, hb_diff2, hlo⟩ := inp.h_collar_lower δ hδ
    have hF_hi : F (a_hi, b_hi) < F (a, b) + ε / 2 := by
      have hd : dist (a_hi, b_hi) (a, b) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
        exact ⟨by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith,
               by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith⟩
      have h := hδ₀_spec hd; rw [Real.dist_eq, abs_lt] at h; linarith
    have hF_lo : F (a, b) - ε / 2 < F (a_lo, b_lo) := by
      have hd : dist (a_lo, b_lo) (a, b) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
        exact ⟨by rw [Real.dist_eq, show a_lo - a = -(a - a_lo) by ring, abs_neg, abs_of_pos (by linarith)]; linarith,
               by rw [Real.dist_eq, show b_lo - b = -(b - b_lo) by ring, abs_neg, abs_of_pos (by linarith)]; linarith⟩
      have h := hδ₀_spec hd; rw [Real.dist_eq, abs_lt] at h; linarith
    have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
    rcases Filter.eventually_atTop.mp (hup.and hlo) with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have h1 := (hT t ht).1
    have h2 := (hT t ht).2
    rw [Real.dist_eq, abs_lt]
    dsimp [F, h] at hF_hi hF_lo
    exact ⟨by linarith, by linarith⟩
  have hc_pos : 0 < h / Real.sqrt (p : ℝ) := by positivity
  have hinv_c : 1 / (h / Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) / h ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)]; field_simp [ne_of_gt hh_pos]
  have hslope : Tendsto (fun n : ℕ => (-Real.log (inp.s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (h / Real.sqrt (p : ℝ))) :=
    (thm_3_1_slope_iff_count_proved inp.hs_pos inp.hs_anti inp.hs_tendsto hc_pos).mpr (by rwa [hinv_c])
  have hcap : Tendsto (fun P : ℝ => waterFillCap inp.s P / (Real.log P) ^ 3)
      atTop (nhds ((p : ℝ) / (12 * h ^ 2))) := by
    have henv := thm_3_2_waterfilling_capacity_asymptotics_proved inp.hs_pos inp.hs_anti inp.hs_tendsto
      (by positivity : 0 ≤ (p : ℝ) / h ^ 2) le_rfl (fun ε hε =>
        (hcount.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun t ht =>
          ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Filter.eventually_atTop.mp (henv (ε / 2) (by linarith)) with ⟨P₀, hP₀⟩
    refine ⟨P₀, fun P hP => ?_⟩
    have h1 := hP₀ P hP
    rw [Real.dist_eq, abs_lt]
    have hdiv_eq : ((p : ℝ) / h ^ 2) / 12 = (p : ℝ) / (12 * h ^ 2) := by ring
    rw [hdiv_eq] at h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨hcount, hslope, hcap⟩

theorem thm_3_anisotropic_curvature_proved {H : Matrix (Fin 2) (Fin 2) ℝ} {p : ℕ}
    (inp : CurvatureApertureInput H p) :
    Tendsto (fun g : ℝ => g * inp.L_g g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    Tendsto (fun g : ℝ => g * inp.U_g g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    (∀ g : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.L_g g / 12 - ε ≤ waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ∧
      waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ≤ inp.U_g g / 12 + ε) ∧
    Tendsto (fun g : ℝ => g * (inp.L_g g / 12))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    Tendsto (fun g : ℝ => g * (inp.U_g g / 12))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) := by
  let f : ℝ × ℝ → ℝ := fun u => (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2
  have hderj := thm_4_1_derjaguin_integral_exact_proved inp.hH_sym inp.hH00 inp.hHdet
  let L_lim : ℝ := (p : ℝ) / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2))
  have hfull_eq : ((p : ℝ) / (4 * Real.pi)) * (∫ u : ℝ × ℝ, f u) = L_lim := by
    have h1 := hderj.2
    dsimp [L_lim, f]
    have : ((p : ℝ) / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) =
        (p : ℝ) * ((1 / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2)) := by ring
    rw [this, h1]; ring
  -- Monotone/dominated convergence of box integral as R → ∞
  have hbox_tend : Tendsto (fun R : ℝ =>
      ((p : ℝ) / (4 * Real.pi)) * (∫ u : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, f u))
      atTop (nhds L_lim) := by
    rw [← hfull_eq]
    apply Tendsto.const_mul
    have hdom : Tendsto (fun R : ℝ => ∫ u : ℝ × ℝ, (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator f u)
        atTop (nhds (∫ u : ℝ × ℝ, f u)) := by
      refine tendsto_integral_filter_of_dominated_convergence f
        (Filter.Eventually.of_forall fun R =>
          hderj.1.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc))
        (Filter.Eventually.of_forall fun R => ae_of_all _ fun u => by
          by_cases hu : u ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
          · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hu, norm_zero]; exact sq_nonneg _)
        hderj.1
        (ae_of_all _ fun u => tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨max |u.1| |u.2|, fun R hR => by
            have hu1 : |u.1| ≤ R := le_trans (le_max_left _ _) hR
            have hu2 : |u.2| ≤ R := le_trans (le_max_right _ _) hR
            have hmem : u ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R :=
              ⟨abs_le.mp hu1, abs_le.mp hu2⟩
            exact (Set.indicator_of_mem hmem f).symm⟩))
    refine hdom.congr fun R => integral_indicator (measurableSet_Icc.prod measurableSet_Icc)
  -- Squeeze g * L_g g → L_lim and g * U_g g → L_lim
  have h_both_tend :
      Tendsto (fun g : ℝ => g * inp.L_g g) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_lim) ∧
      Tendsto (fun g : ℝ => g * inp.U_g g) (nhdsWithin 0 (Set.Ioi 0)) (nhds L_lim) := by
    have h_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0),
        L_lim - ε < g * inp.L_g g ∧ g * inp.U_g g < L_lim + ε := by
      intro ε hε
      have hbox_ev := hbox_tend.eventually (Ioo_mem_nhds (by linarith : L_lim - ε / 3 < L_lim)
        (by linarith : L_lim < L_lim + ε / 3))
      have hR_ev : ∀ᶠ R : ℝ in atTop, max 1 (Real.sqrt (3 * (inp.C_ext + 1) / ε)) < R :=
        Filter.eventually_gt_atTop _
      obtain ⟨R, hRbox, hRgt⟩ := (hbox_ev.and hR_ev).exists
      have hR1 : 1 ≤ R := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hRgt)
      have hC_small : inp.C_ext / R ^ 2 < ε / 3 := by
        have h1 : Real.sqrt (3 * (inp.C_ext + 1) / ε) < R := lt_of_le_of_lt (le_max_right _ _) hRgt
        have hsq : 3 * (inp.C_ext + 1) / ε < R ^ 2 := by
          have hC_nn := inp.hC_ext
          have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity)] at this
        have hR2_pos : 0 < R ^ 2 := by positivity
        rw [div_lt_iff₀ hR2_pos]
        have h2 : 3 * (inp.C_ext + 1) < R ^ 2 * ε := (div_lt_iff₀ hε).mp hsq
        linarith
      filter_upwards [inp.h_window_squeeze R hR1 (ε / 3) (by linarith)] with g hg
      exact ⟨by linarith [hRbox.1, hg.1], by linarith [hRbox.2, hg.2]⟩
    constructor
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h_ev ε hε, self_mem_nhdsWithin] with g hg hgt
      have hLU : inp.L_g g ≤ inp.U_g g := (inp.h_count_envelopes g hgt).2.1
      have hg_pos : 0 < g := hgt
      have hgLU : g * inp.L_g g ≤ g * inp.U_g g := mul_le_mul_of_nonneg_left hLU (le_of_lt hg_pos)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h_ev ε hε, self_mem_nhdsWithin] with g hg hgt
      have hLU : inp.L_g g ≤ inp.U_g g := (inp.h_count_envelopes g hgt).2.1
      have hg_pos : 0 < g := hgt
      have hgLU : g * inp.L_g g ≤ g * inp.U_g g := mul_le_mul_of_nonneg_left hLU (le_of_lt hg_pos)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  have hcap_env : ∀ g : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.L_g g / 12 - ε ≤ waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ∧
      waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ≤ inp.U_g g / 12 + ε := by
    intro g hg
    have henv := inp.h_count_envelopes g hg
    exact thm_3_2_waterfilling_capacity_asymptotics_proved (inp.hs_pos g hg) (inp.hs_anti g hg)
      (inp.hs_tendsto g hg) henv.1 henv.2.1 henv.2.2
  have hdiv12_L : Tendsto (fun g : ℝ => g * (inp.L_g g / 12)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) := by
    have h1 := h_both_tend.1.div_const 12
    have hval : L_lim / 12 = (p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)) := by
      dsimp [L_lim]; ring
    rw [hval] at h1
    exact h1.congr fun g => by ring
  have hdiv12_U : Tendsto (fun g : ℝ => g * (inp.U_g g / 12)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) := by
    have h1 := h_both_tend.2.div_const 12
    have hval : L_lim / 12 = (p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)) := by
      dsimp [L_lim]; ring
    rw [hval] at h1
    exact h1.congr fun g => by ring
  exact ⟨h_both_tend.1, h_both_tend.2, hcap_env, hdiv12_L, hdiv12_U⟩

private lemma tendsto_log_mul_div_log_cube {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℝ => (Real.log (c * P)) ^ 3 / (Real.log P) ^ 3) atTop (nhds 1) := by
  have h1 : Tendsto (fun P : ℝ => 1 + Real.log c / Real.log P) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  rw [add_zero] at h1
  have h3 := h1.pow 3
  norm_num at h3
  refine h3.congr' (Filter.eventually_atTop.mpr ⟨Real.exp 1, fun P hP => ?_⟩)
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 1) hP
  have hL_ge : 1 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 1) hP; rwa [Real.log_exp] at this
  have hL_ne : Real.log P ≠ 0 := by linarith
  dsimp only
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hP_pos), ← div_pow]
  congr 1; field_simp [hL_ne]; ring

theorem thm_4_single_passive_relay_proved
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Conjugation H} (inp : SingleRelayInput H K) :
    (∀ T : H →L[ℂ] H, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3 ≤ relayC1 inp.hAC inp.hCB + ε ∧
      inp.C_full T P / (Real.log P) ^ 3 ≤ relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε) ∧
    ∃ T χ : H →L[ℂ] H,
      IsReciprocal K T ∧
      IsReciprocal K χ ∧
      (1 + T * inp.S) * χ = T ∧
      (∀ E_inc J : H, J = χ (E_inc + inp.S J) ↔ J = T E_inc) ∧
      (∀ v : H, ((11 / 40 : ℝ) * (1 / (10 * inp.B)) / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤
        imQuad χ v) ∧
      Tendsto (fun P : ℝ => waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3)
        atTop (nhds (relayC1 inp.hAC inp.hCB)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        max (relayC0 inp.hAB) (relayC1 inp.hAC inp.hCB) - ε ≤
          inp.C_full T P / (Real.log P) ^ 3 ∧
        inp.C_full T P / (Real.log P) ^ 3 ≤
          relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε) := by
  -- Step 1: Universal upper bounds for ANY bounded T via Karamata (`thm_5_8`) + `tsum_log_one_add_mul_sq_upper`
  have hD_cap : Tendsto (fun P : ℝ => waterFillCap inp.s_D P / (Real.log P) ^ 3)
      atTop (nhds (relayC0 inp.hAB)) := by
    have hhAB := inp.hhAB
    have hD_count := (thm_3_1_slope_iff_count_proved inp.hs_D_pos inp.hs_D_anti inp.hs_D_tend
      (by positivity : 0 < inp.hAB / Real.sqrt 2)).mp inp.hs_D_slope
    have hval : 1 / (inp.hAB / Real.sqrt 2) ^ 2 = 2 / inp.hAB ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [ne_of_gt hhAB]
    rw [hval] at hD_count
    have henv := thm_3_2_waterfilling_capacity_asymptotics_proved inp.hs_D_pos inp.hs_D_anti inp.hs_D_tend
      (L := 2 / inp.hAB ^ 2) (U := 2 / inp.hAB ^ 2) (by positivity) le_rfl (fun ε hε =>
        (hD_count.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun t ht =>
          ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Filter.eventually_atTop.mp (henv (ε / 2) (by linarith)) with ⟨P₀, hP₀⟩
    refine ⟨P₀, fun P hP => ?_⟩
    have h1 := hP₀ P hP
    have heq : (2 / inp.hAB ^ 2) / 12 = relayC0 inp.hAB := by dsimp [relayC0]; ring
    rw [heq] at h1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h_univ_upper : ∀ T : H →L[ℂ] H, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3 ≤ relayC1 inp.hAC inp.hCB + ε ∧
      inp.C_full T P / (Real.log P) ^ 3 ≤ relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε := by
    intro T
    let s_prod : ℕ → ℝ := fun n => (‖T‖ + 1) * inp.s_X n * inp.s_Y n
    have hT1_pos : 0 < ‖T‖ + 1 := by linarith [norm_nonneg T]
    have hsP_pos : ∀ n, 0 < s_prod n := fun n => by
      dsimp [s_prod]; exact mul_pos (mul_pos hT1_pos (inp.hs_X_pos n)) (inp.hs_Y_pos n)
    have hsP_anti : Antitone s_prod := by
      intro m n hmn
      dsimp [s_prod]
      have hX := inp.hs_X_anti hmn
      have hY := inp.hs_Y_anti hmn
      have hX_nn : 0 ≤ inp.s_X n := le_of_lt (inp.hs_X_pos n)
      have hY_nn : 0 ≤ inp.s_Y m := le_of_lt (inp.hs_Y_pos m)
      have h1 : inp.s_X n * inp.s_Y n ≤ inp.s_X m * inp.s_Y m :=
        mul_le_mul hX hY (le_of_lt (inp.hs_Y_pos n)) (le_of_lt (inp.hs_X_pos m))
      nlinarith
    have hsP_tend : Tendsto s_prod atTop (nhds 0) := by
      have h1 := (inp.hs_X_tend.const_mul (‖T‖ + 1)).mul inp.hs_Y_tend
      simpa [s_prod] using h1
    have hsP_slope : Tendsto (fun n : ℕ => (-Real.log (s_prod n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
        atTop (nhds ((inp.hAC + inp.hCB) / Real.sqrt 2)) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hcomb := (inp.hs_X_slope.add inp.hs_Y_slope).sub
        ((tendsto_const_nhds (x := Real.log (‖T‖ + 1))).div_atTop hsq_top)
      have hlim : inp.hAC / Real.sqrt 2 + inp.hCB / Real.sqrt 2 - 0 = (inp.hAC + inp.hCB) / Real.sqrt 2 := by ring
      rw [hlim] at hcomb
      refine hcomb.congr fun n => ?_
      dsimp [s_prod]
      have hXpos := inp.hs_X_pos n
      rw [Real.log_mul (by positivity) (ne_of_gt (inp.hs_Y_pos n)),
        Real.log_mul (ne_of_gt hT1_pos) (ne_of_gt hXpos)]
      ring
    have hsP_count : Tendsto (fun t : ℝ => (svCount s_prod t : ℝ) / t ^ 2)
        atTop (nhds (2 / (inp.hAC + inp.hCB) ^ 2)) := by
      have hhAC := inp.hhAC
      have hhCB := inp.hhCB
      have h1 := (thm_3_1_slope_iff_count_proved hsP_pos hsP_anti hsP_tend
        (by positivity : 0 < (inp.hAC + inp.hCB) / Real.sqrt 2)).mp hsP_slope
      have hval : 1 / ((inp.hAC + inp.hCB) / Real.sqrt 2) ^ 2 = 2 / (inp.hAC + inp.hCB) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [show inp.hAC + inp.hCB ≠ 0 by linarith]
      rwa [hval] at h1
    -- For any P > 0 where s_prod has summable log sum, Karamata bounds waterFillCap (s_scat T) P ≤ ∑' log(1 + P * s_prod^2)
    have hkaramata : ∀ P : ℝ, 0 < P →
        Summable (fun n : ℕ => Real.log (1 + P * (s_prod n) ^ 2)) →
        waterFillCap (inp.s_scat T) P ≤ ∑' n : ℕ, Real.log (1 + P * (s_prod n) ^ 2) := by
      intro P hP hsumP
      dsimp [waterFillCap]
      refine csSup_le ⟨0, fun _ => 0, ⟨fun _ => le_rfl, summable_zero, by simp [le_of_lt hP]⟩, by simp⟩ ?_
      rintro v ⟨p, ⟨hp_nn, hp_sum, hp_le⟩, rfl⟩
      -- Bound every partial sum ∑_{n < N} log(1 + p n * (s_scat T n)^2) ≤ ∑'_n log(1 + P * (s_prod n)^2)
      have hpartial : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, Real.log (1 + p n * (inp.s_scat T n) ^ 2) ≤
            ∑' n : ℕ, Real.log (1 + P * (s_prod n) ^ 2) := by
        intro N
        -- Find largest prefix M ≤ N with ∀ j < M, 0 < s_scat T j
        have hsplit : ∃ M ≤ N, (∀ j < M, 0 < inp.s_scat T j) ∧ (∀ j, M ≤ j → inp.s_scat T j = 0) ∨
            (∀ j < N, 0 < inp.s_scat T j) := by
          by_cases hall : ∀ j < N, 0 < inp.s_scat T j
          · exact ⟨N, le_rfl, Or.inr hall⟩
          · push Not at hall
            have hex : ∃ j : ℕ, inp.s_scat T j = 0 := by
              rcases hall with ⟨j, _, hj⟩
              exact ⟨j, le_antisymm hj (inp.hs_scat_nonneg T j)⟩
            let M := Nat.find hex
            have hM0 : inp.s_scat T M = 0 := Nat.find_spec hex
            have hMN : M ≤ N := by
              rcases hall with ⟨j, hjN, hj0⟩
              exact le_trans (Nat.find_min' hex (le_antisymm hj0 (inp.hs_scat_nonneg T j))) (le_of_lt hjN)
            refine ⟨M, hMN, Or.inl ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
            · exact lt_of_le_of_ne (inp.hs_scat_nonneg T j) (Ne.symm (Nat.find_min hex hj))
            · exact le_antisymm (hM0 ▸ inp.hs_scat_anti T hj) (inp.hs_scat_nonneg T j)
        have hkar_pos : ∀ M : ℕ, (∀ j < M, 0 < inp.s_scat T j) →
            ∑ j ∈ Finset.range M, Real.log (1 + p j * (inp.s_scat T j) ^ 2) ≤
              ∑ j ∈ Finset.range M, Real.log (1 + P * (s_prod j) ^ 2) := by
          intro M hM_pos
          have hstep1 : ∑ j ∈ Finset.range M, Real.log (1 + p j * (inp.s_scat T j) ^ 2) ≤
              ∑ j ∈ Finset.range M, Real.log (1 + P * (inp.s_scat T j) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hpj : p j ≤ P := le_trans (hp_sum.le_tsum j fun k _ => hp_nn k) hp_le
            exact Real.log_le_log (by nlinarith [hp_nn j, sq_nonneg (inp.s_scat T j)])
              (by nlinarith [sq_nonneg (inp.s_scat T j)])
          have hstep2 : ∑ j ∈ Finset.range M, Real.log (1 + P * (inp.s_scat T j) ^ 2) ≤
              ∑ j ∈ Finset.range M, Real.log (1 + P * (s_prod j) ^ 2) := by
            let aF : Fin M → ℝ := fun i => Real.log (inp.s_scat T i.1)
            let bF : Fin M → ℝ := fun i => Real.log (s_prod i.1)
            have ha_anti : Antitone aF := fun i j hij =>
              Real.log_le_log (hM_pos j.1 j.2) (inp.hs_scat_anti T hij)
            have hb_anti : Antitone bF := fun i j hij =>
              Real.log_le_log (hsP_pos j.1) (hsP_anti hij)
            have hpref : ∀ k : ℕ, k ≤ M →
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < k), aF i ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < k), bF i := by
              intro k hk
              have hsum_a : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < k), aF i =
                  ∑ j ∈ Finset.range k, Real.log (inp.s_scat T j) := by
                refine Finset.sum_nbij (fun i : Fin M => i.1) ?_ ?_ ?_ ?_
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro j hj
                  have hjk : j < k := Finset.mem_range.mp hj
                  exact ⟨⟨j, lt_of_lt_of_le hjk hk⟩, by simp [hjk], rfl⟩
                · intro _ _; rfl
              have hsum_b : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < k), bF i =
                  ∑ j ∈ Finset.range k, Real.log (s_prod j) := by
                refine Finset.sum_nbij (fun i : Fin M => i.1) ?_ ?_ ?_ ?_
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro j hj
                  have hjk : j < k := Finset.mem_range.mp hj
                  exact ⟨⟨j, lt_of_lt_of_le hjk hk⟩, by simp [hjk], rfl⟩
                · intro _ _; rfl
              rw [hsum_a, hsum_b]
              exact inp.h_weyl_horn T k (fun j hj => hM_pos j (lt_of_lt_of_le hj hk))
            have hconv := thm_5_8_weyl_horn_capacity_majorization_proved.2 P hP
            have hkar := thm_5_8_weyl_horn_capacity_majorization_proved.1 M aF bF
              (fun u => Real.log (1 + P * Real.exp (2 * u))) ha_anti hb_anti hpref hconv.1 hconv.2
            have heq_a : ∑ i : Fin M, Real.log (1 + P * Real.exp (2 * aF i)) =
                ∑ j ∈ Finset.range M, Real.log (1 + P * (inp.s_scat T j) ^ 2) := by
              rw [← Fin.sum_univ_eq_sum_range (fun j => Real.log (1 + P * (inp.s_scat T j) ^ 2))]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [aF]
              rw [show 2 * Real.log (inp.s_scat T i.1) = Real.log (inp.s_scat T i.1) + Real.log (inp.s_scat T i.1) by ring,
                Real.exp_add, Real.exp_log (hM_pos i.1 i.2), sq]
            have heq_b : ∑ i : Fin M, Real.log (1 + P * Real.exp (2 * bF i)) =
                ∑ j ∈ Finset.range M, Real.log (1 + P * (s_prod j) ^ 2) := by
              rw [← Fin.sum_univ_eq_sum_range (fun j => Real.log (1 + P * (s_prod j) ^ 2))]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [bF]
              rw [show 2 * Real.log (s_prod i.1) = Real.log (s_prod i.1) + Real.log (s_prod i.1) by ring,
                Real.exp_add, Real.exp_log (hsP_pos i.1), sq]
            rwa [heq_a, heq_b] at hkar
          exact le_trans hstep1 hstep2
        rcases hsplit with ⟨M, hMN, hcase⟩
        rcases hcase with ⟨hM_pos, hM_zero⟩ | hall_pos
        · rw [← Finset.sum_range_add_sum_Ico _ hMN]
          have htail0 : ∑ j ∈ Finset.Ico M N, Real.log (1 + p j * (inp.s_scat T j) ^ 2) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hM_zero j (Finset.mem_Ico.mp hj).1]; simp
          rw [htail0, add_zero]
          exact le_trans (hkar_pos M hM_pos) (hsumP.sum_le_tsum (Finset.range M) fun j _ =>
            Real.log_nonneg (by nlinarith [hP, sq_nonneg (s_prod j)]))
        · exact le_trans (hkar_pos N hall_pos) (hsumP.sum_le_tsum (Finset.range N) fun j _ =>
            Real.log_nonneg (by nlinarith [hP, sq_nonneg (s_prod j)]))
      have hsum_p : Summable (fun n : ℕ => Real.log (1 + p n * (inp.s_scat T n) ^ 2)) :=
        summable_of_sum_range_le
          (fun n => Real.log_nonneg (by nlinarith [hp_nn n, sq_nonneg (inp.s_scat T n)])) hpartial
      exact hsum_p.tsum_le_of_sum_range_le hpartial
    have hscat_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3 ≤ relayC1 inp.hAC inp.hCB + ε := by
      intro ε hε
      have htsum_ev := tsum_log_one_add_mul_sq_upper hsP_pos hsP_anti hsP_tend
        (by positivity : 0 ≤ 2 / (inp.hAC + inp.hCB) ^ 2)
        (fun δ hδ => (hsP_count.eventually (gt_mem_nhds (by linarith))).mono fun t ht => le_of_lt ht) ε hε
      filter_upwards [htsum_ev, Filter.eventually_ge_atTop (Real.exp 1)] with P hPsum hP
      have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 1) hP
      have hL_pos : 0 < Real.log P := by
        have := Real.log_le_log (Real.exp_pos 1) hP; rw [Real.log_exp] at this; linarith
      have h1 := hkaramata P hP_pos hPsum.1
      have h2 : (2 / (inp.hAC + inp.hCB) ^ 2) / 12 = relayC1 inp.hAC inp.hCB := by
        dsimp [relayC1]; field_simp [show inp.hAC + inp.hCB ≠ 0 by linarith [inp.hhAC, inp.hhCB]]; ring
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (Real.log P) ^ 3)
      linarith [hPsum.2]
    intro ε hε
    have h2P_top : Tendsto (fun P : ℝ => 2 * P) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have hD2_ev := (h2P_top.eventually (hD_cap.eventually (gt_mem_nhds (by linarith : relayC0 inp.hAB < relayC0 inp.hAB + ε / 6))))
    have hS2_ev := h2P_top.eventually (hscat_up (ε / 6) (by linarith))
    have hrat_ev := (tendsto_log_mul_div_log_cube (by norm_num : (0 : ℝ) < 2)).eventually
      (gt_mem_nhds (show (1 : ℝ) < 1 + ε / (4 * (relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε / 3 + 1)) by
        have h0 : 0 ≤ relayC0 inp.hAB := by dsimp [relayC0]; positivity
        have h1 : 0 ≤ relayC1 inp.hAC inp.hCB := by dsimp [relayC1]; positivity
        have hpos : 0 < ε / (4 * (relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε / 3 + 1)) := by positivity
        linarith))
    filter_upwards [hscat_up ε hε, hD2_ev, hS2_ev, hrat_ev, Filter.eventually_ge_atTop (Real.exp 1)] with
        P hS hD2 hS2 hrat hP
    refine ⟨hS, ?_⟩
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 1) hP
    have hL_pos : 0 < Real.log P := by
      have := Real.log_le_log (Real.exp_pos 1) hP; rw [Real.log_exp] at this; linarith
    have hL2_pos : 0 < Real.log (2 * P) := by
      have := Real.log_le_log hP_pos (show P ≤ 2 * P by linarith); linarith
    have hsplit := inp.h_noise_split T P hP_pos
    let M_sum := relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε / 3
    have hM_nn : 0 ≤ M_sum := by
      have h0 : 0 ≤ relayC0 inp.hAB := by dsimp [relayC0]; positivity
      have h1 : 0 ≤ relayC1 inp.hAC inp.hCB := by dsimp [relayC1]; positivity
      dsimp [M_sum]; linarith
    have hsum_le : (waterFillCap inp.s_D (2 * P) + waterFillCap (inp.s_scat T) (2 * P)) / (Real.log (2 * P)) ^ 3 ≤ M_sum := by
      rw [add_div]; dsimp [M_sum]; linarith
    have hdiv_le : inp.C_full T P / (Real.log P) ^ 3 ≤
        ((waterFillCap inp.s_D (2 * P) + waterFillCap (inp.s_scat T) (2 * P)) / (Real.log (2 * P)) ^ 3) *
          ((Real.log (2 * P)) ^ 3 / (Real.log P) ^ 3) := by
      rw [div_mul_div_cancel₀ (by positivity)]
      exact div_le_div_of_nonneg_right hsplit (by positivity)
    have hprod_le : M_sum * ((Real.log (2 * P)) ^ 3 / (Real.log P) ^ 3) ≤
        M_sum * (1 + ε / (4 * (M_sum + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hrat) hM_nn
    have hM_mul : M_sum * (ε / (4 * (M_sum + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hrat_nn : 0 ≤ (Real.log (2 * P)) ^ 3 / (Real.log P) ^ 3 := by positivity
    have hcomb1 : ((waterFillCap inp.s_D (2 * P) + waterFillCap (inp.s_scat T) (2 * P)) / (Real.log (2 * P)) ^ 3) *
        ((Real.log (2 * P)) ^ 3 / (Real.log P) ^ 3) ≤ M_sum * ((Real.log (2 * P)) ^ 3 / (Real.log P) ^ 3) :=
      mul_le_mul_of_nonneg_right hsum_le hrat_nn
    dsimp [M_sum] at hprod_le hM_mul hcomb1
    linarith
  -- Step 2: Existential construction inside passive ball via thm_5_2 + thm_5_9
  let α : ℝ := 1 / (10 * inp.B)
  have hα : 0 < α := by have hB := inp.hB_pos; dsimp [α]; positivity
  obtain ⟨E, hE_recip, hE_norm, V_scat, V_rel, V_dir, N₀, hV_scat, hV_rel, hV_dir, hC_lo⟩ :=
    inp.h_log_vol_ball α hα
  let T : H →L[ℂ] H := ((Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H) + E
  have hball := (thm_5_2_passive_reciprocal_ball_proved K inp.hS_recip inp.hS_poynting
    inp.hB_pos inp.hS_norm).1 E hE_recip hE_norm
  rcases hball with ⟨hT_recip, _, _, _, χ, hχ_recip, hχ_eq, hLS, hχ_diss⟩
  have hscat_lo := thm_5_9_log_volume_to_capacity_rate_proved
    (show 0 < inp.hAC + inp.hCB by linarith [inp.hhAC, inp.hhCB])
    hV_scat (fun P hP n hn => (hC_lo P hP n hn).1)
  have hrel_lo := thm_5_9_log_volume_to_capacity_rate_proved
    (show 0 < inp.hAC + inp.hCB by linarith [inp.hhAC, inp.hhCB])
    hV_rel (fun P hP n hn => (hC_lo P hP n hn).2.1)
  have hdir_lo := thm_5_9_log_volume_to_capacity_rate_proved inp.hhAB
    hV_dir (fun P hP n hn => (hC_lo P hP n hn).2.2)
  have hscat_tend : Tendsto (fun P : ℝ => waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3)
      atTop (nhds (relayC1 inp.hAC inp.hCB)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Filter.eventually_atTop.mp ((h_univ_upper T (ε / 2) (by linarith)).and
      (hscat_lo (ε / 2) (by linarith))) with ⟨P₀, hP₀⟩
    refine ⟨P₀, fun P hP => ?_⟩
    have h1 := (hP₀ P hP).1.1
    have h2 := (hP₀ P hP).2
    rw [Real.dist_eq, abs_lt]
    dsimp [relayC1] at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  have hfull_band : ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      max (relayC0 inp.hAB) (relayC1 inp.hAC inp.hCB) - ε ≤ inp.C_full T P / (Real.log P) ^ 3 ∧
      inp.C_full T P / (Real.log P) ^ 3 ≤ relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε := by
    intro ε hε
    filter_upwards [h_univ_upper T ε hε, hrel_lo ε hε, hdir_lo ε hε] with P hup hrel hdir
    refine ⟨?_, hup.2⟩
    dsimp [relayC0, relayC1]
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  exact ⟨h_univ_upper, T, χ, hT_recip, hχ_recip, hχ_eq, hLS, hχ_diss, hscat_tend, hfull_band⟩

theorem thm_5_multirelay_network_proved
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Conjugation H} (inp : MultiRelayInput ι H K) :
    let P_full : Finset (List ι) := insert ([] : List ι) (simplePaths (Finset.univ : Finset ι))
    let P_rel : Finset (List ι) := simplePaths (Finset.univ : Finset ι)
    let c_path : List ι → ℝ := fun π =>
      1 / (6 * (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2)
    (∀ cfg : inp.Cfg,
      ∃ uχ : (H →L[ℂ] H)ˣ,
        (uχ : H →L[ℂ] H) = inp.χ_R cfg ∧
        ∃ uQ : (H →L[ℂ] H)ˣ,
          (uQ : H →L[ℂ] H) = ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - inp.G_RR ∧
          ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ (inp.M₀ cfg) ^ 2 / inp.η cfg) ∧
    (∀ π ∈ P_full, 0 < pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ∧
    (∀ cfg : inp.Cfg, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.C_net cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_full, c_path π) + ε ∧
      inp.C_sub cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_rel, c_path π) + ε) ∧
    (∀ δ : ℝ, 0 < δ → ∃ cfg₀ : inp.Cfg, IsReciprocal K (inp.χ_R cfg₀) ∧ inp.M₀ cfg₀ ≤ δ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_full.sup' (Finset.insert_nonempty _ _) c_path - ε ≤
          inp.C_net cfg₀ P / (Real.log P) ^ 3) ∧
      (∀ hne : P_rel.Nonempty, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_rel.sup' hne c_path - ε ≤
          inp.C_sub cfg₀ P / (Real.log P) ^ 3)) := by
  intro P_full P_rel c_path
  have hlen_pos : ∀ π : List ι, 0 < pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π :=
    pathInversiveLength_pos inp.hh_AB inp.hh_fromA inp.hh_toB inp.hh_rel
  -- Part 1: Unconditional Lax-Milgram well-posedness for EVERY coercive cfg
  have hpart1 : ∀ cfg : inp.Cfg,
      ∃ uχ : (H →L[ℂ] H)ˣ,
        (uχ : H →L[ℂ] H) = inp.χ_R cfg ∧
        ∃ uQ : (H →L[ℂ] H)ˣ,
          (uQ : H →L[ℂ] H) = ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - inp.G_RR ∧
          ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ (inp.M₀ cfg) ^ 2 / inp.η cfg := by
    intro cfg
    obtain ⟨uχ, huχ, _, _, uQ, huQ, huQ_norm⟩ :=
      thm_5_3_lax_milgram_multirelay_wellposed_proved (inp.hM₀ cfg) (inp.hη cfg)
        (inp.hχ_norm cfg) (inp.hχ_coercive cfg) inp.hG_poynting
    exact ⟨uχ, huχ, uQ, huQ, huQ_norm⟩
  -- Helper: per-path scaled capacity limit waterFillCap (s_path cfg π) (m * P) / (log P)^3 → c_path π
  have hpath_cap : ∀ (cfg : inp.Cfg) (π : List ι), π ∈ P_full → ∀ m : ℝ, 0 < m →
      Tendsto (fun P : ℝ => waterFillCap (inp.s_path cfg π) (m * P) / (Real.log P) ^ 3)
        atTop (nhds (c_path π)) := by
    intro cfg π hπ m hm
    have hH_pos : 0 < pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π := hlen_pos π
    have hc_pos : 0 < pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π / Real.sqrt 2 := by positivity
    have hcount := (thm_3_1_slope_iff_count_proved (inp.hs_path_pos cfg π) (inp.hs_path_anti cfg π)
      (inp.hs_path_tend cfg π) hc_pos).mp (inp.hs_path_slope cfg π hπ)
    have hval : 1 / (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π / Real.sqrt 2) ^ 2 =
        2 / (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [ne_of_gt hH_pos]
    rw [hval] at hcount
    have hbase_env := thm_3_2_waterfilling_capacity_asymptotics_proved (inp.hs_path_pos cfg π)
      (inp.hs_path_anti cfg π) (inp.hs_path_tend cfg π)
      (L := 2 / (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2)
      (U := 2 / (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2)
      (by positivity) le_rfl
      (fun ε hε => (hcount.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun t ht =>
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hbase : Tendsto (fun Q : ℝ => waterFillCap (inp.s_path cfg π) Q / (Real.log Q) ^ 3)
        atTop (nhds (c_path π)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Filter.eventually_atTop.mp (hbase_env (ε / 2) (by linarith)) with ⟨Q₀, hQ₀⟩
      refine ⟨Q₀, fun Q hQ => ?_⟩
      have h1 := hQ₀ Q hQ
      have heq : (2 / (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2) / 12 = c_path π := by
        dsimp [c_path]; ring
      rw [heq] at h1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hmP : Tendsto (fun P : ℝ => m * P) atTop atTop := Tendsto.const_mul_atTop hm tendsto_id
    have hprod := (hbase.comp hmP).mul (tendsto_log_mul_div_log_cube hm)
    rw [mul_one] at hprod
    refine hprod.congr' (Filter.eventually_atTop.mpr ⟨max (Real.exp 1) (Real.exp 1 / m), fun P hP => ?_⟩)
    have hmP_ge : Real.exp 1 ≤ m * P := by
      have : Real.exp 1 / m ≤ P := le_trans (le_max_right _ _) hP
      have := mul_le_mul_of_nonneg_left this (le_of_lt hm)
      rwa [mul_div_cancel₀ _ (ne_of_gt hm)] at this
    have hLmP_ne : Real.log (m * P) ≠ 0 := by
      have := Real.log_le_log (Real.exp_pos 1) hmP_ge; rw [Real.log_exp] at this; linarith
    dsimp [Function.comp]
    field_simp [hLmP_ne]
  -- Part 3: Universal upper bounds for every cfg on both P_full and P_rel
  have hpart3 : ∀ cfg : inp.Cfg, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.C_net cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_full, c_path π) + ε ∧
      inp.C_sub cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_rel, c_path π) + ε := by
    intro cfg ε hε
    have hm_full : (0 : ℝ) < (P_full.card : ℝ) := by
      have : 0 < P_full.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
      exact_mod_cast this
    have hm_rel : (0 : ℝ) < (max 1 P_rel.card : ℝ) := by
      have : 0 < max 1 P_rel.card := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      exact_mod_cast this
    have hsum_full : Tendsto (fun P : ℝ =>
        ∑ π ∈ P_full, waterFillCap (inp.s_path cfg π) ((P_full.card : ℝ) * P) / (Real.log P) ^ 3)
        atTop (nhds (∑ π ∈ P_full, c_path π)) :=
      tendsto_finsetSum P_full fun π hπ => hpath_cap cfg π hπ (P_full.card : ℝ) hm_full
    have hsum_rel : Tendsto (fun P : ℝ =>
        ∑ π ∈ P_rel, waterFillCap (inp.s_path cfg π) ((max 1 P_rel.card : ℝ) * P) / (Real.log P) ^ 3)
        atTop (nhds (∑ π ∈ P_rel, c_path π)) :=
      tendsto_finsetSum P_rel fun π hπ =>
        hpath_cap cfg π (Finset.mem_insert_of_mem hπ) (max 1 P_rel.card : ℝ) hm_rel
    filter_upwards [hsum_full.eventually (gt_mem_nhds (show (∑ π ∈ P_full, c_path π) < (∑ π ∈ P_full, c_path π) + ε by linarith)),
      hsum_rel.eventually (gt_mem_nhds (show (∑ π ∈ P_rel, c_path π) < (∑ π ∈ P_rel, c_path π) + ε by linarith)),
      Filter.eventually_ge_atTop (Real.exp 1)] with P hsf hsr hP
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos 1) hP
    have hL_pos : 0 < Real.log P := by
      have := Real.log_le_log (Real.exp_pos 1) hP; rw [Real.log_exp] at this; linarith
    have hnet := inp.h_net_split cfg P hP_pos
    have hsub := inp.h_sub_split cfg P hP_pos
    have h1 : inp.C_net cfg P / (Real.log P) ^ 3 ≤
        ∑ π ∈ P_full, waterFillCap (inp.s_path cfg π) ((P_full.card : ℝ) * P) / (Real.log P) ^ 3 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hnet (by positivity)
    have h2 : inp.C_sub cfg P / (Real.log P) ^ 3 ≤
        ∑ π ∈ P_rel, waterFillCap (inp.s_path cfg π) ((max 1 P_rel.card : ℝ) * P) / (Real.log P) ^ 3 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsub (by positivity)
    exact ⟨le_trans h1 (le_of_lt hsf), le_trans h2 (le_of_lt hsr)⟩
  -- Part 4: Existential reciprocal configuration under arbitrary norm ceiling δ > 0
  have hpart4 : ∀ δ : ℝ, 0 < δ → ∃ cfg₀ : inp.Cfg, IsReciprocal K (inp.χ_R cfg₀) ∧ inp.M₀ cfg₀ ≤ δ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_full.sup' (Finset.insert_nonempty _ _) c_path - ε ≤
          inp.C_net cfg₀ P / (Real.log P) ^ 3) ∧
      (∀ hne : P_rel.Nonempty, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_rel.sup' hne c_path - ε ≤
          inp.C_sub cfg₀ P / (Real.log P) ^ 3) := by
    intro δ hδ
    obtain ⟨cfg₀, hrecip₀, hM₀_le, V_net, V_sub, N₀, hV_net, hV_sub⟩ := inp.h_exist_log_vol δ hδ
    refine ⟨cfg₀, hrecip₀, hM₀_le, ?_, ?_⟩
    · intro ε hε
      have hall : ∀ π ∈ P_full, ∀ᶠ P : ℝ in atTop, c_path π - ε ≤ inp.C_net cfg₀ P / (Real.log P) ^ 3 :=
        fun π hπ => thm_5_9_log_volume_to_capacity_rate_proved (hlen_pos π) (hV_net π hπ).1 (hV_net π hπ).2 ε hε
      have hfin_ev : ∀ᶠ P : ℝ in atTop, ∀ π ∈ P_full, c_path π - ε ≤ inp.C_net cfg₀ P / (Real.log P) ^ 3 :=
        (Filter.eventually_all_finset P_full).mpr hall
      filter_upwards [hfin_ev] with P hP
      rw [sub_le_iff_le_add]
      exact Finset.sup'_le _ _ fun π hπ => sub_le_iff_le_add.mp (hP π hπ)
    · intro hne ε hε
      have hall : ∀ π ∈ P_rel, ∀ᶠ P : ℝ in atTop, c_path π - ε ≤ inp.C_sub cfg₀ P / (Real.log P) ^ 3 :=
        fun π hπ => thm_5_9_log_volume_to_capacity_rate_proved (hlen_pos π) (hV_sub π hπ).1 (hV_sub π hπ).2 ε hε
      have hfin_ev : ∀ᶠ P : ℝ in atTop, ∀ π ∈ P_rel, c_path π - ε ≤ inp.C_sub cfg₀ P / (Real.log P) ^ 3 :=
        (Filter.eventually_all_finset P_rel).mpr hall
      filter_upwards [hfin_ev] with P hP
      rw [sub_le_iff_le_add]
      exact Finset.sup'_le _ _ fun π hπ => sub_le_iff_le_add.mp (hP π hπ)
  exact ⟨hpart1, fun π _ => hlen_pos π, hpart3, hpart4⟩

theorem thm_6_gravitational_capacity_proved {a b d : ℝ} {κ : ℕ}
    (inp : GravitationalChannelInput a b d κ) :
    let h := inversiveDist a b d
    ((fun L : ℝ => inp.C_inf L - (L ^ 3 / (3 * h ^ 2) - (κ : ℝ) * L ^ 2 * Real.log L / h ^ 2))
      =O[atTop] (fun L : ℝ => L ^ 2)) ∧
    (∀ (t : ℝ) (r : ℝ → ℕ), t ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun L : ℝ => min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) atTop (nhds t) →
      Tendsto (fun L : ℝ => inp.C_r (r L) L / inp.C_inf L) atTop (nhds (captureCurve t))) := by
  intro h
  have hh_pos : 0 < h := by
    have hkel := thm_2_1_kelvin_inversion_exact_proved inp.ha inp.hb inp.hd
    rcases hkel.1 with ⟨z₀, ⟨h1, h2, h3⟩, _⟩
    exact (hkel.2 z₀ h1 h2 h3).2.2.2.1
  have hsum_bigO := thm_6_2_gravity_two_term_asymptotics_proved hh_pos (κ : ℝ)
  have hdiff_inf : (fun L : ℝ => inp.C_inf L - gravCapSumInf L h (κ : ℝ)) =O[atTop] (fun L : ℝ => L ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨inp.M_err, Filter.eventually_atTop.mpr ⟨max inp.L₀ 1, fun L hL => ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg L)]
    exact inp.h_uniform_inf L (le_trans (le_max_left _ _) hL)
  have hpart1 : (fun L : ℝ => inp.C_inf L - (L ^ 3 / (3 * h ^ 2) - (κ : ℝ) * L ^ 2 * Real.log L / h ^ 2))
      =O[atTop] (fun L : ℝ => L ^ 2) := by
    have hadd := hdiff_inf.add hsum_bigO
    refine hadd.congr' (Filter.Eventually.of_forall fun L => by ring) Filter.EventuallyEq.rfl
  refine ⟨hpart1, ?_⟩
  -- Part 2: C_r(r L, L) / C_inf(L) → captureCurve t
  intro t r ht hr_tend
  have hgrav_lim := thm_6_3_gravity_array_capture_fraction_proved.1 h (κ : ℝ) t r hh_pos ht hr_tend
  -- gravCapSumInf L h κ / L^3 → 1 / (3 h^2) > 0
  have hinf_div_L3 : Tendsto (fun L : ℝ => gravCapSumInf L h (κ : ℝ) / L ^ 3)
      atTop (nhds (1 / (3 * h ^ 2))) := by
    have hrem : Tendsto (fun L : ℝ =>
        (gravCapSumInf L h (κ : ℝ) - (L ^ 3 / (3 * h ^ 2) - (κ : ℝ) * L ^ 2 * Real.log L / h ^ 2)) / L ^ 3)
        atTop (nhds 0) := by
      rw [Asymptotics.isBigO_iff] at hsum_bigO
      rcases hsum_bigO with ⟨C, hC⟩
      have hdom : Tendsto (fun L : ℝ => |C| / L) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [hC, Filter.eventually_ge_atTop (1 : ℝ)] with L hCL hL1
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ L ^ 3)]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg L)] at hCL
      have hC_le : C * L ^ 2 ≤ |C| * L ^ 2 := by gcongr; exact le_abs_self C
      have hdiv : |C| * L ^ 2 / L ^ 3 = |C| / L := by field_simp [show L ≠ 0 by linarith]
      rw [← hdiv]
      exact div_le_div_of_nonneg_right (le_trans hCL hC_le) (by positivity)
    have hlog_zero : Tendsto (fun L : ℝ => ((κ : ℝ) / h ^ 2) * (Real.log L / L)) atTop (nhds 0) := by
      have hlog1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      simpa using hlog1.const_mul ((κ : ℝ) / h ^ 2)
    have hcomb := (tendsto_const_nhds (x := 1 / (3 * h ^ 2))).sub hlog_zero |>.add hrem
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
    have hLne : L ≠ 0 := by linarith
    field_simp [hLne, ne_of_gt hh_pos]
    ring
  have hL2_div_inf : Tendsto (fun L : ℝ => L ^ 2 / gravCapSumInf L h (κ : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℝ => (1 / L) / (gravCapSumInf L h (κ : ℝ) / L ^ 3))
        atTop (nhds (0 / (1 / (3 * h ^ 2)))) :=
      (tendsto_const_nhds.div_atTop tendsto_id).div hinf_div_L3 (by positivity)
    rw [zero_div] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
    have hLne : L ≠ 0 := by linarith
    field_simp [hLne]
  have herr_r : Tendsto (fun L : ℝ => (inp.C_r (r L) L - gravCapSumR (r L) L h (κ : ℝ)) / gravCapSumInf L h (κ : ℝ))
      atTop (nhds 0) := by
    have hdom : Tendsto (fun L : ℝ => inp.M_err * (L ^ 2 / gravCapSumInf L h (κ : ℝ))) atTop (nhds 0) := by
      simpa using hL2_div_inf.const_mul inp.M_err
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hinf_div_L3.eventually (lt_mem_nhds (by positivity : 0 < 1 / (3 * h ^ 2))),
      Filter.eventually_ge_atTop (max inp.L₀ 1)] with L hinf_pos hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hinf_p : 0 < gravCapSumInf L h (κ : ℝ) := by
      have := (lt_div_iff₀ (by positivity : 0 < L ^ 3)).mp hinf_pos; linarith
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hinf_p), mul_div_assoc']
    exact div_le_div_of_nonneg_right (inp.h_uniform_r (r L) L (le_trans (le_max_left _ _) hL)) (le_of_lt hinf_p)
  have herr_inf : Tendsto (fun L : ℝ => (inp.C_inf L - gravCapSumInf L h (κ : ℝ)) / gravCapSumInf L h (κ : ℝ))
      atTop (nhds 0) := by
    have hdom : Tendsto (fun L : ℝ => inp.M_err * (L ^ 2 / gravCapSumInf L h (κ : ℝ))) atTop (nhds 0) := by
      simpa using hL2_div_inf.const_mul inp.M_err
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hinf_div_L3.eventually (lt_mem_nhds (by positivity : 0 < 1 / (3 * h ^ 2))),
      Filter.eventually_ge_atTop (max inp.L₀ 1)] with L hinf_pos hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hinf_p : 0 < gravCapSumInf L h (κ : ℝ) := by
      have := (lt_div_iff₀ (by positivity : 0 < L ^ 3)).mp hinf_pos; linarith
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hinf_p), mul_div_assoc']
    exact div_le_div_of_nonneg_right (inp.h_uniform_inf L (le_trans (le_max_left _ _) hL)) (le_of_lt hinf_p)
  have hquot : Tendsto (fun L : ℝ =>
      (gravCapSumR (r L) L h (κ : ℝ) / gravCapSumInf L h (κ : ℝ) +
        (inp.C_r (r L) L - gravCapSumR (r L) L h (κ : ℝ)) / gravCapSumInf L h (κ : ℝ)) /
      (1 + (inp.C_inf L - gravCapSumInf L h (κ : ℝ)) / gravCapSumInf L h (κ : ℝ)))
      atTop (nhds ((captureCurve t + 0) / (1 + 0))) :=
    (hgrav_lim.add herr_r).div (tendsto_const_nhds.add herr_inf) (by norm_num)
  simp only [add_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hinf_div_L3.eventually (lt_mem_nhds (by positivity : 0 < 1 / (3 * h ^ 2))),
    Filter.eventually_ge_atTop (1 : ℝ)] with L hinf_pos hL1
  have hinf_ne : gravCapSumInf L h (κ : ℝ) ≠ 0 := by
    have := (lt_div_iff₀ (by positivity : 0 < L ^ 3)).mp hinf_pos; linarith
  field_simp [hinf_ne]
  ring

end MaxwellCapacity
