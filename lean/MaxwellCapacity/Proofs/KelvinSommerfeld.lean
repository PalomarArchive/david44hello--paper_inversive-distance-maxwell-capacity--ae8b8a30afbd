/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace MaxwellCapacity

open Filter MeasureTheory
open scoped BigOperators Topology

/-! ### Auxiliary lemmas for Kelvin inversion and small-gap asymptotics -/

private lemma arcosh_one_add_two_mul {u : ℝ} (hu : 0 ≤ u) :
    Real.arcosh (1 + 2 * u) = 2 * Real.arsinh (Real.sqrt u) := by
  have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
  have h_nonneg : 0 ≤ 2 * Real.arsinh (Real.sqrt u) := by
    have : 0 ≤ Real.arsinh (Real.sqrt u) := by
      rw [Real.arsinh_nonneg_iff]
      exact Real.sqrt_nonneg u
    linarith
  have h_cosh : Real.cosh (2 * Real.arsinh (Real.sqrt u)) = 1 + 2 * u := by
    rw [Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh, hsq]
    ring
  rw [← h_cosh, Real.arcosh_cosh h_nonneg]

private lemma tendsto_arsinh_div_self :
    Tendsto (fun y : ℝ => Real.arsinh y / y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hderiv : HasDerivAt Real.arsinh 1 0 := by
    simpa [Real.sqrt_one] using Real.hasDerivAt_arsinh 0
  have h1 := hderiv.tendsto_slope_zero_right
  simpa [Real.arsinh_zero, div_eq_inv_mul] using h1

private lemma tendsto_log_one_add_div_self :
    Tendsto (fun y : ℝ => Real.log (1 + y) / y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hderiv : HasDerivAt (fun y : ℝ => Real.log (1 + y)) 1 0 := by
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) 1 0 := (hasDerivAt_id 0).const_add 1
    have h2 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    simpa using h1.log h2
  have h1 := hderiv.tendsto_slope_zero_right
  simpa [Real.log_one, div_eq_inv_mul] using h1

private lemma tendsto_inversiveDist_ratio_general {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun g : ℝ => inversiveDist a b (a + b + g) / Real.sqrt g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (2 * (a + b) / (a * b)))) := by
  let u : ℝ → ℝ := fun g => g * (2 * (a + b) + g) / (4 * a * b)
  let c : ℝ := (a + b) / (2 * a * b)
  have hc : 0 < c := by positivity
  have hu_pos : ∀ g : ℝ, 0 < g → 0 < u g := fun g hg => by
    dsimp [u]; positivity
  have hu_tend : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_ ?_
    · have hc0 : Continuous u := by
        dsimp [u]; fun_prop
      have h0 : u 0 = 0 := by dsimp [u]; ring
      have h1 : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (u 0)) :=
        (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at h1
    · exact eventually_nhdsWithin_of_forall fun g hg => hu_pos g hg
  have hsqrt_u_tend :
      Tendsto (fun g => Real.sqrt (u g)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun g => Real.sqrt (u g)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
          (hu_tend.mono_right nhdsWithin_le_nhds)
      simpa using h1
    · exact eventually_nhdsWithin_of_forall fun g hg => Real.sqrt_pos.mpr (hu_pos g hg)
  have h_arsinh :
      Tendsto (fun g => Real.arsinh (Real.sqrt (u g)) / Real.sqrt (u g))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_arsinh_div_self.comp hsqrt_u_tend
  have h_fac :
      Tendsto (fun g => Real.sqrt ((2 * (a + b) + g) / (4 * a * b)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt c)) := by
    have hcont : Continuous (fun g : ℝ => Real.sqrt ((2 * (a + b) + g) / (4 * a * b))) := by
      fun_prop
    have hval : (2 * (a + b) + 0) / (4 * a * b) = c := by dsimp [c]; ring
    have h1 : Tendsto (fun g : ℝ => Real.sqrt ((2 * (a + b) + g) / (4 * a * b)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt ((2 * (a + b) + 0) / (4 * a * b)))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at h1
  have h_prod :
      Tendsto (fun g => 2 * (Real.arsinh (Real.sqrt (u g)) / Real.sqrt (u g)) *
          Real.sqrt ((2 * (a + b) + g) / (4 * a * b)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 1 * Real.sqrt c)) :=
    ((h_arsinh.const_mul 2).mul h_fac)
  have h_lim_eq : 2 * 1 * Real.sqrt c = Real.sqrt (2 * (a + b) / (a * b)) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [mul_one, h2, ← Real.sqrt_mul (by norm_num)]
    congr 1
    dsimp [c]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  rw [h_lim_eq] at h_prod
  refine h_prod.congr' (eventually_nhdsWithin_of_forall fun g hg => ?_)
  dsimp only
  have hg' : 0 < g := hg
  have harg : inversiveArg a b (a + b + g) = 1 + 2 * u g := by
    dsimp [inversiveArg, u]
    field_simp
    ring
  have hdist : inversiveDist a b (a + b + g) = 2 * Real.arsinh (Real.sqrt (u g)) := by
    dsimp [inversiveDist]
    rw [harg, arcosh_one_add_two_mul (le_of_lt (hu_pos g hg'))]
  have hsqrt_split : Real.sqrt (u g) = Real.sqrt g * Real.sqrt ((2 * (a + b) + g) / (4 * a * b)) := by
    dsimp [u]
    rw [show g * (2 * (a + b) + g) / (4 * a * b) = g * ((2 * (a + b) + g) / (4 * a * b)) by ring,
      Real.sqrt_mul (le_of_lt hg')]
  have hsg : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg')
  have hsf : Real.sqrt ((2 * (a + b) + g) / (4 * a * b)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [hdist, hsqrt_split]
  field_simp [hsg, hsf]

/-! ### Theorem 2.1: Exact Kelvin Inversion -/

theorem thm_2_1_kelvin_inversion_exact_proved {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) :
    (∃! z₀ : ℝ, d - b < z₀ ∧ z₀ < d ∧ kelvinPoly a b d z₀ = 0) ∧
    (∀ z₀ : ℝ, d - b < z₀ → z₀ < d → kelvinPoly a b d z₀ = 0 →
      kelvinCenter1 a z₀ = kelvinCenter2 b d z₀ ∧
      0 < kelvinRin a z₀ ∧
      0 < kelvinRout b d z₀ ∧
      0 < inversiveDist a b d ∧
      kelvinRin a z₀ / kelvinRout b d z₀ = Real.exp (-inversiveDist a b d)) := by
  have hd_pos : 0 < d := by linarith
  have hdb_gt_a : a < d - b := by linarith
  have hΔ_eq : (d ^ 2 + a ^ 2 - b ^ 2) ^ 2 - 4 * d ^ 2 * a ^ 2 =
      (d + a + b) * (d + a - b) * (d - a + b) * (d - a - b) := by ring
  let Δ : ℝ := (d ^ 2 + a ^ 2 - b ^ 2) ^ 2 - 4 * d ^ 2 * a ^ 2
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; rw [hΔ_eq]
    have h1 : 0 < d + a + b := by linarith
    have h2 : 0 < d + a - b := by linarith
    have h3 : 0 < d - a + b := by linarith
    have h4 : 0 < d - a - b := by linarith
    positivity
  have hsqΔ : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  constructor
  · refine ⟨(d ^ 2 + a ^ 2 - b ^ 2 + Real.sqrt Δ) / (2 * d), ⟨?_, ?_, ?_⟩, ?_⟩
    · -- d - b < z₀
      have h1 : 0 < (d - b) ^ 2 - a ^ 2 := by nlinarith
      have h2 : ((d - b) ^ 2 - a ^ 2) ^ 2 < Δ := by
        have hdiff : Δ - ((d - b) ^ 2 - a ^ 2) ^ 2 = 4 * d * b * ((d - b) ^ 2 - a ^ 2) := by
          dsimp [Δ]; ring
        have hpos_rhs : 0 < 4 * d * b * ((d - b) ^ 2 - a ^ 2) := by positivity
        linarith
      have h3 : (d - b) ^ 2 - a ^ 2 < Real.sqrt Δ := by
        rw [← Real.sqrt_sq (le_of_lt h1)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · -- z₀ < d
      have h1 : 0 < d ^ 2 - a ^ 2 + b ^ 2 := by nlinarith
      have h2 : Δ < (d ^ 2 - a ^ 2 + b ^ 2) ^ 2 := by
        have hdiff : (d ^ 2 - a ^ 2 + b ^ 2) ^ 2 - Δ = 4 * d ^ 2 * b ^ 2 := by
          dsimp [Δ]; ring
        have hpos_rhs : 0 < 4 * d ^ 2 * b ^ 2 := by positivity
        linarith
      have h3 : Real.sqrt Δ < d ^ 2 - a ^ 2 + b ^ 2 := by
        rw [← Real.sqrt_sq (le_of_lt h1)]
        exact Real.sqrt_lt_sqrt (le_of_lt hΔ_pos) h2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · -- kelvinPoly = 0
      dsimp [kelvinPoly]
      field_simp
      linear_combination (1 : ℝ) * hsqΔ
    · -- uniqueness
      rintro z ⟨hz_lo, hz_hi, hpoly⟩
      have hsq : (2 * d * z - (d ^ 2 + a ^ 2 - b ^ 2)) ^ 2 = Δ := by
        dsimp [kelvinPoly] at hpoly
        dsimp [Δ]
        linear_combination 4 * d * hpoly
      have hpos : 0 < 2 * d * z - (d ^ 2 + a ^ 2 - b ^ 2) := by nlinarith
      have hroot : 2 * d * z - (d ^ 2 + a ^ 2 - b ^ 2) = Real.sqrt Δ := by
        rw [← Real.sqrt_sq (le_of_lt hpos), hsq]
      field_simp
      linarith
  · intro z₀ hz_lo hz_hi hpoly
    have hz_gt_a : a < z₀ := by linarith
    have hz_pos : 0 < z₀ := by linarith
    have hdz_pos : 0 < d - z₀ := by linarith
    have hdz_lt_b : d - z₀ < b := by linarith
    have hden1 : 0 < z₀ ^ 2 - a ^ 2 := by nlinarith
    have hden2 : 0 < b ^ 2 - (d - z₀) ^ 2 := by nlinarith
    have hden2' : (d - z₀) ^ 2 - b ^ 2 ≠ 0 := by linarith
    have hcenter : kelvinCenter1 a z₀ = kelvinCenter2 b d z₀ := by
      dsimp [kelvinCenter1, kelvinCenter2]
      rw [div_eq_div_iff (ne_of_gt hden1) hden2']
      dsimp [kelvinPoly] at hpoly
      linear_combination hpoly
    have hRin : 0 < kelvinRin a z₀ := by dsimp [kelvinRin]; positivity
    have hRout : 0 < kelvinRout b d z₀ := by dsimp [kelvinRout]; positivity
    have harg_gt_one : 1 < inversiveArg a b d := by
      dsimp [inversiveArg]
      rw [one_lt_div (by positivity)]
      nlinarith
    have hh_pos : 0 < inversiveDist a b d :=
      Real.arcosh_pos harg_gt_one
    have hratio : kelvinRin a z₀ / kelvinRout b d z₀ = Real.exp (-inversiveDist a b d) := by
      have hcross : z₀ * (b ^ 2 - (d - z₀) ^ 2) = (d - z₀) * (z₀ ^ 2 - a ^ 2) := by
        dsimp [kelvinPoly] at hpoly
        linear_combination hpoly
      let r : ℝ := a * (d - z₀) / (b * z₀)
      have hr_eq : kelvinRin a z₀ / kelvinRout b d z₀ = r := by
        dsimp [kelvinRin, kelvinRout, r]
        rw [div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination a * b * hcross
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hr_lt_one : r < 1 := by
        dsimp [r]
        rw [div_lt_one (by positivity)]
        nlinarith
      have hcosh_neg_log : Real.cosh (-Real.log r) = inversiveArg a b d := by
        rw [Real.cosh_eq, neg_neg, Real.exp_log hr_pos, Real.exp_neg, Real.exp_log hr_pos]
        dsimp [r, inversiveArg]
        dsimp [kelvinPoly] at hpoly
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hz_pos, ne_of_gt hdz_pos]
        linear_combination d * hpoly
      have hneg_log_nonneg : 0 ≤ -Real.log r := by
        have : Real.log r < 0 := Real.log_neg hr_pos hr_lt_one
        linarith
      have hh_eq : inversiveDist a b d = -Real.log r := by
        dsimp [inversiveDist]
        rw [← hcosh_neg_log, Real.arcosh_cosh hneg_log_nonneg]
      rw [hr_eq, hh_eq, neg_neg, Real.exp_log hr_pos]
    exact ⟨hcenter, hRin, hRout, hh_pos, hratio⟩

/-! ### Theorem 2.2: Near-Field `4a/g` Tightening and Exact `h(1, 1, 5/2) = ln 4` -/

theorem thm_2_2_near_field_tightening_4a_over_g_proved :
    (∀ a g : ℝ, 0 < a → 0 < g →
      inversiveArg a a (2 * a + g) = 1 + 2 * g / a + g ^ 2 / (2 * a ^ 2)) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun g : ℝ => inversiveDist a a (2 * a + g) / Real.sqrt (g / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun g : ℝ =>
        (g / a) * ((inversiveDist a a (2 * a + g)) ^ 2 / (Real.log (1 + g / a)) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 4)) ∧
    (inversiveDist 1 1 (5 / 2) = Real.log 4) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      Tendsto (fun g : ℝ => g / (inversiveDist a b (a + b + g)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b / (2 * (a + b))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a g ha _
    dsimp [inversiveArg]
    field_simp
    ring
  · intro a ha
    have hgen := tendsto_inversiveDist_ratio_general ha ha
    have hlim : Real.sqrt (2 * (a + a) / (a * a)) * Real.sqrt a = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * (a + a) / (a * a) * a = 2 ^ 2 := by field_simp; ring
      rw [this, Real.sqrt_sq (by norm_num)]
    have hmul := hgen.mul_const (Real.sqrt a)
    rw [hlim] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun g hg => ?_)
    dsimp only
    have hg' : 0 < g := hg
    rw [show a + a + g = 2 * a + g by ring, Real.sqrt_div (le_of_lt hg')]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ha), ne_of_gt (Real.sqrt_pos.mpr hg')]
  · intro a ha
    have h1 : Tendsto (fun g : ℝ => inversiveDist a a (2 * a + g) / Real.sqrt (g / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hgen := tendsto_inversiveDist_ratio_general ha ha
      have hlim : Real.sqrt (2 * (a + a) / (a * a)) * Real.sqrt a = 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : 2 * (a + a) / (a * a) * a = 2 ^ 2 := by field_simp; ring
        rw [this, Real.sqrt_sq (by norm_num)]
      have hmul := hgen.mul_const (Real.sqrt a)
      rw [hlim] at hmul
      refine hmul.congr' (eventually_nhdsWithin_of_forall fun g hg => ?_)
      dsimp only
      have hg' : 0 < g := hg
      rw [show a + a + g = 2 * a + g by ring, Real.sqrt_div (le_of_lt hg')]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr ha), ne_of_gt (Real.sqrt_pos.mpr hg')]
    have hdiv_tend : Tendsto (fun g : ℝ => g / a) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun g : ℝ => g / a) := by fun_prop
        have h0 : Tendsto (fun g : ℝ => g / a) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) / a)) :=
          (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      · exact eventually_nhdsWithin_of_forall fun g hg => div_pos hg ha
    have h2 : Tendsto (fun g : ℝ => Real.log (1 + g / a) / (g / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      tendsto_log_one_add_div_self.comp hdiv_tend
    have hquot : Tendsto (fun g : ℝ =>
        (inversiveDist a a (2 * a + g) / Real.sqrt (g / a)) ^ 2 /
          (Real.log (1 + g / a) / (g / a)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 ^ 2 / 1 ^ 2)) :=
      (h1.pow 2).div (h2.pow 2) (by norm_num)
    norm_num at hquot
    refine hquot.congr' (eventually_nhdsWithin_of_forall fun g hg => ?_)
    have hg' : 0 < g := hg
    have hga : 0 < g / a := div_pos hg' ha
    have hsq : (Real.sqrt (g / a)) ^ 2 = g / a := Real.sq_sqrt (le_of_lt hga)
    have hlog_ne : Real.log (1 + g / a) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    rw [div_pow, div_pow, hsq]
    field_simp [ne_of_gt hga, hlog_ne]
  · -- inversiveDist 1 1 (5 / 2) = Real.log 4
    dsimp [inversiveDist, inversiveArg]
    have hcosh : Real.cosh (Real.log 4) = ((5 / 2 : ℝ) ^ 2 - 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) := by
      rw [Real.cosh_eq, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [← hcosh, Real.arcosh_cosh (Real.log_nonneg (by norm_num))]
  · intro a b ha hb
    have hgen := tendsto_inversiveDist_ratio_general ha hb
    have hsq := hgen.pow 2
    have hval : (Real.sqrt (2 * (a + b) / (a * b))) ^ 2 = 2 * (a + b) / (a * b) :=
      Real.sq_sqrt (by positivity)
    rw [hval] at hsq
    have hinv := hsq.inv₀ (by positivity)
    have hinv_eq : (2 * (a + b) / (a * b))⁻¹ = a * b / (2 * (a + b)) := by
      field_simp
    rw [hinv_eq] at hinv
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun g hg => ?_)
    have hg' : 0 < g := hg
    rw [div_pow, Real.sq_sqrt (le_of_lt hg'), inv_div]

/-! ### Theorem 2.3: Uniform `T_a` and `T_a⁻¹` Coefficient, Path, and Series Bounds -/

private lemma descFactorial_two_mul_ge (l q : ℕ) (hq : 2 * q ≤ l) :
    (2 * l) ^ q * Nat.descFactorial l q ≤ Nat.descFactorial (2 * l) (2 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : 2 * q ≤ l := by omega
    have hstep1 : Nat.descFactorial l (q + 1) = (l - q) * Nat.descFactorial l q := by
      rw [Nat.descFactorial_succ]
    have hstep2 : Nat.descFactorial (2 * l) (2 * (q + 1)) =
        (2 * l - (2 * q + 1)) * ((2 * l - 2 * q) * Nat.descFactorial (2 * l) (2 * q)) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ]
    rw [pow_succ, hstep1, hstep2]
    have htwo : 2 * l - 2 * q = 2 * (l - q) := by omega
    have hodd : 2 * l ≤ 2 * (2 * l - (2 * q + 1)) := by omega
    calc
      (2 * l) ^ q * (2 * l) * ((l - q) * l.descFactorial q)
          = (2 * l) * (l - q) * ((2 * l) ^ q * l.descFactorial q) := by ring
      _ ≤ (2 * (2 * l - (2 * q + 1))) * (l - q) * (2 * l).descFactorial (2 * q) := by
          gcongr
          exact ih hq'
      _ = (2 * l - (2 * q + 1)) * (2 * (l - q) * (2 * l).descFactorial (2 * q)) := by ring
      _ = (2 * l - (2 * q + 1)) * ((2 * l - 2 * q) * (2 * l).descFactorial (2 * q)) := by
          rw [htwo]

private lemma factorial_add_le_pow_mul (a b : ℕ) :
    (a + b).factorial ≤ (a + b) ^ a * b.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, Nat.factorial_succ, pow_succ]
    have h1 : (a + b) ^ a ≤ (a + b + 1) ^ a := Nat.pow_le_pow_left (by omega) a
    calc
      (a + b + 1) * (a + b).factorial
          ≤ (a + b + 1) * ((a + b) ^ a * b.factorial) := by gcongr
      _ ≤ (a + b + 1) * ((a + b + 1) ^ a * b.factorial) := by gcongr
      _ = (a + b + 1) ^ a * (a + b + 1) * b.factorial := by ring

private lemma descFactorial_eq_div_factorial {n r : ℕ} (h : r ≤ n) :
    (Nat.descFactorial n r : ℝ) = (n.factorial : ℝ) / ((n - r).factorial : ℝ) := by
  have hnat : Nat.descFactorial n r * (n - r).factorial = n.factorial := by
    rw [mul_comm]; exact Nat.factorial_mul_descFactorial h
  have hne : ((n - r).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hne]
  exact_mod_cast hnat

private lemma descFactorial_mono_left {n₁ n₂ r : ℕ} (h : n₁ ≤ n₂) :
    Nat.descFactorial n₁ r ≤ Nat.descFactorial n₂ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h r) ih

theorem thm_2_3_Ta_entry_and_norm_bounds_proved :
    (∀ l q : ℕ, 1 ≤ q → 2 * q ≤ l →
      (Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ) ≤
        ((2 * (l : ℝ)) ^ q)⁻¹) ∧
    (∀ (k a : ℝ) (l m q : ℕ), 0 < a → m ≤ l → 2 * q ≤ l - m →
      |TEntry k a l m q| ≤ ((k * a) ^ 2 / 4) ^ q / (q.factorial : ℝ)) ∧
    (∀ (qs ls : List ℕ), (∀ q ∈ qs, 1 ≤ q) → ∀ hlen : ls.length = qs.length,
      (∀ i : Fin qs.length, 2 * (qs.drop i.1).sum ≤ ls.get (Fin.cast hlen.symm i)) →
      4 ^ qs.sum * qs.sum.factorial ≤
        ∏ i : Fin qs.length, (2 * ls.get (Fin.cast hlen.symm i)) ^ qs.get i) ∧
    (∀ x : ℝ, HasSum (fun q : ℕ => (x / 4) ^ q / (q.factorial : ℝ)) (Real.exp (x / 4))) ∧
    (∀ x : ℝ, HasSum
      (fun Q : ℕ => if Q = 0 then (1 : ℝ) else (2 : ℝ) ^ (Q - 1) * (x / 4) ^ Q / (Q.factorial : ℝ))
      ((1 + Real.exp (x / 2)) / 2)) := by
  have hpart1 : ∀ l q : ℕ, 1 ≤ q → 2 * q ≤ l →
      (Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ) ≤
        ((2 * (l : ℝ)) ^ q)⁻¹ := by
    intro l q hq h2ql
    have hl : 0 < l := by omega
    have hnat : (2 * l) ^ q * Nat.descFactorial l q ≤ Nat.descFactorial (2 * l) (2 * q) :=
      descFactorial_two_mul_ge l q h2ql
    have hpos : (0 : ℝ) < (Nat.descFactorial (2 * l) (2 * q) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hreal : ((2 * l : ℕ) : ℝ) ^ q * (Nat.descFactorial l q : ℝ) ≤
        (Nat.descFactorial (2 * l) (2 * q) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, mul_comm] using hreal
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · -- Part 2: |TEntry k a l m q| ≤ ((ka)^2/4)^q / q!
    intro k a l m q ha hml h2q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · -- q = 0
      dsimp [TEntry, cLMQ, betaLM]
      have hne1 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (l.factorial : ℝ) ≠ 0 := by positivity
      have hne3 : ((l - m).factorial : ℝ) ≠ 0 := by positivity
      have hne4 : a ^ l ≠ 0 := pow_ne_zero l (ne_of_gt ha)
      have hne5 : Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) ≠ 0 := by
        apply ne_of_gt; apply Real.sqrt_pos.mpr; positivity
      have hT : (((2 * l).factorial * l.factorial * (l - m).factorial : ℕ) : ℝ) /
          (((2 * l).factorial * 1 * l.factorial * (l - m).factorial : ℕ) : ℝ) * 1 *
          (a ^ l / Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) /
            (a ^ l / Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ))) = 1 := by
        push_cast
        field_simp [hne1, hne2, hne3, hne4, hne5]
      simpa using (show |(((2 * l - 2 * 0).factorial * l.factorial * (l - m).factorial : ℕ) : ℝ) /
          (((2 * l).factorial * (0 : ℕ).factorial * (l - 0).factorial * (l - m - 2 * 0).factorial : ℕ) : ℝ) *
          k ^ (2 * 0) * (a ^ l / Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) /
            (a ^ (l - 2 * 0) / Real.sqrt (((2 * (l - 2 * 0) + 1) * (l - 2 * 0 - m).factorial * (l - 2 * 0 + m).factorial : ℕ) : ℝ)))| ≤ 1 by
        simp only [mul_zero, Nat.sub_zero, Nat.factorial_zero, pow_zero]
        rw [hT, abs_one])
    · -- q ≥ 1
      have h2ql : 2 * q ≤ l := by omega
      have hl2 : 2 ≤ l := by omega
      have hsub1 : l - 2 * q - m = l - m - 2 * q := by omega
      have hsub2 : l - 2 * q + m = l + m - 2 * q := by omega
      have hpow_a : a ^ l / a ^ (l - 2 * q) = a ^ (2 * q) := by
        rw [div_eq_iff (pow_ne_zero _ (ne_of_gt ha)), ← pow_add, show 2 * q + (l - 2 * q) = l by omega]
      have hk_sq : k ^ (2 * q) * a ^ (2 * q) = ((k * a) ^ 2) ^ q := by
        rw [← mul_pow, pow_mul]
      have hT_nonneg : 0 ≤ TEntry k a l m q := by
        dsimp [TEntry, cLMQ, betaLM]
        have hk2 : 0 ≤ k ^ (2 * q) := by
          rw [pow_mul]; positivity
        positivity
      rw [abs_of_nonneg hT_nonneg]
      -- Rewrite TEntry cleanly
      have hT_eq : TEntry k a l m q =
          (((k * a) ^ 2) ^ q / (q.factorial : ℝ)) *
          ((Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ)) *
          Real.sqrt (((2 * (l - 2 * q) + 1 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ)) *
          Real.sqrt ((Nat.descFactorial (l - m) (2 * q) : ℝ) / (Nat.descFactorial (l + m) (2 * q) : ℝ)) := by
        dsimp [TEntry, cLMQ, betaLM]
        rw [descFactorial_eq_div_factorial (show q ≤ l by omega),
          descFactorial_eq_div_factorial (show 2 * q ≤ 2 * l by omega),
          descFactorial_eq_div_factorial h2q,
          descFactorial_eq_div_factorial (show 2 * q ≤ l + m by omega),
          hsub1, hsub2, ← hk_sq, ← hpow_a]
        have hpos_a : a ^ (l - 2 * q) ≠ 0 := pow_ne_zero _ (ne_of_gt ha)
        have hsq_split : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
            Real.sqrt (((x * y * z : ℕ) : ℝ)) =
              Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ) * Real.sqrt (z : ℝ) := by
          intro x y z _ _ _
          push_cast
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [hsq_split (2 * l + 1) (l - m).factorial (l + m).factorial (by omega) (Nat.factorial_pos _) (Nat.factorial_pos _),
          hsq_split (2 * (l - 2 * q) + 1) (l - m - 2 * q).factorial (l + m - 2 * q).factorial (by omega) (Nat.factorial_pos _) (Nat.factorial_pos _),
          Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
        have hs1 : Real.sqrt (((l - m).factorial : ℝ)) ^ 2 = ((l - m).factorial : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (((l - m - 2 * q).factorial : ℝ)) ^ 2 = ((l - m - 2 * q).factorial : ℝ) :=
          Real.sq_sqrt (by positivity)
        push_cast
        have hne_all :
            ((2 * l).factorial : ℝ) ≠ 0 ∧ (q.factorial : ℝ) ≠ 0 ∧ ((l - q).factorial : ℝ) ≠ 0 ∧
            ((l - m - 2 * q).factorial : ℝ) ≠ 0 ∧ ((l + m - 2 * q).factorial : ℝ) ≠ 0 ∧
            Real.sqrt ((2 * l + 1 : ℕ) : ℝ) ≠ 0 ∧
            Real.sqrt (((l - m).factorial : ℝ)) ≠ 0 ∧
            Real.sqrt (((l + m).factorial : ℝ)) ≠ 0 ∧
            Real.sqrt (((l - m - 2 * q).factorial : ℝ)) ≠ 0 ∧
            Real.sqrt (((l + m - 2 * q).factorial : ℝ)) ≠ 0 ∧
            Real.sqrt ((2 * (l - 2 * q) + 1 : ℕ) : ℝ) ≠ 0 := by
          refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
            ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
            ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
            ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
            ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
            ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
            ne_of_gt (Real.sqrt_pos.mpr (by positivity))⟩
        rcases hne_all with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        field_simp [hpos_a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
        have hs1' : Real.sqrt (((l - m).factorial : ℝ)) * Real.sqrt (((l - m).factorial : ℝ)) =
            ((l - m).factorial : ℝ) := Real.mul_self_sqrt (by positivity)
        have hs2' : Real.sqrt (((l - m - 2 * q).factorial : ℝ)) * Real.sqrt (((l - m - 2 * q).factorial : ℝ)) =
            ((l - m - 2 * q).factorial : ℝ) := Real.mul_self_sqrt (by positivity)
        linear_combination (k ^ (2 * q) * ((l - m).factorial : ℝ)) * hs2' -
          (k ^ (2 * q) * ((l - m - 2 * q).factorial : ℝ)) * hs1'
      rw [hT_eq]
      have hsq1 : Real.sqrt (((2 * (l - 2 * q) + 1 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one (by positivity)]
        exact_mod_cast (show 2 * (l - 2 * q) + 1 ≤ 2 * l + 1 by omega)
      have hsq2 : Real.sqrt ((Nat.descFactorial (l - m) (2 * q) : ℝ) /
          (Nat.descFactorial (l + m) (2 * q) : ℝ)) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one (by exact_mod_cast Nat.descFactorial_pos.mpr (by omega))]
        exact_mod_cast descFactorial_mono_left (show l - m ≤ l + m by omega)
      have hff : (Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ) ≤ (4 : ℝ)⁻¹ ^ q := by
        calc
          (Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ)
              ≤ ((2 * (l : ℝ)) ^ q)⁻¹ := hpart1 l q hq h2ql
          _ = ((2 * (l : ℝ))⁻¹) ^ q := by rw [inv_pow]
          _ ≤ (4⁻¹ : ℝ) ^ q := by
              gcongr
              have hl' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
              linarith
      calc
        (((k * a) ^ 2) ^ q / (q.factorial : ℝ)) *
            ((Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ)) *
            Real.sqrt (((2 * (l - 2 * q) + 1 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ)) *
            Real.sqrt ((Nat.descFactorial (l - m) (2 * q) : ℝ) / (Nat.descFactorial (l + m) (2 * q) : ℝ))
            ≤ (((k * a) ^ 2) ^ q / (q.factorial : ℝ)) * ((4 : ℝ)⁻¹ ^ q) * 1 * 1 := by
              gcongr
        _ = ((k * a) ^ 2 / 4) ^ q / (q.factorial : ℝ) := by
              rw [mul_one, mul_one, div_pow, inv_pow]
              ring
  · -- Part 3: Composition path bound 4^Q * Q! ≤ ∏ (2 * l_i)^{q_i}
    intro qs
    induction qs with
    | nil =>
      intro ls _ hlen _
      simp
    | cons q qs' ih =>
      intro ls hpos hlen hdom
      cases ls with
      | nil => simp at hlen
      | cons l ls' =>
        have hlen' : ls'.length = qs'.length := by simpa using hlen
        have hpos' : ∀ q' ∈ qs', 1 ≤ q' := fun q' hq' => hpos q' (List.mem_cons_of_mem q hq')
        have hdom0 : 2 * (q + qs'.sum) ≤ l := by
          have := hdom ⟨0, by simp⟩
          simpa using this
        have hdom' : ∀ i : Fin qs'.length,
            2 * (qs'.drop i.1).sum ≤ ls'.get (Fin.cast hlen'.symm i) := by
          intro i
          have := hdom ⟨i.1 + 1, by simp [i.2]⟩
          simpa using this
        have h_ih := ih ls' hpos' hlen' hdom'
        have hprod_split :
            ∏ i : Fin (q :: qs').length,
                (2 * (l :: ls').get (Fin.cast hlen.symm i)) ^ (q :: qs').get i =
              (2 * l) ^ q *
                ∏ i : Fin qs'.length,
                  (2 * ls'.get (Fin.cast hlen'.symm i)) ^ qs'.get i := by
          exact Fin.prod_univ_succ (fun i : Fin (qs'.length + 1) =>
            (2 * (l :: ls').get (Fin.cast hlen.symm i)) ^ (q :: qs').get i)
        rw [List.sum_cons, hprod_split, pow_add]
        have hfac : (q + qs'.sum).factorial ≤ (q + qs'.sum) ^ q * qs'.sum.factorial :=
          factorial_add_le_pow_mul q qs'.sum
        have hl_pow : 4 ^ q * (q + qs'.sum) ^ q ≤ (2 * l) ^ q := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (by omega) q
        calc
          4 ^ q * 4 ^ qs'.sum * (q + qs'.sum).factorial
              ≤ 4 ^ q * 4 ^ qs'.sum * ((q + qs'.sum) ^ q * qs'.sum.factorial) := by gcongr
          _ = (4 ^ q * (q + qs'.sum) ^ q) * (4 ^ qs'.sum * qs'.sum.factorial) := by ring
          _ ≤ (2 * l) ^ q *
                ∏ i : Fin qs'.length, (2 * ls'.get (Fin.cast hlen'.symm i)) ^ qs'.get i :=
              Nat.mul_le_mul hl_pow h_ih
  · -- Part 4: ∑ (x/4)^q / q! = exp(x/4)
    intro x
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x / 4)
  · -- Part 5: 1 + ∑_{Q ≥ 1} 2^{Q-1} (x/4)^Q / Q! = (1 + exp(x/2)) / 2
    intro x
    have hexp : HasSum (fun Q : ℕ => (x / 2) ^ Q / (Q.factorial : ℝ)) (Real.exp (x / 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x / 2)
    have hhalf : HasSum (fun Q : ℕ => (1 / 2 : ℝ) * ((x / 2) ^ Q / (Q.factorial : ℝ)))
        ((1 / 2 : ℝ) * Real.exp (x / 2)) := hexp.mul_left (1 / 2)
    have hdelta : HasSum (fun Q : ℕ => if Q = 0 then (1 / 2 : ℝ) else 0) (1 / 2 : ℝ) :=
      hasSum_ite_eq 0 (1 / 2 : ℝ)
    have hsum := hdelta.add hhalf
    have hval : (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (x / 2) = (1 + Real.exp (x / 2)) / 2 := by ring
    rw [hval] at hsum
    refine hsum.congr_fun fun Q => ?_
    cases Q with
    | zero => norm_num
    | succ Q =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_add]
      rw [show x / 2 = 2 * (x / 4) by ring, mul_pow, pow_succ']
      ring

/-! ### Theorem 2.4: `U_a` / `U_a⁻¹` Triangular Inverse, Shift Series, `H_0`, and Strip Bounds -/

/-- Core Pascal reduction: for `b ≥ 1` and `r ≥ 1`,
`g(a + 1, b + 1, r) = g(a, b, r)` where `g(a, b, r) = ∑_{j ≤ r} (-1)^j C(a, r-j) C(b+j-1, j)`. -/
private def gBinom (a b r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ j * (Nat.choose a (r - j) : ℤ) * (Nat.choose (b + j - 1) j : ℤ)

private lemma gBinom_succ_left (a b r : ℕ) :
    gBinom (a + 1) b (r + 1) = gBinom a b (r + 1) + gBinom a b r := by
  dsimp [gBinom]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := r + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit : ∑ j ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ j * (Nat.choose (a + 1) (r + 1 - j) : ℤ) * (Nat.choose (b + j - 1) j : ℤ) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℤ) ^ j * (Nat.choose a (r + 1 - j) : ℤ) * (Nat.choose (b + j - 1) j : ℤ) +
         (-1 : ℤ) ^ j * (Nat.choose a (r - j) : ℤ) * (Nat.choose (b + j - 1) j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : r + 1 - j = (r - j) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit, Finset.sum_add_distrib]
  ring

private lemma gBinom_succ_right (a b r : ℕ) (hb : 1 ≤ b) :
    gBinom a (b + 1) (r + 1) + gBinom a (b + 1) r = gBinom a b (r + 1) := by
  dsimp [gBinom]
  rw [Finset.sum_range_succ' (f := fun j => (-1 : ℤ) ^ j * (Nat.choose a (r + 1 - j) : ℤ) *
      (Nat.choose (b + 1 + j - 1) j : ℤ)),
    Finset.sum_range_succ' (f := fun j => (-1 : ℤ) ^ j * (Nat.choose a (r + 1 - j) : ℤ) *
      (Nat.choose (b + j - 1) j : ℤ))]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [show (∑ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (k + 1) * (Nat.choose a (r + 1 - (k + 1)) : ℤ) *
          (Nat.choose (b + 1 + (k + 1) - 1) (k + 1) : ℤ)) +
        (Nat.choose a (r + 1) : ℤ) +
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (Nat.choose a (r - j) : ℤ) * (Nat.choose (b + 1 + j - 1) j : ℤ) =
      (∑ k ∈ Finset.range (r + 1),
        ((-1 : ℤ) ^ (k + 1) * (Nat.choose a (r + 1 - (k + 1)) : ℤ) *
          (Nat.choose (b + 1 + (k + 1) - 1) (k + 1) : ℤ) +
         (-1 : ℤ) ^ k * (Nat.choose a (r - k) : ℤ) * (Nat.choose (b + 1 + k - 1) k : ℤ))) +
        (Nat.choose a (r + 1) : ℤ) by rw [Finset.sum_add_distrib]; ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : b + 1 + (j + 1) - 1 = (b + j) + 1 := by omega
  have h2 : b + (j + 1) - 1 = b + j := by omega
  have h3 : b + 1 + j - 1 = b + j := by omega
  have h4 : r + 1 - (j + 1) = r - j := by omega
  rw [h1, h2, h3, h4, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private lemma gBinom_diag (m r : ℕ) :
    gBinom m m r = if r = 0 then 1 else 0 := by
  cases r with
  | zero =>
    simp [gBinom]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    induction m with
    | zero =>
      dsimp [gBinom]
      rw [Finset.sum_range_succ]
      have h0 : ∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ j * (Nat.choose 0 (r + 1 - j) : ℤ) * (Nat.choose (0 + j - 1) j : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hpos : 0 < r + 1 - j := by
          have := Finset.mem_range.mp hj; omega
        rw [Nat.choose_eq_zero_of_lt hpos]; simp
      rw [h0, zero_add, Nat.sub_self, Nat.choose_zero_right, zero_add, Nat.add_sub_cancel,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
      simp
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · -- m = 0, so gBinom 1 1 (r + 1)
        dsimp [gBinom]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h0 : ∑ j ∈ Finset.range r,
            (-1 : ℤ) ^ j * (Nat.choose 1 (r + 1 - j) : ℤ) * (Nat.choose (1 + j - 1) j : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hgt : 1 < r + 1 - j := by
            have := Finset.mem_range.mp hj; omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
        rw [h0, zero_add]
        simp only [Nat.sub_self, show r + 1 - r = 1 by omega, show 1 + r - 1 = r by omega,
          show 1 + (r + 1) - 1 = r + 1 by omega, Nat.choose_self, Nat.choose_zero_right,
          Nat.cast_one, mul_one, pow_succ]
        ring
      · rw [gBinom_succ_left, gBinom_succ_right m m r hm]
        exact ih

private lemma factorial_sq_le_mul_sub_add (l m : ℕ) (hml : m ≤ l) :
    l.factorial * l.factorial ≤ (l - m).factorial * (l + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hml' : m ≤ l := by omega
    have hstep1 : (l - m).factorial = (l - m) * (l - (m + 1)).factorial := by
      have : l - m = (l - (m + 1)) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hstep2 : (l + (m + 1)).factorial = (l + m + 1) * (l + m).factorial := by
      rw [show l + (m + 1) = (l + m) + 1 by omega, Nat.factorial_succ]
    have hle : l - m ≤ l + m + 1 := by omega
    have h1 := ih hml'
    calc
      l.factorial * l.factorial
          ≤ (l - m).factorial * (l + m).factorial := h1
      _ = (l - m) * ((l - (m + 1)).factorial * (l + m).factorial) := by rw [hstep1]; ring
      _ ≤ (l + m + 1) * ((l - (m + 1)).factorial * (l + m).factorial) := by gcongr
      _ = (l - (m + 1)).factorial * (l + (m + 1)).factorial := by rw [hstep2]; ring

private lemma descFactorial_pow_ge_factorial_pow (s r : ℕ) (hrs : r ≤ s) :
    (s.factorial) ^ r ≤ (Nat.descFactorial s r) ^ s := by
  have hsplit : s.factorial = (s - r).factorial * Nat.descFactorial s r :=
    (Nat.factorial_mul_descFactorial hrs).symm
  rw [hsplit, mul_pow]
  have h1 : (s - r) ^ r ≤ Nat.descFactorial s r := by
    have : ∀ k ≤ r, (s - r) ^ k ≤ Nat.descFactorial s k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.descFactorial_succ]
        have : s - r ≤ s - k := by omega
        exact (Nat.mul_le_mul (ih (by omega)) this).trans_eq (mul_comm _ _)
    exact this r le_rfl
  have h2 : (s - r).factorial ≤ (s - r) ^ (s - r) := Nat.factorial_le_pow (s - r)
  have hmid : ((s - r).factorial) ^ r ≤ (Nat.descFactorial s r) ^ (s - r) := by
    calc
      ((s - r).factorial) ^ r ≤ ((s - r) ^ (s - r)) ^ r := Nat.pow_le_pow_left h2 r
      _ = ((s - r) ^ r) ^ (s - r) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (Nat.descFactorial s r) ^ (s - r) := Nat.pow_le_pow_left h1 (s - r)
  have h3 : ((s - r).factorial) ^ r * (Nat.descFactorial s r) ^ r ≤
      (Nat.descFactorial s r) ^ (s - r) * (Nat.descFactorial s r) ^ r :=
    Nat.mul_le_mul_right _ hmid
  rwa [← pow_add, Nat.sub_add_cancel hrs] at h3

private lemma factorial_gt_div_e_pow (s : ℕ) :
    ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
  have h1 : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
    Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  have hexp : (Real.exp 1) ^ s = Real.exp (s : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp]
  linarith

private lemma descFactorial_ge_div_e_pow {s r : ℕ} (hs : 1 ≤ s) (hrs : r ≤ s) :
    ((s : ℝ) / Real.exp 1) ^ r ≤ (Nat.descFactorial s r : ℝ) := by
  have hnat : (s.factorial : ℝ) ^ r ≤ (Nat.descFactorial s r : ℝ) ^ s := by
    exact_mod_cast descFactorial_pow_ge_factorial_pow s r hrs
  have hfac : (((s : ℝ) / Real.exp 1) ^ s) ^ r ≤ (s.factorial : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) (factorial_gt_div_e_pow s) r
  have hcomb : (((s : ℝ) / Real.exp 1) ^ r) ^ s ≤ (Nat.descFactorial s r : ℝ) ^ s := by
    calc
      (((s : ℝ) / Real.exp 1) ^ r) ^ s = (((s : ℝ) / Real.exp 1) ^ s) ^ r := by
        rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (Nat.descFactorial s r : ℝ) ^ s := le_trans hfac hnat
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hcomb

theorem thm_2_4_Ua_inverse_and_strip_bounds_proved :
    (∀ m r : ℕ,
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (Nat.choose m (r - j) : ℤ) * (Nat.choose (m + j - 1) j : ℤ) =
        if r = 0 then 1 else 0) ∧
    (∀ (a : ℝ) (l m j : ℕ), 0 < a → 1 ≤ m → m + 2 * j ≤ l →
      betaLM a l m / betaLM a (l - 2 * j) m ≤
        a ^ (2 * j) / (((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))) ∧
    (∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
      max (Nat.choose m j : ℝ) (Nat.choose (m + j - 1) j : ℝ) ≤
        ((m + j : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) ∧
    (∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
      ((m + j : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ ((1 + j : ℕ) : ℝ) / 3) ∧
    (∀ x : ℝ, 0 ≤ x →
      (∀ j : ℕ, uBoundTerm x (j + 1) ≤ (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) * uBoundTerm x j) ∧
      Summable (uBoundTerm x)) ∧
    (∀ (a b d : ℝ) (l n m : ℕ), 0 < a → 0 < b → 0 < d → m ≤ l → m ≤ n →
      H0Entry a b d l n m ≤ (1 / d) * ((a + b) / d) ^ (l + n)) ∧
    (∀ (k d : ℝ) (s m j : ℕ), 0 ≤ k → 0 < d → 1 ≤ s → 2 * m ≤ s → 2 * j ≤ s →
      (Nat.choose m j : ℝ) * (k * d) ^ (2 * j) / (Nat.descFactorial s (2 * j) : ℝ) ≤
        (Real.exp 2 * (k * d) ^ 2 / (2 * (s : ℝ))) ^ j / (j.factorial : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: exact triangular inverse binomial identity
    intro m r
    exact gBinom_diag m r
  · -- Part 2: betaLM ratio bound
    intro a l m j ha hm hlmj
    dsimp [betaLM]
    have hpow : a ^ l / a ^ (l - 2 * j) = a ^ (2 * j) := by
      rw [div_eq_iff (pow_ne_zero _ (ne_of_gt ha)), ← pow_add, show 2 * j + (l - 2 * j) = l by omega]
    have hden_le :
        ((2 * m + 1 : ℕ) ^ (2 * j) * (2 * j).factorial : ℕ) *
          ((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial) ≤
        (2 * l + 1) * (l - m).factorial * (l + m).factorial := by
      have h1 : 2 * (l - 2 * j) + 1 ≤ 2 * l + 1 := by omega
      have h2 : (2 * j).factorial * (l - 2 * j - m).factorial ≤ (l - m).factorial := by
        have hsub : l - 2 * j - m = (l - m) - 2 * j := by omega
        rw [hsub]
        have hdesc : (2 * j).factorial ≤ Nat.descFactorial (l - m) (2 * j) := by
          rw [← Nat.descFactorial_self (2 * j)]
          exact descFactorial_mono_left (show 2 * j ≤ l - m by omega)
        calc
          (2 * j).factorial * (l - m - 2 * j).factorial
              ≤ Nat.descFactorial (l - m) (2 * j) * (l - m - 2 * j).factorial := by gcongr
          _ = (l - m - 2 * j).factorial * Nat.descFactorial (l - m) (2 * j) := mul_comm _ _
          _ = (l - m).factorial := Nat.factorial_mul_descFactorial (by omega)
      have h3 : (2 * m + 1) ^ (2 * j) * (l - 2 * j + m).factorial ≤ (l + m).factorial := by
        have hsub : l - 2 * j + m = (l + m) - 2 * j := by omega
        rw [hsub]
        have hdesc : (2 * m + 1) ^ (2 * j) ≤ Nat.descFactorial (l + m) (2 * j) := by
          have : ∀ k ≤ 2 * j, (2 * m + 1) ^ k ≤ Nat.descFactorial (l + m) k := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, Nat.descFactorial_succ]
              have : 2 * m + 1 ≤ l + m - k := by omega
              exact (Nat.mul_le_mul (ih (by omega)) this).trans_eq (mul_comm _ _)
          exact this (2 * j) le_rfl
        calc
          (2 * m + 1) ^ (2 * j) * (l + m - 2 * j).factorial
              ≤ Nat.descFactorial (l + m) (2 * j) * (l + m - 2 * j).factorial := by gcongr
          _ = (l + m - 2 * j).factorial * Nat.descFactorial (l + m) (2 * j) := mul_comm _ _
          _ = (l + m).factorial := Nat.factorial_mul_descFactorial (by omega)
      calc
        ((2 * m + 1) ^ (2 * j) * (2 * j).factorial) *
            ((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial)
            = (2 * (l - 2 * j) + 1) * ((2 * j).factorial * (l - 2 * j - m).factorial) *
                ((2 * m + 1) ^ (2 * j) * (l - 2 * j + m).factorial) := by ring
        _ ≤ (2 * l + 1) * (l - m).factorial * (l + m).factorial := by gcongr
    have hsqrt_le :
        (((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ)) *
          Real.sqrt (((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial : ℕ) : ℝ) ≤
        Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) := by
      have hpow_sq : (((2 * m + 1 : ℕ) : ℝ) ^ j) =
          Real.sqrt ((((2 * m + 1 : ℕ) ^ (2 * j) : ℕ) : ℝ)) := by
        push_cast
        rw [show 2 * j = j * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
      rw [hpow_sq, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hden_le
    have hpos1 : 0 < Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hpos3 : 0 < ((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ) := by
      positivity
    rw [div_div_div_eq,
      show a ^ l * Real.sqrt (((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial : ℕ) : ℝ) /
        (Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) * a ^ (l - 2 * j)) =
        (a ^ l / a ^ (l - 2 * j)) * (Real.sqrt (((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial : ℕ) : ℝ) /
          Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ)) by ring, hpow]
    rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos3]
    calc
      a ^ (2 * j) * Real.sqrt (((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial : ℕ) : ℝ) *
          (((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))
          = a ^ (2 * j) * ((((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ)) *
              Real.sqrt (((2 * (l - 2 * j) + 1) * (l - 2 * j - m).factorial * (l - 2 * j + m).factorial : ℕ) : ℝ)) := by ring
      _ ≤ a ^ (2 * j) * Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) := by
          gcongr
  · -- Part 3: max (C(m, j), C(m+j-1, j)) ≤ (m+j)^j / j!
    intro m j _ _
    have hle : ∀ n : ℕ, n ≤ m + j → (Nat.choose n j : ℝ) ≤ ((m + j : ℕ) : ℝ) ^ j / (j.factorial : ℝ) := by
      intro n hn
      rw [le_div_iff₀ (by positivity)]
      have hnat : Nat.choose n j * j.factorial ≤ (m + j) ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow n j).trans (Nat.pow_le_pow_left hn j)
      exact_mod_cast hnat
    exact max_le (hle m (by omega)) (hle (m + j - 1) (by omega))
  · -- Part 4: (m + j) / (2m + 1) ≤ (1 + j) / 3
    intro m j hm hj
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast
    nlinarith
  · -- Part 5: uBoundTerm ratio and Summable
    intro x hx
    have hratio : ∀ j : ℕ,
        uBoundTerm x (j + 1) ≤ (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) * uBoundTerm x j := by
      intro j
      dsimp [uBoundTerm]
      have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hfac1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hfac2 : ((2 * (j + 1)).factorial : ℝ) =
          ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
        have : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ, mul_assoc]
        exact_mod_cast this
      have hsqrt_ge : ((j + 1 : ℕ) : ℝ) ≤
          Real.sqrt (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) := by
        rw [← Real.sqrt_sq (le_of_lt hpos_j1)]
        apply Real.sqrt_le_sqrt
        push_cast; nlinarith
      have hpow_e : (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) ≤ Real.exp 1 := by
        have hstep : 1 + 1 / ((j + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((j + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / ((j + 1 : ℕ) : ℝ))]
        calc
          (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1)
              ≤ (Real.exp (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) :=
                pow_le_pow_left₀ (by positivity) hstep (j + 1)
          _ = Real.exp (((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
                congr 1; field_simp
      have hpow_main :
          (((1 + (j + 1) : ℕ) : ℝ)) ^ (j + 1) ≤
            Real.exp 1 * ((j + 1 : ℕ) : ℝ) * (((1 + j : ℕ) : ℝ)) ^ j := by
        have h1 : (((1 + (j + 1) : ℕ) : ℝ)) / (((1 + j : ℕ) : ℝ)) =
            1 + 1 / ((j + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have h2 : (((1 + (j + 1) : ℕ) : ℝ)) ^ (j + 1) =
            (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) * (((1 + j : ℕ) : ℝ)) ^ (j + 1) := by
          rw [← mul_pow, ← h1, div_mul_cancel₀ _ (by positivity)]
        rw [h2, pow_succ]
        have h1j : ((1 + j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1j] at *
        calc
          (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) ^ j * ((j + 1 : ℕ) : ℝ))
              ≤ Real.exp 1 * (((j + 1 : ℕ) : ℝ) ^ j * ((j + 1 : ℕ) : ℝ)) := by gcongr
          _ = Real.exp 1 * ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ j := by ring
      rw [hfac1, hfac2, Real.sqrt_mul (by positivity)]
      have hpos_d1 : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      have hpos_d2 : (0 : ℝ) < Real.sqrt (((2 * j).factorial : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hpos_d3 : (0 : ℝ) < Real.sqrt (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hnum : (x * ((1 + (j + 1) : ℕ) : ℝ) / 3) ^ (j + 1) ≤
          (Real.exp 1 * x / 3) * ((j + 1 : ℕ) : ℝ) * (x * ((1 + j : ℕ) : ℝ) / 3) ^ j := by
        rw [div_pow, div_pow, mul_pow, mul_pow, pow_succ x, pow_succ (3 : ℝ)]
        have hrhs : (Real.exp 1 * x / 3) * ((j + 1 : ℕ) : ℝ) *
            (x ^ j * ((1 + j : ℕ) : ℝ) ^ j / 3 ^ j) =
            (x ^ j * x) * (Real.exp 1 * ((j + 1 : ℕ) : ℝ) * ((1 + j : ℕ) : ℝ) ^ j) /
              (3 ^ j * 3) := by ring
        rw [hrhs]
        gcongr
      calc
        (x * ((1 + (j + 1) : ℕ) : ℝ) / 3) ^ (j + 1) /
            (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) *
              (Real.sqrt (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
                Real.sqrt (((2 * j).factorial : ℕ) : ℝ)))
            ≤ ((Real.exp 1 * x / 3) * ((j + 1 : ℕ) : ℝ) * (x * ((1 + j : ℕ) : ℝ) / 3) ^ j) /
                (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) *
                  (((j + 1 : ℕ) : ℝ) * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))) := by
              gcongr
        _ = (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) *
              ((x * ((1 + j : ℕ) : ℝ) / 3) ^ j /
                ((j.factorial : ℝ) * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))) := by
              field_simp [ne_of_gt hpos_j1, ne_of_gt hpos_d1, ne_of_gt hpos_d2]
    refine ⟨hratio, ?_⟩
    -- Compare uBoundTerm x j with C * (1/2)^j for j ≥ N (or exponential series directly!)
    have hbound : ∀ j : ℕ, uBoundTerm x j ≤ (Real.exp 1 * x / 3) ^ j / (j.factorial : ℝ) := by
      intro j
      induction j with
      | zero => simp [uBoundTerm]
      | succ j ih =>
        calc
          uBoundTerm x (j + 1)
              ≤ (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) * uBoundTerm x j := hratio j
          _ ≤ (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) *
                ((Real.exp 1 * x / 3) ^ j / (j.factorial : ℝ)) := by gcongr
          _ = (Real.exp 1 * x / 3) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by
                rw [Nat.factorial_succ, pow_succ]
                push_cast
                field_simp
    have hsum_exp : Summable (fun j : ℕ => (Real.exp 1 * x / 3) ^ j / (j.factorial : ℝ)) := by
      have h : HasSum (fun j : ℕ => (Real.exp 1 * x / 3) ^ j / (j.factorial : ℝ))
          (Real.exp (Real.exp 1 * x / 3)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * x / 3)
      exact h.summable
    exact Summable.of_nonneg_of_le (fun j => by dsimp [uBoundTerm]; positivity) hbound hsum_exp
  · -- Part 6: H0Entry envelope ≤ (1/d) * ((a+b)/d)^(l+n)
    intro a b d l n m ha hb hd hml hmn
    dsimp [H0Entry, betaLM]
    have hfac_l : (l.factorial : ℝ) ≤
        Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (l.factorial : ℝ) by positivity)]
      apply Real.sqrt_le_sqrt
      have h1 : l.factorial * l.factorial ≤ (l - m).factorial * (l + m).factorial :=
        factorial_sq_le_mul_sub_add l m hml
      have h2 : l.factorial ^ 2 ≤ (2 * l + 1) * (l - m).factorial * (l + m).factorial := by
        rw [sq]
        calc
          l.factorial * l.factorial ≤ 1 * ((l - m).factorial * (l + m).factorial) := by simpa using h1
          _ ≤ (2 * l + 1) * ((l - m).factorial * (l + m).factorial) := by gcongr; omega
          _ = (2 * l + 1) * (l - m).factorial * (l + m).factorial := by ring
      exact_mod_cast h2
    have hfac_n : (n.factorial : ℝ) ≤
        Real.sqrt (((2 * n + 1) * (n - m).factorial * (n + m).factorial : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (n.factorial : ℝ) by positivity)]
      apply Real.sqrt_le_sqrt
      have h1 : n.factorial * n.factorial ≤ (n - m).factorial * (n + m).factorial :=
        factorial_sq_le_mul_sub_add n m hmn
      have h2 : n.factorial ^ 2 ≤ (2 * n + 1) * (n - m).factorial * (n + m).factorial := by
        rw [sq]
        calc
          n.factorial * n.factorial ≤ 1 * ((n - m).factorial * (n + m).factorial) := by simpa using h1
          _ ≤ (2 * n + 1) * ((n - m).factorial * (n + m).factorial) := by gcongr; omega
          _ = (2 * n + 1) * (n - m).factorial * (n + m).factorial := by ring
      exact_mod_cast h2
    have hbinom_term : (Nat.choose (l + n) l : ℝ) * a ^ l * b ^ n ≤ (a + b) ^ (l + n) := by
      rw [add_pow]
      have hmem : l ∈ Finset.range (l + n + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun i => a ^ i * b ^ (l + n - i) * (Nat.choose (l + n) i : ℝ))
        (fun i _ => by positivity) hmem
      have hsub : l + n - l = n := by omega
      rw [hsub] at hsingle
      linarith
    have hchoose_eq : (((l + n).factorial : ℕ) : ℝ) / ((l.factorial : ℝ) * (n.factorial : ℝ)) =
        (Nat.choose (l + n) l : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show l ≤ l + n by omega)
      rw [show l + n - l = n by omega, mul_assoc] at hnat
      rw [div_eq_iff (by positivity)]
      exact_mod_cast hnat.symm
    calc
      a ^ l / Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ) *
          (b ^ n / Real.sqrt (((2 * n + 1) * (n - m).factorial * (n + m).factorial : ℕ) : ℝ)) *
          ((l + n).factorial : ℝ) / d ^ (l + n + 1)
          ≤ a ^ l / (l.factorial : ℝ) * (b ^ n / (n.factorial : ℝ)) *
              ((l + n).factorial : ℝ) / d ^ (l + n + 1) := by gcongr
      _ = ((Nat.choose (l + n) l : ℝ) * a ^ l * b ^ n) / d ^ (l + n + 1) := by
          rw [← hchoose_eq]; ring
      _ ≤ (a + b) ^ (l + n) / d ^ (l + n + 1) := by gcongr
      _ = (1 / d) * ((a + b) / d) ^ (l + n) := by
          rw [pow_succ, div_pow]; field_simp
  · -- Part 7: omitted-term strip ratio bound
    intro k d s m j hk hd hs h2ms h2js
    have hchoose : (Nat.choose m j : ℝ) ≤ (m : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : Nat.choose m j * j.factorial ≤ m ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m j
      exact_mod_cast hnat
    have hdesc : ((s : ℝ) / Real.exp 1) ^ (2 * j) ≤ (Nat.descFactorial s (2 * j) : ℝ) :=
      descFactorial_ge_div_e_pow hs h2js
    have hm_le : (m : ℝ) ≤ (s : ℝ) / 2 := by
      have : (2 : ℝ) * (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2ms
      linarith
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial s (2 * j) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have h_e2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc
      (Nat.choose m j : ℝ) * (k * d) ^ (2 * j) / (Nat.descFactorial s (2 * j) : ℝ)
          ≤ ((m : ℝ) ^ j / (j.factorial : ℝ)) * (k * d) ^ (2 * j) /
              (((s : ℝ) / Real.exp 1) ^ (2 * j)) := by gcongr
      _ ≤ (((s : ℝ) / 2) ^ j / (j.factorial : ℝ)) * (k * d) ^ (2 * j) /
              (((s : ℝ) / Real.exp 1) ^ (2 * j)) := by gcongr
      _ = (Real.exp 2 * (k * d) ^ 2 / (2 * (s : ℝ))) ^ j / (j.factorial : ℝ) := by
          rw [h_e2, pow_mul (k * d), pow_mul ((s : ℝ) / Real.exp 1)]
          have hs_ne : (s : ℝ) ≠ 0 := by positivity
          have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
          rw [div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
          field_simp [hs_ne, he_ne]
          ring

/-! ### Theorem 2.5: Negligible Ideal Stability -/

private lemma svCount_antitone_eq {s : ℕ → ℝ} (hs_anti : Antitone s)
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
    have hge' : N ≤ n := not_lt.mp hge
    linarith [hN n hge', (show Real.exp (-t) < s n from hn)]
  -- Show the set equals Finset.range (svCount s t)
  have hdown : ∀ m n : ℕ, m ≤ n → n ∈ {k : ℕ | Real.exp (-t) < s k} →
      m ∈ {k : ℕ | Real.exp (-t) < s k} := fun m n hmn hn => lt_of_lt_of_le hn (hs_anti hmn)
  by_cases hne : {n : ℕ | Real.exp (-t) < s n}.Nonempty
  · let S := hfin.toFinset
    have hcard : S.card = svCount s t := by
      dsimp [svCount, S]
      rw [Set.ncard_eq_toFinset_card _ hfin]
    have hS_eq : S = Finset.range S.card := by
      -- Every element of S is < S.card? Use strong induction / Finset.card_eq_of_subset
      have hsub : Finset.range S.card ⊆ S := by
        intro k hk
        rw [Finset.mem_range] at hk
        by_contra hkS
        have hS_sub : S ⊆ Finset.range k := by
          intro m hm
          rw [Finset.mem_range]
          by_contra hmk
          have hmk' : k ≤ m := not_lt.mp hmk
          have hm' : m ∈ {n : ℕ | Real.exp (-t) < s n} := (hfin.mem_toFinset).mp hm
          exact hkS ((hfin.mem_toFinset).mpr (hdown k m hmk' hm'))
        have hle := Finset.card_le_card hS_sub
        rw [Finset.card_range] at hle
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
    constructor
    · intro n hn
      rw [← hcard] at hn
      have : n ∈ S := hS_eq ▸ Finset.mem_range.mpr hn
      exact (hfin.mem_toFinset).mp this
    · intro n hn
      rw [← hcard] at hn
      by_contra hlt
      have hlt' : Real.exp (-t) < s n := not_le.mp hlt
      have : n ∈ S := (hfin.mem_toFinset).mpr hlt'
      rw [hS_eq, Finset.mem_range] at this
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : svCount s t = 0 := by simp [svCount, hne]
    rw [hzero]
    refine ⟨fun n hn => by omega, fun n _ => ?_⟩
    by_contra hlt
    have hlt' : Real.exp (-t) < s n := not_le.mp hlt
    have : n ∈ (∅ : Set ℕ) := hne ▸ hlt'
    exact this

private lemma svCount_le_of_weyl {s_A s_B s_E : ℕ → ℝ} {c : ℝ}
    (hsA_anti : Antitone s_A) (hsA_tend : Tendsto s_A atTop (nhds 0))
    (hsB_anti : Antitone s_B) (hsB_tend : Tendsto s_B atTop (nhds 0))
    (hsE_anti : Antitone s_E) (hsE_tend : Tendsto s_E atTop (nhds 0))
    (hc : 0 < c) (h_up : ∀ r₁ r₂ : ℕ, s_B (r₁ + r₂) ≤ c * s_A r₁ + s_E r₂) (t : ℝ) :
    svCount s_B t ≤ svCount s_A (t + Real.log (2 * c)) + svCount s_E (t + Real.log 2) := by
  let r₁ := svCount s_A (t + Real.log (2 * c))
  let r₂ := svCount s_E (t + Real.log 2)
  have h1 : s_A r₁ ≤ Real.exp (-(t + Real.log (2 * c))) :=
    (svCount_antitone_eq hsA_anti hsA_tend _).2 r₁ le_rfl
  have h2 : s_E r₂ ≤ Real.exp (-(t + Real.log 2)) :=
    (svCount_antitone_eq hsE_anti hsE_tend _).2 r₂ le_rfl
  have hle : s_B (r₁ + r₂) ≤ Real.exp (-t) := by
    calc
      s_B (r₁ + r₂) ≤ c * s_A r₁ + s_E r₂ := h_up r₁ r₂
      _ ≤ c * Real.exp (-(t + Real.log (2 * c))) + Real.exp (-(t + Real.log 2)) := by gcongr
      _ = Real.exp (-t) := by
          rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (2 * c)), Real.exp_log (by positivity),
            neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
          field_simp [ne_of_gt hc]
          ring
  by_contra hgt
  have hlt := (svCount_antitone_eq hsB_anti hsB_tend t).1 (r₁ + r₂) (not_le.mp hgt)
  linarith

private lemma svCount_mono_t {s : ℕ → ℝ} (hs_tend : Tendsto s atTop (nhds 0)) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) : svCount s t₁ ≤ svCount s t₂ := by
  have hfin : {n : ℕ | Real.exp (-t₂) < s n}.Finite := by
    have hev : ∀ᶠ n in atTop, s n < Real.exp (-t₂) :=
      hs_tend.eventually (gt_mem_nhds (Real.exp_pos (-t₂)))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra hge
    linarith [hN n (not_lt.mp hge), (show Real.exp (-t₂) < s n from hn)]
  refine Set.ncard_le_ncard (fun n hn => ?_) hfin
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hn

theorem thm_2_5_negligible_ideal_stability_proved
    {s_A s_B s_E : ℕ → ℝ} {c₁ c₂ L U : ℝ}
    (hsA_pos : ∀ n, 0 < s_A n) (hsA_anti : Antitone s_A) (hsA_tend : Tendsto s_A atTop (nhds 0))
    (hsB_pos : ∀ n, 0 < s_B n) (hsB_anti : Antitone s_B) (hsB_tend : Tendsto s_B atTop (nhds 0))
    (hE_neg : IsNegligibleSV s_E)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L)
    (h_up : ∀ r₁ r₂ : ℕ, s_B (r₁ + r₂) ≤ c₂ * s_A r₁ + s_E r₂)
    (h_lo : ∀ r₁ r₂ : ℕ, c₁ * s_A (r₁ + r₂) ≤ s_B r₁ + s_E r₂)
    (hA_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s_A t : ℝ) / t ^ 2 ∧ (svCount s_A t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s_B t : ℝ) / t ^ 2 ∧ (svCount s_B t : ℝ) / t ^ 2 ≤ U + ε := by
  let _ := hsA_pos
  let _ := hsB_pos
  rcases hE_neg with ⟨_, hsE_anti, hsE_tend, hE_rate⟩
  have hLU : L ≤ U := by
    by_contra hlt
    have hlt' : U < L := not_le.mp hlt
    have hev := hA_env ((L - U) / 3) (by linarith)
    rcases Filter.eventually_atTop.mp hev with ⟨T, hT⟩
    have := hT T le_rfl
    linarith
  have hU_nonneg : 0 ≤ U := le_trans hL hLU
  intro ε hε
  let δ : ℝ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  -- Helper: ratio ((t + C) / t)^2 -> 1 as t -> atTop
  have hratio_tend : ∀ C : ℝ, Tendsto (fun t : ℝ => ((t + C) / t) ^ 2) atTop (nhds 1) := by
    intro C
    have h1 : Tendsto (fun t : ℝ => 1 + C / t) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    have h2 := h1.pow 2
    norm_num at h2
    refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    have ht0 : t ≠ 0 := by linarith
    congr 1; field_simp
  -- Upper bound on svCount s_B t / t^2
  have h_upper : ∀ᶠ t : ℝ in atTop, (svCount s_B t : ℝ) / t ^ 2 ≤ U + ε := by
    have hshift : Tendsto (fun t : ℝ => t + Real.log (2 * c₂)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hA_ev := hshift.eventually (hA_env δ hδ_pos)
    have hrat_ev := (hratio_tend (Real.log (2 * c₂))).eventually
      (Ioo_mem_nhds (by linarith [div_pos hδ_pos (show 0 < U + 1 by linarith)] : 1 - δ / (U + 1) < 1)
        (by linarith [div_pos hδ_pos (show 0 < U + 1 by linarith)] : 1 < 1 + δ / (U + 1)))
    have hE_ev := (hE_rate 2 (by norm_num)).eventually (gt_mem_nhds hδ_pos)
    have ht_ev : ∀ᶠ t : ℝ in atTop, max 1 (max (Real.log 2) (-Real.log (2 * c₂) + 1)) ≤ t :=
      Filter.eventually_ge_atTop _
    filter_upwards [hA_ev, hrat_ev, hE_ev, ht_ev] with t hA hrat hE ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : Real.log 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    have htc : 0 < t + Real.log (2 * c₂) := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      linarith
    have hw := svCount_le_of_weyl hsA_anti hsA_tend hsB_anti hsB_tend hsE_anti hsE_tend hc₂ h_up t
    have hmonoE : svCount s_E (t + Real.log 2) ≤ svCount s_E (2 * t) :=
      svCount_mono_t hsE_tend (by linarith)
    have hle_real : (svCount s_B t : ℝ) / t ^ 2 ≤
        ((svCount s_A (t + Real.log (2 * c₂)) : ℝ) / (t + Real.log (2 * c₂)) ^ 2) *
          ((t + Real.log (2 * c₂)) / t) ^ 2 + (svCount s_E (2 * t) : ℝ) / t ^ 2 := by
      have h1 : (svCount s_B t : ℝ) ≤
          (svCount s_A (t + Real.log (2 * c₂)) : ℝ) + (svCount s_E (2 * t) : ℝ) := by
        exact_mod_cast le_trans hw (Nat.add_le_add_left hmonoE _)
      rw [div_le_iff₀ (by positivity)]
      have hmul : ((svCount s_A (t + Real.log (2 * c₂)) : ℝ) / (t + Real.log (2 * c₂)) ^ 2) *
          ((t + Real.log (2 * c₂)) / t) ^ 2 * t ^ 2 = (svCount s_A (t + Real.log (2 * c₂)) : ℝ) := by
        rw [div_pow]; field_simp [ne_of_gt htc, (by linarith : t ≠ 0)]
      have hmul2 : (svCount s_E (2 * t) : ℝ) / t ^ 2 * t ^ 2 = (svCount s_E (2 * t) : ℝ) := by
        field_simp [(by linarith : t ≠ 0)]
      rw [add_mul, hmul, hmul2]
      exact h1
    have hprod_le :
        ((svCount s_A (t + Real.log (2 * c₂)) : ℝ) / (t + Real.log (2 * c₂)) ^ 2) *
          ((t + Real.log (2 * c₂)) / t) ^ 2 ≤ (U + δ) * (1 + δ / (U + 1)) := by
      exact mul_le_mul hA.2 (le_of_lt hrat.2) (sq_nonneg _) (by linarith)
    have hU_mul : (U + δ) * (δ / (U + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hsmall : (U + δ) * (1 + δ / (U + 1)) + δ ≤ U + ε := by
      have h1 : (U + δ) * (1 + δ / (U + 1)) = U + δ + (U + δ) * (δ / (U + 1)) := by ring
      linarith
    linarith
  -- Lower bound on svCount s_B t / t^2 via h_lo: s_A (r1 + r2) ≤ c₁⁻¹ * s_B r1 + c₁⁻¹ * s_E r2
  have h_lower : ∀ᶠ t : ℝ in atTop, L - ε ≤ (svCount s_B t : ℝ) / t ^ 2 := by
    let C₁ : ℝ := Real.log (2 / c₁)
    have hlo' : ∀ r₁ r₂ : ℕ, s_A (r₁ + r₂) ≤ c₁⁻¹ * s_B r₁ + c₁⁻¹ * s_E r₂ := by
      intro r₁ r₂
      have h1 := h_lo r₁ r₂
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hc₁))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc₁), one_mul, mul_add] at h2
      exact h2
    have hshift : Tendsto (fun t : ℝ => t - C₁) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hA_ev := hshift.eventually (hA_env δ hδ_pos)
    have hrat_ev := (hratio_tend (-C₁)).eventually
      (Ioo_mem_nhds (by linarith [div_pos hδ_pos (show 0 < L + 1 by linarith)] : 1 - δ / (L + 1) < 1)
        (by linarith [div_pos hδ_pos (show 0 < L + 1 by linarith)] : 1 < 1 + δ / (L + 1)))
    have hE_ev := (hE_rate 2 (by norm_num)).eventually (gt_mem_nhds hδ_pos)
    have ht_ev : ∀ᶠ t : ℝ in atTop,
        max 1 (max (C₁ + 1) (max (Real.log (2 / c₁) - C₁) (-C₁ + 1))) ≤ t :=
      Filter.eventually_ge_atTop _
    filter_upwards [hA_ev, hrat_ev, hE_ev, ht_ev] with t hA hrat hE ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have htC : 0 < t - C₁ := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
      linarith
    -- Apply Weyl at threshold t - C₁
    let t₀ := t - C₁
    let r₁ := svCount s_B t
    let r₂ := svCount s_E (t₀ + Real.log (2 / c₁))
    have h1 : s_B r₁ ≤ Real.exp (-t) := (svCount_antitone_eq hsB_anti hsB_tend _).2 r₁ le_rfl
    have h2 : s_E r₂ ≤ Real.exp (-(t₀ + Real.log (2 / c₁))) :=
      (svCount_antitone_eq hsE_anti hsE_tend _).2 r₂ le_rfl
    have hleA : s_A (r₁ + r₂) ≤ Real.exp (-t₀) := by
      have ht_eq : -t = -t₀ - Real.log (2 / c₁) := by dsimp [t₀, C₁]; ring
      calc
        s_A (r₁ + r₂) ≤ c₁⁻¹ * s_B r₁ + c₁⁻¹ * s_E r₂ := hlo' r₁ r₂
        _ ≤ c₁⁻¹ * Real.exp (-t) + c₁⁻¹ * Real.exp (-(t₀ + Real.log (2 / c₁))) := by gcongr
        _ = Real.exp (-t₀) := by
            rw [ht_eq, sub_eq_add_neg, Real.exp_add, neg_add, Real.exp_add,
              Real.exp_neg (Real.log (2 / c₁)), Real.exp_log (by positivity)]
            field_simp [ne_of_gt hc₁]
            ring
    have hcountA : svCount s_A t₀ ≤ r₁ + r₂ := by
      by_contra hgt
      have := (svCount_antitone_eq hsA_anti hsA_tend t₀).1 (r₁ + r₂) (not_le.mp hgt)
      linarith
    have hmonoE : r₂ ≤ svCount s_E (2 * t) := by
      dsimp [r₂, t₀, C₁]
      apply svCount_mono_t hsE_tend
      linarith
    have hle_real :
        ((svCount s_A t₀ : ℝ) / t₀ ^ 2) * (t₀ / t) ^ 2 - (svCount s_E (2 * t) : ℝ) / t ^ 2 ≤
          (svCount s_B t : ℝ) / t ^ 2 := by
      have hnat : (svCount s_A t₀ : ℝ) ≤ (svCount s_B t : ℝ) + (svCount s_E (2 * t) : ℝ) := by
        exact_mod_cast le_trans hcountA (Nat.add_le_add_left hmonoE _)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      have hmul : ((svCount s_A t₀ : ℝ) / t₀ ^ 2) * (t₀ / t) ^ 2 * t ^ 2 = (svCount s_A t₀ : ℝ) := by
        have ht₀_ne : t₀ ≠ 0 := ne_of_gt htC
        have ht_ne : t ≠ 0 := by linarith
        rw [div_pow]; field_simp [ht₀_ne, ht_ne]
      linarith
    have hA_lo : L - δ ≤ (svCount s_A t₀ : ℝ) / t₀ ^ 2 := hA.1
    have hrat_lo : 1 - δ / (L + 1) ≤ (t₀ / t) ^ 2 := by
      have : t + -C₁ = t₀ := by dsimp [t₀]; ring
      rw [← this]; exact le_of_lt hrat.1
    have hrat_nonneg : 0 ≤ 1 - δ / (L + 1) := by
      have : δ / (L + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    by_cases hLδ : 0 ≤ L - δ
    · have hprod_ge : (L - δ) * (1 - δ / (L + 1)) ≤ ((svCount s_A t₀ : ℝ) / t₀ ^ 2) * (t₀ / t) ^ 2 :=
        mul_le_mul hA_lo hrat_lo hrat_nonneg (by linarith)
      have hL_mul : (L - δ) * (δ / (L + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      have h1 : (L - δ) * (1 - δ / (L + 1)) = L - δ - (L - δ) * (δ / (L + 1)) := by ring
      linarith
    · have hLδ' : L - δ < 0 := not_le.mp hLδ
      have h0 : 0 ≤ (svCount s_B t : ℝ) / t ^ 2 := by positivity
      linarith
  filter_upwards [h_lower, h_upper] with t hlo hup
  exact ⟨hlo, hup⟩

/-! ### Theorem 7.1: Outgoing `m = 0` Sommerfeld Contour Integration by Parts -/

private lemma integral_ray_exp_pow {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m) =
      (m.factorial : ℂ) / (d : ℂ) ^ (m + 1) := by
  have hreal : ∀ n : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-d * t) * t ^ n) = (n.factorial : ℝ) / d ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun t : ℝ => -Real.exp (-d * t) / d) (Real.exp (-d * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -d * t) (-d) x := by
          simpa using (hasDerivAt_id x).const_mul (-d)
        have h2 := h1.exp.neg.div_const d
        convert h2 using 1
        field_simp [ne_of_gt hd]
      have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-d * t) / d) (Set.Ici 0) 0 :=
        (by fun_prop : Continuous fun t : ℝ => -Real.exp (-d * t) / d).continuousWithinAt
      have htend : Tendsto (fun t : ℝ => -Real.exp (-d * t) / d) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => -d * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const d
        simpa using h2
      have hint : IntegrableOn (fun t : ℝ => Real.exp (-d * t)) (Set.Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith : -d < 0) 0
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
      simp only [mul_zero, Real.exp_zero] at hval
      rw [hval]
      ring
    | succ n ih =>
      -- F(t) = -exp(-d*t) * t^(n+1) / d has derivative exp(-d*t)*t^(n+1) - ((n+1)/d)*exp(-d*t)*t^n
      have hint_succ : IntegrableOn (fun t : ℝ => Real.exp (-d * t) * t ^ (n + 1)) (Set.Ioi 0) := by
        have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
          (show (-1 : ℝ) < ((n + 1 : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
          (by norm_num : (0 : ℝ) < 1) hd
        refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
        dsimp only
        rw [Real.rpow_one, Real.rpow_natCast, mul_comm]
      have hint_n : IntegrableOn (fun t : ℝ => Real.exp (-d * t) * t ^ n) (Set.Ioi 0) := by
        have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
          (show (-1 : ℝ) < ((n : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by norm_num : (0 : ℝ) < 1) hd
        refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
        dsimp only
        rw [Real.rpow_one, Real.rpow_natCast, mul_comm]
      let F : ℝ → ℝ := fun t => -Real.exp (-d * t) * t ^ (n + 1) / d
      have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivAt F (Real.exp (-d * x) * x ^ (n + 1) -
            (((n + 1 : ℕ) : ℝ) / d) * (Real.exp (-d * x) * x ^ n)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-d * t)) (d * Real.exp (-d * x)) x := by
          have ha : HasDerivAt (fun t : ℝ => -d * t) (-d) x := by
            simpa using (hasDerivAt_id x).const_mul (-d)
          convert ha.exp.neg using 1
          ring
        have h2 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
          simpa using hasDerivAt_pow (n + 1) x
        have h3 := (h1.mul h2).div_const d
        convert h3 using 1
        field_simp [ne_of_gt hd]
        ring
      have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
        (by dsimp [F]; fun_prop : Continuous F).continuousWithinAt
      have htend : Tendsto F atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => t ^ (n + 1) * Real.exp (-(d * t))) atTop (nhds 0) := by
          have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
          have hsc : Tendsto (fun t : ℝ => d * t) atTop atTop :=
            Tendsto.const_mul_atTop hd tendsto_id
          have hcomp := (hpow.comp hsc).div_const (d ^ (n + 1))
          simp only [zero_div] at hcomp
          refine hcomp.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ => ?_⟩)
          dsimp [Function.comp]
          rw [mul_pow]
          field_simp [ne_of_gt hd]
        have h2 := (h1.neg).div_const d
        simp only [neg_zero, zero_div] at h2
        refine h2.congr fun t => ?_
        dsimp [F]
        rw [show -(d * t) = -d * t by ring]
        ring
      have hint_diff : IntegrableOn (fun x : ℝ =>
          Real.exp (-d * x) * x ^ (n + 1) - (((n + 1 : ℕ) : ℝ) / d) * (Real.exp (-d * x) * x ^ n))
          (Set.Ioi 0) := hint_succ.sub (hint_n.const_mul _)
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_diff htend
      have hF0 : F 0 = 0 := by dsimp [F]; simp
      rw [hF0, sub_zero] at hftc
      rw [MeasureTheory.integral_sub hint_succ (hint_n.const_mul _),
        MeasureTheory.integral_const_mul, ih] at hftc
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac, pow_succ]
      field_simp [ne_of_gt hd] at hftc ⊢
      linarith
  -- Cast the real integral to ℂ
  have heq : (fun t : ℝ => Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m) =
      fun t : ℝ => Complex.ofRealCLM (Real.exp (-d * t) * t ^ m) := by
    ext t
    change Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m = ((Real.exp (-d * t) * t ^ m : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_neg]
  have hint_real : IntegrableOn (fun t : ℝ => Real.exp (-d * t) * t ^ m) (Set.Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1 : ℝ) < ((m : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by norm_num : (0 : ℝ) < 1) hd
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, Real.rpow_natCast, mul_comm]
  rw [heq, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real, hreal m]
  change (((m.factorial : ℝ) / d ^ (m + 1) : ℝ) : ℂ) = (m.factorial : ℂ) / (d : ℂ) ^ (m + 1)
  push_cast
  rfl

private lemma integral_vert_recurrence {d k : ℝ} (hd : 0 < d) (m : ℕ) :
    (∫ t in (0 : ℝ)..1,
        Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) *
          (-Complex.I * (k : ℂ) * (1 - (t : ℂ))) ^ (m + 1) * (Complex.I * (k : ℂ))) =
      Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) * (-Complex.I * (k : ℂ)) ^ (m + 1) / (d : ℂ) +
      (((m + 1 : ℕ) : ℂ) / (d : ℂ)) *
        (∫ t in (0 : ℝ)..1,
          Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) *
            (-Complex.I * (k : ℂ) * (1 - (t : ℂ))) ^ m * (Complex.I * (k : ℂ))) := by
  let γ : ℝ → ℂ := fun t => -Complex.I * (k : ℂ) * (1 - (t : ℂ))
  let F : ℝ → ℂ := fun t => -Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ (m + 1) / (d : ℂ)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Complex.I * (k : ℂ)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℂ) - (x : ℂ)) (-1 : ℂ) t := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hc.const_sub (1 : ℂ)
    convert h1.const_mul (-Complex.I * (k : ℂ)) using 1
    ring
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F
        (Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ (m + 1) * (Complex.I * (k : ℂ)) -
          (((m + 1 : ℕ) : ℂ) / (d : ℂ)) *
            (Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ m * (Complex.I * (k : ℂ)))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -Complex.exp (-(d : ℂ) * γ x))
        ((d : ℂ) * Complex.exp (-(d : ℂ) * γ t) * (Complex.I * (k : ℂ))) t := by
      have ha : HasDerivAt (fun x : ℝ => -(d : ℂ) * γ x) (-(d : ℂ) * (Complex.I * (k : ℂ))) t :=
        (hγ_deriv t).const_mul (-(d : ℂ))
      convert ha.cexp.neg using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => (γ x) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (γ t) ^ m * (Complex.I * (k : ℂ))) t := by
      simpa using (hγ_deriv t).fun_pow (m + 1)
    have h3 := (h1.mul h2).div_const (d : ℂ)
    convert h3 using 1
    field_simp [hd_ne]
    ring
  have hcont1 : Continuous (fun t : ℝ =>
      Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ (m + 1) * (Complex.I * (k : ℂ))) := by
    dsimp [γ]; fun_prop
  have hcont2 : Continuous (fun t : ℝ =>
      (((m + 1 : ℕ) : ℂ) / (d : ℂ)) *
        (Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ m * (Complex.I * (k : ℂ)))) := by
    dsimp [γ]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF_deriv t) ((hcont1.sub hcont2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = 0 := by dsimp [F, γ]; simp
  have hF0 : F 0 = -Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) * (-Complex.I * (k : ℂ)) ^ (m + 1) / (d : ℂ) := by
    dsimp [F, γ]
    simp only [sub_zero, mul_one]
    have hexp : -(d : ℂ) * (-Complex.I * (k : ℂ)) = Complex.I * (k : ℂ) * (d : ℂ) := by ring
    rw [hexp]
  rw [hF1, hF0] at hftc
  have hrearr :
      (∫ t in (0 : ℝ)..1, Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ (m + 1) * (Complex.I * (k : ℂ))) =
        (0 - -Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) * (-Complex.I * (k : ℂ)) ^ (m + 1) / (d : ℂ)) +
        (((m + 1 : ℕ) : ℂ) / (d : ℂ)) *
          (∫ t in (0 : ℝ)..1, Complex.exp (-(d : ℂ) * γ t) * (γ t) ^ m * (Complex.I * (k : ℂ))) := by
    linear_combination hftc
  rw [hrearr]
  ring

theorem thm_7_1_sommerfeld_contour_ibp_proved {d k : ℝ} (hd : 0 < d) (m : ℕ) :
    (∫ t in (0 : ℝ)..1,
        Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) *
          (-Complex.I * (k : ℂ) * (1 - (t : ℂ))) ^ m * (Complex.I * (k : ℂ))) +
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m) =
      Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) *
        ∑ r ∈ Finset.range (m + 1),
          ((Nat.descFactorial m r : ℕ) : ℂ) * (-Complex.I * (k : ℂ)) ^ (m - r) /
            (d : ℂ) ^ (r + 1) := by
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd)
  induction m with
  | zero =>
    rw [integral_ray_exp_pow hd 0]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      Finset.sum_range_one, Nat.descFactorial_zero, Nat.sub_zero]
    let F : ℝ → ℂ := fun t => -Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) / (d : ℂ)
    have hF_deriv : ∀ t : ℝ,
        HasDerivAt F (Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) *
          (Complex.I * (k : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => -(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (x : ℂ))))
          (-(d : ℂ) * (Complex.I * (k : ℂ))) t := by
        have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        convert ((hc.const_sub (1 : ℂ)).const_mul (-Complex.I * (k : ℂ))).const_mul (-(d : ℂ)) using 1
        ring
      convert h1.cexp.neg.div_const (d : ℂ) using 1
      field_simp [hd_ne]
    have hcont : Continuous (fun t : ℝ =>
        Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) * (Complex.I * (k : ℂ))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF_deriv t) (hcont.intervalIntegrable 0 1)
    rw [hftc]
    dsimp [F]
    simp only [sub_self, mul_zero, Complex.exp_zero, sub_zero, mul_one]
    have hexp : -(d : ℂ) * (-Complex.I * (k : ℂ)) = Complex.I * (k : ℂ) * (d : ℂ) := by ring
    rw [hexp]
    field_simp [hd_ne]
    ring
  | succ m ih =>
    rw [integral_vert_recurrence hd m, integral_ray_exp_pow hd (m + 1)]
    have hray_rec : (((m + 1).factorial : ℕ) : ℂ) / (d : ℂ) ^ (m + 1 + 1) =
        (((m + 1 : ℕ) : ℂ) / (d : ℂ)) *
          (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m) := by
      rw [integral_ray_exp_pow hd m, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [hd_ne]
    rw [hray_rec, add_assoc, ← mul_add, ih]
    -- Match RHS sum via Finset.sum_range_succ'
    rw [Finset.sum_range_succ' (f := fun r =>
        ((Nat.descFactorial (m + 1) r : ℕ) : ℂ) * (-Complex.I * (k : ℂ)) ^ (m + 1 - r) /
          (d : ℂ) ^ (r + 1))]
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, pow_one]
    rw [mul_add, add_comm (Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) * _)]
    congr 1
    · ring
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdesc : Nat.descFactorial (m + 1) (r + 1) = (m + 1) * Nat.descFactorial m r :=
        Nat.succ_descFactorial_succ m r
      rw [hdesc, show m + 1 - (r + 1) = m - r by omega, pow_succ (d : ℂ) (r + 1)]
      push_cast
      field_simp [hd_ne]

end MaxwellCapacity
