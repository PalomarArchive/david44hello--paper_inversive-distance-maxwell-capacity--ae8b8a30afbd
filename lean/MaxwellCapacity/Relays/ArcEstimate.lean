/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Relays.CoreDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.List.Permutation

@[expose] public section

namespace RelayCore

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Polynomials are small only on short arcs of the circle -/

private lemma norm_exp_I_sub_exp_I (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hmid : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ)) := by
    have hsin : 2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ) =
        Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : -(((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) := by ring
      have h2 : (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) := by ring
      rw [h1, h2]
      calc 2 * Complex.I * ((Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) * Complex.I / 2)
          = (Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) * Complex.I ^ 2 := by ring
        _ = _ := by rw [hI2]; ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hmid, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma single_root_arc_measure {a b ε : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    (hε : 0 < ε) (r : ℂ) :
    volume {θ : ℝ | θ ∈ Set.Icc a b ∧ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ < ε} ≤
      ENNReal.ofReal (4 * Real.pi * ε) := by
  set S : Set ℝ := {θ : ℝ | θ ∈ Set.Icc a b ∧ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ < ε}
  by_cases hne : S.Nonempty
  · rcases hne with ⟨θ₀, hθ₀_Icc, hθ₀_lt⟩
    have hchord : ∀ t₁ t₂ : ℝ, |t₁ - t₂| ≤ Real.pi →
        (2 / Real.pi) * |t₁ - t₂| ≤
          ‖Complex.exp (Complex.I * (t₁ : ℂ)) - Complex.exp (Complex.I * (t₂ : ℂ))‖ := by
      intro t₁ t₂ hle
      rw [norm_exp_I_sub_exp_I]
      have habs_sin : |Real.sin ((t₁ - t₂) / 2)| = Real.sin (|t₁ - t₂| / 2) := by
        have hpi := Real.pi_pos
        rcases le_total 0 (t₁ - t₂) with h0 | h0
        · rw [abs_of_nonneg h0] at hle ⊢
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
        · have hneg : (t₁ - t₂) / 2 = -(|t₁ - t₂| / 2) := by rw [abs_of_nonpos h0]; ring
          rw [hneg, Real.sin_neg, abs_neg,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
      rw [habs_sin]
      have hbound := Real.mul_le_sin (by positivity : 0 ≤ |t₁ - t₂| / 2) (by linarith : |t₁ - t₂| / 2 ≤ Real.pi / 2)
      linarith
    have hsub : S ⊆ Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
        (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
         Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)) := by
      intro θ ⟨hθ_Icc, hθ_lt⟩
      have hdist : ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ₀ : ℂ))‖ < 2 * ε := by
        calc ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ₀ : ℂ))‖
            = ‖(Complex.exp (Complex.I * (θ : ℂ)) - r) + (r - Complex.exp (Complex.I * (θ₀ : ℂ)))‖ := by
                ring_nf
          _ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ + ‖r - Complex.exp (Complex.I * (θ₀ : ℂ))‖ :=
                norm_add_le _ _
          _ = ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ + ‖Complex.exp (Complex.I * (θ₀ : ℂ)) - r‖ := by
                rw [norm_sub_rev r (Complex.exp (Complex.I * (θ₀ : ℂ)))]
          _ < ε + ε := add_lt_add hθ_lt hθ₀_lt
          _ = 2 * ε := by ring
      have hdiff_le : |θ - θ₀| ≤ 2 * Real.pi := by
        rw [abs_le]
        constructor <;> linarith [hθ_Icc.1, hθ_Icc.2, hθ₀_Icc.1, hθ₀_Icc.2]
      by_cases hle : |θ - θ₀| ≤ Real.pi
      · left
        have hc := hchord θ θ₀ hle
        have hpi : 0 < Real.pi := Real.pi_pos
        have habs_lt : |θ - θ₀| < Real.pi * ε := by
          have : (2 / Real.pi) * |θ - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
          have h2 : |θ - θ₀| < (2 * ε) / (2 / Real.pi) := (lt_div_iff₀' (by positivity)).mpr this
          have h3 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
          linarith
        rw [abs_lt] at habs_lt
        exact ⟨by linarith, by linarith⟩
      · right
        push Not at hle
        rcases lt_or_gt_of_ne (show θ - θ₀ ≠ 0 by intro h0; rw [h0, abs_zero] at hle; linarith [Real.pi_pos]) with hneg | hpos
        · right
          have h1 : Real.pi < θ₀ - θ := by rw [abs_of_neg hneg] at hle; linarith
          have h2 : θ₀ - θ ≤ 2 * Real.pi := by linarith [hθ_Icc.1, hθ₀_Icc.2]
          have hshift : |(θ + 2 * Real.pi) - θ₀| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith
          have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (θ : ℂ)) := by
            push_cast
            rw [mul_add, Complex.exp_add]
            have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
              rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
              exact Complex.exp_two_pi_mul_I
            rw [h2pi, mul_one]
          have hc := hchord (θ + 2 * Real.pi) θ₀ hshift
          rw [hexp] at hc
          have hpi : 0 < Real.pi := Real.pi_pos
          have habs_lt : |(θ + 2 * Real.pi) - θ₀| < Real.pi * ε := by
            have : (2 / Real.pi) * |(θ + 2 * Real.pi) - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
            have h3 : |(θ + 2 * Real.pi) - θ₀| < (2 * ε) / (2 / Real.pi) :=
              (lt_div_iff₀' (by positivity)).mpr this
            have h4 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
            linarith
          rw [abs_lt] at habs_lt
          exact ⟨by linarith, by linarith⟩
        · left
          have h1 : Real.pi < θ - θ₀ := by rw [abs_of_pos hpos] at hle; linarith
          have h2 : θ - θ₀ ≤ 2 * Real.pi := by linarith [hθ_Icc.2, hθ₀_Icc.1]
          have hshift : |(θ - 2 * Real.pi) - θ₀| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith
          have hexp : Complex.exp (Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (θ : ℂ)) := by
            push_cast
            rw [mul_sub, Complex.exp_sub]
            have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
              rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
              exact Complex.exp_two_pi_mul_I
            rw [h2pi, div_one]
          have hc := hchord (θ - 2 * Real.pi) θ₀ hshift
          rw [hexp] at hc
          have hpi : 0 < Real.pi := Real.pi_pos
          have habs_lt : |(θ - 2 * Real.pi) - θ₀| < Real.pi * ε := by
            have : (2 / Real.pi) * |(θ - 2 * Real.pi) - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
            have h3 : |(θ - 2 * Real.pi) - θ₀| < (2 * ε) / (2 / Real.pi) :=
              (lt_div_iff₀' (by positivity)).mpr this
            have h4 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
            linarith
          rw [abs_lt] at habs_lt
          exact ⟨by linarith, by linarith⟩
    calc volume S
        ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
            (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
             Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε))) := measure_mono hsub
      _ ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε)) +
            (volume (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi)) +
             volume (Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε))) := by
          calc volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
                (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
                 Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)))
              ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε)) +
                  volume (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
                   Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)) :=
                measure_union_le _ _
            _ ≤ _ := by gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (2 * Real.pi * ε) +
            (ENNReal.ofReal (Real.pi * ε) + ENNReal.ofReal (Real.pi * ε)) := by
          rw [Real.volume_Ioo, Real.volume_Ioc, Real.volume_Ico]
          congr 1
          · congr 1; ring
          · congr 1
            · congr 1; ring
            · congr 1; ring
      _ = ENNReal.ofReal (4 * Real.pi * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact bot_le

theorem arc_anticoncentration :
    (∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      (2 / Real.pi) * |θ₁ - θ₂| ≤
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖) ∧
    (∀ (a b : ℝ) (n : ℕ) (roots : Fin n → ℂ) (ε : ℝ),
      a ≤ b → b - a ≤ 2 * Real.pi → 0 < ε →
      volume {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ≤
        ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε))) ∧
    (∀ (a b : ℝ) (N₀ : ℕ) (roots₁ roots₂ : (n : ℕ) → Fin n → ℂ) (ε : ℕ → ℝ),
      a < b → b - a ≤ 2 * Real.pi → (∀ n, 0 < ε n) →
      Summable (fun n : ℕ => if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) →
      (∑' n : ℕ, if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) < b - a →
      ∃ θ ∈ Set.Icc a b, ∀ n : ℕ, N₀ ≤ n →
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ ∧
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖) := by
  have hpart1 : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      (2 / Real.pi) * |θ₁ - θ₂| ≤
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ := by
    intro θ₁ θ₂ hle
    rw [norm_exp_I_sub_exp_I]
    have habs_sin : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin (|θ₁ - θ₂| / 2) := by
      have hpi := Real.pi_pos
      rcases le_total 0 (θ₁ - θ₂) with h0 | h0
      · rw [abs_of_nonneg h0] at hle ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · have hneg : (θ₁ - θ₂) / 2 = -(|θ₁ - θ₂| / 2) := by rw [abs_of_nonpos h0]; ring
        rw [hneg, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
    rw [habs_sin]
    have hbound := Real.mul_le_sin (by positivity : 0 ≤ |θ₁ - θ₂| / 2)
      (by linarith : |θ₁ - θ₂| / 2 ≤ Real.pi / 2)
    linarith
  have hpart2 : ∀ (a b : ℝ) (n : ℕ) (roots : Fin n → ℂ) (ε : ℝ),
      a ≤ b → b - a ≤ 2 * Real.pi → 0 < ε →
      volume {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ≤
        ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε)) := by
    intro a b n roots ε hab hlen hε
    have hsub : {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ⊆
        ⋃ j : Fin n, {θ : ℝ | θ ∈ Set.Icc a b ∧
          ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε} := by
      intro θ ⟨hIcc, hlt⟩
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      have hge : ∀ j : Fin n, ε ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ := by
        intro j
        have := hall j
        simp only [Set.mem_ofPred_eq, not_and, not_lt] at this
        exact this hIcc
      have hprod : ε ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ := by
        rw [norm_prod]
        calc ε ^ n = ∏ _j : Fin n, ε := by simp
          _ ≤ ∏ j : Fin n, ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ := by
            gcongr with j _
            exact hge j
      linarith
    calc volume {θ : ℝ | θ ∈ Set.Icc a b ∧
          ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n}
        ≤ volume (⋃ j : Fin n, {θ : ℝ | θ ∈ Set.Icc a b ∧
            ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε}) := measure_mono hsub
      _ ≤ ∑ j : Fin n, volume {θ : ℝ | θ ∈ Set.Icc a b ∧
            ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, ENNReal.ofReal (4 * Real.pi * ε) :=
          Finset.sum_le_sum (fun j _ => single_root_arc_measure hab hlen hε (roots j))
      _ = ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n), ENNReal.ofReal_natCast]
  refine ⟨hpart1, hpart2, ?_⟩
  intro a b N₀ roots₁ roots₂ ε hab hlen hε hsumm htsum
  let B : ℕ → Set ℝ := fun n =>
    if N₀ ≤ n then
      {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ < (ε n) ^ n} ∪
      {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖ < (ε n) ^ n}
    else ∅
  have hB_le : ∀ n : ℕ, volume (B n) ≤
      ENNReal.ofReal (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) := by
    intro n
    dsimp only [B]
    split_ifs with hn
    · calc volume _
          ≤ volume {θ : ℝ | θ ∈ Set.Icc a b ∧
              ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ < (ε n) ^ n} +
            volume {θ : ℝ | θ ∈ Set.Icc a b ∧
              ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖ < (ε n) ^ n} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε n)) +
            ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε n)) :=
            add_le_add (hpart2 a b n (roots₁ n) (ε n) hab.le hlen (hε n))
              (hpart2 a b n (roots₂ n) (ε n) hab.le hlen (hε n))
        _ = ENNReal.ofReal ((n : ℝ) * (8 * Real.pi * ε n)) := by
            rw [← ENNReal.ofReal_add (by have := hε n; positivity) (by have := hε n; positivity)]
            congr 1; ring
    · simp
  have hUnion_lt : volume (⋃ n : ℕ, B n) < volume (Set.Icc a b) := by
    have hnn : ∀ n : ℕ, 0 ≤ (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) := by
      intro n
      split_ifs
      · have := hε n; positivity
      · exact le_rfl
    calc volume (⋃ n : ℕ, B n)
        ≤ ∑' n : ℕ, volume (B n) := measure_iUnion_le B
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) :=
          ENNReal.tsum_le_tsum hB_le
      _ = ENNReal.ofReal (∑' n : ℕ, if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsumm).symm
      _ < ENNReal.ofReal (b - a) :=
          (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr htsum
      _ = volume (Set.Icc a b) := by rw [Real.volume_Icc]
  have hne : (Set.Icc a b \ ⋃ n : ℕ, B n).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact not_le_of_gt hUnion_lt (measure_mono hempty)
  rcases hne with ⟨θ, hθ_Icc, hθ_notB⟩
  refine ⟨θ, hθ_Icc, ?_⟩
  intro n hn
  have hnotBn : θ ∉ B n := fun h => hθ_notB (Set.mem_iUnion.mpr ⟨n, h⟩)
  dsimp only [B] at hnotBn
  simp only [hn, ↓reduceIte, Set.mem_union, not_or, Set.mem_ofPred_eq, not_and, not_lt] at hnotBn
  exact ⟨hnotBn.1 hθ_Icc, hnotBn.2 hθ_Icc⟩

end RelayCore
