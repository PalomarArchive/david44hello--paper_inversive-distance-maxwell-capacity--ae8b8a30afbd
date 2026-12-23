/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapBounds
public import MaxwellCapacity.SingularNumbers.Asymp

/-! From the slope of the singular numbers to the counting function and the capacity. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MaxwellCapacity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem capLower_le_capacity (K : E →L[ℂ] F) (hpos : ∀ n, 0 < snum K n) (P : ℝ) (hP : 0 < P) :
    capLower (snum K) P ≤ capacity K P :=
  iSup_le fun n => ofReal_le_capacity K P hP n fun j _ => hpos j

theorem tendsto_one_div_log_cube :
    Tendsto (fun P : ℝ => (1 : ℝ≥0∞) / ENNReal.ofReal (Real.log P ^ 3)) atTop (𝓝 0) := by
  have h : Tendsto (fun P : ℝ => ENNReal.ofReal (Real.log P ^ 3)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp ((tendsto_pow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  have h2 : Tendsto (fun P : ℝ => (ENNReal.ofReal (Real.log P ^ 3))⁻¹) atTop (𝓝 (⊤ : ℝ≥0∞)⁻¹) := h.inv
  simpa [one_div] using h2

/-- Upper density of the capacity in terms of the counting function. -/
theorem limsup_capacity_le (K : E →L[ℂ] F) :
    limsup (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      limsup (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop / 12 := by
  refine le_trans ?_ (limsup_capUpper_le (snum K) (snum_antitone K) (snum_nonneg K))
  have h1 : (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) ≤ᶠ[atTop]
      fun P : ℝ => (1 : ℝ≥0∞) / ENNReal.ofReal (Real.log P ^ 3) + capUpper (snum K) P / ENNReal.ofReal (Real.log P ^ 3) := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (capacity_le K P hP) _
  refine (limsup_le_limsup h1).trans ?_
  exact (ENNReal.limsup_add_of_left_tendsto_zero tendsto_one_div_log_cube _).le

theorem le_liminf_capacity (K : E →L[ℂ] F) (hpos : ∀ n, 0 < snum K n) :
    liminf (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop / 12 ≤
      liminf (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  refine (le_liminf_capLower (snum K) (snum_antitone K) hpos).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop 0] with P hP
  exact ENNReal.div_le_div_right (capLower_le_capacity K hpos P hP) _

theorem hasSlope_of_slope (K : E →L[ℂ] F) (p : ℕ) (hp : 0 < p) (h : ℝ) (hh : 0 < h) (hpos : ∀ n, 0 < snum K n)
    (hs : Tendsto (fun n : ℕ => -Real.log (snum K n) / √((n : ℝ) + 1)) atTop (𝓝 (h / √(p : ℝ)))) : HasSlope K p h := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 < h / √(p : ℝ) := div_pos hh (Real.sqrt_pos.mpr hp')
  have hs' : Tendsto (fun n : ℕ => -Real.log (snum K n) / √(n : ℝ)) atTop (𝓝 (h / √(p : ℝ))) := by
    have hr : Tendsto (fun n : ℕ => √((n : ℝ) + 1) / √(n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => √(1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_one_div_atTop_nhds_zero_nat).sqrt
        simpa using this
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    have := hs.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have hcount := count_of_slope (snum K) (snum_antitone K) hpos _ hL hs'
  have hval : 1 / (h / √(p : ℝ)) ^ 2 = p / h ^ 2 := by
    rw [div_pow, Real.sq_sqrt hp'.le]; field_simp
  rw [hval] at hcount
  refine ⟨hpos, hs, hcount, ?_⟩
  have hdiv : ENNReal.ofReal (p / h ^ 2) / 12 = ENNReal.ofReal (p / (12 * h ^ 2)) := by
    rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; field_simp
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [← hdiv, ← hcount.liminf_eq]; exact le_liminf_capacity K hpos
  · rw [← hdiv, ← hcount.limsup_eq]; exact limsup_capacity_le K

end MaxwellCapacity
