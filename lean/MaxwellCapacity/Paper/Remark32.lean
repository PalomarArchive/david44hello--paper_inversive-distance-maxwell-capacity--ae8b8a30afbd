/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! Remark 3.2: equal spheres at a small gap. -/

@[expose] public section

open Filter Topology

namespace MaxwellCapacity

private theorem sinh_le_mul_cosh (t : ℝ) (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x := by
    intro x
    have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    refine h.congr_deriv ?_
    ring
  have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have h := hm Set.self_mem_Ici ht ht
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  linarith

private theorem inversiveDist_equal (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    inversiveDist a a (2 * a + g) = 4 * Real.arsinh (√(g / a) / 2) := by
  have hx : 0 < g / a := by positivity
  have hy : √(g / a) ^ 2 = g / a := Real.sq_sqrt hx.le
  obtain ⟨t, ht⟩ : ∃ t, t = Real.arsinh (√(g / a) / 2) := ⟨_, rfl⟩
  have hs : Real.sinh t = √(g / a) / 2 := by rw [ht, Real.sinh_arsinh]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.arsinh_nonneg_iff.2 (by positivity)
  have h2 : Real.cosh (2 * t) = 1 + g / a / 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq, hs]
    linear_combination hy / 2
  have h4 : Real.cosh (4 * t) = ((2 * a + g) ^ 2 - a ^ 2 - a ^ 2) / (2 * a * a) := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cosh_two_mul, Real.sinh_sq, h2]
    field_simp
    ring
  rw [← ht, inversiveDist, ← h4, Real.arcosh_cosh (by linarith)]

private theorem arsinh_quotient (y : ℝ) (hy : 0 < y) : |Real.arsinh y / y - 1| ≤ y ^ 2 / 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.arsinh y := ⟨_, rfl⟩
  have hs : Real.sinh t = y := by rw [ht, Real.sinh_arsinh]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.arsinh_nonneg_iff.2 hy.le
  have h1 : t ≤ y := by
    rw [← hs]
    exact Real.self_le_sinh_iff.2 ht0
  have h2 : y ≤ t * Real.cosh t := by
    calc y = Real.sinh t := hs.symm
      _ ≤ _ := sinh_le_mul_cosh t ht0
  have h3 : Real.cosh t ≤ 1 + y ^ 2 / 2 := by
    have h4 : Real.cosh t ^ 2 = y ^ 2 + 1 := by rw [Real.cosh_sq, hs]
    have h5 := Real.cosh_pos t
    nlinarith [sq_nonneg (y ^ 2)]
  rw [← ht]
  have h6 : t / y ≤ 1 := (div_le_one hy).2 h1
  rw [abs_of_nonpos (by linarith)]
  have h7 : 1 - y ^ 2 / 2 ≤ t / y := by
    rw [le_div_iff₀ hy]
    have h8 : y ≤ t * (1 + y ^ 2 / 2) := h2.trans (mul_le_mul_of_nonneg_left h3 ht0)
    have h9 : t * (y ^ 2 / 2) ≤ y * (y ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  linarith

private theorem quotient_bound (a : ℝ) (ha : 0 < a) (g : ℝ) (hg : 0 < g) :
    |inversiveDist a a (2 * a + g) / (2 * √(g / a)) - 1| ≤ g / a := by
  have hx : 0 < g / a := by positivity
  have hs : 0 < √(g / a) := Real.sqrt_pos.2 hx
  have h1 : inversiveDist a a (2 * a + g) / (2 * √(g / a)) = Real.arsinh (√(g / a) / 2) / (√(g / a) / 2) := by
    rw [inversiveDist_equal a g ha hg]
    field_simp
    ring
  rw [h1]
  refine (arsinh_quotient _ (by positivity)).trans ?_
  rw [div_pow, Real.sq_sqrt hx.le]
  linarith

private theorem tendsto_div_gap (a : ℝ) (ha : 0 < a) : Tendsto (fun g : ℝ => g / a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun g : ℝ => g / a) (𝓝 0) (𝓝 (0 / a)) := (continuous_id.div_const a).tendsto 0
    rw [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with g hg
    exact div_pos hg ha

private theorem tendsto_quotient (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => inversiveDist a a (2 * a + g) / (2 * √(g / a))) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_div_gap a ha).mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun g => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact quotient_bound a ha g hg

private theorem tendsto_log_quotient : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
    have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
    have h3 := h2.log (by norm_num)
    simpa using h3
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
  refine h4.congr fun x => ?_
  rw [slope_def_field]
  simp

/-- **Remark 3.2.** Equal spheres of radius `a > 0` at gap `g > 0`: `h = 2 √(g/a) (1 + O(g/a))`, and the coefficient
`p / h²` of the concentric bound, with `ln (1 + g/a)` in place of `h`, is larger by a factor that behaves like `4a/g` as the
gap closes. -/
theorem remark3_2 (a : ℝ) (ha : 0 < a) :
    (∀ g : ℝ, 0 < g → |inversiveDist a a (2 * a + g) / (2 * √(g / a)) - 1| ≤ g / a) ∧
    Tendsto (fun g => inversiveDist a a (2 * a + g) / (2 * √(g / a))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun g => ((1 / Real.log (1 + g / a) ^ 2) / (1 / inversiveDist a a (2 * a + g) ^ 2)) / (4 * a / g))
      (𝓝[>] 0) (𝓝 1) := by
  refine ⟨quotient_bound a ha, tendsto_quotient a ha, ?_⟩
  have h1 := ((tendsto_quotient a ha).pow 2).div ((tendsto_log_quotient.comp (tendsto_div_gap a ha)).pow 2) (by norm_num)
  simp only [one_pow, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  have hx : 0 < g / a := div_pos hg0 ha
  have hl : 0 < Real.log (1 + g / a) := Real.log_pos (by linarith)
  have hs : 0 < √(g / a) := Real.sqrt_pos.2 hx
  have hs2 : √(g / a) ^ 2 = g / a := Real.sq_sqrt hx.le
  have hh : inversiveDist a a (2 * a + g) ≠ 0 := by
    rw [inversiveDist_equal a g ha hg0]
    exact mul_ne_zero (by norm_num) (Real.arsinh_pos_iff.2 (by positivity)).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_pow, mul_pow, hs2, div_pow]
  field_simp
  ring

end MaxwellCapacity
