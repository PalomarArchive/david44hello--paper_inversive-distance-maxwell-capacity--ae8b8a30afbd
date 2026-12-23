/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! The inversive distance of two spheres at a small gap `g`: `g / h² → a b / (2 (a + b))`. -/

@[expose] public section

open Filter Topology

namespace MaxwellCapacity

private theorem inversiveDist_gap (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    inversiveDist a b (a + b + g) = 2 * Real.arsinh √(g * (2 * (a + b) + g) / (4 * a * b)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = g * (2 * (a + b) + g) / (4 * a * b) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    positivity
  rw [← hw]
  have hu : 0 ≤ Real.arsinh √w := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg w)
  have h1 : Real.cosh (2 * Real.arsinh √w) = ((a + b + g) ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
    rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, Real.sq_sqrt hw0, hw]
    field_simp
    ring
  rw [inversiveDist, ← h1, Real.arcosh_cosh (by linarith)]

private theorem tendsto_arsinh_quotient : Tendsto (fun y : ℝ => Real.arsinh y / y) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt Real.arsinh 1 0 := by
    have h := Real.hasDerivAt_arsinh 0
    simpa using h
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
  refine h4.congr fun x => ?_
  rw [slope_def_field]
  simp

/-- The gap over the square of the inversive distance. -/
theorem tendsto_gap_div_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun g => g / inversiveDist a b (a + b + g) ^ 2) (𝓝[>] 0) (𝓝 (a * b / (2 * (a + b)))) := by
  have hy : Tendsto (fun g : ℝ => √(g * (2 * (a + b) + g) / (4 * a * b))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun g : ℝ => √(g * (2 * (a + b) + g) / (4 * a * b)) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [zero_mul, zero_div, Real.sqrt_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with g hg
      have hg0 : 0 < g := hg
      exact Real.sqrt_pos.2 (by positivity)
  have h1 := ((tendsto_arsinh_quotient.comp hy).pow 2).inv₀ (by norm_num)
  have h2 : Tendsto (fun g : ℝ => a * b / (2 * (a + b) + g)) (𝓝[>] 0) (𝓝 (a * b / (2 * (a + b)))) := by
    have h3 : ContinuousAt (fun g : ℝ => a * b / (2 * (a + b) + g)) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp only [add_zero]
      positivity
    have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using h4
  have h5 := h2.mul h1
  rw [one_pow, inv_one, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  have hw : 0 < g * (2 * (a + b) + g) / (4 * a * b) := by positivity
  have hs : 0 < √(g * (2 * (a + b) + g) / (4 * a * b)) := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  have hu : 0 < Real.arsinh √(g * (2 * (a + b) + g) / (4 * a * b)) := Real.arsinh_pos_iff.2 hs
  simp only [Function.comp_apply]
  rw [inversiveDist_gap a b g ha hb hg0, div_pow, hs2, mul_pow]
  field_simp
  ring

end MaxwellCapacity
