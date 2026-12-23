/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.SqrtDeriv
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! The field of distant sources in a small ball has few degrees of freedom, with a constant that does not depend on the ball. -/

@[expose] public noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace

namespace MaxwellCapacity

/-- The second derivative of the outgoing kernel in the directions `e_i`, `e_j`. -/
noncomputable def outgoingHess (k : ℝ) (i j : Fin 3) (z : Space3) : ℂ :=
  fderiv ℝ (fun z' => fderiv ℝ (outgoing k) z' (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1)

/-- Rewrite the measure support hypotheses as almost-everywhere norm inequalities. -/
private theorem cube_support_ae
    (μ ν : Measure Space3) (x₀ : Space3) (r R : ℝ)
    (hν : ν (Metric.closedBall x₀ r)ᶜ = 0)
    (hμ : μ (Metric.ball x₀ (16 * r)) = 0)
    (hR : μ (Metric.closedBall x₀ R)ᶜ = 0) :
    (∀ᵐ x ∂ν, ‖x - x₀‖ ≤ r) ∧
      (∀ᵐ y ∂μ, 16 * r ≤ ‖x₀ - y‖ ∧ ‖x₀ - y‖ ≤ R) := by
  have hx : ∀ᵐ x ∂ν, x ∈ Metric.closedBall x₀ r := by
    rw [ae_iff]
    exact hν
  have hy : ∀ᵐ y ∂μ, y ∉ Metric.ball x₀ (16 * r) := by
    rw [ae_iff]
    have hset :
        {y : Space3 | ¬ y ∉ Metric.ball x₀ (16 * r)} =
          Metric.ball x₀ (16 * r) := by
      ext y
      simp only [Set.mem_setOf_eq, not_not]
    rw [hset]
    exact hμ
  have hz : ∀ᵐ y ∂μ, y ∈ Metric.closedBall x₀ R := by
    rw [ae_iff]
    exact hR
  constructor
  · filter_upwards [hx] with x hx
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  · filter_upwards [hy, hz] with y hy hz
    constructor
    · rw [← dist_eq_norm, dist_comm]
      exact le_of_not_gt (by simpa only [Metric.mem_ball] using hy)
    · rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_closedBall.mp hz

/-- Quantitative separation and the small parameter for the ray expansion. -/
private theorem cube_point_estimates
    (x x₀ y : Space3) (r : ℝ) (hr : 0 < r)
    (hx : ‖x - x₀‖ ≤ r) (hy : 16 * r ≤ ‖x₀ - y‖) :
    15 * r ≤ ‖x - y‖ ∧
      ‖x - x₀‖ ≤ ‖x₀ - y‖ / 16 ∧
      x - y ≠ 0 := by
  have htri : ‖x₀ - y‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
    calc
      ‖x₀ - y‖ = ‖(x₀ - x) + (x - y)‖ := by
        congr 1
        abel
      _ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖x - y‖ := by
        rw [norm_sub_rev x₀ x]
  have hsep : 15 * r ≤ ‖x - y‖ := by
    linarith
  refine ⟨hsep, ?_, ?_⟩
  · linarith
  · intro hxy
    have hz : ‖x - y‖ = 0 := by
      rw [hxy, norm_zero]
    linarith

/-- The complex quadratic appearing in the extension of a real spatial ray. -/
private def cube_rayQuadratic (v ξ : Space3) (s : ℂ) : ℂ :=
  (‖v‖ : ℂ) ^ 2 +
    2 * s * (⟪v, ξ⟫_ℝ : ℂ) +
    s ^ 2 * (‖ξ‖ : ℂ) ^ 2

/-- On the real axis, the ray quadratic is the square of the spatial norm. -/
private theorem cube_rayQuadratic_ofReal
    (v ξ : Space3) (t : ℝ) :
    cube_rayQuadratic v ξ (t : ℂ) =
      (‖v + t • ξ‖ : ℂ) ^ 2 := by
  have hn :
      ‖v + t • ξ‖ ^ 2 =
        ‖v‖ ^ 2 + 2 * t * ⟪v, ξ⟫_ℝ + t ^ 2 * ‖ξ‖ ^ 2 := by
    simp [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right, inner_smul_left, real_inner_comm ξ v] <;> ring
  calc
    cube_rayQuadratic v ξ (t : ℂ) =
        ((‖v‖ ^ 2 + 2 * t * ⟪v, ξ⟫_ℝ + t ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      simp [cube_rayQuadratic]
    _ = (‖v + t • ξ‖ : ℂ) ^ 2 := by
      rw [← hn, Complex.ofReal_pow]

private theorem cube_rayQuadratic_differentiable (v ξ : Space3) :
    Differentiable ℂ (cube_rayQuadratic v ξ) := by
  unfold cube_rayQuadratic
  fun_prop

/-- On the radius-four disc, the quadratic stays close to its positive constant term. -/
private theorem cube_rayQuadratic_bound
    (v ξ : Space3) (s : ℂ)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    ‖cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2‖ ≤
      (9 / 16 : ℝ) * ‖v‖ ^ 2 := by
  have hi : |⟪v, ξ⟫_ℝ| ≤ ‖v‖ * ‖ξ‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) v ξ)
  have hsmall : 0 ≤ ‖v‖ - 16 * ‖ξ‖ := by
    linarith
  have hlinear :
      2 * ‖s‖ * |⟪v, ξ⟫_ℝ| ≤ 8 * ‖v‖ * ‖ξ‖ := by
    calc
      2 * ‖s‖ * |⟪v, ξ⟫_ℝ| ≤
          (2 * 4) * (‖v‖ * ‖ξ‖) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hs (by norm_num))
          hi (abs_nonneg _) (by norm_num)
      _ = 8 * ‖v‖ * ‖ξ‖ := by ring
  have hs2 : ‖s‖ ^ 2 ≤ 16 := by
    have hprod :
        0 ≤ (4 - ‖s‖) * (4 + ‖s‖) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hquadratic :
      ‖s‖ ^ 2 * ‖ξ‖ ^ 2 ≤ 16 * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
  have hcross :
      8 * ‖v‖ * ‖ξ‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg v) hsmall]
  have hsmall_sq :
      16 * ‖ξ‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖v‖ ^ 2 := by
    have hprod :
        0 ≤ (‖v‖ - 16 * ‖ξ‖) * (‖v‖ + 16 * ‖ξ‖) :=
      mul_nonneg hsmall (by positivity)
    nlinarith
  have hq :
      cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2 =
        2 * s * (⟪v, ξ⟫_ℝ : ℂ) +
          s ^ 2 * (‖ξ‖ : ℂ) ^ 2 := by
    unfold cube_rayQuadratic
    ring
  rw [hq]
  calc
    ‖2 * s * (⟪v, ξ⟫_ℝ : ℂ) + s ^ 2 * (‖ξ‖ : ℂ) ^ 2‖ ≤
        ‖2 * s * (⟪v, ξ⟫_ℝ : ℂ)‖ +
          ‖s ^ 2 * (‖ξ‖ : ℂ) ^ 2‖ :=
      norm_add_le _ _
    _ = 2 * ‖s‖ * |⟪v, ξ⟫_ℝ| +
          ‖s‖ ^ 2 * ‖ξ‖ ^ 2 := by
      simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 8 * ‖v‖ * ‖ξ‖ + 16 * ‖ξ‖ ^ 2 :=
      add_le_add hlinear hquadratic
    _ ≤ (9 / 16 : ℝ) * ‖v‖ ^ 2 := by
      nlinarith [hcross, hsmall_sq]

/-- In particular, the entire radius-four disc maps into a right half-plane. -/
private theorem cube_rayQuadratic_re_lower
    (v ξ : Space3) (s : ℂ)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    (7 / 16 : ℝ) * ‖v‖ ^ 2 ≤ (cube_rayQuadratic v ξ s).re := by
  have hb := cube_rayQuadratic_bound v ξ s hξ hs
  have hre :
      ‖v‖ ^ 2 - (cube_rayQuadratic v ξ s).re ≤
        ‖cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2‖ := by
    calc
      ‖v‖ ^ 2 - (cube_rayQuadratic v ξ s).re =
          ((‖v‖ : ℂ) ^ 2 - cube_rayQuadratic v ξ s).re := by
        simp [pow_two]
      _ ≤ ‖(‖v‖ : ℂ) ^ 2 - cube_rayQuadratic v ξ s‖ :=
        Complex.re_le_norm _
      _ = ‖cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2‖ :=
        norm_sub_rev _ _
  linarith

private theorem cube_rayQuadratic_re_pos
    (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    0 < (cube_rayQuadratic v ξ s).re := by
  have hl := cube_rayQuadratic_re_lower v ξ s hξ hs
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith [sq_pos_of_pos hvpos]

private theorem cube_rayQuadratic_ne_zero
    (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    cube_rayQuadratic v ξ s ≠ 0 := by
  intro hq
  have hp := cube_rayQuadratic_re_pos v ξ s hv hξ hs
  rw [hq] at hp
  norm_num at hp

private theorem cube_rayQuadratic_norm_lower
    (v ξ : Space3) (s : ℂ)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    (7 / 16 : ℝ) * ‖v‖ ^ 2 ≤ ‖cube_rayQuadratic v ξ s‖ := by
  exact (cube_rayQuadratic_re_lower v ξ s hξ hs).trans
    (Complex.re_le_norm _)

private theorem cube_rayQuadratic_norm_upper
    (v ξ : Space3) (s : ℂ)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    ‖cube_rayQuadratic v ξ s‖ ≤ (25 / 16 : ℝ) * ‖v‖ ^ 2 := by
  have hb := cube_rayQuadratic_bound v ξ s hξ hs
  calc
    ‖cube_rayQuadratic v ξ s‖ =
        ‖(cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2) +
          (‖v‖ : ℂ) ^ 2‖ := by
      congr 1
      ring
    _ ≤ ‖cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2‖ +
          ‖(‖v‖ : ℂ) ^ 2‖ :=
      norm_add_le _ _
    _ = ‖cube_rayQuadratic v ξ s - (‖v‖ : ℂ) ^ 2‖ +
          ‖v‖ ^ 2 := by
      simp [norm_pow]
    _ ≤ (25 / 16 : ℝ) * ‖v‖ ^ 2 := by
      linarith

/-- The principal square root is available throughout the radius-four disc. -/
private theorem cube_rayQuadratic_mem_slitPlane
    (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    cube_rayQuadratic v ξ s ∈ Complex.slitPlane := by
  exact Complex.mem_slitPlane_iff.mpr
    (Or.inl (cube_rayQuadratic_re_pos v ξ s hv hξ hs))

/-- The complex radial coordinate along a spatial ray. -/
private def cube_raySqrt (v ξ : Space3) (s : ℂ) : ℂ :=
  Complex.sqrt (cube_rayQuadratic v ξ s)

private theorem cube_raySqrt_sq (v ξ : Space3) (s : ℂ) :
    cube_raySqrt v ξ s ^ 2 = cube_rayQuadratic v ξ s := by
  unfold cube_raySqrt
  by_cases hq : cube_rayQuadratic v ξ s = 0
  · simp [hq]
  · rw [sqrt_eq_exp hq, pow_two, ← Complex.exp_add]
    have hlog :
        Complex.log (cube_rayQuadratic v ξ s) / 2 +
          Complex.log (cube_rayQuadratic v ξ s) / 2 =
            Complex.log (cube_rayQuadratic v ξ s) := by
      ring
    rw [hlog, Complex.exp_log hq]

/-- The principal square root selects the nonnegative root of a real square. -/
private theorem cube_sqrt_ofReal_sq (a : ℝ) (ha : 0 ≤ a) :
    Complex.sqrt ((a : ℂ) ^ 2) = (a : ℂ) := by
  rw [← Complex.ofReal_pow, Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg a), Complex.ofReal_re, Complex.ofReal_im,
    sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero]
  rw [show (a ^ 2 + a ^ 2) / 2 = a ^ 2 by ring, Real.sqrt_sq ha]

/-- On a real ray, the chosen complex radial coordinate is the spatial norm. -/
private theorem cube_raySqrt_ofReal
    (v ξ : Space3) (t : ℝ) :
    cube_raySqrt v ξ (t : ℂ) = (‖v + t • ξ‖ : ℂ) := by
  unfold cube_raySqrt
  rw [cube_rayQuadratic_ofReal]
  exact cube_sqrt_ofReal_sq _ (norm_nonneg _)

private theorem cube_raySqrt_ne_zero
    (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    cube_raySqrt v ξ s ≠ 0 := by
  intro hz
  apply cube_rayQuadratic_ne_zero v ξ s hv hξ hs
  calc
    cube_rayQuadratic v ξ s = cube_raySqrt v ξ s ^ 2 :=
      (cube_raySqrt_sq v ξ s).symm
    _ = 0 := by simp [hz]

/-- Bounds sufficient to control both the exponential and its denominator. -/
private theorem cube_raySqrt_norm_bounds
    (v ξ : Space3) (s : ℂ)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    ‖v‖ / 2 ≤ ‖cube_raySqrt v ξ s‖ ∧
      ‖cube_raySqrt v ξ s‖ ≤ 2 * ‖v‖ := by
  have hsq :
      ‖cube_raySqrt v ξ s‖ ^ 2 = ‖cube_rayQuadratic v ξ s‖ := by
    rw [← norm_pow, cube_raySqrt_sq]
  have hlo := cube_rayQuadratic_norm_lower v ξ s hξ hs
  have hup := cube_rayQuadratic_norm_upper v ξ s hξ hs
  constructor
  · by_contra hn
    have hlt : ‖cube_raySqrt v ξ s‖ < ‖v‖ / 2 :=
      lt_of_not_ge hn
    have hvpos : 0 < ‖v‖ := by
      linarith [norm_nonneg (cube_raySqrt v ξ s)]
    have hprod :
        0 < (‖v‖ / 2 - ‖cube_raySqrt v ξ s‖) *
          (‖v‖ / 2 + ‖cube_raySqrt v ξ s‖) :=
      mul_pos (by linarith) (by positivity)
    nlinarith [sq_nonneg ‖v‖]
  · by_contra hn
    have hlt : 2 * ‖v‖ < ‖cube_raySqrt v ξ s‖ :=
      lt_of_not_ge hn
    have hrootpos : 0 < ‖cube_raySqrt v ξ s‖ := by
      linarith [norm_nonneg v]
    have hprod :
        0 < (‖cube_raySqrt v ξ s‖ - 2 * ‖v‖) *
          (‖cube_raySqrt v ξ s‖ + 2 * ‖v‖) :=
      mul_pos (by linarith) (by positivity)
    nlinarith [sq_nonneg ‖v‖]

private theorem cube_raySqrt_differentiableAt
    (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    DifferentiableAt ℂ (cube_raySqrt v ξ) s := by
  unfold cube_raySqrt
  exact
    (Complex.differentiableAt_sqrt
      (cube_rayQuadratic_mem_slitPlane v ξ s hv hξ hs)).comp s
      ((cube_rayQuadratic_differentiable v ξ) s)

/-- The scalar outgoing kernel extended to a complex ray parameter. -/
private def cube_rayOutgoing (k : ℝ) (v ξ : Space3) (s : ℂ) : ℂ :=
  cexp (I * (k : ℂ) * cube_raySqrt v ξ s) / cube_raySqrt v ξ s

/-- The complex-ray extension agrees with the original kernel on real rays. -/
private theorem cube_rayOutgoing_ofReal
    (k : ℝ) (v ξ : Space3) (t : ℝ) :
    cube_rayOutgoing k v ξ (t : ℂ) = outgoing k (v + t • ξ) := by
  unfold cube_rayOutgoing
  rw [cube_raySqrt_ofReal]
  rfl

private theorem cube_rayOutgoing_differentiableAt
    (k : ℝ) (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    DifferentiableAt ℂ (cube_rayOutgoing k v ξ) s := by
  have hroot := cube_raySqrt_differentiableAt v ξ s hv hξ hs
  have hne := cube_raySqrt_ne_zero v ξ s hv hξ hs
  have hnum : DifferentiableAt ℂ
      (fun t : ℂ => cexp (I * (k : ℂ) * cube_raySqrt v ξ t)) s := by
    have harg : DifferentiableAt ℂ
        (fun t : ℂ => I * (k : ℂ) * cube_raySqrt v ξ t) s := by
      fun_prop
    exact Complex.differentiable_exp.differentiableAt.comp s harg
  exact hnum.div hroot hne

private theorem cube_rayOutgoing_differentiableOn
    (k : ℝ) (v ξ : Space3) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) :
    DifferentiableOn ℂ (cube_rayOutgoing k v ξ)
      (Metric.closedBall (0 : ℂ) 4) := by
  intro s hs
  have hs' : ‖s‖ ≤ 4 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hs
  exact
    (cube_rayOutgoing_differentiableAt k v ξ s hv hξ hs').differentiableWithinAt

/-- The scalar complex-ray bound used in the Cauchy estimates. -/
private theorem cube_rayOutgoing_bound
    (k : ℝ) (v ξ : Space3) (s : ℂ) (hv : v ≠ 0)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    ‖cube_rayOutgoing k v ξ s‖ ≤
      2 * Real.exp (2 * |k| * ‖v‖) / ‖v‖ := by
  have hb := cube_raySqrt_norm_bounds v ξ s hξ hs
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnum :
      ‖cexp (I * (k : ℂ) * cube_raySqrt v ξ s)‖ ≤
        Real.exp (2 * |k| * ‖v‖) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (I * (k : ℂ) * cube_raySqrt v ξ s).re ≤
          ‖I * (k : ℂ) * cube_raySqrt v ξ s‖ :=
        Complex.re_le_norm _
      _ = |k| * ‖cube_raySqrt v ξ s‖ := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |k| * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left hb.2 (abs_nonneg k)
      _ = 2 * |k| * ‖v‖ := by ring
  change
    ‖cexp (I * (k : ℂ) * cube_raySqrt v ξ s) /
      cube_raySqrt v ξ s‖ ≤ _
  rw [norm_div]
  calc
    ‖cexp (I * (k : ℂ) * cube_raySqrt v ξ s)‖ /
        ‖cube_raySqrt v ξ s‖ ≤
        Real.exp (2 * |k| * ‖v‖) / ‖cube_raySqrt v ξ s‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ Real.exp (2 * |k| * ‖v‖) / (‖v‖ / 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hb.1
    _ = 2 * Real.exp (2 * |k| * ‖v‖) / ‖v‖ := by
      field_simp [ne_of_gt hvpos] <;> ring

/-- The complex-ray bound is uniform over the separated, bounded source region. -/
private theorem cube_rayOutgoing_uniform_bound
    (k : ℝ) (v ξ : Space3) (s : ℂ) (r R : ℝ)
    (hr : 0 < r) (hsep : 16 * r ≤ ‖v‖) (hR : ‖v‖ ≤ R)
    (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    ‖cube_rayOutgoing k v ξ s‖ ≤
      Real.exp (2 * |k| * R) / (8 * r) := by
  have hvpos : 0 < ‖v‖ :=
    lt_of_lt_of_le (by positivity : 0 < 16 * r) hsep
  have he :
      Real.exp (2 * |k| * ‖v‖) ≤ Real.exp (2 * |k| * R) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  calc
    ‖cube_rayOutgoing k v ξ s‖ ≤
        2 * Real.exp (2 * |k| * ‖v‖) / ‖v‖ :=
      cube_rayOutgoing_bound k v ξ s (norm_pos_iff.mp hvpos) hξ hs
    _ ≤ 2 * Real.exp (2 * |k| * R) / ‖v‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg v)
    _ ≤ 2 * Real.exp (2 * |k| * R) / (16 * r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsep
    _ = Real.exp (2 * |k| * R) / (8 * r) := by
      field_simp [ne_of_gt hr] <;> ring

/-- The free jet indices: the third coordinate has exponent zero or one. -/
private abbrev CubeJetIndex (J : ℕ) :=
  {a : Fin (J + 1) × Fin (J + 1) × Fin 2 //
    (a.1 : ℕ) + (a.2.1 : ℕ) + (a.2.2 : ℕ) ≤ J}

/-- Reflection in an interval of natural-number indices. -/
private def cube_reflectIndex (J : ℕ) (a : Fin (J + 1)) : Fin (J + 1) :=
  ⟨J - (a : ℕ), by omega⟩

@[simp] private theorem cube_reflectIndex_reflectIndex
    (J : ℕ) (a : Fin (J + 1)) :
    cube_reflectIndex J (cube_reflectIndex J a) = a := by
  apply Fin.ext
  have ha := a.isLt
  dsimp [cube_reflectIndex]
  omega

/--
Split the square into two triangles. The lower triangle has third exponent zero;
reflection of the upper triangle has third exponent one.
-/
private def cube_jetIndexEquiv (J : ℕ) :
    (Fin (J + 1) × Fin (J + 1)) ≃ CubeJetIndex J where
  toFun a :=
    if h : (a.1 : ℕ) + (a.2 : ℕ) ≤ J then
      ⟨(a.1, a.2, 0), by simpa using h⟩
    else
      ⟨(cube_reflectIndex J a.1, cube_reflectIndex J a.2, 1), by
        have ha := a.1.isLt
        have hb := a.2.isLt
        dsimp [cube_reflectIndex]
        omega⟩
  invFun a :=
    if a.val.2.2 = 0 then
      (a.val.1, a.val.2.1)
    else
      (cube_reflectIndex J a.val.1, cube_reflectIndex J a.val.2.1)
  left_inv := by
    rintro ⟨p, q⟩
    by_cases h : (p : ℕ) + (q : ℕ) ≤ J
    · simp [h]
    · simp [h]
  right_inv := by
    rintro ⟨⟨p, q, e⟩, hdeg⟩
    have hp := p.isLt
    have hq := q.isLt
    fin_cases e
    · have hpq : (p : ℕ) + (q : ℕ) ≤ J := by
        simpa using hdeg
      apply Subtype.ext
      simp [hpq]
    · change (p : ℕ) + (q : ℕ) + 1 ≤ J at hdeg
      have hpq :
          ¬ ((cube_reflectIndex J p : ℕ) +
            (cube_reflectIndex J q : ℕ) ≤ J) := by
        dsimp [cube_reflectIndex]
        omega
      apply Subtype.ext
      simp [hpq]

/-- The exact number of free jet coefficients is the required square. -/
private theorem cube_jetIndex_card (J : ℕ) :
    Fintype.card (CubeJetIndex J) = (J + 1) ^ 2 := by
  calc
    Fintype.card (CubeJetIndex J) =
        Fintype.card (Fin (J + 1) × Fin (J + 1)) :=
      Fintype.card_congr ((cube_jetIndexEquiv J).symm)
    _ = (J + 1) ^ 2 := by
      simp [pow_two]

/--
The Helmholtz recurrence determines every derivative of total order at most `J`
from derivatives whose third-coordinate order is at most one.
-/
private theorem cube_helmholtzJet_ext
    (k : ℝ) (J : ℕ) (a b : ℕ → ℕ → ℕ → ℂ)
    (ha : ∀ p q s : ℕ, p + q + s + 2 ≤ J →
      a p q (s + 2) =
        -a (p + 2) q s - a p (q + 2) s - (k : ℂ) ^ 2 * a p q s)
    (hb : ∀ p q s : ℕ, p + q + s + 2 ≤ J →
      b p q (s + 2) =
        -b (p + 2) q s - b p (q + 2) s - (k : ℂ) ^ 2 * b p q s)
    (hfree : ∀ p q s : ℕ, p + q + s ≤ J → s ≤ 1 →
      a p q s = b p q s) :
    ∀ p q s : ℕ, p + q + s ≤ J → a p q s = b p q s := by
  have H : ∀ s p q : ℕ, p + q + s ≤ J → a p q s = b p q s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro p q hdeg
      by_cases hs : s ≤ 1
      · exact hfree p q s hdeg hs
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t + 2 := by
          exact ⟨s - 2, by omega⟩
        have h₁ : a (p + 2) q t = b (p + 2) q t :=
          ih t (by omega) (p + 2) q (by omega)
        have h₂ : a p (q + 2) t = b p (q + 2) t :=
          ih t (by omega) p (q + 2) (by omega)
        have h₃ : a p q t = b p q t :=
          ih t (by omega) p q (by omega)
        rw [ha p q t (by omega), hb p q t (by omega), h₁, h₂, h₃]
  intro p q s hdeg
  exact H s p q hdeg

/--
Truncated derivative arrays satisfying the Helmholtz recurrence.
The entries are derivatives, rather than factorial-normalized Taylor coefficients.
-/
private def cube_helmholtzJets (k : ℝ) (J : ℕ) :
    Submodule ℂ (ℕ → ℕ → ℕ → ℂ) where
  carrier := {a |
    (∀ p q s : ℕ, J < p + q + s → a p q s = 0) ∧
    (∀ p q s : ℕ, p + q + s + 2 ≤ J →
      a p q (s + 2) =
        -a (p + 2) q s - a p (q + 2) s - (k : ℂ) ^ 2 * a p q s)}
  zero_mem' := by
    constructor
    · intro p q s hs
      rfl
    · intro p q s hs
      simp
  add_mem' := by
    intro a b ha hb
    constructor
    · intro p q s hs
      change a p q s + b p q s = 0
      rw [ha.1 p q s hs, hb.1 p q s hs]
      simp
    · intro p q s hs
      change a p q (s + 2) + b p q (s + 2) =
        -(a (p + 2) q s + b (p + 2) q s) -
          (a p (q + 2) s + b p (q + 2) s) -
          (k : ℂ) ^ 2 * (a p q s + b p q s)
      rw [ha.2 p q s hs, hb.2 p q s hs]
      ring
  smul_mem' := by
    intro c a ha
    constructor
    · intro p q s hs
      change c * a p q s = 0
      rw [ha.1 p q s hs]
      simp
    · intro p q s hs
      change c * a p q (s + 2) =
        -(c * a (p + 2) q s) - c * a p (q + 2) s -
          (k : ℂ) ^ 2 * (c * a p q s)
      rw [ha.2 p q s hs]
      ring

/-- Restriction of a Helmholtz jet to its free derivative entries. -/
private def cube_helmholtzJetRestriction (k : ℝ) (J : ℕ) :
    cube_helmholtzJets k J →ₗ[ℂ] (CubeJetIndex J → ℂ) where
  toFun a i :=
    a.val (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ)
  map_add' := by
    intro a b
    rfl
  map_smul' := by
    intro c a
    rfl

/--
Restriction is injective, giving the algebraic reduction to `(J + 1)²`
free derivative entries.
-/
private theorem cube_helmholtzJetRestriction_injective (k : ℝ) (J : ℕ) :
    Function.Injective (cube_helmholtzJetRestriction k J) := by
  intro a b hab
  have hfree : ∀ p q s : ℕ, p + q + s ≤ J → s ≤ 1 →
      a.val p q s = b.val p q s := by
    intro p q s hdeg hs
    let i : CubeJetIndex J :=
      ⟨(⟨p, by omega⟩, ⟨q, by omega⟩, ⟨s, by omega⟩), by
        exact hdeg⟩
    have hi := congrFun hab i
    change a.val p q s = b.val p q s at hi
    exact hi
  have heq := cube_helmholtzJet_ext k J a.val b.val
    a.property.2 b.property.2 hfree
  apply Subtype.ext
  funext p q s
  by_cases hdeg : p + q + s ≤ J
  · exact heq p q s hdeg
  · rw [a.property.1 p q s (by omega), b.property.1 p q s (by omega)]

/-- The singular-number conclusion follows from rank-controlled geometric approximants. -/
private theorem cube_snum_of_rank_approximants
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F)
    (happrox : ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      ∃ A : E →L[ℂ] F,
        LinearMap.rank (A : E →ₗ[ℂ] F) ≤ (((J + 1) ^ 2 : ℕ) : Cardinal) ∧
        ‖T - A‖ ≤ C / (4 : ℝ) ^ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, snum T ((J + 1) ^ 2) ≤ C / 2 ^ J := by
  rcases happrox with ⟨C, hC, happrox⟩
  refine ⟨C, hC, ?_⟩
  intro J
  have hpow : (2 : ℝ) ^ J ≤ (4 : ℝ) ^ J := by
    induction J with
    | zero =>
        norm_num
    | succ J ih =>
        rw [pow_succ, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) J]
  rcases happrox J with ⟨A, hA, herr⟩
  calc
    snum T ((J + 1) ^ 2) ≤ ‖T - A‖ :=
      snum_le_of_rank T A ((J + 1) ^ 2) hA
    _ ≤ C / (4 : ℝ) ^ J := herr
    _ ≤ C / 2 ^ J :=
      div_le_div_of_nonneg_left hC.le (by positivity) hpow

/-! ### Smooth functions on the punctured space and their directional derivatives -/

open scoped ContDiff in
/-- Functions smooth away from the origin, normalized to vanish at the origin. -/
private def cube_smooth : Submodule ℂ (Space3 → ℂ) where
  carrier := {f | (∀ z : Space3, z ≠ 0 → ContDiffAt ℝ ∞ f z) ∧ f 0 = 0}
  zero_mem' := ⟨fun _ _ => contDiffAt_const, rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun z hz => (ha.1 z hz).add (hb.1 z hz), by simp [ha.2, hb.2]⟩
  smul_mem' := fun c a ha =>
    ⟨fun z hz => (ha.1 z hz).const_smul c, by simp [ha.2]⟩

/-- The directional derivative, set to zero at the origin. -/
private def cube_dirFun (ξ : Space3) (f : Space3 → ℂ) (z : Space3) : ℂ :=
  open Classical in if z = 0 then 0 else fderiv ℝ f z ξ

private theorem cube_dirFun_zero (ξ : Space3) (f : Space3 → ℂ) :
    cube_dirFun ξ f 0 = 0 := by
  simp [cube_dirFun]

private theorem cube_dirFun_of_ne (ξ : Space3) (f : Space3 → ℂ) {z : Space3} (hz : z ≠ 0) :
    cube_dirFun ξ f z = fderiv ℝ f z ξ := by
  simp [cube_dirFun, hz]

private theorem cube_dirFun_eventuallyEq (ξ : Space3) (f : Space3 → ℂ) {z : Space3}
    (hz : z ≠ 0) :
    cube_dirFun ξ f =ᶠ[nhds z] fun y => fderiv ℝ f y ξ := by
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  exact cube_dirFun_of_ne ξ f hy

private theorem cube_smooth_differentiableAt (f : cube_smooth) {z : Space3} (hz : z ≠ 0) :
    DifferentiableAt ℝ (f : Space3 → ℂ) z :=
  (f.2.1 z hz).differentiableAt (by simp)

private theorem cube_dirFun_mem (ξ : Space3) {f : Space3 → ℂ} (hf : f ∈ cube_smooth) :
    cube_dirFun ξ f ∈ cube_smooth := by
  refine ⟨fun z hz => ?_, cube_dirFun_zero ξ f⟩
  refine ContDiffAt.congr_of_eventuallyEq ?_ (cube_dirFun_eventuallyEq ξ f hz)
  exact ((hf.1 z hz).fderiv_right (by simp)).clm_apply contDiffAt_const

/-- The directional derivative as a linear operator on the smooth functions. -/
private def cube_dir (ξ : Space3) : Module.End ℂ cube_smooth where
  toFun f := ⟨cube_dirFun ξ f, cube_dirFun_mem ξ f.2⟩
  map_add' f g := by
    refine Subtype.ext (funext fun z => ?_)
    change cube_dirFun ξ ((f : Space3 → ℂ) + (g : Space3 → ℂ)) z =
      cube_dirFun ξ f z + cube_dirFun ξ g z
    by_cases hz : z = 0
    · simp [hz, cube_dirFun_zero]
    · rw [cube_dirFun_of_ne _ _ hz, cube_dirFun_of_ne _ _ hz, cube_dirFun_of_ne _ _ hz,
        fderiv_add (cube_smooth_differentiableAt f hz) (cube_smooth_differentiableAt g hz)]
      rfl
  map_smul' c f := by
    refine Subtype.ext (funext fun z => ?_)
    change cube_dirFun ξ (c • (f : Space3 → ℂ)) z = c • cube_dirFun ξ f z
    by_cases hz : z = 0
    · simp [hz, cube_dirFun_zero]
    · rw [cube_dirFun_of_ne _ _ hz, cube_dirFun_of_ne _ _ hz,
        fderiv_const_smul (cube_smooth_differentiableAt f hz) c]
      rfl

private theorem cube_dir_apply (ξ : Space3) (f : cube_smooth) {z : Space3} (hz : z ≠ 0) :
    (cube_dir ξ f : Space3 → ℂ) z = fderiv ℝ (f : Space3 → ℂ) z ξ :=
  cube_dirFun_of_ne ξ f hz

private theorem cube_dir_dir_apply (ξ η : Space3) (f : cube_smooth) {z : Space3} (hz : z ≠ 0) :
    (cube_dir ξ (cube_dir η f) : Space3 → ℂ) z =
      fderiv ℝ (fderiv ℝ (f : Space3 → ℂ)) z ξ η := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : Space3 → ℂ)) z :=
    ((f.2.1 z hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  rw [cube_dir_apply ξ _ hz]
  have he : ((cube_dir η f : cube_smooth) : Space3 → ℂ) =ᶠ[nhds z]
      fun y => fderiv ℝ (f : Space3 → ℂ) y η := cube_dirFun_eventuallyEq η f hz
  rw [he.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- Directional derivatives of smooth functions commute. -/
private theorem cube_dir_commute (ξ η : Space3) : Commute (cube_dir ξ) (cube_dir η) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun z => ?_)
  change (cube_dir ξ (cube_dir η f) : Space3 → ℂ) z = (cube_dir η (cube_dir ξ f) : Space3 → ℂ) z
  by_cases hz : z = 0
  · rw [hz]
    exact (cube_dirFun_zero _ _).trans (cube_dirFun_zero _ _).symm
  rw [cube_dir_dir_apply ξ η f hz, cube_dir_dir_apply η ξ f hz]
  exact ((f.2.1 z hz).isSymmSndFDerivAt (by simp)).eq ξ η

/-- The derivative along a coordinate axis. -/
private def cube_partial (i : Fin 3) : Module.End ℂ cube_smooth :=
  cube_dir (EuclideanSpace.single i 1)

private theorem cube_partial_commute (i j : Fin 3) :
    Commute (cube_partial i) (cube_partial j) :=
  cube_dir_commute _ _

/-- A directional derivative is the corresponding combination of partial derivatives. -/
private theorem cube_dir_eq_partial (ξ : Space3) :
    cube_dir ξ = (ξ 0 : ℂ) • cube_partial 0 +
      ((ξ 1 : ℂ) • cube_partial 1 + (ξ 2 : ℂ) • cube_partial 2) := by
  have hξ : ξ = ξ 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (ξ 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ξ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp
  refine LinearMap.ext fun f => Subtype.ext (funext fun z => ?_)
  change (cube_dir ξ f : Space3 → ℂ) z =
    (ξ 0 : ℂ) * (cube_partial 0 f : Space3 → ℂ) z +
      ((ξ 1 : ℂ) * (cube_partial 1 f : Space3 → ℂ) z +
        (ξ 2 : ℂ) * (cube_partial 2 f : Space3 → ℂ) z)
  by_cases hz : z = 0
  · have h0 : ∀ η : Space3, (cube_dir η f : Space3 → ℂ) 0 = 0 :=
      fun η => cube_dirFun_zero _ _
    simp [hz, h0, cube_partial]
  · unfold cube_partial
    rw [cube_dir_apply _ _ hz, cube_dir_apply _ _ hz, cube_dir_apply _ _ hz,
      cube_dir_apply _ _ hz]
    conv_lhs => rw [hξ]
    simp only [map_add, map_smul, Complex.real_smul]

/-! ### Taylor coefficients along rays -/

/-- The iterated derivative of a complex extension along a ray is an iterated directional derivative. -/
private theorem cube_ray_iteratedDeriv (H : cube_smooth) (v ξ : Space3) (F : ℂ → ℂ)
    (hne : ∀ t : ℝ, |t| < 4 → v + t • ξ ≠ 0)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 4))
    (hFH : ∀ t : ℝ, |t| < 4 → F t = (H : Space3 → ℂ) (v + t • ξ)) (n : ℕ) :
    ∀ t : ℝ, |t| < 4 →
      iteratedDeriv n F t = (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) (v + t • ξ) := by
  induction n with
  | zero => simpa using hFH
  | succ n ih =>
    intro t ht
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
      simpa [Complex.norm_real] using ht
    have hd : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      refine DifferentiableAt.hasDerivAt ?_
      have ha : AnalyticAt ℂ F t := hF.analyticAt (Metric.isOpen_ball.mem_nhds hmem)
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv n).differentiableAt
    have h1 : HasDerivAt (fun u : ℝ => iteratedDeriv n F u) (iteratedDeriv (n + 1) F t) t :=
      hd.comp_ofReal
    have h2 : HasDerivAt
        (fun u : ℝ => (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) (v + u • ξ))
        (fderiv ℝ (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) (v + t • ξ) ξ) t := by
      have hdiff := cube_smooth_differentiableAt ((cube_dir ξ ^ n) H) (hne t ht)
      have hline : HasDerivAt (fun u : ℝ => v + u • ξ) ξ t := by
        simpa using ((hasDerivAt_id t).smul_const ξ).const_add v
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
    have h3 : (fun u : ℝ => iteratedDeriv n F u) =ᶠ[nhds t]
        fun u : ℝ => (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) (v + u • ξ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
      exact ih u hu
    rw [h1.unique (h2.congr_of_eventuallyEq h3), pow_succ', Module.End.mul_apply,
      cube_dir_apply _ _ (hne t ht)]

/-- The Taylor sums along a ray approximate the kernel with geometric precision. -/
private theorem cube_ray_taylor_error (H : cube_smooth) (v ξ : Space3) (F : ℂ → ℂ) (C : ℝ)
    (hne : ∀ t : ℝ, |t| < 4 → v + t • ξ ≠ 0)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 4))
    (hC : ∀ s ∈ Metric.closedBall (0 : ℂ) 4, ‖F s‖ ≤ C)
    (hFH : ∀ t : ℝ, |t| < 4 → F t = (H : Space3 → ℂ) (v + t • ξ)) (J : ℕ) :
    ‖(H : Space3 → ℂ) (v + ξ) -
      ∑ n ∈ Finset.range (J + 1), ((n.factorial : ℂ)⁻¹ *
        (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) v)‖ ≤ C / (4 : ℝ) ^ J := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hball : DifferentiableOn ℂ F (Metric.ball 0 4) := hF.mono Metric.ball_subset_closedBall
  have hone : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by simp
  have hs := Complex.hasSum_taylorSeries_on_ball hball hone
  have hterm : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n • iteratedDeriv n F 0 =
      (n.factorial : ℂ)⁻¹ * (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) v := by
    intro n
    have := cube_ray_iteratedDeriv H v ξ F hne hball hFH n 0 (by simp)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    simp [this]
  have hval : F 1 = (H : Space3 → ℂ) (v + ξ) := by
    simpa using hFH 1 (by norm_num)
  simp only [hterm, hval] at hs
  have hbound : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ *
      (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) v‖ ≤ C * (1 / 4 : ℝ) ^ n := by
    intro n
    have hcl : DiffContOnCl ℂ F (Metric.ball 0 4) := by
      refine DifferentiableOn.diffContOnCl ?_
      rwa [closure_ball (0 : ℂ) (by norm_num)]
    have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0 : ℝ) < 4) hcl (fun z hz => hC z (Metric.sphere_subset_closedBall hz))
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [← hterm n]
    simp only [sub_zero, one_pow, one_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
      norm_one, one_mul]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n F 0‖ ≤
        (n.factorial : ℝ)⁻¹ * (n.factorial * C / 4 ^ n) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (1 / 4 : ℝ) ^ n := by
          rw [one_div, inv_pow]
          field_simp
  have hfin := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) hbound hs (J + 1)
  rw [norm_sub_rev]
  refine hfin.trans ?_
  rw [one_div, inv_pow, pow_succ, div_eq_mul_inv C]
  have h4 : (0 : ℝ) ≤ C * ((4 : ℝ) ^ J)⁻¹ := by positivity
  have h5 : C * ((4 : ℝ) ^ J * 4)⁻¹ / (1 - 4⁻¹) = C * ((4 : ℝ) ^ J)⁻¹ / 3 := by
    rw [mul_inv]
    ring
  rw [h5]
  linarith

/-! ### The Taylor sum as a functional of the jet -/

/-- The mixed partial derivative with exponents `p`, `q`, `s`. -/
private def cube_mixed (p q s : ℕ) : Module.End ℂ cube_smooth :=
  cube_partial 0 ^ p * (cube_partial 1 ^ q * cube_partial 2 ^ s)

/-- The Taylor sum of order `J`, as a linear functional of the array of derivatives. -/
private def cube_taylorFunctional (J : ℕ) (ξ : Space3) : (ℕ → ℕ → ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun a := ∑ n ∈ Finset.range (J + 1), (n.factorial : ℂ)⁻¹ *
    ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ Finset.HasAntidiagonal.antidiagonal m.2,
      ((n.choose m.1 : ℂ) * (ξ 0 : ℂ) ^ m.1 *
        ((m.2.choose l.1 : ℂ) * (ξ 1 : ℂ) ^ l.1 * (ξ 2 : ℂ) ^ l.2)) * a m.1 l.1 l.2
  map_add' a b := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring

/-- For a fixed array the Taylor sum is continuous in the increment. -/
private theorem cube_taylorFunctional_continuous (J : ℕ) (a : ℕ → ℕ → ℕ → ℂ) :
    Continuous fun ξ : Space3 => cube_taylorFunctional J ξ a := by
  change Continuous fun ξ : Space3 => ∑ n ∈ Finset.range (J + 1), (n.factorial : ℂ)⁻¹ *
    ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ Finset.HasAntidiagonal.antidiagonal m.2,
      ((n.choose m.1 : ℂ) * (ξ 0 : ℂ) ^ m.1 *
        ((m.2.choose l.1 : ℂ) * (ξ 1 : ℂ) ^ l.1 * (ξ 2 : ℂ) ^ l.2)) * a m.1 l.1 l.2
  have hc : ∀ i : Fin 3, Continuous fun ξ : Space3 => (ξ i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  refine continuous_finset_sum _ fun n _ => continuous_const.mul ?_
  refine continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun l _ => ?_
  fun_prop

/-- The binomial expansion of a power of a combination of two commuting elements. -/
private theorem cube_smul_add_pow {A : Type*} [Ring A] [Module ℂ A] [SMulCommClass ℂ A A]
    [IsScalarTower ℂ A A] (X Y : A)
    (hXY : Commute X Y) (x : ℂ) (n : ℕ) :
    (x • X + Y) ^ n =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ((n.choose m.1 : ℂ) * x ^ m.1) • (X ^ m.1 * Y ^ m.2) := by
  rw [(hXY.smul_left x).add_pow']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_pow, smul_mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul]

/-- The multinomial expansion of the iterated directional derivative. -/
private theorem cube_dir_pow (ξ : Space3) (n : ℕ) :
    cube_dir ξ ^ n =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ Finset.HasAntidiagonal.antidiagonal m.2,
        ((n.choose m.1 : ℂ) * (ξ 0 : ℂ) ^ m.1 *
          ((m.2.choose l.1 : ℂ) * (ξ 1 : ℂ) ^ l.1 * (ξ 2 : ℂ) ^ l.2)) •
            cube_mixed m.1 l.1 l.2 := by
  have h12 : Commute (cube_partial 1) ((ξ 2 : ℂ) • cube_partial 2) :=
    (cube_partial_commute 1 2).smul_right _
  have h0 : Commute (cube_partial 0)
      ((ξ 1 : ℂ) • cube_partial 1 + (ξ 2 : ℂ) • cube_partial 2) :=
    ((cube_partial_commute 0 1).smul_right _).add_right
      ((cube_partial_commute 0 2).smul_right _)
  rw [cube_dir_eq_partial]
  refine (cube_smul_add_pow (A := Module.End ℂ cube_smooth) _ _ h0 (ξ 0 : ℂ) n).trans ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  have h3 := cube_smul_add_pow (A := Module.End ℂ cube_smooth) _ _ h12 (ξ 1 : ℂ) m.2
  refine (congrArg (fun Z => ((n.choose m.1 : ℂ) * (ξ 0 : ℂ) ^ m.1) •
    (cube_partial 0 ^ m.1 * Z)) h3).trans ?_
  change ((n.choose m.1 : ℂ) * (ξ 0 : ℂ) ^ m.1) • (cube_partial 0 ^ m.1 * _) = _
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_pow, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, cube_mixed]
  congr 1
  ring

/-- The array of derivatives at one point, cut off above total order `J`. -/
private def cube_jet (H : cube_smooth) (J : ℕ) (v : Space3) (p q s : ℕ) : ℂ :=
  if p + q + s ≤ J then (cube_mixed p q s H : Space3 → ℂ) v else 0

private theorem cube_smooth_sum_apply {ι : Type*} (t : Finset ι) (f : ι → cube_smooth)
    (v : Space3) :
    ((∑ i ∈ t, f i : cube_smooth) : Space3 → ℂ) v = ∑ i ∈ t, (f i : Space3 → ℂ) v := by
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- The Taylor sum along a ray is the Taylor functional of the jet. -/
private theorem cube_taylor_eq_functional (H : cube_smooth) (J : ℕ) (v ξ : Space3) :
    ∑ n ∈ Finset.range (J + 1), ((n.factorial : ℂ)⁻¹ *
      (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) v) =
        cube_taylorFunctional J ξ (cube_jet H J v) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1
  rw [cube_dir_pow, LinearMap.sum_apply, cube_smooth_sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [LinearMap.sum_apply, cube_smooth_sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hdeg : m.1 + l.1 + l.2 ≤ J := by
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hl
    have h3 := Finset.mem_range.mp hn
    omega
  have hj : cube_jet H J v m.1 l.1 l.2 = (cube_mixed m.1 l.1 l.2 H : Space3 → ℂ) v := by
    simp [cube_jet, hdeg]
  rw [hj]
  rfl

/-- The Helmholtz equation, written with the partial derivative operators. -/
private def CubeHelmholtz (k : ℝ) (H : cube_smooth) : Prop :=
  (cube_partial 2 ^ 2) H =
    -(cube_partial 0 ^ 2) H - (cube_partial 1 ^ 2) H - ((k : ℂ) ^ 2) • H

/-- Mixed partial derivatives of a solution satisfy the jet recurrence. -/
private theorem cube_mixed_recurrence (k : ℝ) (H : cube_smooth) (hH : CubeHelmholtz k H)
    (p q s : ℕ) :
    cube_mixed p q (s + 2) H =
      -cube_mixed (p + 2) q s H - cube_mixed p (q + 2) s H -
        ((k : ℂ) ^ 2) • cube_mixed p q s H := by
  have c01 := cube_partial_commute 0 1
  have c02 := cube_partial_commute 0 2
  have c12 := cube_partial_commute 1 2
  have e2 : cube_mixed p q (s + 2) = cube_mixed p q s * cube_partial 2 ^ 2 := by
    simp only [cube_mixed, pow_add, mul_assoc]
  have e0 : cube_mixed (p + 2) q s = cube_mixed p q s * cube_partial 0 ^ 2 := by
    have h1 : cube_partial 0 ^ 2 * (cube_partial 1 ^ q * cube_partial 2 ^ s) =
        (cube_partial 1 ^ q * cube_partial 2 ^ s) * cube_partial 0 ^ 2 :=
      ((c01.pow_pow 2 q).mul_right (c02.pow_pow 2 s)).eq
    simp only [cube_mixed]
    rw [pow_add, mul_assoc, h1, ← mul_assoc, ← mul_assoc]
  have e1 : cube_mixed p (q + 2) s = cube_mixed p q s * cube_partial 1 ^ 2 := by
    have h1 : cube_partial 1 ^ 2 * cube_partial 2 ^ s = cube_partial 2 ^ s * cube_partial 1 ^ 2 :=
      (c12.pow_pow 2 s).eq
    simp only [cube_mixed]
    rw [pow_add, mul_assoc (cube_partial 1 ^ q), h1]
    simp only [mul_assoc]
  rw [e2, e0, e1, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hH,
    map_sub, map_sub, map_neg, map_smul]

/-- The jets of a solution lie in the space of Helmholtz jets. -/
private theorem cube_jet_mem (k : ℝ) (H : cube_smooth) (hH : CubeHelmholtz k H) (J : ℕ)
    (v : Space3) : cube_jet H J v ∈ cube_helmholtzJets k J := by
  constructor
  · intro p q s hs
    simp [cube_jet, not_le.mpr hs]
  · intro p q s hs
    have h1 : p + q + (s + 2) ≤ J := by omega
    have h2 : p + 2 + q + s ≤ J := by omega
    have h3 : p + (q + 2) + s ≤ J := by omega
    have h4 : p + q + s ≤ J := by omega
    simp only [cube_jet, h1, h2, h3, h4, if_true]
    rw [cube_mixed_recurrence k H hH]
    rfl

/-- Every Helmholtz jet is a fixed linear combination governed by its free entries. -/
private theorem cube_jet_decomposition (k : ℝ) (J : ℕ) :
    ∃ L : CubeJetIndex J → (ℕ → ℕ → ℕ → ℂ), ∀ a ∈ cube_helmholtzJets k J,
      a = ∑ i : CubeJetIndex J,
        a (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ) • L i := by
  classical
  obtain ⟨g, hg⟩ := (cube_helmholtzJetRestriction k J).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (cube_helmholtzJetRestriction_injective k J))
  refine ⟨fun i => (g fun j => if i = j then 1 else 0 : cube_helmholtzJets k J), fun a ha => ?_⟩
  have h1 : g (cube_helmholtzJetRestriction k J ⟨a, ha⟩) = ⟨a, ha⟩ :=
    LinearMap.congr_fun hg ⟨a, ha⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h1
  have h2 := congrArg (Subtype.val) h1
  rw [Submodule.coe_sum] at h2
  exact h2.symm

/-- The Taylor sum is a sum of `(J + 1)²` products of a derivative and a polynomial. -/
private theorem cube_taylor_separated (k : ℝ) (J : ℕ) :
    ∃ P : CubeJetIndex J → Space3 → ℂ, (∀ i, Continuous (P i)) ∧
      ∀ H : cube_smooth, CubeHelmholtz k H → ∀ v ξ : Space3,
        ∑ n ∈ Finset.range (J + 1), ((n.factorial : ℂ)⁻¹ *
          (((cube_dir ξ ^ n) H : cube_smooth) : Space3 → ℂ) v) =
            ∑ i : CubeJetIndex J,
              (cube_mixed (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ) H : Space3 → ℂ) v *
                P i ξ := by
  obtain ⟨L, hL⟩ := cube_jet_decomposition k J
  refine ⟨fun i ξ => cube_taylorFunctional J ξ (L i),
    fun i => cube_taylorFunctional_continuous J (L i), fun H hH v ξ => ?_⟩
  rw [cube_taylor_eq_functional]
  conv_lhs => rw [hL _ (cube_jet_mem k H hH J v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  simp [cube_jet, i.property]

/-! ### The explicit first and second derivatives of the outgoing kernel -/

/-- The radial profile of the outgoing kernel. -/
private def cube_profile0 (k : ℝ) (w : ℂ) : ℂ := cexp (I * k * w) / w

/-- The radial profile of the first derivative, divided by the radius. -/
private def cube_profile1 (k : ℝ) (w : ℂ) : ℂ :=
  cexp (I * k * w) * (I * k * w - 1) / w ^ 3

/-- The radial profile of the second derivative, divided by the radius twice. -/
private def cube_profile2 (k : ℝ) (w : ℂ) : ℂ :=
  cexp (I * k * w) * (3 - 3 * (I * k * w) - (k : ℂ) ^ 2 * w ^ 2) / w ^ 5

private theorem cube_exp_hasDerivAt (k : ℝ) (w : ℂ) :
    HasDerivAt (fun z : ℂ => cexp (I * k * z)) (cexp (I * k * w) * (I * k)) w := by
  simpa using ((hasDerivAt_id w).const_mul (I * (k : ℂ))).cexp

private theorem cube_profile0_hasDerivAt (k : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (cube_profile0 k) (w * cube_profile1 k w) w := by
  refine ((cube_exp_hasDerivAt k w).div (hasDerivAt_id w) hw).congr_deriv ?_
  simp only [id, cube_profile1]
  field_simp

private theorem cube_profile1_hasDerivAt (k : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (cube_profile1 k) (w * cube_profile2 k w) w := by
  have hlin : HasDerivAt (fun z : ℂ => I * k * z - 1) (I * k) w := by
    simpa using ((hasDerivAt_id w).const_mul (I * (k : ℂ))).sub_const 1
  have hpow : HasDerivAt (fun z : ℂ => z ^ 3) (3 * w ^ 2) w := by
    simpa using hasDerivAt_pow 3 w
  refine (((cube_exp_hasDerivAt k w).mul hlin).div hpow (pow_ne_zero 3 hw)).congr_deriv ?_
  have h1 : w * cube_profile2 k w =
      cexp (I * k * w) * ((3 - 3 * (I * k * w) - (k : ℂ) ^ 2 * w ^ 2) * w ^ 2) /
        (w ^ 3) ^ 2 := by
    simp only [cube_profile2]
    field_simp
  rw [h1]
  simp only [Pi.mul_apply]
  congr 1
  linear_combination (cexp (I * k * w) * (k : ℂ) ^ 2 * w ^ 4) * Complex.I_sq

private theorem cube_norm_hasFDerivAt {z : Space3} (hz : z ≠ 0) :
    HasFDerivAt (fun y : Space3 => ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by simpa using hz)
  have h2 : (fun y : Space3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [h2] at h1
  refine h1.congr_fderiv ?_
  rw [Real.sqrt_sq (norm_nonneg z)]
  ext ξ
  simp
  field_simp

/-- The derivative of a radial function in terms of its profile. -/
private theorem cube_radial_hasFDerivAt {φ : ℂ → ℂ} {d : ℂ} {z : Space3} (hz : z ≠ 0)
    (hφ : HasDerivAt φ ((‖z‖ : ℂ) * d) (‖z‖ : ℂ)) :
    HasFDerivAt (fun y : Space3 => φ (‖y‖ : ℂ)) ((innerSL ℝ z).smulRight d) z := by
  have h1 : HasDerivAt (fun r : ℝ => φ (r : ℂ)) ((‖z‖ : ℂ) * d) ‖z‖ := hφ.comp_ofReal
  have h2 := h1.hasFDerivAt.comp z (cube_norm_hasFDerivAt hz)
  refine h2.congr_fderiv ?_
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  ext ξ
  simp
  field_simp

/-- The gradient of the outgoing kernel. -/
private theorem cube_outgoing_fderiv (k : ℝ) {z : Space3} (hz : z ≠ 0) (ξ : Space3) :
    fderiv ℝ (outgoing k) z ξ = (⟪z, ξ⟫_ℝ : ℂ) * cube_profile1 k ‖z‖ := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h := cube_radial_hasFDerivAt hz (cube_profile0_hasDerivAt k hn)
  have he : (fun y : Space3 => cube_profile0 k (‖y‖ : ℂ)) = outgoing k := rfl
  rw [he] at h
  rw [h.fderiv]
  simp

/-- The Hessian of the outgoing kernel. -/
private theorem cube_outgoing_fderiv_fderiv (k : ℝ) {z : Space3} (hz : z ≠ 0) (ξ η : Space3) :
    fderiv ℝ (fun y => fderiv ℝ (outgoing k) y ξ) z η =
      (⟪z, η⟫_ℝ : ℂ) * (⟪z, ξ⟫_ℝ : ℂ) * cube_profile2 k ‖z‖ +
        (⟪η, ξ⟫_ℝ : ℂ) * cube_profile1 k ‖z‖ := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have he : (fun y => fderiv ℝ (outgoing k) y ξ) =ᶠ[nhds z]
      fun y => (⟪y, ξ⟫_ℝ : ℂ) * cube_profile1 k ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact cube_outgoing_fderiv k hy ξ
  have h1 := cube_radial_hasFDerivAt hz (cube_profile1_hasDerivAt k hn)
  have h2 : HasFDerivAt (fun y : Space3 => (⟪y, ξ⟫_ℝ : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) z := by
    have h3 := (Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt (x := z)
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  rw [he.fderiv_eq]
  refine (congrArg (fun L : Space3 →L[ℝ] ℂ => L η) (h2.mul h1).fderiv).trans ?_
  simp [real_inner_comm]
  ring

/-- The outgoing kernel is smooth away from the origin. -/
private theorem cube_outgoing_mem (k : ℝ) : outgoing k ∈ cube_smooth := by
  refine ⟨fun z hz => ?_, by simp [outgoing]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Space3 => (‖y‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h2 := (contDiffAt_const (c := I * (k : ℂ))).mul h1
  exact h2.cexp.mul (h1.inv hn)

/-- The outgoing kernel as an element of the smooth functions. -/
private def cube_wave (k : ℝ) : cube_smooth := ⟨outgoing k, cube_outgoing_mem k⟩

private theorem cube_partial_partial_wave (k : ℝ) (i j : Fin 3) {z : Space3} (hz : z ≠ 0) :
    (cube_partial j (cube_partial i (cube_wave k)) : Space3 → ℂ) z = outgoingHess k i j z := by
  have he : ((cube_partial i (cube_wave k) : cube_smooth) : Space3 → ℂ) =ᶠ[nhds z]
      fun y => fderiv ℝ (outgoing k) y (EuclideanSpace.single i 1) :=
    cube_dirFun_eventuallyEq _ _ hz
  rw [cube_partial, cube_dir_apply _ _ hz, he.fderiv_eq]
  rfl

/-- The explicit form of the Hessian components. -/
private theorem cube_outgoingHess_eq (k : ℝ) (i j : Fin 3) {z : Space3} (hz : z ≠ 0) :
    outgoingHess k i j z =
      (z j : ℂ) * (z i : ℂ) * cube_profile2 k ‖z‖ +
        (if i = j then 1 else 0) * cube_profile1 k ‖z‖ := by
  unfold outgoingHess
  rw [cube_outgoing_fderiv_fderiv k hz]
  by_cases hij : i = j <;> simp [EuclideanSpace.inner_single_right, Pi.single_apply, hij]

/-- The outgoing kernel solves the Helmholtz equation. -/
private theorem cube_wave_helmholtz (k : ℝ) : CubeHelmholtz k (cube_wave k) := by
  refine Subtype.ext (funext fun z => ?_)
  change ((cube_partial 2 ^ 2) (cube_wave k) : Space3 → ℂ) z =
    -((cube_partial 0 ^ 2) (cube_wave k) : Space3 → ℂ) z -
      ((cube_partial 1 ^ 2) (cube_wave k) : Space3 → ℂ) z - (k : ℂ) ^ 2 * outgoing k z
  by_cases hz : z = 0
  · have h0 : ∀ f : cube_smooth, (f : Space3 → ℂ) 0 = 0 := fun f => f.2.2
    have h1 : outgoing k 0 = 0 := by simp [outgoing]
    simp [hz, h0, h1]
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hsq : ∀ i : Fin 3, ((cube_partial i ^ 2) (cube_wave k) : Space3 → ℂ) z =
      (z i : ℂ) ^ 2 * cube_profile2 k ‖z‖ + cube_profile1 k ‖z‖ := by
    intro i
    rw [pow_two, Module.End.mul_apply, cube_partial_partial_wave k i i hz,
      cube_outgoingHess_eq k i i hz, if_pos rfl]
    ring
  have hnorm : (‖z‖ : ℂ) ^ 2 = (z 0 : ℂ) ^ 2 + (z 1 : ℂ) ^ 2 + (z 2 : ℂ) ^ 2 := by
    have := EuclideanSpace.real_norm_sq_eq z
    rw [Fin.sum_univ_three] at this
    exact_mod_cast this
  have hode : (‖z‖ : ℂ) ^ 2 * cube_profile2 k ‖z‖ + 3 * cube_profile1 k ‖z‖ =
      -(k : ℂ) ^ 2 * outgoing k z := by
    change _ = -(k : ℂ) ^ 2 * (cexp (I * k * ‖z‖) / ‖z‖)
    simp only [cube_profile1, cube_profile2]
    field_simp
    ring
  rw [hsq, hsq, hsq]
  rw [hnorm] at hode
  linear_combination hode

/-- Derivatives of solutions are solutions. -/
private theorem cube_partial_helmholtz (k : ℝ) (H : cube_smooth) (hH : CubeHelmholtz k H)
    (i : Fin 3) : CubeHelmholtz k (cube_partial i H) := by
  have hc : ∀ j : Fin 3, (cube_partial j ^ 2) (cube_partial i H) =
      cube_partial i ((cube_partial j ^ 2) H) := fun j =>
    LinearMap.congr_fun ((cube_partial_commute j i).pow_left 2).eq H
  unfold CubeHelmholtz at hH ⊢
  rw [hc, hc, hc, hH, map_sub, map_sub, map_neg, map_smul]

/-! ### The complex ray extension of the kernels -/

/-- The radial coordinate along a complex ray is jointly continuous. -/
private theorem cube_raySqrt_continuousAt (p : Space3 × Space3 × ℂ) (hv : p.1 ≠ 0)
    (hξ : ‖p.2.1‖ ≤ ‖p.1‖ / 16) (hs : ‖p.2.2‖ ≤ 4) :
    ContinuousAt (fun q : Space3 × Space3 × ℂ => cube_raySqrt q.1 q.2.1 q.2.2) p := by
  have hq : Continuous fun q : Space3 × Space3 × ℂ => cube_rayQuadratic q.1 q.2.1 q.2.2 := by
    unfold cube_rayQuadratic
    fun_prop
  exact ContinuousAt.comp
    (f := fun q : Space3 × Space3 × ℂ => cube_rayQuadratic q.1 q.2.1 q.2.2)
    (Complex.differentiableAt_sqrt
      (cube_rayQuadratic_mem_slitPlane p.1 p.2.1 p.2.2 hv hξ hs)).continuousAt hq.continuousAt

private theorem cube_profile2_differentiableAt (k : ℝ) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (cube_profile2 k) w := by
  unfold cube_profile2
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 5 hw)

/-- The Hessian components extended to a complex ray parameter. -/
private def cube_rayHess (k : ℝ) (i j : Fin 3) (v ξ : Space3) (s : ℂ) : ℂ :=
  ((v j : ℂ) + s * (ξ j : ℂ)) * ((v i : ℂ) + s * (ξ i : ℂ)) *
      cube_profile2 k (cube_raySqrt v ξ s) +
    (if i = j then 1 else 0) * cube_profile1 k (cube_raySqrt v ξ s)

private theorem cube_rayHess_ofReal (k : ℝ) (i j : Fin 3) (v ξ : Space3) (t : ℝ)
    (hne : v + t • ξ ≠ 0) :
    cube_rayHess k i j v ξ (t : ℂ) = outgoingHess k i j (v + t • ξ) := by
  rw [cube_outgoingHess_eq k i j hne]
  unfold cube_rayHess
  rw [cube_raySqrt_ofReal]
  simp

private theorem cube_rayHess_differentiableAt (k : ℝ) (i j : Fin 3) (v ξ : Space3) (s : ℂ)
    (hv : v ≠ 0) (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (hs : ‖s‖ ≤ 4) :
    DifferentiableAt ℂ (cube_rayHess k i j v ξ) s := by
  have hroot := cube_raySqrt_differentiableAt v ξ s hv hξ hs
  have hne := cube_raySqrt_ne_zero v ξ s hv hξ hs
  have h1 : DifferentiableAt ℂ (fun u => cube_profile1 k (cube_raySqrt v ξ u)) s :=
    (cube_profile1_hasDerivAt k hne).differentiableAt.comp s hroot
  have h2 : DifferentiableAt ℂ (fun u => cube_profile2 k (cube_raySqrt v ξ u)) s :=
    (cube_profile2_differentiableAt k hne).comp s hroot
  unfold cube_rayHess
  fun_prop

/-- The parameter region of the ray extension is compact. -/
private theorem cube_ray_region_compact (r R : ℝ) :
    IsCompact {p : Space3 × Space3 × ℂ | 16 * r ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧
      ‖p.2.1‖ ≤ ‖p.1‖ / 16 ∧ ‖p.2.2‖ ≤ 4} := by
  have n1 : Continuous fun p : Space3 × Space3 × ℂ => ‖p.1‖ := continuous_fst.norm
  have n2 : Continuous fun p : Space3 × Space3 × ℂ => ‖p.2.1‖ :=
    (continuous_fst.comp continuous_snd).norm
  have n3 : Continuous fun p : Space3 × Space3 × ℂ => ‖p.2.2‖ :=
    (continuous_snd.comp continuous_snd).norm
  refine ((isCompact_closedBall (0 : Space3) R).prod
    ((isCompact_closedBall (0 : Space3) R).prod
      (isCompact_closedBall (0 : ℂ) 4))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const n1).inter
      ((isClosed_le n1 continuous_const).inter
        ((isClosed_le n2 (n1.div_const 16)).inter (isClosed_le n3 continuous_const)))
  · rintro ⟨v, ξ, s⟩ ⟨_, h2, h3, h4⟩
    simp only at h2 h3 h4
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨h2, by linarith [norm_nonneg v], h4⟩

/-- The extended Hessian components are uniformly bounded. -/
private theorem cube_rayHess_uniform_bound (k : ℝ) (i j : Fin 3) (r R : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (v ξ : Space3) (s : ℂ), 16 * r ≤ ‖v‖ → ‖v‖ ≤ R → ‖ξ‖ ≤ ‖v‖ / 16 → ‖s‖ ≤ 4 →
      ‖cube_rayHess k i j v ξ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (cube_ray_region_compact r R).exists_bound_of_continuousOn
    (f := fun p : Space3 × Space3 × ℂ => cube_rayHess k i j p.1 p.2.1 p.2.2) (by
      rintro p ⟨h1, _, h3, h4⟩
      have hv : p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hne := cube_raySqrt_ne_zero p.1 p.2.1 p.2.2 hv h3 h4
      have hroot := cube_raySqrt_continuousAt p hv h3 h4
      have c1 : ContinuousAt (fun q : Space3 × Space3 × ℂ =>
          cube_profile1 k (cube_raySqrt q.1 q.2.1 q.2.2)) p :=
        ContinuousAt.comp (f := fun q : Space3 × Space3 × ℂ => cube_raySqrt q.1 q.2.1 q.2.2)
          (cube_profile1_hasDerivAt k hne).continuousAt hroot
      have c2 : ContinuousAt (fun q : Space3 × Space3 × ℂ =>
          cube_profile2 k (cube_raySqrt q.1 q.2.1 q.2.2)) p :=
        ContinuousAt.comp (f := fun q : Space3 × Space3 × ℂ => cube_raySqrt q.1 q.2.1 q.2.2)
          (cube_profile2_differentiableAt k hne).continuousAt hroot
      have hl : ∀ l : Fin 3, Continuous fun q : Space3 × Space3 × ℂ =>
          ((q.1 l : ℂ) + q.2.2 * (q.2.1 l : ℂ)) := by
        intro l
        have hp : Continuous fun z : Space3 => (z l : ℂ) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj l).continuous
        exact (hp.comp continuous_fst).add ((continuous_snd.comp continuous_snd).mul
          (hp.comp (continuous_fst.comp continuous_snd)))
      exact ((((hl j).continuousAt.mul (hl i).continuousAt).mul c2).add
        (continuousAt_const.mul c1)).continuousWithinAt)
  exact ⟨C, fun v ξ s h1 h2 h3 h4 => hC (v, ξ, s) ⟨h1, h2, h3, h4⟩⟩

/-- Rays of the allowed length stay away from the origin. -/
private theorem cube_ray_ne_zero (v ξ : Space3) (hv : v ≠ 0) (hξ : ‖ξ‖ ≤ ‖v‖ / 16) (t : ℝ)
    (ht : |t| < 4) : v + t • ξ ≠ 0 := by
  intro h0
  have h1 : ‖v‖ = |t| * ‖ξ‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h2 : |t| * ‖ξ‖ ≤ 4 * (‖v‖ / 16) :=
    mul_le_mul ht.le hξ (norm_nonneg _) (by norm_num)
  linarith

/-- Both kernels have a smooth representative solving the Helmholtz equation, with a bounded
holomorphic extension along rays. -/
private theorem cube_ray_extension (k : ℝ) (h : Space3 → ℂ)
    (hh : h = outgoing k ∨ ∃ i j : Fin 3, h = outgoingHess k i j) (r R : ℝ) (hr : 0 < r) :
    ∃ (H : cube_smooth) (C : ℝ) (F : Space3 → Space3 → ℂ → ℂ),
      CubeHelmholtz k H ∧ (∀ z : Space3, z ≠ 0 → (H : Space3 → ℂ) z = h z) ∧
      ∀ v ξ : Space3, 16 * r ≤ ‖v‖ → ‖v‖ ≤ R → ‖ξ‖ ≤ ‖v‖ / 16 →
        DifferentiableOn ℂ (F v ξ) (Metric.closedBall 0 4) ∧
        (∀ s ∈ Metric.closedBall (0 : ℂ) 4, ‖F v ξ s‖ ≤ C) ∧
        ∀ t : ℝ, |t| < 4 → F v ξ t = (H : Space3 → ℂ) (v + t • ξ) := by
  have hvne : ∀ v : Space3, 16 * r ≤ ‖v‖ → v ≠ 0 := fun v hv =>
    norm_pos_iff.mp (by linarith)
  rcases hh with rfl | ⟨i, j, rfl⟩
  · refine ⟨cube_wave k, Real.exp (2 * |k| * R) / (8 * r), cube_rayOutgoing k,
      cube_wave_helmholtz k, fun _ _ => rfl, fun v ξ h1 h2 h3 => ⟨?_, fun s hs => ?_, ?_⟩⟩
    · exact cube_rayOutgoing_differentiableOn k v ξ (hvne v h1) h3
    · exact cube_rayOutgoing_uniform_bound k v ξ s r R hr h1 h2 h3 (by simpa using hs)
    · exact fun t _ => cube_rayOutgoing_ofReal k v ξ t
  · obtain ⟨C, hC⟩ := cube_rayHess_uniform_bound k i j r R hr
    refine ⟨cube_partial j (cube_partial i (cube_wave k)), C, cube_rayHess k i j,
      cube_partial_helmholtz k _ (cube_partial_helmholtz k _ (cube_wave_helmholtz k) i) j,
      fun z hz => cube_partial_partial_wave k i j hz,
      fun v ξ h1 h2 h3 => ⟨fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩⟩
    · exact (cube_rayHess_differentiableAt k i j v ξ s (hvne v h1) h3
        (by simpa using hs)).differentiableWithinAt
    · exact hC v ξ s h1 h2 h3 (by simpa using hs)
    · have hne := cube_ray_ne_zero v ξ (hvne v h1) h3 t ht
      rw [cube_rayHess_ofReal k i j v ξ t hne, cube_partial_partial_wave k i j hne]

/-- The kernel is a sum of `(J + 1)²` products up to an error of size `4⁻ᴶ`. -/
private theorem cube_kernel_separated (k : ℝ) (h : Space3 → ℂ)
    (hh : h = outgoing k ∨ ∃ i j : Fin 3, h = outgoingHess k i j) (r R : ℝ) (hr : 0 < r) :
    ∃ (H : cube_smooth) (C : ℝ), 0 < C ∧
      (∀ z : Space3, z ≠ 0 → (H : Space3 → ℂ) z = h z) ∧
      ∀ J : ℕ, ∃ P : CubeJetIndex J → Space3 → ℂ, (∀ i, Continuous (P i)) ∧
        ∀ v ξ : Space3, 16 * r ≤ ‖v‖ → ‖v‖ ≤ R → ‖ξ‖ ≤ ‖v‖ / 16 →
          ‖(H : Space3 → ℂ) (v + ξ) - ∑ i : CubeJetIndex J,
            (cube_mixed (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ) H : Space3 → ℂ) v *
              P i ξ‖ ≤ C / (4 : ℝ) ^ J := by
  obtain ⟨H, C, F, hH, hHh, hF⟩ := cube_ray_extension k h hh r R hr
  refine ⟨H, max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), hHh, fun J => ?_⟩
  obtain ⟨P, hP, hsum⟩ := cube_taylor_separated k J
  refine ⟨P, hP, fun v ξ h1 h2 h3 => ?_⟩
  obtain ⟨hd, hb, hr'⟩ := hF v ξ h1 h2 h3
  have hv : v ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [← hsum H hH v ξ]
  exact cube_ray_taylor_error H v ξ (F v ξ) (max C 1) (cube_ray_ne_zero v ξ hv h3) hd
    (fun s hs => (hb s hs).trans (le_max_left _ _)) hr' J

/-! ### Integral operators with separated kernels -/

/-- Integration against a square integrable function, as a bounded functional. -/
private def cube_functional (μ : Measure Space3) (u : Space3 → ℂ) (hu : MemLp u 2 μ) :
    Lp ℂ 2 μ →L[ℂ] ℂ :=
  innerSL ℂ (hu.star.toLp (star u))

private theorem cube_functional_apply (μ : Measure Space3) (u : Space3 → ℂ) (hu : MemLp u 2 μ)
    (f : Lp ℂ 2 μ) : cube_functional μ u hu f = ∫ y, u y * f y ∂μ := by
  change ⟪hu.star.toLp (star u), f⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.star.coeFn_toLp] with y hy
  rw [hy]
  simp [mul_comm]

/-- The integral of a bounded function against an `L²` function on a finite measure space. -/
private theorem cube_integral_mul_le (μ : Measure Space3) [IsFiniteMeasure μ] (g : Space3 → ℂ)
    (hg : AEStronglyMeasurable g μ) (ε : ℝ) (hε : 0 ≤ ε) (hb : ∀ᵐ y ∂μ, ‖g y‖ ≤ ε)
    (f : Lp ℂ 2 μ) :
    ‖∫ y, g y * f y ∂μ‖ ≤
      (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * ε * ‖f‖ := by
  have hm : MemLp g 2 μ := MemLp.of_bound hg ε hb
  rw [← cube_functional_apply μ g hm f]
  refine (norm_inner_le_norm (𝕜 := ℂ) (hm.star.toLp (star g)) f).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  refine Lp.norm_le_of_ae_bound hε ?_
  filter_upwards [hm.star.coeFn_toLp, hb] with y h1 h2
  rw [h1]
  simpa using h2

/-- The values of a finite sum in `L²`. -/
private theorem cube_coeFn_sum {ι : Type} (ν : Measure Space3) (t : Finset ι)
    (g : ι → Lp ℂ 2 ν) :
    ((∑ i ∈ t, g i : Lp ℂ 2 ν) : Space3 → ℂ) =ᵐ[ν] fun x => ∑ i ∈ t, g i x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 ν
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ t, g j), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hi]

/-- The finite rank operator with a separated kernel. -/
private def cube_separatedOp {ι : Type} [Fintype ι] (μ ν : Measure Space3)
    (u w : ι → Space3 → ℂ) (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (w i) 2 ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  ∑ i, (cube_functional μ (u i) (hu i)).smulRight ((hw i).toLp (w i))

private theorem cube_separatedOp_apply {ι : Type} [Fintype ι] (μ ν : Measure Space3)
    (u w : ι → Space3 → ℂ) (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (w i) 2 ν)
    (f : Lp ℂ 2 μ) :
    cube_separatedOp μ ν u w hu hw f =
      ∑ i, cube_functional μ (u i) (hu i) f • (hw i).toLp (w i) := by
  simp [cube_separatedOp, ContinuousLinearMap.sum_apply]

private theorem cube_separatedOp_coeFn {ι : Type} [Fintype ι] (μ ν : Measure Space3)
    (u w : ι → Space3 → ℂ) (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (w i) 2 ν)
    (f : Lp ℂ 2 μ) :
    cube_separatedOp μ ν u w hu hw f =ᵐ[ν]
      fun x => ∑ i, (∫ y, u i y * f y ∂μ) * w i x := by
  rw [cube_separatedOp_apply]
  have h1 : ∀ᵐ x ∂ν, ∀ i, (cube_functional μ (u i) (hu i) f • (hw i).toLp (w i) : Lp ℂ 2 ν) x =
      (∫ y, u i y * f y ∂μ) * w i x := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (cube_functional μ (u i) (hu i) f) ((hw i).toLp (w i)),
      (hw i).coeFn_toLp] with x h2 h3
    rw [h2, Pi.smul_apply, h3, cube_functional_apply, smul_eq_mul]
  filter_upwards [cube_coeFn_sum ν Finset.univ
    (fun i => cube_functional μ (u i) (hu i) f • (hw i).toLp (w i)), h1] with x h2 h3
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => h3 i

private theorem cube_separatedOp_rank {ι : Type} [Fintype ι] (μ ν : Measure Space3)
    (u w : ι → Space3 → ℂ) (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (w i) 2 ν) :
    LinearMap.rank (cube_separatedOp μ ν u w hu hw : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤
      (Fintype.card ι : Cardinal) := by
  have hcomp : (cube_separatedOp μ ν u w hu hw : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) =
      (Fintype.linearCombination ℂ (fun i => (hw i).toLp (w i))).comp
        (LinearMap.pi fun i => (cube_functional μ (u i) (hu i) : Lp ℂ 2 μ →ₗ[ℂ] ℂ)) := by
    refine LinearMap.ext fun f => ?_
    exact cube_separatedOp_apply μ ν u w hu hw f
  rw [hcomp]
  refine (LinearMap.rank_comp_le_left _ _).trans ((LinearMap.rank_le_domain _).trans ?_)
  rw [rank_fun']

/-- A kernel close to a separated one gives an operator close to one of finite rank. -/
private theorem cube_separated_operator {ι : Type} [Fintype ι] (μ ν : Measure Space3)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (K : Space3 → Space3 → ℂ)
    (hT : ∀ f : Lp ℂ 2 μ, T f =ᵐ[ν] fun x => ∫ y, K x y * f y ∂μ)
    (u w : ι → Space3 → ℂ) (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (w i) 2 ν)
    (hK : ∀ᵐ x ∂ν, AEStronglyMeasurable (K x) μ) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖K x y - ∑ i, u i y * w i x‖ ≤ ε) :
    ‖T - cube_separatedOp μ ν u w hu hw‖ ≤
      ((measureUnivNNReal ν : ℝ) ^ ((2 : ENNReal).toReal⁻¹) *
        (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹)) * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hpt : ∀ᵐ x ∂ν, ‖((T - cube_separatedOp μ ν u w hu hw) f : Lp ℂ 2 ν) x‖ ≤
      (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * ε * ‖f‖ := by
    filter_upwards [Lp.coeFn_sub (T f) (cube_separatedOp μ ν u w hu hw f), hT f,
      cube_separatedOp_coeFn μ ν u w hu hw f, hK, hb] with x h1 h2 h3 h4 h5
    have hS : MemLp (fun y => ∑ i, u i y * w i x) 2 μ :=
      memLp_finset_sum _ fun i _ => (hu i).mul_const (w i x)
    have hDm : AEStronglyMeasurable (fun y => K x y - ∑ i, u i y * w i x) μ :=
      h4.sub hS.aestronglyMeasurable
    have hD : MemLp (fun y => K x y - ∑ i, u i y * w i x) 2 μ := MemLp.of_bound hDm ε h5
    have hf : MemLp (f : Space3 → ℂ) 2 μ := Lp.memLp f
    have iD : Integrable (fun y => (K x y - ∑ i, u i y * w i x) * f y) μ :=
      hD.integrable_mul hf
    have iS : Integrable (fun y => (∑ i, u i y * w i x) * f y) μ := hS.integrable_mul hf
    have iu : ∀ i, Integrable (fun y => u i y * f y * w i x) μ := fun i =>
      ((hu i).integrable_mul hf).mul_const (w i x)
    have e1 : ∫ y, K x y * f y ∂μ =
        ∫ y, (K x y - ∑ i, u i y * w i x) * f y ∂μ + ∫ y, (∑ i, u i y * w i x) * f y ∂μ := by
      rw [← integral_add iD iS]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      ring
    have e2 : ∫ y, (∑ i, u i y * w i x) * f y ∂μ = ∑ i, (∫ y, u i y * f y ∂μ) * w i x := by
      have e3 : (fun y => (∑ i, u i y * w i x) * f y) = fun y => ∑ i, u i y * f y * w i x := by
        funext y
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e3, integral_finset_sum _ fun i _ => iu i]
      exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    have e4 : ((T - cube_separatedOp μ ν u w hu hw) f : Lp ℂ 2 ν) x =
        ∫ y, (K x y - ∑ i, u i y * w i x) * f y ∂μ := by
      rw [ContinuousLinearMap.sub_apply, h1, Pi.sub_apply, h2, h3, e1, e2]
      ring
    rw [e4]
    exact cube_integral_mul_le μ _ hDm ε hε h5 f
  refine (Lp.norm_le_of_ae_bound (by positivity) hpt).trans (le_of_eq ?_)
  ring

/-! ### Measurability and bounds of the separated factors -/

private theorem cube_smooth_measurable (f : cube_smooth) : Measurable (f : Space3 → ℂ) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hz =>
    (cube_smooth_differentiableAt f hz).continuousAt.continuousWithinAt

/-- A smooth function is square integrable over a shell of sources. -/
private theorem cube_smooth_memLp (f : cube_smooth) (μ : Measure Space3) [IsFiniteMeasure μ]
    (x₀ : Space3) (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ y ∂μ, 16 * r ≤ ‖x₀ - y‖ ∧ ‖x₀ - y‖ ≤ R) :
    MemLp (fun y => (f : Space3 → ℂ) (x₀ - y)) 2 μ := by
  have hcl : IsClosed {v : Space3 | 16 * r ≤ ‖v‖} := isClosed_le continuous_const continuous_norm
  have hc : IsCompact (Metric.closedBall (0 : Space3) R ∩ {v : Space3 | 16 * r ≤ ‖v‖}) :=
    (isCompact_closedBall (0 : Space3) R).inter_right hcl
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := (f : Space3 → ℂ)) fun v hv => by
    have h1 : 16 * r ≤ ‖v‖ := hv.2
    have h2 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (cube_smooth_differentiableAt f h2).continuousAt.continuousWithinAt
  refine MemLp.of_bound
    ((cube_smooth_measurable f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable C ?_
  filter_upwards [hμ] with y hy
  exact hC _ ⟨by simpa using hy.2, hy.1⟩

/-- A continuous function is square integrable over a small ball of targets. -/
private theorem cube_continuous_memLp (g : Space3 → ℂ) (hg : Continuous g) (ν : Measure Space3)
    [IsFiniteMeasure ν] (x₀ : Space3) (r : ℝ) (hν : ∀ᵐ x ∂ν, ‖x - x₀‖ ≤ r) :
    MemLp (fun x => g (x - x₀)) 2 ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) r).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound
    (hg.comp (continuous_id.sub continuous_const)).aestronglyMeasurable C ?_
  filter_upwards [hν] with x hx
  exact hC _ (by simpa using hx)

/--
The analytic approximation step, shared by the scalar kernel and
its nine Hessian components.

The construction uses ray Taylor polynomials, the Helmholtz
coefficient recurrence, and the finite-measure kernel norm estimate.
-/
private theorem cube_kernel_rank_approximants
    (k : ℝ) (h : Space3 → ℂ)
    (hh : h = outgoing k ∨ ∃ i j : Fin 3, h = outgoingHess k i j)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x₀ : Space3) (r R : ℝ) (hr : 0 < r)
    (hν : ∀ᵐ x ∂ν, ‖x - x₀‖ ≤ r)
    (hμ : ∀ᵐ y ∂μ, 16 * r ≤ ‖x₀ - y‖ ∧ ‖x₀ - y‖ ≤ R)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ f : Lp ℂ 2 μ, T f =ᵐ[ν] fun x => ∫ y, h (x - y) * f y ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
        LinearMap.rank (A : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤
          (((J + 1) ^ 2 : ℕ) : Cardinal) ∧
        ‖T - A‖ ≤ C / (4 : ℝ) ^ J := by
  obtain ⟨H, C, hC, hHh, hsep⟩ := cube_kernel_separated k h hh r R hr
  have hpt : ∀ x y : Space3, ‖x - x₀‖ ≤ r → 16 * r ≤ ‖x₀ - y‖ →
      (H : Space3 → ℂ) ((x₀ - y) + (x - x₀)) = h (x - y) := by
    intro x y hx hy
    have hne := (cube_point_estimates x x₀ y r hr hx hy).2.2
    have he : (x₀ - y) + (x - x₀) = x - y := by abel
    rw [he]
    exact hHh _ hne
  have hK : ∀ᵐ x ∂ν, AEStronglyMeasurable (fun y => h (x - y)) μ := by
    filter_upwards [hν] with x hx
    have hm : AEStronglyMeasurable (fun y => (H : Space3 → ℂ) ((x₀ - y) + (x - x₀))) μ :=
      ((cube_smooth_measurable H).comp
        ((measurable_const.sub measurable_id).add_const (x - x₀))).aestronglyMeasurable
    refine hm.congr ?_
    filter_upwards [hμ] with y hy
    exact hpt x y hx hy.1
  set M : ℝ := (measureUnivNNReal ν : ℝ) ^ ((2 : ENNReal).toReal⁻¹) *
    (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(M + 1) * C, by positivity, fun J => ?_⟩
  obtain ⟨P, hP, hJ⟩ := hsep J
  have hu : ∀ i : CubeJetIndex J, MemLp (fun y =>
      (cube_mixed (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ) H : Space3 → ℂ) (x₀ - y)) 2 μ :=
    fun i => cube_smooth_memLp _ μ x₀ r R hr hμ
  have hw : ∀ i : CubeJetIndex J, MemLp (fun x => P i (x - x₀)) 2 ν :=
    fun i => cube_continuous_memLp (P i) (hP i) ν x₀ r hν
  have hb : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, ‖h (x - y) - ∑ i : CubeJetIndex J,
      (cube_mixed (i.val.1 : ℕ) (i.val.2.1 : ℕ) (i.val.2.2 : ℕ) H : Space3 → ℂ) (x₀ - y) *
        P i (x - x₀)‖ ≤ C / (4 : ℝ) ^ J := by
    filter_upwards [hν] with x hx
    filter_upwards [hμ] with y hy
    rw [← hpt x y hx hy.1]
    exact hJ (x₀ - y) (x - x₀) hy.1 hy.2 (cube_point_estimates x x₀ y r hr hx hy.1).2.1
  refine ⟨cube_separatedOp μ ν _ _ hu hw, ?_, ?_⟩
  · have hrank := cube_separatedOp_rank μ ν _ _ hu hw
    rwa [cube_jetIndex_card] at hrank
  · refine (cube_separated_operator μ ν T (fun x y => h (x - y)) hT _ _ hu hw hK
      (C / (4 : ℝ) ^ J) (by positivity) hb).trans ?_
    rw [← hM, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem snum_cube_scalar (k : ℝ) (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x₀ : Space3) (r R : ℝ)
    (hr : 0 < r) (hν : ν (Metric.closedBall x₀ r)ᶜ = 0) (hμ : μ (Metric.ball x₀ (16 * r)) = 0)
    (hR : μ (Metric.closedBall x₀ R)ᶜ = 0) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ f : Lp ℂ 2 μ, T f =ᵐ[ν] fun x => ∫ y, outgoing k (x - y) * f y ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, snum T ((J + 1) ^ 2) ≤ C / 2 ^ J := by
  obtain ⟨hν', hμ'⟩ := cube_support_ae μ ν x₀ r R hν hμ hR
  apply cube_snum_of_rank_approximants T
  exact cube_kernel_rank_approximants k (outgoing k) (Or.inl rfl)
    μ ν x₀ r R hr hν' hμ' T hT

theorem snum_cube_hess (k : ℝ) (i j : Fin 3) (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x₀ : Space3)
    (r R : ℝ) (hr : 0 < r) (hν : ν (Metric.closedBall x₀ r)ᶜ = 0) (hμ : μ (Metric.ball x₀ (16 * r)) = 0)
    (hR : μ (Metric.closedBall x₀ R)ᶜ = 0) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ f : Lp ℂ 2 μ, T f =ᵐ[ν] fun x => ∫ y, outgoingHess k i j (x - y) * f y ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, snum T ((J + 1) ^ 2) ≤ C / 2 ^ J := by
  obtain ⟨hν', hμ'⟩ := cube_support_ae μ ν x₀ r R hν hμ hR
  apply cube_snum_of_rank_approximants T
  exact cube_kernel_rank_approximants k (outgoingHess k i j) (Or.inr ⟨i, j, rfl⟩)
    μ ν x₀ r R hr hν' hμ' T hT

end MaxwellCapacity

end
