/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! A set of order `J ^ 2` points of the unit sphere on which polynomials of degree at most `J` take half of their maximum,
and the maximum principle for harmonic polynomials. -/

@[expose] public section

open MvPolynomial
open scoped Topology

namespace MaxwellCapacity

/-- An elementary exponential identity used to shift the frequencies. -/
private theorem exp_nat_mul_eq_pow (z : ℂ) (n : ℕ) :
    Complex.exp ((n : ℂ) * z) = Complex.exp z ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Complex.exp_add, ih, pow_succ]

/-- The derivative of a finite trigonometric sum, with the factor `I` outside
the weighted sum. -/
private theorem hasDerivAt_trig_sum
    (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∑ j ∈ s,
        c j * Complex.exp (Complex.I * j * u))
      (Complex.I * ∑ j ∈ s,
        (j : ℂ) * c j * Complex.exp (Complex.I * j * t)) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const t (0 : ℂ))
  | @insert j s hjs ih =>
      have hcoe :
          HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
        simpa using!
          (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
      have hlin :
          HasDerivAt
            (fun u : ℝ => Complex.I * (j : ℂ) * (u : ℂ))
            (Complex.I * (j : ℂ)) t := by
        simpa only [mul_one] using
          hcoe.const_mul (Complex.I * (j : ℂ))
      have hterm :
          HasDerivAt
            (fun u : ℝ => c j * Complex.exp (Complex.I * j * u))
            (Complex.I *
              ((j : ℂ) * c j * Complex.exp (Complex.I * j * t))) t := by
        convert hlin.cexp.const_mul (c j) using 1 <;> ring
      convert hterm.add ih using 1 <;>
        simp only [Finset.sum_insert hjs, mul_add, Pi.add_apply] <;>
        rfl

/-- Differentiation of an ordinary finite power sum. -/
private theorem hasDerivAt_power_sum
    (s : Finset ℤ) (k : ℤ → ℕ) (c : ℤ → ℂ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∑ j ∈ s, c j * w ^ k j)
      (∑ j ∈ s, c j * ((k j : ℂ) * z ^ (k j - 1))) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const z (0 : ℂ))
  | @insert j s hjs ih =>
      have hj :
          HasDerivAt
            (fun w : ℂ => c j * w ^ k j)
            (c j * ((k j : ℂ) * z ^ (k j - 1))) z := by
        simpa only [Pi.pow_apply, id_eq, mul_one, mul_assoc] using!
          (((hasDerivAt_id z).pow (k j)).const_mul (c j))
      simpa only [Finset.sum_insert hjs, Pi.add_apply] using! hj.add ih

/-- Cancellation of powers in the reversed polynomial. -/
private theorem power_mul_inv_pow_eq_sub
    (N a : ℕ) (ha : a ≤ N) (z : ℂ) (hz : z ≠ 0) :
    z ^ N * (z⁻¹) ^ a = z ^ (N - a) := by
  calc
    z ^ N * (z⁻¹) ^ a =
        (z ^ (N - a) * z ^ a) * (z ^ a)⁻¹ := by
      rw [← pow_add, Nat.sub_add_cancel ha, inv_pow]
    _ = z ^ (N - a) := by
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero a hz), mul_one]

/-- The remaining maximum-modulus step: a power sum bounded on the unit
circle is bounded on the closed unit disc. -/
private theorem power_sum_unit_disc_bound
    (s : Finset ℤ) (k : ℤ → ℕ) (c : ℤ → ℂ) (M : ℝ)
    (hM : ∀ t : ℝ,
      ‖∑ j ∈ s, c j * Complex.exp (Complex.I * t) ^ k j‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ j ∈ s, c j * z ^ k j‖ ≤ M := by
  classical
  let f : ℂ → ℂ := fun w => ∑ j ∈ s, c j * w ^ k j
  have hf : Differentiable ℂ f := by
    intro w
    exact (hasDerivAt_power_sum s k c w).differentiableAt
  have hfrontier :
      ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f w‖ ≤ M := by
    intro w hw
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hw
    have hwnorm : ‖w‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hw
    have hexp :
        Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w := by
      simpa only [hwnorm, Complex.ofReal_one, one_mul, mul_one, mul_comm] using
        Complex.norm_mul_exp_arg_mul_I w
    simpa only [f, hexp] using hM (Complex.arg w)
  have hzclosure : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  change ‖f z‖ ≤ M
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hf.diffContOnCl hfrontier hzclosure

/-- Reversing the powers gives the standard exterior growth estimate. -/
private theorem power_sum_growth_bound
    (N : ℕ) (s : Finset ℤ) (k : ℤ → ℕ)
    (hk : ∀ j ∈ s, k j ≤ N)
    (c : ℤ → ℂ) (M : ℝ) (hMnonneg : 0 ≤ M)
    (hM : ∀ t : ℝ,
      ‖∑ j ∈ s, c j * Complex.exp (Complex.I * t) ^ k j‖ ≤ M)
    (z : ℂ) :
    ‖∑ j ∈ s, c j * z ^ k j‖ ≤ (max 1 ‖z‖) ^ N * M := by
  classical
  let f : ℂ → ℂ := fun w => ∑ j ∈ s, c j * w ^ k j
  let g : ℂ → ℂ := fun w => ∑ j ∈ s, c j * w ^ (N - k j)
  have hreverse (w : ℂ) (hw : w ≠ 0) :
      g w = w ^ N * f w⁻¹ := by
    change (∑ j ∈ s, c j * w ^ (N - k j)) =
      w ^ N * (∑ j ∈ s, c j * (w⁻¹) ^ k j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      c j * w ^ (N - k j) =
          c j * (w ^ N * (w⁻¹) ^ k j) := by
        rw [power_mul_inv_pow_eq_sub N (k j) (hk j hj) w hw]
      _ = w ^ N * (c j * (w⁻¹) ^ k j) := by ring
  have hforward (w : ℂ) (hw : w ≠ 0) :
      f w = w ^ N * g w⁻¹ := by
    change (∑ j ∈ s, c j * w ^ k j) =
      w ^ N * (∑ j ∈ s, c j * (w⁻¹) ^ (N - k j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hp :
        w ^ N * (w⁻¹) ^ (N - k j) = w ^ k j := by
      rw [power_mul_inv_pow_eq_sub N (N - k j) (Nat.sub_le _ _) w hw,
        Nat.sub_sub_self (hk j hj)]
    calc
      c j * w ^ k j =
          c j * (w ^ N * (w⁻¹) ^ (N - k j)) := by rw [hp]
      _ = w ^ N * (c j * (w⁻¹) ^ (N - k j)) := by ring
  have hunit (u : ℝ) :
      ‖Complex.exp (Complex.I * u)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hgM (u : ℝ) :
      ‖∑ j ∈ s,
        c j * Complex.exp (Complex.I * u) ^ (N - k j)‖ ≤ M := by
    change ‖g (Complex.exp (Complex.I * u))‖ ≤ M
    rw [hreverse _ (Complex.exp_ne_zero _), norm_mul, norm_pow,
      hunit u, one_pow, one_mul]
    have hinv :
        (Complex.exp (Complex.I * (u : ℂ)))⁻¹ =
          Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) := by
      rw [← Complex.exp_neg, Complex.ofReal_neg, mul_neg]
    rw [hinv]
    exact hM (-u)
  change ‖f z‖ ≤ (max 1 ‖z‖) ^ N * M
  by_cases hz : ‖z‖ ≤ 1
  · have hfz : ‖f z‖ ≤ M :=
      power_sum_unit_disc_bound s k c M hM z hz
    have hfac : (1 : ℝ) ≤ (max 1 ‖z‖) ^ N := by
      calc
        1 = (1 : ℝ) ^ N := by simp
        _ ≤ (max 1 ‖z‖) ^ N :=
          pow_le_pow_left₀ (by norm_num) (le_max_left _ _) N
    calc
      ‖f z‖ ≤ M := hfz
      _ ≤ (max 1 ‖z‖) ^ N * M := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hfac) hMnonneg]
  · have hz1 : 1 < ‖z‖ := lt_of_not_ge hz
    have hz0 : z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    have hzinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, ← one_div]
      apply (div_le_iff₀ (lt_trans zero_lt_one hz1)).2
      simpa using le_of_lt hz1
    have hgsmall : ‖g z⁻¹‖ ≤ M :=
      power_sum_unit_disc_bound s (fun j => N - k j) c M hgM z⁻¹ hzinv
    rw [hforward z hz0, norm_mul, norm_pow,
      max_eq_right (le_of_lt hz1)]
    exact mul_le_mul_of_nonneg_left hgsmall (pow_nonneg (norm_nonneg z) N)

/-- The analytic estimate still needed for ordinary polynomials on the circle.
The weighted sum is `z * f'(z)`, where `f(z) = ∑ j ∈ s, c j * z ^ k j`.
A Cauchy estimate at radius `1 / N`, using the reversed polynomial, gives
the stated (non-sharp) constant. -/
private theorem power_sum_circle_weighted_bound
    (N : ℕ) (hN : 1 ≤ N)
    (s : Finset ℤ) (k : ℤ → ℕ)
    (hk : ∀ j ∈ s, k j ≤ N)
    (c : ℤ → ℂ) (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ t : ℝ,
      ‖∑ j ∈ s, c j * Complex.exp (Complex.I * t) ^ k j‖ ≤ M)
    (t : ℝ) :
    ‖∑ j ∈ s,
      (k j : ℂ) * c j * Complex.exp (Complex.I * t) ^ k j‖ ≤
        4 * N * M := by
  classical
  let f : ℂ → ℂ := fun z => ∑ j ∈ s, c j * z ^ k j
  let w : ℂ := Complex.exp (Complex.I * t)
  let r : ℝ := 1 / (2 * (N : ℝ))
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hNr : (N : ℝ) * r = 1 / 2 := by
    dsimp [r]
    field_simp [ne_of_gt hNpos] <;> ring
  have haux (n : ℕ) :
      (1 + r) ^ n * (1 - (n : ℝ) * r) ≤ 1 := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hfactor :
            (1 + r) * (1 - ((n : ℝ) + 1) * r) ≤
              1 - (n : ℝ) * r := by
          nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
            (sq_nonneg r)]
        calc
          (1 + r) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * r) =
              (1 + r) ^ n *
                ((1 + r) * (1 - ((n : ℝ) + 1) * r)) := by
            rw [pow_succ, Nat.cast_succ]
            ring
          _ ≤ (1 + r) ^ n * (1 - (n : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hfactor
              (pow_nonneg (by linarith : 0 ≤ 1 + r) n)
          _ ≤ 1 := ih
  have hpow : (1 + r) ^ N ≤ 2 := by
    have h := haux N
    rw [hNr] at h
    nlinarith
  have hwunit : ‖w‖ = 1 := by
    dsimp [w]
    simp [Complex.norm_exp, Complex.mul_re]
  have hf : Differentiable ℂ f := by
    intro z
    exact (hasDerivAt_power_sum s k c z).differentiableAt
  have hglobal (z : ℂ) :
      ‖f z‖ ≤ (max 1 ‖z‖) ^ N * M :=
    power_sum_growth_bound N s k hk c M (le_of_lt hMpos) hM z
  have hsphere :
      ∀ z ∈ Metric.sphere w r, ‖f z‖ ≤ 2 * M := by
    intro z hz
    have hdist : ‖z - w‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    have hznorm : ‖z‖ ≤ 1 + r := by
      calc
        ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ = 1 + r := by rw [hdist, hwunit]; ring
    have hmax : max 1 ‖z‖ ≤ 1 + r :=
      max_le (by linarith) hznorm
    have hp : (max 1 ‖z‖) ^ N ≤ (1 + r) ^ N :=
      pow_le_pow_left₀ (by positivity) hmax N
    calc
      ‖f z‖ ≤ (max 1 ‖z‖) ^ N * M := hglobal z
      _ ≤ (1 + r) ^ N * M :=
        mul_le_mul_of_nonneg_right hp (le_of_lt hMpos)
      _ ≤ 2 * M :=
        mul_le_mul_of_nonneg_right hpow (le_of_lt hMpos)
  have hCauchy : ‖deriv f w‖ ≤ (2 * M) / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hr hf.diffContOnCl hsphere
  have hderivbound : ‖deriv f w‖ ≤ 4 * (N : ℝ) * M := by
    calc
      ‖deriv f w‖ ≤ (2 * M) / r := hCauchy
      _ = 4 * (N : ℝ) * M := by
        dsimp [r]
        rw [one_div, div_inv_eq_mul]
        ring
  have hdf :
      deriv f w =
        ∑ j ∈ s, c j * ((k j : ℂ) * w ^ (k j - 1)) :=
    (hasDerivAt_power_sum s k c w).deriv
  have hweighted :
      (∑ j ∈ s, (k j : ℂ) * c j * w ^ k j) =
        w * deriv f w := by
    rw [hdf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    cases hkj : k j with
    | zero =>
        simp [hkj]
    | succ n =>
        simp only [hkj, Nat.succ_sub_one, pow_succ]
        ring
  change ‖∑ j ∈ s, (k j : ℂ) * c j * w ^ k j‖ ≤
    4 * (N : ℝ) * M
  rw [hweighted, norm_mul, hwunit, one_mul]
  exact hderivbound

/-- The remaining Bernstein estimate, with both parameters strictly positive. -/
private theorem trig_poly_deriv_le_pos (J : ℕ) (hJ : 1 ≤ J)
    (c : ℤ → ℂ) (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ t : ℝ, ‖∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      c j * Complex.exp (Complex.I * j * t)‖ ≤ M) (t : ℝ) :
    ‖deriv (fun t : ℝ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      c j * Complex.exp (Complex.I * j * t)) t‖ ≤ 9 * J * M := by
  classical
  let s : Finset ℤ := Finset.Icc (-(J : ℤ)) (J : ℤ)
  let k : ℤ → ℕ := fun j => (j + (J : ℤ)).toNat
  have hlow (j : ℤ) (hj : j ∈ s) : 0 ≤ j + (J : ℤ) := by
    have hj' : -(J : ℤ) ≤ j ∧ j ≤ (J : ℤ) :=
      Finset.mem_Icc.mp hj
    omega
  have hdeg (j : ℤ) (hj : j ∈ s) : k j ≤ 2 * J := by
    have hj' : -(J : ℤ) ≤ j ∧ j ≤ (J : ℤ) :=
      Finset.mem_Icc.mp hj
    dsimp [k]
    omega
  have hcast (j : ℤ) (hj : j ∈ s) :
      (k j : ℂ) = (j : ℂ) + (J : ℂ) := by
    have hz : ((k j : ℕ) : ℤ) = j + (J : ℤ) := by
      dsimp [k]
      exact Int.toNat_of_nonneg (hlow j hj)
    exact_mod_cast hz
  have hunit (u : ℝ) :
      ‖Complex.exp (Complex.I * (J : ℂ) * (u : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hpow (j : ℤ) (hj : j ∈ s) (u : ℝ) :
      Complex.exp (Complex.I * u) ^ k j =
        Complex.exp (Complex.I * (J : ℂ) * u) *
          Complex.exp (Complex.I * j * u) := by
    rw [← exp_nat_mul_eq_pow, hcast j hj, ← Complex.exp_add]
    congr 1
    ring
  have hshift (u : ℝ) :
      (∑ j ∈ s, c j * Complex.exp (Complex.I * u) ^ k j) =
        Complex.exp (Complex.I * (J : ℂ) * u) *
          (∑ j ∈ s, c j * Complex.exp (Complex.I * j * u)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpow j hj u]
    ring
  have hweighted_shift (u : ℝ) :
      (∑ j ∈ s,
        (k j : ℂ) * c j * Complex.exp (Complex.I * u) ^ k j) =
        Complex.exp (Complex.I * (J : ℂ) * u) *
          ((∑ j ∈ s,
              (j : ℂ) * c j * Complex.exp (Complex.I * j * u)) +
            (J : ℂ) *
              (∑ j ∈ s, c j * Complex.exp (Complex.I * j * u))) := by
    calc
      _ = ∑ j ∈ s,
          Complex.exp (Complex.I * (J : ℂ) * u) *
            ((j : ℂ) * c j * Complex.exp (Complex.I * j * u) +
              (J : ℂ) * (c j * Complex.exp (Complex.I * j * u))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcast j hj, hpow j hj u]
        ring
      _ = _ := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hMshift : ∀ u : ℝ,
      ‖∑ j ∈ s, c j * Complex.exp (Complex.I * u) ^ k j‖ ≤ M := by
    intro u
    rw [hshift u, norm_mul, hunit u, one_mul]
    exact hM u
  have hb := power_sum_circle_weighted_bound
    (2 * J) (by omega) s k hdeg c M hMpos hMshift t
  rw [hweighted_shift t, norm_mul, hunit t, one_mul] at hb
  let P : ℂ := ∑ j ∈ s, c j * Complex.exp (Complex.I * j * t)
  let W : ℂ := ∑ j ∈ s,
    (j : ℂ) * c j * Complex.exp (Complex.I * j * t)
  have hp : ‖P‖ ≤ M := by
    simpa only [P, s] using hM t
  have hweighted : ‖W + (J : ℂ) * P‖ ≤ 8 * (J : ℝ) * M := by
    calc
      _ ≤ 4 * (2 * J : ℕ) * M := by
        simpa only [W, P] using hb
      _ = 8 * (J : ℝ) * M := by
        push_cast
        ring
  have hJP : ‖(J : ℂ) * P‖ ≤ (J : ℝ) * M := by
    rw [norm_mul]
    have hnormJ : ‖(J : ℂ)‖ = (J : ℝ) := by
      simp
    rw [hnormJ]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg J)
  have hw : ‖W‖ ≤ 8 * (J : ℝ) * M + (J : ℝ) * M := by
    calc
      ‖W‖ = ‖(W + (J : ℂ) * P) - (J : ℂ) * P‖ := by
        congr 1
        ring
      _ ≤ ‖W + (J : ℂ) * P‖ + ‖(J : ℂ) * P‖ :=
        norm_sub_le _ _
      _ ≤ 8 * (J : ℝ) * M + (J : ℝ) * M :=
        add_le_add hweighted hJP
  change ‖deriv
    (fun u : ℝ => ∑ j ∈ s, c j * Complex.exp (Complex.I * j * u)) t‖ ≤
      9 * J * M
  rw [(hasDerivAt_trig_sum s c t).deriv, norm_mul, Complex.norm_I, one_mul]
  change ‖W‖ ≤ 9 * (J : ℝ) * M
  calc
    ‖W‖ ≤ 8 * (J : ℝ) * M + (J : ℝ) * M := hw
    _ = 9 * (J : ℝ) * M := by ring

/-- A crude Bernstein inequality. -/
theorem trig_poly_deriv_le (J : ℕ) (c : ℤ → ℂ) (M : ℝ)
    (hM : ∀ t : ℝ, ‖∑ j ∈ Finset.Icc (-(J : ℤ)) J, c j * Complex.exp (Complex.I * j * t)‖ ≤ M) (t : ℝ) :
    ‖deriv (fun t : ℝ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, c j * Complex.exp (Complex.I * j * t)) t‖ ≤ 9 * J * M := by
  by_cases hJ : J = 0
  · subst J
    simp
  have hMnonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hMzero : M = 0
  · subst M
    have hzero :
        (fun s : ℝ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
          c j * Complex.exp (Complex.I * j * s)) =
        (fun _ : ℝ => (0 : ℂ)) := by
      funext s
      exact norm_eq_zero.mp (le_antisymm (hM s) (norm_nonneg _))
    rw [hzero]
    simp
  · have hMpos : 0 < M :=
      (lt_or_eq_of_le hMnonneg).resolve_right (Ne.symm hMzero)
    exact trig_poly_deriv_le_pos J (by omega) c M hMpos hM t

/-- Polynomial evaluation is continuous on Euclidean space. -/
private theorem continuous_polynomial_eval
    (q : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) =>
      eval (fun i => x i) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      simpa only [eval_C] using
        (continuous_const :
          Continuous (fun _ : EuclideanSpace ℝ (Fin 3) => a))
  | add p q hp hq =>
      have heq :
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            eval (fun i => x i) (p + q)) =
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            eval (fun i => x i) p) +
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            eval (fun i => x i) q) := by
        funext x
        simp only [Pi.add_apply, map_add]
      rw [heq]
      exact hp.add hq
  | mul_X p i hp =>
      have heq :
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            eval (fun j => x j) (p * X i)) =
          (fun x : EuclideanSpace ℝ (Fin 3) =>
            eval (fun j => x j) p) *
          (fun x : EuclideanSpace ℝ (Fin 3) => x i) := by
        funext x
        simp only [Pi.mul_apply, map_mul, eval_X]
      rw [heq]
      exact hp.mul (show Continuous
        (fun x : EuclideanSpace ℝ (Fin 3) => x i) by fun_prop)

/-- The exponential with frequency `j`. -/
private noncomputable def waveE (j : ℤ) : ℝ → ℂ := fun t => Complex.exp (Complex.I * j * t)

/-- Trigonometric polynomials of degree at most `J`. -/
private noncomputable def trigSpace (J : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (waveE '' (Finset.Icc (-(J : ℤ)) J : Set ℤ))

private theorem waveE_mul (a b : ℤ) : waveE a * waveE b = waveE (a + b) := by
  funext t
  simp only [waveE, Pi.mul_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem trigSpace_mul {a b : ℕ} {f g : ℝ → ℂ} (hf : f ∈ trigSpace a) (hg : g ∈ trigSpace b) :
    f * g ∈ trigSpace (a + b) := by
  have h : f * g ∈ trigSpace a * trigSpace b := Submodule.mul_mem_mul hf hg
  rw [trigSpace, trigSpace, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  refine ⟨i + j, ?_, (waveE_mul i j).symm⟩
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj ⊢
  push_cast
  omega

private theorem trigSpace_one_mem (J : ℕ) : (1 : ℝ → ℂ) ∈ trigSpace J := by
  refine Submodule.subset_span ⟨0, by simp, ?_⟩
  funext t
  simp [waveE]

private theorem trigSpace_mono {a b : ℕ} (h : a ≤ b) : trigSpace a ≤ trigSpace b := by
  refine Submodule.span_mono (Set.image_mono ?_)
  intro i hi
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi ⊢
  omega

private theorem trigSpace_pow {f : ℝ → ℂ} (hf : f ∈ trigSpace 1) (n : ℕ) : f ^ n ∈ trigSpace n := by
  induction n with
  | zero => simpa using trigSpace_one_mem 0
  | succ n ih =>
    rw [pow_succ]
    exact trigSpace_mul ih hf

private theorem trigSpace_linear (a b : ℝ) :
    (fun t : ℝ => ((Real.cos t * a + Real.sin t * b : ℝ) : ℂ)) ∈ trigSpace 1 := by
  have h1 : waveE 1 ∈ trigSpace 1 := Submodule.subset_span ⟨1, by simp, rfl⟩
  have h2 : waveE (-1) ∈ trigSpace 1 := Submodule.subset_span ⟨-1, by simp, rfl⟩
  have h : (fun t : ℝ => ((Real.cos t * a + Real.sin t * b : ℝ) : ℂ)) =
      ((a - Complex.I * b) / 2 : ℂ) • waveE 1 + ((a + Complex.I * b) / 2 : ℂ) • waveE (-1) := by
    funext t
    have e1 : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * t) = Complex.cos t + Complex.sin t * Complex.I := by
      rw [← Complex.exp_mul_I]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * t) = Complex.cos t - Complex.sin t * Complex.I := by
      have : Complex.I * ((-1 : ℤ) : ℂ) * t = (-(t : ℂ)) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    simp only [Pi.add_apply, Pi.smul_apply, waveE, smul_eq_mul, e1, e2]
    push_cast
    linear_combination (Complex.sin t * b) * Complex.I_sq
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

private theorem eval_circle_mem (J : ℕ) (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ J)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    (fun t : ℝ => ((eval (fun i => Real.cos t * x i + Real.sin t * v i) q : ℝ) : ℂ)) ∈ trigSpace J := by
  have h : (fun t : ℝ => ((eval (fun i => Real.cos t * x i + Real.sin t * v i) q : ℝ) : ℂ)) =
      ∑ d ∈ q.support, ((q.coeff d : ℝ) : ℂ) •
        ((fun t : ℝ => ((Real.cos t * x 0 + Real.sin t * v 0 : ℝ) : ℂ)) ^ d 0 *
          (fun t : ℝ => ((Real.cos t * x 1 + Real.sin t * v 1 : ℝ) : ℂ)) ^ d 1 *
          (fun t : ℝ => ((Real.cos t * x 2 + Real.sin t * v 2 : ℝ) : ℂ)) ^ d 2) := by
    funext t
    rw [eval_eq']
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, Fin.prod_univ_three]
    push_cast
    rfl
  rw [h]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  have hdeg : d 0 + d 1 + d 2 ≤ J := by
    have := (le_totalDegree hd).trans hq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
    exact this
  exact trigSpace_mono hdeg (trigSpace_mul (trigSpace_mul (trigSpace_pow (trigSpace_linear _ _) _)
    (trigSpace_pow (trigSpace_linear _ _) _)) (trigSpace_pow (trigSpace_linear _ _) _))

private theorem eval_circle_sub_le (J : ℕ) (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ J)
    (x v : EuclideanSpace ℝ (Fin 3)) (B : ℝ) (hB : ∀ t : ℝ, |eval (fun i => Real.cos t * x i + Real.sin t * v i) q| ≤ B) (φ : ℝ) :
    |eval (fun i => Real.cos φ * x i + Real.sin φ * v i) q - eval (fun i => Real.cos 0 * x i + Real.sin 0 * v i) q| ≤
      9 * J * B * |φ| := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun t => ((eval (fun i => Real.cos t * x i + Real.sin t * v i) q : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℂ, ∑ j ∈ Finset.Icc (-(J : ℤ)) J, e j • waveE j = F := by
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).1 (eval_circle_mem J q hq x v)
    refine ⟨fun j => if h : j ∈ Finset.Icc (-(J : ℤ)) J then c' ⟨j, h⟩ else 0, ?_⟩
    rw [hF, ← hc', ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.coe_mem, dite_true, Subtype.coe_eta]
  have hF' : F = fun t : ℝ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, e j * Complex.exp (Complex.I * j * t) := by
    rw [← he]
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, waveE]
  have hFB : ∀ t : ℝ, ‖∑ j ∈ Finset.Icc (-(J : ℤ)) J, e j * Complex.exp (Complex.I * j * t)‖ ≤ B := by
    intro t
    have h1 : ∑ j ∈ Finset.Icc (-(J : ℤ)) J, e j * Complex.exp (Complex.I * j * t) = F t := by rw [hF']
    rw [h1, hF, Complex.norm_real, Real.norm_eq_abs]
    exact hB t
  have hder : ∀ t : ℝ, ‖deriv F t‖ ≤ 9 * J * B := by
    intro t
    rw [hF']
    exact trig_poly_deriv_le J e B hFB t
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ F t := by
    intro t
    rw [hF']
    exact (hasDerivAt_trig_sum _ e t).differentiableAt
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := F) (s := Set.univ) (x := 0) (y := φ)
    (fun t _ => hdiff t) (fun t _ => hder t) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [hF, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv
  exact hmv

set_option maxHeartbeats 1000000 in
/-- The spherical Bernstein estimate needed by the net argument.
Restriction to a great circle and `trig_poly_deriv_le` give the factor
`9 * (π / 2)`, which is smaller than `15`. -/
private theorem polynomial_sphere_lipschitz
    (J : ℕ) (hJ : 1 ≤ J)
    (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ J)
    (B : ℝ)
    (hB : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 →
      |eval (fun i => w i) q| ≤ B)
    (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |eval (fun i => x i) q - eval (fun i => y i) q| ≤
      15 * (J : ℝ) * B * ‖x - y‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJB : B ≤ J * B := le_mul_of_one_le_left hB0 hJ1
  set c : ℝ := inner ℝ x y with hc
  have hdist : ‖x - y‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  rcases le_or_gt 1 ‖x - y‖ with hfar | hnear
  · have h1 : |eval (fun i => x i) q - eval (fun i => y i) q| ≤ B + B :=
      (abs_sub _ _).trans (add_le_add (hB x hx) (hB y hy))
    have h2 : 15 * ((J : ℝ) * B) * 1 ≤ 15 * ((J : ℝ) * B) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hfar (by positivity)
    nlinarith
  have hc1 : 1 / 2 < c := by nlinarith [norm_nonneg (x - y)]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg ‖x - y‖]
  rcases eq_or_lt_of_le hc2 with hc3 | hc3
  · have : ‖x - y‖ = 0 := by nlinarith [sq_nonneg ‖x - y‖, norm_nonneg (x - y)]
    rw [norm_eq_zero, sub_eq_zero] at this
    rw [this]
    simp
  set s : ℝ := √(1 - c ^ 2) with hs
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  set v : EuclideanSpace ℝ (Fin 3) := s⁻¹ • (y - c • x) with hv
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : inner ℝ y y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hxv : inner ℝ x v = (0 : ℝ) := by
    rw [hv, inner_smul_right, inner_sub_right, inner_smul_right, hxx]
    ring
  have hvv : ‖v‖ ^ 2 = 1 := by
    have : ‖y - c • x‖ ^ 2 = s ^ 2 := by
      rw [norm_sub_sq_real, hy, norm_smul, hx, inner_smul_right, real_inner_comm, ← hc, hs2, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [hv, norm_smul, mul_pow, this, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, inv_mul_cancel₀ (by positivity)]
  have hcircle : ∀ t : ℝ, ‖Real.cos t • x + Real.sin t • v‖ = 1 := by
    intro t
    have h : ‖Real.cos t • x + Real.sin t • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxv, mul_pow, mul_pow, hvv, hx,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have := Real.cos_sq_add_sin_sq t
      linear_combination this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set φ : ℝ := Real.arccos c with hφ
  have hcos : Real.cos φ = c := Real.cos_arccos (by linarith) hc2
  have hsin : Real.sin φ = s := Real.sin_arccos c
  have hyφ : y = Real.cos φ • x + Real.sin φ • v := by
    rw [hcos, hsin, hv, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    abel
  have hmv := eval_circle_sub_le J q hq x v B (fun t => hB (Real.cos t • x + Real.sin t • v) (hcircle t)) φ
  have hF0 : eval (fun i => Real.cos 0 * x i + Real.sin 0 * v i) q = eval (fun i => x i) q := by
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  have hF1 : eval (fun i => Real.cos φ * x i + Real.sin φ * v i) q = eval (fun i => y i) q := by
    have h1 : (fun i => y i) = fun i => Real.cos φ * x i + Real.sin φ * v i := by
      funext i
      exact congrFun (congrArg WithLp.ofLp hyφ) i
    rw [h1]
  rw [hF0, hF1, abs_sub_comm] at hmv
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg c
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi c
  have hhalf : φ ≤ Real.pi / 2 * ‖x - y‖ := by
    have h1 := Real.mul_le_sin (x := φ / 2) (by linarith) (by linarith)
    have h2 : ‖x - y‖ ^ 2 = (2 * Real.sin (φ / 2)) ^ 2 := by
      rw [hdist, ← hcos]
      have := Real.cos_sq' (φ / 2)
      have h3 := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h3
      nlinarith
    have h4 : 0 ≤ 2 * Real.sin (φ / 2) := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ / 2) (by linarith) (by linarith)
      linarith
    have h3 : ‖x - y‖ = 2 * Real.sin (φ / 2) := (sq_eq_sq₀ (norm_nonneg _) h4).1 h2
    rw [h3]
    have hπ := Real.pi_pos
    have h5 : 2 / Real.pi * (φ / 2) * Real.pi = φ := by field_simp
    nlinarith
  rw [abs_of_nonneg hφ0] at hmv
  refine hmv.trans ?_
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have h9 : 0 ≤ 9 * (J : ℝ) * B := by positivity
  calc 9 * (J : ℝ) * B * φ ≤ 9 * (J : ℝ) * B * (Real.pi / 2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hhalf h9
    _ ≤ 15 * (J : ℝ) * B * ‖x - y‖ := by
      have : 0 ≤ (J : ℝ) * B * ‖x - y‖ := by positivity
      nlinarith

/-- A geometric covering lemma, independent of polynomials. -/
private theorem exists_sphere_net_quadratic :
    ∃ C : ℕ, ∀ J : ℕ, 1 ≤ J →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 3)),
        S.card ≤ C * J ^ 2 ∧
        (∀ y ∈ S, ‖y‖ = 1) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
          ∃ y ∈ S, ‖x - y‖ ≤ 1 / (30 * (J : ℝ)) := by
  classical
  refine ⟨6 * (3 * 120) ^ 2, fun J hJ => ?_⟩
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set K : ℤ := 120 * J with hK
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK]
    push_cast
    linarith
  have hK0 : (0 : ℝ) < K := by linarith
  let g : Fin 3 × Bool × ℤ × ℤ → EuclideanSpace ℝ (Fin 3) := fun w =>
    WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) w.1 (if w.2.1 then 1 else -1) ![(w.2.2.1 : ℝ) / K, (w.2.2.2 : ℝ) / K])
  let I : Finset (Fin 3 × Bool × ℤ × ℤ) := Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  have hg1 : ∀ w, 1 ≤ ‖g w‖ := by
    intro w
    have h1 : ‖g w w.1‖ ≤ ‖g w‖ := PiLp.norm_apply_le (g w) w.1
    have h2 : g w w.1 = if w.2.1 then 1 else -1 := by simp [g]
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    split_ifs <;> simp
  refine ⟨I.image fun w => ‖g w‖⁻¹ • g w, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have hcard : I.card = 3 * (2 * ((2 * K + 1).toNat * (2 * K + 1).toNat)) := by
      simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, Int.card_Icc]
      congr 3 <;> congr 1 <;> ring
    rw [hcard]
    have : (2 * K + 1).toNat ≤ 3 * 120 * J := by omega
    calc _ ≤ 3 * (2 * ((3 * 120 * J) * (3 * 120 * J))) := by gcongr
      _ = _ := by ring
  · intro y hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    have := hg1 w
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  · intro x hx
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |x i|) Finset.univ_nonempty
    have hi : ∀ j, |x j| ≤ |x i| := fun j => hi j (Finset.mem_univ j)
    have hpos : 0 < |x i| := by
      by_contra h0
      have h0 : |x i| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
      have : x = 0 := by
        ext j
        have := hi j
        rw [h0] at this
        simpa using this
      rw [this] at hx
      simp at hx
    set τ := |x i| with hτ
    set u : EuclideanSpace ℝ (Fin 3) := τ⁻¹ • x with hu
    have hxu : x = ‖u‖⁻¹ • u := by
      rw [hu, norm_smul, hx, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_inv, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]
    have hule : ∀ j, |u j| ≤ 1 := by
      intro j
      have : u j = τ⁻¹ * x j := rfl
      rw [this, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
      exact hi j
    have hui : u i = 1 ∨ u i = -1 := by
      have : |u i| = 1 := by
        have : u i = τ⁻¹ * x i := rfl
        rw [this, abs_mul, abs_inv, abs_of_pos hpos, ← hτ, inv_mul_cancel₀ hpos.ne']
      exact eq_or_eq_neg_of_abs_eq this
    let k : Fin 2 → ℤ := fun j => ⌊(K : ℝ) * u (i.succAbove j)⌋
    have hk : ∀ j, k j ∈ Finset.Icc (-K) K := by
      intro j
      have h1 := abs_le.1 (hule (i.succAbove j))
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.2 ?_
        push_cast
        nlinarith
      · have : (⌊(K : ℝ) * u (i.succAbove j)⌋ : ℝ) ≤ K := (Int.floor_le _).trans (by nlinarith)
        exact_mod_cast this
    have hkerr : ∀ j, (u (i.succAbove j) - (k j : ℝ) / K) ^ 2 ≤ (1 / K) ^ 2 := by
      intro j
      have h1 := Int.floor_le ((K : ℝ) * u (i.succAbove j))
      have h2 := Int.lt_floor_add_one ((K : ℝ) * u (i.succAbove j))
      have h3 : u (i.succAbove j) - (k j : ℝ) / K = ((K : ℝ) * u (i.succAbove j) - k j) / K := by
        field_simp
      rw [h3]
      refine pow_le_pow_left₀ (div_nonneg (by simpa [k] using h1) hK0.le) ?_ 2
      gcongr
      have : (k j : ℝ) = ⌊(K : ℝ) * u (i.succAbove j)⌋ := rfl
      linarith
    let w : Fin 3 × Bool × ℤ × ℤ := (i, decide (u i = 1), k 0, k 1)
    have hw : w ∈ I := by
      simp only [I, w, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hk 0, hk 1⟩
    refine ⟨_, Finset.mem_image_of_mem _ hw, ?_⟩
    have hug : ‖u - g w‖ ≤ 2 / K := by
      have h1 : ‖u - g w‖ ^ 2 ≤ (2 / K) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
        have e1 : (u - g w) i = 0 := by
          have : (u - g w) i = u i - g w i := rfl
          rw [this]
          have h2 : g w i = if decide (u i = 1) then 1 else -1 := by simp [g, w]
          rw [h2]
          rcases hui with h | h
          · simp [h]
          · rw [h]
            norm_num
        have e2 : ∀ j : Fin 2, (u - g w) (i.succAbove j) = u (i.succAbove j) - (k j : ℝ) / K := by
          intro j
          have : (u - g w) (i.succAbove j) = u (i.succAbove j) - g w (i.succAbove j) := rfl
          rw [this]
          congr 1
          fin_cases j <;> simp [g, w]
        rw [e1, Fin.sum_univ_two, e2, e2]
        have a0 := hkerr 0
        have a1 := hkerr 1
        have : (2 / (K : ℝ)) ^ 2 = 4 * (1 / K) ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg (1 / (K : ℝ))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
    have hu1 : 1 ≤ ‖u‖ := by
      rw [hu, norm_smul, hx, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
      refine (one_le_inv₀ hpos).2 ?_
      have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      rwa [hx, Real.norm_eq_abs] at h1
    have hg := hg1 w
    have h3 : x - ‖g w‖⁻¹ • g w = ‖u‖⁻¹ • (u - g w) + (‖u‖⁻¹ - ‖g w‖⁻¹) • g w := by
      conv_lhs => rw [hxu]
      rw [smul_sub, sub_smul]
      abel
    have hu0 : 0 < ‖u‖ := by linarith
    have hg0 : 0 < ‖g w‖ := by linarith
    have h4 : ‖(‖u‖⁻¹ - ‖g w‖⁻¹) • g w‖ ≤ ‖u - g w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have e1 : ‖u‖⁻¹ - ‖g w‖⁻¹ = (‖g w‖ - ‖u‖) / (‖u‖ * ‖g w‖) := by field_simp
      rw [e1, abs_div, abs_of_pos (mul_pos hu0 hg0), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hu0 hg0)]
      have h5 : |‖g w‖ - ‖u‖| ≤ ‖u - g w‖ := by
        rw [norm_sub_rev]
        exact abs_norm_sub_norm_le _ _
      have h6 : |‖g w‖ - ‖u‖| * ‖g w‖ ≤ ‖u - g w‖ * ‖g w‖ := mul_le_mul_of_nonneg_right h5 hg0.le
      have h7 : ‖u - g w‖ * ‖g w‖ * 1 ≤ ‖u - g w‖ * ‖g w‖ * ‖u‖ := mul_le_mul_of_nonneg_left hu1 (by positivity)
      nlinarith
    have h5 : ‖‖u‖⁻¹ • (u - g w)‖ ≤ ‖u - g w‖ := by
      rw [norm_smul, norm_inv, norm_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu1)
    calc ‖x - ‖g w‖⁻¹ • g w‖ ≤ ‖u - g w‖ + ‖u - g w‖ := by
          rw [h3]
          exact (norm_add_le _ _).trans (add_le_add h5 h4)
      _ ≤ 2 / K + 2 / K := add_le_add hug hug
      _ = 1 / (30 * (J : ℝ)) := by
          rw [hK]
          push_cast
          field_simp
          norm_num

/-- A sufficiently fine spherical net is norming: take a maximizer on the
sphere and absorb the variation from that maximizer to a net point. -/
private theorem polynomial_norming_of_sphere_net
    (J : ℕ) (hJ : 1 ≤ J)
    (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ y ∈ S, ‖y‖ = 1)
    (hnet : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 →
      ∃ y ∈ S, ‖z - y‖ ≤ 1 / (30 * (J : ℝ)))
    (q : MvPolynomial (Fin 3) ℝ) (hq : q.totalDegree ≤ J)
    (M : ℝ) (hM : ∀ y ∈ S, |eval (fun i => y i) q| ≤ M)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    |eval (fun i => x i) q| ≤ 2 * M := by
  classical
  have hJpos : 0 < (J : ℝ) := by
    exact_mod_cast (show 0 < J by omega)
  have hnonempty :
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty := by
    refine ⟨x, ?_⟩
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  obtain ⟨z, hz, hzmax⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_isMaxOn
      hnonempty ((continuous_polynomial_eval q).abs.continuousOn)
  have hznorm : ‖z‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  let B : ℝ := |eval (fun i => z i) q|
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact abs_nonneg _
  have hB : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 →
      |eval (fun i => w i) q| ≤ B := by
    intro w hw
    apply hzmax
    simpa only [Metric.mem_sphere, dist_zero_right] using hw
  obtain ⟨y, hyS, hzy⟩ := hnet z hznorm
  have hvariation :
      |eval (fun i => z i) q - eval (fun i => y i) q| ≤
        15 * (J : ℝ) * B * ‖z - y‖ :=
    polynomial_sphere_lipschitz J hJ q hq B hB z y hznorm (hS y hyS)
  have hscale :
      15 * (J : ℝ) * B * (1 / (30 * (J : ℝ))) = B / 2 := by
    field_simp [ne_of_gt hJpos] <;> ring
  have hvariation_half :
      |eval (fun i => z i) q - eval (fun i => y i) q| ≤ B / 2 := by
    calc
      _ ≤ 15 * (J : ℝ) * B * ‖z - y‖ := hvariation
      _ ≤ 15 * (J : ℝ) * B * (1 / (30 * (J : ℝ))) :=
        mul_le_mul_of_nonneg_left hzy (by positivity)
      _ = B / 2 := hscale
  have htriangle :
      B ≤ |eval (fun i => z i) q - eval (fun i => y i) q| +
        |eval (fun i => y i) q| := by
    change |eval (fun i => z i) q| ≤ _
    calc
      |eval (fun i => z i) q| =
          |(eval (fun i => z i) q - eval (fun i => y i) q) +
            eval (fun i => y i) q| := by
        rw [sub_add_cancel]
      _ ≤ |eval (fun i => z i) q - eval (fun i => y i) q| +
          |eval (fun i => y i) q| := abs_add_le _ _
  have hBbound : B ≤ 2 * M := by
    have hyM := hM y hyS
    linarith
  exact (hB x hx).trans hBbound

theorem exists_norming_mesh :
    ∃ C : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), S.card ≤ C * J ^ 2 ∧ (∀ x ∈ S, ‖x‖ = 1) ∧
      ∀ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ J → ∀ M : ℝ, (∀ y ∈ S, |eval (fun i => y i) q| ≤ M) →
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → |eval (fun i => x i) q| ≤ 2 * M := by
  obtain ⟨C, hC⟩ := exists_sphere_net_quadratic
  refine ⟨C, ?_⟩
  intro J hJ
  obtain ⟨S, hcard, hS, hnet⟩ := hC J hJ
  refine ⟨S, hcard, hS, ?_⟩
  intro q hq M hM x hx
  exact polynomial_norming_of_sphere_net J hJ S hS hnet q hq M hM x hx

/-- Differentiating evaluation while varying just one coordinate gives `pderiv`. -/
private theorem hasDerivAt_eval_update
    (q : MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => eval (Function.update x i s) q)
      (eval (Function.update x i t) (pderiv i q)) t := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      simpa using (hasDerivAt_const t a)
  | add p q hp hq =>
      have heq :
          (fun s : ℝ => eval (Function.update x i s) (p + q)) =
          (fun s : ℝ => eval (Function.update x i s) p) +
          (fun s : ℝ => eval (Function.update x i s) q) := by
        funext s
        simp only [Pi.add_apply, map_add]
      rw [heq]
      convert hp.add hq using 1 <;> simp only [map_add]
  | mul_X p j hp =>
      by_cases hij : i = j
      · subst j
        have heq :
            (fun s : ℝ => eval (Function.update x i s) (p * X i)) =
            (fun s : ℝ => eval (Function.update x i s) p) * id := by
          funext s
          simp [Pi.mul_apply]
        rw [heq]
        convert hp.mul (hasDerivAt_id t) using 1 <;>
          simp [Derivation.leibniz, smul_eq_mul, pderiv_X,
            add_comm, mul_comm]
      · have heq :
            (fun s : ℝ => eval (Function.update x i s) (p * X j)) =
            (fun s : ℝ => eval (Function.update x i s) p) *
            (fun _ : ℝ => x j) := by
          funext s
          simp [Pi.mul_apply, hij, Ne.symm hij]
        rw [heq]
        convert hp.mul (hasDerivAt_const t (x j)) using 1 <;>
          simp [Derivation.leibniz, smul_eq_mul, pderiv_X,
            hij, Ne.symm hij, mul_comm]

/-- The same coordinate restriction has the expected second derivative. -/
private theorem hasDerivAt_deriv_eval_update
    (q : MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt
      (deriv (fun s : ℝ => eval (Function.update x i s) q))
      (eval (Function.update x i t) (pderiv i (pderiv i q))) t := by
  have hderiv :
      deriv (fun s : ℝ => eval (Function.update x i s) q) =
        (fun s : ℝ => eval (Function.update x i s) (pderiv i q)) := by
    funext s
    exact (hasDerivAt_eval_update q x i s).deriv
  rw [hderiv]
  exact hasDerivAt_eval_update (pderiv i q) x i t

/-- The remaining purely one-dimensional second derivative test. -/
private theorem second_deriv_nonpos_of_isLocalMax
    (f : ℝ → ℝ) (a b : ℝ)
    (hf : Differentiable ℝ f) (hmax : IsLocalMax f a)
    (hsecond : HasDerivAt (deriv f) b a) :
    b ≤ 0 := by
  by_contra hb
  have hbpos : 0 < b := lt_of_not_ge hb
  have hsign :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := deriv f) (x₀ := a)
      (by
        rw [hsecond.deriv]
        exact hbpos)
      hmax.deriv_eq_zero
  have hmin : IsLocalMin f a :=
    isLocalMin_of_sign_deriv (hf a).continuousAt
      (nhdsWithin_le_nhds hsign)
  have heq : f =ᶠ[nhds a] (fun _ : ℝ => f a) := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hderiv :
      deriv f =ᶠ[nhds a] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [heq.eventually_nhds] with y hy
    have hy' : f =ᶠ[nhds y] (fun _ : ℝ => f a) := hy
    simpa only [deriv_const] using hy'.deriv_eq
  have hzero : deriv (deriv f) a = 0 := by
    simpa only [deriv_const] using hderiv.deriv_eq
  rw [hsecond.deriv] at hzero
  exact (ne_of_gt hbpos) hzero

/-- A local maximum remains a local maximum on a coordinate line. -/
private theorem isLocalMax_eval_update
    (q : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hmax : IsLocalMax
      (fun y : EuclideanSpace ℝ (Fin 3) => eval (fun j => y j) q) x)
    (i : Fin 3) :
    IsLocalMax
      (fun t : ℝ => eval (Function.update (fun j => x j) i t) q)
      (x i) := by
  classical
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => x + (t - x i) • v
  have hγ : Continuous γ := by
    dsimp [γ]
    fun_prop
  have hγt : Filter.Tendsto γ (nhds (x i)) (nhds x) := by
    have hc :
        Filter.Tendsto γ (nhds (x i)) (nhds (γ (x i))) :=
      hγ.continuousAt
    simpa only [γ, sub_self, zero_smul, add_zero] using hc
  have hcoord (t : ℝ) :
      (fun j => γ t j) = Function.update (fun j => x j) i t := by
    funext j
    change x j +
      (t - x i) * Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) j =
      Function.update (fun j => x j) i t j
    by_cases hji : j = i
    · subst j
      simp [Pi.single_apply] <;> ring
    · simp [Pi.single_apply, hji, Ne.symm hji]
  have hself :
      Function.update (fun j => x j) i (x i) = (fun j => x j) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, Ne.symm hji]
  change ∀ᶠ t in nhds (x i),
    eval (Function.update (fun j => x j) i t) q ≤
      eval (Function.update (fun j => x j) i (x i)) q
  rw [hself]
  have hevent :
      ∀ᶠ t in nhds (x i),
        eval (fun j => γ t j) q ≤ eval (fun j => x j) q :=
    hγt.eventually hmax
  filter_upwards [hevent] with t ht
  simpa only [hcoord t] using ht

/-- At a local maximum, the sum of the evaluated second partial derivatives
is nonpositive. -/
private theorem polynomial_eval_laplacian_nonpos_of_isLocalMax
    (q : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hmax : IsLocalMax
      (fun y : EuclideanSpace ℝ (Fin 3) => eval (fun j => y j) q) x) :
    (∑ i : Fin 3, eval (fun j => x j) (pderiv i (pderiv i q))) ≤ 0 := by
  classical
  apply Finset.sum_nonpos
  intro i hi
  have hd :
      eval (Function.update (fun j => x j) i (x i))
        (pderiv i (pderiv i q)) ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax
      (fun t : ℝ => eval (Function.update (fun j => x j) i t) q)
      (x i) _
      (fun t =>
        (hasDerivAt_eval_update q (fun j => x j) i t).differentiableAt)
      (isLocalMax_eval_update q x hmax i)
      (hasDerivAt_deriv_eval_update q (fun j => x j) i (x i))
  simpa using hd

/-- The local differential obstruction needed for the maximum principle:
adding a positive multiple of the squared norm prevents a local maximum. -/
private theorem harmonic_poly_not_isLocalMax_add_norm_sq
    (q : MvPolynomial (Fin 3) ℝ)
    (hq : ∑ i, pderiv i (pderiv i q) = 0)
    (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsLocalMax
      (fun y : EuclideanSpace ℝ (Fin 3) =>
        eval (fun i => y i) q + ε * ‖y‖ ^ 2) x := by
  classical
  intro hmax
  have hnorm (y : EuclideanSpace ℝ (Fin 3)) :
      ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      Real.norm_eq_abs, add_assoc]
  let r : MvPolynomial (Fin 3) ℝ :=
    q + C ε * ((X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2)
  have heval (y : EuclideanSpace ℝ (Fin 3)) :
      eval (fun i => y i) r =
        eval (fun i => y i) q + ε * ‖y‖ ^ 2 := by
    dsimp [r]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X]
    rw [hnorm y]
  have hrmax :
      IsLocalMax
        (fun y : EuclideanSpace ℝ (Fin 3) => eval (fun i => y i) r) x := by
    simpa only [heval] using hmax
  have hderiv (i : Fin 3) :
      pderiv i (pderiv i r) =
        pderiv i (pderiv i q) + C (2 * ε) := by
    have hC : (C (2 * ε) : MvPolynomial (Fin 3) ℝ) = C ε + C ε := by
      rw [two_mul, map_add]
    rw [hC]
    fin_cases i <;>
      simp [r, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X] <;>
      ring
  have hqeval :
      (∑ i : Fin 3, eval (fun j => x j) (pderiv i (pderiv i q))) = 0 := by
    rw [← map_sum, hq, map_zero]
  have hsum :
      (∑ i : Fin 3, eval (fun j => x j) (pderiv i (pderiv i r))) =
        6 * ε := by
    simp_rw [hderiv, map_add, eval_C]
    rw [Finset.sum_add_distrib, hqeval]
    simp [Fin.sum_univ_succ] <;> ring
  have hnonpos :=
    polynomial_eval_laplacian_nonpos_of_isLocalMax r x hrmax
  rw [hsum] at hnonpos
  linarith

/-- The one-sided maximum principle at strictly interior points suffices. -/
private theorem harmonic_poly_le_of_norm_lt_one
    (q : MvPolynomial (Fin 3) ℝ)
    (hq : ∑ i, pderiv i (pderiv i q) = 0) (M : ℝ)
    (hM : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
      eval (fun i => y i) q ≤ M)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ < 1) :
    eval (fun i => x i) q ≤ M := by
  by_contra hnot
  have hgap : M < eval (fun i => x i) q := lt_of_not_ge hnot
  let ε : ℝ := (eval (fun i => x i) q - M) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hMx : M + ε < eval (fun i => x i) q := by
    dsimp [ε]
    linarith
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y => eval (fun i => y i) q + ε * ‖y‖ ^ 2
  have hg : Continuous g :=
    (continuous_polynomial_eval q).add
      (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨z, hz, hzmax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_isMaxOn
      (by exact ⟨0, by simp⟩) hg.continuousOn
  have hxball : x ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_lt hx
  have hxz : g x ≤ g z := hzmax hxball
  have hznormle : ‖z‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hxlower : eval (fun i => x i) q ≤ g x := by
    have hnonneg : 0 ≤ ε * ‖x‖ ^ 2 :=
      mul_nonneg (le_of_lt hε) (sq_nonneg _)
    change eval (fun i => x i) q ≤
      eval (fun i => x i) q + ε * ‖x‖ ^ 2
    linarith
  have hzlt : ‖z‖ < 1 := by
    by_contra hnotlt
    have hznorm : ‖z‖ = 1 :=
      le_antisymm hznormle (le_of_not_gt hnotlt)
    have hbound : g z ≤ M + ε := by
      change eval (fun i => z i) q + ε * ‖z‖ ^ 2 ≤ M + ε
      rw [hznorm]
      nlinarith [hM z hznorm]
    exact (not_le_of_gt hMx) (hxlower.trans (hxz.trans hbound))
  apply harmonic_poly_not_isLocalMax_add_norm_sq q hq ε hε z
  change ∀ᶠ y in nhds z, g y ≤ g z
  have hnbhd :
      {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ < 1} ∈ nhds z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hzlt
  filter_upwards [hnbhd] with y hy
  apply hzmax
  simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_lt hy

theorem harmonic_poly_max (q : MvPolynomial (Fin 3) ℝ) (hq : ∑ i, pderiv i (pderiv i q) = 0) (M : ℝ)
    (hM : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → |eval (fun i => x i) q| ≤ M)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1) : |eval (fun i => x i) q| ≤ M := by
  by_cases hboundary : ‖x‖ = 1
  · exact hM x hboundary
  have hinterior : ‖x‖ < 1 :=
    (lt_or_eq_of_le hx).resolve_right hboundary
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hqneg : ∑ i, pderiv i (pderiv i (-q)) = 0 := by
      simpa only [map_neg, Finset.sum_neg_distrib, neg_eq_zero] using hq
    have hneg : eval (fun i => x i) (-q) ≤ M :=
      harmonic_poly_le_of_norm_lt_one (-q) hqneg M
        (by
          intro y hy
          simpa only [map_neg] using
            (neg_le_abs (eval (fun i => y i) q)).trans (hM y hy))
        x hinterior
    have hneg' : -eval (fun i => x i) q ≤ M := by
      simpa only [map_neg] using hneg
    linarith
  · exact harmonic_poly_le_of_norm_lt_one q hq M
      (fun y hy => (le_abs_self _).trans (hM y hy)) x hinterior

end MaxwellCapacity
