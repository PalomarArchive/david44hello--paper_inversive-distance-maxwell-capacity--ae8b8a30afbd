/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.HarmAddition
public import MaxwellCapacity.Harmonics.HarmRecursion
public import MaxwellCapacity.Waves.WaveDefs

/-! The generating function of the solid harmonics of one order, and their squares at a point. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat

namespace MaxwellCapacity

private theorem harm_zero_zero (x : E3) :
    harm 0 0 x = 1 := by
  simp [harm, deg, intervalIntegral.integral_const, Algebra.smul_def,
    Real.pi_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  field_simp [hpi] <;> ring

private theorem harm_origin_of_pos (m : ℤ) (i : ℕ)
    (hdeg : 0 < deg m i) :
    harm m i (0 : E3) = 0 := by
  simp [harm, cdot, ne_of_gt hdeg]

private theorem cdot_real_smul (w : Fin 3 → ℂ) (r : ℝ) (x : E3) :
    cdot w (r • x) = (r : ℂ) * cdot w x := by
  have hcoord (j : Fin 3) : (r • x) j = r * x j := rfl
  unfold cdot
  simp only [hcoord, Complex.ofReal_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem harm_real_smul (m : ℤ) (i : ℕ) (r : ℝ) (x : E3) :
    harm m i (r • x) = (r : ℂ) ^ deg m i * harm m i x := by
  unfold harm
  simp_rw [cdot_real_smul, mul_pow, mul_div_assoc, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem cdot_waveVec_eq (x : E3) (α : ℝ) :
    cdot (waveVec 1 1 α) x =
      (x 2 : ℂ) +
        I * ((x 0 : ℂ) * (Real.cos α : ℂ) +
          (x 1 : ℂ) * (Real.sin α : ℂ)) := by
  simp [cdot, waveVec, Fin.sum_univ_succ] <;> ring

private theorem cdot_waveVec_axis (x : E3)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) (α : ℝ) :
    cdot (waveVec 1 1 α) x = (x 2 : ℂ) := by
  simp [cdot, waveVec, Fin.sum_univ_succ, hx0, hx1]

private theorem integral_cexp_neg_int (m : ℤ) (hm : m ≠ 0) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      cexp (-(I * m * α))) = 0 := by
  have hmC : (m : ℂ) ≠ 0 := by
    exact_mod_cast hm
  have hc : -(I * (m : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero I_ne_zero hmC)
  have hphase (α : ℝ) :
      -(I * (m : ℂ) * (α : ℂ)) =
        (-(I * (m : ℂ))) * (α : ℂ) := by
    ring
  have hend :
      cexp ((-(I * (m : ℂ))) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq :
        (-(I * (m : ℂ))) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  simp_rw [hphase]
  have hint :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        cexp ((-(I * (m : ℂ))) * (α : ℂ))) =
        (cexp ((-(I * (m : ℂ))) * ((2 * Real.pi : ℝ) : ℂ)) -
          cexp ((-(I * (m : ℂ))) * ((0 : ℝ) : ℂ))) /
          (-(I * (m : ℂ))) := by
    first
    | exact integral_exp_mul_complex hc
    | exact intervalIntegral.integral_exp_mul_complex hc
  rw [hint, hend]
  simp

private theorem integral_cexp_neg_int_eq (m : ℤ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      cexp (-(I * m * α))) =
        if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [intervalIntegral.integral_const, Algebra.smul_def]
  · simp [hm, integral_cexp_neg_int m hm]

private theorem cdot_waveVec_fourier (x : E3) (α : ℝ) :
    cdot (waveVec 1 1 α) x =
      (x 2 : ℂ) +
        (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ)) *
          cexp (-(I * (-1 : ℤ) * α)) +
        (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ)) *
          cexp (-(I * (1 : ℤ) * α)) := by
  have hp :
      cexp (-(I * (-1 : ℤ) * α)) =
        (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
    have heq :
        -(I * ((-1 : ℤ) : ℂ) * (α : ℂ)) = (α : ℂ) * I := by
      push_cast <;> ring
    rw [heq, Complex.exp_mul_I]
    simp <;> ring
  have hn :
      cexp (-(I * (1 : ℤ) * α)) =
        (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
    have heq :
        -(I * ((1 : ℤ) : ℂ) * (α : ℂ)) =
          ((-α : ℝ) : ℂ) * I := by
      push_cast <;> ring
    rw [heq, Complex.exp_mul_I]
    simp [sub_eq_add_neg] <;> ring
  have hI3 : (I : ℂ) ^ 3 = -I := by
    norm_num [pow_succ, I_sq]
  rw [cdot_waveVec_eq, hp, hn]
  ring_nf <;> simp [I_sq, hI3] <;> ring

private theorem integral_cdot_phase (m : ℤ) (x : E3) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      cdot (waveVec 1 1 α) x * cexp (-(I * m * α))) =
        (x 2 : ℂ) * (if m = 0 then 2 * (Real.pi : ℂ) else 0) +
        ((I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ))) *
          (if m - 1 = 0 then 2 * (Real.pi : ℂ) else 0) +
        ((I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ))) *
          (if m + 1 = 0 then 2 * (Real.pi : ℂ) else 0) := by
  let a : ℂ := (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ))
  let b : ℂ := (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ))
  have hphase (p q : ℤ) (α : ℝ) :
      cexp (-(I * p * α)) * cexp (-(I * q * α)) =
        cexp (-(I * (p + q : ℤ) * α)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast <;> ring
  have hm1 : (-1 : ℤ) + m = m - 1 := by omega
  have hp1 : (1 : ℤ) + m = m + 1 := by omega
  have hpoint (α : ℝ) :
      cdot (waveVec 1 1 α) x * cexp (-(I * m * α)) =
        (x 2 : ℂ) * cexp (-(I * m * α)) +
          a * cexp (-(I * (m - 1 : ℤ) * α)) +
          b * cexp (-(I * (m + 1 : ℤ) * α)) := by
    calc
      _ = (x 2 : ℂ) * cexp (-(I * m * α)) +
          a * (cexp (-(I * (-1 : ℤ) * α)) *
            cexp (-(I * m * α))) +
          b * (cexp (-(I * (1 : ℤ) * α)) *
            cexp (-(I * m * α))) := by
              rw [cdot_waveVec_fourier]
              dsimp only [a, b]
              ring
      _ = _ := by rw [hphase, hphase, hm1, hp1]
  have hc (k : ℤ) (c : ℂ) :
      IntervalIntegrable
        (fun α : ℝ => c * cexp (-(I * k * α)))
        volume 0 (2 * Real.pi) := by
    have hcont :
        Continuous (fun α : ℝ => c * cexp (-(I * k * α))) := by
      fun_prop
    exact hcont.intervalIntegrable _ _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add
      ((hc m (x 2 : ℂ)).add (hc (m - 1) a)) (hc (m + 1) b),
    intervalIntegral.integral_add (hc m (x 2 : ℂ)) (hc (m - 1) a)]
  simp_rw [intervalIntegral.integral_const_mul, integral_cexp_neg_int_eq]
  rfl

private theorem harm_nonzero_order_axis (m : ℤ) (i : ℕ)
    (hm : m ≠ 0) (x : E3) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    harm m i x = 0 := by
  unfold harm
  simp_rw [cdot_waveVec_axis x hx0 hx1]
  rw [intervalIntegral.integral_const_mul, integral_cexp_neg_int m hm]
  simp

private theorem harm_zero_order_axis (i : ℕ) (x : E3)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    harm 0 i x =
      (√(2 * (i : ℝ) + 1) : ℂ) * (x 2 : ℂ) ^ i := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hfact : (i ! : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero i
  have hnormal :
      √(((2 * i + 1) * i ! * i ! : ℕ) : ℝ) =
        √(2 * (i : ℝ) + 1) * (i ! : ℝ) := by
    have hcast :
        (((2 * i + 1) * i ! * i ! : ℕ) : ℝ) =
          (2 * (i : ℝ) + 1) * (i ! : ℝ) ^ 2 := by
      push_cast
      ring
    rw [hcast,
      Real.sqrt_mul (show 0 ≤ 2 * (i : ℝ) + 1 by positivity),
      Real.sqrt_sq (show 0 ≤ (i ! : ℝ) by positivity)]
  unfold harm
  simp_rw [cdot_waveVec_axis x hx0 hx1]
  simp only [deg, Int.natAbs_zero, Nat.add_zero, Nat.mul_zero,
    Int.cast_zero, mul_zero, zero_mul, neg_zero, exp_zero, mul_one]
  rw [hnormal, intervalIntegral.integral_const]
  simp [Algebra.smul_def]
  <;> field_simp [hpi, hfact]
  <;> ring

private theorem harm_zero_one (x : E3) :
    harm 0 1 x = (√(3 : ℝ) : ℂ) * (x 2 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hint := integral_cdot_phase (0 : ℤ) x
  norm_num at hint
  norm_num [harm, deg, hint] <;> field_simp [hpi] <;> ring

private theorem harm_one_zero (x : E3) :
    harm 1 0 x =
      (√(6 : ℝ) : ℂ) * (I / 2) *
        ((x 0 : ℂ) - I * (x 1 : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hint := integral_cdot_phase (1 : ℤ) x
  norm_num at hint
  norm_num [harm, deg, hint] <;> field_simp [hpi] <;> ring

private theorem harm_neg_one_zero (x : E3) :
    harm (-1) 0 x =
      (√(6 : ℝ) : ℂ) * (I / 2) *
        ((x 0 : ℂ) + I * (x 1 : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hint := integral_cdot_phase (-1 : ℤ) x
  norm_num at hint
  norm_num [harm, deg, hint] <;> field_simp [hpi] <;> ring

private theorem complex_norm_sq_coordinates (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  first
  | simpa [Complex.normSq_apply, pow_two] using (Complex.sq_norm z)
  | simpa [Complex.normSq_apply, pow_two] using
      (Complex.normSq_eq_norm_sq z).symm

private theorem sum_norm_sq_harm_degree_one (x : E3) :
    ∑ m ∈ Finset.Icc (-(1 : ℤ)) 1,
        ‖harm m (1 - m.natAbs) x‖ ^ 2 =
      (3 : ℝ) * ‖x‖ ^ 2 := by
  have hindices :
      Finset.Icc (-(1 : ℤ)) 1 = {(-1 : ℤ), 0, 1} := by
    decide
  have hsum :
      (∑ m ∈ Finset.Icc (-(1 : ℤ)) 1,
        ‖harm m (1 - m.natAbs) x‖ ^ 2) =
          ‖harm (-1) 0 x‖ ^ 2 + ‖harm 0 1 x‖ ^ 2 +
            ‖harm 1 0 x‖ ^ 2 := by
    rw [hindices]
    norm_num <;> ring
  have hcoord :
      ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using
      (EuclideanSpace.real_norm_sq_eq x)
  rw [hsum, harm_neg_one_zero, harm_zero_one, harm_one_zero, hcoord]
  simp only [complex_norm_sq_coordinates]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
    <;> ring_nf
    <;> norm_num [Real.sq_sqrt]
    <;> ring

private theorem harm_generating_zero_order_axis_term
    (i : ℕ) (x : E3) (hx0 : x 0 = 0) (hx1 : x 1 = 0) (ζ : ℝ) :
    ((√((i + 2 * (0 : ℤ).natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg 0 i : ℝ) + 1) : ℝ) : ℂ) * harm 0 i x =
      ((ζ : ℂ) * (x 2 : ℂ)) ^ i := by
  have hd_real : √(2 * (i : ℝ) + 1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hd : (√(2 * (i : ℝ) + 1) : ℂ) ≠ 0 := by
    exact_mod_cast hd_real
  rw [harm_zero_order_axis i x hx0 hx1]
  simp only [deg, Int.natAbs_zero, Nat.mul_zero, Nat.add_zero,
    Nat.choose_self, Nat.cast_one, Real.sqrt_one, one_mul,
    Complex.ofReal_div, Complex.ofReal_pow]
  rw [mul_pow]
  field_simp [hd] <;> ring

private theorem harm_generating_zero_order_axis
    (x : E3) (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (ζ : ℝ) (hζ : ‖(ζ : ℂ) * (x 2 : ℂ)‖ < 1) :
    HasSum
      (fun i : ℕ =>
        ((√((i + 2 * (0 : ℤ).natAbs).choose i : ℝ) * ζ ^ i /
          √(2 * (deg 0 i : ℝ) + 1) : ℝ) : ℂ) * harm 0 i x)
      (1 / (1 - (ζ : ℂ) * (x 2 : ℂ))) := by
  have hs :
      HasSum (fun i : ℕ => ((ζ : ℂ) * (x 2 : ℂ)) ^ i)
        (1 / (1 - (ζ : ℂ) * (x 2 : ℂ))) := by
    simpa only [one_div] using
      (hasSum_geometric_of_norm_lt_one hζ)
  convert hs using 1
  funext i
  exact harm_generating_zero_order_axis_term i x hx0 hx1 ζ

private theorem harm_generating_term_real_smul
    (m : ℤ) (i : ℕ) (r ζ : ℝ) (x : E3) :
    ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i (r • x) =
      (r : ℂ) ^ m.natAbs *
        (((√((i + 2 * m.natAbs).choose i : ℝ) * (ζ * r) ^ i /
          √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) := by
  rw [harm_real_smul]
  simp only [deg, pow_add, mul_pow, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem deg_sub_natAbs_of_mem_Icc (l : ℕ) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(l : ℤ)) l) :
    deg m (l - m.natAbs) = l := by
  have hm' : -(l : ℤ) ≤ m ∧ m ≤ (l : ℤ) :=
    Finset.mem_Icc.mp hm
  have habs : (m.natAbs : ℤ) ≤ (l : ℤ) := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr hm'
  have habs' : m.natAbs ≤ l := by
    exact_mod_cast habs
  simpa only [deg] using Nat.sub_add_cancel habs'

private theorem sum_norm_sq_harm_real_smul (l : ℕ) (r : ℝ) (x : E3) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        ‖harm m (l - m.natAbs) (r • x)‖ ^ 2 =
      |r| ^ (2 * l) *
        ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
          ‖harm m (l - m.natAbs) x‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [harm_real_smul, norm_mul, norm_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs]
  rw [deg_sub_natAbs_of_mem_Icc l m hm, ← pow_mul, Nat.mul_comm l 2]

private theorem harm_generating_origin (m : ℤ) (ζ : ℝ) :
    HasSum (fun i : ℕ => ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i (0 : E3))
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        (((0 : E3) 0 : ℂ) + (if 0 ≤ m then -I else I) * ((0 : E3) 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * (0 : E3) 2 + ζ ^ 2 * ‖(0 : E3)‖ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  classical
  by_cases hm : m = 0
  · subst m
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℂ)) using 1
    · funext i
      by_cases hi : i = 0
      · subst i
        simp [deg, harm_zero_zero]
      · have hdeg : 0 < deg 0 i := by
          simpa [deg] using Nat.pos_of_ne_zero hi
        simp [hi, harm_origin_of_pos 0 i hdeg]
    · simp
  · have habs : m.natAbs ≠ 0 := by
      simpa using hm
    have hzero : ∀ i : ℕ, harm m i (0 : E3) = 0 := by
      intro i
      apply harm_origin_of_pos
      unfold deg
      omega
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    · funext i
      simp [hzero]
    · simp [habs]

private theorem sum_norm_sq_harm_origin (l : ℕ) (hl : 0 < l) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) (0 : E3)‖ ^ 2 =
      (2 * l + 1) * ‖(0 : E3)‖ ^ (2 * l) := by
  have hpow : 2 * l ≠ 0 := by omega
  rw [norm_zero, zero_pow hpow, mul_zero]
  apply Finset.sum_eq_zero
  intro m hm
  have hdeg : 0 < deg m (l - m.natAbs) := by
    unfold deg
    omega
  simp [harm_origin_of_pos m (l - m.natAbs) hdeg]

private theorem sum_norm_sq_harm_unit_axis
    (l : ℕ) (x : E3) (hx : ‖x‖ = 1)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * l + 1 : ℝ) := by
  classical
  have hzsq : (x 2) ^ 2 = 1 := by
    have hs := EuclideanSpace.real_norm_sq_eq x
    rw [hx] at hs
    simpa [Fin.sum_univ_succ, hx0, hx1] using hs.symm
  have hzabs : |x 2| = 1 := by
    calc
      |x 2| = √((x 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ = 1 := by rw [hzsq, Real.sqrt_one]
  have hm0 : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) l := by
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  have hs :
      (∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        ‖harm m (l - m.natAbs) x‖ ^ 2) =
          ‖harm 0 (l - (0 : ℤ).natAbs) x‖ ^ 2 := by
    apply Finset.sum_eq_single (0 : ℤ)
    · intro m hm hmne
      rw [harm_nonzero_order_axis m (l - m.natAbs) hmne x hx0 hx1]
      simp
    · intro hnot
      exact (hnot hm0).elim
  rw [hs]
  simp only [Int.natAbs_zero, Nat.sub_zero]
  rw [harm_zero_order_axis l x hx0 hx1]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hzabs, one_pow, mul_one]
  exact Real.sq_sqrt (by positivity)

private theorem sum_norm_sq_harm_ge_two_unit_off_axis
    (l : ℕ) (hl : 2 ≤ l) (x : E3) (hx : ‖x‖ = 1)
    (haxis : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * l + 1 : ℝ) := by
  have h := HarmAdd.sum_harm_sq l x hx haxis
  exact_mod_cast h

private theorem sum_norm_sq_harm_pos_unit_off_axis
    (l : ℕ) (hl : 0 < l) (x : E3) (hx : ‖x‖ = 1)
    (haxis : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * l + 1 : ℝ) := by
  by_cases hlone : l = 1
  · subst l
    have hs := sum_norm_sq_harm_degree_one x
    norm_num [hx] at hs ⊢
    exact hs
  · exact sum_norm_sq_harm_ge_two_unit_off_axis
      l (by omega) x hx haxis

private theorem sum_norm_sq_harm_pos_unit
    (l : ℕ) (hl : 0 < l) (x : E3) (hx : ‖x‖ = 1) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * l + 1 : ℝ) := by
  by_cases haxis : x 0 = 0 ∧ x 1 = 0
  · exact sum_norm_sq_harm_unit_axis l x hx haxis.1 haxis.2
  · exact sum_norm_sq_harm_pos_unit_off_axis l hl x hx haxis

private theorem sum_norm_sq_harm_pos_nonzero
    (l : ℕ) (hl : 0 < l) (x : E3) (hx : x ≠ 0) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * l + 1) * ‖x‖ ^ (2 * l) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : E3 := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ (ne_of_gt hr)]
  have hxy : ‖x‖ • y = x := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  calc
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
        ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
          ‖harm m (l - m.natAbs) (‖x‖ • y)‖ ^ 2 := by
            rw [hxy]
    _ = |‖x‖| ^ (2 * l) *
        ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
          ‖harm m (l - m.natAbs) y‖ ^ 2 :=
      sum_norm_sq_harm_real_smul l ‖x‖ y
    _ = ‖x‖ ^ (2 * l) * (2 * l + 1 : ℝ) := by
      rw [abs_of_pos hr, sum_norm_sq_harm_pos_unit l hl y hy]
    _ = (2 * l + 1) * ‖x‖ ^ (2 * l) := by
      push_cast
      ring

/-- The addition theorem on the diagonal. -/
theorem sum_norm_sq_harm (l : ℕ) (x : E3) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 = (2 * l + 1) * ‖x‖ ^ (2 * l) := by
  by_cases hl : l = 0
  · subst l
    simp [harm_zero_zero]
  · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
    by_cases hx : x = 0
    · subst x
      exact sum_norm_sq_harm_origin l hlpos
    · exact sum_norm_sq_harm_pos_nonzero l hlpos x hx

private theorem norm_harm_le_sqrt (m : ℤ) (i : ℕ)
    (x : E3) (hx : ‖x‖ ≤ 1) :
    ‖harm m i x‖ ≤ √(2 * (deg m i : ℝ) + 1) := by
  classical
  let l : ℕ := deg m i
  have hμ : m.natAbs ≤ l := by
    dsimp [l, deg]
    omega
  have habs : |m| ≤ (l : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hμ
  have hm : m ∈ Finset.Icc (-(l : ℤ)) l :=
    Finset.mem_Icc.mpr (abs_le.mp habs)
  have hi : l - m.natAbs = i := by
    dsimp [l, deg]
    omega
  have hterm :
      ‖harm m (l - m.natAbs) x‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (-(l : ℤ)) l,
          ‖harm k (l - k.natAbs) x‖ ^ 2 :=
    Finset.single_le_sum
      (fun k hk => sq_nonneg ‖harm k (l - k.natAbs) x‖) hm
  rw [hi, sum_norm_sq_harm] at hterm
  have hpow : ‖x‖ ^ (2 * l) ≤ 1 := by
    exact pow_le_one₀ (norm_nonneg x) hx
  have hfac : 0 ≤ 2 * (l : ℝ) + 1 := by
    positivity
  have hsq : ‖harm m i x‖ ^ 2 ≤ 2 * (l : ℝ) + 1 := by
    calc
      ‖harm m i x‖ ^ 2 ≤
          (2 * (l : ℝ) + 1) * ‖x‖ ^ (2 * l) := by
        simpa using hterm
      _ ≤ (2 * (l : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hpow hfac
      _ = 2 * (l : ℝ) + 1 := mul_one _
  have hroot := Real.sq_sqrt hfac
  have hroot_nonneg := Real.sqrt_nonneg (2 * (l : ℝ) + 1)
  change ‖harm m i x‖ ≤ √(2 * (l : ℝ) + 1)
  nlinarith [norm_nonneg (harm m i x)]

private theorem harm_generating_term_norm_le
    (m : ℤ) (i : ℕ) (x : E3) (hx : ‖x‖ ≤ 1) (ζ : ℝ) :
    ‖((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
          √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x‖ ≤
      ((i + 2 * m.natAbs).choose i : ℝ) * |ζ| ^ i := by
  have hc_nat : 1 ≤ (i + 2 * m.natAbs).choose i := by
    have hc := Nat.choose_pos (show i ≤ i + 2 * m.natAbs by omega)
    omega
  have hc : (1 : ℝ) ≤ ((i + 2 * m.natAbs).choose i : ℝ) := by
    exact_mod_cast hc_nat
  have hc_nonneg : 0 ≤ ((i + 2 * m.natAbs).choose i : ℝ) := by
    positivity
  have hs_nonneg :=
    Real.sqrt_nonneg ((i + 2 * m.natAbs).choose i : ℝ)
  have hs_sq := Real.sq_sqrt hc_nonneg
  have hs_one : 1 ≤ √((i + 2 * m.natAbs).choose i : ℝ) := by
    nlinarith
  have hs_le :
      √((i + 2 * m.natAbs).choose i : ℝ) ≤
        ((i + 2 * m.natAbs).choose i : ℝ) := by
    nlinarith [sq_nonneg (√((i + 2 * m.natAbs).choose i : ℝ) - 1)]
  have hd : 0 < √(2 * (deg m i : ℝ) + 1) := by
    apply Real.sqrt_pos.mpr
    positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤
        (√((i + 2 * m.natAbs).choose i : ℝ) * |ζ| ^ i /
          √(2 * (deg m i : ℝ) + 1)) *
          √(2 * (deg m i : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (norm_harm_le_sqrt m i x hx) (by positivity)
    _ = √((i + 2 * m.natAbs).choose i : ℝ) * |ζ| ^ i :=
      div_mul_cancel₀ _ (ne_of_gt hd)
    _ ≤ ((i + 2 * m.natAbs).choose i : ℝ) * |ζ| ^ i :=
      mul_le_mul_of_nonneg_right hs_le (by positivity)

private theorem harm_generating_summable
    (m : ℤ) (x : E3) (hx : ‖x‖ ≤ 1) (ζ : ℝ) (hζ : |ζ| < 1) :
    Summable (fun i : ℕ =>
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) := by
  have hζ' : ‖(|ζ| : ℝ)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_abs] using hζ
  have hchoose (i : ℕ) :
      (i + 2 * m.natAbs).choose i =
        (i + 2 * m.natAbs).choose (2 * m.natAbs) := by
    have hsub : i + 2 * m.natAbs - i = 2 * m.natAbs := by
      omega
    have hs := Nat.choose_symm (show i ≤ i + 2 * m.natAbs by omega)
    first
    | simpa only [hsub] using hs
    | simpa only [hsub] using hs.symm
  have hgeom :
      Summable (fun i : ℕ =>
        ((i + 2 * m.natAbs).choose i : ℝ) * |ζ| ^ i) := by
    simpa only [hchoose] using
      (hasSum_choose_mul_geometric_of_norm_lt_one (2 * m.natAbs) hζ').summable
  have hb := fun i : ℕ => harm_generating_term_norm_le m i x hx ζ
  first
  | exact Summable.of_norm_bounded hgeom hb
  | exact Summable.of_norm_bounded _ hgeom hb
  | exact summable_norm_iff.mp
      (Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hgeom)

private theorem harm_generating_tsum_unit_nonneg_off_axis
    (m : ℤ) (x : E3) (hx : ‖x‖ = 1)
    (ζ : ℝ) (hζ : |ζ| < 1) (hζnonneg : 0 ≤ ζ)
    (hcase : ¬ (m = 0 ∧ ζ = 0))
    (haxis : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    (∑' i : ℕ,
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m.natAbs := ⟨_, rfl⟩
  have hmμ : (m : ℂ) ^ 2 = (μ : ℂ) ^ 2 := by
    have h1 : (m : ℤ) ^ 2 = (μ : ℤ) ^ 2 := by rw [hμ, Int.natAbs_sq]
    exact_mod_cast h1
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun i =>
    ((√((i + 2 * m.natAbs).choose i : ℝ) / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x := ⟨_, rfl⟩
  have hterm : ∀ (t : ℝ) (i : ℕ), ((√((i + 2 * m.natAbs).choose i : ℝ) * t ^ i / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x =
      b i * (t : ℂ) ^ i := by
    intro t i
    rw [hb]
    push_cast
    ring
  have hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun i => ‖b i‖ * r ^ i := by
    intro r h0 h1
    refine (harm_generating_summable m x hx.le r (by rwa [abs_of_nonneg h0])).norm.congr fun i => ?_
    rw [hterm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (√((2 * μ)! : ℝ))⁻¹ := ⟨_, rfl⟩
  have hf0 : ∀ n : ℕ, (n ! : ℂ) ≠ 0 := fun n => by exact_mod_cast Nat.factorial_ne_zero n
  have hcoef : ∀ i, b i = (K : ℂ) * ((i + 2 * μ)! : ℂ) / ((i + μ)! : ℂ) * HarmRec.coef m (i + μ) x := by
    intro i
    have h1 : harm m i x = ((√(2 * (deg m i : ℝ) + 1) * √((i ! : ℝ) * ((i + 2 * μ)! : ℝ)) : ℝ) : ℂ) / ((i + μ)! : ℂ) *
        HarmRec.coef m (i + μ) x := by
      unfold harm HarmRec.coef
      have h2 : (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) =
          (2 * (deg m i : ℝ) + 1) * ((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ)) := by
        push_cast
        ring
      have h3 : deg m i = i + μ := by rw [hμ]; rfl
      have h4 : ∀ α : ℝ, cdot (waveVec 1 1 α) x ^ (deg m i) / ((deg m i)! : ℂ) * cexp (-(I * m * α)) =
          ((deg m i)! : ℂ)⁻¹ * (cdot (waveVec 1 1 α) x ^ (deg m i) * cexp (-(I * m * α))) := fun α => by ring
      simp only [h4]
      rw [h2, Real.sqrt_mul (by positivity), intervalIntegral.integral_const_mul, h3, hμ]
      ring
    have h5 : √((i + 2 * μ).choose i : ℝ) * √((i ! : ℝ) * ((i + 2 * μ)! : ℝ)) = K * ((i + 2 * μ)! : ℝ) := by
      have h6 : ((i + 2 * μ).choose i : ℝ) * (i ! : ℝ) * ((2 * μ)! : ℝ) = ((i + 2 * μ)! : ℝ) := by
        have h12 : (i + 2 * μ).choose i * i ! * (2 * μ)! = (i + 2 * μ)! := by
          rw [Nat.choose_symm_add]
          exact Nat.add_choose_mul_factorial_mul_factorial i (2 * μ)
        exact_mod_cast h12
      have h7 : (0 : ℝ) < ((2 * μ)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [← Real.sqrt_mul (by positivity), hK, ← Real.sqrt_inv]
      have h8 : ((i + 2 * μ).choose i : ℝ) * ((i ! : ℝ) * ((i + 2 * μ)! : ℝ)) = ((2 * μ)! : ℝ)⁻¹ * ((i + 2 * μ)! : ℝ) ^ 2 := by
        rw [eq_inv_mul_iff_mul_eq₀ h7.ne', ← h6]
        ring
      rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h9 : √(2 * (deg m i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have h10 : √((i + 2 * μ).choose i : ℝ) / √(2 * (deg m i : ℝ) + 1) *
        (√(2 * (deg m i : ℝ) + 1) * √((i ! : ℝ) * ((i + 2 * μ)! : ℝ))) = K * ((i + 2 * μ)! : ℝ) := by
      rw [← h5]
      field_simp
    have h11 : ((√((i + 2 * μ).choose i : ℝ) / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) *
        ((√(2 * (deg m i : ℝ) + 1) * √((i ! : ℝ) * ((i + 2 * μ)! : ℝ)) : ℝ) : ℂ) = (K : ℂ) * ((i + 2 * μ)! : ℂ) := by
      rw [← Complex.ofReal_mul, h10]
      push_cast
      ring
    rw [hb]
    change ((√((i + 2 * m.natAbs).choose i : ℝ) / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x = _
    rw [h1, ← hμ, ← h11]
    ring
  have hrec : ∀ l : ℕ, (((l : ℂ) + 1) ^ 2 - (μ : ℂ) ^ 2) * HarmRec.coef m (l + 1) x =
      ((l : ℂ) + 1) * ((2 * (l : ℂ) + 1) * (x 2 : ℂ) * HarmRec.coef m l x - (l : ℂ) * HarmRec.coef m (l - 1) x) := by
    intro l
    have h1 := HarmRec.coef_recursion m l x
    rw [hx, hmμ] at h1
    rw [h1]
    push_cast
    ring
  have hz : |x 2| ≤ 1 := by
    rw [← hx]
    simpa using PiLp.norm_apply_le x 2
  have hb1 : b 1 = (2 * (μ : ℂ) + 1) * (x 2 : ℝ) * b 0 := by
    rw [hcoef, hcoef]
    have h1 := hrec μ
    have h2 : (μ : ℂ) * HarmRec.coef m (μ - 1) x = 0 := by
      rcases Nat.eq_zero_or_pos μ with h3 | h3
      · simp [h3]
      · rw [HarmRec.coef_eq_zero _ m x (by omega), mul_zero]
    rw [h2, sub_zero] at h1
    have h3 : (2 * (μ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * μ)
    have h4 : HarmRec.coef m (μ + 1) x = ((μ : ℂ) + 1) * (x 2 : ℂ) * HarmRec.coef m μ x := by
      refine mul_left_cancel₀ h3 ?_
      linear_combination h1
    have h5 : ((1 + 2 * μ)! : ℂ) = (2 * (μ : ℂ) + 1) * ((2 * μ)! : ℂ) := by
      rw [add_comm, Nat.factorial_succ]
      push_cast
      ring
    have h6 : ((1 + μ)! : ℂ) = ((μ : ℂ) + 1) * (μ ! : ℂ) := by
      rw [add_comm, Nat.factorial_succ]
      push_cast
      ring
    have h7 := hf0 μ
    have h8 : ((μ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero μ
    rw [zero_add, zero_add, add_comm 1 μ, add_comm μ 1, h5, h6, add_comm 1 μ, h4]
    field_simp
  have hb2 : ∀ i : ℕ, ((i : ℂ) + 2) * b (i + 2) =
      (2 * (i : ℂ) + 2 * μ + 3) * (x 2 : ℝ) * b (i + 1) - ((i : ℂ) + 2 * μ + 1) * b i := by
    intro i
    rw [hcoef, hcoef, hcoef]
    have h1 := hrec (i + 1 + μ)
    have e1 : i + 1 + μ + 1 = i + 2 + μ := by ring
    have e2 : i + 1 + μ - 1 = i + μ := by omega
    rw [e1, e2] at h1
    have h5 : ((i + 2 + 2 * μ)! : ℂ) = ((i : ℂ) + 2 + 2 * μ) * (((i : ℂ) + 1 + 2 * μ) * ((i + 2 * μ)! : ℂ)) := by
      rw [show i + 2 + 2 * μ = (i + 2 * μ) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h6 : ((i + 1 + 2 * μ)! : ℂ) = ((i : ℂ) + 1 + 2 * μ) * ((i + 2 * μ)! : ℂ) := by
      rw [show i + 1 + 2 * μ = (i + 2 * μ) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have h7 : ((i + 2 + μ)! : ℂ) = ((i : ℂ) + 2 + μ) * (((i : ℂ) + 1 + μ) * ((i + μ)! : ℂ)) := by
      rw [show i + 2 + μ = (i + μ) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h8 : ((i + 1 + μ)! : ℂ) = ((i : ℂ) + 1 + μ) * ((i + μ)! : ℂ) := by
      rw [show i + 1 + μ = (i + μ) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have n1 := hf0 (i + μ)
    have n2 : ((i : ℂ) + 2 + μ) ≠ 0 := by exact_mod_cast (by omega : i + 2 + μ ≠ 0)
    have n3 : ((i : ℂ) + 1 + μ) ≠ 0 := by exact_mod_cast (by omega : i + 1 + μ ≠ 0)
    have h9 : ((i : ℂ) + 2) * ((i : ℂ) + 2 + 2 * μ) * HarmRec.coef m (i + 2 + μ) x =
        ((i : ℂ) + 2 + μ) * ((2 * (i : ℂ) + 2 * μ + 3) * (x 2 : ℂ) * HarmRec.coef m (i + 1 + μ) x -
          ((i : ℂ) + 1 + μ) * HarmRec.coef m (i + μ) x) := by
      push_cast at h1
      linear_combination h1
    rw [h5, h6, h7, h8]
    calc _ = (K : ℂ) * (((i : ℂ) + 1 + 2 * μ) * ((i + 2 * μ)! : ℂ)) / (((i : ℂ) + 2 + μ) * (((i : ℂ) + 1 + μ) * ((i + μ)! : ℂ))) *
          (((i : ℂ) + 2) * ((i : ℂ) + 2 + 2 * μ) * HarmRec.coef m (i + 2 + μ) x) := by ring
      _ = _ := by
        rw [h9]
        field_simp
        ring
  have hmain := HarmRec.series_eq b hsum (x 2) hz μ hb1 hb2 ζ hζ
  simp only [hterm]
  rw [hmain, ← hμ, hcoef, zero_add, zero_add]
  have h1 : HarmRec.coef m μ x = ((I / 2) * HarmRec.azi m x) ^ μ := by rw [hμ]; exact HarmRec.coef_lowest m x
  have h2 : (K : ℂ) * ((2 * μ)! : ℂ) = ((√((2 * μ)! : ℝ) : ℝ) : ℂ) := by
    have h3 : K * ((2 * μ)! : ℝ) = √((2 * μ)! : ℝ) := by
      have h4 : (0 : ℝ) < ((2 * μ)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [hK]
      nth_rewrite 2 [← Real.mul_self_sqrt h4.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 h4).ne', one_mul]
    rw [← h3]
    push_cast
    ring
  rw [h1, h2, mul_pow, div_pow]
  unfold HarmRec.azi
  push_cast
  ring

private theorem harm_generating_tsum_unit_nonneg_remaining
    (m : ℤ) (x : E3) (hx : ‖x‖ = 1)
    (ζ : ℝ) (hζ : |ζ| < 1) (hζnonneg : 0 ≤ ζ)
    (hcase : ¬ (m = 0 ∧ ζ = 0))
    (haxis : ¬ (m = 0 ∧ x 0 = 0 ∧ x 1 = 0)) :
    (∑' i : ℕ,
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  by_cases hxaxis : x 0 = 0 ∧ x 1 = 0
  · have hm : m ≠ 0 := by
      intro hm
      exact haxis ⟨hm, hxaxis.1, hxaxis.2⟩
    have habs : m.natAbs ≠ 0 := by
      simpa using hm
    have hzero : ∀ i : ℕ, harm m i x = 0 := by
      intro i
      exact harm_nonzero_order_axis m i hm x hxaxis.1 hxaxis.2
    simp [hzero, hxaxis.1, hxaxis.2, habs]
  · exact harm_generating_tsum_unit_nonneg_off_axis
      m x hx ζ hζ hζnonneg hcase hxaxis

private theorem harm_generating_tsum_unit_remaining
    (m : ℤ) (x : E3) (hx : ‖x‖ = 1)
    (ζ : ℝ) (hζ : |ζ| < 1) (hcase : ¬ (m = 0 ∧ ζ = 0))
    (haxis : ¬ (m = 0 ∧ x 0 = 0 ∧ x 1 = 0)) :
    (∑' i : ℕ,
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  by_cases hζnonneg : 0 ≤ ζ
  · exact harm_generating_tsum_unit_nonneg_remaining
      m x hx ζ hζ hζnonneg hcase haxis
  · let y : E3 := (-1 : ℝ) • x
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, hx]
    have hycoord (j : Fin 3) : y j = -(x j) := by
      change (-1 : ℝ) * x j = -(x j)
      ring
    have hcase' : ¬ (m = 0 ∧ -ζ = 0) := by
      rintro ⟨hm, hz⟩
      exact hcase ⟨hm, neg_eq_zero.mp hz⟩
    have hyaxis : ¬ (m = 0 ∧ y 0 = 0 ∧ y 1 = 0) := by
      rintro ⟨hm, hy0, hy1⟩
      apply haxis
      refine ⟨hm, ?_, ?_⟩
      · simpa only [hycoord, neg_eq_zero] using hy0
      · simpa only [hycoord, neg_eq_zero] using hy1
    let F : E3 → ℝ → ℂ := fun v t =>
      ∑' i : ℕ,
        ((√((i + 2 * m.natAbs).choose i : ℝ) * t ^ i /
          √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i v
    let G : E3 → ℝ → ℂ := fun v t =>
      (((√((2 * m.natAbs)! : ℝ) /
          (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) *
          I ^ m.natAbs *
          ((v 0 : ℂ) + (if 0 ≤ m then -I else I) * (v 1 : ℂ)) ^ m.natAbs /
        (((1 - 2 * t * v 2 + t ^ 2) ^
          ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ))
    change F x ζ = G x ζ
    have hF : F y (-ζ) = (-1 : ℂ) ^ m.natAbs * F x ζ := by
      dsimp only [F]
      calc
        _ = ∑' i : ℕ, (-1 : ℂ) ^ m.natAbs *
            (((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
              √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) := by
          apply tsum_congr
          intro i
          simpa only [neg_mul_neg, mul_one, Complex.ofReal_neg,
            Complex.ofReal_one] using
            (harm_generating_term_real_smul m i (-1) (-ζ) x)
        _ = _ := by rw [tsum_mul_left]
    have hbase :
        1 - 2 * (-ζ) * y 2 + (-ζ) ^ 2 =
          1 - 2 * ζ * x 2 + ζ ^ 2 := by
      rw [hycoord 2]
      ring
    have htrans :
        (y 0 : ℂ) + (if 0 ≤ m then -I else I) * (y 1 : ℂ) =
          (-1 : ℂ) *
            ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) := by
      rw [hycoord 0, hycoord 1]
      simp only [Complex.ofReal_neg]
      ring
    have hG : G y (-ζ) = (-1 : ℂ) ^ m.natAbs * G x ζ := by
      dsimp only [G]
      rw [hbase, htrans, mul_pow]
      ring
    have hs : F y (-ζ) = G y (-ζ) :=
      harm_generating_tsum_unit_nonneg_remaining m y hy (-ζ)
        (by simpa only [abs_neg] using hζ)
        (by linarith) hcase' hyaxis
    rw [hF, hG] at hs
    have hsign : (-1 : ℂ) ^ m.natAbs ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hsign hs

private theorem harm_generating_tsum_unit
    (m : ℤ) (x : E3) (hx : ‖x‖ = 1)
    (ζ : ℝ) (hζ : |ζ| < 1) (hcase : ¬ (m = 0 ∧ ζ = 0)) :
    (∑' i : ℕ,
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  by_cases haxis : m = 0 ∧ x 0 = 0 ∧ x 1 = 0
  · obtain ⟨rfl, hx0, hx1⟩ := haxis
    have hzsq : (x 2) ^ 2 = 1 := by
      have hs := EuclideanSpace.real_norm_sq_eq x
      rw [hx] at hs
      simpa [Fin.sum_univ_succ, hx0, hx1] using hs.symm
    have hzabs : |x 2| = 1 := by
      calc
        |x 2| = √((x 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ = 1 := by rw [hzsq, Real.sqrt_one]
    have hζx : ‖(ζ : ℂ) * (x 2 : ℂ)‖ < 1 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        hzabs, mul_one] using hζ
    have hroot :
        (1 - 2 * ζ * x 2 + ζ ^ 2) ^ (1 / 2 : ℝ) =
          1 - ζ * x 2 := by
      have hbase :
          1 - 2 * ζ * x 2 + ζ ^ 2 = (1 - ζ * x 2) ^ 2 := by
        calc
          1 - 2 * ζ * x 2 + ζ ^ 2 =
              1 - 2 * ζ * x 2 + ζ ^ 2 * (x 2) ^ 2 := by
                rw [hzsq, mul_one]
          _ = (1 - ζ * x 2) ^ 2 := by ring
      have hζz : |ζ * x 2| < 1 := by
        simpa only [abs_mul, hzabs, mul_one] using hζ
      have hp : 0 ≤ 1 - ζ * x 2 :=
        le_of_lt (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hζz))
      rw [hbase, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp]
    simpa only [Int.natAbs_zero, Nat.mul_zero, Nat.factorial_zero,
      Nat.cast_one, Real.sqrt_one, pow_zero, mul_one, div_one,
      one_mul, Nat.cast_zero, zero_add, hroot, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul] using
      (harm_generating_zero_order_axis x hx0 hx1 ζ hζx).tsum_eq
  · exact harm_generating_tsum_unit_remaining m x hx ζ hζ hcase haxis

private theorem harm_generating_tsum_nontrivial
    (m : ℤ) (x : E3) (hx : ‖x‖ ≤ 1) (hx0 : x ≠ 0)
    (ζ : ℝ) (hζ : |ζ| < 1) (hcase : ¬ (m = 0 ∧ ζ = 0)) :
    (∑' i : ℕ,
      ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
        √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2 * ‖x‖ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  let y : E3 := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp only [y, r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ (ne_of_gt hr)]
  have hxy : r • y = x := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  have hcoord (j : Fin 3) : r * y j = x j := by
    change (r • y) j = x j
    rw [hxy]
  have hζr : |ζ * r| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    calc
      |ζ| * r ≤ |ζ| * 1 :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg ζ)
      _ < 1 := by simpa using hζ
  have hcase' : ¬ (m = 0 ∧ ζ * r = 0) := by
    rintro ⟨hm, hzero⟩
    exact hcase ⟨hm, (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hr)⟩
  have hseries :
      (∑' i : ℕ,
        ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i /
          √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x) =
        (r : ℂ) ^ m.natAbs *
          (∑' i : ℕ,
            ((√((i + 2 * m.natAbs).choose i : ℝ) * (ζ * r) ^ i /
              √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i y) := by
    calc
      _ = ∑' i : ℕ, (r : ℂ) ^ m.natAbs *
          (((√((i + 2 * m.natAbs).choose i : ℝ) * (ζ * r) ^ i /
            √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i y) := by
        apply tsum_congr
        intro i
        conv_lhs => rw [← hxy]
        exact harm_generating_term_real_smul m i r ζ y
      _ = _ := by rw [tsum_mul_left]
  have hbase :
      1 - 2 * (ζ * r) * y 2 + (ζ * r) ^ 2 =
        1 - 2 * ζ * x 2 + ζ ^ 2 * ‖x‖ ^ 2 := by
    change 1 - 2 * (ζ * r) * y 2 + (ζ * r) ^ 2 =
      1 - 2 * ζ * x 2 + ζ ^ 2 * r ^ 2
    rw [← hcoord 2]
    ring
  have htrans :
      (x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ) =
        (r : ℂ) *
          ((y 0 : ℂ) + (if 0 ≤ m then -I else I) * (y 1 : ℂ)) := by
    rw [← hcoord 0, ← hcoord 1]
    simp only [Complex.ofReal_mul]
    ring
  rw [hseries, harm_generating_tsum_unit m y hy (ζ * r) hζr hcase']
  rw [hbase, htrans, mul_pow]
  ring

private theorem harm_generating_nonzero
    (m : ℤ) (x : E3) (hx : ‖x‖ ≤ 1) (hx0 : x ≠ 0)
    (ζ : ℝ) (hζ : |ζ| < 1) :
    HasSum (fun i : ℕ => ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x)
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2 * ‖x‖ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  classical
  by_cases hcase : m = 0 ∧ ζ = 0
  · obtain ⟨rfl, rfl⟩ := hcase
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℂ)) using 1
    · funext i
      by_cases hi : i = 0
      · subst i
        simp [deg, harm_zero_zero]
      · simp [hi]
    · simp
  · rw [← harm_generating_tsum_nontrivial m x hx hx0 ζ hζ hcase]
    exact (harm_generating_summable m x hx ζ hζ).hasSum

/-- For `|x| ≤ 1` and `|ζ| < 1`. -/
theorem harm_generating (m : ℤ) (x : E3) (hx : ‖x‖ ≤ 1) (ζ : ℝ) (hζ : |ζ| < 1) :
    HasSum (fun i : ℕ => ((√((i + 2 * m.natAbs).choose i : ℝ) * ζ ^ i / √(2 * (deg m i : ℝ) + 1) : ℝ) : ℂ) * harm m i x)
      (((√((2 * m.natAbs)! : ℝ) / (2 ^ m.natAbs * (m.natAbs ! : ℝ)) : ℝ) : ℂ) * I ^ m.natAbs *
        ((x 0 : ℂ) + (if 0 ≤ m then -I else I) * (x 1 : ℂ)) ^ m.natAbs /
          (((1 - 2 * ζ * x 2 + ζ ^ 2 * ‖x‖ ^ 2) ^ ((m.natAbs : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  by_cases hx0 : x = 0
  · subst x
    exact harm_generating_origin m ζ
  · exact harm_generating_nonzero m x hx hx0 ζ hζ

end MaxwellCapacity
