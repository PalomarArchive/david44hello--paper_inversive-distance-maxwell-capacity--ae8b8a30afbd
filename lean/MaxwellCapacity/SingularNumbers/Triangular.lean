/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.Lifted
public import MaxwellCapacity.Waves.WaveDefs

/-! The triangular matrix `D T` is the identity plus a small operator plus an operator of finite rank. -/

@[expose] public section

open Complex
open scoped Nat ENNReal

namespace MaxwellCapacity

private lemma cLMQ_nonneg (l m q : ℕ) :
    0 ≤ cLMQ l m q := by
  unfold cLMQ
  positivity

private lemma cLMQ_zero (l m : ℕ) :
    cLMQ l m 0 = 1 := by
  simp [cLMQ, Nat.cast_ne_zero, Nat.factorial_ne_zero]

private lemma betaLM_pos (r : ℝ) (l m : ℕ) (hr : 0 < r) :
    0 < betaLM r l m := by
  unfold betaLM
  positivity

private lemma TEntry_zero (k r : ℝ) (l m : ℕ) (hr : 0 < r) :
    TEntry k r l m 0 = 1 := by
  unfold TEntry
  rw [cLMQ_zero]
  simp [ne_of_gt (betaLM_pos r l m hr)]

private lemma TEntry_nonneg (k r : ℝ) (l m q : ℕ) (hr : 0 < r) :
    0 ≤ TEntry k r l m q := by
  have hpow : 0 ≤ k ^ (2 * q) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg k) q
  unfold TEntry
  exact mul_nonneg
    (mul_nonneg (cLMQ_nonneg l m q) hpow)
    (le_of_lt (div_pos
      (betaLM_pos r l m hr)
      (betaLM_pos r (l - 2 * q) m hr)))

private noncomputable def radialCoeff (l n : ℕ) : ℝ :=
  ((l + n)! : ℝ) * ((2 * l + 1)! : ℝ) /
    ((n ! : ℝ) * (l ! : ℝ) * ((2 * l + 2 * n + 1)! : ℝ))

private lemma radialCoeff_zero (l : ℕ) :
    radialCoeff l 0 = 1 := by
  simp [radialCoeff, Nat.cast_ne_zero, Nat.factorial_ne_zero]

private lemma radialCoeff_nonneg (l n : ℕ) :
    0 ≤ radialCoeff l n := by
  unfold radialCoeff
  positivity

private lemma radialCoeff_step (l n : ℕ) :
    radialCoeff l (n + 1) *
        (((n : ℝ) + 1) * 2 * (2 * (l : ℝ) + 2 * (n : ℝ) + 3)) =
      radialCoeff l n := by
  have htop : l + (n + 1) = (l + n) + 1 := by omega
  have hbot :
      2 * l + 2 * (n + 1) + 1 =
        (2 * l + 2 * n + 1) + 1 + 1 := by omega
  unfold radialCoeff
  field_simp [Nat.cast_ne_zero, Nat.factorial_ne_zero] <;>
    simp only [htop, hbot, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] <;>
    push_cast <;>
    ring

private lemma radialCoeff_le (l n : ℕ) :
    radialCoeff l n ≤
      1 / ((n ! : ℝ) * (4 * ((l : ℝ) + 1)) ^ n) := by
  let C : ℝ := 4 * ((l : ℝ) + 1)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  change radialCoeff l n ≤ 1 / ((n ! : ℝ) * C ^ n)
  induction n with
  | zero =>
      simp [radialCoeff_zero]
  | succ n ih =>
      let D : ℝ :=
        ((n : ℝ) + 1) * 2 * (2 * (l : ℝ) + 2 * (n : ℝ) + 3)
      have hD : 0 < D := by
        dsimp [D]
        positivity
      have hstep :
          radialCoeff l (n + 1) = radialCoeff l n / D := by
        apply (eq_div_iff (ne_of_gt hD)).2
        exact radialCoeff_step l n
      have hbase :
          C ≤ 2 * (2 * (l : ℝ) + 2 * (n : ℝ) + 3) := by
        dsimp [C]
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hmul :=
        mul_le_mul_of_nonneg_left hbase
          (show 0 ≤ (n ! : ℝ) * C ^ n * ((n : ℝ) + 1) by positivity)
      have hden :
          ((n + 1)! : ℝ) * C ^ (n + 1) ≤
            ((n ! : ℝ) * C ^ n) * D := by
        calc
          ((n + 1)! : ℝ) * C ^ (n + 1) =
              ((n ! : ℝ) * C ^ n * ((n : ℝ) + 1)) * C := by
                rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                  Nat.cast_one, pow_succ]
                ring
          _ ≤ ((n ! : ℝ) * C ^ n * ((n : ℝ) + 1)) *
              (2 * (2 * (l : ℝ) + 2 * (n : ℝ) + 3)) := hmul
          _ = ((n ! : ℝ) * C ^ n) * D := by
                dsimp [D]
                ring
      have hnext : 0 < ((n + 1)! : ℝ) * C ^ (n + 1) := by
        apply mul_pos
        · exact_mod_cast Nat.factorial_pos (n + 1)
        · exact pow_pos hC _
      calc
        radialCoeff l (n + 1) = radialCoeff l n / D := hstep
        _ ≤ (1 / ((n ! : ℝ) * C ^ n)) / D :=
          div_le_div_of_nonneg_right ih (le_of_lt hD)
        _ = 1 / (((n ! : ℝ) * C ^ n) * D) := by
          rw [div_div]
        _ ≤ 1 / (((n + 1)! : ℝ) * C ^ (n + 1)) :=
          one_div_le_one_div_of_le hnext hden

private lemma radialCoeff_eq (l n : ℕ) :
    radialCoeff l n =
      ((l + n).choose n : ℝ) * ((2 * l + 1)! : ℝ) /
        ((2 * l + 2 * n + 1)! : ℝ) := by
  have hcNat :
      (l + n).choose n * n ! * l ! = (l + n)! := by
    simpa using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ l + n by omega)
  have hc :
      ((l + n).choose n : ℝ) * (n ! : ℝ) * (l ! : ℝ) =
        ((l + n)! : ℝ) := by
    exact_mod_cast hcNat
  unfold radialCoeff
  rw [← hc]
  field_simp [Nat.cast_ne_zero, Nat.factorial_ne_zero] <;> ring

private lemma radialFactor_eq_tsum_coeff (l : ℕ) (y : ℝ) :
    radialFactor l y = ∑' n : ℕ, (-y) ^ n * radialCoeff l n := by
  unfold radialFactor
  apply tsum_congr
  intro n
  rw [radialCoeff_eq]
  ring

/-- The standard real exponential series. -/
private lemma real_tsum_pow_div_factorial (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n ! : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

/-- The remaining analytic step, independent of the particular factorial coefficients. -/
private lemma abs_factorial_majorized_tsum_sub_one_le
    (a : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha0 : a 0 = 1)
    (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤ 1 / ((n ! : ℝ) * C ^ n))
    (y : ℝ) :
    |(∑' n : ℕ, (-y) ^ n * a n) - 1| ≤
      Real.exp (|y| / C) - 1 := by
  let f : ℕ → ℝ := fun n => (-y) ^ n * a n
  let g : ℕ → ℝ := fun n => (|y| / C) ^ n / (n ! : ℝ)
  have hg : Summable g :=
    Real.summable_pow_div_factorial (|y| / C)
  have hfg (n : ℕ) : ‖f n‖ ≤ g n := by
    change |(-y) ^ n * a n| ≤ (|y| / C) ^ n / (n ! : ℝ)
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (ha n)]
    calc
      |y| ^ n * a n ≤
          |y| ^ n * (1 / ((n ! : ℝ) * C ^ n)) :=
        mul_le_mul_of_nonneg_left (hbound n)
          (pow_nonneg (abs_nonneg y) n)
      _ = (|y| / C) ^ n / (n ! : ℝ) := by
        rw [div_pow]
        field_simp [ne_of_gt hC, Nat.cast_ne_zero, Nat.factorial_ne_zero] <;>
          ring
  have hf : Summable f :=
    hg.of_norm_bounded hfg
  have hg_tail : Summable (fun n : ℕ => g (n + 1)) :=
    (summable_nat_add_iff 1).2 hg
  have htail :
      ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, g (n + 1) := by
    exact tsum_of_norm_bounded hg_tail.hasSum (fun n => hfg (n + 1))
  have hf0 : f 0 = 1 := by
    simp [f, ha0]
  have hg0 : g 0 = 1 := by
    simp [g]
  have hg_sum : (∑' n : ℕ, g n) = Real.exp (|y| / C) :=
    real_tsum_pow_div_factorial (|y| / C)
  have hfsplit :
      (∑' n : ℕ, f n) - 1 = ∑' n : ℕ, f (n + 1) := by
    rw [hf.tsum_eq_zero_add, hf0]
    ring
  have hgsplit :
      (∑' n : ℕ, g (n + 1)) = Real.exp (|y| / C) - 1 := by
    have hs := hg.tsum_eq_zero_add
    rw [hg_sum, hg0] at hs
    linarith
  change |(∑' n : ℕ, f n) - 1| ≤ Real.exp (|y| / C) - 1
  calc
    |(∑' n : ℕ, f n) - 1| = ‖∑' n : ℕ, f (n + 1)‖ := by
      rw [hfsplit, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, g (n + 1) := htail
    _ = Real.exp (|y| / C) - 1 := hgsplit

/-- The radial factor tends to one, uniformly for bounded arguments. -/
theorem abs_radialFactor_sub_one_le (l : ℕ) (y : ℝ) :
    |radialFactor l y - 1| ≤ Real.exp (|y| / (4 * (l + 1))) - 1 := by
  simpa only [radialFactor_eq_tsum_coeff, Nat.cast_add, Nat.cast_one] using
    (abs_factorial_majorized_tsum_sub_one_le
      (radialCoeff l) (4 * ((l : ℝ) + 1))
      (by positivity)
      (radialCoeff_zero l)
      (radialCoeff_nonneg l)
      (radialCoeff_le l)
      y)

private lemma abs_radialFactor_le (l : ℕ) (y : ℝ) :
    |radialFactor l y| ≤ Real.exp (|y| / (4 * (l + 1))) := by
  have h := abs_radialFactor_sub_one_le l y
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  apply abs_le.mpr
  constructor <;> linarith

/-- Monotonicity of factorial ratios, without natural-number division. -/
private lemma factorial_ratio_mono (a b s : ℕ)
    (hsa : s ≤ a) (hab : a ≤ b) :
    a ! * (b - s)! ≤ (a - s)! * b ! := by
  calc
    a ! * (b - s)! =
        ((a - s)! * (b - s)!) * a.descFactorial s := by
          rw [← Nat.factorial_mul_descFactorial hsa]
          ring
    _ ≤ ((a - s)! * (b - s)!) * b.descFactorial s :=
      Nat.mul_le_mul_left _ (Nat.descFactorial_le s hab)
    _ = (a - s)! * b ! := by
      rw [← Nat.factorial_mul_descFactorial (hsa.trans hab)]
      ring

/-- Pairing adjacent factors of the descending factorial gives the required
power of `2 * l`. -/
private lemma paired_descFactorial_bound (l q : ℕ) (hq : 2 * q ≤ l) :
    (2 * l) ^ q * l.descFactorial q ≤
      (2 * l).descFactorial (2 * q) := by
  revert hq
  induction q with
  | zero =>
      intro hq
      simp
  | succ q ih =>
      intro hq
      have hrec := ih (show 2 * q ≤ l by omega)
      have hlin : l ≤ 2 * l - (2 * q + 1) := by omega
      have hsub : 2 * l - 2 * q = 2 * (l - q) := by omega
      have hpair :
          (2 * l) * (l - q) ≤
            (2 * l - 2 * q) * (2 * l - (2 * q + 1)) := by
        rw [hsub]
        calc
          (2 * l) * (l - q) = (2 * (l - q)) * l := by ring
          _ ≤ (2 * (l - q)) * (2 * l - (2 * q + 1)) :=
            Nat.mul_le_mul_left _ hlin
      calc
        (2 * l) ^ (q + 1) * l.descFactorial (q + 1) =
            ((2 * l) ^ q * l.descFactorial q) *
              ((2 * l) * (l - q)) := by
                rw [pow_succ, Nat.descFactorial_succ]
                ring
        _ ≤ (2 * l).descFactorial (2 * q) *
              ((2 * l) * (l - q)) :=
          Nat.mul_le_mul_right _ hrec
        _ ≤ (2 * l).descFactorial (2 * q) *
              ((2 * l - 2 * q) * (2 * l - (2 * q + 1))) :=
          Nat.mul_le_mul_left _ hpair
        _ = (2 * l).descFactorial (2 * (q + 1)) := by
          rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega,
            Nat.descFactorial_succ, Nat.descFactorial_succ]
          ring

private lemma paired_factorial_bound (l q : ℕ) (hq : 2 * q ≤ l) :
    (2 * l) ^ q * l ! * (2 * l - 2 * q)! ≤
      (2 * l)! * (l - q)! := by
  have hq1 : q ≤ l := by omega
  have hq2 : 2 * q ≤ 2 * l := by omega
  calc
    (2 * l) ^ q * l ! * (2 * l - 2 * q)! =
        ((l - q)! * (2 * l - 2 * q)!) *
          ((2 * l) ^ q * l.descFactorial q) := by
            rw [← Nat.factorial_mul_descFactorial hq1]
            ring
    _ ≤ ((l - q)! * (2 * l - 2 * q)!) *
          (2 * l).descFactorial (2 * q) :=
      Nat.mul_le_mul_left _ (paired_descFactorial_bound l q hq)
    _ = (2 * l)! * (l - q)! := by
      rw [← Nat.factorial_mul_descFactorial hq2]
      ring

/-- The part of the entry coefficient independent of the order `m`. -/
private noncomputable def triangularCoeff (l q : ℕ) : ℝ :=
  ((2 * l - 2 * q)! : ℝ) * (l ! : ℝ) /
    (((2 * l)! : ℝ) * (q ! : ℝ) * ((l - q)! : ℝ))

private lemma cLMQ_eq_triangularCoeff (l m q : ℕ) :
    cLMQ l m q =
      triangularCoeff l q * ((l - m)! : ℝ) /
        ((l - m - 2 * q)! : ℝ) := by
  unfold cLMQ triangularCoeff
  push_cast
  field_simp [Nat.cast_ne_zero, Nat.factorial_ne_zero] <;> ring

private lemma triangularCoeff_le (l q : ℕ) (hq : 2 * q ≤ l) :
    triangularCoeff l q ≤
      1 / ((q ! : ℝ) * (2 * (l : ℝ)) ^ q) := by
  by_cases hl : l = 0
  · subst l
    have hq0 : q = 0 := by omega
    subst q
    norm_num [triangularCoeff]
  have hlpos : 0 < (l : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hl
  have hf :
      (2 * (l : ℝ)) ^ q * (l ! : ℝ) * ((2 * l - 2 * q)! : ℝ) ≤
        ((2 * l)! : ℝ) * ((l - q)! : ℝ) := by
    exact_mod_cast paired_factorial_bound l q hq
  have hden :
      0 < ((2 * l)! : ℝ) * (q ! : ℝ) * ((l - q)! : ℝ) := by
    positivity
  have hpowden : 0 < (q ! : ℝ) * (2 * (l : ℝ)) ^ q := by
    positivity
  unfold triangularCoeff
  apply (div_le_div_iff₀ hden hpowden).2
  convert mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (q ! : ℝ) by positivity) using 1 <;> ring

/-- A convenient square-root comparison for the order-dependent factor. -/
private lemma mul_sqrt_le_mul_sqrt
    (A B C D u v : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (huv : u ≤ v) (hcross : A * D ≤ B * C) :
    A * Real.sqrt (u * B * D) ≤ B * Real.sqrt (v * A * C) := by
  have hv : 0 ≤ v := hu.trans huv
  have hsq :
      (A * Real.sqrt (u * B * D)) ^ 2 ≤
        (B * Real.sqrt (v * A * C)) ^ 2 := by
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ u * B * D),
      Real.sq_sqrt (by positivity : 0 ≤ v * A * C)]
    calc
      A ^ 2 * (u * B * D) = (A * B * u) * (A * D) := by ring
      _ ≤ (A * B * u) * (B * C) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = u * (B ^ 2 * A * C) := by ring
      _ ≤ v * (B ^ 2 * A * C) :=
        mul_le_mul_of_nonneg_right huv (by positivity)
      _ = B ^ 2 * (v * A * C) := by ring
  exact (sq_le_sq₀
    (mul_nonneg hA (Real.sqrt_nonneg _))
    (mul_nonneg hB (Real.sqrt_nonneg _))).mp hsq

private lemma betaLM_ratio_le (r : ℝ) (l m q : ℕ)
    (hr : 0 < r) (hq : 2 * q ≤ l - m) :
    betaLM r l m / betaLM r (l - 2 * q) m ≤
      r ^ (2 * q) * ((l - m - 2 * q)! : ℝ) / ((l - m)! : ℝ) := by
  have hql : 2 * q ≤ l := le_trans hq (Nat.sub_le l m)
  have hs : l - 2 * q - m = l - m - 2 * q := by omega
  have ht : l - 2 * q + m = l + m - 2 * q := by omega
  have hcNat :
      (l - m)! * (l - 2 * q + m)! ≤
        (l - m - 2 * q)! * (l + m)! := by
    simpa only [ht] using
      factorial_ratio_mono (l - m) (l + m) (2 * q) hq (by omega)
  have hc :
      ((l - m)! : ℝ) * ((l - 2 * q + m)! : ℝ) ≤
        ((l - m - 2 * q)! : ℝ) * ((l + m)! : ℝ) := by
    exact_mod_cast hcNat
  let U : ℝ := (((2 * l + 1) * (l - m)! * (l + m)! : ℕ) : ℝ)
  let V : ℝ :=
    (((2 * (l - 2 * q) + 1) * (l - 2 * q - m)! *
      (l - 2 * q + m)! : ℕ) : ℝ)
  have hU : 0 < Real.sqrt U := by
    dsimp [U]
    positivity
  have hV : 0 < Real.sqrt V := by
    dsimp [V]
    positivity
  have hangular :
      ((l - m)! : ℝ) * Real.sqrt V ≤
        ((l - m - 2 * q)! : ℝ) * Real.sqrt U := by
    dsimp [U, V]
    simp only [Nat.cast_mul, hs]
    apply mul_sqrt_le_mul_sqrt
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · exact_mod_cast
        (show 2 * (l - 2 * q) + 1 ≤ 2 * l + 1 by omega)
    · exact hc
  have hroot :
      Real.sqrt V / Real.sqrt U ≤
        ((l - m - 2 * q)! : ℝ) / ((l - m)! : ℝ) := by
    apply (div_le_div_iff₀ hU (by positivity : 0 < ((l - m)! : ℝ))).2
    simpa only [mul_comm] using hangular
  have hpow : r ^ l = r ^ (2 * q) * r ^ (l - 2 * q) := by
    rw [← pow_add]
    congr 1
    omega
  have hratio :
      betaLM r l m / betaLM r (l - 2 * q) m =
        r ^ (2 * q) * (Real.sqrt V / Real.sqrt U) := by
    change (r ^ l / Real.sqrt U) /
        (r ^ (l - 2 * q) / Real.sqrt V) =
      r ^ (2 * q) * (Real.sqrt V / Real.sqrt U)
    rw [hpow]
    field_simp [ne_of_gt hU, ne_of_gt hV,
      ne_of_gt (pow_pos hr (l - 2 * q))] <;> ring
  calc
    betaLM r l m / betaLM r (l - 2 * q) m =
        r ^ (2 * q) * (Real.sqrt V / Real.sqrt U) := hratio
    _ ≤ r ^ (2 * q) *
        (((l - m - 2 * q)! : ℝ) / ((l - m)! : ℝ)) :=
      mul_le_mul_of_nonneg_left hroot (le_of_lt (pow_pos hr _))
    _ = r ^ (2 * q) * ((l - m - 2 * q)! : ℝ) /
        ((l - m)! : ℝ) := by ring

private lemma TEntry_le_triangularCoeff (k r : ℝ) (l m q : ℕ)
    (hr : 0 < r) (hq : 2 * q ≤ l - m) :
    TEntry k r l m q ≤ (k * r) ^ (2 * q) * triangularCoeff l q := by
  have hkpow : 0 ≤ k ^ (2 * q) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg k) q
  unfold TEntry
  calc
    cLMQ l m q * k ^ (2 * q) *
        (betaLM r l m / betaLM r (l - 2 * q) m) ≤
      cLMQ l m q * k ^ (2 * q) *
        (r ^ (2 * q) * ((l - m - 2 * q)! : ℝ) /
          ((l - m)! : ℝ)) :=
      mul_le_mul_of_nonneg_left (betaLM_ratio_le r l m q hr hq)
        (mul_nonneg (cLMQ_nonneg l m q) hkpow)
    _ = (k * r) ^ (2 * q) * triangularCoeff l q := by
      rw [cLMQ_eq_triangularCoeff, mul_pow]
      field_simp [Nat.cast_ne_zero, Nat.factorial_ne_zero] <;> ring

/-- The factorial majorant for every admissible triangular entry, including `q = 0`. -/
private lemma abs_TEntry_le_pow_div_factorial (k r : ℝ) (l m q : ℕ)
    (hr : 0 < r) (hq : 2 * q ≤ l - m) :
    |TEntry k r l m q| ≤
      (((k * r) ^ 2) / (2 * (l : ℝ))) ^ q / (q ! : ℝ) := by
  have hql : 2 * q ≤ l := le_trans hq (Nat.sub_le l m)
  have hy : 0 ≤ (k * r) ^ (2 * q) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg (k * r)) q
  rw [abs_of_nonneg (TEntry_nonneg k r l m q hr)]
  calc
    TEntry k r l m q ≤ (k * r) ^ (2 * q) * triangularCoeff l q :=
      TEntry_le_triangularCoeff k r l m q hr hq
    _ ≤ (k * r) ^ (2 * q) *
        (1 / ((q ! : ℝ) * (2 * (l : ℝ)) ^ q)) :=
      mul_le_mul_of_nonneg_left (triangularCoeff_le l q hql) hy
    _ = ((k * r) ^ 2) ^ q /
        ((q ! : ℝ) * (2 * (l : ℝ)) ^ q) := by
      rw [pow_mul]
      ring
    _ = (((k * r) ^ 2) / (2 * (l : ℝ))) ^ q / (q ! : ℝ) := by
      rw [div_pow, div_div]
      congr 1
      ring

/-- A weaker majorant that is uniform in the degree. -/
private lemma abs_TEntry_le_pow_div_factorial_global
    (k r : ℝ) (l m q : ℕ)
    (hr : 0 < r) (hq : 2 * q ≤ l - m) :
    |TEntry k r l m q| ≤ ((k * r) ^ 2) ^ q / (q ! : ℝ) := by
  by_cases hq0 : q = 0
  · subst q
    simp [TEntry_zero k r l m hr]
  have hql : 2 * q ≤ l := le_trans hq (Nat.sub_le l m)
  have hl : 1 ≤ l := by omega
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast hl
  have hden : 0 < 2 * (l : ℝ) := by linarith
  have hbase :
      (k * r) ^ 2 / (2 * (l : ℝ)) ≤ (k * r) ^ 2 := by
    apply (div_le_iff₀ hden).2
    calc
      (k * r) ^ 2 = (k * r) ^ 2 * 1 := by ring
      _ ≤ (k * r) ^ 2 * (2 * (l : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (k * r))
  calc
    |TEntry k r l m q| ≤
        (((k * r) ^ 2) / (2 * (l : ℝ))) ^ q / (q ! : ℝ) :=
      abs_TEntry_le_pow_div_factorial k r l m q hr hq
    _ ≤ ((k * r) ^ 2) ^ q / (q ! : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase q) (by positivity)

/-- A degree-independent bound for the radial factor. -/
private lemma abs_radialFactor_le_exp (l : ℕ) (y : ℝ) :
    |radialFactor l y| ≤ Real.exp (|y| / 4) := by
  refine (abs_radialFactor_le l y).trans ?_
  apply Real.exp_le_exp.mpr
  have hden : (4 : ℝ) ≤ 4 * ((l : ℝ) + 1) := by
    have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  exact div_le_div_of_nonneg_left (abs_nonneg y) (by norm_num) hden

/-- A summable majorant for each row of the complex triangular matrix. -/
private lemma norm_triangular_row_entry_le
    (k r : ℝ) (hr : 0 < r) (m : ℤ) (j q : ℕ) :
    ‖((radialFactor (deg m (j + 2 * q)) ((k * r) ^ 2) *
        TEntry k r (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ)‖ ≤
      Real.exp (((k * r) ^ 2) / 4) *
        (((k * r) ^ 2) ^ q / (q ! : ℝ)) := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (le_of_lt (Real.exp_pos _))
  · have hy : 0 ≤ (k * r) ^ (2 : ℕ) := sq_nonneg (k * r)
    have h :=
      abs_radialFactor_le_exp (deg m (j + 2 * q)) ((k * r) ^ 2)
    rw [abs_of_nonneg hy] at h
    exact h
  · apply abs_TEntry_le_pow_div_factorial_global
      k r (deg m (j + 2 * q)) m.natAbs q hr
    unfold deg
    omega

/-- Every scalar row series converges on every square-summable input. -/
private lemma summable_triangular_row_apply
    (k r : ℝ) (hr : 0 < r) (c : HarmSeq) (m : ℤ) (j : ℕ) :
    Summable (fun q : ℕ =>
      ((radialFactor (deg m (j + 2 * q)) ((k * r) ^ 2) *
        TEntry k r (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) *
          c (m, j + 2 * q)) := by
  have hmajor :
      Summable (fun q : ℕ =>
        (Real.exp (((k * r) ^ 2) / 4) *
          (((k * r) ^ 2) ^ q / (q ! : ℝ))) * ‖c‖) :=
    ((Real.summable_pow_div_factorial ((k * r) ^ 2)).mul_left _).mul_right _
  apply hmajor.of_norm_bounded
  intro q
  rw [norm_mul]
  have hc : ‖c (m, j + 2 * q)‖ ≤ ‖c‖ :=
    lp.norm_apply_le_norm (by norm_num) c (m, j + 2 * q)
  exact mul_le_mul
    (norm_triangular_row_entry_le k r hr m j q)
    hc (norm_nonneg _) (by positivity)

/-- A convenient summable bound for the high-degree correction operators. -/
private noncomputable def triangularMajorant (x : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then 1 / 4 else 2 * (x ^ q / (q ! : ℝ))

private lemma triangularMajorant_nonneg (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
    0 ≤ triangularMajorant x q := by
  unfold triangularMajorant
  split_ifs <;> positivity

private lemma summable_triangularMajorant (x : ℝ) :
    Summable (triangularMajorant x) := by
  have hg : Summable (fun q : ℕ => 2 * (x ^ q / (q ! : ℝ))) :=
    (Real.summable_pow_div_factorial x).mul_left 2
  have ht : Summable (fun n : ℕ => triangularMajorant x (n + 1)) := by
    simpa [triangularMajorant] using (summable_nat_add_iff 1).2 hg
  exact (summable_nat_add_iff 1).1 ht

private lemma tsum_triangularMajorant_le (x : ℝ)
    (hexp : Real.exp x ≤ 9 / 8) :
    (∑' q : ℕ, triangularMajorant x q) ≤ 1 / 2 := by
  have ha := summable_triangularMajorant x
  have hg : Summable (fun q : ℕ => 2 * (x ^ q / (q ! : ℝ))) :=
    (Real.summable_pow_div_factorial x).mul_left 2
  have ha0 : triangularMajorant x 0 = 1 / 4 := by
    simp [triangularMajorant]
  have htail :
      (∑' n : ℕ, triangularMajorant x (n + 1)) =
        ∑' n : ℕ, 2 * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
    apply tsum_congr
    intro n
    simp [triangularMajorant]
  have hgsum :
      (∑' q : ℕ, 2 * (x ^ q / (q ! : ℝ))) = 2 * Real.exp x := by
    rw [tsum_mul_left, real_tsum_pow_div_factorial]
  have hsa := ha.tsum_eq_zero_add
  have hsg := hg.tsum_eq_zero_add
  rw [ha0, htail] at hsa
  rw [hgsum] at hsg
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hsg
  linarith

/-- A concrete cutoff can be chosen using the positive number `log (9 / 8)`. -/
private lemma exists_triangular_cutoff (y : ℝ) :
    ∃ L : ℕ, 1 ≤ L ∧ Real.exp (y / (2 * (L : ℝ))) ≤ 9 / 8 := by
  let d : ℝ := Real.log ((9 : ℝ) / 8)
  have hd : 0 < d := by
    dsimp [d]
    exact Real.log_pos (by norm_num)
  obtain ⟨L, hL⟩ := exists_nat_gt (max (1 : ℝ) (y / (2 * d)))
  have hL1 : (1 : ℝ) < (L : ℝ) :=
    (le_max_left (1 : ℝ) (y / (2 * d))).trans_lt hL
  have hLn : 1 ≤ L := by
    exact_mod_cast hL1.le
  have hLpos : 0 < (L : ℝ) := by
    linarith
  have hquot : y / (2 * d) < (L : ℝ) :=
    (le_max_right (1 : ℝ) (y / (2 * d))).trans_lt hL
  have hyL : y < (L : ℝ) * (2 * d) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * d)).1 hquot
  have hxd : y / (2 * (L : ℝ)) ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).2
    nlinarith
  refine ⟨L, hLn, ?_⟩
  calc
    Real.exp (y / (2 * (L : ℝ))) ≤ Real.exp d :=
      Real.exp_le_exp.mpr hxd
    _ = 9 / 8 := by
      dsimp [d]
      exact Real.exp_log (by norm_num)

/-- The correction entries above the cutoff have a summable small majorant. -/
private lemma norm_triangular_correction_le
    (k r : ℝ) (hr : 0 < r)
    (L : ℕ) (hL : 1 ≤ L)
    (hLexp : Real.exp (((k * r) ^ 2) / (2 * (L : ℝ))) ≤ 9 / 8)
    (l m q : ℕ) (hq : 2 * q ≤ l - m) (hLl : L ≤ l) :
    ‖((radialFactor l ((k * r) ^ 2) *
        TEntry k r l m q : ℝ) : ℂ) -
        (if q = 0 then 1 else 0)‖ ≤
      triangularMajorant (((k * r) ^ 2) / (2 * (L : ℝ))) q := by
  have hy : 0 ≤ (k * r) ^ 2 := sq_nonneg (k * r)
  have hLpos : 0 < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hLlR : (L : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast hLl
  have hlpos : 0 < (l : ℝ) := lt_of_lt_of_le hLpos hLlR
  have hrad_den : 2 * (L : ℝ) ≤ 4 * ((l : ℝ) + 1) := by
    nlinarith
  have hrad_base :
      (k * r) ^ 2 / (4 * ((l : ℝ) + 1)) ≤
        (k * r) ^ 2 / (2 * (L : ℝ)) :=
    div_le_div_of_nonneg_left hy (by positivity) hrad_den
  have hrad_exp :
      Real.exp (|(k * r) ^ 2| / (4 * (l + 1))) ≤ 9 / 8 := by
    rw [abs_of_nonneg hy]
    exact (Real.exp_le_exp.mpr hrad_base).trans hLexp
  by_cases hq0 : q = 0
  · subst q
    have hdiag := abs_radialFactor_sub_one_le l ((k * r) ^ 2)
    have hdiag' : |radialFactor l ((k * r) ^ 2) - 1| ≤ (1 : ℝ) / 4 := by
      linarith
    have hdiagC :
        ‖(radialFactor l ((k * r) ^ 2) : ℂ) - 1‖ ≤ (1 : ℝ) / 4 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hdiag'
    simpa [triangularMajorant, TEntry_zero k r l m hr] using hdiagC
  · have hrad : |radialFactor l ((k * r) ^ 2)| ≤ 2 := by
      have h := abs_radialFactor_le l ((k * r) ^ 2)
      linarith
    have hbase :
        (k * r) ^ 2 / (2 * (l : ℝ)) ≤
          (k * r) ^ 2 / (2 * (L : ℝ)) :=
      div_le_div_of_nonneg_left hy (by positivity)
        (mul_le_mul_of_nonneg_left hLlR (by norm_num))
    have hentry :
        |TEntry k r l m q| ≤
          (((k * r) ^ 2) / (2 * (L : ℝ))) ^ q / (q ! : ℝ) := by
      refine (abs_TEntry_le_pow_div_factorial k r l m q hr hq).trans ?_
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase q) (by positivity)
    simpa only [triangularMajorant, if_neg hq0, sub_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_mul] using
      (mul_le_mul hrad hentry (abs_nonneg (TEntry k r l m q))
        (by norm_num : (0 : ℝ) ≤ 2))

/-- A bounded multiplier followed by an injective reindexing is bounded on `HarmSeq`. -/
private lemma harmSeq_weighted_reindex
    (s : (ℤ × ℕ) → (ℤ × ℕ)) (hs : Function.Injective s)
    (w : (ℤ × ℕ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ i, ‖w i‖ ≤ B) :
    ∃ T : HarmSeq →L[ℂ] HarmSeq,
      ‖T‖ ≤ B ∧
      ∀ (c : HarmSeq) (i : ℤ × ℕ), T c i = w i * c (s i) := by
  have hp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hsum (c : HarmSeq) :
      Summable (fun i : ℤ × ℕ => ‖c i‖ ^ (2 : ℕ)) := by
    simpa only [hp, Real.rpow_two] using
      (lp.memℓp c).summable
        (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have hpoint (c : HarmSeq) (i : ℤ × ℕ) :
      ‖w i * c (s i)‖ ^ (2 : ℕ) ≤ B ^ 2 * ‖c (s i)‖ ^ (2 : ℕ) := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (sq_nonneg _)
  have hweighted (c : HarmSeq) :
      Summable (fun i : ℤ × ℕ => ‖w i * c (s i)‖ ^ (2 : ℕ)) := by
    exact Summable.of_nonneg_of_le
      (fun i => sq_nonneg _) (hpoint c)
      (((hsum c).comp_injective hs).mul_left (B ^ 2))
  have hmem (c : HarmSeq) :
      Memℓp (fun i : ℤ × ℕ => w i * c (s i)) 2 := by
    apply memℓp_gen
    simpa only [hp, Real.rpow_two] using hweighted c
  let T : HarmSeq →ₗ[ℂ] HarmSeq :=
    { toFun := fun c => ⟨fun i => w i * c (s i), hmem c⟩
      map_add' := by
        intro c d
        ext i
        change w i * (c (s i) + d (s i)) =
          w i * c (s i) + w i * d (s i)
        exact mul_add _ _ _
      map_smul' := by
        intro z c
        ext i
        change w i * (z * c (s i)) = z * (w i * c (s i))
        ring }
  have hnormsq (c : HarmSeq) :
      ‖c‖ ^ (2 : ℕ) = ∑' i : ℤ × ℕ, ‖c i‖ ^ (2 : ℕ) := by
    simpa only [hp, Real.rpow_two] using
      lp.norm_rpow_eq_tsum
        (show 0 < (2 : ℝ≥0∞).toReal by norm_num) c
  have hnorm (c : HarmSeq) : ‖T c‖ ≤ B * ‖c‖ := by
    apply (sq_le_sq₀ (norm_nonneg (T c))
      (mul_nonneg hB (norm_nonneg c))).mp
    rw [hnormsq (T c)]
    change (∑' i : ℤ × ℕ, ‖w i * c (s i)‖ ^ (2 : ℕ)) ≤
      (B * ‖c‖) ^ (2 : ℕ)
    calc
      (∑' i : ℤ × ℕ, ‖w i * c (s i)‖ ^ (2 : ℕ)) ≤
          ∑' i : ℤ × ℕ, B ^ 2 * ‖c (s i)‖ ^ (2 : ℕ) :=
        Summable.tsum_le_tsum (hpoint c) (hweighted c)
          (((hsum c).comp_injective hs).mul_left (B ^ 2))
      _ = B ^ 2 * (∑' i : ℤ × ℕ, ‖c (s i)‖ ^ (2 : ℕ)) := by
        rw [tsum_mul_left]
      _ ≤ B ^ 2 * (∑' i : ℤ × ℕ, ‖c i‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj (hsum c) (fun i => sq_nonneg _) hs)
          (sq_nonneg B)
      _ = (B * ‖c‖) ^ (2 : ℕ) := by
        rw [← hnormsq c, mul_pow]
  let Tc : HarmSeq →L[ℂ] HarmSeq := T.mkContinuous B hnorm
  refine ⟨Tc, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound Tc hB hnorm
  · intro c i
    rfl

/-- The high-degree correction is an absolutely summable family of weighted shifts. -/
private lemma triangular_high_kernel
    (A : ℕ → (ℤ × ℕ) → ℂ)
    (L : ℕ) (a : ℕ → ℝ)
    (ha_nonneg : ∀ q, 0 ≤ a q)
    (ha : Summable a)
    (ha_small : (∑' q : ℕ, a q) ≤ 1 / 2)
    (hbound : ∀ (q : ℕ) (m : ℤ) (j : ℕ),
      L ≤ deg m (j + 2 * q) →
        ‖A q (m, j) - (if q = 0 then 1 else 0)‖ ≤ a q) :
    ∃ N : HarmSeq →L[ℂ] HarmSeq,
      ‖N‖ ≤ 1 / 2 ∧
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        HasSum (fun q : ℕ =>
          (if L ≤ deg m (j + 2 * q) then
            A q (m, j) - (if q = 0 then 1 else 0) else 0) *
              c (m, j + 2 * q))
          (N c (m, j)) := by
  let s : ℕ → (ℤ × ℕ) → (ℤ × ℕ) :=
    fun q i => (i.1, i.2 + 2 * q)
  let w : ℕ → (ℤ × ℕ) → ℂ :=
    fun q i => if L ≤ deg i.1 (i.2 + 2 * q) then
      A q i - (if q = 0 then 1 else 0) else 0
  have hs (q : ℕ) : Function.Injective (s q) := by
    intro i j hij
    have hfst := congrArg (fun p : ℤ × ℕ => p.1) hij
    have hsnd := congrArg (fun p : ℤ × ℕ => p.2) hij
    dsimp [s] at hfst hsnd
    exact Prod.ext hfst (Nat.add_right_cancel hsnd)
  have hw (q : ℕ) (i : ℤ × ℕ) : ‖w q i‖ ≤ a q := by
    by_cases h : L ≤ deg i.1 (i.2 + 2 * q)
    · simpa only [w, if_pos h] using hbound q i.1 i.2 h
    · simpa only [w, if_neg h, norm_zero] using ha_nonneg q
  have hex (q : ℕ) :
      ∃ T : HarmSeq →L[ℂ] HarmSeq,
        ‖T‖ ≤ a q ∧
        ∀ (c : HarmSeq) (i : ℤ × ℕ), T c i = w q i * c (s q i) :=
    harmSeq_weighted_reindex (s q) (hs q) (w q) (a q)
      (ha_nonneg q) (hw q)
  choose T hTnorm hTapply using hex
  have hTs : Summable T := ha.of_norm_bounded hTnorm
  let N : HarmSeq →L[ℂ] HarmSeq := ∑' q : ℕ, T q
  refine ⟨N, ?_, ?_⟩
  · exact (tsum_of_norm_bounded ha.hasSum hTnorm).trans ha_small
  · intro c m j
    let ev : (HarmSeq →L[ℂ] HarmSeq) →L[ℂ] ℂ :=
      ({ toFun := fun U => U c (m, j)
         map_add' := by
           intro U V
           rfl
         map_smul' := by
           intro z U
           rfl } : (HarmSeq →L[ℂ] HarmSeq) →ₗ[ℂ] ℂ).mkContinuous
        ‖c‖ (by
          intro U
          calc
            ‖U c (m, j)‖ ≤ ‖U c‖ :=
              lp.norm_apply_le_norm (by norm_num) (U c) (m, j)
            _ ≤ ‖U‖ * ‖c‖ := U.le_opNorm c
            _ = ‖c‖ * ‖U‖ := mul_comm _ _)
    have hev : HasSum (fun q : ℕ => ev (T q)) (ev N) :=
      hTs.hasSum.map ev ev.continuous
    convert hev using 1
    · funext q
      exact (hTapply q c (m, j)).symm
    · rfl

/-- Below the degree cutoff there are only finitely many matrix entries. -/
private lemma triangular_low_kernel
    (A : ℕ → (ℤ × ℕ) → ℂ) (L : ℕ) :
    ∃ F : HarmSeq →L[ℂ] HarmSeq,
      FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        HasSum (fun q : ℕ =>
          (if deg m (j + 2 * q) < L then
            A q (m, j) - (if q = 0 then 1 else 0) else 0) *
              c (m, j + 2 * q))
          (F c (m, j)) := by
  classical
  let M : Finset ℤ :=
    (Finset.range L).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.range L).image (fun n : ℕ => -(n : ℤ))
  let S : Finset (ℤ × ℕ) := M.product (Finset.range L)
  have hS (m : ℤ) (j q : ℕ) (h : deg m (j + 2 * q) < L) :
      (m, j) ∈ S := by
    have hj : j < L := by
      unfold deg at h
      omega
    have hm : m.natAbs < L := by
      unfold deg at h
      omega
    have hmM : m ∈ M := by
      dsimp [M]
      apply Finset.mem_union.mpr
      cases m with
      | ofNat n =>
          left
          apply Finset.mem_image.mpr
          exact ⟨n, by simpa using hm, rfl⟩
      | negSucc n =>
          right
          apply Finset.mem_image.mpr
          refine ⟨n + 1, ?_, ?_⟩
          · simpa using hm
          · omega
    exact Finset.mem_product.mpr ⟨hmM, Finset.mem_range.mpr hj⟩
  let s : ℕ → (ℤ × ℕ) → (ℤ × ℕ) :=
    fun q i => (i.1, i.2 + 2 * q)
  let w : ℕ → (ℤ × ℕ) → ℂ :=
    fun q i => if deg i.1 (i.2 + 2 * q) < L then
      A q i - (if q = 0 then 1 else 0) else 0
  have hs (q : ℕ) : Function.Injective (s q) := by
    intro i j hij
    have hfst := congrArg (fun p : ℤ × ℕ => p.1) hij
    have hsnd := congrArg (fun p : ℤ × ℕ => p.2) hij
    dsimp [s] at hfst hsnd
    exact Prod.ext hfst (Nat.add_right_cancel hsnd)
  have hw_support (q : ℕ) (i : ℤ × ℕ) (hi : i ∉ S) :
      w q i = 0 := by
    have h : ¬ deg i.1 (i.2 + 2 * q) < L := by
      intro hdeg
      exact hi (hS i.1 i.2 q hdeg)
    simp only [w, if_neg h]
  have hwbound (q : ℕ) (i : ℤ × ℕ) :
      ‖w q i‖ ≤ ∑ t ∈ S, ‖w q t‖ := by
    by_cases hi : i ∈ S
    · exact Finset.single_le_sum (fun t _ => norm_nonneg (w q t)) hi
    · rw [hw_support q i hi, norm_zero]
      exact Finset.sum_nonneg (fun t _ => norm_nonneg (w q t))
  have hex (q : ℕ) :
      ∃ T : HarmSeq →L[ℂ] HarmSeq,
        ‖T‖ ≤ (∑ i ∈ S, ‖w q i‖) ∧
        ∀ (c : HarmSeq) (i : ℤ × ℕ), T c i = w q i * c (s q i) :=
    harmSeq_weighted_reindex (s q) (hs q) (w q)
      (∑ i ∈ S, ‖w q i‖)
      (Finset.sum_nonneg (fun i _ => norm_nonneg (w q i)))
      (hwbound q)
  choose T hTnorm hTapply using hex
  let F : HarmSeq →L[ℂ] HarmSeq := ∑ q ∈ Finset.range L, T q
  have hFapply (c : HarmSeq) (i : ℤ × ℕ) :
      F c i = ∑ q ∈ Finset.range L, w q i * c (s q i) := by
    let ev : (HarmSeq →L[ℂ] HarmSeq) →ₗ[ℂ] ℂ :=
      { toFun := fun U => U c i
        map_add' := by
          intro U V
          rfl
        map_smul' := by
          intro z U
          rfl }
    change ev (∑ q ∈ Finset.range L, T q) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact hTapply q c i
  have hFsupport (c : HarmSeq) (i : ℤ × ℕ) (hi : i ∉ S) :
      F c i = 0 := by
    rw [hFapply]
    apply Finset.sum_eq_zero
    intro q hq
    rw [hw_support q i hi, zero_mul]
  let R : LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq) →ₗ[ℂ]
      ({i : ℤ × ℕ // i ∈ S} → ℂ) :=
    { toFun := fun u i => u.1 i.1
      map_add' := by
        intro u v
        rfl
      map_smul' := by
        intro z u
        rfl }
  have hR : Function.Injective R := by
    intro u v huv
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ S
    · exact congrFun huv ⟨i, hi⟩
    · change u.1 i = v.1 i
      obtain ⟨c, hc⟩ := u.2
      obtain ⟨d, hd⟩ := v.2
      rw [← hc, ← hd]
      exact (hFsupport c i hi).trans (hFsupport d i hi).symm
  have hfinite :
      FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) :=
    FiniteDimensional.of_injective R hR
  refine ⟨F, hfinite, ?_⟩
  intro c m j
  change HasSum (fun q : ℕ => w q (m, j) * c (s q (m, j)))
    (F c (m, j))
  rw [hFapply]
  apply hasSum_sum_of_ne_finset_zero
  intro q hq
  have hLq : L ≤ q := by
    simpa only [Finset.mem_range, not_lt] using hq
  have hdeg : ¬ deg m (j + 2 * q) < L := by
    unfold deg
    omega
  simp only [w, if_neg hdeg, zero_mul]

/-- The purely operator-theoretic construction for an arbitrary triangular kernel.

The low-degree part has only finitely many nonzero matrix entries. The high-degree
part is a norm-convergent sum of weighted shifts with bounds `a q`. -/
private lemma triangular_kernel_decomposition
    (A : ℕ → (ℤ × ℕ) → ℂ)
    (L : ℕ) (a : ℕ → ℝ)
    (ha_nonneg : ∀ q, 0 ≤ a q)
    (ha : Summable a)
    (ha_small : (∑' q : ℕ, a q) ≤ 1 / 2)
    (hbound : ∀ (q : ℕ) (m : ℤ) (j : ℕ),
      L ≤ deg m (j + 2 * q) →
        ‖A q (m, j) - (if q = 0 then 1 else 0)‖ ≤ a q)
    (hrow : ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
      Summable (fun q : ℕ => A q (m, j) * c (m, j + 2 * q))) :
    ∃ N F : HarmSeq →L[ℂ] HarmSeq,
      ‖N‖ ≤ 1 / 2 ∧
      FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        (c + N c + F c) (m, j) =
          ∑' q : ℕ, A q (m, j) * c (m, j + 2 * q) := by
  obtain ⟨N, hN, hNsum⟩ :=
    triangular_high_kernel A L a ha_nonneg ha ha_small hbound
  obtain ⟨F, hF, hFsum⟩ := triangular_low_kernel A L
  refine ⟨N, F, hN, hF, ?_⟩
  intro c m j
  let e : ℕ → ℂ := fun q =>
    (if q = 0 then 1 else 0) * c (m, j + 2 * q)
  have he_support : ∀ q ∉ ({0} : Finset ℕ), e q = 0 := by
    intro q hq
    have hq0 : q ≠ 0 := by
      simpa only [Finset.mem_singleton] using hq
    simp [e, hq0]
  have hid : HasSum e (c (m, j)) := by
    have hh : HasSum e (∑ q ∈ ({0} : Finset ℕ), e q) :=
      hasSum_sum_of_ne_finset_zero he_support
    simpa [e] using hh
  have hsum := (hid.add (hNsum c m j)).add (hFsum c m j)
  have hsum' :
      HasSum (fun q : ℕ => A q (m, j) * c (m, j + 2 * q))
        ((c + N c + F c) (m, j)) := by
    convert hsum using 1
    · funext q
      dsimp [e]
      by_cases h : L ≤ deg m (j + 2 * q)
      · simp only [if_pos h, if_neg (Nat.not_lt.mpr h),
          zero_mul, add_zero]
        ring
      · simp only [if_neg h, if_pos (Nat.lt_of_not_ge h),
          zero_mul, zero_add, add_zero]
        ring
    · rfl
  exact hsum'.tsum_eq.symm

/-- The remaining operator construction; convergence of the scalar rows is separate. -/
private lemma triangular_decomposition_tsum (k r : ℝ) (hr : 0 < r) :
    ∃ N F : HarmSeq →L[ℂ] HarmSeq,
      ‖N‖ ≤ 1 / 2 ∧
      FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        (c + N c + F c) (m, j) =
          ∑' q : ℕ,
            ((radialFactor (deg m (j + 2 * q)) ((k * r) ^ 2) *
              TEntry k r (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) *
                c (m, j + 2 * q) := by
  obtain ⟨L, hL, hLexp⟩ := exists_triangular_cutoff ((k * r) ^ 2)
  refine triangular_kernel_decomposition
    (fun q i =>
      ((radialFactor (deg i.1 (i.2 + 2 * q)) ((k * r) ^ 2) *
        TEntry k r (deg i.1 (i.2 + 2 * q)) i.1.natAbs q : ℝ) : ℂ))
    L (triangularMajorant (((k * r) ^ 2) / (2 * (L : ℝ))))
    (triangularMajorant_nonneg _ (by positivity))
    (summable_triangularMajorant _)
    (tsum_triangularMajorant_le _ hLexp) ?_ ?_
  · intro q m j hdegree
    exact norm_triangular_correction_le k r hr L hL hLexp
      (deg m (j + 2 * q)) m.natAbs q
      (by unfold deg; omega) hdegree
  · intro c m j
    exact summable_triangular_row_apply k r hr c m j

/-- The transposed triangular matrix `(D_r T_r)ᵀ`. -/
theorem triangular_decomposition (k r : ℝ) (hr : 0 < r) :
    ∃ N F : HarmSeq →L[ℂ] HarmSeq, ‖N‖ ≤ 1 / 2 ∧ FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        HasSum (fun q : ℕ => ((radialFactor (deg m (j + 2 * q)) ((k * r) ^ 2) *
            TEntry k r (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) * c (m, j + 2 * q))
          ((c + N c + F c) (m, j)) := by
  obtain ⟨N, F, hN, hF, hformula⟩ :=
    triangular_decomposition_tsum k r hr
  refine ⟨N, F, hN, hF, ?_⟩
  intro c m j
  rw [hformula c m j]
  exact (summable_triangular_row_apply k r hr c m j).hasSum

end MaxwellCapacity
