/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! The slope of a decreasing sequence from upper and lower bounds of its products, up to negligible sequences. -/

@[expose] public section

open Filter Topology

namespace MaxwellCapacity

/-- Smaller than every `e^{-Λ √n}`. -/
def IsNegligible (v : ℕ → ℝ) : Prop := ∀ Λ : ℝ, ∀ᶠ n : ℕ in atTop, v n ≤ Real.exp (-(Λ * √(n : ℝ)))

private theorem factorial_exp_tendsto (C ρ K : ℝ) :
    Tendsto
      (fun n : ℕ =>
        C * ρ ^ n / (n.factorial : ℝ) * Real.exp (K * (n : ℝ)))
      atTop (𝓝 0) := by
  have hexp (n : ℕ) :
      Real.exp (K * (n : ℝ)) = (Real.exp K) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ih, pow_succ]
  have hlim :
      Tendsto
        (fun n : ℕ => (ρ * Real.exp K) ^ n / (n.factorial : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop _
  have hlim' := hlim.const_mul C
  simp only [mul_zero] at hlim'
  convert hlim' using 1
  funext n
  rw [mul_pow, ← hexp n]
  ring

theorem isNegligible_of_factorial (v : ℕ → ℝ) (hv : Antitone v) (q : ℕ) (C ρ : ℝ)
    (h : ∀ J : ℕ, v (q * ((J + 1) * (J + 2))) ≤ C * ρ ^ (J + 1) / ((J + 1).factorial : ℝ)) : IsNegligible v := by
  by_cases hq : q = 0
  · have hv0 : v 0 ≤ 0 := by
      by_contra hnot
      have hpos : 0 < v 0 := lt_of_not_ge hnot
      have he : ∀ᶠ k : ℕ in atTop,
          C * ρ ^ k / (k.factorial : ℝ) < v 0 := by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          ((factorial_exp_tendsto C ρ 0).eventually (gt_mem_nhds hpos))
      obtain ⟨N, hN⟩ := eventually_atTop.1 he
      have hsmall := hN (N + 1) (by omega)
      have hbound := h N
      simp only [hq, zero_mul] at hbound
      linarith
    intro Λ
    exact Filter.Eventually.of_forall fun n =>
      (hv (Nat.zero_le n)).trans
        (hv0.trans (le_of_lt (Real.exp_pos _)))
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    intro Λ
    let K : ℝ := 3 * (|Λ| + 1) * ((q : ℝ) + 1)
    have he : ∀ᶠ k : ℕ in atTop,
        C * ρ ^ k / (k.factorial : ℝ) ≤
          Real.exp (-(K * (k : ℝ))) := by
      filter_upwards
        [(factorial_exp_tendsto C ρ K).eventually
          (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk
      have hdiv :
          C * ρ ^ k / (k.factorial : ℝ) <
            1 / Real.exp (K * (k : ℝ)) :=
        (lt_div_iff₀ (Real.exp_pos _)).2 hk
      simpa only [one_div, Real.exp_neg] using hdiv.le
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    refine eventually_atTop.2 ⟨q * ((N + 2) * (N + 3)), ?_⟩
    intro n hn
    have hex : ∃ k : ℕ, n < q * ((k + 1) * (k + 2)) := by
      refine ⟨n, ?_⟩
      have hmul :
          (n + 1) * (n + 2) ≤ q * ((n + 1) * (n + 2)) := by
        calc
          (n + 1) * (n + 2) = 1 * ((n + 1) * (n + 2)) :=
            (one_mul _).symm
          _ ≤ q * ((n + 1) * (n + 2)) :=
            Nat.mul_le_mul_right ((n + 1) * (n + 2)) hqpos
      nlinarith
    let k : ℕ := Nat.find hex
    have hk : n < q * ((k + 1) * (k + 2)) := Nat.find_spec hex
    have hNk : N + 1 ≤ k := by
      by_contra hnot
      have hkN : k ≤ N := by omega
      have hmul :
          q * ((k + 1) * (k + 2)) ≤ q * ((N + 2) * (N + 3)) :=
        Nat.mul_le_mul_left q
          (Nat.mul_le_mul
            (by omega : k + 1 ≤ N + 2)
            (by omega : k + 2 ≤ N + 3))
      omega
    have hkpos : 1 ≤ k := by omega
    have hka : k - 1 + 1 = k := by omega
    have hkb : k - 1 + 2 = k + 1 := by omega
    have hprev : q * (k * (k + 1)) ≤ n := by
      by_contra hnot
      have hlt :
          n < q * (((k - 1) + 1) * ((k - 1) + 2)) := by
        rw [hka, hkb]
        omega
      have hmin : k ≤ k - 1 := Nat.find_min' hex hlt
      omega
    have hsamp := h (k - 1)
    rw [hka, hkb] at hsamp
    have hvn :
        v n ≤ C * ρ ^ k / (k.factorial : ℝ) :=
      (hv hprev).trans hsamp
    have hqR : 0 ≤ (q : ℝ) := by positivity
    have hkR : 0 ≤ (k : ℝ) := by positivity
    have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hkpos
    have hcast :
        (n : ℝ) <
          (q : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      exact_mod_cast hk
    have hkn2 :
        (n : ℝ) ≤
          (q : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 2)) := by
      calc
        (n : ℝ) ≤
            (q : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
          hcast.le
        _ ≤ (q : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hqR
    have hqsq : (q : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (q : ℝ)]
    have hkn3 :
        (n : ℝ) ≤ (((q : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := by
      calc
        (n : ℝ) ≤
            (q : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 2)) := hkn2
        _ ≤ ((q : ℝ) + 1) ^ 2 *
            (((k : ℝ) + 2) * ((k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hqsq (by positivity)
        _ = (((q : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := by ring
    have hroot :
        √(n : ℝ) ≤ ((q : ℝ) + 1) * ((k : ℝ) + 2) := by
      calc
        √(n : ℝ) ≤
            √((((q : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2) :=
          Real.sqrt_le_sqrt hkn3
        _ = ((q : ℝ) + 1) * ((k : ℝ) + 2) :=
          Real.sqrt_sq (by positivity)
    have hroot' :
        √(n : ℝ) ≤ 3 * ((q : ℝ) + 1) * (k : ℝ) := by
      calc
        √(n : ℝ) ≤ ((q : ℝ) + 1) * ((k : ℝ) + 2) := hroot
        _ ≤ ((q : ℝ) + 1) * (3 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * ((q : ℝ) + 1) * (k : ℝ) := by ring
    have hΛ : Λ * √(n : ℝ) ≤ K * (k : ℝ) := by
      calc
        Λ * √(n : ℝ) ≤ (|Λ| + 1) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (by linarith [le_abs_self Λ]) (Real.sqrt_nonneg _)
        _ ≤ (|Λ| + 1) * (3 * ((q : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hroot' (by positivity)
        _ = K * (k : ℝ) := by
          dsimp [K]
          ring
    exact hvn.trans
      ((hN k (by omega)).trans (Real.exp_le_exp.mpr (neg_le_neg hΛ)))

/-- A positive finite product can be written without logarithms of products. -/
private theorem prod_range_eq_exp_sum_log (u : ℕ → ℝ) (n : ℕ)
    (hu : ∀ j < n, 0 < u j) :
    (∏ j ∈ Finset.range n, u j) =
      Real.exp (∑ j ∈ Finset.range n, Real.log (u j)) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add,
        ← ih (fun j hj => hu j (Nat.lt_trans hj (Nat.lt_succ_self n))),
        Real.exp_log (hu n (Nat.lt_succ_self n))]

private theorem positive_pow_eq_exp (A : ℝ) (hA : 0 < A) (n : ℕ) :
    A ^ n = Real.exp ((n : ℝ) * Real.log A) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul, Real.exp_add,
        ← ih, Real.exp_log hA]

private theorem sqrt_model_product_eq_exp (t : ℝ) (p n : ℕ) :
    (∏ j ∈ Finset.range n, Real.exp (-(t * (Nat.sqrt (j / p) : ℝ)))) =
      Real.exp (-(t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih,
        ← Real.exp_add] <;> congr 1 <;> ring

private theorem product_model_eq_exp (A t : ℝ) (hA : 0 < A) (p n : ℕ) :
    A ^ n *
        (∏ j ∈ Finset.range n, Real.exp (-(t * (Nat.sqrt (j / p) : ℝ)))) =
      Real.exp
        ((n : ℝ) * Real.log A -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) := by
  rw [positive_pow_eq_exp A hA n, sqrt_model_product_eq_exp t p n,
    ← Real.exp_add] <;> congr 1 <;> ring

/-- The lower product bound forces every individual factor to be positive. -/
private theorem positive_of_lower_product_bound
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (A t : ℝ) (hA : 0 < A) (p : ℕ)
    (hb : ∀ n,
      A ^ n *
          (∏ j ∈ Finset.range n, Real.exp (-(t * (Nat.sqrt (j / p) : ℝ)))) ≤
        ∏ j ∈ Finset.range n, u j) :
    ∀ n, 0 < u n := by
  intro n
  have hpos : 0 < ∏ j ∈ Finset.range (n + 1), u j := by
    have hn := hb (n + 1)
    rw [product_model_eq_exp A t hA p (n + 1)] at hn
    exact lt_of_lt_of_le (Real.exp_pos _) hn
  by_contra hnot
  have hz : u n = 0 := le_antisymm (le_of_not_gt hnot) (hu n)
  rw [Finset.prod_range_succ, hz, mul_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- A crude bound sufficient for proving positivity of the target sequence. -/
private theorem sqrt_model_sum_le (p n : ℕ) :
    (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
      (n : ℝ) * √(n : ℝ) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      (Nat.sqrt (j / p) : ℝ) ≤ √(n : ℝ) := by
    have hs : Nat.sqrt (j / p) ^ 2 ≤ n :=
      (Nat.sqrt_le' (j / p)).trans
        ((Nat.div_le_self j p).trans (Finset.mem_range.mp hj).le)
    have hsR : (Nat.sqrt (j / p) : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast hs
    calc
      (Nat.sqrt (j / p) : ℝ) =
          √((Nat.sqrt (j / p) : ℝ) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hsR
  calc
    (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
        ∑ j ∈ Finset.range n, √(n : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (n : ℝ) * √(n : ℝ) := by
      simp [nsmul_eq_mul]

private theorem log_lower_of_log_product_bound
    (u : ℕ → ℝ) (hu : Antitone u) (hupos : ∀ n, 0 < u n)
    (B t : ℝ) (ht : 0 ≤ t) (p : ℕ)
    (hb : ∀ n : ℕ,
      (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
        ∑ j ∈ Finset.range n, Real.log (u j))
    (n : ℕ) (hn : 0 < n) :
    2 * B - Real.log (u 0) - 4 * t * √(n : ℝ) ≤ Real.log (u n) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn
  have hfirst :
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * Real.log (u 0) := by
    calc
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
          ∑ j ∈ Finset.range n, Real.log (u 0) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log (hupos j) (hu (Nat.zero_le j))
      _ = (n : ℝ) * Real.log (u 0) := by
        simp [nsmul_eq_mul]
  have hsecond :
      (∑ j ∈ Finset.range n, Real.log (u (n + j))) ≤
        (n : ℝ) * Real.log (u n) := by
    calc
      (∑ j ∈ Finset.range n, Real.log (u (n + j))) ≤
          ∑ j ∈ Finset.range n, Real.log (u n) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log (hupos (n + j)) (hu (by omega : n ≤ n + j))
      _ = (n : ℝ) * Real.log (u n) := by
        simp [nsmul_eq_mul]
  have hupper :
      (∑ j ∈ Finset.range (n + n), Real.log (u j)) ≤
        (n : ℝ) * Real.log (u 0) + (n : ℝ) * Real.log (u n) := by
    rw [Finset.sum_range_add]
    simpa only [Nat.add_comm] using add_le_add hfirst hsecond
  have hroot : √((n + n : ℕ) : ℝ) ≤ 2 * √(n : ℝ) := by
    calc
      √((n + n : ℕ) : ℝ) ≤ √((2 * √(n : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        push_cast
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]
      _ = 2 * √(n : ℝ) := Real.sqrt_sq (by positivity)
  have hmodel :
      (∑ j ∈ Finset.range (n + n), (Nat.sqrt (j / p) : ℝ)) ≤
        4 * (n : ℝ) * √(n : ℝ) := by
    calc
      (∑ j ∈ Finset.range (n + n), (Nat.sqrt (j / p) : ℝ)) ≤
          ((n + n : ℕ) : ℝ) * √((n + n : ℕ) : ℝ) :=
        sqrt_model_sum_le p (n + n)
      _ ≤ ((n + n : ℕ) : ℝ) * (2 * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 4 * (n : ℝ) * √(n : ℝ) := by
        push_cast
        ring
  have hlower :
      (n : ℝ) * (2 * B - 4 * t * √(n : ℝ)) ≤
        ∑ j ∈ Finset.range (n + n), Real.log (u j) := by
    calc
      (n : ℝ) * (2 * B - 4 * t * √(n : ℝ)) =
          ((n + n : ℕ) : ℝ) * B -
            t * (4 * (n : ℝ) * √(n : ℝ)) := by
        push_cast
        ring
      _ ≤ ((n + n : ℕ) : ℝ) * B -
          t * ∑ j ∈ Finset.range (n + n), (Nat.sqrt (j / p) : ℝ) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hmodel ht) _
      _ ≤ ∑ j ∈ Finset.range (n + n), Real.log (u j) := hb (n + n)
  suffices hmul :
      (n : ℝ) * (2 * B - Real.log (u 0) - 4 * t * √(n : ℝ)) ≤
        (n : ℝ) * Real.log (u n) by
    nlinarith only [hmul, hnR]
  calc
    (n : ℝ) * (2 * B - Real.log (u 0) - 4 * t * √(n : ℝ)) =
        (n : ℝ) * (2 * B - 4 * t * √(n : ℝ)) -
          (n : ℝ) * Real.log (u 0) := by ring
    _ ≤ (∑ j ∈ Finset.range (n + n), Real.log (u j)) -
        (n : ℝ) * Real.log (u 0) :=
      sub_le_sub_right hlower _
    _ ≤ (n : ℝ) * Real.log (u n) := by
      linarith only [hupper]

private theorem positive_of_lower_log_product_bounds
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n)
    (h : ℝ) (hh : 0 < h) (p : ℕ)
    (lower : ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j)) :
    ∀ n, 0 < s n := by
  obtain ⟨u, v, B, C, hu, hupos, hv, hC, hrel, hprod⟩ :=
    lower 1 zero_lt_one
  have ht : 0 ≤ h + 1 := by linarith
  have hpoint :=
    log_lower_of_log_product_bound u hu hupos B (h + 1) ht p hprod
  intro N
  by_contra hnot
  have hsN : s N = 0 :=
    le_antisymm (le_of_not_gt hnot) (hs0 N)
  let D : ℝ := 2 * B - Real.log (u 0)
  let L : ℝ := 8 * (h + 1) + 1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hv L)
  obtain ⟨R, hR⟩ := exists_nat_gt ((|D| + 1) ^ 2)
  let k : ℕ := M + N + R + 1
  have hkM : M ≤ k := by
    dsimp [k]
    omega
  have hkN : N ≤ k := by
    dsimp [k]
    omega
  have hkR : R ≤ k := by
    dsimp [k]
    omega
  have hkp : 0 < k + N := by
    dsimp [k]
    omega
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hNkR : (N : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hkN
  have hR' : (|D| + 1) ^ 2 < (k : ℝ) :=
    hR.trans_le (by exact_mod_cast hkR)
  have hlarge : |D| + 1 < √(k : ℝ) := by
    by_contra hnotlarge
    have hle : √(k : ℝ) ≤ |D| + 1 := le_of_not_gt hnotlarge
    have hnonneg :
        0 ≤ (|D| + 1 - √(k : ℝ)) * (|D| + 1 + √(k : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    nlinarith [Real.sq_sqrt hk0]
  have hval : u (k + N) ≤ Real.exp (-(L * √(k : ℝ))) := by
    calc
      u (k + N) ≤ C * s N + v k := hrel k N
      _ = v k := by simp [hsN]
      _ ≤ Real.exp (-(L * √(k : ℝ))) := hM k hkM
  have hlogupper :
      Real.log (u (k + N)) ≤ -(L * √(k : ℝ)) := by
    have hl := Real.log_le_log (hupos (k + N)) hval
    simpa only [Real.log_exp] using hl
  have hroot : √((k + N : ℕ) : ℝ) ≤ 2 * √(k : ℝ) := by
    calc
      √((k + N : ℕ) : ℝ) ≤ √((2 * √(k : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        push_cast
        nlinarith [Real.sq_sqrt hk0]
      _ = 2 * √(k : ℝ) := Real.sqrt_sq (by positivity)
  have hmul :
      4 * (h + 1) * √((k + N : ℕ) : ℝ) ≤
        4 * (h + 1) * (2 * √(k : ℝ)) :=
    mul_le_mul_of_nonneg_left hroot (by linarith)
  have hlow := hpoint (k + N) hkp
  have hlow' :
      D - 8 * (h + 1) * √(k : ℝ) ≤ Real.log (u (k + N)) := by
    dsimp [D]
    nlinarith only [hlow, hmul]
  have hbad : D + √(k : ℝ) ≤ 0 := by
    dsimp [L] at hlogupper
    nlinarith only [hlow', hlogupper]
  linarith only [hbad, hlarge, neg_abs_le D]

/-- Discrete bounds for the increments of `x * sqrt x`. -/
private theorem real_sqrt_increment_bounds (n : ℕ) :
    3 * √(n : ℝ) ≤
        2 * (((n : ℝ) + 1) * √((n : ℝ) + 1) -
          (n : ℝ) * √(n : ℝ)) ∧
      2 * (((n : ℝ) + 1) * √((n : ℝ) + 1) -
          (n : ℝ) * √(n : ℝ)) ≤
        3 * √((n : ℝ) + 1) := by
  let a : ℝ := √(n : ℝ)
  let b : ℝ := √((n : ℝ) + 1)
  have ha : a ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hlow :
      2 * (((n : ℝ) + 1) * b - (n : ℝ) * a) - 3 * a =
        (b - a) ^ 2 * (2 * b + a) := by
    calc
      _ = 2 * (b ^ 2 * b - a ^ 2 * a) -
          3 * a * (b ^ 2 - a ^ 2) := by
        rw [ha, hb]
        ring
      _ = _ := by ring
  have hhigh :
      3 * b - 2 * (((n : ℝ) + 1) * b - (n : ℝ) * a) =
        (b - a) ^ 2 * (b + 2 * a) := by
    calc
      _ = 3 * b * (b ^ 2 - a ^ 2) -
          2 * (b ^ 2 * b - a ^ 2 * a) := by
        rw [ha, hb]
        ring
      _ = _ := by ring
  change
    3 * a ≤ 2 * (((n : ℝ) + 1) * b - (n : ℝ) * a) ∧
      2 * (((n : ℝ) + 1) * b - (n : ℝ) * a) ≤ 3 * b
  constructor
  · have hn : 0 ≤ (b - a) ^ 2 * (2 * b + a) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [hlow, hn]
  · have hn : 0 ≤ (b - a) ^ 2 * (b + 2 * a) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [hhigh, hn]

private theorem real_sqrt_sum_bounds (n : ℕ) :
    (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) - √(n : ℝ) ≤
        ∑ j ∈ Finset.range n, √(j : ℝ) ∧
      (∑ j ∈ Finset.range n, √(j : ℝ)) ≤
        (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hstep := real_sqrt_increment_bounds n
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      constructor <;> linarith only [ih.1, ih.2, hstep.1, hstep.2]

private theorem sqrt_model_term_bounds (p j : ℕ) (hp : 0 < p) :
    √(j : ℝ) / √(p : ℝ) - 1 ≤ (Nat.sqrt (j / p) : ℝ) ∧
      (Nat.sqrt (j / p) : ℝ) ≤ √(j : ℝ) / √(p : ℝ) := by
  let a : ℕ := Nat.sqrt (j / p)
  have hloNat : p * a ^ 2 ≤ j := by
    calc
      p * a ^ 2 ≤ p * (j / p) :=
        Nat.mul_le_mul_left p (Nat.sqrt_le' (j / p))
      _ ≤ j := by
        have hid := Nat.mod_add_div j p
        omega
  have hsqhi : j / p + 1 ≤ (a + 1) ^ 2 := by
    dsimp [a]
    have hs := Nat.lt_succ_sqrt (j / p)
    nlinarith
  have hjdiv : j < p * (j / p + 1) := by
    have hmod := Nat.mod_lt j hp
    have hid := Nat.mod_add_div j p
    nlinarith
  have hhiNat : j ≤ p * (a + 1) ^ 2 :=
    hjdiv.le.trans (Nat.mul_le_mul_left p hsqhi)
  have hloR : (p : ℝ) * (a : ℝ) ^ 2 ≤ (j : ℝ) := by
    exact_mod_cast hloNat
  have hhiR : (j : ℝ) ≤ (p : ℝ) * ((a : ℝ) + 1) ^ 2 := by
    exact_mod_cast hhiNat
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  have hpR : 0 < √(p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hlosq : ((a : ℝ) * √(p : ℝ)) ^ 2 ≤ (j : ℝ) := by
    calc
      ((a : ℝ) * √(p : ℝ)) ^ 2 =
          (p : ℝ) * (a : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp0]
        ring
      _ ≤ (j : ℝ) := hloR
  have hhisq :
      (j : ℝ) ≤ (((a : ℝ) + 1) * √(p : ℝ)) ^ 2 := by
    calc
      (j : ℝ) ≤ (p : ℝ) * ((a : ℝ) + 1) ^ 2 := hhiR
      _ = (((a : ℝ) + 1) * √(p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp0]
        ring
  have hlo : (a : ℝ) * √(p : ℝ) ≤ √(j : ℝ) := by
    calc
      (a : ℝ) * √(p : ℝ) =
          √(((a : ℝ) * √(p : ℝ)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(j : ℝ) := Real.sqrt_le_sqrt hlosq
  have hhi : √(j : ℝ) ≤ ((a : ℝ) + 1) * √(p : ℝ) := by
    calc
      √(j : ℝ) ≤ √((((a : ℝ) + 1) * √(p : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hhisq
      _ = ((a : ℝ) + 1) * √(p : ℝ) :=
        Real.sqrt_sq (by positivity)
  change
    √(j : ℝ) / √(p : ℝ) - 1 ≤ (a : ℝ) ∧
      (a : ℝ) ≤ √(j : ℝ) / √(p : ℝ)
  constructor
  · have hd : √(j : ℝ) / √(p : ℝ) ≤ (a : ℝ) + 1 :=
      (div_le_iff₀ hpR).2 hhi
    linarith only [hd]
  · exact (le_div_iff₀ hpR).2 hlo

private theorem sqrt_model_sum_bounds (p n : ℕ) (hp : 0 < p) :
    (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ) -
          (n : ℝ) - √(n : ℝ) / √(p : ℝ) ≤
        ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ∧
      (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
        (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ) := by
  have hsumlo :
      (∑ j ∈ Finset.range n, √(j : ℝ)) / √(p : ℝ) - (n : ℝ) ≤
        ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := by
    have hs :
        (∑ j ∈ Finset.range n, (√(j : ℝ) / √(p : ℝ) - 1)) ≤
          ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (sqrt_model_term_bounds p j hp).1
    simpa only [Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hs
  have hsumhi :
      (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
        (∑ j ∈ Finset.range n, √(j : ℝ)) / √(p : ℝ) := by
    have hs :
        (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
          ∑ j ∈ Finset.range n, √(j : ℝ) / √(p : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (sqrt_model_term_bounds p j hp).2
    simpa only [div_eq_mul_inv, Finset.sum_mul] using hs
  have hreal := real_sqrt_sum_bounds n
  constructor
  · calc
      (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ) -
            (n : ℝ) - √(n : ℝ) / √(p : ℝ) =
          ((2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) - √(n : ℝ)) /
              √(p : ℝ) - (n : ℝ) := by ring
      _ ≤ (∑ j ∈ Finset.range n, √(j : ℝ)) / √(p : ℝ) -
          (n : ℝ) :=
        sub_le_sub_right
          (div_le_div_of_nonneg_right hreal.1 (Real.sqrt_nonneg _)) _
      _ ≤ ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := hsumlo
  · exact hsumhi.trans
      (div_le_div_of_nonneg_right hreal.2 (Real.sqrt_nonneg _))

private theorem sqrt_model_sum_tendsto (p : ℕ) (hp : 0 < p) :
    Tendsto
      (fun n : ℕ =>
        (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) /
          ((n : ℝ) * √(n : ℝ)))
      atTop (𝓝 ((2 / 3 : ℝ) / √(p : ℝ))) := by
  let a : ℝ := (2 / 3 : ℝ) / √(p : ℝ)
  let F : ℕ → ℝ := fun n =>
    (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) /
      ((n : ℝ) * √(n : ℝ))
  change Tendsto F atTop (𝓝 a)
  have hnlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hrootlim : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnlim
  have hinvn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnlim
  have hinvroot :
      Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hrootlim
  have herrlim :
      Tendsto
        (fun n : ℕ =>
          (√(n : ℝ))⁻¹ + (√(p : ℝ))⁻¹ * (n : ℝ)⁻¹)
        atTop (𝓝 (0 : ℝ)) := by
    simpa using hinvroot.add (hinvn.const_mul (√(p : ℝ))⁻¹)
  have hpR : 0 < √(p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hebounds : ∀ᶠ n : ℕ in atTop,
      0 ≤ a - F n ∧
        a - F n ≤ (√(n : ℝ))⁻¹ + (√(p : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
    refine eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    have hnR : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
    have hD : 0 < (n : ℝ) * √(n : ℝ) := mul_pos hnR hr
    have hmodel := sqrt_model_sum_bounds p n hp
    have hFu : F n ≤ a := by
      dsimp [F]
      apply (div_le_iff₀ hD).2
      calc
        (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
            (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ) :=
          hmodel.2
        _ = a * ((n : ℝ) * √(n : ℝ)) := by
          dsimp [a]
          ring
    have hFl :
        a - ((√(n : ℝ))⁻¹ + (√(p : ℝ))⁻¹ * (n : ℝ)⁻¹) ≤ F n := by
      dsimp [F]
      apply (le_div_iff₀ hD).2
      calc
        (a - ((√(n : ℝ))⁻¹ + (√(p : ℝ))⁻¹ * (n : ℝ)⁻¹)) *
              ((n : ℝ) * √(n : ℝ)) =
            (2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ) -
              (n : ℝ) - √(n : ℝ) / √(p : ℝ) := by
          dsimp [a]
          field_simp [ne_of_gt hnR, ne_of_gt hr, ne_of_gt hpR] <;> ring
        _ ≤ ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) :=
          hmodel.1
    constructor <;> linarith only [hFu, hFl]
  have herror : Tendsto (fun n : ℕ => a - F n) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero'
      (hebounds.mono fun n hn => hn.1)
      (hebounds.mono fun n hn => hn.2)
      herrlim
  have hfinal :
      Tendsto (fun n : ℕ => a - (a - F n)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub herror
  simpa only [sub_sub_cancel, sub_zero] using hfinal

private theorem sqrt_model_sum_tail_le (p k n : ℕ) (hp : 0 < p) (hkn : k ≤ n) :
    (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
      (∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
        ((n - k : ℕ) : ℝ) * (√(n : ℝ) / √(p : ℝ)) := by
  have hN : k + (n - k) = n := by omega
  have hsplit :
      (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) =
        (∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
          ∑ j ∈ Finset.range (n - k), (Nat.sqrt ((k + j) / p) : ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range (k + (n - k)),
          (Nat.sqrt (j / p) : ℝ) := by rw [hN]
      _ = _ := by
        simp only [Finset.sum_range_add, Nat.add_comm]
  have htail :
      (∑ j ∈ Finset.range (n - k), (Nat.sqrt ((k + j) / p) : ℝ)) ≤
        ((n - k : ℕ) : ℝ) * (√(n : ℝ) / √(p : ℝ)) := by
    calc
      (∑ j ∈ Finset.range (n - k), (Nat.sqrt ((k + j) / p) : ℝ)) ≤
          ∑ j ∈ Finset.range (n - k), √(n : ℝ) / √(p : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : k + j ≤ n := by
          have hj' := Finset.mem_range.mp hj
          omega
        exact (sqrt_model_term_bounds p (k + j) hp).2.trans
          (div_le_div_of_nonneg_right
            (Real.sqrt_le_sqrt (by exact_mod_cast hjn))
            (Real.sqrt_nonneg _))
      _ = ((n - k : ℕ) : ℝ) * (√(n : ℝ) / √(p : ℝ)) := by
        simp [nsmul_eq_mul]
  rw [hsplit]
  exact add_le_add le_rfl htail

private theorem truncated_log_sum_eq_prefix
    (u : ℕ → ℝ) (hu : Antitone u) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ k ≤ n, (∀ j < k, 0 < u j) ∧
      (∑ j ∈ Finset.range n, Real.log (max (u j) a)) =
        (∑ j ∈ Finset.range k, Real.log (u j)) +
          ((n - k : ℕ) : ℝ) * Real.log a := by
  induction n with
  | zero =>
      refine ⟨0, le_rfl, ?_, ?_⟩
      · intro j hj
        omega
      · simp
  | succ n ih =>
      by_cases hlast : a ≤ u n
      · refine ⟨n + 1, le_rfl, ?_, ?_⟩
        · intro j hj
          have hjn : j ≤ n := by omega
          exact lt_of_lt_of_le ha (hlast.trans (hu hjn))
        · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          have hjn : j ≤ n := by
            have hj' := Finset.mem_range.mp hj
            omega
          rw [max_eq_left (hlast.trans (hu hjn))]
      · obtain ⟨k, hkn, hpos, heq⟩ := ih
        refine ⟨k, hkn.trans (Nat.le_succ n), hpos, ?_⟩
        rw [Finset.sum_range_succ, max_eq_right (le_of_not_ge hlast), heq]
        have hsub : n + 1 - k = n - k + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring

private theorem truncated_log_sum_upper
    (u : ℕ → ℝ) (hu : Antitone u) (B t : ℝ) (p : ℕ)
    (hb : ∀ n, (∀ j < n, 0 < u j) →
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ k ≤ n,
      (∑ j ∈ Finset.range n, Real.log (max (u j) a)) ≤
        (k : ℝ) * B -
          t * ∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ) +
          ((n - k : ℕ) : ℝ) * Real.log a := by
  obtain ⟨k, hkn, hpos, heq⟩ :=
    truncated_log_sum_eq_prefix u hu a ha n
  refine ⟨k, hkn, ?_⟩
  rw [heq]
  exact add_le_add (hb k hpos) le_rfl

private theorem truncated_log_sum_bound
    (u : ℕ → ℝ) (hu : Antitone u)
    (B t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : 0 < p)
    (hb : ∀ n, (∀ j < n, 0 < u j) →
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (n : ℕ) (R : ℝ) (hR : t * (√(n : ℝ) / √(p : ℝ)) ≤ R) :
    (∑ j ∈ Finset.range n, Real.log (max (u j) (Real.exp (-R)))) ≤
      (n : ℝ) * max B 0 -
        t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := by
  obtain ⟨k, hkn, htrunc⟩ :=
    truncated_log_sum_upper u hu B t p hb
      (Real.exp (-R)) (Real.exp_pos _) n
  rw [Real.log_exp] at htrunc
  have hkB : (k : ℝ) * B ≤ (n : ℝ) * max B 0 := by
    calc
      (k : ℝ) * B ≤ (k : ℝ) * max B 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ (n : ℝ) * max B 0 :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast hkn) (le_max_right _ _)
  have hpen :
      t * (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
        t * (∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
          ((n - k : ℕ) : ℝ) * R := by
    calc
      t * (∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) ≤
          t * ((∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
            ((n - k : ℕ) : ℝ) * (√(n : ℝ) / √(p : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (sqrt_model_sum_tail_le p k n hp hkn) ht
      _ = t * (∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
          ((n - k : ℕ) : ℝ) * (t * (√(n : ℝ) / √(p : ℝ))) := by ring
      _ ≤ t * (∑ j ∈ Finset.range k, (Nat.sqrt (j / p) : ℝ)) +
          ((n - k : ℕ) : ℝ) * R := by
        have hmul :
            ((n - k : ℕ) : ℝ) * (t * (√(n : ℝ) / √(p : ℝ))) ≤
              ((n - k : ℕ) : ℝ) * R :=
          mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ ((n - k : ℕ) : ℝ))
        exact add_le_add le_rfl hmul
  linarith only [htrunc, hkB, hpen]

private theorem shifted_truncated_log_sum_le
    (s u : ℕ → ℝ) (hs : Antitone s)
    (C a : ℝ) (hC : 0 < C) (ha : 0 < a) (m n : ℕ)
    (hrel : ∀ j, s (m + j) ≤ C * u j + a) :
    (∑ j ∈ Finset.range (m + n), Real.log (max (s j) a)) ≤
      (m : ℝ) * Real.log (max (s 0) a) +
        (n : ℝ) * Real.log (C + 1) +
          ∑ j ∈ Finset.range n, Real.log (max (u j) a) := by
  have hhead :
      (∑ j ∈ Finset.range m, Real.log (max (s j) a)) ≤
        (m : ℝ) * Real.log (max (s 0) a) := by
    calc
      (∑ j ∈ Finset.range m, Real.log (max (s j) a)) ≤
          ∑ j ∈ Finset.range m, Real.log (max (s 0) a) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log
          (lt_of_lt_of_le ha (le_max_right _ _))
          (max_le_max (hs (Nat.zero_le j)) le_rfl)
      _ = (m : ℝ) * Real.log (max (s 0) a) := by
        simp [nsmul_eq_mul]
  have hpoint (j : ℕ) :
      Real.log (max (s (m + j)) a) ≤
        Real.log (C + 1) + Real.log (max (u j) a) := by
    have hb : 0 < max (u j) a :=
      lt_of_lt_of_le ha (le_max_right _ _)
    have hCp : 0 < C + 1 := by linarith
    have hsbound : s (m + j) ≤ (C + 1) * max (u j) a := by
      calc
        s (m + j) ≤ C * u j + a := hrel j
        _ ≤ C * max (u j) a + max (u j) a :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le)
            (le_max_right _ _)
        _ = (C + 1) * max (u j) a := by ring
    have habound : a ≤ (C + 1) * max (u j) a := by
      calc
        a ≤ max (u j) a := le_max_right _ _
        _ = 1 * max (u j) a := (one_mul _).symm
        _ ≤ (C + 1) * max (u j) a :=
          mul_le_mul_of_nonneg_right (by linarith) hb.le
    have hlog := Real.log_le_log
      (lt_of_lt_of_le ha (le_max_right (s (m + j)) a))
      (max_le hsbound habound)
    rw [Real.log_mul (ne_of_gt hCp) (ne_of_gt hb)] at hlog
    exact hlog
  have htail :
      (∑ j ∈ Finset.range n, Real.log (max (s (m + j)) a)) ≤
        (n : ℝ) * Real.log (C + 1) +
          ∑ j ∈ Finset.range n, Real.log (max (u j) a) := by
    calc
      (∑ j ∈ Finset.range n, Real.log (max (s (m + j)) a)) ≤
          ∑ j ∈ Finset.range n,
            (Real.log (C + 1) + Real.log (max (max (u j) a) a)) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [max_self, max_assoc] using hpoint j
      _ = (n : ℝ) * Real.log (C + 1) +
          ∑ j ∈ Finset.range n, Real.log (max (u j) a) := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul, max_assoc]
  calc
    (∑ j ∈ Finset.range (m + n), Real.log (max (s j) a)) =
        (∑ j ∈ Finset.range m, Real.log (max (s j) a)) +
          ∑ j ∈ Finset.range n, Real.log (max (s (m + j)) a) := by
      simp only [Finset.sum_range_add, Nat.add_comm]
    _ ≤ (m : ℝ) * Real.log (max (s 0) a) +
        ((n : ℝ) * Real.log (C + 1) +
          ∑ j ∈ Finset.range n, Real.log (max (u j) a)) :=
      add_le_add hhead htail
    _ = (m : ℝ) * Real.log (max (s 0) a) +
        (n : ℝ) * Real.log (C + 1) +
          ∑ j ∈ Finset.range n, Real.log (max (u j) a) := by ring

private theorem shifted_truncated_log_sum_bound
    (s u v : ℕ → ℝ) (hs : Antitone s) (hu : Antitone u)
    (B t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : 0 < p)
    (hb : ∀ n, (∀ j < n, 0 < u j) →
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (C : ℝ) (hC : 0 < C) (m n : ℕ) (R : ℝ)
    (hrel : ∀ j, s (m + j) ≤ C * u j + v m)
    (hv : v m ≤ Real.exp (-R))
    (hR : t * (√(n : ℝ) / √(p : ℝ)) ≤ R) :
    (∑ j ∈ Finset.range (m + n),
      Real.log (max (s j) (Real.exp (-R)))) ≤
        (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) +
          (n : ℝ) * (Real.log (C + 1) + max B 0) -
            t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := by
  have htransfer :=
    shifted_truncated_log_sum_le s u hs C (Real.exp (-R))
      hC (Real.exp_pos _) m n
      (fun j => (hrel j).trans (add_le_add le_rfl hv))
  have htrunc :=
    truncated_log_sum_bound u hu B t ht p hp hb n R hR
  calc
    (∑ j ∈ Finset.range (m + n),
        Real.log (max (s j) (Real.exp (-R)))) ≤
        (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) +
          (n : ℝ) * Real.log (C + 1) +
            ∑ j ∈ Finset.range n,
              Real.log (max (u j) (Real.exp (-R))) := htransfer
    _ ≤ (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) +
        (n : ℝ) * Real.log (C + 1) +
          ((n : ℝ) * max B 0 -
            t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) :=
      add_le_add le_rfl htrunc
    _ = (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) +
        (n : ℝ) * (Real.log (C + 1) + max B 0) -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) := by ring

private theorem negligible_div_bound
    (v : ℕ → ℝ) (hv : IsNegligible v)
    (k : ℕ) (hk : 0 < k) (Λ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      v (n / k) ≤ Real.exp (-(Λ * √(n : ℝ))) := by
  let A : ℝ := 2 * (k : ℝ) + 1
  let K : ℝ := (|Λ| + 1) * A
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hv K)
  refine eventually_atTop.2 ⟨k * (M + 1), ?_⟩
  intro n hn
  have hmod := Nat.mod_lt n hk
  have hid := Nat.mod_add_div n k
  have hm : M + 1 ≤ n / k := by
    by_contra hnot
    have hd : n / k ≤ M := by omega
    have hmul := Nat.mul_le_mul_left k hd
    nlinarith
  have hm1 : 1 ≤ n / k := by omega
  have hnle : n ≤ 2 * k * (n / k) := by
    have hmul := Nat.mul_le_mul_left k hm1
    nlinarith
  have hkR : 0 ≤ (k : ℝ) := by positivity
  have hmR : 0 ≤ ((n / k : ℕ) : ℝ) := by positivity
  have hnleR :
      (n : ℝ) ≤ 2 * (k : ℝ) * ((n / k : ℕ) : ℝ) := by
    exact_mod_cast hnle
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hAsq : 2 * (k : ℝ) ≤ A ^ 2 := by
    dsimp [A]
    nlinarith [sq_nonneg (k : ℝ)]
  have hnsq :
      (n : ℝ) ≤ (A * √((n / k : ℕ) : ℝ)) ^ 2 := by
    calc
      (n : ℝ) ≤ 2 * (k : ℝ) * ((n / k : ℕ) : ℝ) := hnleR
      _ ≤ A ^ 2 * ((n / k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hAsq hmR
      _ = (A * √((n / k : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmR]
  have hroot :
      √(n : ℝ) ≤ A * √((n / k : ℕ) : ℝ) := by
    calc
      √(n : ℝ) ≤ √((A * √((n / k : ℕ) : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hnsq
      _ = A * √((n / k : ℕ) : ℝ) :=
        Real.sqrt_sq (mul_nonneg hA (Real.sqrt_nonneg _))
  have hΛ :
      Λ * √(n : ℝ) ≤ K * √((n / k : ℕ) : ℝ) := by
    calc
      Λ * √(n : ℝ) ≤ (|Λ| + 1) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self Λ]) (Real.sqrt_nonneg _)
      _ ≤ (|Λ| + 1) * (A * √((n / k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = K * √((n / k : ℕ) : ℝ) := by
        dsimp [K]
        ring
  exact (hM (n / k) (by omega)).trans
    (Real.exp_le_exp.mpr (neg_le_neg hΛ))

private theorem shifted_full_truncated_log_sum_bound
    (s u v : ℕ → ℝ) (hs : Antitone s) (hu : Antitone u)
    (B t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : 0 < p)
    (hb : ∀ n, (∀ j < n, 0 < u j) →
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (C : ℝ) (hC : 0 < C) (m N : ℕ) (hmN : m ≤ N)
    (R : ℝ) (hR0 : 0 ≤ R)
    (hrel : ∀ j, s (m + j) ≤ C * u j + v m)
    (hv : v m ≤ Real.exp (-R))
    (hR : t * (√(N : ℝ) / √(p : ℝ)) ≤ R) :
    (∑ j ∈ Finset.range N,
      Real.log (max (s j) (Real.exp (-R)))) ≤
        (N : ℝ) *
            (Real.log (max (s 0) 1) + Real.log (C + 1) + max B 0) -
          t * ∑ j ∈ Finset.range N, (Nat.sqrt (j / p) : ℝ) +
            (m : ℝ) * (t / √(p : ℝ)) * √(N : ℝ) := by
  have hadd : m + (N - m) = N := by omega
  have hR' : t * (√((N - m : ℕ) : ℝ) / √(p : ℝ)) ≤ R := by
    calc
      t * (√((N - m : ℕ) : ℝ) / √(p : ℝ)) ≤
          t * (√(N : ℝ) / √(p : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le N m)))
            (Real.sqrt_nonneg _)) ht
      _ ≤ R := hR
  have htransfer :=
    shifted_truncated_log_sum_bound s u v hs hu B t ht p hp hb
      C hC m (N - m) R hrel hv hR'
  rw [hadd] at htransfer
  have hexp : Real.exp (-R) ≤ 1 := by
    calc
      Real.exp (-R) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hloghead :
      Real.log (max (s 0) (Real.exp (-R))) ≤
        Real.log (max (s 0) 1) :=
    Real.log_le_log
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
      (max_le_max le_rfl hexp)
  have hH : 0 ≤ Real.log (max (s 0) 1) :=
    Real.log_nonneg (le_max_right _ _)
  have hhead :
      (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) ≤
        (N : ℝ) * Real.log (max (s 0) 1) := by
    calc
      (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) ≤
          (m : ℝ) * Real.log (max (s 0) 1) :=
        mul_le_mul_of_nonneg_left hloghead (by positivity)
      _ ≤ (N : ℝ) * Real.log (max (s 0) 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) hH
  have hlogC : 0 ≤ Real.log (C + 1) := by
    apply Real.log_nonneg
    linarith
  have hlin :
      ((N - m : ℕ) : ℝ) * (Real.log (C + 1) + max B 0) ≤
        (N : ℝ) * (Real.log (C + 1) + max B 0) :=
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.sub_le N m))
      (add_nonneg hlogC (le_max_right _ _))
  have htail :=
    sqrt_model_sum_tail_le p (N - m) N hp (Nat.sub_le N m)
  have hdiff : N - (N - m) = m := by omega
  rw [hdiff] at htail
  have hpen := mul_le_mul_of_nonneg_left htail ht
  calc
    (∑ j ∈ Finset.range N,
        Real.log (max (s j) (Real.exp (-R)))) ≤
        (m : ℝ) * Real.log (max (s 0) (Real.exp (-R))) +
          ((N - m : ℕ) : ℝ) * (Real.log (C + 1) + max B 0) -
            t * ∑ j ∈ Finset.range (N - m), (Nat.sqrt (j / p) : ℝ) :=
      htransfer
    _ ≤ (N : ℝ) * Real.log (max (s 0) 1) +
        (N : ℝ) * (Real.log (C + 1) + max B 0) -
          t * ∑ j ∈ Finset.range (N - m), (Nat.sqrt (j / p) : ℝ) := by
      linarith only [hhead, hlin]
    _ ≤ (N : ℝ) * Real.log (max (s 0) 1) +
        (N : ℝ) * (Real.log (C + 1) + max B 0) -
          t * ∑ j ∈ Finset.range N, (Nat.sqrt (j / p) : ℝ) +
            t * ((m : ℝ) * (√(N : ℝ) / √(p : ℝ))) := by
      nlinarith only [hpen]
    _ = (N : ℝ) *
          (Real.log (max (s 0) 1) + Real.log (C + 1) + max B 0) -
        t * ∑ j ∈ Finset.range N, (Nat.sqrt (j / p) : ℝ) +
          (m : ℝ) * (t / √(p : ℝ)) * √(N : ℝ) := by
      ring

private theorem eventually_full_truncated_log_sum_bound
    (s u v : ℕ → ℝ) (hs : Antitone s) (hu : Antitone u)
    (B t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : 0 < p)
    (hb : ∀ n, (∀ j < n, 0 < u j) →
      (∑ j ∈ Finset.range n, Real.log (u j)) ≤
        (n : ℝ) * B -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (C : ℝ) (hC : 0 < C)
    (hrel : ∀ m n, s (m + n) ≤ C * u n + v m)
    (hv : IsNegligible v)
    (k : ℕ) (hk : 0 < k) (Λ : ℝ)
    (hΛ : t / √(p : ℝ) ≤ Λ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Finset.range N,
        Real.log (max (s j) (Real.exp (-(Λ * √(N : ℝ)))))) ≤
          (N : ℝ) *
              (Real.log (max (s 0) 1) + Real.log (C + 1) + max B 0) -
            t * ∑ j ∈ Finset.range N, (Nat.sqrt (j / p) : ℝ) +
              ((N : ℝ) / (k : ℝ)) * (t / √(p : ℝ)) * √(N : ℝ) := by
  have hΛ0 : 0 ≤ Λ :=
    (div_nonneg ht (Real.sqrt_nonneg _)).trans hΛ
  filter_upwards [negligible_div_bound v hv k hk Λ] with N hsmall
  have hR :
      t * (√(N : ℝ) / √(p : ℝ)) ≤ Λ * √(N : ℝ) := by
    calc
      t * (√(N : ℝ) / √(p : ℝ)) =
          (t / √(p : ℝ)) * √(N : ℝ) := by ring
      _ ≤ Λ * √(N : ℝ) :=
        mul_le_mul_of_nonneg_right hΛ (Real.sqrt_nonneg _)
  have hfinite :=
    shifted_full_truncated_log_sum_bound s u v hs hu B t ht p hp hb
      C hC (N / k) N (Nat.div_le_self N k)
      (Λ * √(N : ℝ)) (mul_nonneg hΛ0 (Real.sqrt_nonneg _))
      (hrel (N / k)) hsmall hR
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmulNat : (N / k) * k ≤ N := by
    have hid := Nat.mod_add_div N k
    have hle : k * (N / k) ≤ N := by omega
    simpa only [Nat.mul_comm] using hle
  have hquot :
      ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkR).2
    exact_mod_cast hmulNat
  have hloss :
      ((N / k : ℕ) : ℝ) * (t / √(p : ℝ)) * √(N : ℝ) ≤
        ((N : ℝ) / (k : ℝ)) * (t / √(p : ℝ)) * √(N : ℝ) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hquot
        (div_nonneg ht (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  exact hfinite.trans (add_le_add le_rfl hloss)

private theorem normalized_truncated_log_sum_bound
    (s : ℕ → ℝ) (D t : ℝ) (p : ℕ) (hp : 0 < p)
    (k : ℕ) (hk : 0 < k) (Λ : ℝ)
    (hb : ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n,
        Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) ≤
          (n : ℝ) * D -
            t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) +
              ((n : ℝ) / (k : ℝ)) * (t / √(p : ℝ)) * √(n : ℝ))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n,
        Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) /
          ((n : ℝ) * √(n : ℝ)) ≤
        -(2 / 3 : ℝ) * (t / √(p : ℝ)) +
          (t / √(p : ℝ)) / (k : ℝ) + η := by
  let L : ℝ :=
    -(2 / 3 : ℝ) * (t / √(p : ℝ)) +
      (t / √(p : ℝ)) / (k : ℝ)
  have hnlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinvroot :
      Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnlim)
  have hlinear :
      Tendsto (fun n : ℕ => D / √(n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinvroot.const_mul D
  have hlim0 :
      Tendsto
        (fun n : ℕ =>
          D / √(n : ℝ) -
            t * ((∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) /
              ((n : ℝ) * √(n : ℝ))) +
            (t / √(p : ℝ)) / (k : ℝ))
        atTop
        (𝓝 (0 - t * ((2 / 3 : ℝ) / √(p : ℝ)) +
          (t / √(p : ℝ)) / (k : ℝ))) :=
    (hlinear.sub ((sqrt_model_sum_tendsto p hp).const_mul t)).add
      tendsto_const_nhds
  have hL :
      0 - t * ((2 / 3 : ℝ) / √(p : ℝ)) +
          (t / √(p : ℝ)) / (k : ℝ) = L := by
    dsimp [L]
    ring
  rw [hL] at hlim0
  have hclose := hlim0.eventually
    (gt_mem_nhds (show L < L + η by linarith))
  have hpositive : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
    eventually_atTop.2 ⟨1, fun _ hn => hn⟩
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  filter_upwards [hb, hclose, hpositive] with n hbound hnear hn
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  calc
    (∑ j ∈ Finset.range n,
        Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) /
          ((n : ℝ) * √(n : ℝ)) ≤
        ((n : ℝ) * D -
          t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) +
            ((n : ℝ) / (k : ℝ)) * (t / √(p : ℝ)) * √(n : ℝ)) /
              ((n : ℝ) * √(n : ℝ)) :=
      div_le_div_of_nonneg_right hbound (mul_pos hnR hr).le
    _ = D / √(n : ℝ) -
        t * ((∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ)) /
          ((n : ℝ) * √(n : ℝ))) +
        (t / √(p : ℝ)) / (k : ℝ) := by
      field_simp [ne_of_gt hnR, ne_of_gt hr, ne_of_gt hkR] <;> ring
    _ ≤ L + η := hnear.le

private theorem sharp_normalized_truncated_upper
    (s : ℕ → ℝ) (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (upper : ∀ ε : ℝ, 0 < ε → ε < h →
      ∃ D : ℝ, ∀ k : ℕ, 0 < k →
        ∀ Λ : ℝ, (h - ε) / √(p : ℝ) ≤ Λ →
          ∀ᶠ n : ℕ in atTop,
            (∑ j ∈ Finset.range n,
              Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) ≤
                (n : ℝ) * D -
                  (h - ε) *
                    ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) +
                  ((n : ℝ) / (k : ℝ)) *
                    ((h - ε) / √(p : ℝ)) * √(n : ℝ)) :
    ∀ Λ : ℝ, h / √(p : ℝ) ≤ Λ →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ n : ℕ in atTop,
          (∑ j ∈ Finset.range n,
            Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) /
              ((n : ℝ) * √(n : ℝ)) ≤
            -(2 / 3 : ℝ) * (h / √(p : ℝ)) + η := by
  intro Λ hΛ η hη
  have hpR : 0 < √(p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hp)
  let ε : ℝ := min (h / 2) (η * √(p : ℝ) / 8)
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by linarith) (by positivity)
  have hεhalf : ε ≤ h / 2 := min_le_left _ _
  have hεh : ε < h := by
    linarith only [hεhalf, hh]
  have hεratio : ε / √(p : ℝ) ≤ η / 8 := by
    apply (div_le_iff₀ hpR).2
    have he : ε ≤ η * √(p : ℝ) / 8 := min_le_right _ _
    nlinarith only [he]
  obtain ⟨D, hD⟩ := upper ε hε hεh
  have hinvn :
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (show Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop)
  have hlosslim :
      Tendsto
        (fun k : ℕ => ((h - ε) / √(p : ℝ)) / (k : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      hinvn.const_mul ((h - ε) / √(p : ℝ))
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hlosslim.eventually
      (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith)))
  have hk : 0 < K + 1 := by omega
  have hsmall := hK (K + 1) (by omega)
  have hΛ' : (h - ε) / √(p : ℝ) ≤ Λ :=
    (div_le_div_of_nonneg_right
      (show h - ε ≤ h by linarith only [hε]) hpR.le).trans hΛ
  have hnormalized :=
    normalized_truncated_log_sum_bound s D (h - ε) p hp (K + 1) hk Λ
      (hD (K + 1) hk Λ hΛ') (η / 4) (by linarith)
  filter_upwards [hnormalized] with n hn
  calc
    (∑ j ∈ Finset.range n,
        Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) /
          ((n : ℝ) * √(n : ℝ)) ≤
        -(2 / 3 : ℝ) * ((h - ε) / √(p : ℝ)) +
          ((h - ε) / √(p : ℝ)) / ((K + 1 : ℕ) : ℝ) + η / 4 := hn
    _ ≤ -(2 / 3 : ℝ) * (h / √(p : ℝ)) + η := by
      have heq :
          (h - ε) / √(p : ℝ) =
            h / √(p : ℝ) - ε / √(p : ℝ) :=
        sub_div _ _ _
      linarith only [hεratio, hsmall, heq, hη]

/-- A coarse secant estimate, sufficient to control fractional shifts. -/
private theorem sqrt_volume_difference_le
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y * √y - x * √x ≤ 2 * (y - x) * √y := by
  let a : ℝ := √x
  let b : ℝ := √y
  have ha : a ^ 2 = x := Real.sq_sqrt hx
  have hb : b ^ 2 = y := Real.sq_sqrt (hx.trans hxy)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hid :
      3 * (y - x) * b - 2 * (y * b - x * a) =
        (b - a) ^ 2 * (b + 2 * a) := by
    calc
      _ = 3 * (b ^ 2 - a ^ 2) * b -
          2 * (b ^ 2 * b - a ^ 2 * a) := by rw [ha, hb]
      _ = _ := by ring
  have hfactor : 0 ≤ (b - a) ^ 2 * (b + 2 * a) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hnonneg : 0 ≤ (y - x) * b :=
    mul_nonneg (sub_nonneg.mpr hxy) hb0
  change y * b - x * a ≤ 2 * (y - x) * b
  nlinarith only [hid, hfactor, hnonneg]

/--
A sharp normalized truncated upper bound transfers to ordinary log-products
of any positive antitone sequence dominated by shifted copies of the target,
up to a negligible error.
-/
private theorem normalized_log_sum_upper_of_comparison
    (s u v : ℕ → ℝ) (hu : Antitone u) (hupos : ∀ n, 0 < u n)
    (C : ℝ) (hC : 0 < C)
    (hrel : ∀ m n, u (m + n) ≤ C * s n + v m)
    (hv : IsNegligible v)
    (a Λ : ℝ) (ha : 0 < a) (hΛ : 0 ≤ Λ)
    (upper : ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n,
          Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) /
            ((n : ℝ) * √(n : ℝ)) ≤ -a + η) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n, Real.log (u j)) /
            ((n : ℝ) * √(n : ℝ)) ≤ -a + η := by
  intro η hη
  let δ : ℝ := min (a / 2) (η / 4)
  let b : ℝ := a - δ
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by linarith)
  have hδa : δ ≤ a / 2 := min_le_left _ _
  have hδη : δ ≤ η / 4 := min_le_right _ _
  have hb0 : 0 ≤ b := by
    dsimp [b]
    linarith
  have hinvn :
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (show Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop)
  have hlosslim :
      Tendsto (fun k : ℕ => 2 * b / (k : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinvn.const_mul (2 * b)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hlosslim.eventually
      (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith)))
  let k : ℕ := K + 2
  have hk : 0 < k := by
    dsimp [k]
    omega
  have hk2 : 2 ≤ k := by
    dsimp [k]
    omega
  have hsmall : 2 * b / (k : ℝ) < η / 4 :=
    hK k (by dsimp [k]; omega)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (upper δ hδ)
  let D : ℝ := Real.log (max (u 0) 1) + Real.log (C + 1)
  have hinvroot :
      Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp
        (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
          tendsto_natCast_atTop_atTop))
  have hlinear :
      Tendsto (fun n : ℕ => D / √(n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinvroot.const_mul D
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * T + 1 ≤ N :=
    eventually_atTop.2 ⟨2 * T + 1, fun _ hN => hN⟩
  filter_upwards
    [negligible_div_bound v hv k hk Λ,
      hlinear.eventually
        (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith)),
      hlarge] with N hvN hlin hN
  let m : ℕ := N / k
  let l : ℕ := N - m
  have hmN : m ≤ N := Nat.div_le_self N k
  have hlN : l ≤ N := Nat.sub_le N m
  have hNl : m + l = N := Nat.add_sub_of_le hmN
  have hmul : k * m ≤ N := by
    have hid := Nat.mod_add_div N k
    dsimp [m]
    omega
  have hm2 : 2 * m ≤ N :=
    (Nat.mul_le_mul_right m hk2).trans hmul
  have hlT : T ≤ l := by
    dsimp [l]
    omega
  have hlpos : 0 < l := by
    dsimp [l]
    omega
  have hNpos : 0 < N := by omega
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hlpos
  have hrootN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNR
  have hrootl : 0 < √(l : ℝ) := Real.sqrt_pos.2 hlR
  have hrootle : √(l : ℝ) ≤ √(N : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hlN)
  have hvcut :
      v m ≤ Real.exp (-(Λ * √(l : ℝ))) := by
    calc
      v m ≤ Real.exp (-(Λ * √(N : ℝ))) := hvN
      _ ≤ Real.exp (-(Λ * √(l : ℝ))) :=
        Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left hrootle hΛ))
  have hV :
      (∑ j ∈ Finset.range l,
        Real.log (max (s j) (Real.exp (-(Λ * √(l : ℝ)))))) ≤
          -b * ((l : ℝ) * √(l : ℝ)) := by
    have hnear := hT l hlT
    have hmulnear :=
      (div_le_iff₀ (mul_pos hlR hrootl)).1 hnear
    dsimp [b]
    nlinarith only [hmulnear]
  have htransfer :=
    shifted_truncated_log_sum_le u s hu C
      (Real.exp (-(Λ * √(l : ℝ)))) hC (Real.exp_pos _) m l
      (fun j => (hrel m j).trans (add_le_add le_rfl hvcut))
  rw [hNl] at htransfer
  have hlogsum :
      (∑ j ∈ Finset.range N, Real.log (u j)) ≤
        ∑ j ∈ Finset.range N,
          Real.log (max (u j) (Real.exp (-(Λ * √(l : ℝ))))) := by
    apply Finset.sum_le_sum
    intro j hj
    exact Real.log_le_log (hupos j) (le_max_left _ _)
  have hexp : Real.exp (-(Λ * √(l : ℝ))) ≤ 1 := by
    calc
      Real.exp (-(Λ * √(l : ℝ))) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr
          (neg_nonpos.mpr (mul_nonneg hΛ (Real.sqrt_nonneg _)))
      _ = 1 := Real.exp_zero
  have hheadlog :
      Real.log (max (u 0) (Real.exp (-(Λ * √(l : ℝ))))) ≤
        Real.log (max (u 0) 1) :=
    Real.log_le_log
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
      (max_le_max le_rfl hexp)
  have hhead :
      (m : ℝ) *
          Real.log (max (u 0) (Real.exp (-(Λ * √(l : ℝ))))) ≤
        (N : ℝ) * Real.log (max (u 0) 1) := by
    calc
      (m : ℝ) *
          Real.log (max (u 0) (Real.exp (-(Λ * √(l : ℝ))))) ≤
          (m : ℝ) * Real.log (max (u 0) 1) :=
        mul_le_mul_of_nonneg_left hheadlog (by positivity)
      _ ≤ (N : ℝ) * Real.log (max (u 0) 1) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast hmN)
          (Real.log_nonneg (le_max_right _ _))
  have hlogC : 0 ≤ Real.log (C + 1) := by
    apply Real.log_nonneg
    linarith
  have htail :
      (l : ℝ) * Real.log (C + 1) ≤
        (N : ℝ) * Real.log (C + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlN) hlogC
  have hrough :
      (∑ j ∈ Finset.range N, Real.log (u j)) ≤
        (N : ℝ) * D - b * ((l : ℝ) * √(l : ℝ)) := by
    dsimp [D]
    linarith only [hlogsum, htransfer, hhead, htail, hV]
  have hlen : (N : ℝ) - (l : ℝ) = (m : ℝ) := by
    have hc : (m : ℝ) + (l : ℝ) = (N : ℝ) := by
      exact_mod_cast hNl
    linarith only [hc]
  have hvolume :=
    sqrt_volume_difference_le (l : ℝ) (N : ℝ)
      (by positivity) (by exact_mod_cast hlN)
  rw [hlen] at hvolume
  have hpen := mul_le_mul_of_nonneg_left hvolume hb0
  have hstep :
      (∑ j ∈ Finset.range N, Real.log (u j)) ≤
        (N : ℝ) * D - b * ((N : ℝ) * √(N : ℝ)) +
          2 * b * (m : ℝ) * √(N : ℝ) := by
    nlinarith only [hrough, hpen]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hquot : (m : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkR).2
    have hmk : m * k ≤ N := by
      simpa only [Nat.mul_comm] using hmul
    exact_mod_cast hmk
  have hloss :
      2 * b * (m : ℝ) * √(N : ℝ) ≤
        2 * b * ((N : ℝ) / (k : ℝ)) * √(N : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquot (by positivity))
      (Real.sqrt_nonneg _)
  have hbound :
      (∑ j ∈ Finset.range N, Real.log (u j)) ≤
        (N : ℝ) * D - b * ((N : ℝ) * √(N : ℝ)) +
          ((N : ℝ) * √(N : ℝ)) * (2 * b / (k : ℝ)) := by
    calc
      _ ≤ (N : ℝ) * D - b * ((N : ℝ) * √(N : ℝ)) +
          2 * b * ((N : ℝ) / (k : ℝ)) * √(N : ℝ) :=
        hstep.trans (add_le_add le_rfl hloss)
      _ = _ := by ring
  calc
    (∑ j ∈ Finset.range N, Real.log (u j)) /
        ((N : ℝ) * √(N : ℝ)) ≤
        ((N : ℝ) * D - b * ((N : ℝ) * √(N : ℝ)) +
          ((N : ℝ) * √(N : ℝ)) * (2 * b / (k : ℝ))) /
            ((N : ℝ) * √(N : ℝ)) :=
      div_le_div_of_nonneg_right hbound (mul_pos hNR hrootN).le
    _ = D / √(N : ℝ) - b + 2 * b / (k : ℝ) := by
      field_simp [ne_of_gt hNR, ne_of_gt hrootN, ne_of_gt hkR] <;> ring
    _ ≤ -a + η := by
      dsimp [b] at *
      linarith only [hlin, hsmall, hδη, hη]

/-- Sharp two-sided increment bounds for `x ↦ x √x`. -/
private theorem sqrt_volume_sharp
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (3 / 2 : ℝ) * (y - x) * √x ≤ y * √y - x * √x ∧
      y * √y - x * √x ≤ (3 / 2 : ℝ) * (y - x) * √y := by
  have hy : 0 ≤ y := hx.trans hxy
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ x = a * a :=
    ⟨√x, Real.sqrt_nonneg x, (Real.mul_self_sqrt hx).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ y = b * b :=
    ⟨√y, Real.sqrt_nonneg y, (Real.mul_self_sqrt hy).symm⟩
  rw [Real.sqrt_mul_self ha, Real.sqrt_mul_self hb]
  have h1 : 0 ≤ (b - a) ^ 2 * (2 * b + a) := by positivity
  have h2 : 0 ≤ (b - a) ^ 2 * (b + 2 * a) := by positivity
  constructor
  · nlinarith only [h1]
  · nlinarith only [h2]

private theorem monotone_block_bounds (b : ℕ → ℝ) (hb : Monotone b) (n w : ℕ) :
    (w : ℝ) * b n ≤
        (∑ j ∈ Finset.range (n + w), b j) - ∑ j ∈ Finset.range n, b j ∧
      (∑ j ∈ Finset.range (n + w), b j) - ∑ j ∈ Finset.range n, b j ≤
        (w : ℝ) * b (n + w) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  constructor
  · have h := Finset.card_nsmul_le_sum (Finset.range w) (fun x => b (n + x)) (b n)
      (fun x _ => hb (Nat.le_add_right n x))
    simpa only [Finset.card_range, nsmul_eq_mul] using h
  · have h := Finset.sum_le_card_nsmul (Finset.range w) (fun x => b (n + x)) (b (n + w))
      (fun x hx => hb (Nat.add_le_add_left (Finset.mem_range.1 hx).le n))
    simpa only [Finset.card_range, nsmul_eq_mul] using h

private theorem block_length (k n : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∃ w : ℕ, 0 < w ∧ n ≤ k * w ∧ w * k ≤ 2 * n := by
  refine ⟨n / k + 1, Nat.succ_pos _, ?_, ?_⟩
  · have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n hk
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have h := Nat.div_mul_le_self n k
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem term_upper_of_sum_bounds
    (b : ℕ → ℝ) (hb : Monotone b) (L U : ℝ) (hU : 0 ≤ U) (hLU : L ≤ U)
    (k : ℕ) (hk : 0 < k)
    (hsum : ∀ᶠ n : ℕ in atTop,
      L * ((n : ℝ) * √(n : ℝ)) ≤ ∑ j ∈ Finset.range n, b j ∧
        ∑ j ∈ Finset.range n, b j ≤ U * ((n : ℝ) * √(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      b n ≤ ((3 / 2 : ℝ) * U * (1 + 1 / (k : ℝ)) + (U - L) * (k : ℝ)) * √(n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k] with n hnN hnk
  obtain ⟨w, hw0, hw1, hw2⟩ := block_length k n hk hnk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw0
  have hw1R : (n : ℝ) ≤ (k : ℝ) * (w : ℝ) := by exact_mod_cast hw1
  have hw2R : (w : ℝ) * (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hw2
  have hblock := (monotone_block_bounds b hb n w).1
  have h1 := (hN n hnN).1
  have h2 := (hN (n + w) (by omega)).2
  have hvol := (sqrt_volume_sharp (n : ℝ) ((n + w : ℕ) : ℝ) (by positivity)
    (by exact_mod_cast Nat.le_add_right n w)).2
  have hdiff : ((n + w : ℕ) : ℝ) - (n : ℝ) = (w : ℝ) := by push_cast; ring
  rw [hdiff] at hvol
  have hroot : √((n + w : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * √(n : ℝ) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    have hw3 : (w : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := (le_div_iff₀ hkR).2 hw2R
    have he : (1 + 1 / (k : ℝ)) ^ 2 * (n : ℝ) =
        (n : ℝ) + 2 * (n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) ^ 2 := by
      field_simp
      ring
    have hp : 0 ≤ (n : ℝ) / (k : ℝ) ^ 2 := by positivity
    linarith only [hw3, he, hp]
  have e1 := mul_le_mul_of_nonneg_left hvol hU
  have e2 := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ U * ((3 / 2 : ℝ) * (w : ℝ)) by positivity)
  have e3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw1R (Real.sqrt_nonneg (n : ℝ))) (sub_nonneg.2 hLU)
  refine le_of_mul_le_mul_left ?_ hwR
  calc
    (w : ℝ) * b n ≤
        U * (((n + w : ℕ) : ℝ) * √((n + w : ℕ) : ℝ)) - L * ((n : ℝ) * √(n : ℝ)) := by
      linarith only [hblock, h1, h2]
    _ = U * (((n + w : ℕ) : ℝ) * √((n + w : ℕ) : ℝ) - (n : ℝ) * √(n : ℝ)) +
        (U - L) * ((n : ℝ) * √(n : ℝ)) := by ring
    _ ≤ U * ((3 / 2 : ℝ) * (w : ℝ)) * ((1 + 1 / (k : ℝ)) * √(n : ℝ)) +
        (U - L) * ((k : ℝ) * (w : ℝ) * √(n : ℝ)) := by
      linarith only [e1, e2, e3]
    _ = _ := by ring

private theorem term_lower_of_sum_bounds
    (b : ℕ → ℝ) (hb : Monotone b) (L U : ℝ) (hU : 0 ≤ U) (hLU : L ≤ U)
    (k : ℕ) (hk : 4 ≤ k)
    (hsum : ∀ᶠ n : ℕ in atTop,
      L * ((n : ℝ) * √(n : ℝ)) ≤ ∑ j ∈ Finset.range n, b j ∧
        ∑ j ∈ Finset.range n, b j ≤ U * ((n : ℝ) * √(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ((3 / 2 : ℝ) * U * (1 - 2 / (k : ℝ)) - (U - L) * (k : ℝ)) * √(n : ℝ) ≤ b n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop (2 * N), eventually_ge_atTop k] with n hnN hnk
  obtain ⟨w, hw0, hw1, hw2⟩ := block_length k n (by omega) hnk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkR4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw0
  have hw4 : w * 4 ≤ w * k := Nat.mul_le_mul_left w hk
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + w := ⟨n - w, by omega⟩
  have hw1R : (n : ℝ) ≤ (k : ℝ) * (w : ℝ) := by exact_mod_cast hw1
  have hw2R : (w : ℝ) * (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hw2
  have hblock := (monotone_block_bounds b hb r w).2
  rw [← hr] at hblock
  have h1 := (hN n (by omega)).1
  have h2 := (hN r (by omega)).2
  have hrR : (n : ℝ) = (r : ℝ) + (w : ℝ) := by exact_mod_cast hr
  have hvol := (sqrt_volume_sharp (r : ℝ) (n : ℝ) (by positivity)
    (by linarith only [hrR, hwR])).1
  have hdiff : (n : ℝ) - (r : ℝ) = (w : ℝ) := by linarith only [hrR]
  rw [hdiff] at hvol
  have hq0 : 0 ≤ 2 / (k : ℝ) := by positivity
  have hq1 : 2 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkR]
    linarith only [hkR4]
  have hroot : (1 - 2 / (k : ℝ)) * √(n : ℝ) ≤ √(r : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hw3 : (w : ℝ) ≤ 2 / (k : ℝ) * (n : ℝ) := by
      have h := (le_div_iff₀ hkR).2 hw2R
      calc
        (w : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := h
        _ = _ := by ring
    have hsq : (1 - 2 / (k : ℝ)) ^ 2 ≤ 1 - 2 / (k : ℝ) := by
      nlinarith only [hq0, hq1]
    have h := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n : ℝ) by positivity)
    linarith only [h, hw3, hrR]
  have e1 := mul_le_mul_of_nonneg_left hvol hU
  have e2 := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ U * ((3 / 2 : ℝ) * (w : ℝ)) by positivity)
  have e3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw1R (Real.sqrt_nonneg (n : ℝ))) (sub_nonneg.2 hLU)
  refine le_of_mul_le_mul_left ?_ hwR
  calc
    (w : ℝ) *
        (((3 / 2 : ℝ) * U * (1 - 2 / (k : ℝ)) - (U - L) * (k : ℝ)) * √(n : ℝ)) =
        U * ((3 / 2 : ℝ) * (w : ℝ)) * ((1 - 2 / (k : ℝ)) * √(n : ℝ)) -
          (U - L) * ((k : ℝ) * (w : ℝ) * √(n : ℝ)) := by ring
    _ ≤ U * ((n : ℝ) * √(n : ℝ) - (r : ℝ) * √(r : ℝ)) -
          (U - L) * ((n : ℝ) * √(n : ℝ)) := by
      linarith only [e1, e2, e3]
    _ = L * ((n : ℝ) * √(n : ℝ)) - U * ((r : ℝ) * √(r : ℝ)) := by ring
    _ ≤ (w : ℝ) * b n := by
      linarith only [hblock, h1, h2]

/-- From sums to single terms, for increasing sequences. -/
private theorem terms_of_sum_bounds (g κ : ℝ) (hg : 0 < g) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℕ → ℝ, Monotone b →
      (∀ᶠ n : ℕ in atTop,
        ((2 / 3 : ℝ) * g - η) * ((n : ℝ) * √(n : ℝ)) ≤ ∑ j ∈ Finset.range n, b j ∧
          ∑ j ∈ Finset.range n, b j ≤
            ((2 / 3 : ℝ) * g + η) * ((n : ℝ) * √(n : ℝ))) →
      ∀ᶠ n : ℕ in atTop,
        (g - κ) * √(n : ℝ) ≤ b n ∧ b n ≤ (g + κ) * √(n : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (4 * g / κ)
  let k : ℕ := k₀ + 4
  have hk4 : 4 ≤ k := Nat.le_add_left 4 k₀
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkg : 4 * g ≤ (k : ℝ) * κ := by
    have h1 := (div_le_iff₀ hκ).1 hk₀
    have h2 : (k : ℝ) = (k₀ : ℝ) + 4 := by simp only [k]; push_cast; ring
    rw [h2]
    linarith only [h1, hκ]
  have hgk : g * (1 / (k : ℝ)) ≤ κ / 4 := by
    rw [mul_one_div, div_le_iff₀ hkR]
    linarith only [hkg]
  have hq0 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hq1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkR]
    exact hkR1
  have hq4 : 1 / (k : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk4)
  let η : ℝ := κ / (2 * (3 + 2 * (k : ℝ)))
  have hη : 0 < η := by positivity
  have hηk : η * (3 + 2 * (k : ℝ)) = κ / 2 := by
    dsimp only [η]
    field_simp
  refine ⟨η, hη, ?_⟩
  intro b hb hsum
  have hU : 0 ≤ (2 / 3 : ℝ) * g + η := by positivity
  have hLU : (2 / 3 : ℝ) * g - η ≤ (2 / 3 : ℝ) * g + η := by linarith only [hη]
  have hup := term_upper_of_sum_bounds b hb _ _ hU hLU k (by omega) hsum
  have hlo := term_lower_of_sum_bounds b hb _ _ hU hLU k hk4 hsum
  filter_upwards [hup, hlo] with n h1 h2
  have hηq := mul_le_mul_of_nonneg_left hq1 hη.le
  have hηq4 := mul_le_mul_of_nonneg_left hq4 hη.le
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h2
    have h3 : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
    rw [h3]
    nlinarith only [hgk, hηk, hηq4, hη, hκ]
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    nlinarith only [hgk, hηk, hηq, hη, hκ]

private theorem eventually_const_le_sqrt (D η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, D ≤ η * √(n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (D / η)] with n hn
  have h := (div_le_iff₀ hη).1 hn
  linarith only [h]

/-- The comparison `u (m + n) ≤ C s n + v m` carries a lower bound of `u` over to `s`. -/
private theorem comparison_term_bound
    (s u v : ℕ → ℝ) (hspos : ∀ n, 0 < s n) (C : ℝ) (hC : 0 < C)
    (hrel : ∀ m n, u (m + n) ≤ C * s n + v m) (hv : IsNegligible v)
    (γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ)
    (hu : ∀ᶠ n : ℕ in atTop, Real.exp (-(γ * √(n : ℝ))) ≤ u n) :
    ∀ᶠ n : ℕ in atTop, -Real.log (s n) ≤ (γ + κ) * √(n : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2 * γ / κ)
  let k : ℕ := k₀ + 1
  have hk : 0 < k := Nat.succ_pos k₀
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hγk : γ * (1 / (k : ℝ)) ≤ κ / 2 := by
    have h1 := (div_le_iff₀ hκ).1 hk₀
    have h2 : (k : ℝ) = (k₀ : ℝ) + 1 := by simp only [k]; push_cast; ring
    rw [mul_one_div, div_le_iff₀ hkR, h2]
    linarith only [h1, hκ]
  let Θ : ℝ := γ * (1 + 1 / (k : ℝ))
  have hΘ : Θ ≤ γ + κ / 2 := by
    dsimp only [Θ]
    linarith only [hγk]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  filter_upwards [negligible_div_bound v hv k hk (Θ + 1), eventually_ge_atTop N,
    eventually_const_le_sqrt 1 1 one_pos,
    eventually_const_le_sqrt (Real.log (2 * C)) (κ / 2) (by positivity)]
    with n hvn hnN hn1 hnC
  have hun := hN (n / k + n) (le_trans hnN (Nat.le_add_left n (n / k)))
  have hroot : √((n / k + n : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * √(n : ℝ) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
    have he : (1 + 1 / (k : ℝ)) ^ 2 * (n : ℝ) =
        (n : ℝ) / (k : ℝ) + (n : ℝ) + ((n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) ^ 2) := by
      field_simp
      ring
    have hp : 0 ≤ (n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) ^ 2 := by positivity
    rw [he]
    push_cast
    linarith only [hdiv, hp]
  have hlow : Real.exp (-(Θ * √(n : ℝ))) ≤ u (n / k + n) := by
    refine le_trans (Real.exp_le_exp.2 ?_) hun
    have h := mul_le_mul_of_nonneg_left hroot hγ.le
    dsimp only [Θ]
    linarith only [h]
  have hhalf : Real.exp (-√(n : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := Real.add_one_le_exp √(n : ℝ)
    linarith only [h, hn1]
  have hvn2 : v (n / k) ≤ Real.exp (-(Θ * √(n : ℝ))) * (1 / 2) := by
    calc
      v (n / k) ≤ Real.exp (-((Θ + 1) * √(n : ℝ))) := hvn
      _ = Real.exp (-(Θ * √(n : ℝ))) * Real.exp (-√(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
  have hsn : Real.exp (-(Θ * √(n : ℝ))) ≤ 2 * C * s n := by
    have h := hrel (n / k) n
    linarith only [h, hlow, hvn2]
  have h2C : 0 < 2 * C := by positivity
  have hlog := (Real.le_log_iff_exp_le (mul_pos h2C (hspos n))).2 hsn
  rw [Real.log_mul h2C.ne' (hspos n).ne'] at hlog
  have hΘn := mul_le_mul_of_nonneg_right hΘ (Real.sqrt_nonneg (n : ℝ))
  linarith only [hlog, hΘn, hnC]

private theorem sum_upper_of_term_bound
    (a : ℕ → ℝ) (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (ha : ∀ᶠ n : ℕ in atTop, a n ≤ γ * √(n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range n, a j ≤
        ((2 / 3 : ℝ) * γ + η) * ((n : ℝ) * √(n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  let K : ℝ := ∑ j ∈ Finset.range N, |a j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => abs_nonneg (a j)
  have hall (j : ℕ) : a j ≤ γ * √(j : ℝ) + K := by
    by_cases hj : j < N
    · have h1 : |a j| ≤ K :=
        Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg (a i))
          (Finset.mem_range.2 hj)
      have h2 : 0 ≤ γ * √(j : ℝ) := mul_nonneg hγ (Real.sqrt_nonneg _)
      linarith only [h1, h2, le_abs_self (a j)]
    · linarith only [hN j (by omega), hK]
  filter_upwards [eventually_const_le_sqrt K η hη] with n hn
  have h1 : ∑ j ∈ Finset.range n, a j ≤
      γ * (∑ j ∈ Finset.range n, √(j : ℝ)) + (n : ℝ) * K := by
    calc
      ∑ j ∈ Finset.range n, a j ≤ ∑ j ∈ Finset.range n, (γ * √(j : ℝ) + K) :=
        Finset.sum_le_sum fun j _ => hall j
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (real_sqrt_sum_bounds n).2 hγ
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n : ℝ) by positivity)
  linarith only [h1, h2, h3]

private theorem sum_upper_of_product_lower
    (u : ℕ → ℝ) (B t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : 0 < p)
    (hb : ∀ n : ℕ,
      (n : ℝ) * B - t * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
        ∑ j ∈ Finset.range n, Real.log (u j))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range n, -Real.log (u j) ≤
        ((2 / 3 : ℝ) * (t / √(p : ℝ)) + η) * ((n : ℝ) * √(n : ℝ)) := by
  filter_upwards [eventually_const_le_sqrt (-B) η hη] with n hn
  rw [Finset.sum_neg_distrib]
  have h1 := mul_le_mul_of_nonneg_left (sqrt_model_sum_bounds p n hp).2 ht
  have h2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n : ℝ) by positivity)
  have h3 : t * ((2 / 3 : ℝ) * (n : ℝ) * √(n : ℝ) / √(p : ℝ)) =
      (2 / 3 : ℝ) * (t / √(p : ℝ)) * ((n : ℝ) * √(n : ℝ)) := by ring
  rw [h3] at h1
  linarith only [hb n, h1, h2]

private theorem sum_lower_of_normalized_upper
    (f : ℕ → ℝ) (a η : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, f n / ((n : ℝ) * √(n : ℝ)) ≤ -a + η) :
    ∀ᶠ n : ℕ in atTop, (a - η) * ((n : ℝ) * √(n : ℝ)) ≤ -f n := by
  filter_upwards [hf, eventually_gt_atTop 0] with n hn hn0
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h := (div_le_iff₀ (mul_pos hnR (Real.sqrt_pos.2 hnR))).1 hn
  linarith only [h]

private theorem tendsto_of_term_bounds (a : ℕ → ℝ) (g : ℝ)
    (ha : ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop,
      (g - κ) * √(n : ℝ) ≤ a n ∧ a n ≤ (g + κ) * √(n : ℝ)) :
    Tendsto (fun n : ℕ => a n / √((n : ℝ) + 1)) atTop (𝓝 g) := by
  have h1 : Tendsto (fun n : ℕ => a n / √(n : ℝ)) atTop (𝓝 g) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [ha (ε / 2) (by positivity), eventually_gt_atTop 0] with n hn hn0
    have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have hl := (le_div_iff₀ hr).2 hn.1
    have hu := (div_le_iff₀ hr).2 hn.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hl, hu, hε]
  have h2 : Tendsto (fun n : ℕ => √((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp
      (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [Real.sqrt_one] at h
    exact h
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hr : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn0)).ne'
  rw [Real.sqrt_div (by positivity)]
  field_simp

/--
The remaining analytic step, with a single fixed truncation and the sharp
normalized upper coefficient. No linear remainder or fractional-shift
parameter remains in its upper hypothesis.
-/
private theorem slope_limit_of_normalized_truncated_upper_and_lower
    (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ n, 0 ≤ s n)
    (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (hspos : ∀ n, 0 < s n)
    (upper : ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.range n,
          Real.log
            (max (s j)
              (Real.exp (-((h / √(p : ℝ) + 1) * √(n : ℝ)))))) /
            ((n : ℝ) * √(n : ℝ)) ≤
          -(2 / 3 : ℝ) * (h / √(p : ℝ)) + η)
    (lower : ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j)) :
    Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1))
      atTop (𝓝 (h / √(p : ℝ))) := by
  have hpR : 0 < √(p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hg : 0 < h / √(p : ℝ) := div_pos hh hpR
  have lower_with_upper (ε : ℝ) (hε : 0 < ε) :
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        (∀ η : ℝ, 0 < η →
          ∀ᶠ n : ℕ in atTop,
            (∑ j ∈ Finset.range n, Real.log (u j)) /
                ((n : ℝ) * √(n : ℝ)) ≤
              -(2 / 3 : ℝ) * (h / √(p : ℝ)) + η) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j) := by
    obtain ⟨u, v, B, C, hu, hupos, hv, hC, hrel, hprod⟩ :=
      lower ε hε
    refine ⟨u, v, B, C, hu, hupos, hv, hC, hrel, ?_, hprod⟩
    have htrans :=
      normalized_log_sum_upper_of_comparison s u v hu hupos C hC hrel hv
        ((2 / 3 : ℝ) * (h / √(p : ℝ)))
        (h / √(p : ℝ) + 1)
        (mul_pos (by norm_num) hg)
        (by linarith only [hg])
        (by
          intro η hη
          simpa only [neg_mul] using upper η hη)
    intro η hη
    simpa only [neg_mul] using htrans η hη
  have hsmono : Monotone fun n : ℕ => -Real.log (s n) := fun m n hmn =>
    neg_le_neg (Real.log_le_log (hspos n) (hs hmn))
  -- the single terms of `s` are not too small
  have hterm (κ : ℝ) (hκ : 0 < κ) :
      ∀ᶠ n : ℕ in atTop,
        -Real.log (s n) ≤ (h / √(p : ℝ) + κ) * √(n : ℝ) := by
    obtain ⟨η, hη, hη'⟩ := terms_of_sum_bounds (h / √(p : ℝ)) (κ / 2) hg (by positivity)
    have hε : 0 < η / 2 * √(p : ℝ) := by positivity
    obtain ⟨u, v, B, C, hu, hupos, hv, hC, hrel, hupper, hprod⟩ :=
      lower_with_upper (η / 2 * √(p : ℝ)) hε
    have humono : Monotone fun n : ℕ => -Real.log (u n) := fun m n hmn =>
      neg_le_neg (Real.log_le_log (hupos n) (hu hmn))
    have hsumup := sum_upper_of_product_lower u B (h + η / 2 * √(p : ℝ))
      (by positivity) p hp hprod (η / 2) (by positivity)
    have hsumlo := sum_lower_of_normalized_upper
      (fun n => ∑ j ∈ Finset.range n, Real.log (u j))
      ((2 / 3 : ℝ) * (h / √(p : ℝ))) η
      (by simpa only [neg_mul] using hupper η hη)
    have hratio : (h + η / 2 * √(p : ℝ)) / √(p : ℝ) = h / √(p : ℝ) + η / 2 := by
      field_simp
    have hu_terms := hη' (fun n => -Real.log (u n)) humono (by
      filter_upwards [hsumup, hsumlo] with n h1 h2
      constructor
      · rw [Finset.sum_neg_distrib]
        exact h2
      · rw [hratio] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        linarith only [hη])
    have hulow : ∀ᶠ n : ℕ in atTop,
        Real.exp (-((h / √(p : ℝ) + κ / 2) * √(n : ℝ))) ≤ u n := by
      filter_upwards [hu_terms] with n hn
      apply (Real.le_log_iff_exp_le (hupos n)).1
      linarith only [hn.2]
    have hfin := comparison_term_bound s u v hspos C hC hrel hv
      (h / √(p : ℝ) + κ / 2) (κ / 2) (by positivity) (by positivity) hulow
    filter_upwards [hfin] with n hn
    calc
      -Real.log (s n) ≤ (h / √(p : ℝ) + κ / 2 + κ / 2) * √(n : ℝ) := hn
      _ = _ := by ring
  apply tendsto_of_term_bounds (fun n => -Real.log (s n))
  intro κ hκ
  obtain ⟨η, hη, hη'⟩ := terms_of_sum_bounds (h / √(p : ℝ)) κ hg hκ
  apply hη' (fun n => -Real.log (s n)) hsmono
  have hsumup := sum_upper_of_term_bound (fun n => -Real.log (s n))
    (h / √(p : ℝ) + η / 2) (η / 2) (by positivity) (by positivity)
    (hterm (η / 2) (by positivity))
  have hsumlo := sum_lower_of_normalized_upper
    (fun n => ∑ j ∈ Finset.range n,
      Real.log (max (s j) (Real.exp (-((h / √(p : ℝ) + 1) * √(n : ℝ))))))
    ((2 / 3 : ℝ) * (h / √(p : ℝ))) η
    (by simpa only [neg_mul] using upper η hη)
  filter_upwards [hsumup, hsumlo] with n h1 h2
  constructor
  · rw [Finset.sum_neg_distrib]
    refine h2.trans (neg_le_neg (Finset.sum_le_sum fun j _ => ?_))
    exact Real.log_le_log (hspos j) (le_max_left _ _)
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith only [hη]

private theorem slope_limit_of_truncated_upper_and_lower
    (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ n, 0 ≤ s n)
    (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (hspos : ∀ n, 0 < s n)
    (upper : ∀ ε : ℝ, 0 < ε → ε < h →
      ∃ D : ℝ, ∀ k : ℕ, 0 < k →
        ∀ Λ : ℝ, (h - ε) / √(p : ℝ) ≤ Λ →
          ∀ᶠ n : ℕ in atTop,
            (∑ j ∈ Finset.range n,
              Real.log (max (s j) (Real.exp (-(Λ * √(n : ℝ)))))) ≤
                (n : ℝ) * D -
                  (h - ε) *
                    ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) +
                  ((n : ℝ) / (k : ℝ)) *
                    ((h - ε) / √(p : ℝ)) * √(n : ℝ))
    (lower : ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j)) :
    Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1))
      atTop (𝓝 (h / √(p : ℝ))) := by
  have hnormalized := sharp_normalized_truncated_upper s h hh p hp upper
  exact slope_limit_of_normalized_truncated_upper_and_lower
    s hs hs0 h hh p hp hspos
    (hnormalized (h / √(p : ℝ) + 1) (by linarith)) lower

private theorem slope_limit_of_log_product_bounds
    (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ n, 0 ≤ s n)
    (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (hspos : ∀ n, 0 < s n)
    (upper : ∀ ε : ℝ, 0 < ε → ε < h →
      ∃ (u v : ℕ → ℝ) (B : ℝ),
        Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧
        (∀ m n, s (m + n) ≤ u n + v m) ∧
        ∀ n, (∀ j < n, 0 < u j) →
          (∑ j ∈ Finset.range n, Real.log (u j)) ≤
            (n : ℝ) * B -
              (h - ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (lower : ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j)) :
    Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1))
      atTop (𝓝 (h / √(p : ℝ))) := by
  apply slope_limit_of_truncated_upper_and_lower s hs hs0 h hh p hp hspos ?_ lower
  intro ε hε hεh
  obtain ⟨u, v, B, hu, hu0, hv, hrel, hprod⟩ := upper ε hε hεh
  refine ⟨Real.log (max (s 0) 1) + Real.log ((1 : ℝ) + 1) + max B 0, ?_⟩
  intro k hk Λ hΛ
  exact eventually_full_truncated_log_sum_bound s u v hs hu B (h - ε)
    (by linarith) p hp hprod 1 zero_lt_one
    (fun m n => by simpa only [one_mul] using hrel m n)
    hv k hk Λ hΛ

private theorem slope_of_log_product_bounds
    (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ n, 0 ≤ s n)
    (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (upper : ∀ ε : ℝ, 0 < ε → ε < h →
      ∃ (u v : ℕ → ℝ) (B : ℝ),
        Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧
        (∀ m n, s (m + n) ≤ u n + v m) ∧
        ∀ n, (∀ j < n, 0 < u j) →
          (∑ j ∈ Finset.range n, Real.log (u j)) ≤
            (n : ℝ) * B -
              (h - ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ))
    (lower : ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℕ → ℝ) (B C : ℝ),
        Antitone u ∧ (∀ n, 0 < u n) ∧ IsNegligible v ∧ 0 < C ∧
        (∀ m n, u (m + n) ≤ C * s n + v m) ∧
        ∀ n : ℕ,
          (n : ℝ) * B -
              (h + ε) * ∑ j ∈ Finset.range n, (Nat.sqrt (j / p) : ℝ) ≤
            ∑ j ∈ Finset.range n, Real.log (u j)) :
    (∀ n, 0 < s n) ∧
      Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1))
        atTop (𝓝 (h / √(p : ℝ))) := by
  have hspos : ∀ n, 0 < s n :=
    positive_of_lower_log_product_bounds s hs0 h hh p lower
  exact ⟨hspos,
    slope_limit_of_log_product_bounds s hs hs0 h hh p hp hspos upper lower⟩

/-- `u` carries the products, `v` and `w` are negligible errors. -/
theorem slope_of_product_bounds (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ n, 0 ≤ s n) (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : 0 < p)
    (upper : ∀ ε : ℝ, 0 < ε → ε < h → ∃ (u v : ℕ → ℝ) (A : ℝ), Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧ 0 < A ∧
      (∀ m n, s (m + n) ≤ u n + v m) ∧
      ∀ n, ∏ j ∈ Finset.range n, u j ≤ A ^ n * ∏ j ∈ Finset.range n, Real.exp (-((h - ε) * (Nat.sqrt (j / p) : ℝ))))
    (lower : ∀ ε : ℝ, 0 < ε → ∃ (u v : ℕ → ℝ) (A C : ℝ), Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧ 0 < A ∧ 0 < C ∧
      (∀ m n, u (m + n) ≤ C * s n + v m) ∧
      ∀ n, A ^ n * ∏ j ∈ Finset.range n, Real.exp (-((h + ε) * (Nat.sqrt (j / p) : ℝ))) ≤ ∏ j ∈ Finset.range n, u j) :
    (∀ n, 0 < s n) ∧ Tendsto (fun n : ℕ => -Real.log (s n) / √((n : ℝ) + 1)) atTop (𝓝 (h / √(p : ℝ))) := by
  apply slope_of_log_product_bounds s hs hs0 h hh p hp
  · intro ε hε hεh
    obtain ⟨u, v, A, hu, hu0, hv, hA, hrel, hprod⟩ := upper ε hε hεh
    refine ⟨u, v, Real.log A, hu, hu0, hv, hrel, ?_⟩
    intro n hpos
    have hn := hprod n
    rw [prod_range_eq_exp_sum_log u n hpos,
      product_model_eq_exp A (h - ε) hA p n] at hn
    exact Real.exp_le_exp.mp hn
  · intro ε hε
    obtain ⟨u, v, A, C, hu, hu0, hv, hA, hC, hrel, hprod⟩ := lower ε hε
    have hpos : ∀ n, 0 < u n :=
      positive_of_lower_product_bound u hu0 A (h + ε) hA p hprod
    refine ⟨u, v, Real.log A, C, hu, hpos, hv, hC, hrel, ?_⟩
    intro n
    have hn := hprod n
    rw [prod_range_eq_exp_sum_log u n (fun j _ => hpos j),
      product_model_eq_exp A (h + ε) hA p n] at hn
    exact Real.exp_le_exp.mp hn

end MaxwellCapacity
