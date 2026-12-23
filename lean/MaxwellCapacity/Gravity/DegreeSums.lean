/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs
public import MaxwellCapacity.Gravity.ShellSums
public import MaxwellCapacity.Relays.CoreDefs

/-! Sums over the degrees (Theorem 6). -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MaxwellCapacity

/-! ## Finite sums -/

/-- Only finitely many terms are not zero. -/
private theorem degreeSum_eq_sum (h κ L : ℝ) (hh : 0 < h) (N : ℕ) (hN : L - κ * Real.log L ≤ h * N) (r : ℕ∞) :
    degreeSum h κ L r =
      ∑ j ∈ Finset.range (N ^ 2), if (j : ℕ∞) < r then max 0 (L - h * (Nat.sqrt j : ℝ) - κ * Real.log L) else 0 := by
  refine tsum_eq_sum fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  have h1 : N ≤ Nat.sqrt j := Nat.le_sqrt'.2 hj
  have h2 : h * (N : ℝ) ≤ h * (Nat.sqrt j : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh.le
  rw [max_eq_left (by linarith), ite_self]

private theorem degreeSum_natCast (h κ L : ℝ) (n : ℕ) :
    degreeSum h κ L n = ∑ j ∈ Finset.range n, max 0 (L - h * (Nat.sqrt j : ℝ) - κ * Real.log L) := by
  have h1 : degreeSum h κ L n =
      ∑ j ∈ Finset.range n, if (j : ℕ∞) < (n : ℕ∞) then max 0 (L - h * (Nat.sqrt j : ℝ) - κ * Real.log L) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    have h2 : ¬ ((j : ℕ∞) < (n : ℕ∞)) := by
      rw [Nat.cast_lt]
      simpa using hj
    simp only [h2, if_false]
  rw [h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : (j : ℕ∞) < (n : ℕ∞) := Nat.cast_lt.2 (Finset.mem_range.1 hj)
  simp only [h2, if_true]

private theorem exists_bound (h M : ℝ) (hh : 0 < h) : ∃ N : ℕ, M ≤ h * N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (M / h)
  exact ⟨N, by linarith [(div_le_iff₀ hh).1 hN]⟩

theorem degreeSum_mono (h κ L : ℝ) (hh : 0 < h) {r r' : ℕ∞} (hr : r ≤ r') : degreeSum h κ L r ≤ degreeSum h κ L r' := by
  obtain ⟨N, hN⟩ := exists_bound h (L - κ * Real.log L) hh
  rw [degreeSum_eq_sum h κ L hh N hN, degreeSum_eq_sum h κ L hh N hN]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : (j : ℕ∞) < r
  · have h2 : (j : ℕ∞) < r' := h1.trans_le hr
    simp only [h1, h2, if_true, le_refl]
  · simp only [h1, if_false]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

/-! ## The upper bound -/

/-- The sum of `1 / (l + 1)` over the numbers of the degrees below `N`. -/
private theorem sum_inv_degree_le (N : ℕ) : ∑ j ∈ Finset.range (N ^ 2), 1 / ((Nat.sqrt j : ℝ) + 1) ≤ 2 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h1 : (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
      rw [h1, Finset.sum_range_add]
      have h2 : ∀ k ∈ Finset.range (2 * N + 1), 1 / ((Nat.sqrt (N ^ 2 + k) : ℝ) + 1) = 1 / ((N : ℝ) + 1) := by
        intro k hk
        have hk' := Finset.mem_range.1 hk
        have h3 : Nat.sqrt (N ^ 2 + k) = N := by
          rw [sq]
          exact Nat.sqrt_add_eq N (by omega)
        rw [h3]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h4 : ((2 * N + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        push_cast
        linarith
      push_cast at h4 ⊢
      linarith

private theorem log_one_add_sq_le (K X : ℝ) (hK : 0 ≤ K) (hX : 0 < X) :
    Real.log (1 + K * X ^ 2) / 2 ≤ (Real.log (1 + K) + Real.log 2) / 2 + max 0 (Real.log X) := by
  have h1 : 1 + K * X ^ 2 ≤ (1 + K) * (2 * (max 1 X) ^ 2) := by
    have h2 : (1 : ℝ) ≤ max 1 X := le_max_left _ _
    have h3 : X ≤ max 1 X := le_max_right _ _
    have h4 : 1 ≤ (max 1 X) ^ 2 := one_le_pow₀ h2
    have h5 : X ^ 2 ≤ (max 1 X) ^ 2 := pow_le_pow_left₀ hX.le h3 2
    nlinarith [mul_le_mul_of_nonneg_left h5 hK]
  have hmax : 0 < max 1 X := lt_max_of_lt_left one_pos
  have h6 : Real.log (max 1 X) = max 0 (Real.log X) := by
    rcases le_total 1 X with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
    · rw [max_eq_left h, max_eq_left (Real.log_nonpos hX.le h), Real.log_one]
  have h7 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero (by positivity), Real.log_pow, h6] at h7
  push_cast at h7
  linarith

private theorem max_zero_add_le (u v : ℝ) (hv : 0 ≤ v) : max 0 (u + v) ≤ max 0 u + v :=
  max_le (add_nonneg (le_max_left _ _) hv) (add_le_add (le_max_right _ _) le_rfl)

/-- One term of small degree. -/
private theorem small_degree_term (h K L : ℝ) (hh : 0 < h) (hK : 0 ≤ K) (hL : 1 ≤ L) (p : ℕ) (hp : p ≤ 1) (J : ℕ) (hJ : 2 * L / h ≤ J) (l : ℕ) :
    Real.log (1 + K * (Real.exp (L - h * l) * J ^ p / (J * ((l : ℝ) + 1) ^ (2 * p))) ^ 2) / 2 ≤
      max 0 (L - h * l - (p + 1) * Real.log L) + ((Real.log (1 + K) + Real.log 2) / 2 + |Real.log (2 / h)| + 2 * L * (1 / ((l : ℝ) + 1))) := by
  have hL0 : 0 < L := by linarith
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hX : 0 < Real.exp (L - h * l) * (J : ℝ) ^ p / (J * ((l : ℝ) + 1) ^ (2 * p)) := by positivity
  have h1 := log_one_add_sq_le K _ hK hX
  have h2 : Real.log (Real.exp (L - h * l) * (J : ℝ) ^ p / (J * ((l : ℝ) + 1) ^ (2 * p))) ≤
      (L - h * l - (p + 1) * Real.log L) + (|Real.log (2 / h)| + 2 * L * (1 / ((l : ℝ) + 1))) := by
    have h3 : 0 ≤ 2 * L * (1 / ((l : ℝ) + 1)) := by positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with rfl | rfl
    · have h4 : Real.log (2 * L / h) ≤ Real.log J := Real.log_le_log (by positivity) hJ
      have h5 : Real.log (2 * L / h) = Real.log (2 / h) + Real.log L := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        ring
      have h6 : Real.log (Real.exp (L - h * l) * (J : ℝ) ^ 0 / (J * ((l : ℝ) + 1) ^ (2 * 0))) = L - h * l - Real.log J := by
        rw [pow_zero, mul_one, mul_zero, pow_zero, mul_one, Real.log_div (Real.exp_pos _).ne' hJ0.ne', Real.log_exp]
      rw [h6]
      push_cast
      linarith [neg_abs_le (Real.log (2 / h))]
    · have h4 : Real.log (L / ((l : ℝ) + 1)) ≤ L * (1 / ((l : ℝ) + 1)) := by
        have h5 := Real.log_le_sub_one_of_pos (show 0 < L / ((l : ℝ) + 1) by positivity)
        rw [mul_one_div]
        linarith
      rw [Real.log_div hL0.ne' hl.ne'] at h4
      have h6 : Real.log (Real.exp (L - h * l) * (J : ℝ) ^ 1 / (J * ((l : ℝ) + 1) ^ (2 * 1))) = L - h * l - 2 * Real.log ((l : ℝ) + 1) := by
        have h7 : Real.exp (L - h * l) * (J : ℝ) ^ 1 / (J * ((l : ℝ) + 1) ^ (2 * 1)) = Real.exp (L - h * l) / ((l : ℝ) + 1) ^ 2 := by
          field_simp
        rw [h7, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
        push_cast
        ring
      rw [h6]
      push_cast
      linarith [abs_nonneg (Real.log (2 / h))]
  have h3 : 0 ≤ |Real.log (2 / h)| + 2 * L * (1 / ((l : ℝ) + 1)) := by positivity
  have h4 := (max_le_max (le_refl (0 : ℝ)) h2).trans (max_zero_add_le _ _ h3)
  linarith

/-- One term of large degree. -/
private theorem large_degree_term (h K L : ℝ) (hh : 0 < h) (hK : 0 ≤ K) (hL : 1 ≤ L) (p : ℕ) (hp : p ≤ 1) (J : ℕ) (hJ1 : 1 ≤ J) (j : ℕ)
    (hl : 2 * L ≤ h * Nat.sqrt j) :
    Real.log (1 + K * (Real.exp (L - h * Nat.sqrt j) * J ^ p / (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p))) ^ 2) / 2 ≤
      K * (Real.exp h * 24 / h ^ 4) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨l, hl'⟩ : ∃ l, l = Nat.sqrt j := ⟨_, rfl⟩
  rw [← hl'] at hl ⊢
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hl0 : (1 : ℝ) ≤ (l : ℝ) + 1 := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (L - h * l) * (J : ℝ) ^ p / (J * ((l : ℝ) + 1) ^ (2 * p)) := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hX1 : X ≤ Real.exp (L - h * l) := by
    rw [hX, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : (J : ℝ) ^ p ≤ J := by
      have := pow_le_pow_right₀ hJ0 hp
      rwa [pow_one] at this
    exact h1.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl0))
  have hX2 : X ^ 2 ≤ Real.exp (-(h * l)) := by
    refine (pow_le_pow_left₀ hX0 hX1 2).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have h1 : Real.log (1 + K * X ^ 2) ≤ K * X ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + K * X ^ 2 by positivity)
    linarith
  have h2 : Real.exp (-(h * l)) ≤ Real.exp h * 24 / h ^ 4 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have h3 := Real.pow_div_factorial_le_exp (h * ((l : ℝ) + 1)) (by positivity) 4
    have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4] at h3
    have h5 : ((j + 1 : ℕ) : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by
      have h6 : j + 1 ≤ (l + 1) ^ 2 := by
        rw [hl']
        exact Nat.succ_le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt j)
      exact_mod_cast h6
    have h7 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((l : ℝ) + 1) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h5 2
      rwa [← pow_mul] at this
    have h8 : Real.exp (-(h * l)) = Real.exp h / Real.exp (h * ((l : ℝ) + 1)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [h8, div_le_iff₀ (Real.exp_pos _)]
    have h9 : h ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 / 24 ≤ Real.exp (h * ((l : ℝ) + 1)) := by
      refine le_trans ?_ h3
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by positivity)) (by norm_num)
    have h10 : Real.exp h = Real.exp h * 24 / h ^ 4 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) * (h ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 / 24) := by
      field_simp
    calc Real.exp h = _ := h10
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h11 : 0 ≤ K * X ^ 2 := by positivity
  calc Real.log (1 + K * X ^ 2) / 2 ≤ K * X ^ 2 := by linarith
    _ ≤ K * (Real.exp h * 24 / h ^ 4 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (hX2.trans h2) hK
    _ = _ := by ring

/-- The determinant term of the upper bound. -/
theorem exists_upper_sum_bound (h K : ℝ) (hh : 0 < h) (hK : 0 ≤ K) (p : ℕ) (hp : p ≤ 1) :
    ∃ E L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (J : ℕ), 2 * L / h ≤ J → (J : ℝ) ≤ 2 * L / h + 1 → ∀ n : ℕ,
      (∑ j ∈ Finset.range n, Real.log (1 + K * (Real.exp (L - h * Nat.sqrt j) * J ^ p /
        (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p))) ^ 2)) / 2 ≤ degreeSum h (p + 1) L n + E * L ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (Real.log (1 + K) + Real.log 2) / 2 + |Real.log (2 / h)| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    have h1 := Real.log_nonneg (show 1 ≤ 1 + K by linarith)
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  obtain ⟨c', hc'⟩ : ∃ c', c' = K * (Real.exp h * 24 / h ^ 4) := ⟨_, rfl⟩
  have hc'0 : 0 ≤ c' := by
    rw [hc']
    positivity
  have hsum : Summable fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' j : ℕ, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact tsum_nonneg fun j => by positivity
  refine ⟨c * (2 / h + 1) ^ 2 + 4 * (2 / h + 1) + c' * S, 1, le_rfl, fun L hL J hJ _ n => ?_⟩
  have hL0 : 0 < L := by linarith
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ0
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈2 * L / h⌉₊ := ⟨_, rfl⟩
  have hN1 : 2 * L ≤ h * N := by
    have := (div_le_iff₀ hh).1 (Nat.le_ceil (2 * L / h))
    rw [← hN] at this
    linarith
  have hN2 : (N : ℝ) ≤ (2 / h + 1) * L := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * L / h by positivity)).le
    rw [← hN] at h1
    have h2 : (2 / h + 1) * L = 2 * L / h + L := by ring
    linarith
  have hterm : ∀ j, Real.log (1 + K * (Real.exp (L - h * Nat.sqrt j) * J ^ p / (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p))) ^ 2) / 2 ≤
      max 0 (L - h * Nat.sqrt j - (p + 1) * Real.log L) +
        ((if j < N ^ 2 then c + 2 * L * (1 / ((Nat.sqrt j : ℝ) + 1)) else 0) + c' * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    intro j
    have h3 : 0 ≤ c' * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
    by_cases hj : j < N ^ 2
    · simp only [hj, if_true]
      have h1 := small_degree_term h K L hh hK hL p hp J hJ (Nat.sqrt j)
      rw [← hc] at h1
      linarith
    · simp only [hj, if_false]
      have h1 : N ≤ Nat.sqrt j := Nat.le_sqrt'.2 (not_lt.1 hj)
      have h2 : h * (N : ℝ) ≤ h * (Nat.sqrt j : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh.le
      have h4 := large_degree_term h K L hh hK hL p hp J hJ1 j (hN1.trans h2)
      rw [← hc'] at h4
      linarith [le_max_left 0 (L - h * Nat.sqrt j - (p + 1) * Real.log L)]
  rw [Finset.sum_div, degreeSum_natCast]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ S := by
    rw [hS]
    exact hsum.sum_le_tsum _ fun j _ => by positivity
  have h2 : ∑ j ∈ Finset.range n, (if j < N ^ 2 then c + 2 * L * (1 / ((Nat.sqrt j : ℝ) + 1)) else 0) ≤
      c * (N : ℝ) ^ 2 + 2 * L * (2 * N) := by
    rw [← Finset.sum_filter]
    have h3 : (Finset.range n).filter (fun j => j < N ^ 2) ⊆ Finset.range (N ^ 2) := fun j hj =>
      Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun j _ _ => by positivity).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (sum_inv_degree_le N) (show 0 ≤ 2 * L by positivity)
    push_cast
    linarith
  have hNsq : (N : ℝ) ^ 2 ≤ (2 / h + 1) ^ 2 * L ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN2 2
    rwa [mul_pow] at this
  have h3 : c * (N : ℝ) ^ 2 ≤ c * ((2 / h + 1) ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_left hNsq hc0
  have h4 : 2 * L * (2 * N) ≤ 2 * L * (2 * ((2 / h + 1) * L)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have h5 : c' * ∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ c' * S * L ^ 2 :=
    (mul_le_mul_of_nonneg_left h1 hc'0).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have h6 : (c * (2 / h + 1) ^ 2 + 4 * (2 / h + 1) + c' * S) * L ^ 2 =
      c * ((2 / h + 1) ^ 2 * L ^ 2) + 2 * L * (2 * ((2 / h + 1) * L)) + c' * S * L ^ 2 := by ring
  linarith

/-! ## The lower bound -/

/-- A finite number of readings that is good enough. -/
private theorem exists_number_of_readings (h κ L : ℝ) (hh : 0 < h) (r : ℕ∞) : ∃ n : ℕ, (n : ℕ∞) ≤ r ∧ n ≤ ⌈(L - κ * Real.log L) / h⌉₊ ^ 2 ∧
    degreeSum h κ L r ≤ ∑ i ∈ Finset.range n, (L - h * (Nat.sqrt i : ℝ) - κ * Real.log L) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈(L - κ * Real.log L) / h⌉₊ := ⟨_, rfl⟩
  rw [← hN]
  have hN1 : L - κ * Real.log L ≤ h * N := by
    have := (div_le_iff₀ hh).1 (Nat.le_ceil ((L - κ * Real.log L) / h))
    rw [← hN] at this
    linarith
  have hpos : ∀ i < N ^ 2, max 0 (L - h * (Nat.sqrt i : ℝ) - κ * Real.log L) = L - h * (Nat.sqrt i : ℝ) - κ * Real.log L := by
    intro i hi
    have h1 : Nat.sqrt i < N := Nat.sqrt_lt'.2 hi
    rw [hN, Nat.lt_ceil, lt_div_iff₀ hh] at h1
    exact max_eq_right (by linarith)
  by_cases hr : ((N ^ 2 : ℕ) : ℕ∞) ≤ r
  · refine ⟨N ^ 2, hr, le_rfl, ?_⟩
    rw [degreeSum_eq_sum h κ L hh N hN1]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := Finset.mem_range.1 hi
    have h2 : (i : ℕ∞) < r := (Nat.cast_lt.2 h1).trans_le hr
    simp only [h2, if_true]
    exact (hpos i h1).le
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hr))
    have h1 : m < N ^ 2 := Nat.cast_lt.1 (not_le.1 hr)
    refine ⟨m, le_rfl, h1.le, ?_⟩
    rw [degreeSum_natCast]
    exact Finset.sum_le_sum fun i hi => (hpos i ((Finset.mem_range.1 hi).trans h1)).le

private theorem sqrt_add_five_le (i : ℕ) : Nat.sqrt (i + 5) ≤ Nat.sqrt i + 2 := by
  refine Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 ?_)
  have := Nat.lt_succ_sqrt i
  simp only [Nat.succ_eq_add_one] at this ⊢
  nlinarith

/-- The volume term of the lower bound, with a number `n ≤ r` of readings that is good enough. -/
theorem exists_lower_sum_bound (h K : ℝ) (hh : 0 < h) (hK : 0 ≤ K) (p : ℕ) (hp : p ≤ 1) :
    ∃ E L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (J : ℕ), 2 * L / h ≤ J → (J : ℝ) ≤ 2 * L / h + 1 → ∀ r : ℕ∞,
      ∃ n : ℕ, (n : ℕ∞) ≤ r ∧ n + 5 ≤ J ^ 2 ∧ degreeSum h (p + 1) L r - E * L ^ 2 ≤
        ∑ i ∈ Finset.range n, (L - h * Nat.sqrt (i + 5) - Real.log J - p * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1) - K) - K * J ^ 2 := by
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hl1 : 0 ≤ Real.log (2 / h + 1) := Real.log_nonneg (by linarith [show 0 < 2 / h by positivity])
  have hl2 : 0 ≤ Real.log (1 / h + 3) := Real.log_nonneg (by linarith [show 0 < 1 / h by positivity])
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * h + Real.log (2 / h + 1) + Real.log (1 / h + 3) + K := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  refine ⟨c * (1 / h + 1) ^ 2 + K * (2 / h + 1) ^ 2, max 1 (3 * h), le_max_left _ _, fun L hLL J hJ hJ' r => ?_⟩
  have hL : 1 ≤ L := (le_max_left _ _).trans hLL
  have hL3 : 3 ≤ L / h := by
    rw [le_div_iff₀ hh]
    exact (le_max_right _ _).trans hLL
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_number_of_readings h (p + 1) L hh r
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈(L - (p + 1) * Real.log L) / h⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hn2
  have hN1 : (N : ℝ) ≤ L / h + 1 := by
    have h1 : N ≤ ⌈L / h⌉₊ := by
      rw [hN]
      refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hh.le)
      have : 0 ≤ ((p : ℝ) + 1) * Real.log L := by positivity
      linarith
    have h2 : (N : ℝ) ≤ (⌈L / h⌉₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.ceil_lt_add_one (by positivity)).le
  have hn4 : (n : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hn2
  have hN2 : (N : ℝ) ^ 2 ≤ (L / h + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN1 2
  have hJ2 : (2 * (L / h)) ^ 2 ≤ (J : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rwa [← mul_div_assoc]
  have hJL : (J : ℝ) ≤ (2 / h + 1) * L := by
    have h2 : (2 / h + 1) * L = 2 * L / h + L := by ring
    linarith
  refine ⟨n, hn1, ?_, ?_⟩
  · have h1 : (n : ℝ) + 5 ≤ (J : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h1
  have hlogJ : Real.log J ≤ Real.log (2 / h + 1) + Real.log L := by
    rw [← Real.log_mul (by positivity) hL0.ne']
    exact Real.log_le_log hJ0 hJL
  have hterm : ∀ i ∈ Finset.range n, (L - h * (Nat.sqrt i : ℝ) - (p + 1) * Real.log L) - c ≤
      L - h * Nat.sqrt (i + 5) - Real.log J - p * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1) - K := by
    intro i hi
    have h1 : (Nat.sqrt (i + 5) : ℝ) ≤ Nat.sqrt i + 2 := by exact_mod_cast sqrt_add_five_le i
    have h2 : (Nat.sqrt i : ℝ) + 1 ≤ N := by
      have h3 : Nat.sqrt i < N := Nat.sqrt_lt'.2 ((Finset.mem_range.1 hi).trans_le hn2)
      exact_mod_cast h3
    have h4 : Real.log ((Nat.sqrt (i + 5) : ℝ) + 1) ≤ Real.log (1 / h + 3) + Real.log L := by
      rw [← Real.log_mul (by positivity) hL0.ne']
      refine Real.log_le_log (by positivity) ?_
      have h5 : (1 / h + 3) * L = L / h + 3 * L := by ring
      rw [h5]
      linarith
    have h6 : (p : ℝ) * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1) ≤ Real.log (1 / h + 3) + p * Real.log L := by
      refine (mul_le_mul_of_nonneg_left h4 hp0).trans ?_
      nlinarith
    have h7 : h * (Nat.sqrt (i + 5) : ℝ) ≤ h * (Nat.sqrt i + 2) := mul_le_mul_of_nonneg_left h1 hh.le
    rw [hc]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h1 : (n : ℝ) * c ≤ c * (1 / h + 1) ^ 2 * L ^ 2 := by
    have h2 : (n : ℝ) ≤ (1 / h + 1) ^ 2 * L ^ 2 := by
      refine hn4.trans (hN2.trans ?_)
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h5 : (1 / h + 1) * L = L / h + L := by ring
      linarith
    nlinarith
  have h2 : K * (J : ℝ) ^ 2 ≤ K * (2 / h + 1) ^ 2 * L ^ 2 := by
    have h3 := pow_le_pow_left₀ hJ0.le hJL 2
    rw [mul_pow] at h3
    nlinarith
  linarith

/-! ## The other two conclusions -/

private theorem degreeSum_top (h κ L : ℝ) : degreeSum h κ L ⊤ = RelayCore.gravCapSumInf L h κ := by
  unfold degreeSum RelayCore.gravCapSumInf RelayCore.gravTerm RelayCore.harmDeg
  simp only [ENat.coe_lt_top, if_true]

private theorem degreeSum_nat (h κ L : ℝ) (n : ℕ) : degreeSum h κ L n = RelayCore.gravCapSumR n L h κ := by
  rw [degreeSum_natCast]
  rfl

private theorem tendsto_log_div : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (zero_lt_one' ℝ)).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h1

/-- The number of readings may be replaced by a finite number. -/
private theorem exists_finite_number (h κ : ℝ) (hh : 0 < h) (r : ℝ → ℕ∞) : ∃ r' : ℝ → ℕ, ∀ᶠ L : ℝ in atTop,
    degreeSum h κ L (r L) = RelayCore.gravCapSumR (r' L) L h κ ∧
    (min 1 ((r L : ℝ≥0∞) * ENNReal.ofReal (h ^ 2 / L ^ 2))).toReal = min 1 ((r' L : ℝ) * h ^ 2 / L ^ 2) := by
  classical
  let m : ℝ → ℕ := fun L => ⌈2 * L / h⌉₊ ^ 2
  have hfin : ∀ L, min (r L) (m L) ≠ ⊤ := fun L => ne_top_of_le_ne_top (ENat.coe_ne_top (m L)) (min_le_right _ _)
  have hex : ∀ L, ∃ n : ℕ, (n : ℕ∞) = min (r L) (m L) := fun L => ENat.ne_top_iff_exists.1 (hfin L)
  choose r' hr' using hex
  refine ⟨r', ?_⟩
  have hk : Tendsto (fun L : ℝ => |κ| * (Real.log L / L)) atTop (𝓝 0) := by
    have := tendsto_log_div.const_mul |κ|
    rwa [mul_zero] at this
  filter_upwards [hk.eventually_le_const one_pos, eventually_ge_atTop 1] with L hL1 hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hm1 : 2 * L ≤ h * (⌈2 * L / h⌉₊ : ℕ) := by
    have := (div_le_iff₀ hh).1 (Nat.le_ceil (2 * L / h))
    linarith
  have hM : L - κ * Real.log L ≤ h * (⌈2 * L / h⌉₊ : ℕ) := by
    refine le_trans ?_ hm1
    rw [← mul_div_assoc, div_le_one hL0] at hL1
    have := mul_le_mul_of_nonneg_right (neg_abs_le κ) hlog
    linarith
  constructor
  · rw [← degreeSum_nat, degreeSum_eq_sum h κ L hh _ hM, degreeSum_eq_sum h κ L hh _ hM, hr' L]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : (j : ℕ∞) < (m L : ℕ∞) := Nat.cast_lt.2 (Finset.mem_range.1 hj)
    have h2 : (j : ℕ∞) < min (r L) (m L) ↔ (j : ℕ∞) < r L := by
      rw [lt_min_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h1⟩⟩
    simp only [h2]
  · have hq : 0 < h ^ 2 / L ^ 2 := by positivity
    by_cases h1 : (m L : ℕ∞) ≤ r L
    · have h2 : r' L = m L := by
        have := hr' L
        rw [min_eq_right h1] at this
        exact_mod_cast this
      have h3 : 1 ≤ (m L : ℝ) * (h ^ 2 / L ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        have h4 := pow_le_pow_left₀ (by positivity) hm1 2
        have h5 : (m L : ℝ) = (⌈2 * L / h⌉₊ : ℝ) ^ 2 := by simp [m]
        rw [h5]
        nlinarith
      have h4 : (1 : ℝ≥0∞) ≤ (r L : ℝ≥0∞) * ENNReal.ofReal (h ^ 2 / L ^ 2) := by
        have h5 : ((m L : ℕ∞) : ℝ≥0∞) ≤ (r L : ℝ≥0∞) := ENat.toENNReal_le.2 h1
        refine le_trans ?_ (mul_le_mul_left h5 _)
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h3
      rw [min_eq_left h4, h2, mul_div_assoc, min_eq_left h3, ENNReal.toReal_one]
    · have h2 : (r' L : ℕ∞) = r L := by
        rw [hr' L]
        exact min_eq_left (not_le.1 h1).le
      rw [← h2, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (by positivity), mul_div_assoc]

private theorem tendsto_ratio (h κ : ℝ) (hh : 0 < h) (r : ℝ → ℕ∞) (t : ℝ)
    (ht : Tendsto (fun L : ℝ => (min 1 ((r L : ℝ≥0∞) * ENNReal.ofReal (h ^ 2 / L ^ 2))).toReal) atTop (𝓝 t)) :
    Tendsto (fun L : ℝ => degreeSum h κ L (r L) / degreeSum h κ L ⊤) atTop (𝓝 (3 * t - 2 * t ^ (3 / 2 : ℝ))) := by
  obtain ⟨r', hr'⟩ := exists_finite_number h κ hh r
  have h1 : Tendsto (fun L : ℝ => min (1 : ℝ) ((r' L : ℝ) * h ^ 2 / L ^ 2)) atTop (𝓝 t) := by
    refine ht.congr' ?_
    filter_upwards [hr'] with L hL using hL.2
  have h2 : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ge_of_tendsto' h1 fun L => le_min zero_le_one (by positivity), le_of_tendsto' h1 fun L => min_le_left _ _⟩
  have h3 := RelayCore.gravCapSumR_capture_fraction.1 h κ t r' hh h2 h1
  refine h3.congr' ?_
  filter_upwards [hr'] with L hL
  rw [hL.1, degreeSum_top]

private theorem tendsto_of_dist_le (u v : ℝ → ℝ) (E : ℝ) (x : ℝ) (h : ∀ᶠ L : ℝ in atTop, |u L - v L| ≤ E * L ^ 2)
    (hv : Tendsto (fun L => v L / L ^ 3) atTop (𝓝 x)) : Tendsto (fun L => u L / L ^ 3) atTop (𝓝 x) := by
  have h1 : Tendsto (fun L : ℝ => E * L⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul E
    rwa [mul_zero] at this
  have h2 : Tendsto (fun L => u L / L ^ 3 - v L / L ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [h, eventually_gt_atTop 0] with L hL hL0
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    refine hL.trans (le_of_eq ?_)
    field_simp
  have h3 := h2.add hv
  simpa using h3

/-- The other two conclusions of Theorem 6 follow from the formula. -/
theorem hasGravityLaw_of_formula (C : ℝ → ℕ∞ → ℝ≥0∞) (h κ : ℝ) (hh : 0 < h)
    (H : ∃ E L₀ : ℝ, ∀ σ : ℝ, 0 < σ → L₀ ≤ Real.log (1 / σ) → ∀ r : ℕ∞, C σ r ≠ ∞ ∧
      |(C σ r).toReal - degreeSum h κ (Real.log (1 / σ)) r| ≤ E * Real.log (1 / σ) ^ 2) : HasGravityLaw C h κ := by
  obtain ⟨E, L₀, hE⟩ := H
  -- the two leading terms
  obtain ⟨c, hc⟩ := (RelayCore.gravCapSumInf_asymptotics hh κ).bound
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hc
  have hlead : ∀ L : ℝ, L₁ ≤ L → |degreeSum h κ L ⊤ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2)| ≤ c * L ^ 2 := by
    intro L hL
    have h1 := hL₁ L hL
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg L)] at h1
    rw [degreeSum_top]
    exact h1
  have hexp : ∀ L : ℝ, Real.log (1 / Real.exp (-L)) = L := fun L => by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨⟨E, L₀, hE⟩, ⟨E + c, max L₀ L₁, fun σ hσ hL => ?_⟩, fun r t ht => ?_⟩
  · have h1 := (hE σ hσ ((le_max_left _ _).trans hL) ⊤).2
    have h2 := hlead _ ((le_max_right _ _).trans hL)
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  -- the captured fraction, with `L` as variable
  have hσ0 : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero, Eventually.of_forall fun L => Real.exp_pos _⟩
  have hLσ : Tendsto (fun σ : ℝ => Real.log (1 / σ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h1 := ht.comp hσ0
  simp only [Function.comp_def, hexp] at h1
  have hratio := tendsto_ratio h κ hh (fun L => r (Real.exp (-L))) t h1
  have hbase : Tendsto (fun L : ℝ => (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2) / L ^ 3) atTop (𝓝 (1 / (3 * h ^ 2))) := by
    have h2 := (tendsto_const_nhds (x := 1 / (3 * h ^ 2))).sub (tendsto_log_div.const_mul (κ / h ^ 2))
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  have hb := tendsto_of_dist_le (fun L => degreeSum h κ L ⊤) _ c _ ((eventually_ge_atTop L₁).mono hlead) hbase
  have ha : Tendsto (fun L : ℝ => degreeSum h κ L (r (Real.exp (-L))) / L ^ 3) atTop
      (𝓝 ((3 * t - 2 * t ^ (3 / 2 : ℝ)) * (1 / (3 * h ^ 2)))) := by
    refine (hratio.mul hb).congr' ?_
    have h2 : (0 : ℝ) < 1 / (3 * h ^ 2) := by positivity
    filter_upwards [hb.eventually_const_lt h2] with L hL
    have h3 : degreeSum h κ L ⊤ ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hL
      exact lt_irrefl _ hL
    field_simp
  have hE' : ∀ s : ℝ → ℕ∞, ∀ᶠ L : ℝ in atTop,
      |(C (Real.exp (-L)) (s L)).toReal - degreeSum h κ L (s L)| ≤ E * L ^ 2 := by
    intro s
    filter_upwards [eventually_ge_atTop L₀] with L hL
    have h2 := (hE (Real.exp (-L)) (Real.exp_pos _) (by rwa [hexp]) (s L)).2
    rwa [hexp] at h2
  have hA := tendsto_of_dist_le (fun L => (C (Real.exp (-L)) (r (Real.exp (-L)))).toReal) _ E _ (hE' fun L => r (Real.exp (-L))) ha
  have hB := tendsto_of_dist_le (fun L => (C (Real.exp (-L)) ⊤).toReal) _ E _ (hE' fun _ => ⊤) hb
  have h2 : (1 : ℝ) / (3 * h ^ 2) ≠ 0 := by positivity
  have hAB := hA.div hB h2
  rw [mul_div_assoc, div_self h2, mul_one] at hAB
  refine (hAB.comp hLσ).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hLσ.eventually_gt_atTop 0] with σ hσ hL
  have hσ1 : (0 : ℝ) < σ := hσ
  have h3 : Real.exp (-Real.log (1 / σ)) = σ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hσ1]
  simp only [Function.comp_apply, Pi.div_apply, h3]
  exact div_div_div_cancel_right₀ (by positivity) _ _

end MaxwellCapacity
