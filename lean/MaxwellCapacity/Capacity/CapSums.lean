/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumHorn
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! Capacity sums `∑ ln (1 + P s_j²)` of sums and of products of operators. -/

@[expose] public section

open scoped ENNReal

namespace MaxwellCapacity

/-! ### Sums of sequences -/

/-- If `u_{i+j} ≤ a_i + b_j`, then the values of an increasing function along `u` are dominated by those along `2a` and `2b`:
take the larger one of the two next terms in every step. -/
private theorem exists_merge (u a b : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (h : ∀ i j, u (i + j) ≤ a i + b j)
    (f : ℝ → ℝ≥0∞) (hf : MonotoneOn f (Set.Ici 0)) (n : ℕ) :
    ∃ i j, i + j = n ∧ ∑ m ∈ Finset.range n, f (u m) ≤
      ∑ m ∈ Finset.range i, f (2 * a m) + ∑ m ∈ Finset.range j, f (2 * b m) := by
  induction n with
  | zero => exact ⟨0, 0, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨i, j, hij, hsum⟩ := ih
    have h1 : u n ≤ a i + b j := by
      rw [← hij]
      exact h i j
    have h0 := hu n
    rcases le_total (b j) (a i) with hab | hab
    · refine ⟨i + 1, j, by omega, ?_⟩
      have h2 : f (u n) ≤ f (2 * a i) := hf (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by linarith)) (by linarith)
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ i, add_right_comm]
      exact add_le_add hsum h2
    · refine ⟨i, j + 1, by omega, ?_⟩
      have h2 : f (u n) ≤ f (2 * b j) := hf (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by linarith)) (by linarith)
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ j, ← add_assoc]
      exact add_le_add hsum h2

private theorem monotoneOn_log_one_add (P : ℝ) (hP : 0 ≤ P) :
    MonotoneOn (fun x : ℝ => ENNReal.ofReal (Real.log (1 + P * x ^ 2))) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  gcongr

/-! ### Log-majorization -/

private theorem abel_le (w d : ℕ → ℝ) (hw : Antitone w) (n : ℕ) (hD : ∀ m ≤ n, ∑ j ∈ Finset.range m, d j ≤ 0) :
    ∀ m, m < n → ∑ j ∈ Finset.range (m + 1), w j * d j ≤ w m * ∑ j ∈ Finset.range (m + 1), d j := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonpos_right (hw (Nat.le_succ m)) (hD (m + 1) (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ d (m + 1), mul_add]
    linarith

private theorem log_convex_step (P a b : ℝ) (hP : 0 ≤ P) (ha : 0 < a) (hb : 0 < b) :
    Real.log (1 + P * a ^ 2) - Real.log (1 + P * b ^ 2) ≤
      2 * (P * a ^ 2 / (1 + P * a ^ 2)) * (Real.log a - Real.log b) := by
  have h1 : 0 < 1 + P * a ^ 2 := by positivity
  have h2 : 0 < 1 + P * b ^ 2 := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = P * a ^ 2 / (1 + P * a ^ 2) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθ1 : 1 - θ = 1 / (1 + P * a ^ 2) := by
    rw [hθ]
    field_simp
    ring
  have hθ2 : 0 ≤ 1 - θ := by
    rw [hθ1]
    positivity
  have hr : 0 < b ^ 2 / a ^ 2 := by positivity
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hr) hθ2 hθ0 (by ring)
  have harg : (1 - θ) • (1 : ℝ) + θ • (b ^ 2 / a ^ 2) = (1 + P * b ^ 2) / (1 + P * a ^ 2) := by
    rw [smul_eq_mul, smul_eq_mul, hθ1, hθ]
    field_simp
  rw [harg, Real.log_div h2.ne' h1.ne', Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one,
    smul_eq_mul, smul_eq_mul] at hconc
  rw [← hθ]
  push_cast at hconc
  linarith

private theorem sum_log_le_of_pos (P : ℝ) (hP : 0 ≤ P) (a b : ℕ → ℝ) (ha : Antitone a) (hb : ∀ j, 0 ≤ b j) (n : ℕ)
    (hpos : ∀ j < n, 0 < a j) (hprod : ∀ m, ∏ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, b j) (ha0 : ∀ j, 0 ≤ a j) :
    ∑ j ∈ Finset.range n, Real.log (1 + P * a j ^ 2) ≤ ∑ j ∈ Finset.range n, Real.log (1 + P * b j ^ 2) := by
  rcases n with _ | n
  · simp
  have hapos : ∀ m ≤ n + 1, 0 < ∏ j ∈ Finset.range m, a j := fun m hm =>
    Finset.prod_pos fun j hj => hpos j ((Finset.mem_range.1 hj).trans_le hm)
  have hbpos : ∀ j < n + 1, 0 < b j := by
    intro j hj
    have h1 := (hapos (n + 1) le_rfl).trans_le (hprod (n + 1))
    refine lt_of_le_of_ne (hb j) fun h => h1.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_range.2 hj) h.symm
  have hD : ∀ m ≤ n + 1, ∑ j ∈ Finset.range m, (Real.log (a j) - Real.log (b j)) ≤ 0 := by
    intro m hm
    rw [Finset.sum_sub_distrib, ← Real.log_prod fun j hj => (hpos j ((Finset.mem_range.1 hj).trans_le hm)).ne',
      ← Real.log_prod fun j hj => (hbpos j ((Finset.mem_range.1 hj).trans_le hm)).ne', sub_nonpos]
    exact Real.log_le_log (hapos m hm) (hprod m)
  have hw : Antitone fun j => 2 * (P * a j ^ 2 / (1 + P * a j ^ 2)) := by
    intro i j hij
    have h1 : P * a j ^ 2 ≤ P * a i ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha0 j) (ha hij) 2) hP
    have h2 : 0 ≤ P * a j ^ 2 := by positivity
    have h3 : P * a j ^ 2 / (1 + P * a j ^ 2) ≤ P * a i ^ 2 / (1 + P * a i ^ 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    simp only
    linarith
  have habel := abel_le _ (fun j => Real.log (a j) - Real.log (b j)) hw (n + 1) hD n (Nat.lt_succ_self n)
  have hlast : 0 ≤ 2 * (P * a n ^ 2 / (1 + P * a n ^ 2)) := by positivity
  have h1 := mul_nonpos_of_nonneg_of_nonpos hlast (hD (n + 1) le_rfl)
  have h2 : ∑ j ∈ Finset.range (n + 1), (Real.log (1 + P * a j ^ 2) - Real.log (1 + P * b j ^ 2)) ≤
      ∑ j ∈ Finset.range (n + 1), 2 * (P * a j ^ 2 / (1 + P * a j ^ 2)) * (Real.log (a j) - Real.log (b j)) :=
    Finset.sum_le_sum fun j hj => log_convex_step P (a j) (b j) hP (hpos j (Finset.mem_range.1 hj))
      (hbpos j (Finset.mem_range.1 hj))
  rw [Finset.sum_sub_distrib] at h2
  linarith

private theorem log_one_add_nonneg (P x : ℝ) (hP : 0 ≤ P) : 0 ≤ Real.log (1 + P * x ^ 2) :=
  Real.log_nonneg (by nlinarith [mul_nonneg hP (sq_nonneg x)])

private theorem sum_log_le (P : ℝ) (hP : 0 ≤ P) (a b : ℕ → ℝ) (ha : Antitone a) (ha0 : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hprod : ∀ m, ∏ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, b j) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.log (1 + P * a j ^ 2) ≤ ∑ j ∈ Finset.range n, Real.log (1 + P * b j ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases (ha0 n).eq_or_lt with h | h
    · rw [Finset.sum_range_succ, Finset.sum_range_succ _ n, ← h]
      have := log_one_add_nonneg P (b n) hP
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.log_one]
      linarith
    · exact sum_log_le_of_pos P hP a b ha hb (n + 1) (fun j hj => h.trans_le (ha (Nat.lt_succ_iff.1 hj))) hprod ha0

/-- Smaller partial products give a smaller sum of logarithms. -/
theorem tsum_log_one_add_le_of_prod_le (P : ℝ) (hP : 0 ≤ P) (a b : ℕ → ℝ) (ha : Antitone a) (ha0 : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hprod : ∀ m, ∏ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, b j) :
    ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * a j ^ 2)) ≤ ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * b j ^ 2)) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => log_one_add_nonneg P _ hP,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => log_one_add_nonneg P _ hP]
  exact ENNReal.ofReal_le_ofReal (sum_log_le P hP a b ha ha0 hb hprod n)

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Sums: the capacity sums add, with four times the power. -/
theorem tsum_log_snum_add_le (S T : E →L[ℂ] F) (P : ℝ) (hP : 0 ≤ P) :
    ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * snum (S + T) j ^ 2)) ≤
      (∑' j : ℕ, ENNReal.ofReal (Real.log (1 + 4 * P * snum S j ^ 2))) +
        ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + 4 * P * snum T j ^ 2)) := by
  have hfour : ∀ x : ℝ, 1 + 4 * P * x ^ 2 = 1 + P * (2 * x) ^ 2 := fun x => by ring
  simp only [hfour]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  obtain ⟨i, j, _, h⟩ := exists_merge (snum (S + T)) (snum S) (snum T) (snum_nonneg (S + T)) (snum_add_le S T) _
    (monotoneOn_log_one_add P hP) n
  exact h.trans (add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _))

end

end MaxwellCapacity
