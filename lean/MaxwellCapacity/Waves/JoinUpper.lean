/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.ModeShift

/-! The upper bound for the products of the singular numbers of an operator in wave form. -/

@[expose] public section

open MeasureTheory Set Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

private theorem join_div_block (p q r : ℕ) (hp : 0 < p) (hr : r < p) :
    (p * q + r) / p = q := by
  have hdecomp := Nat.mod_add_div (p * q + r) p
  have hrem := Nat.mod_lt (p * q + r) hp
  apply Nat.le_antisymm
  · by_contra h
    have hq : q + 1 ≤ (p * q + r) / p := by omega
    have hmul := Nat.mul_le_mul_left p hq
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · by_contra h
    have hq : (p * q + r) / p + 1 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left p hq
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem join_prod_repeat_block (g : ℕ → ℝ) (p : ℕ) (hp : 0 < p)
    (q : ℕ) :
    (∏ j ∈ Finset.range (p * q), g (j / p)) =
      (∏ i ∈ Finset.range q, g i) ^ p := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hblock :
          (∏ j ∈ Finset.range p, g ((p * q + j) / p)) = (g q) ^ p := by
        calc
          _ = ∏ j ∈ Finset.range p, g q := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [join_div_block p q j hp (Finset.mem_range.mp hj)]
          _ = (g q) ^ p := by simp
      calc
        _ = (∏ j ∈ Finset.range (p * q), g (j / p)) *
            ∏ j ∈ Finset.range p, g ((p * q + j) / p) := by
          rw [Nat.mul_succ, Finset.prod_range_add]
        _ = (∏ i ∈ Finset.range q, g i) ^ p * (g q) ^ p := by
          rw [ih, hblock]
        _ = (∏ i ∈ Finset.range (q + 1), g i) ^ p := by
          rw [Finset.prod_range_succ, mul_pow]

private theorem join_prod_repeat_partition (g : ℕ → ℝ) (p : ℕ) (hp : 0 < p)
    (n : ℕ) :
    (∏ j ∈ Finset.range n, g (j / p)) =
      (∏ i ∈ Finset.range (n / p), g i) ^ (p - n % p) *
        (∏ i ∈ Finset.range (n / p + 1), g i) ^ (n % p) := by
  let q := n / p
  let r := n % p
  have hr : r ≤ p := le_of_lt (Nat.mod_lt n hp)
  have hn : p * q + r = n := by
    dsimp [q, r]
    have h := Nat.mod_add_div n p
    omega
  have htail :
      (∏ j ∈ Finset.range r, g ((p * q + j) / p)) = (g q) ^ r := by
    calc
      _ = ∏ j ∈ Finset.range r, g q := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [join_div_block p q j hp
          (lt_of_lt_of_le (Finset.mem_range.mp hj) hr)]
      _ = (g q) ^ r := by simp
  change (∏ j ∈ Finset.range n, g (j / p)) =
    (∏ i ∈ Finset.range q, g i) ^ (p - r) *
      (∏ i ∈ Finset.range (q + 1), g i) ^ r
  calc
    _ = ∏ j ∈ Finset.range (p * q + r), g (j / p) := by rw [hn]
    _ = (∏ i ∈ Finset.range q, g i) ^ p * (g q) ^ r := by
      rw [Finset.prod_range_add, join_prod_repeat_block g p hp q, htail]
    _ = (∏ i ∈ Finset.range q, g i) ^ (p - r) *
        ((∏ i ∈ Finset.range q, g i) * g q) ^ r := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    _ = (∏ i ∈ Finset.range q, g i) ^ (p - r) *
        (∏ i ∈ Finset.range (q + 1), g i) ^ r := by
      rw [Finset.prod_range_succ]

private theorem join_prod_repeat_le (s t : ℕ → ℝ)
    (hs0 : ∀ n, 0 ≤ s n) (ht0 : ∀ n, 0 ≤ t n)
    (p : ℕ) (hp : 0 < p) (A : ℝ) (hA : 0 ≤ A)
    (hst : ∀ n, (∏ j ∈ Finset.range n, s j) ≤
      A ^ n * ∏ j ∈ Finset.range n, t j) (n : ℕ) :
    (∏ j ∈ Finset.range n, s (j / p)) ≤
      A ^ n * ∏ j ∈ Finset.range n, t (j / p) := by
  let q := n / p
  let r := n % p
  have hr : r ≤ p := le_of_lt (Nat.mod_lt n hp)
  have hn : p * q + r = n := by
    dsimp [q, r]
    have h := Nat.mod_add_div n p
    omega
  have hexp : q * (p - r) + (q + 1) * r = n := by
    calc
      q * (p - r) + (q + 1) * r = q * ((p - r) + r) + r := by ring
      _ = q * p + r := by rw [Nat.sub_add_cancel hr]
      _ = n := by nlinarith [hn]
  calc
    _ = (∏ i ∈ Finset.range q, s i) ^ (p - r) *
        (∏ i ∈ Finset.range (q + 1), s i) ^ r :=
      join_prod_repeat_partition s p hp n
    _ ≤ (A ^ q * ∏ i ∈ Finset.range q, t i) ^ (p - r) *
        (A ^ (q + 1) * ∏ i ∈ Finset.range (q + 1), t i) ^ r := by
      have hsq : 0 ≤ ∏ i ∈ Finset.range q, s i :=
        Finset.prod_nonneg fun i _ => hs0 i
      have hsq1 : 0 ≤ ∏ i ∈ Finset.range (q + 1), s i :=
        Finset.prod_nonneg fun i _ => hs0 i
      have htq : 0 ≤ ∏ i ∈ Finset.range q, t i :=
        Finset.prod_nonneg fun i _ => ht0 i
      have htq1 : 0 ≤ ∏ i ∈ Finset.range (q + 1), t i :=
        Finset.prod_nonneg fun i _ => ht0 i
      have hq := hst q
      have hq1 := hst (q + 1)
      gcongr <;> first | assumption | positivity
    _ = A ^ (q * (p - r) + (q + 1) * r) *
        ((∏ i ∈ Finset.range q, t i) ^ (p - r) *
          (∏ i ∈ Finset.range (q + 1), t i) ^ r) := by
      simp only [mul_pow, ← pow_mul]
      rw [pow_add]
      ring
    _ = A ^ n * ∏ j ∈ Finset.range n, t (j / p) := by
      rw [hexp, join_prod_repeat_partition t p hp n]

/-- Negligibility is preserved by a fixed floor rescaling and a weighted sum. -/
private theorem join_negligible_pair_floor (u v : ℕ → ℝ)
    (hu : IsNegligible u) (hv : IsNegligible v)
    (p : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    IsNegligible
      (fun n => u (n / (p + 1)) + C * v (n / (p + 1))) := by
  intro Λ
  let D : ℝ := |Λ| * ((p : ℝ) + 2) + C + 1
  obtain ⟨Nu, hNu⟩ := eventually_atTop.1 (hu D)
  obtain ⟨Nv, hNv⟩ := eventually_atTop.1 (hv D)
  let J : ℕ := max (max Nu Nv) 1
  refine eventually_atTop.2 ⟨(p + 1) * J, ?_⟩
  intro n hn
  let j : ℕ := n / (p + 1)
  have hrem : n % (p + 1) < p + 1 :=
    Nat.mod_lt n (Nat.succ_pos p)
  have hdiv : n % (p + 1) + (p + 1) * j = n := by
    dsimp only [j]
    exact Nat.mod_add_div n (p + 1)
  have hjJ : J ≤ j := by
    by_contra h
    have hlt : j + 1 ≤ J := by omega
    have hmul := Nat.mul_le_mul_left (p + 1) hlt
    nlinarith only [hmul, hn, hdiv, hrem]
  have hj1 : 1 ≤ j :=
    (le_max_right (max Nu Nv) 1).trans hjJ
  have hNuj : Nu ≤ j :=
    (le_max_left Nu Nv).trans
      ((le_max_left (max Nu Nv) 1).trans hjJ)
  have hNvj : Nv ≤ j :=
    (le_max_right Nu Nv).trans
      ((le_max_left (max Nu Nv) 1).trans hjJ)
  have huj : u j ≤ Real.exp (-(D * √(j : ℝ))) := hNu j hNuj
  have hvj : v j ≤ Real.exp (-(D * √(j : ℝ))) := hNv j hNvj
  have hnj : n ≤ 2 * (p + 1) * j := by
    have hmul := Nat.mul_le_mul_left (p + 1) hj1
    nlinarith only [hmul, hdiv, hrem]
  have hnjR :
      (n : ℝ) ≤ 2 * ((p : ℝ) + 1) * (j : ℝ) := by
    exact_mod_cast hnj
  have hcoeff :
      2 * ((p : ℝ) + 1) ≤ ((p : ℝ) + 2) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) + 1)]
  have hnsquare :
      (n : ℝ) ≤ (((p : ℝ) + 2) * √(j : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
    exact hnjR.trans
      (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg j))
  have hsbound :
      √(n : ℝ) ≤ ((p : ℝ) + 2) * √(j : ℝ) := by
    have hb : 0 ≤ ((p : ℝ) + 2) * √(j : ℝ) := by positivity
    generalize (((p : ℝ) + 2) * √(j : ℝ)) = z at hnsquare hb ⊢
    nlinarith only [hnsquare, hb, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sqrt_nonneg (n : ℝ)]
  have hsj1 : (1 : ℝ) ≤ √(j : ℝ) := by
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hjR
  have hΛbound :
      Λ * √(n : ℝ) ≤ |Λ| * ((p : ℝ) + 2) * √(j : ℝ) := by
    calc
      Λ * √(n : ℝ) ≤ |Λ| * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self Λ) (Real.sqrt_nonneg _)
      _ ≤ |Λ| * (((p : ℝ) + 2) * √(j : ℝ)) :=
        mul_le_mul_of_nonneg_left hsbound (abs_nonneg Λ)
      _ = |Λ| * ((p : ℝ) + 2) * √(j : ℝ) := by ring
  have hmargin : C + 1 ≤ (C + 1) * √(j : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hsj1 (show 0 ≤ C + 1 by linarith)
  have hexponent :
      (C + 1) - D * √(j : ℝ) ≤ -(Λ * √(n : ℝ)) := by
    dsimp only [D]
    nlinarith only [hΛbound, hmargin]
  have hfactor : 1 + C ≤ Real.exp (C + 1) := by
    linarith [Real.add_one_le_exp (C + 1)]
  change u j + C * v j ≤ Real.exp (-(Λ * √(n : ℝ)))
  calc
    u j + C * v j ≤
        Real.exp (-(D * √(j : ℝ))) +
          C * Real.exp (-(D * √(j : ℝ))) :=
      add_le_add huj (mul_le_mul_of_nonneg_left hvj hC)
    _ = (1 + C) * Real.exp (-(D * √(j : ℝ))) := by ring
    _ ≤ Real.exp (C + 1) * Real.exp (-(D * √(j : ℝ))) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ = Real.exp ((C + 1) - D * √(j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-(Λ * √(n : ℝ))) :=
      Real.exp_le_exp.mpr hexponent

section

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private theorem join_snum_sum {ι : Type*} (s : Finset ι)
    (T : ι → X →L[ℂ] Y) (n : ℕ) :
    snum (∑ i ∈ s, T i) (s.card * n) ≤ ∑ i ∈ s, snum (T i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
      rw [snum_zero_eq_norm]
      simp
  | @insert i s hi ih =>
      have h :
          snum (T i + ∑ j ∈ s, T j) (n + s.card * n) ≤
            snum (T i) n + ∑ j ∈ s, snum (T j) n := by
        calc
          _ ≤ snum (T i) n + snum (∑ j ∈ s, T j) (s.card * n) :=
            snum_add_le (T i) (∑ j ∈ s, T j) n (s.card * n)
          _ ≤ snum (T i) n + ∑ j ∈ s, snum (T j) n := by
            linarith [ih]
      simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.add_mul, one_mul, Nat.add_comm] using h

private theorem join_snum_sum_comp (p : ℕ) (hp : 0 < p)
    (M : HarmSeq →L[ℂ] HarmSeq)
    (L : Fin p → HarmSeq →L[ℂ] Y) (R : Fin p → X →L[ℂ] HarmSeq)
    (n : ℕ) :
    snum (∑ s, L s ∘L M ∘L R s) n ≤
      (∑ s, ‖L s‖ * ‖R s‖) * snum M (n / p) := by
  classical
  have hind : p * (n / p) ≤ n := by
    have h := Nat.mod_add_div n p
    omega
  calc
    _ ≤ snum (∑ s, L s ∘L M ∘L R s) (p * (n / p)) :=
      snum_antitone _ hind
    _ ≤ ∑ s : Fin p, snum (L s ∘L M ∘L R s) (n / p) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        join_snum_sum (Finset.univ : Finset (Fin p))
          (fun s => L s ∘L M ∘L R s) (n / p)
    _ ≤ ∑ s : Fin p, (‖L s‖ * ‖R s‖) * snum M (n / p) := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        _ ≤ ‖L s‖ * snum M (n / p) * ‖R s‖ :=
          snum_comp_comp_le (L s) M (R s) (n / p)
        _ = (‖L s‖ * ‖R s‖) * snum M (n / p) := by ring
    _ = (∑ s, ‖L s‖ * ‖R s‖) * snum M (n / p) := by
      rw [Finset.sum_mul]

private theorem join_of_factorization (h : ℝ) (p : ℕ) (hp : 0 < p)
    (K : X →L[ℂ] Y) (M : HarmSeq →L[ℂ] HarmSeq)
    (L : Fin p → HarmSeq →L[ℂ] Y) (R : Fin p → X →L[ℂ] HarmSeq)
    (N : X →L[ℂ] Y) (A : ℝ)
    (hN : IsNegligible (snum N)) (hA : 0 < A)
    (hK : K = (∑ s, L s ∘L M ∘L R s) + N)
    (hprod : ∀ n, (∏ j ∈ Finset.range n, snum M j) ≤
      A ^ n * ∏ j ∈ Finset.range n,
        Real.exp (-(h * (Nat.sqrt j : ℝ)))) :
    ∃ (u v : ℕ → ℝ) (B : ℝ), Antitone u ∧ (∀ n, 0 ≤ u n) ∧
      IsNegligible v ∧ 0 < B ∧
      (∀ m n, snum K (m + n) ≤ u n + v m) ∧
      ∀ n, (∏ j ∈ Finset.range n, u j) ≤
        B ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-(h * (Nat.sqrt (j / p) : ℝ))) := by
  classical
  let C : ℝ := 1 + ∑ s : Fin p, ‖L s‖ * ‖R s‖
  have hsum : 0 ≤ ∑ s : Fin p, ‖L s‖ * ‖R s‖ :=
    Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hsumC : (∑ s : Fin p, ‖L s‖ * ‖R s‖) ≤ C := by
    dsimp [C]
    linarith
  have hbound : ∀ n, snum (∑ s, L s ∘L M ∘L R s) n ≤
      C * snum M (n / p) := by
    intro n
    exact (join_snum_sum_comp p hp M L R n).trans
      (mul_le_mul_of_nonneg_right hsumC (snum_nonneg M (n / p)))
  refine ⟨(fun n => C * snum M (n / p)), snum N, C * A,
    ?_, ?_, hN, mul_pos hC hA, ?_, ?_⟩
  · intro m n hmn
    exact mul_le_mul_of_nonneg_left
      (snum_antitone M (Nat.div_le_div_right hmn)) hC.le
  · intro n
    exact mul_nonneg hC.le (snum_nonneg M (n / p))
  · intro m n
    calc
      snum K (m + n) =
          snum ((∑ s, L s ∘L M ∘L R s) + N) (n + m) := by
        rw [hK, Nat.add_comm m n]
      _ ≤ snum (∑ s, L s ∘L M ∘L R s) n + snum N m :=
        snum_add_le _ N n m
      _ ≤ C * snum M (n / p) + snum N m := by
        linarith [hbound n]
  · intro n
    have hrep := join_prod_repeat_le (snum M)
      (fun j => Real.exp (-(h * (Nat.sqrt j : ℝ))))
      (snum_nonneg M) (fun j => (Real.exp_pos _).le)
      p hp A hA.le hprod n
    calc
      (∏ j ∈ Finset.range n, C * snum M (j / p)) =
          C ^ n * ∏ j ∈ Finset.range n, snum M (j / p) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_range]
      _ ≤ C ^ n * (A ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-(h * (Nat.sqrt (j / p) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hrep (pow_nonneg hC.le n)
      _ = (C * A) ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-(h * (Nat.sqrt (j / p) : ℝ))) := by
        rw [mul_pow]
        ring

private theorem join_negligible_error (p : ℕ)
    (K₀ : X →L[ℂ] Y) (M₀ : HarmSeq →L[ℂ] HarmSeq)
    (L : Fin p → HarmSeq →L[ℂ] Y) (R : Fin p → X →L[ℂ] HarmSeq)
    (hK₀ : IsNegligible (snum K₀)) (hM₀ : IsNegligible (snum M₀)) :
    IsNegligible (snum (K₀ - ∑ s, L s ∘L M₀ ∘L R s)) := by
  classical
  let C : ℝ := ∑ s : Fin p, ‖L s‖ * ‖R s‖
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum (j : ℕ) :
      snum (∑ s, L s ∘L M₀ ∘L R s) (p * j) ≤ C * snum M₀ j := by
    calc
      _ ≤ ∑ s : Fin p, snum (L s ∘L M₀ ∘L R s) j := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          join_snum_sum (Finset.univ : Finset (Fin p))
            (fun s => L s ∘L M₀ ∘L R s) j
      _ ≤ ∑ s : Fin p, (‖L s‖ * ‖R s‖) * snum M₀ j := by
        apply Finset.sum_le_sum
        intro s hs
        calc
          _ ≤ ‖L s‖ * snum M₀ j * ‖R s‖ :=
            snum_comp_comp_le (L s) M₀ (R s) j
          _ = (‖L s‖ * ‖R s‖) * snum M₀ j := by ring
      _ = C * snum M₀ j := by
        dsimp only [C]
        rw [Finset.sum_mul]
  have hneg (T : X →L[ℂ] Y) (j : ℕ) :
      snum (-T) j = snum T j := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
      (snum_smul (-1 : ℂ) T j)
  have hseq :=
    join_negligible_pair_floor (snum K₀) (snum M₀) hK₀ hM₀ p C hC
  intro Λ
  filter_upwards [hseq Λ] with n hn
  let j : ℕ := n / (p + 1)
  have hind : j + p * j ≤ n := by
    have h := Nat.mod_add_div n (p + 1)
    change n / (p + 1) + p * (n / (p + 1)) ≤ n
    simp only [Nat.add_mul, one_mul] at h
    omega
  calc
    snum (K₀ - ∑ s, L s ∘L M₀ ∘L R s) n ≤
        snum (K₀ - ∑ s, L s ∘L M₀ ∘L R s) (j + p * j) :=
      snum_antitone _ hind
    _ ≤ snum K₀ j +
        snum (-(∑ s, L s ∘L M₀ ∘L R s)) (p * j) := by
      simpa only [sub_eq_add_neg] using
        snum_add_le K₀ (-(∑ s, L s ∘L M₀ ∘L R s)) j (p * j)
    _ = snum K₀ j +
        snum (∑ s, L s ∘L M₀ ∘L R s) (p * j) := by
      rw [hneg]
    _ ≤ snum K₀ j + C * snum M₀ j :=
      add_le_add (le_refl _) (hsum j)
    _ ≤ Real.exp (-(Λ * √(n : ℝ))) := hn

end

private theorem join_ae_ampHigh_fst (T₀ : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂ampHigh T₀, T₀ < q.1 := by
  unfold ampHigh
  apply (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {q : ℝ × ℝ | T₀ < q.1} from
      measurableSet_lt measurable_const measurable_fst)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Filter.Eventually.of_forall fun _ => ht

private theorem join_weight_bounds (k T₀ : ℝ) (e : ℕ) (hT : 1 ≤ T₀) :
    Measurable (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e) ∧
      (∀ t : ℝ, T₀ ≤ t → 0 ≤ 1 / (t ^ 2 + k ^ 2) ^ e) ∧
      (∀ t : ℝ, T₀ ≤ t → 1 / (t ^ 2 + k ^ 2) ^ e ≤ 1) := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro t ht
    positivity
  · intro t ht
    have ht1 : 1 ≤ t := hT.trans ht
    have hbase : 1 ≤ t ^ 2 + k ^ 2 := by
      nlinarith [sq_nonneg (t - 1), sq_nonneg k]
    have hpow : ∀ j : ℕ, 1 ≤ (t ^ 2 + k ^ 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          simpa only [pow_succ, one_mul] using
            (mul_le_mul ih hbase (by norm_num : (0 : ℝ) ≤ 1)
              ((by norm_num : (0 : ℝ) ≤ 1).trans ih))
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hpow e))).2
    simpa using hpow e

/-- An elementary choice of a cutoff making the quadratic correction small. -/
private theorem join_exists_cutoff_ratio (k η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 1 ≤ T ∧ k ^ 2 / T ^ 2 < η := by
  let T : ℝ := 1 + k ^ 2 + 1 / η
  have hinv : 0 < 1 / η := one_div_pos.mpr hη
  have hT1 : 1 ≤ T := by
    dsimp [T]
    linarith [sq_nonneg k]
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hkT : k ^ 2 < T := by
    dsimp [T]
    linarith
  have hcancel : η * (1 / η) = 1 := by
    field_simp [ne_of_gt hη]
  have hηT : 1 < η * T := by
    have hηk : 0 ≤ η * k ^ 2 := mul_nonneg hη.le (sq_nonneg k)
    dsimp [T]
    nlinarith
  have hTquad : T < η * T ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hηT hT
    nlinarith
  refine ⟨T, hT1, ?_⟩
  apply (div_lt_iff₀ (pow_pos hT 2)).2
  exact hkT.trans hTquad

/-- Choose enlarged radii and a cutoff without losing more than `ε` in the rate. -/
private theorem join_wave_parameters (k a b d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d)
    (ε : ℝ) (hε : 0 < ε) (hεh : ε < inversiveDist a b d) :
    ∃ r r' T₀ : ℝ,
      a < r ∧ b < r' ∧ 0 < r ∧ 0 < r' ∧ r + r' < d ∧
      1 ≤ T₀ ∧
      (1 + k ^ 2 / T₀ ^ 2) * (r + r') ^ 2 < d ^ 2 ∧
      k ^ 2 / T₀ ^ 2 < inversiveDist r r' d ∧
      inversiveDist a b d - ε ≤
        inversiveDist r r' d - k ^ 2 / T₀ ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hprod : 0 < (d - (a + b)) * (d + (a + b)) :=
    mul_pos (by linarith) (by linarith)
  have harg :
      1 < (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
    apply (lt_div_iff₀ (show 0 < 2 * a * b by positivity)).2
    nlinarith
  have hden : (2 : ℝ) * a * b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hb.ne'
  have hg : ContinuousAt
      (fun u : ℝ =>
        (d ^ 2 - (a + u) ^ 2 - (b + u) ^ 2) /
          (2 * (a + u) * (b + u))) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa only [add_zero] using hden
  have hc : ContinuousAt Real.arcosh
      ((d ^ 2 - (a + 0) ^ 2 - (b + 0) ^ 2) /
        (2 * (a + 0) * (b + 0))) := by
    apply Real.continuousOn_arcosh.continuousAt
    apply Ici_mem_nhds
    simpa only [add_zero] using harg
  have hf : ContinuousAt
      (fun u : ℝ => inversiveDist (a + u) (b + u) d) 0 := by
    change ContinuousAt
      (Real.arcosh ∘ (fun u : ℝ =>
        (d ^ 2 - (a + u) ^ 2 - (b + u) ^ 2) /
          (2 * (a + u) * (b + u)))) 0
    apply ContinuousAt.comp
    · exact hc
    · exact hg
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp hf (ε / 2) (half_pos hε)
  let t : ℝ := min δ ((d - a - b) / 4) / 2
  have hgap : 0 < d - a - b := by linarith
  have hmin : 0 < min δ ((d - a - b) / 4) :=
    lt_min hδ (by positivity)
  have ht : 0 < t := by
    dsimp [t]
    exact half_pos hmin
  have htδ : t < δ := by
    have h := min_le_left δ ((d - a - b) / 4)
    dsimp [t]
    linarith
  have htgap : 2 * t < d - a - b := by
    have h := min_le_right δ ((d - a - b) / 4)
    dsimp [t]
    linarith
  have hdist : dist t 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htδ
  have hnear :
      |inversiveDist (a + t) (b + t) d - inversiveDist a b d| < ε / 2 := by
    have hh :
        dist (inversiveDist (a + t) (b + t) d)
          (inversiveDist (a + 0) (b + 0) d) < ε / 2 := by
      first
      | exact hclose hdist
      | exact hclose t hdist
    simpa only [Real.dist_eq, add_zero] using hh
  let r : ℝ := a + t
  let r' : ℝ := b + t
  have har : a < r := by
    dsimp [r]
    linarith
  have hbr : b < r' := by
    dsimp [r']
    linarith
  have hr : 0 < r := ha.trans har
  have hr' : 0 < r' := hb.trans hbr
  have hrr' : r + r' < d := by
    dsimp [r, r']
    linarith
  have hrate :
      inversiveDist a b d - ε / 2 < inversiveDist r r' d := by
    change inversiveDist a b d - ε / 2 <
      inversiveDist (a + t) (b + t) d
    have h := (abs_lt.mp hnear).1
    linarith
  have hsqgap : 0 < d ^ 2 - (r + r') ^ 2 := by
    have hmul : 0 < (d - (r + r')) * (d + (r + r')) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hgapratio :
      0 < (d ^ 2 - (r + r') ^ 2) / ((r + r') ^ 2 + 1) :=
    div_pos hsqgap (by positivity)
  let η : ℝ :=
    min (ε / 2) ((d ^ 2 - (r + r') ^ 2) / ((r + r') ^ 2 + 1))
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (half_pos hε) hgapratio
  obtain ⟨T₀, hT1, hsmall⟩ := join_exists_cutoff_ratio k η hη
  have hsmallε : k ^ 2 / T₀ ^ 2 < ε / 2 :=
    hsmall.trans_le (min_le_left _ _)
  have hsmallgap :
      k ^ 2 / T₀ ^ 2 <
        (d ^ 2 - (r + r') ^ 2) / ((r + r') ^ 2 + 1) :=
    hsmall.trans_le (min_le_right _ _)
  have hTgrowth :
      (1 + k ^ 2 / T₀ ^ 2) * (r + r') ^ 2 < d ^ 2 := by
    have hmul :=
      (lt_div_iff₀ (show 0 < (r + r') ^ 2 + 1 by positivity)).mp hsmallgap
    have hratio0 : 0 ≤ k ^ 2 / T₀ ^ 2 :=
      div_nonneg (sq_nonneg k) (sq_nonneg T₀)
    nlinarith
  refine ⟨r, r', T₀, har, hbr, hr, hr', hrr', hT1, hTgrowth, ?_, ?_⟩
  · linarith
  · linarith

/--
At fixed enlarged radii and cutoff, construct the moment operator and the
outer factors, controlling the error separately.
-/
private theorem join_wave_fixed_reduction
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (k a b d r r' T₀ : ℝ) (e p : ℕ)
    (hr : 0 < r) (hr' : 0 < r') (har : a < r) (hbr : b < r')
    (hd : r + r' < d) (hT : 1 ≤ T₀)
    (hT' : (1 + k ^ 2 / T₀ ^ 2) * (r + r') ^ 2 < d ^ 2)
    (σ : Fin p → ℂ) (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ)
    (K : X →L[ℂ] Y) (hK : HasWaveForm k d e p σ φ ψ K) :
    ∃ (M : HarmSeq →L[ℂ] HarmSeq)
      (L : Fin p → HarmSeq →L[ℂ] Y) (R : Fin p → X →L[ℂ] HarmSeq)
      (N : X →L[ℂ] Y),
      IsMomentOp r r' d
        (cutWeight k T₀ (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e)) M ∧
      IsNegligible (snum N) ∧
      K = (∑ s, L s ∘L M ∘L R s) + N := by
  classical
  choose C hC using hφ.modes r har
  choose C' hC' using hψ.modes r' hbr
  obtain ⟨hw, hw0, hw1⟩ := join_weight_bounds k T₀ e hT
  have hwC : ∀ t : ℝ, T₀ ≤ t →
      |1 / (t ^ 2 + k ^ 2) ^ e| ≤ 1 * (1 + t ^ 2) := by
    intro t ht
    rw [abs_of_nonneg (hw0 t ht)]
    nlinarith [hw1 t ht, sq_nonneg t]
  obtain ⟨H, M, M₀, Δ, hM, hM₀, hΔ, hH, hhigh⟩ :=
    exists_highOp k T₀ r r' d 1 hr hr' hd
      (lt_of_lt_of_le zero_lt_one hT) hT'
      (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e) hw hwC
  obtain ⟨K₀, hK₀, hKform⟩ :=
    hK T₀ (lt_of_lt_of_le zero_lt_one hT)
  let L : Fin p → HarmSeq →L[ℂ] Y :=
    fun s => (((2 * Real.pi : ℝ) : ℂ) * σ s) •
      (ContinuousLinearMap.adjoint (C' s) ∘L Δ)
  let R : Fin p → X →L[ℂ] HarmSeq :=
    fun s => Δ ∘L C s
  let N : X →L[ℂ] Y :=
    K₀ - ∑ s : Fin p, L s ∘L M₀ ∘L R s
  have hqpos : ∀ᵐ q : ℝ × ℝ ∂ampHigh T₀, 0 < q.1 := by
    filter_upwards [join_ae_ampHigh_fst T₀] with q hq
    exact lt_trans (lt_of_lt_of_le zero_lt_one hT) hq
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < 2 * Real.pi by positivity))
  have hI (s : Fin p) (x : X) (y : Y) :
      (∫ q, ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
        (conj (ψ s y q.1 q.2) * φ s x q.1 q.2) ∂ampHigh T₀) =
      ((2 * Real.pi : ℝ) : ℂ) * ⟪C' s y, H (C s x)⟫_ℂ := by
    calc
      _ = ∫ q, ((Real.exp (-(q.1 * d)) *
            (1 / (q.1 ^ 2 + k ^ 2) ^ e) : ℝ) : ℂ) *
          (conj (modeSum k r' (C' s y) q.1 q.2) *
            modeSum k r (C s x) q.1 q.2) ∂ampHigh T₀ := by
        apply integral_congr_ae
        filter_upwards [hqpos] with q hq
        rw [hC s x q.1 q.2 hq, hC' s y q.1 q.2 hq]
        simp only [div_eq_mul_inv, one_div, one_mul]
      _ = _ := by
        have hcancel :
            ((2 * Real.pi : ℝ) : ℂ) *
              ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one, one_div,
            mul_inv_cancel₀ hπ]
        rw [(hhigh (C s x) (C' s y)).2]
        simp only [← mul_assoc, hcancel, one_mul]
  have hKH :
      K - K₀ =
        ∑ s : Fin p, (((2 * Real.pi : ℝ) : ℂ) * σ s) •
          (ContinuousLinearMap.adjoint (C' s) ∘L H ∘L C s) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    calc
      ⟪y, (K - K₀) x⟫_ℂ =
          ∑ s, σ s * ∫ q,
            ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
              (conj (ψ s y q.1 q.2) * φ s x q.1 q.2) ∂ampHigh T₀ :=
        hKform x y
      _ = ∑ s : Fin p, (((2 * Real.pi : ℝ) : ℂ) * σ s) *
          ⟪C' s y, H (C s x)⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [hI s x y]
        ring
      _ = ⟪y, (∑ s : Fin p, (((2 * Real.pi : ℝ) : ℂ) * σ s) •
          (ContinuousLinearMap.adjoint (C' s) ∘L H ∘L C s)) x⟫_ℂ := by
        simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, inner_sum, inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right]
  have hsplit :
      K - K₀ = (∑ s, L s ∘L M ∘L R s) -
        ∑ s, L s ∘L M₀ ∘L R s := by
    rw [hKH]
    ext x
    simp [L, R, hH, smul_sub, Finset.sum_sub_distrib]
  refine ⟨M, L, R, N, hM, ?_, ?_⟩
  · exact join_negligible_error p K₀ M₀ L R hK₀ hM₀
  · calc
      K = ((∑ s, L s ∘L M ∘L R s) -
          ∑ s, L s ∘L M₀ ∘L R s) + K₀ :=
        sub_eq_iff_eq_add.mp hsplit
      _ = (∑ s, L s ∘L M ∘L R s) + N := by
        dsimp only [N]
        abel

/--
Enlarge the radii, choose the cutoff, and factor the high-wave operator
through a single moment operator.
-/
private theorem join_wave_moment_reduction
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (k a b d : ℝ) (e p : ℕ) (hk : e = 0 ∨ k ≠ 0) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d)
    (σ : Fin p → ℂ) (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ)
    (K : X →L[ℂ] Y) (hK : HasWaveForm k d e p σ φ ψ K)
    (ε : ℝ) (hε : 0 < ε) (hεh : ε < inversiveDist a b d) :
    ∃ (r r' T₀ : ℝ) (M : HarmSeq →L[ℂ] HarmSeq)
      (L : Fin p → HarmSeq →L[ℂ] Y) (R : Fin p → X →L[ℂ] HarmSeq)
      (N : X →L[ℂ] Y),
      0 < r ∧ 0 < r' ∧ r + r' < d ∧ 1 ≤ T₀ ∧
      k ^ 2 / T₀ ^ 2 < inversiveDist r r' d ∧
      inversiveDist a b d - ε ≤ inversiveDist r r' d - k ^ 2 / T₀ ^ 2 ∧
      IsMomentOp r r' d
        (cutWeight k T₀ (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e)) M ∧
      IsNegligible (snum N) ∧
      K = (∑ s, L s ∘L M ∘L R s) + N := by
  obtain ⟨r, r', T₀, har, hbr, hr, hr', hrr', hT1, hT', hkT, hrate⟩ :=
    join_wave_parameters k a b d ha hb hd ε hε hεh
  obtain ⟨M, L, R, N, hM, hN, hfac⟩ :=
    join_wave_fixed_reduction k a b d r r' T₀ e p
      hr hr' har hbr hrr' hT1 hT' σ φ ψ hφ hψ K hK
  exact ⟨r, r', T₀, M, L, R, N,
    hr, hr', hrr', hT1, hkT, hrate, hM, hN, hfac⟩

theorem upper_join {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (k a b d : ℝ) (e p : ℕ) (hk : e = 0 ∨ k ≠ 0) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (σ : Fin p → ℂ) (φ : Fin p → X → ℝ → ℝ → ℂ) (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ) (K : X →L[ℂ] Y) (hK : HasWaveForm k d e p σ φ ψ K) (ε : ℝ)
    (hε : 0 < ε) (hεh : ε < inversiveDist a b d) :
    ∃ (u v : ℕ → ℝ) (A : ℝ), Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧ 0 < A ∧
      (∀ m n, snum K (m + n) ≤ u n + v m) ∧
      ∀ n, ∏ j ∈ Finset.range n, u j ≤
        A ^ n * ∏ j ∈ Finset.range n, Real.exp (-((inversiveDist a b d - ε) * (Nat.sqrt (j / p) : ℝ))) := by
  obtain ⟨r, r', T₀, M, L, R, N, hr, hr', hrr', hT1, hkT, hrate,
    hM, hN, hfac⟩ :=
    join_wave_moment_reduction k a b d e p hk hp ha hb hd
      σ φ ψ hφ hψ K hK ε hε hεh
  obtain ⟨hw, hw0, hw1⟩ := join_weight_bounds k T₀ e hT1
  obtain ⟨A, hA, hAM⟩ :=
    master_upper k T₀ r r' d 1 hr hr' hrr'
      (lt_of_lt_of_le zero_lt_one hT1) (le_refl 1)
      (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e)
      hw hw0 hw1 hkT M hM
  apply join_of_factorization (inversiveDist a b d - ε)
    p hp K M L R N A hN hA hfac
  intro n
  refine (hAM n).trans ?_
  apply mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA.le n)
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ih ?_ (Real.exp_pos _).le ?_
      · apply Real.exp_le_exp.mpr
        exact neg_le_neg
          (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (Nat.sqrt n)))
      · exact Finset.prod_nonneg fun j _ => (Real.exp_pos _).le

end MaxwellCapacity
