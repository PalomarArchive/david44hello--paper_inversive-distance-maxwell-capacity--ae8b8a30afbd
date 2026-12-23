/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.HighOp

/-! Mode sums under a change of the radius and under multiplication with `λ² = t² + k²`. -/

@[expose] public section

open Complex Filter Topology
open scoped ENNReal

namespace MaxwellCapacity

theorem modeSum_add (k r : ℝ) (hr : 0 < r) (c c' : HarmSeq) (t α : ℝ) :
    modeSum k r (c + c') t α = modeSum k r c t α + modeSum k r c' t α := by
  have hc : Summable (fun p : ℤ × ℕ => c p * modeAmp k r p.1 p.2 t α) :=
    (summable_modeSum k r t α hr c).of_norm
  have hc' : Summable (fun p : ℤ × ℕ => c' p * modeAmp k r p.1 p.2 t α) :=
    (summable_modeSum k r t α hr c').of_norm
  simpa only [modeSum, lp.coeFn_add, Pi.add_apply, add_mul] using hc.tsum_add hc'

theorem modeSum_smul (k r : ℝ) (z : ℂ) (c : HarmSeq) (t α : ℝ) : modeSum k r (z • c) t α = z * modeSum k r c t α := by
  unfold modeSum
  change (∑' p : ℤ × ℕ, (z * c p) * modeAmp k r p.1 p.2 t α) =
    z * (∑' p : ℤ × ℕ, c p * modeAmp k r p.1 p.2 t α)
  simp only [mul_assoc, tsum_mul_left]

private theorem modeShift_betaLM_radius (r r' : ℝ) (hr' : r' ≠ 0) (l m : ℕ) :
    betaLM r l m = (r / r') ^ l * betaLM r' l m := by
  unfold betaLM
  rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero l hr')]

private theorem modeShift_modeAmp_radius (k r r' : ℝ) (hr' : r' ≠ 0)
    (m : ℤ) (i : ℕ) (t α : ℝ) :
    modeAmp k r m i t α =
      (((r / r') ^ deg m i : ℝ) : ℂ) * modeAmp k r' m i t α := by
  unfold modeAmp
  rw [modeShift_betaLM_radius r r' hr' (deg m i) m.natAbs]
  simp only [Complex.ofReal_mul]
  ring

theorem exists_radius_change (k r r' : ℝ) (hr : 0 < r) (hr' : r ≤ r') :
    ∃ E : HarmSeq →L[ℂ] HarmSeq, ∀ c t α, modeSum k r c t α = modeSum k r' (E c) t α := by
  have hr'pos : 0 < r' := lt_of_lt_of_le hr hr'
  have hq0 : 0 ≤ r / r' := div_nonneg hr.le hr'pos.le
  have hq1 : r / r' ≤ 1 := by
    apply (div_le_iff₀ hr'pos).2
    simpa only [one_mul] using hr'
  have hpow : ∀ n : ℕ, (r / r') ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n hn =>
        rw [pow_succ]
        calc
          (r / r') ^ n * (r / r') ≤ 1 * (r / r') :=
            mul_le_mul_of_nonneg_right hn hq0
          _ ≤ 1 := by simpa only [one_mul] using hq1
  obtain ⟨E, _, hE⟩ :=
    exists_diagonal (fun p : ℤ × ℕ => (r / r') ^ deg p.1 p.2) 1
      (by
        intro p
        rw [abs_of_nonneg (pow_nonneg hq0 _)]
        exact hpow _)
  refine ⟨E, ?_⟩
  intro c t α
  unfold modeSum
  apply tsum_congr
  intro p
  rw [hE c p, modeShift_modeAmp_radius k r r' (ne_of_gt hr'pos) p.1 p.2 t α]
  ring

private theorem modeShift_betaLM_pos (r : ℝ) (hr : 0 < r) (l m : ℕ) :
    0 < betaLM r l m := by
  unfold betaLM
  have hn : 0 < (2 * l + 1) * (l - m).factorial * (l + m).factorial :=
    Nat.mul_pos
      (Nat.mul_pos (by omega) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  exact div_pos (pow_pos hr l) (Real.sqrt_pos.2 (by exact_mod_cast hn))

/-- The weight attached to raising the second index by two. -/
private noncomputable def modeShift_raiseWeight (r r' : ℝ) (m : ℤ) (i : ℕ) : ℝ :=
  betaLM r (deg m i) m.natAbs /
    betaLM r' (deg m (i + 2)) m.natAbs

private theorem modeShift_raise_amp (k r r' : ℝ) (hr' : 0 < r')
    (m : ℤ) (i : ℕ) (t α : ℝ) :
    (modeShift_raiseWeight r r' m i : ℂ) * modeAmp k r' m (i + 2) t α =
      ((t ^ 2 : ℝ) : ℂ) * modeAmp k r m i t α := by
  have hb : betaLM r' (deg m (i + 2)) m.natAbs ≠ 0 :=
    ne_of_gt (modeShift_betaLM_pos r' hr' _ _)
  have hw :
      modeShift_raiseWeight r r' m i *
        betaLM r' (deg m (i + 2)) m.natAbs =
      betaLM r (deg m i) m.natAbs := by
    unfold modeShift_raiseWeight
    exact div_mul_cancel₀ _ hb
  have hcoef :
      modeShift_raiseWeight r r' m i *
          (betaLM r' (deg m (i + 2)) m.natAbs *
            Real.sqrt (t ^ 2 + k ^ 2) ^ m.natAbs * t ^ (i + 2)) =
        t ^ 2 *
          (betaLM r (deg m i) m.natAbs *
            Real.sqrt (t ^ 2 + k ^ 2) ^ m.natAbs * t ^ i) := by
    rw [pow_add]
    calc
      _ = (modeShift_raiseWeight r r' m i *
            betaLM r' (deg m (i + 2)) m.natAbs) *
            Real.sqrt (t ^ 2 + k ^ 2) ^ m.natAbs * t ^ i * t ^ 2 := by
              ring
      _ = _ := by
        rw [hw]
        ring
  unfold modeAmp
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoef]
  simp only [Complex.ofReal_mul, mul_assoc]

/-- The unweighted shift, extended by zero in the first two positions. -/
private def modeShift_up (c : ℤ × ℕ → ℂ) (p : ℤ × ℕ) : ℂ :=
  if 2 ≤ p.2 then c (p.1, p.2 - 2) else 0

private theorem modeShift_up_mem (c : HarmSeq) :
    Memℓp (modeShift_up c) 2 := by
  classical
  have hfinite :
      ∀ s : Finset (ℤ × ℕ),
        ∑ p ∈ s, ‖c p‖ ^ 2 ≤ ∑' p : ℤ × ℕ, ‖c p‖ ^ 2 := by
    intro s
    have hc :=
      (memℓp_gen_iff'
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp c) s
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc
  have hbound :
      ∀ s : Finset (ℤ × ℕ),
        ∑ p ∈ s, ‖modeShift_up c p‖ ^ 2 ≤
          ∑' p : ℤ × ℕ, ‖c p‖ ^ 2 := by
    intro s
    let a : Finset (ℤ × ℕ) := s.filter fun p => 2 ≤ p.2
    let b : Finset (ℤ × ℕ) := a.image fun p => (p.1, p.2 - 2)
    have hinj :
        ∀ p ∈ a, ∀ q ∈ a,
          (p.1, p.2 - 2) = (q.1, q.2 - 2) → p = q := by
      intro p hp q hq hpq
      have hp2 : 2 ≤ p.2 := (Finset.mem_filter.mp hp).2
      have hq2 : 2 ≤ q.2 := (Finset.mem_filter.mp hq).2
      have hfst := congrArg (fun z : ℤ × ℕ => z.1) hpq
      have hsnd := congrArg (fun z : ℤ × ℕ => z.2) hpq
      apply Prod.ext
      · exact hfst
      · dsimp only at hsnd
        omega
    calc
      ∑ p ∈ s, ‖modeShift_up c p‖ ^ 2 =
          ∑ p ∈ a, ‖c (p.1, p.2 - 2)‖ ^ 2 := by
        dsimp only [a]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hj : 2 ≤ p.2 <;> simp [modeShift_up, hj]
      _ = ∑ p ∈ b, ‖c p‖ ^ 2 := by
        dsimp only [b]
        rw [Finset.sum_image hinj]
      _ ≤ ∑' p : ℤ × ℕ, ‖c p‖ ^ 2 := hfinite b
  apply memℓp_gen' (C := ∑' p : ℤ × ℕ, ‖c p‖ ^ 2)
  intro s
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbound s

private theorem modeShift_up_tsum (c : HarmSeq) :
    (∑' p : ℤ × ℕ, ‖modeShift_up c p‖ ^ 2) =
      ∑' p : ℤ × ℕ, ‖c p‖ ^ 2 := by
  classical
  let σ : ℤ × ℕ → ℤ × ℕ := fun p => (p.1, p.2 + 2)
  have hσ : Function.Injective σ := by
    rintro ⟨m, i⟩ ⟨m', i'⟩ h
    have hm : m = m' := congrArg Prod.fst h
    have hi : i + 2 = i' + 2 := congrArg Prod.snd h
    exact Prod.ext hm (by omega)
  have hsupport :
      Function.support (fun p : ℤ × ℕ => ‖modeShift_up c p‖ ^ 2) ⊆
        Set.range σ := by
    intro p hp
    by_cases hj : 2 ≤ p.2
    · refine ⟨(p.1, p.2 - 2), ?_⟩
      change (p.1, p.2 - 2 + 2) = p
      apply Prod.ext
      · rfl
      · dsimp only
        omega
    · exfalso
      apply hp
      simp [modeShift_up, hj]
  calc
    (∑' p : ℤ × ℕ, ‖modeShift_up c p‖ ^ 2) =
        ∑' p : ℤ × ℕ, ‖modeShift_up c (σ p)‖ ^ 2 :=
      (hσ.tsum_eq hsupport).symm
    _ = ∑' p : ℤ × ℕ, ‖c p‖ ^ 2 := by
      apply tsum_congr
      rintro ⟨m, i⟩
      dsimp only [σ, modeShift_up]
      rw [if_pos (by omega : 2 ≤ i + 2)]
      have hi : i + 2 - 2 = i := by omega
      rw [hi]

private theorem modeShift_up_norm (c : HarmSeq) :
    ‖(⟨modeShift_up c, modeShift_up_mem c⟩ : HarmSeq)‖ = ‖c‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  calc
    ‖(⟨modeShift_up c, modeShift_up_mem c⟩ : HarmSeq)‖ =
        (∑' p : ℤ × ℕ, ‖modeShift_up c p‖ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using
        (lp.norm_eq_tsum_rpow hp
          (⟨modeShift_up c, modeShift_up_mem c⟩ : HarmSeq))
    _ = (∑' p : ℤ × ℕ, ‖c p‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      simp only [Real.rpow_two]
      rw [modeShift_up_tsum c]
    _ = ‖c‖ := by
      symm
      simpa only [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow hp c

private theorem modeShift_exists_up :
    ∃ S : HarmSeq →L[ℂ] HarmSeq,
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        S c (m, j) = if 2 ≤ j then c (m, j - 2) else 0 := by
  let L : HarmSeq →ₗ[ℂ] HarmSeq :=
    { toFun := fun c => ⟨modeShift_up c, modeShift_up_mem c⟩
      map_add' := by
        intro c d
        apply lp.ext
        funext p
        change modeShift_up (c + d) p =
          modeShift_up c p + modeShift_up d p
        by_cases hj : 2 ≤ p.2 <;> simp [modeShift_up, hj]
      map_smul' := by
        intro z c
        apply lp.ext
        funext p
        change modeShift_up (z • c) p = z • modeShift_up c p
        by_cases hj : 2 ≤ p.2 <;> simp [modeShift_up, hj] }
  have hL : ∀ c : HarmSeq, ‖L c‖ ≤ 1 * ‖c‖ := by
    intro c
    change ‖(⟨modeShift_up c, modeShift_up_mem c⟩ : HarmSeq)‖ ≤ 1 * ‖c‖
    simpa only [modeShift_up_norm, one_mul] using (le_refl ‖c‖)
  let S : HarmSeq →L[ℂ] HarmSeq := L.mkContinuous 1 hL
  refine ⟨S, ?_⟩
  intro c m j
  rfl

/-- A quadratic factor times a decaying geometric sequence has a global upper bound. -/
private theorem modeShift_pow_poly_bounded (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 2) ^ 2 * q ^ n ≤ C := by
  have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 hq0 hq1
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1
  have ht :
      Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2 * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    have h' :
        Tendsto
          (fun n : ℕ =>
            (n : ℝ) ^ 2 * q ^ n +
              (4 * ((n : ℝ) ^ 1 * q ^ n) + 4 * ((n : ℝ) ^ 0 * q ^ n)))
          atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, add_zero] using
        h2.add ((h1.const_mul (4 : ℝ)).add (h0.const_mul (4 : ℝ)))
    exact h'.congr' (Filter.Eventually.of_forall (fun n => by ring))
  obtain ⟨C, hC⟩ := ht.isBoundedUnder_le.bddAbove_range
  refine ⟨C, ?_⟩
  intro n
  exact hC ⟨n, rfl⟩

private theorem modeShift_betaLM_explicit (s : ℝ) (i a : ℕ) :
    betaLM s (i + a) a =
      s ^ (i + a) /
        Real.sqrt (((2 * (i + a) + 1) * i.factorial *
          (i + 2 * a).factorial : ℕ) : ℝ) := by
  unfold betaLM
  rw [Nat.add_sub_cancel]
  have h : i + a + a = i + 2 * a := by omega
  rw [h]

/-- A deliberately loose natural-number estimate for the factorial increment. -/
private theorem modeShift_factorial_bound (i a : ℕ) :
    (2 * (i + 2 + a) + 1) * (i + 2).factorial *
        (i + 2 + 2 * a).factorial ≤
      (12 * (i + a + 2) ^ 2) ^ 2 *
        ((2 * (i + a) + 1) * i.factorial * (i + 2 * a).factorial) := by
  have hhead :
      2 * (i + 2 + a) + 1 ≤ 9 * (2 * (i + a) + 1) := by
    omega
  have hlow :
      (i + 2) * (i + 1) ≤
        (2 * (i + a + 2)) * (2 * (i + a + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhigh :
      (i + 2 * a + 2) * (i + 2 * a + 1) ≤
        (2 * (i + a + 2)) * (2 * (i + a + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hfi :
      (i + 2).factorial = (i + 2) * (i + 1) * i.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ] <;> ring
  have hfj :
      (i + 2 + 2 * a).factorial =
        (i + 2 * a + 2) * (i + 2 * a + 1) * (i + 2 * a).factorial := by
    have he : i + 2 + 2 * a = (i + 2 * a) + 2 := by omega
    rw [he, Nat.factorial_succ, Nat.factorial_succ] <;> ring
  rw [hfi, hfj]
  calc
    _ ≤ (9 * (2 * (i + a) + 1)) *
          (((2 * (i + a + 2)) * (2 * (i + a + 2))) * i.factorial) *
          (((2 * (i + a + 2)) * (2 * (i + a + 2))) *
            (i + 2 * a).factorial) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul hhead
          (Nat.mul_le_mul hlow (le_refl i.factorial)))
        (Nat.mul_le_mul hhigh (le_refl (i + 2 * a).factorial))
    _ = _ := by ring

private theorem modeShift_sqrt_factorial_bound (i a : ℕ) :
    Real.sqrt (((2 * (i + 2 + a) + 1) * (i + 2).factorial *
        (i + 2 + 2 * a).factorial : ℕ) : ℝ) ≤
      (12 * ((i + a + 2 : ℕ) : ℝ) ^ 2) *
        Real.sqrt (((2 * (i + a) + 1) * i.factorial *
          (i + 2 * a).factorial : ℕ) : ℝ) := by
  have hsq :
      (((2 * (i + 2 + a) + 1) * (i + 2).factorial *
          (i + 2 + 2 * a).factorial : ℕ) : ℝ) ≤
        (12 * ((i + a + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
          (((2 * (i + a) + 1) * i.factorial *
            (i + 2 * a).factorial : ℕ) : ℝ) := by
    exact_mod_cast (modeShift_factorial_bound i a)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact hsq

private theorem modeShift_betaLM_ratio_bound (s : ℝ) (hs : 0 < s) (i a : ℕ) :
    betaLM s (i + a) a / betaLM s (i + 2 + a) a ≤
      (12 / s ^ 2) * ((i + a + 2 : ℕ) : ℝ) ^ 2 := by
  let A : ℝ :=
    Real.sqrt (((2 * (i + a) + 1) * i.factorial *
      (i + 2 * a).factorial : ℕ) : ℝ)
  let B : ℝ :=
    Real.sqrt (((2 * (i + 2 + a) + 1) * (i + 2).factorial *
      (i + 2 + 2 * a).factorial : ℕ) : ℝ)
  have hden (j : ℕ) :
      0 < Real.sqrt (((2 * (j + a) + 1) * j.factorial *
        (j + 2 * a).factorial : ℕ) : ℝ) := by
    have hn :
        0 < (2 * (j + a) + 1) * j.factorial * (j + 2 * a).factorial :=
      Nat.mul_pos
        (Nat.mul_pos (by omega) (Nat.factorial_pos _))
        (Nat.factorial_pos _)
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hA : 0 < A := hden i
  have hB : 0 < B := hden (i + 2)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hp0 : s ^ (i + a) ≠ 0 := pow_ne_zero _ hs0
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hratio :
      betaLM s (i + a) a / betaLM s (i + 2 + a) a =
        B / (s ^ 2 * A) := by
    rw [modeShift_betaLM_explicit s i a,
      modeShift_betaLM_explicit s (i + 2) a]
    change (s ^ (i + a) / A) / (s ^ (i + 2 + a) / B) =
      B / (s ^ 2 * A)
    have he : i + 2 + a = (i + a) + 2 := by omega
    rw [he, pow_add s (i + a) 2]
    field_simp [hs0, hp0, hA0, hB0] <;> ring
  rw [hratio]
  apply (div_le_iff₀ (mul_pos (pow_pos hs 2) hA)).2
  calc
    B ≤ (12 * ((i + a + 2 : ℕ) : ℝ) ^ 2) * A :=
      modeShift_sqrt_factorial_bound i a
    _ = ((12 / s ^ 2) * ((i + a + 2 : ℕ) : ℝ) ^ 2) *
        (s ^ 2 * A) := by
      field_simp [hs0] <;> ring

/-- Remaining algebraic estimate for the factorial ratio in the raising weight. -/
private theorem modeShift_raiseWeight_polyBound (r r' : ℝ)
    (hr : 0 < r) (hr' : r < r') (m : ℤ) (i : ℕ) :
    |modeShift_raiseWeight r r' m i| ≤
      (12 / r' ^ 2) *
        (((deg m i : ℝ) + 2) ^ 2 * (r / r') ^ deg m i) := by
  have hr'pos : 0 < r' := lt_trans hr hr'
  have hq0 : 0 ≤ r / r' := div_nonneg hr.le hr'pos.le
  have hw0 : 0 ≤ modeShift_raiseWeight r r' m i := by
    unfold modeShift_raiseWeight
    exact div_nonneg
      (modeShift_betaLM_pos r hr _ _).le
      (modeShift_betaLM_pos r' hr'pos _ _).le
  have hbnd :
      betaLM r' (deg m i) m.natAbs /
          betaLM r' (deg m (i + 2)) m.natAbs ≤
        (12 / r' ^ 2) * ((deg m i : ℝ) + 2) ^ 2 := by
    simpa only [deg, Nat.cast_add, Nat.cast_ofNat] using
      modeShift_betaLM_ratio_bound r' hr'pos i m.natAbs
  rw [abs_of_nonneg hw0]
  unfold modeShift_raiseWeight
  rw [modeShift_betaLM_radius r r' (ne_of_gt hr'pos) (deg m i) m.natAbs,
    mul_div_assoc]
  calc
    _ ≤ (r / r') ^ deg m i *
        ((12 / r' ^ 2) * ((deg m i : ℝ) + 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hbnd (pow_nonneg hq0 _)
    _ = _ := by ring

/-- The raising weights are uniformly bounded. -/
private theorem modeShift_raiseWeight_bounded (r r' : ℝ)
    (hr : 0 < r) (hr' : r < r') :
    ∃ C : ℝ, ∀ p : ℤ × ℕ, |modeShift_raiseWeight r r' p.1 p.2| ≤ C := by
  have hr'pos : 0 < r' := lt_trans hr hr'
  have hq0 : 0 ≤ r / r' := div_nonneg hr.le hr'pos.le
  have hq1 : r / r' < 1 := by
    apply (div_lt_iff₀ hr'pos).2
    simpa only [one_mul] using hr'
  obtain ⟨C, hC⟩ := modeShift_pow_poly_bounded (r / r') hq0 hq1
  have hcoef : 0 ≤ 12 / r' ^ 2 :=
    div_nonneg (by norm_num) (sq_nonneg r')
  refine ⟨(12 / r' ^ 2) * C, ?_⟩
  intro p
  exact (modeShift_raiseWeight_polyBound r r' hr hr' p.1 p.2).trans
    (mul_le_mul_of_nonneg_left (hC (deg p.1 p.2)) hcoef)

/-- A bounded diagonal multiplier followed by the unweighted shift. -/
private theorem modeShift_exists_raise (r r' : ℝ) (hr : 0 < r) (hr' : r < r') :
    ∃ R : HarmSeq →L[ℂ] HarmSeq,
      ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
        R c (m, j) =
          if 2 ≤ j then
            (modeShift_raiseWeight r r' m (j - 2) : ℂ) * c (m, j - 2)
          else 0 := by
  obtain ⟨C, hC⟩ := modeShift_raiseWeight_bounded r r' hr hr'
  obtain ⟨D, _, hD⟩ :=
    exists_diagonal
      (fun p : ℤ × ℕ => modeShift_raiseWeight r r' p.1 p.2) C hC
  obtain ⟨S, hS⟩ := modeShift_exists_up
  refine ⟨S ∘L D, ?_⟩
  intro c m j
  change S (D c) (m, j) = _
  rw [hS (D c) m j]
  split_ifs with hj
  · exact hD c (m, j - 2)
  · rfl

private theorem modeShift_raise_modeSum (k r r' : ℝ) (hr' : 0 < r')
    (R : HarmSeq →L[ℂ] HarmSeq)
    (hR : ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
      R c (m, j) =
        if 2 ≤ j then
          (modeShift_raiseWeight r r' m (j - 2) : ℂ) * c (m, j - 2)
        else 0)
    (c : HarmSeq) (t α : ℝ) :
    modeSum k r' (R c) t α = ((t ^ 2 : ℝ) : ℂ) * modeSum k r c t α := by
  classical
  let σ : ℤ × ℕ → ℤ × ℕ := fun p => (p.1, p.2 + 2)
  have hσ : Function.Injective σ := by
    rintro ⟨m, i⟩ ⟨m', i'⟩ h
    have hm : m = m' := congrArg Prod.fst h
    have hi : i + 2 = i' + 2 := congrArg Prod.snd h
    exact Prod.ext hm (by omega)
  have hzero :
      ∀ p ∉ Set.range σ,
        R c p * modeAmp k r' p.1 p.2 t α = 0 := by
    rintro ⟨m, j⟩ hp
    have hj : ¬ 2 ≤ j := by
      intro hj
      apply hp
      refine ⟨(m, j - 2), ?_⟩
      change (m, j - 2 + 2) = (m, j)
      exact Prod.ext rfl (by omega)
    rw [hR c m j, if_neg hj, zero_mul]
  have hsupport :
      Function.support
          (fun p : ℤ × ℕ => R c p * modeAmp k r' p.1 p.2 t α) ⊆
        Set.range σ := by
    intro p hp
    by_contra hp'
    exact hp (hzero p hp')
  calc
    modeSum k r' (R c) t α =
        ∑' p : ℤ × ℕ,
          R c (σ p) * modeAmp k r' (σ p).1 (σ p).2 t α := by
      unfold modeSum
      exact (hσ.tsum_eq hsupport).symm
    _ = ∑' p : ℤ × ℕ,
          ((t ^ 2 : ℝ) : ℂ) * (c p * modeAmp k r p.1 p.2 t α) := by
      apply tsum_congr
      rintro ⟨m, i⟩
      dsimp only [σ]
      rw [hR c m (i + 2), if_pos (by omega : 2 ≤ i + 2)]
      have hi : i + 2 - 2 = i := by omega
      simp only [hi]
      calc
        ((modeShift_raiseWeight r r' m i : ℂ) * c (m, i)) *
            modeAmp k r' m (i + 2) t α =
          c (m, i) *
            ((modeShift_raiseWeight r r' m i : ℂ) *
              modeAmp k r' m (i + 2) t α) := by
                ring
        _ = c (m, i) * (((t ^ 2 : ℝ) : ℂ) * modeAmp k r m i t α) := by
          rw [modeShift_raise_amp k r r' hr' m i t α]
        _ = ((t ^ 2 : ℝ) : ℂ) * (c (m, i) * modeAmp k r m i t α) := by
          ring
    _ = ((t ^ 2 : ℝ) : ℂ) * modeSum k r c t α := by
      simp only [modeSum, tsum_mul_left]

theorem exists_lamSq_shift (k r r' : ℝ) (hr : 0 < r) (hr' : r < r') :
    ∃ E : HarmSeq →L[ℂ] HarmSeq, ∀ c t α, 0 < t → ((t ^ 2 + k ^ 2 : ℝ) : ℂ) * modeSum k r c t α = modeSum k r' (E c) t α := by
  have hr'pos : 0 < r' := lt_trans hr hr'
  obtain ⟨R, hR⟩ := modeShift_exists_raise r r' hr hr'
  obtain ⟨D, hD⟩ := exists_radius_change k r r' hr hr'.le
  refine ⟨R + ((k ^ 2 : ℝ) : ℂ) • D, ?_⟩
  intro c t α _ht
  change ((t ^ 2 + k ^ 2 : ℝ) : ℂ) * modeSum k r c t α =
    modeSum k r' (R c + ((k ^ 2 : ℝ) : ℂ) • D c) t α
  rw [modeSum_add k r' hr'pos, modeSum_smul,
    modeShift_raise_modeSum k r r' hr'pos R hR c t α, ← hD c t α]
  simp only [Complex.ofReal_add, add_mul]

end MaxwellCapacity
