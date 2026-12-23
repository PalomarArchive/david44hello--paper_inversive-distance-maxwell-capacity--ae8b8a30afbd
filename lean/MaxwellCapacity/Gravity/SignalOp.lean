/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.MobMap
public import MaxwellCapacity.Harmonics.MoebiusReal
public import MaxwellCapacity.Harmonics.TwoCenter

/-! The coefficients of the normal acceleration of a point mass, as a bounded operator that is invertible up to one dimension. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace MaxwellCapacity

/-! ### Square-summable sequences and operators on them -/

private theorem sigop_memlp {f : ℕ → ℝ} (hf : Summable fun j => f j ^ 2) : Memℓp f 2 := by
  refine memℓp_gen ?_
  simpa using hf

private theorem sigop_hasSum_inner (x y : Seq2) : HasSum (fun j => x j * y j) ⟪x, y⟫_ℝ := by
  have h1 := lp.hasSum_inner (𝕜 := ℝ) x y
  refine h1.congr_fun fun j => ?_
  simp [mul_comm]

private theorem sigop_summable_sq (x : Seq2) : Summable fun j => x j ^ 2 := by
  simpa [sq] using (sigop_hasSum_inner x x).summable

private theorem sigop_norm_sq (x : Seq2) : ‖x‖ ^ 2 = ∑' j, x j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (sigop_hasSum_inner x x).tsum_eq]
  exact tsum_congr fun j => (sq _).symm

private theorem sigop_single_inner (i : ℕ) (x : Seq2) : ⟪(lp.single 2 i (1 : ℝ) : Seq2), x⟫_ℝ = x i := by
  rw [lp.inner_single_left]
  simp

private theorem sigop_exists_op (f : Seq2 → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ x y j, f (x + y) j = f x j + f y j) (hsmul : ∀ (c : ℝ) x j, f (c • x) j = c * f x j)
    (hf : ∀ x, (Summable fun j => f x j ^ 2) ∧ ∑' j, f x j ^ 2 ≤ C * ‖x‖ ^ 2) :
    ∃ D : Seq2 →L[ℝ] Seq2, ∀ x j, D x j = f x j := by
  let L : Seq2 →ₗ[ℝ] Seq2 :=
    { toFun := fun x => ⟨f x, sigop_memlp (hf x).1⟩
      map_add' := fun x y => by ext j; exact hadd x y j
      map_smul' := fun c x => by ext j; exact hsmul c x j }
  refine ⟨L.mkContinuous (√C) fun x => ?_, fun x j => rfl⟩
  have h1 : ‖L x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
    rw [sigop_norm_sq]
    exact (hf x).2
  have h2 : √C * ‖x‖ = √(C * ‖x‖ ^ 2) := by
    rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg x)]
  rw [h2]
  exact Real.le_sqrt_of_sq_le h1

private theorem sigop_exists_diag (c : ℕ → ℝ) (C : ℝ) (hc : ∀ j, |c j| ≤ C) :
    ∃ D : Seq2 →L[ℝ] Seq2, ∀ x j, D x j = c j * x j := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hle : ∀ (x : Seq2) (j : ℕ), (c j * x j) ^ 2 ≤ C ^ 2 * x j ^ 2 := by
    intro x j
    rw [mul_pow]
    have h1 : c j ^ 2 ≤ C ^ 2 := sq_le_sq.2 (by rw [abs_of_nonneg hC]; exact hc j)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine sigop_exists_op (fun x j => c j * x j) (C ^ 2) (sq_nonneg _) ?_ ?_ fun x => ?_
  · intro x y j
    simp [mul_add]
  · intro a x j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have h1 := (sigop_summable_sq x).mul_left (C ^ 2)
    have h2 := Summable.of_nonneg_of_le (fun j => sq_nonneg _) (hle x) h1
    refine ⟨h2, (h2.tsum_le_tsum (hle x) h1).trans_eq ?_⟩
    rw [tsum_mul_left, sigop_norm_sq]

private theorem sigop_lam_pos (j : ℕ) : 0 < √(2 * (Nat.sqrt j : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)

private theorem sigop_lam_sq (j : ℕ) : √(2 * (Nat.sqrt j : ℝ) + 1) ^ 2 = 2 * (Nat.sqrt j : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

private theorem sigop_exists_inv :
    ∃ L : Seq2 →L[ℝ] Seq2, ∀ x j, L x j = (√(2 * (Nat.sqrt j : ℝ) + 1))⁻¹ * x j := by
  refine sigop_exists_diag _ 1 fun j => ?_
  rw [abs_of_pos (inv_pos.2 (sigop_lam_pos j))]
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
  have : (0 : ℝ) ≤ Nat.sqrt j := Nat.cast_nonneg _
  linarith

/-- The conjugate of the involution with the roots of `2 l + 1`. -/
private theorem sigop_exists_T {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {V : Seq2 →L[ℝ] Seq2} (hV : IsRealMoebius s V)
    {L : Seq2 →L[ℝ] Seq2} (hL : ∀ x j, L x j = (√(2 * (Nat.sqrt j : ℝ) + 1))⁻¹ * x j) :
    ∃ T : Seq2 →L[ℝ] Seq2, (∀ x j, T x j = √(2 * (Nat.sqrt j : ℝ) + 1) * V (L x) j) ∧ ∀ x, T (T x) = x := by
  have hLsq : ∀ (x : Seq2) (j : ℕ), (2 * (Nat.sqrt j : ℝ) + 1) * L x j ^ 2 = x j ^ 2 := by
    intro x j
    rw [hL, mul_pow, inv_pow, sigop_lam_sq]
    have : (2 * (Nat.sqrt j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  obtain ⟨T, hT⟩ := sigop_exists_op (fun x j => √(2 * (Nat.sqrt j : ℝ) + 1) * V (L x) j) ((1 + s) / (1 - s))
    (div_nonneg (by linarith) (by linarith))
    (by intro x y j; simp [mul_add]) (by intro c x j; simp; ring) (by
      intro x
      have h1 : Summable fun j : ℕ => (2 * (Nat.sqrt j : ℝ) + 1) * L x j ^ 2 := by
        simp only [hLsq]
        exact sigop_summable_sq x
      have h2 := hV.degree_le hs hs1 (L x) h1
      simp only [hLsq] at h2
      rw [← sigop_norm_sq] at h2
      simp only [mul_pow, sigop_lam_sq]
      exact h2)
  refine ⟨T, hT, fun x => ?_⟩
  have h1 : L (T x) = V (L x) := by
    ext j
    rw [hL, hT, inv_mul_cancel_left₀ (sigop_lam_pos j).ne']
  ext j
  rw [hT, h1, hV.involutive hs hs1, hL, mul_inv_cancel_left₀ (sigop_lam_pos j).ne']

/-! ### Bounds of the harmonics -/

private theorem sigop_sharm_sq_le (j : ℕ) (x : Space3) :
    sharm j x ^ 2 ≤ (2 * (Nat.sqrt j : ℝ) + 1) * ‖x‖ ^ (2 * Nat.sqrt j) := by
  rw [← sum_sq_sharm]
  exact Finset.single_le_sum (f := fun j => sharm j x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_Ico.2 ⟨Nat.sqrt_le' j, Nat.lt_succ_sqrt' j⟩)

private theorem sigop_abs_sharm_le (j : ℕ) (x : Space3) (hx : ‖x‖ ≤ 1) :
    |sharm j x| ≤ √(2 * (Nat.sqrt j : ℝ) + 1) := by
  refine Real.abs_le_sqrt ((sigop_sharm_sq_le j x).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

private theorem sigop_summable_exp {h : ℝ} (hh : 0 < h) :
    Summable fun j : ℕ => (2 * (Nat.sqrt j : ℝ) + 1) * Real.exp (-(h * Nat.sqrt j)) := by
  have hsum : Summable fun j : ℕ => (240 * Real.exp h / h ^ 5) * (1 / ((j : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
  have hj : (j : ℝ) + 1 ≤ ((Nat.sqrt j : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' j
  have hl : (0 : ℝ) ≤ Nat.sqrt j := Nat.cast_nonneg _
  generalize (Nat.sqrt j : ℝ) = l at hj hl ⊢
  have h1 : (h * (l + 1)) ^ 5 / 120 ≤ Real.exp (h * (l + 1)) := by
    have h3 := Real.pow_div_factorial_le_exp (h * (l + 1)) (by positivity) 5
    have h4 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rwa [h4] at h3
  have h2 : Real.exp (-(h * l)) = Real.exp h / Real.exp (h * (l + 1)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc (2 * l + 1) * Real.exp (-(h * l))
      ≤ (2 * (l + 1)) * (Real.exp h / ((h * (l + 1)) ^ 5 / 120)) := by
        rw [h2]
        gcongr
        linarith
    _ = 240 * Real.exp h / h ^ 5 * (1 / ((l + 1) ^ 2) ^ 2) := by
        field_simp
        ring
    _ ≤ 240 * Real.exp h / h ^ 5 * (1 / ((j : ℝ) + 1) ^ 2) := by gcongr

private theorem sigop_exists_point (y : Space3) (hy : ‖y‖ < 1) :
    ∃ x : Seq2, ∀ j, x j = sharm j y / √(2 * (Nat.sqrt j : ℝ) + 1) := by
  have hy0 := norm_nonneg y
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ : ∃ ρ : ℝ, ‖y‖ ≤ ρ ∧ 0 < ρ ∧ ρ < 1 :=
    ⟨(‖y‖ + 1) / 2, by linarith, by linarith, by linarith⟩
  have hlog : 0 < -(2 * Real.log ρ) := by
    have := Real.log_neg hρ0 hρ1
    linarith
  have hsum : Summable fun j : ℕ => (sharm j y / √(2 * (Nat.sqrt j : ℝ) + 1)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (sigop_summable_exp hlog)
    have h1 : Real.exp (-(-(2 * Real.log ρ) * Nat.sqrt j)) = ρ ^ (2 * Nat.sqrt j) := by
      have h2 : -(-(2 * Real.log ρ) * Nat.sqrt j) = ((2 * Nat.sqrt j : ℕ) : ℝ) * Real.log ρ := by
        push_cast
        ring
      rw [h2, Real.exp_nat_mul, Real.exp_log hρ0]
    have hl : (1 : ℝ) ≤ 2 * (Nat.sqrt j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Nat.sqrt j := Nat.cast_nonneg _
      linarith
    rw [div_pow, sigop_lam_sq, h1]
    calc sharm j y ^ 2 / (2 * (Nat.sqrt j : ℝ) + 1) ≤ sharm j y ^ 2 := div_le_self (sq_nonneg _) hl
      _ ≤ (2 * (Nat.sqrt j : ℝ) + 1) * ‖y‖ ^ (2 * Nat.sqrt j) := sigop_sharm_sq_le j y
      _ ≤ (2 * (Nat.sqrt j : ℝ) + 1) * ρ ^ (2 * Nat.sqrt j) := by gcongr
  exact ⟨⟨_, sigop_memlp hsum⟩, fun _ => rfl⟩

/-! ### The formula for one row -/

private theorem sigop_exp_lt_one {θ : ℝ} (hθ : 0 < θ) : Real.exp (-θ) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

/-- One row of the two-center matrix, applied to the harmonics of a point of the open ball. -/
private theorem sigop_interior (a b d θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) {Va Vb : Seq2 →L[ℝ] Seq2}
    (hVa : IsRealMoebius (Real.exp (-θa)) Va) (hVb : IsRealMoebius (Real.exp (-θb)) Vb) (i : ℕ)
    (y : Space3) (hy : ‖y‖ < 1) :
    ∑' j : ℕ, twoCenter b a d i j * sharm j y =
      (-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) / √(2 * (Nat.sqrt i : ℝ) + 1) *
        ∑' k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * (Real.exp (-((θa + θb) * Nat.sqrt k)) *
          (mobFactor (Real.exp (-θa)) y * sharm k (mob (Real.exp (-θa)) y)) / √(2 * (Nat.sqrt k : ℝ) + 1)) := by
  have hs0 : 0 < Real.exp (-θa) := Real.exp_pos _
  have hs1 : Real.exp (-θa) < 1 := sigop_exp_lt_one hθa
  obtain ⟨D, hD⟩ := sigop_exists_diag (fun k => Real.exp (-((θa + θb) * Nat.sqrt k))) 1 (fun k => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity))
  obtain ⟨x, hx⟩ := sigop_exists_point y hy
  obtain ⟨x', hx'⟩ := sigop_exists_point (mob (Real.exp (-θa)) y) (norm_mob_lt hs0 hs1 y hy)
  have hV := hVa.apply_point hs0 hs1 y hy x x' hx hx'
  have hent : ∀ j : ℕ, ∑' k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * Real.exp (-((θa + θb) * Nat.sqrt k)) *
      Va (lp.single 2 j (1 : ℝ)) k = Va (D (Vb (lp.single 2 i (1 : ℝ)))) j := by
    intro j
    rw [← sigop_single_inner j (Va (D (Vb (lp.single 2 i (1 : ℝ))))), ← hVa.symm hs0 hs1, real_inner_comm,
      ← (sigop_hasSum_inner _ _).tsum_eq]
    exact tsum_congr fun k => by rw [hD]; ring
  calc ∑' j : ℕ, twoCenter b a d i j * sharm j y
      = ∑' j : ℕ, (-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) / √(2 * (Nat.sqrt i : ℝ) + 1) *
          (Va (D (Vb (lp.single 2 i (1 : ℝ)))) j * x j) := by
        refine tsum_congr fun j => ?_
        rw [IsRealMoebius.twoCenter_eq a b d θa θb ha hb hθa hθb hd hs hVa hVb i j, hent j, hx j]
        ring
    _ = (-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) / √(2 * (Nat.sqrt i : ℝ) + 1) *
          ⟪D (Vb (lp.single 2 i (1 : ℝ))), mobFactor (Real.exp (-θa)) y • x'⟫_ℝ := by
        rw [tsum_mul_left, (sigop_hasSum_inner _ _).tsum_eq, hVa.symm hs0 hs1, hV]
    _ = _ := by
        rw [← (sigop_hasSum_inner _ _).tsum_eq]
        congr 1
        refine tsum_congr fun k => ?_
        rw [hD, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx']
        ring

private theorem sigop_tendsto_smul (y : Space3) : Tendsto (fun r : ℝ => r • y) (𝓝[<] 1) (𝓝 y) := by
  have h1 : Continuous fun r : ℝ => r • y := by fun_prop
  have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simpa only [one_smul] using h2

private theorem sigop_norm_smul_lt {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {y : Space3} (hy : ‖y‖ ≤ 1) : ‖r • y‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
  exact (mul_le_of_le_one_right hr.1.le hy).trans_lt hr.2

/-- The transformed side is continuous up to the boundary along the radius. -/
private theorem sigop_tendsto_right (s h : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hh : 0 < h) (t : Seq2) (y : Space3)
    (hy : ‖y‖ ≤ 1) :
    Tendsto (fun r : ℝ => ∑' k : ℕ, t k * (Real.exp (-(h * Nat.sqrt k)) *
        (mobFactor s (r • y) * sharm k (mob s (r • y))) / √(2 * (Nat.sqrt k : ℝ) + 1))) (𝓝[<] 1)
      (𝓝 (∑' k : ℕ, t k * (Real.exp (-(h * Nat.sqrt k)) *
        (mobFactor s y * sharm k (mob s y)) / √(2 * (Nat.sqrt k : ℝ) + 1)))) := by
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hyW : Tendsto (fun r : ℝ => r • y) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨sigop_tendsto_smul y, ?_⟩
    filter_upwards [hIoo] with r hr
    exact mem_closedBall_zero_iff.2 (sigop_norm_smul_lt hr hy).le
  have hymem : y ∈ Metric.closedBall (0 : Space3) 1 := mem_closedBall_zero_iff.2 hy
  have hc : Tendsto (fun r : ℝ => mobFactor s (r • y)) (𝓝[<] 1) (𝓝 (mobFactor s y)) :=
    (continuousOn_mobFactor hs0 hs1 y hymem).tendsto.comp hyW
  have hm : Tendsto (fun r : ℝ => mob s (r • y)) (𝓝[<] 1) (𝓝 (mob s y)) :=
    (continuousOn_mob hs0 hs1 y hymem).tendsto.comp hyW
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => ‖t‖ * √((1 + s) / (1 - s)) * ((2 * (Nat.sqrt k : ℝ) + 1) * Real.exp (-(h * Nat.sqrt k))))
    ((sigop_summable_exp hh).mul_left _) (fun k => ?_) ?_
  · exact (((hc.mul (((continuous_sharm k).tendsto _).comp hm)).const_mul _).div_const _).const_mul _
  · filter_upwards [hIoo] with r hr k
    have hr1 : ‖r • y‖ ≤ 1 := (sigop_norm_smul_lt hr hy).le
    have hb := mobFactor_bounds hs0 hs1 (r • y) hr1
    have hf0 : 0 ≤ mobFactor s (r • y) := (Real.sqrt_nonneg _).trans hb.1
    have ht : |t k| ≤ ‖t‖ := lp.norm_apply_le_norm two_ne_zero t k
    have hsh := sigop_abs_sharm_le k _ (norm_mob_le hs0 hs1 (r • y) hr1)
    have hlam := sigop_lam_pos k
    have hl : (1 : ℝ) ≤ 2 * (Nat.sqrt k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Nat.sqrt k := Nat.cast_nonneg _
      linarith
    have hq : |sharm k (mob s (r • y))| / √(2 * (Nat.sqrt k : ℝ) + 1) ≤ 2 * (Nat.sqrt k : ℝ) + 1 :=
      ((div_le_one hlam).2 hsh).trans hl
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hf0,
      abs_of_pos hlam]
    calc |t k| * (Real.exp (-(h * Nat.sqrt k)) * (mobFactor s (r • y) * |sharm k (mob s (r • y))|) /
          √(2 * (Nat.sqrt k : ℝ) + 1))
        = |t k| * mobFactor s (r • y) * ((|sharm k (mob s (r • y))| / √(2 * (Nat.sqrt k : ℝ) + 1)) *
            Real.exp (-(h * Nat.sqrt k))) := by ring
      _ ≤ ‖t‖ * √((1 + s) / (1 - s)) * ((2 * (Nat.sqrt k : ℝ) + 1) * Real.exp (-(h * Nat.sqrt k))) := by
          have h2 := hb.2
          gcongr

/-- The same formula on the closed ball. -/
private theorem sigop_closed (a b d θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) (hab : a + b < d)
    {Va Vb : Seq2 →L[ℝ] Seq2} (hVa : IsRealMoebius (Real.exp (-θa)) Va) (hVb : IsRealMoebius (Real.exp (-θb)) Vb) (i : ℕ)
    (y : Space3) (hy : ‖y‖ ≤ 1) :
    ∑' j : ℕ, twoCenter b a d i j * sharm j y =
      (-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) / √(2 * (Nat.sqrt i : ℝ) + 1) *
        ∑' k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * (Real.exp (-((θa + θb) * Nat.sqrt k)) *
          (mobFactor (Real.exp (-θa)) y * sharm k (mob (Real.exp (-θa)) y)) / √(2 * (Nat.sqrt k : ℝ) + 1)) := by
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hleft : Tendsto (fun r : ℝ => ∑' j : ℕ, twoCenter b a d i j * sharm j (r • y)) (𝓝[<] 1)
      (𝓝 (∑' j : ℕ, twoCenter b a d i j * sharm j y)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => |twoCenter b a d i j * sharm j y|)
      (hasSum_twoCenter a b d ha.le hb.le hab i y hy).summable.abs (fun j => ?_) ?_
    · exact (((continuous_sharm j).tendsto _).comp (sigop_tendsto_smul y)).const_mul _
    · filter_upwards [hIoo] with r hr j
      rw [sharm_smul, Real.norm_eq_abs, mul_left_comm, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have hright := (sigop_tendsto_right (Real.exp (-θa)) (θa + θb) (Real.exp_pos _) (sigop_exp_lt_one hθa)
    (by linarith) (Vb (lp.single 2 i (1 : ℝ))) y hy).const_mul
      ((-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) / √(2 * (Nat.sqrt i : ℝ) + 1))
  refine tendsto_nhds_unique hleft (hright.congr' ?_)
  filter_upwards [hIoo] with r hr
  exact (sigop_interior a b d θa θb ha hb hθa hθb hd hs hVa hVb i (r • y) (sigop_norm_smul_lt hr hy)).symm

/-! ### The operator and its inverse up to one dimension -/

private theorem sigop_kappa_abs (i : ℕ) :
    |(-1 : ℝ) ^ hNum i * ((Nat.sqrt i : ℝ) / (2 * (Nat.sqrt i : ℝ) + 1))| = (Nat.sqrt i : ℝ) / (2 * (Nat.sqrt i : ℝ) + 1) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

/-- `S = c K T` with an involution `T` and a diagonal `K` that vanishes at the index `0` only. -/
private theorem sigop_exists_inverse (c : ℝ) (hc : c ≠ 0) (κ : ℕ → ℝ) (C : ℝ) (hκ : ∀ i, i ≠ 0 → κ i ≠ 0)
    (hκC : ∀ i, i ≠ 0 → |(κ i)⁻¹| ≤ C) (hC : 0 ≤ C) {S K T : Seq2 →L[ℝ] Seq2} (hK : ∀ x i, K x i = κ i * x i)
    (hT : ∀ x, T (T x) = x) (hS : ∀ x, S x = c • K (T x)) :
    ∃ (R : Seq2 →L[ℝ] Seq2) (z : Seq2), ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q := by
  obtain ⟨K', hK'⟩ := sigop_exists_diag (fun i => if i = 0 then 0 else (κ i)⁻¹) C (fun i => by
    by_cases hi : i = 0
    · simpa [hi] using hC
    · simpa [hi] using hκC i hi)
  refine ⟨c⁻¹ • K'.comp (ContinuousLinearMap.adjoint T), T (lp.single 2 0 (1 : ℝ)), fun q hq => ?_⟩
  have hq0 : ContinuousLinearMap.adjoint T q 0 = 0 := by
    rw [← sigop_single_inner 0 (ContinuousLinearMap.adjoint T q), ContinuousLinearMap.adjoint_inner_right]
    exact hq
  refine ext_inner_left ℝ fun v => ?_
  have hKK : ⟪K (T v), K' (ContinuousLinearMap.adjoint T q)⟫_ℝ = ⟪T v, ContinuousLinearMap.adjoint T q⟫_ℝ := by
    rw [← (sigop_hasSum_inner _ _).tsum_eq, ← (sigop_hasSum_inner _ _).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [hK, hK']
    by_cases hi : i = 0
    · subst hi
      rw [hq0]
      simp
    · have := hκ i hi
      simp only [hi, if_false]
      field_simp
  rw [ContinuousLinearMap.adjoint_inner_right, hS]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [real_inner_smul_left, real_inner_smul_right, hKK, ContinuousLinearMap.adjoint_inner_right, hT,
    mul_inv_cancel_left₀ hc]

theorem exists_signalOp (a b d θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) :
    ∃ (S R : Seq2 →L[ℝ] Seq2) (z : Seq2),
      (∀ y : Space3, ‖y‖ ≤ 1 → ∀ w : Seq2, (∀ j, w j = Real.exp (-((θa + θb) * Nat.sqrt j)) *
          (mobFactor (Real.exp (-θa)) y * sharm j (mob (Real.exp (-θa)) y))) → ∀ i, S w i =
        ∫ θ : Metric.sphere (0 : Space3) 1, sharm i (θ : Space3) *
          (⟪a • y - (d • axis3 + b • (θ : Space3)), (θ : Space3)⟫_ℝ /
            ‖a • y - (d • axis3 + b • (θ : Space3))‖ ^ 3) ∂sphereMeasure) ∧
      ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q := by
  have hab : a + b < d := by
    have h1 : 1 < Real.cosh θa := Real.one_lt_cosh.2 hθa.ne'
    have h2 : 1 < Real.cosh θb := Real.one_lt_cosh.2 hθb.ne'
    have h3 : a * 1 < a * Real.cosh θa := mul_lt_mul_of_pos_left h1 ha
    have h4 : b * 1 < b * Real.cosh θb := mul_lt_mul_of_pos_left h2 hb
    linarith
  have hsb0 : 0 < Real.exp (-θb) := Real.exp_pos _
  have hsb1 : Real.exp (-θb) < 1 := sigop_exp_lt_one hθb
  obtain ⟨Va, hVa⟩ := exists_real_moebius (Real.exp (-θa)) (Real.exp_pos _) (sigop_exp_lt_one hθa)
  obtain ⟨Vb, hVb⟩ := exists_real_moebius (Real.exp (-θb)) hsb0 hsb1
  obtain ⟨L, hL⟩ := sigop_exists_inv
  obtain ⟨T, hT, hTT⟩ := sigop_exists_T hsb0 hsb1 hVb hL
  obtain ⟨K, hK⟩ := sigop_exists_diag (fun i => (-1 : ℝ) ^ hNum i * ((Nat.sqrt i : ℝ) / (2 * (Nat.sqrt i : ℝ) + 1))) 1
    (fun i => by
      rw [sigop_kappa_abs, div_le_one (by positivity)]
      have : (0 : ℝ) ≤ Nat.sqrt i := Nat.cast_nonneg _
      linarith)
  have hsab : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have hc : Real.exp (-((θa + θb) / 2)) / √(a * b) / b ≠ 0 := by positivity
  have hpos : ∀ i : ℕ, i ≠ 0 → (1 : ℝ) ≤ Nat.sqrt i := fun i hi => by
    exact_mod_cast Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hi)
  obtain ⟨R, z, hR⟩ := sigop_exists_inverse (Real.exp (-((θa + θb) / 2)) / √(a * b) / b) hc _ 3
    (fun i hi => by
      have := hpos i hi
      refine abs_pos.1 ?_
      rw [sigop_kappa_abs]
      exact div_pos (by linarith) (by linarith))
    (fun i hi => by
      have := hpos i hi
      rw [abs_inv, sigop_kappa_abs, inv_div, div_le_iff₀ (by linarith)]
      linarith)
    (by norm_num) (S := (Real.exp (-((θa + θb) / 2)) / √(a * b) / b) • K.comp T) hK hTT (fun x => rfl)
  refine ⟨_, R, z, fun y hy w hw i => ?_, hR⟩
  have hrow : Vb (L w) i = ∑' k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * (Real.exp (-((θa + θb) * Nat.sqrt k)) *
      (mobFactor (Real.exp (-θa)) y * sharm k (mob (Real.exp (-θa)) y)) / √(2 * (Nat.sqrt k : ℝ) + 1)) := by
    rw [← sigop_single_inner i (Vb (L w)), ← hVb.symm hsb0 hsb1, ← (sigop_hasSum_inner _ _).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [hL, hw]
    ring
  rw [integral_sharm_normal_kernel a b d ha.le hb hab i y hy, ← (hasSum_twoCenter a b d ha.le hb.le hab i y hy).tsum_eq,
    sigop_closed a b d θa θb ha hb hθa hθb hd hs hab hVa hVb i y hy, ← hrow]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hK, hT]
  have h1 := sigop_lam_pos i
  have h2 : √(2 * (Nat.sqrt i : ℝ) + 1) / (2 * (Nat.sqrt i : ℝ) + 1) = 1 / √(2 * (Nat.sqrt i : ℝ) + 1) := by
    rw [div_eq_div_iff (by positivity) h1.ne', one_mul, ← sq, sigop_lam_sq]
  calc _ = Real.exp (-((θa + θb) / 2)) / √(a * b) / b * (-1) ^ hNum i * (Nat.sqrt i : ℝ) *
        (√(2 * (Nat.sqrt i : ℝ) + 1) / (2 * (Nat.sqrt i : ℝ) + 1)) * Vb (L w) i := by ring
    _ = _ := by rw [h2]; ring

end MaxwellCapacity
