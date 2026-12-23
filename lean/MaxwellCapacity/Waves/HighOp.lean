/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.ApertureDefs
public import MaxwellCapacity.Waves.ModeOps

/-! The moment operators as integrals over the evanescent waves with `t > T₀`. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

open ModeOps
open scoped Nat

theorem exists_diagonal (δ : ℤ × ℕ → ℝ) (C : ℝ) (hC : ∀ p, |δ p| ≤ C) :
    ∃ D : HarmSeq →L[ℂ] HarmSeq, ‖D‖ ≤ max C 0 ∧ ∀ (x : HarmSeq) (p : ℤ × ℕ), D x p = (δ p : ℂ) * x p := by
  have h1 : ∀ p, ‖((δ p : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)‖ ≤ max C 0 := by
    intro p
    refine (norm_smul_le (δ p : ℂ) (ContinuousLinearMap.id ℂ ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    exact (hC p).trans (le_max_left _ _)
  refine ⟨lp.mapCLM 2 (fun p => (δ p : ℂ) • ContinuousLinearMap.id ℂ ℂ) (le_max_right C 0) h1,
    lp.norm_mapCLM_le 2 _ (le_max_right C 0) h1, fun x p => ?_⟩
  simp [lp.mapCLM_apply_coe]

/-! ### The amplitudes of the modes -/

/-- `r^l λ^{|m|} t^i / √(i! (i + 2|m|)!)`. -/
private noncomputable def rad (r lam t : ℝ) (p : ℤ × ℕ) : ℝ := r ^ deg p.1 p.2 * lam ^ p.1.natAbs * t ^ p.2 / √(wt p)

private theorem betaLM_eq (r : ℝ) (p : ℤ × ℕ) :
    betaLM r (deg p.1 p.2) p.1.natAbs = (√(2 * (deg p.1 p.2 : ℝ) + 1))⁻¹ * (r ^ deg p.1 p.2 / √(wt p)) := by
  unfold betaLM wt
  have h1 : deg p.1 p.2 - p.1.natAbs = p.2 := by unfold deg; omega
  have h2 : deg p.1 p.2 + p.1.natAbs = p.2 + 2 * p.1.natAbs := by unfold deg; omega
  rw [h1, h2]
  have h3 : (((2 * deg p.1 p.2 + 1) * p.2 ! * (p.2 + 2 * p.1.natAbs)! : ℕ) : ℝ) =
      (2 * (deg p.1 p.2 : ℝ) + 1) * ((p.2 ! : ℝ) * ((p.2 + 2 * p.1.natAbs)! : ℝ)) := by
    push_cast
    ring
  rw [h3, Real.sqrt_mul (by positivity)]
  field_simp

private theorem modeAmp_eq (k r t α : ℝ) (p : ℤ × ℕ) :
    modeAmp k r p.1 p.2 t α = (((√(2 * (deg p.1 p.2 : ℝ) + 1))⁻¹ * rad r (√(t ^ 2 + k ^ 2)) t p : ℝ) : ℂ) * cexp (I * p.1 * α) := by
  unfold modeAmp rad
  rw [betaLM_eq]
  congr 2
  ring

private theorem rad_sq_le {r lam t x : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hx : 0 ≤ x) (h1 : lam ≤ x) (h2 : |t| ≤ x) (p : ℤ × ℕ) :
    rad r lam t p ^ 2 ≤ sq (r * x) p := by
  unfold rad ModeOps.sq
  rw [div_pow, Real.sq_sqrt (wt_pos p).le]
  refine div_le_div_of_nonneg_right ?_ (wt_pos p).le
  have h3 : (r * x) ^ (2 * deg p.1 p.2) = (r ^ deg p.1 p.2 * x ^ p.1.natAbs * x ^ p.2) ^ 2 := by
    unfold deg
    rw [mul_pow, pow_mul, pow_mul]
    ring
  rw [h3, ← sq_abs (r ^ deg p.1 p.2 * lam ^ p.1.natAbs * t ^ p.2)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr _), abs_of_nonneg (pow_nonneg hlam _), abs_pow]
  gcongr

/-- For fixed `t` the mode sums converge absolutely. -/
theorem summable_modeSum (k r t α : ℝ) (hr : 0 < r) (c : HarmSeq) :
    Summable fun p : ℤ × ℕ => ‖c p * modeAmp k r p.1 p.2 t α‖ := by
  have hlam : |t| ≤ √(t ^ 2 + k ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg k])
  refine summable_of_sum_le (c := ‖c‖ * √(2 * Real.exp (2 * (r * √(t ^ 2 + k ^ 2))))) (fun _ => norm_nonneg _) fun s => ?_
  simp only [norm_mul]
  refine sum_mul_le c (fun p => ‖modeAmp k r p.1 p.2 t α‖) (fun p => norm_nonneg _) _ s ?_
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (sum_sq_le (x := r * √(t ^ 2 + k ^ 2)) (by positivity) s)
  refine le_trans ?_ (rad_sq_le hr.le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) le_rfl hlam p)
  have h1 : ‖cexp (I * p.1 * α)‖ = 1 := by
    have h : I * (p.1 : ℂ) * (α : ℂ) = ((p.1 * α : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [modeAmp_eq, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have h2 : ((√(2 * (deg p.1 p.2 : ℝ) + 1))⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (deg p.1 p.2) : (0 : ℝ) ≤ deg p.1 p.2)])
  exact mul_le_of_le_one_left (sq_nonneg _) h2

/-! ### Integrals of exponentials -/

private theorem integrable_sq_exp {η : ℝ} (hη : 0 < η) (T₀ : ℝ) (hT : 0 < T₀) :
    IntegrableOn (fun t : ℝ => (1 + t ^ 2) * Real.exp (-(2 * η * t))) (Ioi T₀) := by
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := 2 * η) (by norm_num) one_pos (by positivity)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2 * η) (by norm_num) one_pos (by positivity)
  refine ((h0.add h2).mono_set (Ioi_subset_Ioi hT.le)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  rw [← neg_mul]
  ring

/-! ### The two families of waves -/

private theorem high_measurable (k r : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (p : ℤ × ℕ) :
    Measurable fun t => rad r (√(t ^ 2 + k ^ 2)) t p * h t := by
  unfold rad
  fun_prop

/-- The square sums of the waves with `t > T₀`. -/
private theorem high_bound (k T₀ r δ C μ : ℝ) (hr : 0 < r) (hT : 0 < T₀) (hμ1 : 1 ≤ μ) (hμsq : μ ^ 2 = 1 + k ^ 2 / T₀ ^ 2) (h : ℝ → ℝ)
    (hC : ∀ t, T₀ < t → (h t) ^ 2 ≤ C * (1 + t ^ 2) * Real.exp (-(2 * δ * t))) (t : ℝ) (ht : t ∈ Ioi T₀) (s : Finset (ℤ × ℕ)) :
    ∑ p ∈ s, (rad r (√(t ^ 2 + k ^ 2)) t p * h t) ^ 2 ≤ 2 * C * ((1 + t ^ 2) * Real.exp (-(2 * (δ - r * μ) * t))) := by
  have ht0 : 0 < t := hT.trans ht
  have h1 : √(t ^ 2 + k ^ 2) ≤ μ * t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hμsq]
    have h2 : k ^ 2 = k ^ 2 / T₀ ^ 2 * T₀ ^ 2 := by field_simp
    have h3 : T₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt ht) 2
    have h4 : k ^ 2 / T₀ ^ 2 * T₀ ^ 2 ≤ k ^ 2 / T₀ ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h2 : |t| ≤ μ * t := by
    rw [abs_of_pos ht0]
    exact le_mul_of_one_le_left ht0.le hμ1
  have hμ0 : 0 < μ := one_pos.trans_le hμ1
  simp only [mul_pow]
  rw [← Finset.sum_mul]
  have h3 : ∑ p ∈ s, rad r (√(t ^ 2 + k ^ 2)) t p ^ 2 ≤ 2 * Real.exp (2 * (r * (μ * t))) :=
    (Finset.sum_le_sum fun p _ => rad_sq_le hr.le (Real.sqrt_nonneg _) (by positivity) h1 h2 p).trans (sum_sq_le (by positivity) s)
  refine (mul_le_mul h3 (hC t ht) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have h4 : Real.exp (-(2 * (δ - r * μ) * t)) = Real.exp (2 * (r * (μ * t))) * Real.exp (-(2 * δ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4]
  ring

/-- Waves with `t > T₀`. -/
private theorem exists_high_family (k T₀ r δ C : ℝ) (hr : 0 < r) (hT : 0 < T₀) (hμ : r * √(1 + k ^ 2 / T₀ ^ 2) < δ) (h : ℝ → ℝ)
    (hh : Measurable h) (hC : ∀ t, T₀ < t → (h t) ^ 2 ≤ C * (1 + t ^ 2) * Real.exp (-(2 * δ * t))) :
    ∃ (hi : ∀ p, IntegrableOn (fun t => (rad r (√(t ^ 2 + k ^ 2)) t p * h t) ^ 2) (Ioi T₀))
      (A : HarmSeq →L[ℂ] Lp ℂ 2 (strip (Ioi T₀))),
      (∀ c, HasSum (fun p => c p • (memLp_wave (high_measurable k r h hh p) (hi p) p.1).toLp _) (A c)) ∧
      ∀ c, A c =ᵐ[strip (Ioi T₀)] fun q => ∑' p, c p * wave (fun t => rad r (√(t ^ 2 + k ^ 2)) t p * h t) p.1 q := by
  have hμ1 : 1 ≤ √(1 + k ^ 2 / T₀ ^ 2) := Real.one_le_sqrt.2 (by linarith [show 0 ≤ k ^ 2 / T₀ ^ 2 by positivity])
  have hbound := high_bound k T₀ r δ C _ hr hT hμ1 (Real.sq_sqrt (by positivity)) h hC
  have hb := (integrable_sq_exp (sub_pos.2 hμ) T₀ hT).const_mul (2 * C)
  obtain ⟨hi, A, hA, -⟩ := exists_wave_family measurableSet_Ioi _ (high_measurable k r h hh) _ hb hbound
  exact ⟨hi, A, hA, wave_family_coe measurableSet_Ioi _ (high_measurable k r h hh) _ hbound hi A hA⟩

/-- Waves with `t ≤ T₀` and the weight without `k`: their operator is negligible. -/
private theorem exists_low_family (T₀ r δ : ℝ) (hr : 0 < r) (hT : 0 < T₀) (hδ : 0 < δ) :
    ∃ (hφ : ∀ p, Measurable fun t => rad r t t p * Real.exp (-(δ * t)))
      (hi : ∀ p, IntegrableOn (fun t => (rad r t t p * Real.exp (-(δ * t))) ^ 2) (Ioc 0 T₀))
      (B : HarmSeq →L[ℂ] Lp ℂ 2 (strip (Ioc 0 T₀))),
      (∀ c, HasSum (fun p => c p • (memLp_wave (hφ p) (hi p) p.1).toLp _) (B c)) ∧
      ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ J : ℕ, snum B (2 * ((J + 1) * (J + 2))) ≤ C * ρ ^ (J + 1) / ((J + 1)! : ℝ) := by
  classical
  have hφ : ∀ p, Measurable fun t => rad r t t p * Real.exp (-(δ * t)) := by
    intro p
    unfold rad
    fun_prop
  have hterm : ∀ t ∈ Ioc (0 : ℝ) T₀, ∀ p, (rad r t t p * Real.exp (-(δ * t))) ^ 2 ≤ sq (r * T₀) p := by
    intro t ht p
    have h1 : rad r t t p ^ 2 ≤ sq (r * T₀) p :=
      rad_sq_le hr.le ht.1.le hT.le ht.2 (by rw [abs_of_pos ht.1]; exact ht.2) p
    have h2 : Real.exp (-(δ * t)) ^ 2 ≤ 1 := by
      refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      nlinarith [ht.1]
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) h2).trans h1
  have hx : 0 < r * T₀ := by positivity
  have hfin : ∀ K : ℝ, IntegrableOn (fun _ : ℝ => K) (Ioc 0 T₀) := fun K => integrableOn_const (by simp)
  obtain ⟨hi, B, hB, htail⟩ := exists_wave_family measurableSet_Ioc _ hφ (fun _ => 2 * Real.exp (2 * (r * T₀))) (hfin _)
    fun t ht s => (Finset.sum_le_sum fun p _ => hterm t ht p).trans (sum_sq_le hx.le s)
  refine ⟨hφ, hi, B, hB, √(4 * Real.pi * T₀) * Real.exp (r * T₀), r * T₀ * Real.exp 1, by positivity, fun J => ?_⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset (ℤ × ℕ), s₀ = Finset.Icc (-(J : ℤ)) J ×ˢ Finset.range (J + 1) := ⟨_, rfl⟩
  have hcard : s₀.card ≤ 2 * ((J + 1) * (J + 2)) := by
    rw [hs₀, Finset.card_product, Int.card_Icc, Finset.card_range]
    have h1 : ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 := by omega
    rw [h1]
    nlinarith
  refine (snum_antitone B hcard).trans ?_
  have h1 := htail s₀ (fun _ => 2 * (Real.exp (r * T₀) * ((r * T₀ * Real.exp 1) ^ (J + 1) / ((J + 1)! : ℝ))) ^ 2) (hfin _)
    fun t ht s hs => (Finset.sum_le_sum fun p _ => hterm t ht p).trans (sum_sq_tail_le hx (J + 1) s fun p hp => by
      have h2 : p ∉ s₀ := Finset.disjoint_left.1 hs hp
      rw [hs₀, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h2
      unfold deg
      omega)
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  have h3 : 2 * Real.pi * (T₀ * (2 * (Real.exp (r * T₀) * ((r * T₀ * Real.exp 1) ^ (J + 1) / ((J + 1)! : ℝ))) ^ 2)) =
      4 * Real.pi * T₀ * (Real.exp (r * T₀) * ((r * T₀ * Real.exp 1) ^ (J + 1) / ((J + 1)! : ℝ))) ^ 2 := by ring
  rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-! ### The matrix entries -/

private theorem entry_high (k T₀ r r' δ δ' : ℝ) (w : ℝ → ℝ) (m : ℤ) (i i' : ℕ) (t : ℝ) (ht : T₀ < t) (hT : 0 < T₀) :
    (rad r' (√(t ^ 2 + k ^ 2)) t (m, i') * (Real.exp (-(δ' * t)) * √(1 + t ^ 2))) *
      (rad r (√(t ^ 2 + k ^ 2)) t (m, i) * (Real.exp (-(δ * t)) * (w t / √(1 + t ^ 2)))) =
    ((r' * t) ^ (i' + m.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ))) *
      ((r * t) ^ (i + m.natAbs) / √((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) * cutWeight k T₀ w m t * Real.exp (-(t * (δ + δ'))) := by
  have ht0 : 0 < t := hT.trans ht
  have h1 : √(t ^ 2 + k ^ 2) ^ m.natAbs * √(t ^ 2 + k ^ 2) ^ m.natAbs = t ^ m.natAbs * t ^ m.natAbs * (1 + k ^ 2 / t ^ 2) ^ m.natAbs := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity), ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have h2 : Real.exp (-(t * (δ + δ'))) = Real.exp (-(δ' * t)) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : √(1 + t ^ 2) * (√(1 + t ^ 2))⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
  unfold rad cutWeight wt deg
  rw [ite_eq_right (not_lt.2 ht.le), h2]
  calc _ = r' ^ (i' + m.natAbs) * r ^ (i + m.natAbs) * t ^ i' * t ^ i * (√(t ^ 2 + k ^ 2) ^ m.natAbs * √(t ^ 2 + k ^ 2) ^ m.natAbs) *
        (√((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ)))⁻¹ * (√((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ)))⁻¹ * w t *
        (Real.exp (-(δ' * t)) * Real.exp (-(δ * t))) * (√(1 + t ^ 2) * (√(1 + t ^ 2))⁻¹) := by ring
    _ = _ := by
      rw [h1, h3, mul_pow, mul_pow, pow_add t i', pow_add t i]
      ring

private theorem entry_low (k T₀ r r' δ δ' : ℝ) (w : ℝ → ℝ) (m : ℤ) (i i' : ℕ) (t : ℝ) (ht : t < T₀) :
    (rad r' t t (m, i') * Real.exp (-(δ' * t))) * (rad r t t (m, i) * Real.exp (-(δ * t))) =
    ((r' * t) ^ (i' + m.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ))) *
      ((r * t) ^ (i + m.natAbs) / √((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) * cutWeight k T₀ w m t * Real.exp (-(t * (δ + δ'))) := by
  have h2 : Real.exp (-(t * (δ + δ'))) = Real.exp (-(δ' * t)) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold rad cutWeight wt deg
  rw [ite_eq_left ht, h2, mul_pow, mul_pow, pow_add t i', pow_add t i]
  ring

/-- A product of two square integrable functions. -/
private theorem integrable_product {S : Set ℝ} {phi ψ : ℝ → ℝ} (hφ : Measurable phi) (hψ : Measurable ψ)
    (hi : IntegrableOn (fun t => phi t ^ 2) S) (hj : IntegrableOn (fun t => ψ t ^ 2) S) : IntegrableOn (fun t => phi t * ψ t) S := by
  have h1 : MemLp phi 2 (volume.restrict S) := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hi
  have h2 : MemLp ψ 2 (volume.restrict S) := (memLp_two_iff_integrable_sq hψ.aestronglyMeasurable).2 hj
  exact h1.integrable_mul h2

private theorem real_diagonal_symm (δ : ℤ × ℕ → ℝ) (Δ : HarmSeq →L[ℂ] HarmSeq) (hΔ : ∀ (x : HarmSeq) (p : ℤ × ℕ), Δ x p = (δ p : ℂ) * x p)
    (x y : HarmSeq) : ⟪x, Δ y⟫_ℂ = ⟪Δ x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [hΔ, hΔ]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The pointwise sum of a diagonally scaled family is the mode sum. -/
private theorem scaled_sum (k r : ℝ) (h : ℝ → ℝ) (Δ : HarmSeq →L[ℂ] HarmSeq)
    (hΔ : ∀ (x : HarmSeq) (p : ℤ × ℕ), Δ x p = (((√(2 * (deg p.1 p.2 : ℝ) + 1))⁻¹ : ℝ) : ℂ) * x p) (c : HarmSeq) (q : ℝ × ℝ) :
    ∑' p, (Δ c) p * wave (fun t => rad r (√(t ^ 2 + k ^ 2)) t p * h t) p.1 q = (h q.1 : ℂ) * modeSum k r c q.1 q.2 := by
  unfold modeSum
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [hΔ, modeAmp_eq, wave]
  push_cast
  ring

/-- Sources of radius `r`, receivers of radius `r'`, distance `d`, weight `w` of quadratic growth. -/
theorem exists_highOp (k T₀ r r' d Cw : ℝ) (hr : 0 < r) (hr' : 0 < r') (hd : r + r' < d) (hT : 0 < T₀)
    (hT' : (1 + k ^ 2 / T₀ ^ 2) * (r + r') ^ 2 < d ^ 2) (w : ℝ → ℝ) (hw : Measurable w)
    (hwC : ∀ t, T₀ ≤ t → |w t| ≤ Cw * (1 + t ^ 2)) :
    ∃ H M M₀ Δ : HarmSeq →L[ℂ] HarmSeq, IsMomentOp r r' d (cutWeight k T₀ w) M ∧ IsNegligible (snum M₀) ∧
      (∀ (x : HarmSeq) (m : ℤ) (i : ℕ), Δ x (m, i) = ((1 / √(2 * deg m i + 1) : ℝ) : ℂ) * x (m, i)) ∧
      H = Δ ∘L (M - M₀) ∘L Δ ∧
      ∀ c c' : HarmSeq,
        Integrable (fun q : ℝ × ℝ => ((Real.exp (-(q.1 * d)) * w q.1 : ℝ) : ℂ) *
          (conj (modeSum k r' c' q.1 q.2) * modeSum k r c q.1 q.2)) (ampHigh T₀) ∧
        ⟪c', H c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * w q.1 : ℝ) : ℂ) *
          (conj (modeSum k r' c' q.1 q.2) * modeSum k r c q.1 q.2) ∂ampHigh T₀ := by
  have hrr : 0 < r + r' := by positivity
  have hd0 : 0 < d := hrr.trans hd
  -- the two parts of the distance
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = d / (r + r') := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hsum : κ * r + κ * r' = d := by
    rw [hκ]
    field_simp
  have hμκ : √(1 + k ^ 2 / T₀ ^ 2) < κ := by
    rw [hκ, lt_div_iff₀ hrr]
    refine lt_of_pow_lt_pow_left₀ 2 hd0.le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hT'
  have hμ : r * √(1 + k ^ 2 / T₀ ^ 2) < κ * r := by nlinarith
  have hμ' : r' * √(1 + k ^ 2 / T₀ ^ 2) < κ * r' := by nlinarith
  have hexp : ∀ δ t : ℝ, Real.exp (-(δ * t)) ^ 2 = Real.exp (-(2 * δ * t)) := by
    intro δ t
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  -- the waves with `t > T₀`
  obtain ⟨hi, A, hA, hAc⟩ := exists_high_family k T₀ r (κ * r) (Cw ^ 2) hr hT hμ
    (fun t => Real.exp (-(κ * r * t)) * (w t / √(1 + t ^ 2))) (by fun_prop) (by
      intro t ht
      have h0 : 0 < 1 + t ^ 2 := by positivity
      rw [mul_pow, hexp, div_pow, Real.sq_sqrt h0.le]
      have h1 : w t ^ 2 / (1 + t ^ 2) ≤ Cw ^ 2 * (1 + t ^ 2) := by
        rw [div_le_iff₀ h0, ← sq_abs (w t)]
        calc |w t| ^ 2 ≤ (Cw * (1 + t ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hwC t (le_of_lt ht)) 2
          _ = Cw ^ 2 * (1 + t ^ 2) * (1 + t ^ 2) := by ring
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  obtain ⟨hi', A', hA', hAc'⟩ := exists_high_family k T₀ r' (κ * r') 1 hr' hT hμ'
    (fun t => Real.exp (-(κ * r' * t)) * √(1 + t ^ 2)) (by fun_prop) (by
      intro t ht
      rw [mul_pow, hexp, Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring))
  have hφ := high_measurable k r (fun t => Real.exp (-(κ * r * t)) * (w t / √(1 + t ^ 2))) (by fun_prop)
  have hφ' := high_measurable k r' (fun t => Real.exp (-(κ * r' * t)) * √(1 + t ^ 2)) (by fun_prop)
  -- the waves with `t ≤ T₀`
  obtain ⟨hψ, hj, B, hB, C₁, ρ₁, hC₁, hBn⟩ := exists_low_family T₀ r (κ * r) hr hT (by positivity)
  obtain ⟨hψ', hj', B', hB', -, -, -, -⟩ := exists_low_family T₀ r' (κ * r') hr' hT (by positivity)
  -- the diagonal operator
  obtain ⟨Δ, -, hΔ⟩ := exists_diagonal (fun p => (√(2 * (deg p.1 p.2 : ℝ) + 1))⁻¹) 1 (fun p => by
    rw [abs_of_nonneg (by positivity)]
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [(Nat.cast_nonneg (deg p.1 p.2) : (0 : ℝ) ≤ deg p.1 p.2)])
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((1 / (2 * Real.pi) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Mh, hMh⟩ : ∃ Mh : HarmSeq →L[ℂ] HarmSeq, Mh = z • (ContinuousLinearMap.adjoint A' ∘L A) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : HarmSeq →L[ℂ] HarmSeq, M₀ = z • (ContinuousLinearMap.adjoint B' ∘L B) := ⟨_, rfl⟩
  have hMhi : ∀ x y : HarmSeq, ⟪y, Mh x⟫_ℂ = z * ⟪A' y, A x⟫_ℂ := by
    intro x y
    rw [hMh, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hM₀i : ∀ x y : HarmSeq, ⟪y, M₀ x⟫_ℂ = z * ⟪B' y, B x⟫_ℂ := by
    intro x y
    rw [hM₀, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨Δ ∘L Mh ∘L Δ, Mh + M₀, M₀, Δ, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' i i'
    rw [ContinuousLinearMap.add_apply, inner_add_right, hMhi, hM₀i, hs_unit _ A hA, hs_unit _ A' hA', hs_unit _ B hB, hs_unit _ B' hB',
      inner_wave (hφ' (m', i')) (hφ (m, i)) (hi' (m', i')) (hi (m, i)), inner_wave (hψ' (m', i')) (hψ (m, i)) (hj' (m', i')) (hj (m, i))]
    by_cases hm : m' = m
    · subst hm
      simp only [if_true]
      rw [hz, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have hpi : ∀ X : ℝ, 1 / (2 * Real.pi) * (2 * Real.pi * X) = X := by
        intro X
        rw [← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hpi, hpi]
      have e1 := integrable_product (hφ' (m', i')) (hφ (m', i)) (hi' (m', i')) (hi (m', i))
      have e2 := integrable_product (hψ' (m', i')) (hψ (m', i)) (hj' (m', i')) (hj (m', i))
      have hne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T₀)), t < T₀ := by
        have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ T₀ := by
          rw [ae_iff]
          simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with t ht h2
        exact lt_of_le_of_ne ht.2 h2
      obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => ((r' * t) ^ (i' + m'.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m'.natAbs)! : ℝ))) *
          ((r * t) ^ (i + m'.natAbs) / √((i ! : ℝ) * ((i + 2 * m'.natAbs)! : ℝ))) * cutWeight k T₀ w m' t * Real.exp (-(t * d)) := ⟨_, rfl⟩
      have c1 : ∀ᵐ t ∂(volume.restrict (Ioi T₀)), (rad r' (√(t ^ 2 + k ^ 2)) t (m', i') * (Real.exp (-(κ * r' * t)) * √(1 + t ^ 2))) *
          (rad r (√(t ^ 2 + k ^ 2)) t (m', i) * (Real.exp (-(κ * r * t)) * (w t / √(1 + t ^ 2)))) = E t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [hE, ← hsum]
        exact entry_high k T₀ r r' (κ * r) (κ * r') w m' i i' t ht hT
      have c2 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T₀)), (rad r' t t (m', i') * Real.exp (-(κ * r' * t))) *
          (rad r t t (m', i) * Real.exp (-(κ * r * t))) = E t := by
        filter_upwards [hne] with t ht
        rw [hE, ← hsum]
        exact entry_low k T₀ r r' (κ * r) (κ * r') w m' i i' t ht
      have c3 : momentEntry r r' d (cutWeight k T₀ w) m' i' i = ∫ t in Ioi (0 : ℝ), E t := by
        rw [hE]
        rfl
      have hdisj : Disjoint (Ioc (0 : ℝ) T₀) (Ioi T₀) := Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
      have e1' : IntegrableOn E (Ioi T₀) := e1.congr c1
      have e2' : IntegrableOn E (Ioc 0 T₀) := e2.congr c2
      rw [c3, integral_congr_ae c1, integral_congr_ae c2, ← Ioc_union_Ioi_eq_Ioi hT.le, add_comm]
      exact (setIntegral_union hdisj measurableSet_Ioi e2' e1').symm
    · simp only [hm, if_false, mul_zero, add_zero]
  · refine isNegligible_of_factorial _ (snum_antitone M₀) 2 (‖z‖ * (‖ContinuousLinearMap.adjoint B'‖ * C₁)) ρ₁ fun J => ?_
    rw [hM₀, snum_smul]
    have h1 := snum_comp_comp_le (ContinuousLinearMap.adjoint B') B (ContinuousLinearMap.id ℂ HarmSeq) (2 * ((J + 1) * (J + 2)))
    rw [ContinuousLinearMap.comp_id] at h1
    have h2 : ‖ContinuousLinearMap.id ℂ HarmSeq‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 := snum_nonneg B (2 * ((J + 1) * (J + 2)))
    have h4 : snum (ContinuousLinearMap.adjoint B' ∘L B) (2 * ((J + 1) * (J + 2))) ≤
        ‖ContinuousLinearMap.adjoint B'‖ * (C₁ * ρ₁ ^ (J + 1) / ((J + 1)! : ℝ)) := by
      refine h1.trans ?_
      calc _ ≤ ‖ContinuousLinearMap.adjoint B'‖ * snum B (2 * ((J + 1) * (J + 2))) * 1 := by gcongr
        _ ≤ ‖ContinuousLinearMap.adjoint B'‖ * (C₁ * ρ₁ ^ (J + 1) / ((J + 1)! : ℝ)) * 1 := by
          gcongr
          exact hBn J
        _ = _ := mul_one _
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg z)).trans (le_of_eq ?_)
    ring
  · intro x m i
    rw [hΔ, one_div]
  · rw [add_sub_cancel_right]
  · intro c c'
    have hH : ⟪c', (Δ ∘L Mh ∘L Δ) c⟫_ℂ = z * ⟪A' (Δ c'), A (Δ c)⟫_ℂ := by
      change ⟪c', Δ (Mh (Δ c))⟫_ℂ = _
      rw [real_diagonal_symm _ Δ hΔ, hMhi]
    have hae : (fun q : ℝ × ℝ => ⟪A' (Δ c') q, A (Δ c) q⟫_ℂ) =ᵐ[strip (Ioi T₀)] fun q : ℝ × ℝ =>
        ((Real.exp (-(q.1 * d)) * w q.1 : ℝ) : ℂ) * (conj (modeSum k r' c' q.1 q.2) * modeSum k r c q.1 q.2) := by
      filter_upwards [hAc (Δ c), hAc' (Δ c')] with q h1 h2
      rw [h1, h2, scaled_sum k r _ Δ hΔ, scaled_sum k r' _ Δ hΔ, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have h3 : √(1 + q.1 ^ 2) * (√(1 + q.1 ^ 2))⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
      have h4 : Real.exp (-(q.1 * d)) = Real.exp (-(κ * r' * q.1)) * Real.exp (-(κ * r * q.1)) := by
        rw [← Real.exp_add, ← hsum]
        congr 1
        ring
      have h5 : (Real.exp (-(κ * r' * q.1)) * √(1 + q.1 ^ 2)) * (Real.exp (-(κ * r * q.1)) * (w q.1 / √(1 + q.1 ^ 2))) =
          Real.exp (-(q.1 * d)) * w q.1 := by
        rw [h4]
        calc _ = Real.exp (-(κ * r' * q.1)) * Real.exp (-(κ * r * q.1)) * w q.1 * (√(1 + q.1 ^ 2) * (√(1 + q.1 ^ 2))⁻¹) := by ring
          _ = _ := by rw [h3, mul_one]
      rw [← h5]
      push_cast
      ring
    refine ⟨(L2.integrable_inner (𝕜 := ℂ) (A' (Δ c')) (A (Δ c))).congr hae, ?_⟩
    rw [hH, L2.inner_def, integral_congr_ae hae, hz]
    rfl

end MaxwellCapacity
