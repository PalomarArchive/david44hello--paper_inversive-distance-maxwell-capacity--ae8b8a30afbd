/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib
public import MaxwellCapacity.Relays.Transmission

/-! The simultaneous transmission theorem for matrices whose size `N i` may differ from the index `i`. -/

@[expose] public noncomputable section

namespace PassiveRelay
open Filter MeasureTheory RelayCore
open scoped Topology InnerProductSpace ComplexConjugate ENNReal BigOperators

local instance : MeasurableSpace Torus := borel Torus
local instance : BorelSpace Torus := ⟨rfl⟩

private lemma arc_bound_dim {i n : ℕ} (hni : n ≤ i) (A B : Mat n) :
    volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖(A + phase t • B).det‖ < δ i ^ n * ‖B.det‖} ≤
        ENNReal.ofReal (risk i) := by
  obtain ⟨x, hx⟩ := pencil A B
  have hb :
      volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
        ‖(A + phase t • B).det‖ < δ i ^ n * ‖B.det‖} ≤
          ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * δ i)) := by
    refine (measure_mono ?_).trans
      ((arc_anticoncentration).2.1
        0 1 n x (δ i) zero_le_one (by linarith [Real.pi_gt_three]) (δpos i))
    rintro t ⟨ht, hbad⟩
    refine ⟨ht, ?_⟩
    by_contra! h
    apply hbad.not_ge
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (hx (phase t))
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold risk
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast hni
  · have hd := δpos i
    positivity

private lemma arc_success_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (A B : ∀ i, Mat (N i)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (1 / 16)),
      ∀ᶠ i in atTop,
        δ i ^ N i * ‖(B i).det‖ ≤ ‖(A i + phase t • B i).det‖ := by
  let bad (i : ℕ) :=
    {t : ℝ | ‖(A i + phase t • B i).det‖ < δ i ^ N i * ‖(B i).det‖}
  have hb (i : ℕ) :
      (volume.restrict (Set.Icc (0 : ℝ) (1 / 16))) (bad i) ≤
        ENNReal.ofReal (risk i) := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine (measure_mono ?_).trans (arc_bound_dim (hN i) (A i) (B i))
    exact fun _ h => ⟨⟨h.2.1, h.2.2.trans (by norm_num)⟩, h.1⟩
  have ha := ae_eventually_notMem (s := bad)
    ((ENNReal.tsum_le_tsum hb).trans_lt (lt_top_iff_ne_top.mpr risk_finite)).ne
  exact ha.mono fun _ ht => ht.mono fun _ hn => le_of_not_gt hn

private lemma common_phase_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (A B C D : ∀ i, Mat (N i)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z - 1‖ ≤ 1 / 8 ∧ ∀ᶠ i in atTop,
      δ i ^ N i * ‖(B i).det‖ ≤ ‖(A i + z • B i).det‖ ∧
      δ i ^ N i * ‖(C i).det‖ ≤ ‖(C i + z • D i).det‖ := by
  have hn : NeZero (volume.restrict (Set.Icc (0 : ℝ) (1 / 16))) := by
    constructor
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨t, ht, ha, hb⟩ := ((ae_restrict_mem measurableSet_Icc).and
    ((arc_success_dim N hN A B).and
      (arc_success_dim N hN (fun i => (D i).conjTranspose)
        (fun i => (C i).conjTranspose)))).exists
  refine ⟨phase t, unit_phase t, ?_, ?_⟩
  · have he : ‖Complex.I * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
    exact (Complex.norm_exp_sub_one_le
      (he.trans_le (ht.2.trans (by norm_num)))).trans
        (by rw [he]; linarith [ht.2])
  · filter_upwards [ha, hb] with i h₁ h₂
    rw [Matrix.det_conjTranspose, norm_star,
      reverse_pencil _ _ (unit_phase _)] at h₂
    exact ⟨h₁, h₂⟩

private lemma choose_sequence_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (M : ∀ i, Torus → Mat (N i)) (B : ∀ i, Mat (N i))
    (hm : ∀ i, Continuous (M i))
    (h : ∀ i (x : Torus), ∃ A : Mat (N i), ∀ t : ℝ,
      M i (turn i t * x) = A + phase t • ((x i : ℂ) • B i)) :
    ∃ x : Torus, ∀ᶠ i in atTop,
      δ i ^ N i * ‖(B i).det‖ ≤ ‖(M i x).det‖ := by
  let μ : Measure Torus := Measure.haar
  let bad (i : ℕ) :=
    {x : Torus | ‖(M i x).det‖ < δ i ^ N i * ‖(B i).det‖}
  have hb (i : ℕ) :
      μ (bad i) ≤ ENNReal.ofReal (risk i) * μ Set.univ := by
    apply average_turn i _
      (isOpen_lt (hm i).matrix_det.norm continuous_const).measurableSet
    intro x
    obtain ⟨A, hA⟩ := h i x
    refine (measure_mono ?_).trans
      (arc_bound_dim (hN i) A ((x i : ℂ) • B i))
    rintro t ⟨ht, ht'⟩
    refine ⟨ht, ?_⟩
    rw [Matrix.det_smul, norm_mul, norm_pow, Circle.norm_coe, one_pow,
      one_mul, ← hA]
    exact ht'
  have ht : (∑' i, μ (bad i)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top risk_finite (measure_ne_top _ _))
  obtain ⟨x, hx⟩ := (ae_eventually_notMem ht).exists
  exact ⟨x, hx.mono fun _ hn => le_of_not_gt hn⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma frame_operators_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (K : Conjugation H) (u v : ∀ i, Fin (N i) → H)
    (hu : ∀ i, Orthonormal ℂ (u i)) (hv : ∀ i, Orthonormal ℂ (v i)) :
    ∃ W : ℕ → H →L[ℂ] H,
      (∀ i, IsReciprocal K (W i)) ∧ (∀ i, ‖W i‖ ≤ 4 * i) ∧
      ∀ᶠ i in atTop,
        (δ i ^ 2) ^ N i ≤ ‖(compression (u i) (v i) (W i)).det‖ := by
  let A (i : ℕ) : Mat (N i) :=
    Matrix.of fun j k => ⟪K.toFun (v i j), u i k⟫_ℂ
  let D (i : ℕ) : Mat (N i) :=
    Matrix.of fun j k => ⟪v i j, K.toFun (u i k)⟫_ℂ
  obtain ⟨z, hz, _, hg⟩ :=
    common_phase_dim N hN A (fun _ => 1) (fun _ => 1) D
  refine ⟨fun i => beams K (u i) (v i) z,
    fun i => recip_sum _ _ _ (fun _ => beam_recip _ _), ?_, ?_⟩
  · intro i
    refine (beams_bound K (hu i) (hv i) hz).trans ?_
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast hN i
    · norm_num
  · filter_upwards [hg] with i hi
    simp only [Matrix.det_one, norm_one, mul_one] at hi
    rw [beams_matrix K (hu i) (hv i), Matrix.det_mul, norm_mul, sq, mul_pow]
    exact mul_le_mul hi.2 hi.1 (pow_nonneg (δpos i).le (N i)) (norm_nonneg _)

private lemma series_choice_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (K : Conjugation H) (u v : ∀ i, Fin (N i) → H)
    (T : H →L[ℂ] H) (W : ℕ → H →L[ℂ] H)
    (hw : ∀ i, IsReciprocal K (W i))
    (hs : Summable (fun i => ‖W i‖)) :
    ∃ E : H →L[ℂ] H, IsReciprocal K E ∧ ‖E‖ ≤ (∑' i, ‖W i‖) ∧
      ∀ᶠ i in atTop,
        δ i ^ N i * ‖(compression (u i) (v i) (W i)).det‖ ≤
          ‖(compression (u i) (v i) (T + E)).det‖ := by
  let M (i : ℕ) (x : Torus) :=
    compression (u i) (v i) (T + synth W x)
  let B (i : ℕ) := compression (u i) (v i) (W i)
  have hc (i : ℕ) : Continuous (M i) := by
    apply continuous_matrix
    intro j k
    exact continuous_const.inner ((continuous_const.add
      (synth_continuous W hs)).clm_apply continuous_const)
  have hh (i : ℕ) (x : Torus) : ∃ A : Mat (N i), ∀ t : ℝ,
      M i (turn i t * x) = A + phase t • ((x i : ℂ) • B i) := by
    obtain ⟨U, hu⟩ := isolate_term W hs x i
    refine ⟨compression (u i) (v i) (T + U), fun t => ?_⟩
    unfold M B
    rw [hu, ← add_assoc, comp_add, comp_smul, comp_smul]
  obtain ⟨x, hx⟩ := choose_sequence_dim N hN M B hc hh
  exact ⟨synth W x,
    recip_tsum K _ (fun i => recip_scale K (hw i) _) (eval_series W hs x),
    synth_norm W hs x, hx⟩

private lemma perturbation_dim (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (K : Conjugation H) (u v : ∀ i, Fin (N i) → H)
    (hu : ∀ i, Orthonormal ℂ (u i)) (hv : ∀ i, Orthonormal ℂ (v i))
    {α : ℝ} (hα : 0 < α) :
    ∃ (E : H →L[ℂ] H) (c : ℝ),
      0 < c ∧ c ≤ 1 ∧ IsReciprocal K E ∧ ‖E‖ ≤ α / 4 ∧
      ∀ᶠ i in atTop,
        (c * δ i ^ 4) ^ N i ≤
          ‖(compression (u i) (v i) (center α + E)).det‖ := by
  obtain ⟨W, hW, hn, hdet⟩ := frame_operators_dim N hN K u v hu hv
  obtain ⟨c, hc, hc', hs, hb⟩ := budget hα
  let V (i : ℕ) := ((c * δ i : ℝ) : ℂ) • W i
  have hpt (i : ℕ) : ‖V i‖ ≤ c * δ i * (4 * i) := by
    have hd := δpos i
    unfold V
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hn i) (by positivity)
  have hvn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs
  obtain ⟨E, hE, hEn, he⟩ := series_choice_dim N hN K u v (center α) V
    (fun i => recip_scale _ (hW i) _) hvn
  refine ⟨E, c, hc, hc', hE,
    hEn.trans ((hvn.tsum_le_tsum hpt hs).trans hb), ?_⟩
  filter_upwards [he, hdet] with i he' hd
  have hp := δpos i
  refine le_trans ?_ he'
  unfold V
  rw [comp_smul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ = δ i ^ N i * ((c * δ i) ^ N i * (δ i ^ 2) ^ N i) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)

private lemma comparisons_dim {i n : ℕ} (M P X Y D F : Mat n)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hm : (c * δ i ^ 4) ^ n ≤ ‖M.det‖)
    (ha : δ i ^ n * ‖(Y * M * X).det‖ ≤
      ‖(D + z • (Y * M * X)).det‖)
    (hf : δ i ^ n * ‖F.det‖ ≤ ‖(F + z • P).det‖) :
    let R := Y * (z • M) * X
    let a := (c / ((i : ℝ) + 1) ^ 15) ^ n
    a * (‖Y.det‖ * ‖X.det‖) ≤ ‖R.det‖ ∧
    a * (‖Y.det‖ * ‖X.det‖) ≤ ‖(D + R).det‖ ∧
    a * ‖F.det‖ ≤ ‖(F + z • P).det‖ := by
  have hd := δpos i
  have hd' := δle i
  have he : c / ((i : ℝ) + 1) ^ 15 = δ i * (c * δ i ^ 4) := by
    unfold δ
    rw [show 15 = 3 * 5 by decide, pow_mul, one_div, div_eq_mul_inv, ← inv_pow]
    ring
  have h1 : δ i ^ n ≤ 1 := pow_le_one₀ hd.le hd'
  have h2 : c * δ i ^ 4 ≤ 1 := by
    exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hd.le hd')).trans hc'
  have h3 :
      (c * δ i ^ 4) ^ n * (‖Y.det‖ * ‖X.det‖) ≤
        ‖(Y * M * X).det‖ := by
    rw [Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      mul_comm ‖Y.det‖ ‖M.det‖, mul_assoc ‖M.det‖]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, det_scale _ hz, he, mul_pow, mul_assoc]
  refine ⟨(mul_le_of_le_one_left (by positivity) h1).trans h3,
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ha, ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h2))
      (norm_nonneg _)).trans hf

/-- As `simultaneous_transmission`, with matrices of size `N i ≤ i` at the index `i`. -/
theorem simultaneous_transmission_dim (K : H →L⋆[ℂ] H)
    (hK : ∀ x, K (K x) = x)
    (hinner : ∀ x y, ⟪K x, K y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (S : H →L[ℂ] H) (hs : Reciprocal K S)
    (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im)
    (b : ℝ) (hb : 0 < b) (N : ℕ → ℕ) (hN : ∀ i, N i ≤ i)
    (u v p q : ∀ i : ℕ, Fin (N i) → H)
    (hu : ∀ i, Orthonormal ℂ (u i)) (hv : ∀ i, Orthonormal ℂ (v i))
    (X Y D F : ∀ i : ℕ, Matrix (Fin (N i)) (Fin (N i)) ℂ) :
    ∃ (T χ : H →L[ℂ] H) (η c : ℝ),
      0 < η ∧ 0 < c ∧ ‖T‖ ≤ b ∧ Reciprocal K T ∧ Reciprocal K χ ∧
      (∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) ∧
      (∀ e j, j = χ (e + S j) ↔ j = T e) ∧
      ∀ᶠ i in atTop,
        let R := Y i * compression (u i) (v i) T * X i
        let a := (c / ((i : ℝ) + 1) ^ 15) ^ N i
        a * (‖(Y i).det‖ * ‖(X i).det‖) ≤ ‖R.det‖ ∧
        a * (‖(Y i).det‖ * ‖(X i).det‖) ≤ ‖(D i + R).det‖ ∧
        a * ‖(F i).det‖ ≤ ‖(F i + compression (p i) (q i) T).det‖ := by
  let κ : RelayCore.Conjugation H := ⟨K, hK, hinner⟩
  have hs' : RelayCore.IsReciprocal κ S := ContinuousLinearMap.ext hs
  obtain ⟨α, hα, build⟩ := realize κ S hs' hrad hb
  obtain ⟨E, c, hc, hc', hE, hn, he⟩ := perturbation_dim N hN κ u v hu hv hα
  let T₀ := center α + E
  let M (i : ℕ) := compression (u i) (v i) T₀
  let P (i : ℕ) := compression (p i) (q i) T₀
  obtain ⟨z, hz, hz', hphase⟩ :=
    common_phase_dim N hN D (fun i => Y i * M i * X i) F P
  obtain ⟨hr, hb'⟩ := small_rotation κ hα hE hn hz hz'
  obtain ⟨χ, η, hη, ht, ht', hχ, hpass, heq⟩ := build (z • T₀) hr hb'
  refine ⟨z • T₀, χ, η, c, hη, hc, ht,
    fun x => DFunLike.congr_fun ht' x,
    fun x => DFunLike.congr_fun hχ x, hpass, heq, ?_⟩
  filter_upwards [he, hphase] with i hm hg
  simp only [comp_smul]
  exact comparisons_dim (i := i) (M i) (P i) (X i) (Y i) (D i) (F i)
    hc hc' hz hm hg.1 hg.2

end PassiveRelay
end
