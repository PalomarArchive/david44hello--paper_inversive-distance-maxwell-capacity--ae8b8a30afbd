/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.OneSided

/-! The Möbius involution on `ℓ²`: symmetry, comparison with the degree. -/

@[expose] public section

open scoped Nat ENNReal NNReal

namespace MaxwellCapacity

/-- `V` is the operator of order `μ` and parameter `s`: it maps the vector `(√C(i+2μ, i) z^i)_i` to a multiple of the vector of
the point `(s - z) / (1 - s z)`. -/
def IsMoebius (μ : ℕ) (s : ℝ) (V : Seq2 →L[ℝ] Seq2) : Prop :=
  ∀ (z : ℝ) (x y : Seq2), |z| < 1 → (∀ i, x i = √((i + 2 * μ).choose i : ℝ) * z ^ i) →
    (∀ i, y i = √((i + 2 * μ).choose i : ℝ) * ((s - z) / (1 - s * z)) ^ i) →
      V x = (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) • y

private theorem moebius_base_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < 1 - s ^ 2 := by
  have h : 0 < (1 - s) * (1 + s) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

private theorem moebius_denom_pos {s z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    0 < 1 - s * z := by
  have hz1 : z < 1 := (abs_lt.mp hz).2
  have h : 0 < s * (1 - z) := mul_pos hs (sub_pos.mpr hz1)
  nlinarith

private theorem moebius_transform_mem {s z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    |(s - z) / (1 - s * z)| < 1 := by
  have hd : 0 < 1 - s * z := moebius_denom_pos hs hs1 hz
  obtain ⟨hz0, hz1⟩ := abs_lt.mp hz
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ hd).2
    have h : 0 < (1 + s) * (1 - z) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · apply (div_lt_iff₀ hd).2
    have h : 0 < (1 - s) * (1 + z) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

private theorem moebius_one_sub_transform {s z : ℝ}
    (hd : 1 - s * z ≠ 0) :
    1 - s * ((s - z) / (1 - s * z)) =
      (1 - s ^ 2) / (1 - s * z) := by
  field_simp [hd] <;> ring

private theorem moebius_transform_involutive {s z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    (s - (s - z) / (1 - s * z)) /
        (1 - s * ((s - z) / (1 - s * z))) = z := by
  have hd : 1 - s * z ≠ 0 := ne_of_gt (moebius_denom_pos hs hs1 hz)
  have hb : 1 - s ^ 2 ≠ 0 := ne_of_gt (moebius_base_pos hs hs1)
  rw [moebius_one_sub_transform hd]
  field_simp [hd, hb] <;> ring

/-- The two-variable denominator identity for the Möbius transformation. -/
private theorem moebius_transform_kernel {s z w : ℝ}
    (hdz : 1 - s * z ≠ 0) (hdw : 1 - s * w ≠ 0) :
    1 - ((s - z) / (1 - s * z)) * ((s - w) / (1 - s * w)) =
      (1 - s ^ 2) * (1 - z * w) / ((1 - s * z) * (1 - s * w)) := by
  field_simp [hdz, hdw] <;> ring

private theorem moebius_multiplier_product (μ : ℕ) {s z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) *
        (√(1 - s ^ 2) ^ (2 * μ + 1) /
          (1 - s * ((s - z) / (1 - s * z))) ^ (2 * μ + 1)) = 1 := by
  have hp : 0 < 1 - s ^ 2 := moebius_base_pos hs hs1
  have hb : 1 - s ^ 2 ≠ 0 := ne_of_gt hp
  have hd : 1 - s * z ≠ 0 := ne_of_gt (moebius_denom_pos hs hs1 hz)
  have hroot : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := by
    simpa only [pow_two] using Real.sq_sqrt hp.le
  have hden :
      (1 - s * z) * (1 - s * ((s - z) / (1 - s * z))) =
        1 - s ^ 2 := by
    rw [moebius_one_sub_transform hd]
    field_simp [hd] <;> ring
  calc
    (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) *
        (√(1 - s ^ 2) ^ (2 * μ + 1) /
          (1 - s * ((s - z) / (1 - s * z))) ^ (2 * μ + 1)) =
        (√(1 - s ^ 2) * √(1 - s ^ 2)) ^ (2 * μ + 1) /
          ((1 - s * z) *
            (1 - s * ((s - z) / (1 - s * z)))) ^ (2 * μ + 1) := by
      simp only [div_mul_div_comm, mul_pow]
    _ = 1 := by
      rw [hroot, hden]
      exact div_self (pow_ne_zero _ hb)

/-- The multipliers precisely cancel the change in the Gram kernel. -/
private theorem moebius_weighted_kernel (μ : ℕ) {s z w : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) (hw : |w| < 1) :
    (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) *
        ((√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * w) ^ (2 * μ + 1)) *
          (1 /
            (1 - ((s - z) / (1 - s * z)) *
              ((s - w) / (1 - s * w))) ^ (2 * μ + 1))) =
      1 / (1 - z * w) ^ (2 * μ + 1) := by
  have hp : 0 < 1 - s ^ 2 := moebius_base_pos hs hs1
  have hb : 1 - s ^ 2 ≠ 0 := ne_of_gt hp
  have hdz : 1 - s * z ≠ 0 := ne_of_gt (moebius_denom_pos hs hs1 hz)
  have hdw : 1 - s * w ≠ 0 := ne_of_gt (moebius_denom_pos hs hs1 hw)
  have hzw : |z * w| < 1 := by
    rw [abs_mul]
    calc
      |z| * |w| ≤ |z| * 1 :=
        mul_le_mul_of_nonneg_left hw.le (abs_nonneg _)
      _ < 1 := by simpa only [mul_one] using hz
  have ht : 1 - z * w ≠ 0 := by
    have hlt : z * w < 1 := (abs_lt.mp hzw).2
    linarith
  have hroot : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := by
    simpa only [pow_two] using Real.sq_sqrt hp.le
  have hden :
      (1 - s * z) * (1 - s * w) *
          (1 - ((s - z) / (1 - s * z)) *
            ((s - w) / (1 - s * w))) =
        (1 - s ^ 2) * (1 - z * w) := by
    rw [moebius_transform_kernel hdz hdw]
    field_simp [hdz, hdw] <;> ring
  calc
    (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) *
        ((√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * w) ^ (2 * μ + 1)) *
          (1 /
            (1 - ((s - z) / (1 - s * z)) *
              ((s - w) / (1 - s * w))) ^ (2 * μ + 1))) =
        (√(1 - s ^ 2) * √(1 - s ^ 2)) ^ (2 * μ + 1) /
          ((1 - s * z) * (1 - s * w) *
            (1 - ((s - z) / (1 - s * z)) *
              ((s - w) / (1 - s * w)))) ^ (2 * μ + 1) := by
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul]
      <;> ring
    _ = (1 - s ^ 2) ^ (2 * μ + 1) /
        ((1 - s ^ 2) * (1 - z * w)) ^ (2 * μ + 1) := by
      rw [hroot, hden]
    _ = 1 / (1 - z * w) ^ (2 * μ + 1) := by
      rw [mul_pow]
      field_simp [hb, ht] <;> ring

private theorem moebius_choose_symm (μ i : ℕ) :
    (i + 2 * μ).choose i = (i + 2 * μ).choose (2 * μ) := by
  have h := Nat.choose_symm (show i ≤ i + 2 * μ by omega)
  first
  | simpa using h
  | simpa using h.symm

/-- Summability supplied directly by the binomial generating function. -/
private theorem moebius_choose_summable (μ : ℕ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun i : ℕ => ((i + 2 * μ).choose (2 * μ) : ℝ) * r ^ i) := by
  exact summable_choose_mul_geometric_of_norm_lt_one (2 * μ)
    (by simpa only [Real.norm_eq_abs] using hr)

private theorem moebius_coherent_square (μ i : ℕ) (z : ℝ) :
    (√((i + 2 * μ).choose i : ℝ) * z ^ i) ^ 2 =
      ((i + 2 * μ).choose (2 * μ) : ℝ) * (z ^ 2) ^ i := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), moebius_choose_symm]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i 2]

private theorem moebius_coherent_mul (μ i : ℕ) (z w : ℝ) :
    (√((i + 2 * μ).choose i : ℝ) * z ^ i) *
        (√((i + 2 * μ).choose i : ℝ) * w ^ i) =
      ((i + 2 * μ).choose (2 * μ) : ℝ) * (z * w) ^ i := by
  calc
    (√((i + 2 * μ).choose i : ℝ) * z ^ i) *
        (√((i + 2 * μ).choose i : ℝ) * w ^ i) =
        (√((i + 2 * μ).choose i : ℝ)) ^ 2 * (z * w) ^ i := by
      rw [mul_pow]
      ring
    _ = ((i + 2 * μ).choose (2 * μ) : ℝ) * (z * w) ^ i := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), moebius_choose_symm]

private theorem moebius_coherent_mem (μ : ℕ) {z : ℝ} (hz : |z| < 1) :
    Memℓp (fun i : ℕ => √((i + 2 * μ).choose i : ℝ) * z ^ i) 2 := by
  have hzsq : |z ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg z)]
    have hprod : 0 < (1 - z) * (1 + z) :=
      mul_pos (by linarith [(abs_lt.mp hz).2])
        (by linarith [(abs_lt.mp hz).1])
    nlinarith
  have hsum := moebius_choose_summable μ hzsq
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by
    norm_num
  have hterm (i : ℕ) :
      ‖√((i + 2 * μ).choose i : ℝ) * z ^ i‖ ^ (2 : ℝ≥0∞).toReal =
        ((i + 2 * μ).choose (2 * μ) : ℝ) * (z ^ 2) ^ i := by
    rw [htwo, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact moebius_coherent_square μ i z
  simpa only [hterm] using hsum

private noncomputable def moebiusVector (μ : ℕ)
    (z : {z : ℝ // |z| < 1}) : Seq2 :=
  ⟨fun i => √((i + 2 * μ).choose i : ℝ) * (z : ℝ) ^ i,
    moebius_coherent_mem μ z.property⟩

private theorem moebiusVector_apply (μ : ℕ)
    (z : {z : ℝ // |z| < 1}) (i : ℕ) :
    moebiusVector μ z i = √((i + 2 * μ).choose i : ℝ) * (z : ℝ) ^ i := by
  rfl

/-- The Gram kernel of the coherent vectors. -/
private theorem moebiusVector_gram (μ : ℕ)
    (z w : {z : ℝ // |z| < 1}) :
    inner ℝ (moebiusVector μ z) (moebiusVector μ w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * μ + 1) := by
  have hzw : |(z : ℝ) * (w : ℝ)| < 1 := by
    rw [abs_mul]
    calc
      |(z : ℝ)| * |(w : ℝ)| ≤ |(z : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left w.property.le (abs_nonneg _)
      _ < 1 := by simpa only [mul_one] using z.property
  have hnorm : ‖(z : ℝ) * (w : ℝ)‖ < 1 := by
    simpa only [Real.norm_eq_abs] using hzw
  calc
    inner ℝ (moebiusVector μ z) (moebiusVector μ w) =
        ∑' i : ℕ, ((i + 2 * μ).choose (2 * μ) : ℝ) *
          ((z : ℝ) * (w : ℝ)) ^ i := by
      rw [lp.inner_eq_tsum]
      apply tsum_congr
      intro i
      first
      | change
          (√((i + 2 * μ).choose i : ℝ) * (z : ℝ) ^ i) *
              (√((i + 2 * μ).choose i : ℝ) * (w : ℝ) ^ i) = _
        exact moebius_coherent_mul μ i (z : ℝ) (w : ℝ)
      | change
          (√((i + 2 * μ).choose i : ℝ) * (w : ℝ) ^ i) *
              (√((i + 2 * μ).choose i : ℝ) * (z : ℝ) ^ i) = _
        simpa only [mul_comm] using
          moebius_coherent_mul μ i (w : ℝ) (z : ℝ)
    _ = 1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * μ + 1) :=
      tsum_choose_mul_geometric_of_norm_lt_one (2 * μ) hnorm

set_option maxHeartbeats 800000 in
/-- Scalar power-series uniqueness, isolated from the Hilbert-space argument. -/
private theorem moebius_scalar_series_unique (c : ℕ → ℝ)
    (hc : ∀ z : ℝ, |z| < 1 → HasSum (fun i : ℕ => c i * z ^ i) 0) :
    ∀ i, c i = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ c
  have hsum :
      Summable (fun n : ℕ => ‖p n‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ n) := by
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (hc (1 / 2) (by norm_num)).summable.norm
  have hr : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_summable hsum
  have hball :
      HasFPowerSeriesOnBall (0 : ℝ → ℝ) p 0
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine
      { r_le := hr
        r_pos := by norm_num
        hasSum := ?_ }
    intro z hz
    have hzhalf : ‖z‖₊ < (1 / 2 : ℝ≥0) :=
      ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hz)
    have hzreal : ‖z‖ < (1 / 2 : ℝ) := by
      exact_mod_cast hzhalf
    have hz1 : |z| < 1 := by
      rw [Real.norm_eq_abs] at hzreal
      linarith
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Pi.zero_apply] using hc z hz1
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 :=
    ⟨((1 / 2 : ℝ≥0) : ℝ≥0∞), hball⟩
  have hc0 : c = 0 := by
    simpa only [p, FormalMultilinearSeries.ofScalars_series_eq_zero] using hp.eq_zero
  intro i
  exact congrFun hc0 i

/-- A vector orthogonal to every coherent vector has every coordinate zero. -/
private theorem moebiusVector_orthogonal_zero (μ : ℕ) (v : Seq2)
    (hv : ∀ z, inner ℝ v (moebiusVector μ z) = 0) :
    v = 0 := by
  have hterm (z : ℝ) (hz : |z| < 1) (i : ℕ) :
      inner ℝ (v i) (moebiusVector μ ⟨z, hz⟩ i) =
        (v i * √((i + 2 * μ).choose i : ℝ)) * z ^ i := by
    first
    | change v i * (√((i + 2 * μ).choose i : ℝ) * z ^ i) = _
      ring
    | change (√((i + 2 * μ).choose i : ℝ) * z ^ i) * v i = _
      ring
  have hseries (z : ℝ) (hz : |z| < 1) :
      HasSum
        (fun i : ℕ => (v i * √((i + 2 * μ).choose i : ℝ)) * z ^ i) 0 := by
    have h := lp.hasSum_inner (𝕜 := ℝ) v (moebiusVector μ ⟨z, hz⟩)
    simpa only [hterm z hz, hv ⟨z, hz⟩] using h
  have hcoeff :
      ∀ i : ℕ, v i * √((i + 2 * μ).choose i : ℝ) = 0 :=
    moebius_scalar_series_unique
      (fun i : ℕ => v i * √((i + 2 * μ).choose i : ℝ)) hseries
  ext i
  change v i = 0
  have hchoose : 0 < ((i + 2 * μ).choose i : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show i ≤ i + 2 * μ by omega))
  have hsqrt : √((i + 2 * μ).choose i : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hchoose)
  exact (mul_eq_zero.mp (hcoeff i)).resolve_right hsqrt

/-- The remaining coherent-family issue is totality, independently of the
construction and square summability of its vectors. -/
private theorem moebiusVector_total (μ : ℕ) :
    ∀ A B : Seq2 →L[ℝ] Seq2,
      (∀ z, A (moebiusVector μ z) = B (moebiusVector μ z)) → A = B := by
  intro A B hAB
  have hdense :
      Dense (Submodule.span ℝ (Set.range (moebiusVector μ)) : Set Seq2) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff]
    apply le_antisymm ?_ bot_le
    intro v hv
    change v = 0
    apply moebiusVector_orthogonal_zero μ v
    intro z
    rw [real_inner_comm]
    exact hv (moebiusVector μ z) (Submodule.subset_span ⟨z, rfl⟩)
  have hspan :
      ∀ x : Seq2, x ∈ Submodule.span ℝ (Set.range (moebiusVector μ)) →
        A x = B x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact hAB z
    | zero =>
        simp
    | add x y hx hy ihx ihy =>
        simp only [map_add, ihx, ihy]
    | smul a x hx ih =>
        simp only [map_smul, ih]
  have hsubset :
      closure (Submodule.span ℝ (Set.range (moebiusVector μ)) : Set Seq2) ⊆
        {x : Seq2 | A x = B x} :=
    closure_minimal hspan (isClosed_eq A.continuous B.continuous)
  apply ContinuousLinearMap.ext
  intro x
  exact hsubset (hdense x)

/-- The coherent vectors exist and determine every continuous linear map.
Square summability is supplied by the binomial generating function. -/
private theorem moebius_test_family (μ : ℕ) :
    ∃ k : {z : ℝ // |z| < 1} → Seq2,
      (∀ z i, k z i = √((i + 2 * μ).choose i : ℝ) * (z : ℝ) ^ i) ∧
      (∀ A B : Seq2 →L[ℝ] Seq2, (∀ z, A (k z) = B (k z)) → A = B) := by
  exact ⟨moebiusVector μ, moebiusVector_apply μ, moebiusVector_total μ⟩

/-- A linear range that determines continuous endomorphisms is dense. -/
private theorem moebius_dense_range_of_determining
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E →ₗ[ℝ] Seq2)
    (htotal : ∀ A B : Seq2 →L[ℝ] Seq2,
      (∀ u, A (e u) = B (e u)) → A = B) :
    DenseRange e := by
  change Dense (Set.range e)
  change Dense ((LinearMap.range e : Submodule ℝ Seq2) : Set Seq2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm ?_ bot_le
  intro v hv
  change v = 0
  have hv' : ∀ u : E, inner ℝ v (e u) = 0 := by
    intro u
    rw [real_inner_comm]
    exact hv (e u) ⟨u, rfl⟩
  let T : Seq2 →L[ℝ] Seq2 :=
    { toFun := fun w => inner ℝ v w • v
      map_add' := by
        intro w₁ w₂
        simp only [inner_add_right, add_smul]
      map_smul' := by
        intro a w
        simp [real_inner_smul_right, smul_smul]
      cont := by
        fun_prop }
  have hT : T = 0 := by
    apply htotal T 0
    intro u
    change inner ℝ v (e u) • v = 0
    rw [hv' u, zero_smul]
  have hzero : inner ℝ v v • v = 0 := by
    change T v = 0
    exact congrArg (fun S : Seq2 →L[ℝ] Seq2 => S v) hT
  rcases smul_eq_zero.mp hzero with hinner | hvzero
  · exact inner_self_eq_zero.mp hinner
  · exact hvzero

/-- The functional-analytic extension step, separated from the Möbius algebra.
A Gram-preserving correspondence on a total family extends isometrically. -/
private theorem moebius_extend_gram {ι : Type*} (k h : ι → Seq2)
    (htotal : ∀ A B : Seq2 →L[ℝ] Seq2,
      (∀ z, A (k z) = B (k z)) → A = B)
    (hgram : ∀ z w, inner ℝ (h z) (h w) = inner ℝ (k z) (k w)) :
    ∃ W : Seq2 →L[ℝ] Seq2,
      (∀ z, W (k z) = h z) ∧
      ∀ x y : Seq2, inner ℝ (W x) (W y) = inner ℝ x y := by
  let R : Submodule ℝ (Seq2 × Seq2) :=
    Submodule.span ℝ (Set.range fun z : ι => (k z, h z))
  have hR : ∀ p ∈ R, ∀ q ∈ R,
      inner ℝ p.1 q.1 = inner ℝ p.2 q.2 := by
    intro p hp
    change p ∈ Submodule.span ℝ (Set.range fun z : ι => (k z, h z)) at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨z, rfl⟩ := hp
        intro q hq
        change q ∈ Submodule.span ℝ (Set.range fun z : ι => (k z, h z)) at hq
        induction hq using Submodule.span_induction with
        | mem q hq =>
            obtain ⟨w, rfl⟩ := hq
            exact (hgram z w).symm
        | zero =>
            change inner ℝ (k z) (0 : Seq2) = inner ℝ (h z) (0 : Seq2)
            simp
        | add q r hq hr ihq ihr =>
            change inner ℝ (k z) (q.1 + r.1) =
              inner ℝ (h z) (q.2 + r.2)
            simp only [inner_add_right, ihq, ihr]
        | smul a q hq ih =>
            change inner ℝ (k z) (a • q.1) = inner ℝ (h z) (a • q.2)
            simp only [real_inner_smul_right, ih]
    | zero =>
        intro q hq
        change inner ℝ (0 : Seq2) q.1 = inner ℝ (0 : Seq2) q.2
        simp
    | add p r hp hr ihp ihr =>
        intro q hq
        change inner ℝ (p.1 + r.1) q.1 = inner ℝ (p.2 + r.2) q.2
        simp only [inner_add_left, ihp q hq, ihr q hq]
    | smul a p hp ih =>
        intro q hq
        change inner ℝ (a • p.1) q.1 = inner ℝ (a • p.2) q.2
        simp only [real_inner_smul_left, ih q hq]
  let e : R →ₗ[ℝ] Seq2 :=
    { toFun := fun p => p.1.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f : R →ₗ[ℝ] Seq2 :=
    { toFun := fun p => p.1.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let p : ι → R := fun z =>
    ⟨(k z, h z), Submodule.subset_span ⟨z, rfl⟩⟩
  have hnorm : ∀ u : R, ‖f u‖ = ‖e u‖ := by
    intro u
    have hi := hR u.1 u.2 u.1 u.2
    change inner ℝ (e u) (e u) = inner ℝ (f u) (f u) at hi
    have hs : ‖e u‖ ^ 2 = ‖f u‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using hi
    calc
      ‖f u‖ = √(‖f u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(‖e u‖ ^ 2) := congrArg Real.sqrt hs.symm
      _ = ‖e u‖ := Real.sqrt_sq (norm_nonneg _)
  have hdet : ∀ A B : Seq2 →L[ℝ] Seq2,
      (∀ u, A (e u) = B (e u)) → A = B := by
    intro A B hAB
    apply htotal A B
    intro z
    exact hAB (p z)
  have hdense : DenseRange e := moebius_dense_range_of_determining e hdet
  let W : Seq2 →ₗᵢ[ℝ] Seq2 :=
    f.extendOfIsometry (e := e) hdense hnorm
  refine ⟨W.toContinuousLinearMap, ?_, ?_⟩
  · intro z
    change W (e (p z)) = f (p z)
    exact f.extendOfIsometry_eq hdense hnorm (p z)
  · intro x y
    exact W.inner_map_map x y

/-- The construction step, with inner-product preservation retained.
It requires isometric extension of the coherent-family correspondence. -/
private theorem exists_inner_preserving_moebius
    (μ : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ W : Seq2 →L[ℝ] Seq2, IsMoebius μ s W ∧
      ∀ x y : Seq2, inner ℝ (W x) (W y) = inner ℝ x y := by
  let h : {z : ℝ // |z| < 1} → Seq2 := fun z =>
    (√(1 - s ^ 2) ^ (2 * μ + 1) /
        (1 - s * (z : ℝ)) ^ (2 * μ + 1)) •
      moebiusVector μ
        ⟨(s - (z : ℝ)) / (1 - s * (z : ℝ)),
          moebius_transform_mem hs hs1 z.property⟩
  have hgram : ∀ z w,
      inner ℝ (h z) (h w) =
        inner ℝ (moebiusVector μ z) (moebiusVector μ w) := by
    intro z w
    dsimp only [h]
    simp only [real_inner_smul_left, real_inner_smul_right, moebiusVector_gram]
    simpa only [mul_left_comm] using
      moebius_weighted_kernel μ hs hs1 z.property w.property
  obtain ⟨W, hW, hinner⟩ :=
    moebius_extend_gram (moebiusVector μ) h (moebiusVector_total μ) hgram
  refine ⟨W, ?_, hinner⟩
  intro z x y hz hx hy
  let z' : {z : ℝ // |z| < 1} := ⟨z, hz⟩
  let w' : {z : ℝ // |z| < 1} :=
    ⟨(s - z) / (1 - s * z), moebius_transform_mem hs hs1 hz⟩
  have hx' : x = moebiusVector μ z' := by
    ext i
    exact (hx i).trans (moebiusVector_apply μ z' i).symm
  have hy' : y = moebiusVector μ w' := by
    ext i
    exact (hy i).trans (moebiusVector_apply μ w' i).symm
  rw [hx', hy']
  exact hW z'

theorem exists_moebius (μ : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : ∃ V : Seq2 →L[ℝ] Seq2, IsMoebius μ s V := by
  obtain ⟨V, hV, _⟩ := exists_inner_preserving_moebius μ s hs hs1
  exact ⟨V, hV⟩

private theorem moebius_unique {μ : ℕ} {s : ℝ}
    {V W : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1)
    (hV : IsMoebius μ s V) (hW : IsMoebius μ s W) :
    V = W := by
  obtain ⟨k, hk, htotal⟩ := moebius_test_family μ
  apply htotal V W
  intro z
  let w : {z : ℝ // |z| < 1} :=
    ⟨(s - (z : ℝ)) / (1 - s * (z : ℝ)),
      moebius_transform_mem hs hs1 z.property⟩
  have hVz := hV (z : ℝ) (k z) (k w) z.property (hk z) (hk w)
  have hWz := hW (z : ℝ) (k z) (k w) z.property (hk z) (hk w)
  exact hVz.trans hWz.symm

theorem IsMoebius.involutive {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x : Seq2) : V (V x) = x := by
  obtain ⟨k, hk, htotal⟩ := moebius_test_family μ
  have hcomp : V.comp V = ContinuousLinearMap.id ℝ Seq2 := by
    apply htotal (V.comp V) (ContinuousLinearMap.id ℝ Seq2)
    intro z
    change V (V (k z)) = k z
    let w : {z : ℝ // |z| < 1} :=
      ⟨(s - (z : ℝ)) / (1 - s * (z : ℝ)),
        moebius_transform_mem hs hs1 z.property⟩
    have hback :
        (s - (w : ℝ)) / (1 - s * (w : ℝ)) = (z : ℝ) := by
      exact moebius_transform_involutive hs hs1 z.property
    have hback_coords :
        ∀ i, k z i =
          √((i + 2 * μ).choose i : ℝ) *
            ((s - (w : ℝ)) / (1 - s * (w : ℝ))) ^ i := by
      intro i
      rw [hback]
      exact hk z i
    have hforward :=
      hV (z : ℝ) (k z) (k w) z.property (hk z) (hk w)
    have hreverse :=
      hV (w : ℝ) (k w) (k z) w.property (hk w) hback_coords
    have hscalar :
        (√(1 - s ^ 2) ^ (2 * μ + 1) /
            (1 - s * (z : ℝ)) ^ (2 * μ + 1)) *
          (√(1 - s ^ 2) ^ (2 * μ + 1) /
            (1 - s * (w : ℝ)) ^ (2 * μ + 1)) = 1 := by
      exact moebius_multiplier_product μ hs hs1 z.property
    rw [hforward, map_smul, hreverse, smul_smul, hscalar, one_smul]
  exact congrArg (fun T : Seq2 →L[ℝ] Seq2 => T x) hcomp

theorem IsMoebius.symm {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x y : Seq2) : inner ℝ (V x) y = inner ℝ x (V y) := by
  obtain ⟨W, hW, hinner⟩ := exists_inner_preserving_moebius μ s hs hs1
  have hVW : V = W := moebius_unique hs hs1 hV hW
  have hpres (u v : Seq2) :
      inner ℝ (V u) (V v) = inner ℝ u v := by
    rw [hVW]
    exact hinner u v
  have hVV : V (V y) = y := IsMoebius.involutive hs hs1 hV y
  calc
    inner ℝ (V x) y = inner ℝ (V x) (V (V y)) := by rw [hVV]
    _ = inner ℝ x (V y) := hpres x (V y)

/-- Symmetry and involutivity give preservation of the inner product. -/
private theorem moebius_inner_map {μ : ℕ} {s : ℝ}
    {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x y : Seq2) :
    inner ℝ (V x) (V y) = inner ℝ x y := by
  rw [IsMoebius.symm hs hs1 hV x (V y),
    IsMoebius.involutive hs hs1 hV y]

/-- A weighted arithmetic-geometric mean estimate for one adjacent pair.
The asymmetric weights telescope exactly in a finite sum. -/
private theorem moebius_adjacent_bound (μ i : ℕ) (a b : ℝ) :
    2 * √(((i : ℝ) + 1) * ((i : ℝ) + 2 * μ + 1)) * |a| * |b| ≤
      ((i : ℝ) + 2 * μ + 1) * a ^ 2 + ((i : ℝ) + 1) * b ^ 2 := by
  have hA : 0 ≤ (i : ℝ) + 1 := by positivity
  have hB : 0 ≤ (i : ℝ) + 2 * μ + 1 := by positivity
  have hAsq :
      (√((i : ℝ) + 1) * |b|) ^ 2 = ((i : ℝ) + 1) * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, sq_abs]
  have hBsq :
      (√((i : ℝ) + 2 * μ + 1) * |a|) ^ 2 =
        ((i : ℝ) + 2 * μ + 1) * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB, sq_abs]
  calc
    2 * √(((i : ℝ) + 1) * ((i : ℝ) + 2 * μ + 1)) * |a| * |b| =
        2 * (√((i : ℝ) + 2 * μ + 1) * |a|) *
          (√((i : ℝ) + 1) * |b|) := by
      rw [Real.sqrt_mul hA]
      ring
    _ ≤ ((i : ℝ) + 2 * μ + 1) * a ^ 2 +
        ((i : ℝ) + 1) * b ^ 2 := by
      nlinarith [sq_nonneg
        (√((i : ℝ) + 2 * μ + 1) * |a| -
          √((i : ℝ) + 1) * |b|)]

/-- The finite adjacent-pair estimate, keeping the endpoint term explicit. -/
private theorem moebius_adjacent_sum_aux (μ n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range n,
      2 * √(((i : ℝ) + 1) * ((i : ℝ) + 2 * μ + 1)) *
        |u i| * |u (i + 1)|) ≤
      2 * (∑ i ∈ Finset.range n,
        ((i : ℝ) + μ + 1 / 2) * u i ^ 2) +
          (n : ℝ) * u n ^ 2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ i ∈ Finset.range n,
          2 * √(((i : ℝ) + 1) * ((i : ℝ) + 2 * μ + 1)) *
            |u i| * |u (i + 1)|) +
            2 * √(((n : ℝ) + 1) * ((n : ℝ) + 2 * μ + 1)) *
              |u n| * |u (n + 1)| ≤
            (2 * (∑ i ∈ Finset.range n,
              ((i : ℝ) + μ + 1 / 2) * u i ^ 2) +
                (n : ℝ) * u n ^ 2) +
              (((n : ℝ) + 2 * μ + 1) * u n ^ 2 +
                ((n : ℝ) + 1) * u (n + 1) ^ 2) :=
          add_le_add ih (moebius_adjacent_bound μ n (u n) (u (n + 1)))
        _ = 2 * ((∑ i ∈ Finset.range n,
              ((i : ℝ) + μ + 1 / 2) * u i ^ 2) +
                ((n : ℝ) + μ + 1 / 2) * u n ^ 2) +
              ((n + 1 : ℕ) : ℝ) * u (n + 1) ^ 2 := by
          push_cast
          ring

/-- The off-diagonal quadratic form is bounded by twice the degree form,
already at the level of finite sums. -/
private theorem moebius_adjacent_sum_le (μ n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range n,
      2 * √(((i : ℝ) + 1) * ((i : ℝ) + 2 * μ + 1)) *
        |u i| * |u (i + 1)|) ≤
      2 * (∑ i ∈ Finset.range (n + 1),
        ((i : ℝ) + μ + 1 / 2) * u i ^ 2) := by
  calc
    _ ≤ 2 * (∑ i ∈ Finset.range n,
          ((i : ℝ) + μ + 1 / 2) * u i ^ 2) +
            (n : ℝ) * u n ^ 2 :=
      moebius_adjacent_sum_aux μ n u
    _ ≤ 2 * (∑ i ∈ Finset.range (n + 1),
          ((i : ℝ) + μ + 1 / 2) * u i ^ 2) := by
      rw [Finset.sum_range_succ]
      have hw : (n : ℝ) ≤ 2 * ((n : ℝ) + μ + 1 / 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) μ]
      have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg (u n))
      nlinarith

/-- A uniform bound on finite sums supplies both summability and the bound
on the infinite sum. No summability of the output is needed in advance. -/
private theorem moebius_summable_of_finite_bound (f : ℕ → ℝ) (B : ℝ)
    (hnonneg : ∀ i, 0 ≤ f i)
    (hbound : ∀ t : Finset ℕ, ∑ i ∈ t, f i ≤ B) :
    Summable f ∧ ∑' i, f i ≤ B := by
  have hsum : Summable f := summable_of_sum_le hnonneg hbound
  refine ⟨hsum, ?_⟩
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall fun n => hbound (Finset.range n)

/-- Coordinate evaluation is an inner product with a standard basis vector. -/
private theorem moebius_inner_single (x : Seq2) (i : ℕ) :
    inner ℝ (lp.single 2 i (1 : ℝ) : Seq2) x = x i := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single i]
  · have hone : (lp.single 2 i (1 : ℝ) : Seq2) i = 1 := by
      simp [lp.single_apply]
    rw [hone]
    first
    | change x i * 1 = x i
      exact mul_one _
    | change 1 * x i = x i
      exact one_mul _
  · intro j hji
    have hzero : (lp.single 2 i (1 : ℝ) : Seq2) j = 0 := by
      simp [lp.single_apply, hji, Ne.symm hji]
    rw [hzero]
    simp

private theorem moebius_coordinate_continuous (i : ℕ) :
    Continuous (fun x : Seq2 => x i) := by
  have h : Continuous (fun x : Seq2 =>
      inner ℝ (lp.single 2 i (1 : ℝ) : Seq2) x) :=
    continuous_const.inner continuous_id
  simpa only [moebius_inner_single] using h

/-! ### The degree identity `Λ V e_j = V A e_j`, read coordinate by coordinate

The entries of row `i`, weighted by `√C(j+2μ, j)`, are the coefficients of a power series `A` in `z` that satisfies
`(1 - s z)^(2μ+1+i) A = c (s - z)^i`. The derivative gives a three-term recursion of the entries. -/

section DegreeIdentity

open PowerSeries

private theorem moebius_hasSum_C_mul (a : ℝ) (A : PowerSeries ℝ) {z F : ℝ}
    (h : HasSum (fun j : ℕ => coeff j A * z ^ j) F) :
    HasSum (fun j : ℕ => coeff j (C a * A) * z ^ j) (a * F) := by
  simpa only [coeff_C_mul, mul_assoc] using h.mul_left a

private theorem moebius_hasSum_X_mul (A : PowerSeries ℝ) {z F : ℝ}
    (h : HasSum (fun j : ℕ => coeff j A * z ^ j) F) :
    HasSum (fun j : ℕ => coeff j (X * A) * z ^ j) (z * F) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, coeff_zero_X_mul, zero_mul, sub_zero, coeff_succ_X_mul]
  have hterm : (fun j : ℕ => coeff j A * z ^ (j + 1)) = fun j : ℕ => z * (coeff j A * z ^ j) := by
    funext j
    ring
  rw [hterm]
  exact h.mul_left z

private theorem moebius_hasSum_sub (A B : PowerSeries ℝ) {z F G : ℝ}
    (hA : HasSum (fun j : ℕ => coeff j A * z ^ j) F)
    (hB : HasSum (fun j : ℕ => coeff j B * z ^ j) G) :
    HasSum (fun j : ℕ => coeff j (A - B) * z ^ j) (F - G) := by
  simpa only [map_sub, sub_mul] using hA.sub hB

private theorem moebius_hasSum_C (a z : ℝ) :
    HasSum (fun j : ℕ => coeff j (C a : PowerSeries ℝ) * z ^ j) a := by
  have h := hasSum_single (f := fun j : ℕ => coeff j (C a : PowerSeries ℝ) * z ^ j) 0
    (fun j hj => by simp [coeff_C, hj])
  simpa using h

private theorem moebius_hasSum_denom_pow (s : ℝ) (A : PowerSeries ℝ) {z F : ℝ}
    (h : HasSum (fun j : ℕ => coeff j A * z ^ j) F) (M : ℕ) :
    HasSum (fun j : ℕ => coeff j ((1 - C s * X) ^ M * A) * z ^ j) ((1 - s * z) ^ M * F) := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
      have hstep := moebius_hasSum_sub _ _ ih
        (moebius_hasSum_C_mul s _ (moebius_hasSum_X_mul _ ih))
      have hA : (1 - C s * X) ^ (M + 1) * A =
          (1 - C s * X) ^ M * A - C s * (X * ((1 - C s * X) ^ M * A)) := by
        ring
      have hF : (1 - s * z) ^ (M + 1) * F =
          (1 - s * z) ^ M * F - s * (z * ((1 - s * z) ^ M * F)) := by
        ring
      rw [hA, hF]
      exact hstep

private theorem moebius_hasSum_numer_pow (s : ℝ) (A : PowerSeries ℝ) {z F : ℝ}
    (h : HasSum (fun j : ℕ => coeff j A * z ^ j) F) (M : ℕ) :
    HasSum (fun j : ℕ => coeff j ((C s - X) ^ M * A) * z ^ j) ((s - z) ^ M * F) := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
      have hstep := moebius_hasSum_sub _ _ (moebius_hasSum_C_mul s _ ih)
        (moebius_hasSum_X_mul _ ih)
      have hA : (C s - X) ^ (M + 1) * A =
          C s * ((C s - X) ^ M * A) - X * ((C s - X) ^ M * A) := by
        ring
      have hF : (s - z) ^ (M + 1) * F =
          s * ((s - z) ^ M * F) - z * ((s - z) ^ M * F) := by
        ring
      rw [hA, hF]
      exact hstep

/-- The coordinate `i` as a linear map. -/
private def moebiusCoord (i : ℕ) : Seq2 →ₗ[ℝ] ℝ :=
  { toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem moebiusCoord_apply (i : ℕ) (x : Seq2) : moebiusCoord i x = x i := rfl

private theorem moebius_single_eq_smul (j : ℕ) (a : ℝ) :
    (lp.single 2 j a : Seq2) = a • (lp.single 2 j (1 : ℝ) : Seq2) := by
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- The generating function of row `i`. -/
private theorem moebius_entry_hasSum {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V) (i : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j : ℕ =>
      (√((j + 2 * μ).choose j : ℝ) * V (lp.single 2 j (1 : ℝ)) i) * z ^ j)
      (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1) *
        (√((i + 2 * μ).choose i : ℝ) * ((s - z) / (1 - s * z)) ^ i)) := by
  have hx := lp.hasSum_single (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num) (moebiusVector μ ⟨z, hz⟩)
  have hVx := (hx.mapL V).map (moebiusCoord i) (moebius_coordinate_continuous i)
  have himage := hV z (moebiusVector μ ⟨z, hz⟩)
    (moebiusVector μ ⟨(s - z) / (1 - s * z), moebius_transform_mem hs hs1 hz⟩) hz
    (moebiusVector_apply μ _) (moebiusVector_apply μ _)
  rw [himage, map_smul, moebiusCoord_apply, moebiusVector_apply, smul_eq_mul] at hVx
  have hterm : (fun j : ℕ =>
      (√((j + 2 * μ).choose j : ℝ) * V (lp.single 2 j (1 : ℝ)) i) * z ^ j) =
      (moebiusCoord i ∘ fun j : ℕ => V (lp.single 2 j (moebiusVector μ ⟨z, hz⟩ j))) := by
    funext j
    rw [Function.comp_apply, moebius_single_eq_smul j (moebiusVector μ ⟨z, hz⟩ j), map_smul, map_smul,
      moebiusCoord_apply,
      moebiusVector_apply, smul_eq_mul]
    ring
  rw [hterm]
  exact hVx

/-- Row `i` as a formal power series. -/
private noncomputable def moebiusRow (μ : ℕ) (V : Seq2 →L[ℝ] Seq2) (i : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun j : ℕ => √((j + 2 * μ).choose j : ℝ) * V (lp.single 2 j (1 : ℝ)) i

private theorem moebiusRow_coeff (μ : ℕ) (V : Seq2 →L[ℝ] Seq2) (i j : ℕ) :
    coeff j (moebiusRow μ V i) =
      √((j + 2 * μ).choose j : ℝ) * V (lp.single 2 j (1 : ℝ)) i := by
  rw [moebiusRow, coeff_mk]

/-- The generating function as an identity of formal power series. -/
private theorem moebiusRow_identity {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V) (i : ℕ) :
    (1 - C s * X) ^ (2 * μ + 1 + i) * moebiusRow μ V i =
      (C s - X) ^ i * C (√(1 - s ^ 2) ^ (2 * μ + 1) * √((i + 2 * μ).choose i : ℝ)) := by
  rw [← sub_eq_zero]
  ext j
  rw [map_zero]
  revert j
  apply moebius_scalar_series_unique
  intro z hz
  have hrow : HasSum (fun j : ℕ => coeff j (moebiusRow μ V i) * z ^ j)
      (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1) *
        (√((i + 2 * μ).choose i : ℝ) * ((s - z) / (1 - s * z)) ^ i)) := by
    simpa only [moebiusRow_coeff] using moebius_entry_hasSum hs hs1 hV i hz
  have h := moebius_hasSum_sub _ _
    (moebius_hasSum_denom_pow s _ hrow (2 * μ + 1 + i))
    (moebius_hasSum_numer_pow s _
      (moebius_hasSum_C (√(1 - s ^ 2) ^ (2 * μ + 1) * √((i + 2 * μ).choose i : ℝ)) z) i)
  have hd : 1 - s * z ≠ 0 := ne_of_gt (moebius_denom_pos hs hs1 hz)
  have hzero :
      (1 - s * z) ^ (2 * μ + 1 + i) *
          (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1) *
            (√((i + 2 * μ).choose i : ℝ) * ((s - z) / (1 - s * z)) ^ i)) -
        (s - z) ^ i * (√(1 - s ^ 2) ^ (2 * μ + 1) * √((i + 2 * μ).choose i : ℝ)) = 0 := by
    have hN : (1 - s * z) ^ (2 * μ + 1) ≠ 0 := pow_ne_zero _ hd
    have hi : (1 - s * z) ^ i ≠ 0 := pow_ne_zero _ hd
    rw [pow_add, div_pow]
    generalize (1 - s * z) ^ (2 * μ + 1) = p at hN ⊢
    generalize (1 - s * z) ^ i = q at hi ⊢
    field_simp
    ring
  rw [hzero] at h
  exact h

/-- The logarithmic derivative of `(s - z)^i / (1 - s z)^M`, without denominators. -/
private theorem moebius_series_ode (s c : ℝ) (M i : ℕ) (A : PowerSeries ℝ)
    (h : (1 - C s * X) ^ M * A = (C s - X) ^ i * C c) :
    (1 - C s * X) * ((C s - X) * derivative A) =
      ((M : PowerSeries ℝ) * C s * (C s - X) - (i : PowerSeries ℝ) * (1 - C s * X)) * A := by
  have hdu : derivative (1 - C s * X : PowerSeries ℝ) = -C s := by
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hdv : derivative (C s - X : PowerSeries ℝ) = -1 := by
    rw [map_sub, derivative_X, derivative_C, zero_sub]
  have hu0 : (1 - C s * X : PowerSeries ℝ) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    simp at this
  have hd := congrArg derivative h
  rw [Derivation.leibniz, Derivation.leibniz, derivative_pow, derivative_pow, derivative_C,
    hdu, hdv, smul_zero, zero_add] at hd
  simp only [smul_eq_mul] at hd
  have hu : (M : PowerSeries ℝ) * (1 - C s * X) ^ (M - 1) * (1 - C s * X) =
      (M : PowerSeries ℝ) * (1 - C s * X) ^ M := by
    cases M with
    | zero => simp
    | succ M => rw [Nat.add_sub_cancel, pow_succ]; ring
  have hv : (i : PowerSeries ℝ) * (C s - X) ^ (i - 1) * (C s - X) =
      (i : PowerSeries ℝ) * (C s - X) ^ i := by
    cases i with
    | zero => simp
    | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring
  apply mul_left_cancel₀ (pow_ne_zero M hu0)
  linear_combination ((1 - C s * X) * (C s - X)) * hd + (A * C s * (C s - X)) * hu -
    (C c * (1 - C s * X)) * hv + ((1 - C s * X) * (i : PowerSeries ℝ)) * h

/-- The three-term recursion of the coefficients, at the constant term. -/
private theorem moebius_coeff_zero (s c : ℝ) (M i : ℕ) (A : PowerSeries ℝ)
    (h : (1 - C s * X) ^ M * A = (C s - X) ^ i * C c) :
    s * coeff 1 A = ((M : ℝ) * s ^ 2 - i) * coeff 0 A := by
  have hode := moebius_series_ode s c M i A h
  have hexp : C s * derivative A + C (-(1 + s ^ 2)) * (X * derivative A) +
      C s * (X * (X * derivative A)) =
      C ((M : ℝ) * s ^ 2 - i) * A + C (((i : ℝ) - M) * s) * (X * A) := by
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_natCast]
    linear_combination hode
  have hcoeff := congrArg (coeff 0) hexp
  simp only [map_add, coeff_C_mul, coeff_zero_X_mul, coeff_derivative] at hcoeff
  norm_num at hcoeff
  rw [coeff_zero_eq_constantCoeff_apply]
  linarith

/-- The three-term recursion of the coefficients. -/
private theorem moebius_coeff_succ (s c : ℝ) (M i : ℕ) (A : PowerSeries ℝ)
    (h : (1 - C s * X) ^ M * A = (C s - X) ^ i * C c) (j : ℕ) :
    s * (((j : ℝ) + 2) * coeff (j + 2) A) =
      ((1 + s ^ 2) * ((j : ℝ) + 1) + ((M : ℝ) * s ^ 2 - i)) * coeff (j + 1) A -
        s * ((j : ℝ) + M - i) * coeff j A := by
  have hode := moebius_series_ode s c M i A h
  have hexp : C s * derivative A + C (-(1 + s ^ 2)) * (X * derivative A) +
      C s * (X * (X * derivative A)) =
      C ((M : ℝ) * s ^ 2 - i) * A + C (((i : ℝ) - M) * s) * (X * A) := by
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_natCast]
    linear_combination hode
  have hXd : coeff j (X * derivative A) = (j : ℝ) * coeff j A := by
    cases j with
    | zero => simp
    | succ j =>
        rw [coeff_succ_X_mul, coeff_derivative]
        push_cast
        ring
  have hcoeff := congrArg (coeff (j + 1)) hexp
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, hXd] at hcoeff
  push_cast at hcoeff
  linear_combination hcoeff

/-- The ratio of adjacent weights. -/
private theorem moebius_weight_succ (μ j : ℕ) :
    ((j : ℝ) + 1) * √((j + 1 + 2 * μ).choose (j + 1) : ℝ) =
      √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * √((j + 2 * μ).choose j : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq (j + 2 * μ) j
  rw [show j + 2 * μ + 1 = j + 1 + 2 * μ by omega] at hnat
  have hreal : ((j : ℝ) + 1 + 2 * μ) * ((j + 2 * μ).choose j : ℝ) =
      ((j + 1 + 2 * μ).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast hnat
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  have hprod : 0 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1) := by positivity
  rw [← Real.sqrt_mul hprod]
  nth_rewrite 1 [← Real.sqrt_sq hj]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  linear_combination (-((j : ℝ) + 1)) * hreal

private theorem moebius_weight_pred (μ j : ℕ) :
    ((j : ℝ) + 2 * μ + 1) * √((j + 2 * μ).choose j : ℝ) =
      √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * √((j + 1 + 2 * μ).choose (j + 1) : ℝ) := by
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hprod : 0 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1) := by positivity
  have hsq := Real.mul_self_sqrt hprod
  apply mul_left_cancel₀ hj
  linear_combination (-√(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1))) * moebius_weight_succ μ j -
    √((j + 2 * μ).choose j : ℝ) * hsq

private theorem moebius_weight_ne_zero (μ j : ℕ) :
    √((j + 2 * μ).choose j : ℝ) ≠ 0 := by
  have hchoose : 0 < ((j + 2 * μ).choose j : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show j ≤ j + 2 * μ by omega))
  exact ne_of_gt (Real.sqrt_pos.2 hchoose)

/-- The degree identity for the matrix entries. For `j = 0` the last term has the factor `0`. -/
private theorem moebius_degree_entry {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V) (i j : ℕ) :
    ((i : ℝ) + μ + 1 / 2) * (1 - s ^ 2) * V (lp.single 2 j (1 : ℝ)) i =
      (1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2) * V (lp.single 2 j (1 : ℝ)) i -
        s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * V (lp.single 2 (j + 1) (1 : ℝ)) i -
        s * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * V (lp.single 2 (j - 1) (1 : ℝ)) i := by
  have hrow := moebiusRow_identity hs hs1 hV i
  apply mul_left_cancel₀ (moebius_weight_ne_zero μ j)
  cases j with
  | zero =>
      have hrec := moebius_coeff_zero s _ _ i _ hrow
      have hw := moebius_weight_succ μ 0
      simp only [moebiusRow_coeff] at hrec
      push_cast at hrec hw ⊢
      simp only [zero_mul, Real.sqrt_zero, zero_add, mul_zero, sub_zero, one_mul] at hrec hw ⊢
      linear_combination hrec - (s * V (lp.single 2 1 (1 : ℝ)) i) * hw
  | succ j =>
      have hrec := moebius_coeff_succ s _ _ i _ hrow j
      have hw := moebius_weight_succ μ (j + 1)
      have hp := moebius_weight_pred μ j
      have hroot : ((j : ℝ) + 1) * ((j : ℝ) + 1 + 2 * μ) =
          ((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1) := by ring
      simp only [moebiusRow_coeff] at hrec
      push_cast at hrec hw ⊢
      rw [hroot]
      simp only [show j + 1 + 1 = j + 2 by omega] at hw ⊢
      linear_combination hrec - (s * V (lp.single 2 (j + 2) (1 : ℝ)) i) * hw -
        (s * V (lp.single 2 j (1 : ℝ)) i) * hp

end DegreeIdentity

/-- The column `j` of the tridiagonal matrix, multiplied by `1 - s ^ 2`. -/
private noncomputable def moebiusColumn (μ : ℕ) (s : ℝ) (j : ℕ) : Seq2 :=
  ((1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2)) • (lp.single 2 j (1 : ℝ) : Seq2) -
    (s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1))) • (lp.single 2 (j + 1) (1 : ℝ) : Seq2) -
    (s * √((j : ℝ) * ((j : ℝ) + 2 * μ))) • (lp.single 2 (j - 1) (1 : ℝ) : Seq2)

private theorem moebius_degree_column {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V) (i j : ℕ) :
    ((i : ℝ) + μ + 1 / 2) * (1 - s ^ 2) * V (lp.single 2 j (1 : ℝ)) i =
      V (moebiusColumn μ s j) i := by
  rw [moebius_degree_entry hs hs1 hV i j, ← moebiusCoord_apply i (V (moebiusColumn μ s j)), moebiusColumn]
  simp only [map_sub, map_smul, moebiusCoord_apply, smul_eq_mul]

/-- The same identity for a finite combination of basis vectors. -/
private theorem moebius_degree_combination {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V) (u : ℕ → ℝ) (n i : ℕ) :
    ((i : ℝ) + μ + 1 / 2) * (1 - s ^ 2) * V (∑ j ∈ Finset.range n, lp.single 2 j (u j)) i =
      V (∑ j ∈ Finset.range n, u j • moebiusColumn μ s j) i := by
  rw [← moebiusCoord_apply i (V (∑ j ∈ Finset.range n, lp.single 2 j (u j))),
    ← moebiusCoord_apply i (V (∑ j ∈ Finset.range n, u j • moebiusColumn μ s j))]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [moebius_single_eq_smul j (u j), map_smul, map_smul, map_smul, map_smul, moebiusCoord_apply,
    moebiusCoord_apply, ← moebius_degree_column hs hs1 hV i j, smul_eq_mul, smul_eq_mul]
  ring

private theorem moebius_inner_column (μ : ℕ) (s : ℝ) (y : Seq2) (j : ℕ) :
    inner ℝ y (moebiusColumn μ s j) =
      (1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2) * y j -
        s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * y (j + 1) -
        s * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * y (j - 1) := by
  rw [real_inner_comm, moebiusColumn]
  simp only [inner_sub_left, real_inner_smul_left, moebius_inner_single]

/-- The adjacent-pair estimate with the pairs indexed by their upper element. -/
private theorem moebius_adjacent_sum_pred (μ n : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, 2 * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * |u j| * |u (j - 1)|) ≤
      2 * (∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * u j ^ 2) := by
  cases n with
  | zero => simp
  | succ n =>
      refine le_trans (le_of_eq ?_) (moebius_adjacent_sum_le μ n u)
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      have hroot : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * μ) =
          ((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1) := by
        push_cast
        ring
      rw [hroot, Nat.add_sub_cancel]
      ring

/-- The bound of the tridiagonal quadratic form on a finite sequence. -/
private theorem moebius_tridiagonal_le (μ n : ℕ) {s : ℝ} (hs : 0 < s) (u : ℕ → ℝ) (hu : u n = 0) :
    (∑ j ∈ Finset.range n, u j *
      ((1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2) * u j -
        s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * u (j + 1) -
        s * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * u (j - 1))) ≤
      (1 + s) ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * u j ^ 2 := by
  have hup := moebius_adjacent_sum_aux μ n u
  rw [hu] at hup
  have hdown := moebius_adjacent_sum_pred μ n u
  have habs (r a b : ℝ) (hr : 0 ≤ r) : -(r * (a * b)) ≤ r * (|a| * |b|) := by
    rw [← abs_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hr
  have hterm : ∀ j ∈ Finset.range n, u j *
      ((1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2) * u j -
        s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * u (j + 1) -
        s * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * u (j - 1)) ≤
      (1 + s ^ 2) * (((j : ℝ) + μ + 1 / 2) * u j ^ 2) +
        s / 2 * (2 * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * |u j| * |u (j + 1)|) +
        s / 2 * (2 * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * |u j| * |u (j - 1)|) := by
    intro j _
    have h₁ := habs (s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1))) (u j) (u (j + 1)) (by positivity)
    have h₂ := habs (s * √((j : ℝ) * ((j : ℝ) + 2 * μ))) (u j) (u (j - 1)) (by positivity)
    linear_combination h₁ + h₂
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ s / 2)
  have h₂ := mul_le_mul_of_nonneg_left hdown (by positivity : 0 ≤ s / 2)
  linear_combination h₁ + h₂

private theorem moebius_truncation_apply (x : Seq2) (n k : ℕ) :
    (∑ j ∈ Finset.range n, lp.single 2 j (x j) : Seq2) k = if k < n then x k else 0 := by
  rw [← moebiusCoord_apply, map_sum]
  simp only [moebiusCoord_apply, lp.single_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_range]

/-- The analytic estimate is needed only on finitely supported inputs.
Both sides here are finite sums; no weighted-domain closure is assumed. -/
private theorem moebius_degree_truncation_le {μ : ℕ} {s : ℝ}
    {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x : Seq2) (n : ℕ) (t : Finset ℕ) :
    (∑ i ∈ t, ((i : ℝ) + μ + 1 / 2) *
      V (∑ j ∈ Finset.range n, lp.single 2 j (x j)) i ^ 2) ≤
      (1 + s) / (1 - s) *
        ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * x j ^ 2 := by
  have hp : 0 < 1 - s ^ 2 := moebius_base_pos hs hs1
  set y : Seq2 := ∑ j ∈ Finset.range n, lp.single 2 j (x j) with hy
  let w : Seq2 := ∑ j ∈ Finset.range n, x j • moebiusColumn μ s j
  have hyx : ∀ j ∈ Finset.range n, y j = x j := by
    intro j hj
    rw [hy, moebius_truncation_apply, ite_eq_left (Finset.mem_range.mp hj)]
  have hyn : y n = 0 := by
    rw [hy, moebius_truncation_apply, ite_eq_right (lt_irrefl n)]
  have hterm (i : ℕ) :
      inner ℝ (V y i) (V w i) = (1 - s ^ 2) * (((i : ℝ) + μ + 1 / 2) * V y i ^ 2) := by
    have h : ((i : ℝ) + μ + 1 / 2) * (1 - s ^ 2) * V y i = V w i :=
      moebius_degree_combination hs hs1 hV (fun j => x j) n i
    rw [← h, real_inner_eq_re_inner, RCLike.inner_apply]
    simp
    ring
  have hsum := lp.hasSum_inner (𝕜 := ℝ) (V y) (V w)
  simp only [hterm] at hsum
  have hpart := sum_le_hasSum t
    (fun i _ => mul_nonneg hp.le (mul_nonneg (by positivity) (sq_nonneg _))) hsum
  rw [moebius_inner_map hs hs1 hV, ← Finset.mul_sum] at hpart
  have hinner : inner ℝ y w ≤
      (1 + s) ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * x j ^ 2 := by
    have hform := moebius_tridiagonal_le μ n hs (fun j => y j) hyn
    have hleft : inner ℝ y w = ∑ j ∈ Finset.range n, y j *
        ((1 + s ^ 2) * ((j : ℝ) + μ + 1 / 2) * y j -
          s * √(((j : ℝ) + 1) * ((j : ℝ) + 2 * μ + 1)) * y (j + 1) -
          s * √((j : ℝ) * ((j : ℝ) + 2 * μ)) * y (j - 1)) := by
      simp only [w, inner_sum, real_inner_smul_right, moebius_inner_column]
      exact Finset.sum_congr rfl fun j hj => by rw [hyx j hj]
    have hright : ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * y j ^ 2 =
        ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * x j ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [hyx j hj]
    rw [hleft, ← hright]
    exact hform
  have hd : 0 < 1 - s := by linarith
  have hfactor : (1 + s) ^ 2 = (1 - s ^ 2) * ((1 + s) / (1 - s)) := by
    field_simp
    ring
  have hall := hpart.trans hinner
  rw [hfactor, mul_assoc] at hall
  exact le_of_mul_le_mul_left hall hp

/-- The remaining analytic degree estimate is stated only for finite
output sums, avoiding any assumption that `V x` has finite degree. -/
private theorem moebius_degree_finite_sum_le {μ : ℕ} {s : ℝ}
    {V : Seq2 →L[ℝ] Seq2}
    (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x : Seq2)
    (hx : Summable fun i : ℕ => ((i : ℝ) + μ + 1 / 2) * x i ^ 2)
    (t : Finset ℕ) :
    (∑ i ∈ t, ((i : ℝ) + μ + 1 / 2) * V x i ^ 2) ≤
      (1 + s) / (1 - s) *
        ∑' i : ℕ, ((i : ℝ) + μ + 1 / 2) * x i ^ 2 := by
  let x' : ℕ → Seq2 :=
    fun n => ∑ j ∈ Finset.range n, lp.single 2 j (x j)
  have hconv : Filter.Tendsto x' Filter.atTop (nhds x) := by
    simpa only [x'] using
      (lp.hasSum_single (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num) x).tendsto_sum_nat
  have hVconv :
      Filter.Tendsto (fun n => V (x' n)) Filter.atTop (nhds (V x)) :=
    (V.continuous.tendsto x).comp hconv
  have hcoord (i : ℕ) :
      Filter.Tendsto (fun n => V (x' n) i) Filter.atTop (nhds (V x i)) :=
    ((moebius_coordinate_continuous i).tendsto (V x)).comp hVconv
  have hleft :
      Filter.Tendsto
        (fun n => ∑ i ∈ t, ((i : ℝ) + μ + 1 / 2) * V (x' n) i ^ 2)
        Filter.atTop
        (nhds (∑ i ∈ t, ((i : ℝ) + μ + 1 / 2) * V x i ^ 2)) := by
    apply tendsto_finset_sum
    intro i hi
    exact tendsto_const_nhds.mul ((hcoord i).pow 2)
  have hright :
      Filter.Tendsto
        (fun n => (1 + s) / (1 - s) *
          ∑ j ∈ Finset.range n, ((j : ℝ) + μ + 1 / 2) * x j ^ 2)
        Filter.atTop
        (nhds ((1 + s) / (1 - s) *
          ∑' j : ℕ, ((j : ℝ) + μ + 1 / 2) * x j ^ 2)) :=
    tendsto_const_nhds.mul hx.hasSum.tendsto_sum_nat
  apply le_of_tendsto_of_tendsto hleft hright
  exact Filter.Eventually.of_forall fun n => by
    simpa only [x'] using moebius_degree_truncation_le hs hs1 hV x n t

/-- Comparison with the degree, uniform in the order. -/
theorem IsMoebius.degree_le {μ : ℕ} {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (x : Seq2) (hx : Summable fun i : ℕ => ((i : ℝ) + μ + 1 / 2) * x i ^ 2) :
    (Summable fun i : ℕ => ((i : ℝ) + μ + 1 / 2) * V x i ^ 2) ∧
      ∑' i : ℕ, ((i : ℝ) + μ + 1 / 2) * V x i ^ 2 ≤ (1 + s) / (1 - s) * ∑' i : ℕ, ((i : ℝ) + μ + 1 / 2) * x i ^ 2 := by
  apply moebius_summable_of_finite_bound
  · intro i
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · intro t
    exact moebius_degree_finite_sum_le hs hs1 hV x hx t

/-- The operator of the one-sided factorization is this one. -/
theorem oneSided_factorization_moebius (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ O : Seq2 →ₗᵢ[ℝ] Half2, ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
      ∃ (V Q : Seq2 →L[ℝ] Seq2), IsMoebius m (Real.exp (-θ)) V ∧
        (∀ (x : Seq2) (i : ℕ), Q x i = Real.exp (-(θ * (i + m))) * x i) ∧
        ∀ i : ℕ, (O (Q (V (lp.single 2 i (1 : ℝ)))) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
          fun t => √(a * Real.exp θ) * modeFun a θ m i t := by
  obtain ⟨O, hO⟩ := oneSided_factorization_disk m c hc
  refine ⟨O, fun a θ ha hθ hac => ?_⟩
  obtain ⟨V, Q, hQ, hmode, hV⟩ := hO a θ ha hθ hac
  exact ⟨V.toLinearIsometry.toContinuousLinearMap, Q, fun z x y hz hx hy => hV z x y hz hx hy, hQ, hmode⟩

end MaxwellCapacity
