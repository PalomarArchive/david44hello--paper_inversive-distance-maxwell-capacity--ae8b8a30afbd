/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CubeChannel
public import MaxwellCapacity.Gravity.DegreeSums
public import MaxwellCapacity.Gravity.GravityDefs
public import MaxwellCapacity.SingularNumbers.Minor

/-! The lower bound for every channel with the properties `IsGravityModel`. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MaxwellCapacity

/-- Coefficients of the orthogonal projection of `b` onto the span of the rows `a k`. -/
private lemma exists_orth_coeff (n N : ℕ) (a : Fin n → Fin N → ℝ) (b : Fin N → ℝ) :
    ∃ c : Fin n → ℝ, ∀ k, ∑ j, (b j - ∑ i, c i * a i j) * a k j = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (Set.range fun k => (WithLp.toLp 2 (a k) : EuclideanSpace ℝ (Fin N)))
  have h1 := K.starProjection_apply_mem (WithLp.toLp 2 b)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  refine ⟨c, fun k => ?_⟩
  have h2 := K.sub_starProjection_mem_orthogonal (WithLp.toLp 2 b)
  have h3 := (Submodule.mem_orthogonal' _ _).1 h2 (WithLp.toLp 2 (a k)) (Submodule.subset_span ⟨k, rfl⟩)
  rw [← hc] at h3
  simpa [PiLp.inner_apply, mul_comm] using h3

/-- A lower bound for a Gram determinant by the distances of each row from the span of the rows before it. -/
theorem prod_sq_le_det_mul_transpose (n N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ) (δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (h : ∀ (i : Fin n) (x : Fin n → ℝ), x i = 1 → (∀ k, i < k → x k = 0) → δ i ^ 2 ≤ ∑ j, (∑ k, x k * A k j) ^ 2) :
    ∏ i, δ i ^ 2 ≤ (A * A.transpose).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := exists_orth_coeff n N (fun k => A k.castSucc) (A (Fin.last n))
    let x : Fin (n + 1) → ℝ := Fin.snoc (fun k => - c k) 1
    have hxl : x (Fin.last n) = 1 := by simp [x]
    have hxc : ∀ k : Fin n, x k.castSucc = - c k := by intro k; simp [x]
    have hb : ∀ j, ∑ k, x k * A k j = A (Fin.last n) j - ∑ i, c i * A i.castSucc j := by
      intro j
      rw [Fin.sum_univ_castSucc]
      simp only [hxl, hxc, neg_mul, Finset.sum_neg_distrib]
      ring
    let A' : Matrix (Fin n) (Fin N) ℝ := A.submatrix Fin.castSucc id
    have hIH : ∏ i : Fin n, δ i.castSucc ^ 2 ≤ (A' * A'.transpose).det := by
      refine ih A' (fun i => δ i.castSucc) (fun i => hδ _) ?_
      intro i y hy hy0
      have h1 := h i.castSucc (Fin.snoc y 0) (by simp [hy]) (by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · intro _; simp
        · intro hk
          simpa using hy0 k (by simpa using hk))
      simpa [Fin.sum_univ_castSucc, A'] using h1
    set s : ℝ := ∑ j, (∑ k, x k * A k j) ^ 2 with hs
    have horth : ∀ k : Fin n, ∑ j, (∑ i, x i * A i j) * A k.castSucc j = 0 := by
      intro k
      simp only [hb]
      exact hc k
    have hself : ∑ j, (∑ i, x i * A i j) * A (Fin.last n) j = s := by
      have h1 : ∀ j, A (Fin.last n) j = (∑ i, x i * A i j) + ∑ k : Fin n, c k * A k.castSucc j := by
        intro j; rw [hb]; ring
      have h2 : ∑ j, (∑ i, x i * A i j) * ∑ k : Fin n, c k * A k.castSucc j = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have := horth k
        calc _ = c k * ∑ j, (∑ i, x i * A i j) * A k.castSucc j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
          _ = 0 := by rw [this, mul_zero]
      calc _ = ∑ j, ((∑ i, x i * A i j) ^ 2 + (∑ i, x i * A i j) * ∑ k : Fin n, c k * A k.castSucc j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            conv_lhs => rw [h1 j]
            ring
        _ = s := by rw [Finset.sum_add_distrib, h2, add_zero]
    have hrow : ∑ k, x k • (A * A.transpose) k = Pi.single (Fin.last n) s := by
      funext m
      have h1 : (∑ k, x k • (A * A.transpose) k) m = ∑ j, (∑ i, x i * A i j) * A m j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1]
      refine Fin.lastCases ?_ (fun k => ?_) m
      · rw [hself]; simp
      · rw [horth]; simp
    have hdet : (A * A.transpose).det = s * (A' * A'.transpose).det := by
      have h1 := Matrix.det_updateRow_sum (A * A.transpose) (Fin.last n) x
      rw [hrow, hxl, one_smul] at h1
      rw [← h1, Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
      have h2 : ((A * A.transpose).updateRow (Fin.last n) (Pi.single (Fin.last n) s)).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove = A' * A'.transpose := by
        ext i j
        simp [A', Matrix.mul_apply]
      rw [h2]
      simp [← two_mul]
    rw [Fin.prod_univ_castSucc, hdet, mul_comm]
    have hlast : δ (Fin.last n) ^ 2 ≤ s := h (Fin.last n) x hxl (fun k hk => absurd hk (not_lt.2 (Fin.le_last k)))
    exact mul_le_mul hlast hIH (Finset.prod_nonneg fun i _ => sq_nonneg _) ((sq_nonneg _).trans hlast)

/-- Orthonormal vectors `R (q i)` with `q i` in the span of the first `i + 6` vectors `e j` and five linear conditions. -/
private lemma exists_readings {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (R : E →L[ℝ] Y) (e : ℕ → E) (he : LinearIndependent ℝ e) (φ : Fin 5 → E →ₗ[ℝ] ℝ)
    (hR : ∀ q, (∀ k, φ k q = 0) → R q = 0 → q = 0) (n : ℕ) :
    ∃ q : Fin n → E, (∀ i : Fin n, ∃ y : Fin ((i : ℕ) + 6) → ℝ, q i = ∑ j, y j • e j) ∧ (∀ i k, φ k (q i) = 0) ∧
      Orthonormal ℝ (fun i => R (q i)) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨q, hq1, hq2, hq3⟩ := ih
    let Ψ : (Fin (n + 6) → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) × (Fin n → ℝ) :=
      (LinearMap.prod (LinearMap.pi φ)
        (LinearMap.pi fun i => (innerSL ℝ (R (q i))).toLinearMap ∘ₗ R.toLinearMap)) ∘ₗ
        (Fintype.linearCombination ℝ (fun j : Fin (n + 6) => e j))
    have hker : LinearMap.ker Ψ ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp
      omega
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    set q' : E := ∑ j : Fin (n + 6), y j • e j with hq'
    have hΨ : ((fun k => φ k q', fun i => ⟪R (q i), R q'⟫_ℝ) : (Fin 5 → ℝ) × (Fin n → ℝ)) = 0 := LinearMap.mem_ker.1 hy
    have hφ : ∀ k, φ k q' = 0 := by
      intro k
      exact congrFun (congrArg Prod.fst hΨ) k
    have horth : ∀ i, ⟪R (q i), R q'⟫_ℝ = 0 := by
      intro i
      exact congrFun (congrArg Prod.snd hΨ) i
    have hq0 : q' ≠ 0 := by
      intro h0
      apply hy0
      have hli : LinearIndependent ℝ (fun j : Fin (n + 6) => e j) := he.comp _ Fin.val_injective
      funext j
      exact Fintype.linearIndependent_iff.1 hli y (by rw [← h0]) j
    have hRq : R q' ≠ 0 := fun h0 => hq0 (hR q' hφ h0)
    have hn : ‖R q'‖ ≠ 0 := norm_ne_zero_iff.2 hRq
    refine ⟨Fin.snoc q (‖R q'‖⁻¹ • q'), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine ⟨fun j => ‖R q'‖⁻¹ * y j, ?_⟩
        simp only [Fin.snoc_last, hq', Finset.smul_sum, smul_smul]
        rfl
      · obtain ⟨y', hy'⟩ := hq1 i
        refine ⟨y', ?_⟩
        simp only [Fin.snoc_castSucc]
        exact hy'
    · intro i k
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [hφ]
      · simp [hq2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [norm_smul, hn]
      · simpa using hq3.1 i
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · intro h; exact absurd rfl h
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc, map_smul, inner_smul_left]
          rw [real_inner_comm, horth, mul_zero]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc, map_smul, inner_smul_right]
          rw [horth, mul_zero]
        · intro h
          simp only [Fin.snoc_castSucc]
          exact hq3.2 (fun h' => h (by rw [h']))

private lemma isProbabilityMeasure_cubeLaw_local (n : ℕ) (ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (cubeLaw n ε) := by
  haveI : IsProbabilityMeasure ((ENNReal.ofReal (2 * ε))⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      show ε - -ε = 2 * ε by ring]
    exact ENNReal.inv_mul_cancel (by simp [hε]) ENNReal.ofReal_ne_top
  unfold cubeLaw
  infer_instance

private lemma ae_cubeLaw (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᵐ c ∂cubeLaw n ε, ∀ i, |c i| ≤ ε := by
  haveI : IsFiniteMeasure ((ENNReal.ofReal (2 * ε))⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp [hε]) ENNReal.ofReal_lt_top
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ t ∂((ENNReal.ofReal (2 * ε))⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-ε) ε)), |t| ≤ ε := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.2 ht
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n =>
    (ENNReal.ofReal (2 * ε))⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) (i := i)).eventually h1

private lemma realChannelLaw_congr {X : Type*} [MeasurableSpace X] {r : ℕ} (π : Measure X) (a a' : X → Fin r → ℝ)
    (h : a =ᵐ[π] a') (σ : ℝ) : realChannelLaw π a σ = realChannelLaw π a' σ := by
  unfold realChannelLaw
  apply Measure.map_congr
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := realNoise r σ)).ae h
  filter_upwards [h1] with q hq
  rw [hq]

/-- The information of an affine channel on the cube is a lower bound for the capacity. -/
private lemma ofReal_le_arrayCapacity {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Adm : X → Prop) (u : X → Y) (hadm : MeasurableSet {x | Adm x})
    (hmeas : ∀ g : Y, ∃ a : X → ℝ, Measurable a ∧ ∀ x, Adm x → ⟪g, u x⟫_ℝ = a x) (σ : ℝ) (hσ : 0 < σ) (r : ℕ∞)
    (n N : ℕ) (hr : (n : ℕ∞) ≤ r) (ε : ℝ) (hε : 0 < ε) (x : (Fin N → ℝ) → X) (hx : Measurable x)
    (hxA : ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → Adm (x c)) (f : Fin n → Y) (hf : Orthonormal ℝ f)
    (A : Matrix (Fin n) (Fin N) ℝ) (b : Fin n → ℝ)
    (hb : ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → ∀ k, ⟪f k, u (x c)⟫_ℝ = b k + A.mulVec c k)
    (T : Fin n ↪ Fin N) (hT : (A.submatrix id T).det ≠ 0) :
    ENNReal.ofReal (Real.log |(A.submatrix id T).det| +
        n * (Real.log (2 * ε) - Real.log σ - Real.log (2 * Real.pi * Real.exp 1) / 2)) ≤ arrayCapacity Adm u σ r := by
  haveI := isProbabilityMeasure_cubeLaw_local N ε hε
  have hcube := ae_cubeLaw N ε hε
  choose a ha hau using fun k => hmeas (f k)
  have haM : Measurable fun (y : X) (k : Fin n) => a k y := measurable_pi_iff.2 ha
  have hπ : IsProbabilityMeasure ((cubeLaw N ε).map x) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 ‹_›
  have hπA : ∀ᵐ y ∂(cubeLaw N ε).map x, Adm y :=
    (ae_map_iff hx.aemeasurable hadm).2 (hcube.mono fun c hc => hxA c hc)
  have e1 : realChannelLaw (cubeLaw N ε) (fun c => b + A.mulVec c) σ =
      realChannelLaw (cubeLaw N ε) (fun c k => a k (x c)) σ := by
    apply realChannelLaw_congr
    filter_upwards [hcube] with c hc
    funext k
    rw [← hau k _ (hxA c hc), hb c hc k]
    rfl
  have e2 : realChannelLaw ((cubeLaw N ε).map x) (fun y k => a k y) σ =
      realChannelLaw ((cubeLaw N ε).map x) (fun y k => ⟪f k, u y⟫_ℝ) σ := by
    apply realChannelLaw_congr
    filter_upwards [hπA] with y hy
    funext k
    exact (hau k _ hy).symm
  calc _ ≤ mutualInfo (realChannelLaw (cubeLaw N ε) (fun c => b + A.mulVec c) σ) :=
        le_mutualInfo_cube n N A b T hT ε σ hε hσ
    _ ≤ mutualInfo (realChannelLaw ((cubeLaw N ε).map x) (fun y k => a k y) σ) := by
        rw [e1]
        exact mutualInfo_comp_le (cubeLaw N ε) x hx (fun y k => a k y) haM σ
    _ ≤ _ := by
        rw [e2]
        unfold arrayCapacity
        exact le_iSup_of_le n (le_iSup_of_le hr (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le _
          (le_iSup_of_le hπ (le_iSup_of_le hπA le_rfl))))))

/-- On the cube the signal is an affine function of the parameters. -/
private lemma exists_affine_signal {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Adm : X → Prop) (u : X → Y) (v : X → ℕ → ℝ) (h : ℝ) (S : Seq2 →L[ℝ] Y)
    (hS : ∀ x, Adm x → ∃ w : Seq2, (∀ j, w j = Real.exp (-(h * Nat.sqrt j)) * v x j) ∧ u x = S w)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) (x : (Fin N → ℝ) → X) (v₀ : ℕ → ℝ) (W : Fin N → ℕ → ℝ)
    (hx : ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → Adm (x c) ∧ ∀ j, v (x c) j = v₀ j + ∑ i, c i * W i j) :
    ∃ (w₀ : Seq2) (d : Fin N → Seq2), (∀ i j, d i j = Real.exp (-(h * Nat.sqrt j)) * W i j) ∧
      ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → u (x c) = S w₀ + ∑ i, c i • S (d i) := by
  have h0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| ≤ ε := by simp [hε.le]
  have h1 : ∀ k i : Fin N, |(Pi.single k ε : Fin N → ℝ) i| ≤ ε := by
    intro k i
    by_cases hik : i = k
    · subst hik; simp [abs_of_pos hε]
    · simp [hik, hε.le]
  obtain ⟨w₀, hw₀, -⟩ := hS _ (hx 0 h0).1
  choose w hw _ using fun k => hS _ (hx _ (h1 k)).1
  have hd : ∀ i j, (ε⁻¹ • (w i - w₀) : Seq2) j = Real.exp (-(h * Nat.sqrt j)) * W i j := by
    intro i j
    have h2 : ∑ k, (Pi.single i ε : Fin N → ℝ) k * W k j = ε * W i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, hw, hw₀, (hx _ (h1 i)).2, (hx _ h0).2, h2]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, smul_eq_mul]
    field_simp
    ring
  refine ⟨w₀, fun i => ε⁻¹ • (w i - w₀), hd, ?_⟩
  intro c hc
  obtain ⟨w', hw', hu⟩ := hS _ (hx c hc).1
  have h3 : w' = w₀ + ∑ i, c i • (ε⁻¹ • (w i - w₀) : Seq2) := by
    apply lp.ext
    funext j
    have h4 : ∀ i, (c i • (ε⁻¹ • (w i - w₀) : Seq2) : Seq2) j = c i * (Real.exp (-(h * Nat.sqrt j)) * W i j) := by
      intro i
      rw [lp.coeFn_smul, Pi.smul_apply, hd, smul_eq_mul]
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h4 i, hw', hw₀,
      (hx c hc).2, (hx _ h0).2]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hu, h3, map_add, map_sum]
  simp only [map_smul]

private lemma inner_eq_sum (M : ℕ) (q d : Seq2) (hq : ∀ j, M ≤ j → q j = 0) :
    ⟪q, d⟫_ℝ = ∑ j ∈ Finset.range M, q j * d j := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range M)]
  · exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  · intro j hj
    rw [hq j (by simpa using hj)]
    simp

/-- A unit reading `R q` sees the cells with at least the weight of the last degree in `q`. -/
private lemma row_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S R : Seq2 →L[ℝ] Y) (z : Seq2) (hSR : ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q)
    (M N : ℕ) (w P : ℕ → ℝ) (Z : Fin 4 → ℕ → ℝ) (W : Fin N → ℕ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcell : ∀ q : ℕ → ℝ, (∀ k, ∑ j ∈ Finset.range M, q j * Z k j = 0) →
      κ * ∑ j ∈ Finset.range M, (q j / P j) ^ 2 ≤ ∑ i, (∑ j ∈ Finset.range M, q j * W i j) ^ 2)
    (d : Fin N → Seq2) (hd : ∀ i j, d i j = w j * W i j) (ρ : ℝ) (hρ : 0 < ρ) (hRρ : ‖R‖ ≤ ρ)
    (q : Seq2) (m : ℕ) (hm : m ≤ M) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ j < m, τ ≤ w j / P j)
    (hsupp : ∀ j, m ≤ j → q j = 0) (hz : ⟪z, q⟫_ℝ = 0) (hZ : ∀ k, ∑ j ∈ Finset.range M, q j * w j * Z k j = 0)
    (hn : 1 ≤ ‖R q‖) : κ * (τ / ρ) ^ 2 ≤ ∑ i, ⟪R q, S (d i)⟫_ℝ ^ 2 := by
  have hsupp' : ∀ j, M ≤ j → q j = 0 := fun j hj => hsupp j (hm.trans hj)
  have h1 : ∀ i, ⟪R q, S (d i)⟫_ℝ = ∑ j ∈ Finset.range M, (q j * w j) * W i j := by
    intro i
    rw [← ContinuousLinearMap.adjoint_inner_left, hSR q hz, inner_eq_sum M q _ hsupp']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd]
    ring
  simp_rw [h1]
  refine le_trans ?_ (hcell (fun j => q j * w j) hZ)
  apply mul_le_mul_of_nonneg_left _ hκ
  have h2 : ‖q‖ ^ 2 = ∑ j ∈ Finset.range M, q j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum M q q hsupp']
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have h3 : 1 ≤ ρ * ‖q‖ := hn.trans ((R.le_opNorm q).trans (mul_le_mul_of_nonneg_right hRρ (norm_nonneg _)))
  have h4 : 1 ≤ ρ ^ 2 * ‖q‖ ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ h3
  calc (τ / ρ) ^ 2 ≤ τ ^ 2 * ‖q‖ ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)]
    _ = ∑ j ∈ Finset.range M, (τ * q j) ^ 2 := by
        rw [h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_pow _ _ _).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j < m
        · have h5 := hτ j hj
          rw [show q j * w j / P j = (w j / P j) * q j by ring, mul_pow, mul_pow]
          gcongr
        · rw [hsupp j (not_lt.1 hj)]; simp

/-- Orthonormal readings with a large Gram determinant. -/
private lemma gram_lower {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S R : Seq2 →L[ℝ] Y) (z : Seq2) (hSR : ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q)
    (M N : ℕ) (w P : ℕ → ℝ) (Z : Fin 4 → ℕ → ℝ) (W : Fin N → ℕ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcell : ∀ q : ℕ → ℝ, (∀ k, ∑ j ∈ Finset.range M, q j * Z k j = 0) →
      κ * ∑ j ∈ Finset.range M, (q j / P j) ^ 2 ≤ ∑ i, (∑ j ∈ Finset.range M, q j * W i j) ^ 2)
    (d : Fin N → Seq2) (hd : ∀ i j, d i j = w j * W i j) (ρ : ℝ) (hρ : 0 < ρ) (hRρ : ‖R‖ ≤ ρ)
    (n : ℕ) (hn : n + 5 ≤ M) (hanti : Antitone fun j => w j / P j) (hpos : ∀ j, 0 ≤ w j / P j) :
    ∃ f : Fin n → Y, Orthonormal ℝ f ∧ ∏ i : Fin n, (√κ * (w ((i : ℕ) + 5) / P ((i : ℕ) + 5) / ρ)) ^ 2 ≤
      ((Matrix.of fun k i => ⟪f k, S (d i)⟫_ℝ) * (Matrix.of fun k i => ⟪f k, S (d i)⟫_ℝ).transpose).det := by
  let ev : ℕ → Seq2 →ₗ[ℝ] ℝ := fun j => { toFun := fun q => q j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let φ : Fin 5 → Seq2 →ₗ[ℝ] ℝ :=
    Fin.cons (innerSL ℝ z).toLinearMap (fun k => ∑ j ∈ Finset.range M, (w j * Z k j) • ev j)
  have hφ0 : ∀ q, φ 0 q = ⟪z, q⟫_ℝ := fun q => rfl
  have hφs : ∀ (k : Fin 4) q, φ k.succ q = ∑ j ∈ Finset.range M, q j * w j * Z k j := by
    intro k q
    simp only [φ, Fin.cons_succ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w j * Z k j * q j = _
    ring
  have hli : LinearIndependent ℝ (fun j : ℕ => (lp.single 2 j (1 : ℝ) : Seq2)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (ev i) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
    · rw [map_smul] at h1
      change g i • (lp.single 2 i (1 : ℝ) : Seq2) i = 0 at h1
      rwa [lp.single_apply_self, smul_eq_mul, mul_one] at h1
    · intro j _ hj
      rw [map_smul]
      change g j • (lp.single 2 j (1 : ℝ) : Seq2) i = 0
      rw [lp.single_apply_ne _ _ _ hj.symm, smul_zero]
    · exact fun h => absurd hi h
  have hinj : ∀ q, (∀ k, φ k q = 0) → R q = 0 → q = 0 := by
    intro q hk hRq
    have h1 := hSR q (hk 0)
    rw [hRq, map_zero] at h1
    exact h1.symm
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_readings R (fun j => (lp.single 2 j (1 : ℝ) : Seq2)) hli φ hinj n
  have hsupp : ∀ (i : Fin n) (j : ℕ), (i : ℕ) + 6 ≤ j → q i j = 0 := by
    intro i j hj
    obtain ⟨y, hy⟩ := hq1 i
    change ev j (q i) = 0
    rw [hy, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul]
    change y m • (lp.single 2 (m : ℕ) (1 : ℝ) : Seq2) j = 0
    rw [lp.single_apply_ne _ _ _ (by omega), smul_zero]
  refine ⟨fun i => R (q i), hq3, prod_sq_le_det_mul_transpose n N _ _ ?_ ?_⟩
  · intro i
    have := hpos ((i : ℕ) + 5)
    positivity
  · intro i x hx hx0
    have hsum : ∀ j, ∑ k, x k * ⟪R (q k), S (d j)⟫_ℝ = ⟪R (∑ k, x k • q k), S (d j)⟫_ℝ := by
      intro j
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_left]
    have hφq : ∀ k, φ k (∑ i, x i • q i) = 0 := by
      intro k
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, hq2, smul_zero]
    rw [mul_pow, Real.sq_sqrt hκ]
    simp only [Matrix.of_apply, hsum]
    refine row_bound S R z hSR M N w P Z W κ hκ hcell d hd ρ hρ hRρ (∑ k, x k • q k) ((i : ℕ) + 6) (by omega) _
      (hpos _) (fun j hj => hanti (by omega)) ?_ ?_ ?_ ?_
    · intro j hj
      change ev j (∑ k, x k • q k) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul]
      by_cases hk : i < k
      · rw [hx0 k hk, zero_smul]
      · change x k • q k j = 0
        have : (k : ℕ) ≤ i := not_lt.1 hk
        rw [hsupp k j (by omega), smul_zero]
    · rw [← hφ0]; exact hφq 0
    · intro k; rw [← hφs]; exact hφq _
    · have h1 : ‖R (∑ k, x k • q k)‖ ^ 2 = ∑ k, x k ^ 2 := by
        rw [map_sum, ← real_inner_self_eq_norm_sq]
        simp only [map_smul]
        rw [hq3.inner_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [sq]
      have h2 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
        Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hx, ← h1] at h2
      nlinarith [norm_nonneg (R (∑ k, x k • q k))]

private lemma exists_minor_log (n N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ) (δ : Fin n → ℝ) (hδ : ∀ i, 0 < δ i)
    (hA : ∏ i, δ i ^ 2 ≤ (A * A.transpose).det) :
    ∃ T : Fin n ↪ Fin N, (A.submatrix id T).det ≠ 0 ∧
      ∑ i, Real.log (δ i) - N * Real.log 2 / 2 ≤ Real.log |(A.submatrix id T).det| := by
  have hpos : 0 < ∏ i, δ i ^ 2 := Finset.prod_pos fun i _ => pow_pos (hδ i) 2
  have hnN : n ≤ N := by
    by_contra hlt
    haveI : IsEmpty (Fin n ↪o Fin N) := ⟨fun T => hlt (by simpa using Fintype.card_le_of_injective T T.injective)⟩
    rw [det_mul_transpose_eq_sum, Fintype.sum_empty] at hA
    linarith
  obtain ⟨T, hT⟩ := exists_large_minor n N hnN A
  have h1 := hpos.trans_le (hA.trans hT)
  have hdet : (A.submatrix id T).det ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  refine ⟨T.toEmbedding, hdet, ?_⟩
  have h2 := Real.log_le_log hpos (hA.trans hT)
  rw [Real.log_prod (fun i _ => (pow_pos (hδ i) 2).ne'), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at h2
  simp only [Real.log_pow] at h2
  rw [← Finset.mul_sum] at h2
  push_cast at h2
  change _ ≤ Real.log |(A.submatrix id T).det|
  rw [Real.log_abs]
  linarith

private lemma antitone_weight (h : ℝ) (hh : 0 < h) (p : ℕ) :
    Antitone fun j : ℕ => Real.exp (-(h * Nat.sqrt j)) / ((Nat.sqrt j : ℝ) + 1) ^ p := by
  intro i j hij
  have h1 : (Nat.sqrt i : ℝ) ≤ Nat.sqrt j := by exact_mod_cast Nat.sqrt_le_sqrt hij
  change Real.exp (-(h * Nat.sqrt j)) / ((Nat.sqrt j : ℝ) + 1) ^ p ≤ Real.exp (-(h * Nat.sqrt i)) / ((Nat.sqrt i : ℝ) + 1) ^ p
  gcongr

private lemma log_weight (h c₀ ρ J s : ℝ) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hJ : 0 < J) (hs : 0 ≤ s) (p : ℕ) :
    Real.log (√(c₀ / J ^ 2) * (Real.exp (-(h * s)) / (s + 1) ^ p / ρ)) =
      Real.log (√c₀ / ρ) - Real.log J - h * s - p * Real.log (s + 1) := by
  have h1 : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have h2 : 0 < s + 1 := by linarith
  rw [Real.sqrt_div hc₀.le, Real.sqrt_sq hJ.le,
    show √c₀ / J * (Real.exp (-(h * s)) / (s + 1) ^ p / ρ) = (√c₀ / ρ) / J * Real.exp (-(h * s)) / (s + 1) ^ p by
      field_simp,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  ring

theorem le_arrayCapacity {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Adm : X → Prop) (u : X → Y) (v : X → ℕ → ℝ) (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : p ≤ 1)
    (H : IsGravityModel Adm u v h p) :
    ∃ E L₀ : ℝ, ∀ σ : ℝ, 0 < σ → L₀ ≤ Real.log (1 / σ) → ∀ r : ℕ∞,
      ENNReal.ofReal (degreeSum h (p + 1) (Real.log (1 / σ)) r - E * Real.log (1 / σ) ^ 2) ≤ arrayCapacity Adm u σ r := by
  obtain ⟨S, R, z, hS, hSR⟩ := H.signal
  obtain ⟨ε, c₀, C, hε, hc₀, hcells⟩ := H.cells
  have hρ : 0 < ‖R‖ + 1 := by positivity
  set ρ : ℝ := ‖R‖ + 1 with hρdef
  set K : ℝ := |Real.log (√c₀ / ρ)| + |Real.log (2 * ε)| + |Real.log (2 * Real.pi * Real.exp 1) / 2| + C with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨E, L₀, hL₀, hE⟩ := exists_lower_sum_bound h K hh hK0 p hp
  refine ⟨E, L₀, fun σ hσ hL r => ?_⟩
  have hLσ : Real.log σ = -Real.log (1 / σ) := by rw [one_div, Real.log_inv, neg_neg]
  set L : ℝ := Real.log (1 / σ) with hLdef
  have hL1 : 0 < L := by linarith
  have hJ : 1 ≤ ⌈2 * L / h⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hJ1 : 2 * L / h ≤ ⌈2 * L / h⌉₊ := Nat.le_ceil _
  have hJ2 : (⌈2 * L / h⌉₊ : ℝ) ≤ 2 * L / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  generalize ⌈2 * L / h⌉₊ = J at hJ hJ1 hJ2
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨n, hnr, hnJ, hsum⟩ := hE L hL J hJ1 hJ2 r
  obtain ⟨N, x, v₀, W, Z, hN, hxm, hx, hq⟩ := hcells J hJ
  obtain ⟨w₀, d, hd, hu⟩ := exists_affine_signal Adm u v h S hS N ε hε x v₀ W hx
  obtain ⟨f, hf, hdet⟩ := gram_lower S R z hSR (J ^ 2) N (fun j => Real.exp (-(h * Nat.sqrt j)))
    (fun j => ((Nat.sqrt j : ℝ) + 1) ^ p) Z W (c₀ / J ^ 2) (by positivity) hq d hd ρ hρ (by linarith) n hnJ
    (antitone_weight h hh p) (fun j => by positivity)
  obtain ⟨T, hT, hlog⟩ := exists_minor_log n N _ _ (fun i => by positivity) hdet
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_le_arrayCapacity Adm u H.adm H.meas σ hσ r n N hnr ε hε x hxm
    (fun c hc => (hx c hc).1) f hf _ (fun k => ⟪f k, S w₀⟫_ℝ) ?_ T hT)
  · refine hsum.trans ?_
    simp only [log_weight h c₀ ρ J _ hc₀ hρ hJpos (Nat.cast_nonneg _) p] at hlog
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log (√c₀ / ρ) - Real.log J - h * (Nat.sqrt (i + 5) : ℝ) -
      p * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1)) n] at hlog
    have hterm : ∑ i ∈ Finset.range n, (L - h * Nat.sqrt (i + 5) - Real.log J -
        p * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1) - K) ≤
        ∑ i ∈ Finset.range n, (Real.log (√c₀ / ρ) - Real.log J - h * (Nat.sqrt (i + 5) : ℝ) -
          p * Real.log ((Nat.sqrt (i + 5) : ℝ) + 1)) +
        n * (Real.log (2 * ε) - Real.log σ - Real.log (2 * Real.pi * Real.exp 1) / 2) := by
      rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have k1 := neg_abs_le (Real.log (√c₀ / ρ))
      have k2 := neg_abs_le (Real.log (2 * ε))
      have k3 := le_abs_self (Real.log (2 * Real.pi * Real.exp 1) / 2)
      have k4 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      rw [hLσ]
      linarith
    have hNK : (N : ℝ) * Real.log 2 / 2 ≤ K * J ^ 2 := by
      have k1 : (N : ℝ) ≤ C * J ^ 2 := by exact_mod_cast hN
      have k2 : (C : ℝ) * J ^ 2 ≤ K * J ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hK]
        have : 0 ≤ |Real.log (√c₀ / ρ)| + |Real.log (2 * ε)| + |Real.log (2 * Real.pi * Real.exp 1) / 2| := by positivity
        linarith
      have k3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have k4 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left k3 k4]
    linarith
  · intro c hc k
    rw [hu c hc, inner_add_right, inner_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, mul_comm]

end MaxwellCapacity
