/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.InfoUpper
public import MaxwellCapacity.Gravity.DegreeSums
public import MaxwellCapacity.Gravity.GravityDefs

/-! The upper bound for every channel with the properties `IsGravityModel`. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MaxwellCapacity

/-! ### Square-summable sequences -/

private theorem au_hasSum_sq (x : Seq2) : HasSum (fun j => x j ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using h

private theorem au_mem (f : ℕ → ℝ) (hf : Summable fun j => f j ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa using hf

private theorem au_norm_le (x y : Seq2) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c * |y j|) : ‖x‖ ≤ c * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) (au_hasSum_sq x) ((au_hasSum_sq y).mul_left (c ^ 2))
  rw [← sq_abs (x j), ← sq_abs (y j), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2

private theorem au_exists_diag (d : ℕ → ℝ) (c : ℝ) (hd : ∀ j, |d j| ≤ c) :
    ∃ D : Seq2 →L[ℝ] Seq2, ∀ (x : Seq2) (j : ℕ), D x j = d j * x j := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hd 0)
  have hm : ∀ x : Seq2, Memℓp (fun j => d j * x j) 2 := by
    intro x
    apply au_mem
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) ((au_hasSum_sq x).summable.mul_left (c ^ 2))
    rw [mul_pow, ← sq_abs (d j)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd j) 2) (sq_nonneg _)
  let D₀ : Seq2 →ₗ[ℝ] Seq2 :=
    { toFun := fun x => ⟨fun j => d j * x j, hm x⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext j
        change d j * (x j + y j) = d j * x j + d j * y j
        ring
      map_smul' := by
        intro a x
        apply lp.ext
        funext j
        change d j * (a * x j) = a * (d j * x j)
        ring }
  refine ⟨D₀.mkContinuous c fun x => ?_, fun x j => rfl⟩
  refine au_norm_le _ _ c hc fun j => ?_
  change |d j * x j| ≤ c * |x j|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd j) (abs_nonneg _)

private theorem au_exists_trunc (N : ℕ) (g : ℕ → ℝ) : ∃ y : Seq2, ∀ j, y j = if j < N then g j else 0 := by
  refine ⟨⟨fun j => if j < N then g j else 0, ?_⟩, fun j => rfl⟩
  apply au_mem
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_).summable
  rw [Finset.mem_range] at hj
  simp [hj]

private theorem au_trunc_norm (N : ℕ) (g : ℕ → ℝ) (y : Seq2) (hy : ∀ j, y j = if j < N then g j else 0) :
    ‖y‖ ^ 2 = ∑ j ∈ Finset.range N, g j ^ 2 := by
  have h : HasSum (fun j => y j ^ 2) (∑ j ∈ Finset.range N, y j ^ 2) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [hy, hj]
  rw [(au_hasSum_sq y).unique h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp [hy, hj]

/-! ### Singular numbers and frames -/

private theorem au_snum_diag {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (T : Seq2 →L[ℝ] Z)
    (D : Seq2 →L[ℝ] Seq2) (d : ℕ → ℝ) (hD : ∀ (x : Seq2) (j : ℕ), D x j = d j * x j) (hd0 : ∀ j, 0 ≤ d j)
    (hd : Antitone d) (n : ℕ) : snum (T ∘L D) n ≤ ‖T‖ * d n := by
  let e : Fin n → Seq2 := fun i => lp.single 2 (i : ℕ) (1 : ℝ)
  let V : Submodule ℝ Seq2 := Submodule.span ℝ (Set.range e)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hV : Module.finrank ℝ V ≤ n := (finrank_range_le_card (R := ℝ) e).trans_eq (Fintype.card_fin n)
  refine (snum_antitone (T ∘L D) hV).trans ?_
  refine snum_le_of_forall_orthogonal (T ∘L D) V (mul_nonneg (norm_nonneg _) (hd0 n)) fun x hx => ?_
  have hx0 : ∀ j, j < n → x j = 0 := by
    intro j hj
    have h1 : ⟪e ⟨j, hj⟩, x⟫_ℝ = 0 := hx _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    have h2 : ⟪(lp.single 2 j (1 : ℝ) : Seq2), x⟫_ℝ = 0 := h1
    rw [lp.inner_single_left] at h2
    simpa using h2
  have hDx : ‖D x‖ ≤ d n * ‖x‖ := by
    refine au_norm_le _ _ _ (hd0 n) fun j => ?_
    rw [hD, abs_mul, abs_of_nonneg (hd0 j)]
    by_cases hj : j < n
    · simp [hx0 j hj]
    · exact mul_le_mul_of_nonneg_right (hd (not_lt.mp hj)) (abs_nonneg _)
  calc ‖(T ∘L D) x‖ ≤ ‖T‖ * ‖D x‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (d n * ‖x‖) := mul_le_mul_of_nonneg_left hDx (norm_nonneg _)
    _ = ‖T‖ * d n * ‖x‖ := by ring

private theorem au_exists_frame {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : ℕ} (f : Fin n → Y)
    (hf : Orthonormal ℝ f) :
    ∃ F : Y →L[ℝ] EuclideanSpace ℝ (Fin n), ‖F‖ ≤ 1 ∧ ∀ y, F y = WithLp.toLp 2 fun i => ⟪f i, y⟫_ℝ := by
  let F₀ : Y →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y => WithLp.toLp 2 fun i => ⟪f i, y⟫_ℝ
      map_add' := by
        intro x y
        ext i
        simp [inner_add_right]
      map_smul' := by
        intro a x
        ext i
        simp [inner_smul_right] }
  have hb : ∀ y, ‖F₀ y‖ ≤ 1 * ‖y‖ := by
    intro y
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]
    have h := hf.sum_inner_products_le (s := Finset.univ) (x := y)
    simpa [F₀] using h
  exact ⟨F₀.mkContinuous 1 hb, F₀.mkContinuous_norm_le zero_le_one hb, fun y => rfl⟩

/-! ### The tail of the signal -/

private theorem au_sum_blocks (g : ℕ → ℝ) (J N : ℕ) :
    ∑ j ∈ Finset.range ((J + N) ^ 2), g j =
      ∑ j ∈ Finset.range (J ^ 2), g j + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico ((J + k) ^ 2) ((J + k + 1) ^ 2), g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc (∑ j ∈ Finset.range (J ^ 2), g j), ← ih]
    exact (Finset.sum_range_add_sum_Ico g (Nat.pow_le_pow_left (Nat.le_succ _) 2)).symm

private theorem au_tail (h : ℝ) (hh : 0 < h) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (J : ℕ) (v : ℕ → ℝ),
      (∀ l : ℕ, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), v j ^ 2 ≤ C * (l + 1)) →
      ∀ y : Seq2, (∀ j, y j = if j < J ^ 2 then 0 else Real.exp (-(h * Nat.sqrt j)) * v j) →
        ‖y‖ ^ 2 ≤ M * ((J + 1) * Real.exp (-(2 * h * J))) := by
  set q : ℝ := Real.exp (-(2 * h)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    linarith
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) * q ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by rwa [Real.norm_eq_abs, abs_of_pos hq0])
    have h2 := summable_geometric_of_lt_one hq0.le hq1
    refine (h1.add h2).congr fun k => ?_
    ring
  have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) * q ^ k := fun k => by positivity
  refine ⟨C * ∑' k : ℕ, ((k : ℝ) + 1) * q ^ k, mul_nonneg hC (tsum_nonneg hnn), fun J v hv y hy => ?_⟩
  set A : ℝ := (J + 1) * Real.exp (-(2 * h * J)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hblock : ∀ k : ℕ, ∑ j ∈ Finset.Ico ((J + k) ^ 2) ((J + k + 1) ^ 2), y j ^ 2 ≤
      C * A * (((k : ℝ) + 1) * q ^ k) := by
    intro k
    have h1 : ∀ j ∈ Finset.Ico ((J + k) ^ 2) ((J + k + 1) ^ 2),
        y j ^ 2 = Real.exp (-(2 * h * (J + k))) * v j ^ 2 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hsq : Nat.sqrt j = J + k := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hj.2)
        · exact Nat.le_sqrt'.mpr hj.1
      have hJ : ¬ j < J ^ 2 := by
        have : J ^ 2 ≤ (J + k) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
        omega
      rw [hy, if_neg hJ, hsq, mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.Ico ((J + k) ^ 2) ((J + k + 1) ^ 2), v j ^ 2 ≤ C * ((J + 1) * (k + 1)) := by
      refine (hv (J + k)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) k)]
    have h3 : Real.exp (-(2 * h * (J + k))) = Real.exp (-(2 * h * J)) * q ^ k := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc _ ≤ Real.exp (-(2 * h * (J + k))) * (C * ((J + 1) * (k + 1))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by rw [h3, hA]; ring
  have hhead : ∑ j ∈ Finset.range (J ^ 2), y j ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [hy, hj]
  rw [← (au_hasSum_sq y).tsum_eq]
  refine (au_hasSum_sq y).summable.tsum_le_of_sum_range_le fun N => ?_
  calc ∑ j ∈ Finset.range N, y j ^ 2 ≤ ∑ j ∈ Finset.range ((J + N) ^ 2), y j ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun j _ _ => sq_nonneg _
        nlinarith [Nat.zero_le J, Nat.zero_le N, Nat.le_self_pow (two_ne_zero) N,
          Nat.pow_le_pow_left (Nat.le_add_left N J) 2]
    _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico ((J + k) ^ 2) ((J + k + 1) ^ 2), y j ^ 2 := by
        rw [au_sum_blocks, hhead, zero_add]
    _ ≤ ∑ k ∈ Finset.range N, C * A * (((k : ℝ) + 1) * q ^ k) := Finset.sum_le_sum fun k _ => hblock k
    _ = C * A * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * q ^ k := by rw [Finset.mul_sum]
    _ ≤ C * A * ∑' k : ℕ, ((k : ℝ) + 1) * q ^ k :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun k _ => hnn k) (mul_nonneg hC hA0)
    _ = _ := by ring

/-! ### The weights of the operator -/

/-- The half width of the net in the coordinate `j`. -/
private noncomputable def auTau (J p j : ℕ) : ℝ := (J : ℝ) ^ p / (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p))

/-- The entries of the diagonal operator. -/
private noncomputable def auD (h : ℝ) (J p j : ℕ) : ℝ :=
  if j < J ^ 2 then Real.exp (-(h * Nat.sqrt j)) * auTau J p j else 0

private theorem auTau_pos {J : ℕ} (hJ : 1 ≤ J) (p j : ℕ) : 0 < auTau J p j := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold auTau
  positivity

private theorem auD_nonneg (h : ℝ) {J : ℕ} (hJ : 1 ≤ J) (p j : ℕ) : 0 ≤ auD h J p j := by
  unfold auD
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (auTau_pos hJ p j).le
  · exact le_rfl

private theorem auD_le (h : ℝ) {J : ℕ} (hJ : 1 ≤ J) (p j : ℕ) :
    auD h J p j ≤ Real.exp (-(h * Nat.sqrt j)) * auTau J p j := by
  unfold auD
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (auTau_pos hJ p j).le

private theorem auD_antitone (h : ℝ) (hh : 0 < h) {J : ℕ} (hJ : 1 ≤ J) (p : ℕ) : Antitone (auD h J p) := by
  intro i j hij
  by_cases hj : j < J ^ 2
  · have hi : i < J ^ 2 := lt_of_le_of_lt hij hj
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
    have hs : (Nat.sqrt i : ℝ) ≤ Nat.sqrt j := by exact_mod_cast Nat.sqrt_le_sqrt hij
    have h1 : Real.exp (-(h * Nat.sqrt j)) ≤ Real.exp (-(h * Nat.sqrt i)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hs hh.le
      linarith
    have h2 : auTau J p j ≤ auTau J p i := by
      unfold auTau
      gcongr
    simp only [auD, if_pos hj, if_pos hi]
    exact mul_le_mul h1 h2 (auTau_pos hJ p j).le (Real.exp_pos _).le
  · have h0 : auD h J p j = 0 := by simp [auD, hj]
    rw [h0]
    exact auD_nonneg h hJ p i

/-! ### One input -/

/-- The scaled distance from the point of the net. -/
private theorem au_xi_sum {J : ℕ} (hJ : 1 ≤ J) (p : ℕ) (v t : ℕ → ℝ) (C : ℝ)
    (ht : ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ (2 * p) * (v j - t j)) ^ 2 ≤ C * J ^ (2 * p)) :
    ∑ j ∈ Finset.range (J ^ 2), ((v j - t j) / auTau J p j) ^ 2 ≤ C * J ^ 2 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : ∀ j ∈ Finset.range (J ^ 2), ((v j - t j) / auTau J p j) ^ 2 =
      ((J : ℝ) / J ^ p) ^ 2 * (((Nat.sqrt j : ℝ) + 1) ^ (2 * p) * (v j - t j)) ^ 2 := by
    intro j _
    have hl : (0 : ℝ) < ((Nat.sqrt j : ℝ) + 1) ^ (2 * p) := by positivity
    rw [← mul_pow]
    congr 1
    unfold auTau
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  calc _ ≤ ((J : ℝ) / J ^ p) ^ 2 * (C * J ^ (2 * p)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = C * J ^ 2 := by
      have : (J : ℝ) ^ p ≠ 0 := by positivity
      rw [pow_mul' (J : ℝ) 2 p]
      field_simp

private theorem au_point {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (S : Seq2 →L[ℝ] Y) (F : Y →L[ℝ] Z) (hF : ‖F‖ ≤ 1) (h : ℝ) {J : ℕ} (hJ : 1 ≤ J) (p : ℕ)
    (D : Seq2 →L[ℝ] Seq2) (hD : ∀ (x : Seq2) (j : ℕ), D x j = auD h J p j * x j)
    (Tr : (ℕ → ℝ) → Seq2) (hTr : ∀ (g : ℕ → ℝ) (j : ℕ), Tr g j = if j < J ^ 2 then g j else 0)
    (v t : ℕ → ℝ) (C A : ℝ)
    (ht : ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ (2 * p) * (v j - t j)) ^ 2 ≤ C * J ^ (2 * p))
    (w : Seq2) (hw : ∀ j, w j = Real.exp (-(h * Nat.sqrt j)) * v j)
    (hA : ∀ y : Seq2, (∀ j, y j = if j < J ^ 2 then 0 else Real.exp (-(h * Nat.sqrt j)) * v j) → ‖y‖ ^ 2 ≤ A) :
    ∃ ξ : Seq2, ‖ξ‖ ^ 2 ≤ C * J ^ 2 ∧
      ‖F (S w) - F (S (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j)) - ((F ∘L S) ∘L D) ξ‖ ^ 2 ≤ ‖S‖ ^ 2 * A := by
  let ξ : Seq2 := Tr fun j => (v j - t j) / auTau J p j
  let y : Seq2 := w - (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j) - D ξ
  have hy : ∀ j, y j = if j < J ^ 2 then 0 else Real.exp (-(h * Nat.sqrt j)) * v j := by
    intro j
    have h1 : y j = w j - (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j) j - D ξ j := rfl
    rw [h1, hD, hTr, hTr, hw]
    by_cases hj : j < J ^ 2
    · have hτ := (auTau_pos hJ p j).ne'
      simp only [auD, if_pos hj]
      field_simp
      ring
    · simp [auD, hj]
  refine ⟨ξ, ?_, ?_⟩
  · rw [au_trunc_norm (J ^ 2) _ ξ (hTr _)]
    exact au_xi_sum hJ p v t C ht
  · have h1 : F (S w) - F (S (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j)) - ((F ∘L S) ∘L D) ξ = F (S y) := by
      simp only [y, map_sub, ContinuousLinearMap.comp_apply]
    have h2 : ‖F (S y)‖ ≤ ‖S‖ * ‖y‖ :=
      calc ‖F (S y)‖ ≤ ‖F‖ * ‖S y‖ := F.le_opNorm _
        _ ≤ 1 * (‖S‖ * ‖y‖) := mul_le_mul hF (S.le_opNorm _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [h1]
    calc ‖F (S y)‖ ^ 2 ≤ (‖S‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ‖S‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA y hy) (sq_nonneg _)

/-! ### The law, and the numbers -/

private theorem au_law_congr {X : Type*} [MeasurableSpace X] {n : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (a a' : X → Fin n → ℝ) (σ : ℝ) (haa : ∀ᵐ x ∂π, a x = a' x) : realChannelLaw π a σ = realChannelLaw π a' σ := by
  haveI : IsProbabilityMeasure (realNoise n σ) := by
    unfold realNoise
    infer_instance
  unfold realChannelLaw
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ q ∂π.prod (realNoise n σ), a q.1 = a' q.1 := Measure.quasiMeasurePreserving_fst.ae haa
  filter_upwards [h1] with q hq
  rw [hq]

private theorem au_tail_number (h σ L M s G : ℝ) (hh : 0 < h) (hσ : σ = Real.exp (-L)) (hL : 1 ≤ L) (hM : 0 ≤ M)
    (J : ℕ) (hJ : 1 ≤ J) (hJL : 2 * L / h ≤ J) (hG : 2 * (s ^ 2 * M) ≤ G) :
    s ^ 2 * (M * ((J + 1) * Real.exp (-(2 * h * J)))) ≤ σ ^ 2 * (G * J ^ 2) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : 2 * L ≤ J * h := (div_le_iff₀ hh).mp hJL
  have h2 : Real.exp (-(2 * h * J)) ≤ σ ^ 2 := by
    rw [hσ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have h3 : (J : ℝ) + 1 ≤ 2 * J ^ 2 := by nlinarith
  have hsM : 0 ≤ s ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  calc s ^ 2 * (M * ((J + 1) * Real.exp (-(2 * h * J)))) = s ^ 2 * M * ((J + 1) * Real.exp (-(2 * h * J))) := by ring
    _ ≤ s ^ 2 * M * (2 * J ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)) hsM
    _ = σ ^ 2 * (2 * (s ^ 2 * M) * J ^ 2) := by ring
    _ ≤ _ := by gcongr

private theorem au_log_term (h σ L s c : ℝ) (hσ : σ = Real.exp (-L)) {J : ℕ} (hJ : 1 ≤ J) (p j : ℕ)
    (hc0 : 0 ≤ c) (hs : 0 ≤ s) (hc : c ≤ s * auD h J p j) :
    Real.log (1 + c ^ 2 / σ ^ 2) ≤ Real.log (1 + s ^ 2 * (Real.exp (L - h * Nat.sqrt j) * J ^ p /
      (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p))) ^ 2) := by
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.exp_pos _
  have h1 : Real.exp (L - h * Nat.sqrt j) * J ^ p / (J * ((Nat.sqrt j : ℝ) + 1) ^ (2 * p)) =
      Real.exp (-(h * Nat.sqrt j)) * auTau J p j / σ := by
    have : Real.exp (L - h * Nat.sqrt j) = Real.exp (-(h * Nat.sqrt j)) / σ := by
      rw [hσ, ← Real.exp_sub]
      congr 1
      ring
    rw [this]
    unfold auTau
    ring
  have h2 : c ≤ s * (Real.exp (-(h * Nat.sqrt j)) * auTau J p j) :=
    hc.trans (mul_le_mul_of_nonneg_left (auD_le h hJ p j) hs)
  apply Real.log_le_log (by positivity)
  rw [h1, ← mul_pow, ← div_pow]
  have h3 : c / σ ≤ s * (Real.exp (-(h * Nat.sqrt j)) * auTau J p j / σ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hσ0.le
  have h4 := pow_le_pow_left₀ (div_nonneg hc0 hσ0.le) h3 2
  linarith

theorem arrayCapacity_le {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Adm : X → Prop) (u : X → Y) (v : X → ℕ → ℝ) (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : p ≤ 1)
    (H : IsGravityModel Adm u v h p) :
    ∃ E L₀ : ℝ, ∀ σ : ℝ, 0 < σ → L₀ ≤ Real.log (1 / σ) → ∀ r : ℕ∞,
      arrayCapacity Adm u σ r ≤ ENNReal.ofReal (degreeSum h (p + 1) (Real.log (1 / σ)) r + E * Real.log (1 / σ) ^ 2) := by
  classical
  obtain ⟨S, R, z, hS, -⟩ := H.signal
  obtain ⟨C₁, hC₁⟩ := H.moments
  obtain ⟨C₂, hC₂⟩ := H.net
  obtain ⟨M, hM0, hM⟩ := au_tail h hh (max C₁ 0) (le_max_right _ _)
  obtain ⟨E', L₀, hL₀, hE'⟩ := exists_upper_sum_bound h (‖S‖ ^ 2) hh (sq_nonneg _) p hp
  obtain ⟨C, hC0, hCC⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₂ ≤ C := ⟨max C₂ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨G, hGC, hGM⟩ : ∃ G : ℝ, C ≤ G ∧ 2 * (‖S‖ ^ 2 * M) ≤ G := ⟨max C _, le_max_left _ _, le_max_right _ _⟩
  have hG0 : 0 ≤ G := hC0.trans hGC
  refine ⟨E' + (C + 2 * G) * (2 / h + 1) ^ 2, L₀, fun σ hσ hL r => ?_⟩
  have hσL : σ = Real.exp (-Real.log (1 / σ)) := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hσ]
  generalize Real.log (1 / σ) = L at hL hσL ⊢
  have hL1 : 1 ≤ L := hL₀.trans hL
  obtain ⟨J, hJ, hJ1, hJ2⟩ : ∃ J : ℕ, 1 ≤ J ∧ 2 * L / h ≤ J ∧ (J : ℝ) ≤ 2 * L / h + 1 := by
    have h0 : 0 < 2 * L / h := by positivity
    exact ⟨⌈2 * L / h⌉₊, Nat.ceil_pos.mpr h0, Nat.le_ceil _, (Nat.ceil_lt_add_one h0.le).le⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJsq : (J : ℝ) ^ 2 ≤ (2 / h + 1) ^ 2 * L ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hJ'.le (hJ2.trans ?_) 2
    have : (2 / h + 1) * L = 2 * L / h + L := by ring
    linarith
  obtain ⟨T, hT, hTc, hTn⟩ := hC₂ J hJ
  obtain ⟨D, hD⟩ := au_exists_diag (auD h J p) (auD h J p 0) fun j => by
    rw [abs_of_nonneg (auD_nonneg h hJ p j)]
    exact auD_antitone h hh hJ p (Nat.zero_le j)
  choose Tr hTr using au_exists_trunc (J ^ 2)
  unfold arrayCapacity
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun f => iSup_le fun hf => iSup_le fun π => iSup_le fun hπ =>
    iSup_le fun hA => ?_
  obtain ⟨F, hF, hFf⟩ := au_exists_frame f hf
  choose a ham ha using fun i => H.meas (f i)
  rw [au_law_congr π (fun x i => ⟪f i, u x⟫_ℝ) (fun x i => a i x) σ
    (hA.mono fun x hx => funext fun i => ha i x hx)]
  have hFS : ‖F ∘L S‖ ≤ ‖S‖ :=
    (ContinuousLinearMap.opNorm_comp_le F S).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  have key := mutualInfo_le_of_centers π (fun x i => a i x) (measurable_pi_iff.mpr ham) σ hσ ((F ∘L S) ∘L D)
    (T.image fun t => F (S (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j))) (hT.image _) (G * J ^ 2) (by positivity) (by
      filter_upwards [hA] with x hx
      obtain ⟨w, hw, huw⟩ := hS x hx
      obtain ⟨t, htT, ht⟩ := hTn x hx
      have hmom : ∀ l : ℕ, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), v x j ^ 2 ≤ max C₁ 0 * (l + 1) := fun l =>
        (hC₁ x hx l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      obtain ⟨ξ, hξ, hr⟩ := au_point S F hF h hJ p D hD Tr hTr (v x) t C₂ _ ht w hw (hM J (v x) hmom)
      refine ⟨_, Finset.mem_image_of_mem _ htT, ξ, hξ.trans ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hCC.trans hGC) (sq_nonneg _)
      · have hax : WithLp.toLp 2 (fun i => a i x) = F (S w) := by
          rw [← huw, hFf]
          congr 1
          funext i
          exact (ha i x hx).symm
        rw [hax]
        exact hr.trans (au_tail_number h σ L M ‖S‖ G hh hσL hL1 hM0 J hJ hJ1 hGM))
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : Real.log ((T.image fun t => F (S (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j))).card : ℝ) ≤
      C * J ^ 2 := by
    have h0 : (0 : ℝ) < ((T.image fun t => F (S (Tr fun j => Real.exp (-(h * Nat.sqrt j)) * t j))).card : ℝ) := by
      exact_mod_cast (hT.image _).card_pos
    rw [Real.log_le_iff_le_exp h0]
    refine (Nat.cast_le.mpr Finset.card_image_le).trans (hTc.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right hCC (sq_nonneg _)
  have hsum : (∑ j ∈ Finset.range n, Real.log (1 + snum ((F ∘L S) ∘L D) j ^ 2 / σ ^ 2)) / 2 ≤
      degreeSum h (p + 1) L n + E' * L ^ 2 := by
    refine le_trans ?_ (hE' L hL J hJ1 hJ2 n)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) zero_le_two
    refine au_log_term h σ L ‖S‖ _ hσL hJ p j (snum_nonneg _ _) (norm_nonneg _) ?_
    refine (au_snum_diag (F ∘L S) D (auD h J p) hD (auD_nonneg h hJ p) (auD_antitone h hh hJ p) j).trans ?_
    exact mul_le_mul_of_nonneg_right hFS (auD_nonneg h hJ p j)
  have hmono := degreeSum_mono h (p + 1) L hh hn
  have hlast : (C + 2 * G) * (J : ℝ) ^ 2 ≤ (C + 2 * G) * ((2 / h + 1) ^ 2 * L ^ 2) :=
    mul_le_mul_of_nonneg_left hJsq (by positivity)
  linarith

end MaxwellCapacity
