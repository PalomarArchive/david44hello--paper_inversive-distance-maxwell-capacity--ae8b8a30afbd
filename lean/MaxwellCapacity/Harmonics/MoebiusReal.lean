/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.Moebius
public import MaxwellCapacity.Harmonics.RealHarm

/-! The Möbius involution on `ℓ²` for all orders together, in the list of the real harmonics. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace MaxwellCapacity

/-- `V` acts on the harmonics of each order `m` as the involution of `IsMoebius`. -/
def IsRealMoebius (s : ℝ) (V : Seq2 →L[ℝ] Seq2) : Prop :=
  ∀ m : ℤ, ∃ W : Seq2 →L[ℝ] Seq2, IsMoebius m.natAbs s W ∧
    ∀ x x' : Seq2, (∀ i, x' i = x (hIdx m i)) → ∀ i, V x (hIdx m i) = W x' i

/-! ### Blocks of one order -/

private theorem sq_summable (x : Seq2) : Summable fun j : ℕ => x j ^ 2 := by
  have h := lp.summable_inner (𝕜 := ℝ) x x
  simpa [pow_two] using h

private theorem norm_sq_tsum (x : Seq2) : ‖x‖ ^ 2 = ∑' j : ℕ, x j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  simp [pow_two]

private theorem memlp_of_sq {f : ℕ → ℝ} (hf : Summable fun j => f j ^ 2) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by norm_num)).2
  simpa using hf

private theorem hIdx_injective (m : ℤ) : Function.Injective (hIdx m) := by
  intro i i' h
  have h1 := congrArg hNum h
  rwa [hNum_hIdx, hNum_hIdx] at h1

private theorem sqrt_hIdx (m : ℤ) (i : ℕ) : Nat.sqrt (hIdx m i) = i + m.natAbs := by
  have h := hNum_add_natAbs_hOrd (hIdx m i)
  rw [hNum_hIdx, hOrd_hIdx] at h
  exact h.symm

private noncomputable def idxEquiv : ℤ × ℕ ≃ ℕ where
  toFun p := hIdx p.1 p.2
  invFun j := (hOrd j, hNum j)
  left_inv p := Prod.ext (hOrd_hIdx p.1 p.2) (hNum_hIdx p.1 p.2)
  right_inv j := hIdx_hOrd_hNum j

private theorem idxEquiv_apply (m : ℤ) (i : ℕ) : idxEquiv (m, i) = hIdx m i := rfl

/-- The block of order `m`. -/
private noncomputable def blk (x : Seq2) (m : ℤ) : Seq2 :=
  ⟨fun i => x (hIdx m i), memlp_of_sq ((sq_summable x).comp_injective (hIdx_injective m))⟩

private theorem blk_apply (x : Seq2) (m : ℤ) (i : ℕ) : blk x m i = x (hIdx m i) := rfl

private theorem ext_blk {x y : Seq2} (h : ∀ m, blk x m = blk y m) : x = y := by
  ext j
  have h1 := congrArg (fun u : Seq2 => u (hNum j)) (h (hOrd j))
  simpa only [blk_apply, hIdx_hOrd_hNum] using h1

private theorem inner_blk (x y : Seq2) : ⟪x, y⟫_ℝ = ∑' m : ℤ, ⟪blk x m, blk y m⟫_ℝ := by
  have h : Summable fun p : ℤ × ℕ => ⟪x (idxEquiv p), y (idxEquiv p)⟫_ℝ :=
    idxEquiv.summable_iff.2 (lp.summable_inner (𝕜 := ℝ) x y)
  rw [lp.inner_eq_tsum, ← idxEquiv.tsum_eq, h.tsum_prod]
  apply tsum_congr
  intro m
  rw [lp.inner_eq_tsum]
  rfl

private theorem prod_le {f g : ℤ × ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (C : ℝ) (hfs : Summable f)
    (h : ∀ m, Summable (fun i => g (m, i)) ∧ ∑' i, g (m, i) ≤ C * ∑' i, f (m, i)) :
    Summable g ∧ ∑' p, g p ≤ C * ∑' p, f p := by
  have h1 := (summable_prod_of_nonneg hf).1 hfs
  have h2 : Summable fun m => ∑' i, g (m, i) :=
    Summable.of_nonneg_of_le (fun m => tsum_nonneg fun i => hg _) (fun m => (h m).2) (h1.2.mul_left C)
  have h3 : Summable g := (summable_prod_of_nonneg hg).2 ⟨fun m => (h m).1, h2⟩
  refine ⟨h3, ?_⟩
  rw [h3.tsum_prod, hfs.tsum_prod, ← tsum_mul_left]
  exact h2.tsum_le_tsum (fun m => (h m).2) (h1.2.mul_left C)

private theorem IsRealMoebius.blocks {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hV : IsRealMoebius s V) :
    ∃ W : ℤ → Seq2 →L[ℝ] Seq2, ∀ m, IsMoebius m.natAbs s (W m) ∧ ∀ x, blk (V x) m = W m (blk x m) := by
  choose W hW hW' using hV
  refine ⟨W, fun m => ⟨hW m, fun x => ?_⟩⟩
  ext i
  exact hW' m x (blk x m) (fun _ => rfl) i

private theorem moebius_norm_sq {μ : ℕ} {s : ℝ} {W : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hW : IsMoebius μ s W)
    (x : Seq2) : ‖W x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hW.symm hs hs1, hW.involutive hs hs1]

/-- The block operator, as a function. -/
private noncomputable def blockFun (W : ℕ → Seq2 →L[ℝ] Seq2) (x : Seq2) (j : ℕ) : ℝ :=
  W (hOrd j).natAbs (blk x (hOrd j)) (hNum j)

private theorem blockFun_hIdx (W : ℕ → Seq2 →L[ℝ] Seq2) (x : Seq2) (m : ℤ) (i : ℕ) :
    blockFun W x (hIdx m i) = W m.natAbs (blk x m) i := by
  rw [blockFun, hOrd_hIdx, hNum_hIdx]

private theorem blockFun_sq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (W : ℕ → Seq2 →L[ℝ] Seq2) (hW : ∀ μ, IsMoebius μ s (W μ))
    (x : Seq2) : (Summable fun j => blockFun W x j ^ 2) ∧ ∑' j, blockFun W x j ^ 2 ≤ 1 * ∑' j, x j ^ 2 := by
  have h := prod_le (f := fun p => x (idxEquiv p) ^ 2) (g := fun p => blockFun W x (idxEquiv p) ^ 2)
    (fun p => sq_nonneg _) (fun p => sq_nonneg _) 1 (idxEquiv.summable_iff.2 (sq_summable x)) (by
      intro m
      simp only [idxEquiv_apply, blockFun_hIdx]
      refine ⟨sq_summable _, ?_⟩
      rw [one_mul, ← norm_sq_tsum, moebius_norm_sq hs hs1 (hW _), norm_sq_tsum]
      exact le_rfl)
  rw [idxEquiv.tsum_eq (fun j => blockFun W x j ^ 2), idxEquiv.tsum_eq (fun j => x j ^ 2)] at h
  exact ⟨idxEquiv.summable_iff.1 h.1, h.2⟩

theorem exists_real_moebius (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : ∃ V : Seq2 →L[ℝ] Seq2, IsRealMoebius s V := by
  choose W hW using fun μ : ℕ => exists_moebius μ s hs hs1
  let L : Seq2 →ₗ[ℝ] Seq2 :=
    { toFun := fun x => ⟨blockFun W x, memlp_of_sq (blockFun_sq hs hs1 W hW x).1⟩
      map_add' := by
        intro x y
        ext j
        have h : blk (x + y) (hOrd j) = blk x (hOrd j) + blk y (hOrd j) := rfl
        change W _ (blk (x + y) (hOrd j)) (hNum j) = W _ (blk x (hOrd j)) (hNum j) + W _ (blk y (hOrd j)) (hNum j)
        rw [h, map_add]
        rfl
      map_smul' := by
        intro r x
        ext j
        have h : blk (r • x) (hOrd j) = r • blk x (hOrd j) := rfl
        change W _ (blk (r • x) (hOrd j)) (hNum j) = r • W _ (blk x (hOrd j)) (hNum j)
        rw [h, map_smul]
        rfl }
  have hL : ∀ x j, L x j = blockFun W x j := fun _ _ => rfl
  refine ⟨L.mkContinuous 1 ?_, ?_⟩
  · intro x
    have h := (blockFun_sq hs hs1 W hW x).2
    have h1 : ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_tsum, norm_sq_tsum]
      simpa only [hL, one_mul] using h
    rw [one_mul]
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  · intro m
    refine ⟨W m.natAbs, hW _, ?_⟩
    intro x x' hx i
    have h : x' = blk x m := by
      ext i
      exact hx i
    rw [h]
    exact blockFun_hIdx W x m i

theorem IsRealMoebius.involutive {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsRealMoebius s V)
    (x : Seq2) : V (V x) = x := by
  obtain ⟨W, hW⟩ := hV.blocks
  apply ext_blk
  intro m
  rw [(hW m).2, (hW m).2, (hW m).1.involutive hs hs1]

theorem IsRealMoebius.symm {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsRealMoebius s V)
    (x y : Seq2) : ⟪V x, y⟫_ℝ = ⟪x, V y⟫_ℝ := by
  obtain ⟨W, hW⟩ := hV.blocks
  rw [inner_blk, inner_blk]
  apply tsum_congr
  intro m
  rw [(hW m).2, (hW m).2, (hW m).1.symm hs hs1]

theorem IsRealMoebius.degree_le {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsRealMoebius s V)
    (x : Seq2) (hx : Summable fun j : ℕ => (2 * (Nat.sqrt j : ℝ) + 1) * x j ^ 2) :
    (Summable fun j : ℕ => (2 * (Nat.sqrt j : ℝ) + 1) * V x j ^ 2) ∧
      ∑' j : ℕ, (2 * (Nat.sqrt j : ℝ) + 1) * V x j ^ 2 ≤ (1 + s) / (1 - s) * ∑' j : ℕ, (2 * (Nat.sqrt j : ℝ) + 1) * x j ^ 2 := by
  obtain ⟨W, hW⟩ := hV.blocks
  have hw : ∀ (y : Seq2) (m : ℤ) (i : ℕ), (2 * (Nat.sqrt (idxEquiv (m, i)) : ℝ) + 1) * y (idxEquiv (m, i)) ^ 2 =
      2 * (((i : ℝ) + m.natAbs + 1 / 2) * blk y m i ^ 2) := by
    intro y m i
    rw [idxEquiv_apply, sqrt_hIdx, blk_apply]
    push_cast
    ring
  have hfs := idxEquiv.summable_iff.2 hx
  have h := prod_le (f := fun p => (2 * (Nat.sqrt (idxEquiv p) : ℝ) + 1) * x (idxEquiv p) ^ 2)
    (g := fun p => (2 * (Nat.sqrt (idxEquiv p) : ℝ) + 1) * V x (idxEquiv p) ^ 2)
    (fun p => by positivity) (fun p => by positivity) ((1 + s) / (1 - s)) hfs (by
      intro m
      have h1 : Summable fun i : ℕ => ((i : ℝ) + m.natAbs + 1 / 2) * blk x m i ^ 2 := by
        have h2 := ((summable_prod_of_nonneg (fun p => by dsimp; positivity)).1 hfs).1 m
        simp only [Function.comp_def, hw] at h2
        exact (summable_mul_left_iff (by norm_num)).1 h2
      have h3 := (hW m).1.degree_le hs hs1 (blk x m) h1
      simp only [hw, (hW m).2, tsum_mul_left]
      refine ⟨h3.1.mul_left 2, ?_⟩
      linarith [h3.2])
  rw [idxEquiv.tsum_eq (fun j => (2 * (Nat.sqrt j : ℝ) + 1) * V x j ^ 2),
    idxEquiv.tsum_eq (fun j => (2 * (Nat.sqrt j : ℝ) + 1) * x j ^ 2)] at h
  exact ⟨idxEquiv.summable_iff.1 h.1, h.2⟩

/-! ### The vectors of the numbers `z`, and their totality -/

private theorem abs_sq_lt_one {z : ℝ} (hz : |z| < 1) : |z ^ 2| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg z) hz two_ne_zero

private theorem kvec_sq (μ i : ℕ) (z : ℝ) :
    (√((i + 2 * μ).choose i : ℝ) * z ^ i) ^ 2 = ((i + 2 * μ).choose (2 * μ) : ℝ) * (z ^ 2) ^ i := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.choose_symm_add, ← pow_mul, ← pow_mul, Nat.mul_comm i 2]

private noncomputable def kvec (μ : ℕ) (z : ℝ) (hz : |z| < 1) : Seq2 :=
  ⟨fun i => √((i + 2 * μ).choose i : ℝ) * z ^ i, memlp_of_sq (by
    simp only [kvec_sq]
    exact summable_choose_mul_geometric_of_norm_lt_one (2 * μ) (by rw [Real.norm_eq_abs]; exact abs_sq_lt_one hz))⟩

private theorem kvec_apply (μ : ℕ) (z : ℝ) (hz : |z| < 1) (i : ℕ) :
    kvec μ z hz i = √((i + 2 * μ).choose i : ℝ) * z ^ i := rfl

private theorem hasSum_kvec (μ : ℕ) (z : ℝ) (hz : |z| < 1) (u : Seq2) :
    HasSum (fun i => √((i + 2 * μ).choose i : ℝ) * z ^ i * u i) ⟪kvec μ z hz, u⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (kvec μ z hz) u
  have e : (fun i => √((i + 2 * μ).choose i : ℝ) * z ^ i * u i) = fun i => ⟪kvec μ z hz i, u i⟫_ℝ := by
    funext i
    rw [RCLike.inner_apply, conj_trivial, kvec_apply]
    ring
  rw [e]
  exact h

section
open scoped ENNReal NNReal

private theorem series_unique (c : ℕ → ℝ) (hc : ∀ z : ℝ, |z| < 1 → HasSum (fun i : ℕ => c i * z ^ i) 0) : ∀ i, c i = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hsum : Summable (fun n : ℕ => ‖p n‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ n) := by
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using (hc (1 / 2) (by norm_num)).summable.norm
  have hr : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable hsum
  have hball : HasFPowerSeriesOnBall (0 : ℝ → ℝ) p 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine { r_le := hr, r_pos := by norm_num, hasSum := ?_ }
    intro z hz
    have hzhalf : ‖z‖₊ < (1 / 2 : ℝ≥0) := ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hz)
    have hzreal : ‖z‖ < (1 / 2 : ℝ) := by exact_mod_cast hzhalf
    have hz1 : |z| < 1 := by
      rw [Real.norm_eq_abs] at hzreal
      linarith
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using hc z hz1
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 := ⟨((1 / 2 : ℝ≥0) : ℝ≥0∞), hball⟩
  have hc0 : c = 0 := by
    simpa only [p, FormalMultilinearSeries.ofScalars_series_eq_zero] using hp.eq_zero
  intro i
  exact congrFun hc0 i

end

private theorem kvec_total (μ : ℕ) {u v : Seq2} (h : ∀ z hz, ⟪kvec μ z hz, u⟫_ℝ = ⟪kvec μ z hz, v⟫_ℝ) : u = v := by
  have h1 := series_unique (fun i => √((i + 2 * μ).choose i : ℝ) * (u i - v i)) (by
    intro z hz
    have h2 := (hasSum_kvec μ z hz u).sub (hasSum_kvec μ z hz v)
    rw [h z hz, sub_self] at h2
    convert h2 using 1
    funext i
    ring)
  ext i
  have hc : (0 : ℝ) < ((i + 2 * μ).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right i (2 * μ))
  exact sub_eq_zero.1 ((mul_eq_zero.1 (h1 i)).resolve_left (Real.sqrt_pos.2 hc).ne')

private theorem denom_pos {s z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) : 0 < 1 - s * z := by
  have h : 0 < s * (1 - z) := mul_pos hs (sub_pos.mpr (abs_lt.mp hz).2)
  nlinarith

private theorem transform_mem {s z : ℝ} (hs : 0 < s) (hs1 : s < 1) (hz : |z| < 1) : |(s - z) / (1 - s * z)| < 1 := by
  have hd := denom_pos hs hs1 hz
  obtain ⟨hz0, hz1⟩ := abs_lt.mp hz
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith [mul_pos (show 0 < 1 + s by linarith) (show 0 < 1 - z by linarith)]
  · apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos (show 0 < 1 - s by linarith) (show 0 < 1 + z by linarith)]

private theorem moebius_kvec {μ : ℕ} {s : ℝ} {W : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hW : IsMoebius μ s W)
    (z : ℝ) (hz : |z| < 1) : W (kvec μ z hz) =
      (√(1 - s ^ 2) ^ (2 * μ + 1) / (1 - s * z) ^ (2 * μ + 1)) • kvec μ ((s - z) / (1 - s * z)) (transform_mem hs hs1 hz) :=
  hW z _ _ hz (fun _ => rfl) (fun _ => rfl)

private theorem moebius_unique {μ : ℕ} {s : ℝ} {V W : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsMoebius μ s V)
    (hW : IsMoebius μ s W) : V = W := by
  apply ContinuousLinearMap.ext
  intro x
  apply kvec_total μ
  intro z hz
  rw [← hV.symm hs hs1, ← hW.symm hs hs1, moebius_kvec hs hs1 hV, moebius_kvec hs hs1 hW]

/-! ### The generating function of one block -/

/-- `|1 - z y|²` in the coordinates of the ball. -/
private noncomputable def nf (z : ℝ) (y : Space3) : ℝ := 1 - 2 * z * y 2 + z ^ 2 * ‖y‖ ^ 2

private theorem norm_sq3 (y : Space3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem nf_pos {z : ℝ} (hz : |z| < 1) {y : Space3} (hy : ‖y‖ ≤ 1) : 0 < nf z y := by
  have h0 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  rw [norm_sq3] at h0
  have h1 : |y 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
  have h3 : z * y 2 < 1 := by
    calc z * y 2 ≤ |z * y 2| := le_abs_self _
      _ = |z| * |y 2| := abs_mul _ _
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ < 1 := by rwa [mul_one]
  have h4 : nf z y = (1 - z * y 2) ^ 2 + (z * y 0) ^ 2 + (z * y 1) ^ 2 := by
    rw [nf, norm_sq3]
    ring
  rw [h4]
  have h5 := pow_pos (sub_pos.2 h3) 2
  have h6 := sq_nonneg (z * y 0)
  have h7 := sq_nonneg (z * y 1)
  linarith

private theorem rpow_half {t : ℝ} (ht : 0 < t) (μ : ℕ) : t ^ ((μ : ℝ) + 1 / 2) = √t ^ (2 * μ + 1) := by
  rw [Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow, pow_succ, pow_mul, Real.sq_sqrt ht.le]

/-- The real or the imaginary part, as the order asks for. -/
private noncomputable def part (m : ℤ) : ℂ →L[ℝ] ℝ :=
  if m = 0 then Complex.reCLM else if 0 < m then √2 • Complex.reCLM else √2 • Complex.imCLM

private theorem sharm_hIdx (m : ℤ) (i : ℕ) (y : Space3) :
    sharm (hIdx m i) y = part m ((-Complex.I) ^ m.natAbs * harm (m.natAbs : ℤ) i y) := by
  unfold sharm part
  rw [hOrd_hIdx, hNum_hIdx]
  split_ifs with h h1
  · subst h
    simp
  · simp
  · simp

private noncomputable def kap (m : ℤ) (y : Space3) : ℝ :=
  √((2 * m.natAbs).factorial : ℝ) / (2 ^ m.natAbs * (m.natAbs.factorial : ℝ)) *
    part m (((y 0 : ℂ) + -Complex.I * (y 1 : ℂ)) ^ m.natAbs)

private theorem kap_scale (m : ℤ) (r : ℝ) {y y' : Space3} (h0 : y' 0 = r * y 0) (h1 : y' 1 = r * y 1) :
    kap m y' = r ^ m.natAbs * kap m y := by
  have h : ((y' 0 : ℂ) + -Complex.I * (y' 1 : ℂ)) ^ m.natAbs =
      (r ^ m.natAbs : ℝ) • ((y 0 : ℂ) + -Complex.I * (y 1 : ℂ)) ^ m.natAbs := by
    rw [h0, h1, Complex.real_smul]
    push_cast
    rw [← mul_pow]
    congr 1
    ring
  rw [kap, kap, h, map_smul, smul_eq_mul]
  ring

private theorem hasSum_block (m : ℤ) (y : Space3) (hy : ‖y‖ ≤ 1) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun i : ℕ => √((i + 2 * m.natAbs).choose i : ℝ) * z ^ i *
      (sharm (hIdx m i) y / √(2 * (Nat.sqrt (hIdx m i) : ℝ) + 1))) (kap m y / √(nf z y) ^ (2 * m.natAbs + 1)) := by
  have h := harm_generating (m.natAbs : ℤ) y hy z hz
  simp only [Int.natAbs_natCast, if_pos (Int.natCast_nonneg m.natAbs)] at h
  have h3 := (part m).hasSum (h.mul_left ((-Complex.I) ^ m.natAbs))
  have hI : (-Complex.I) ^ m.natAbs * Complex.I ^ m.natAbs = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  convert h3 using 1
  · funext i
    have e : ∀ (r : ℝ) (w : ℂ), (-Complex.I) ^ m.natAbs * ((r : ℂ) * w) = r • ((-Complex.I) ^ m.natAbs * w) := by
      intro r w
      rw [Complex.real_smul]
      ring
    rw [e, map_smul, ← sharm_hIdx, smul_eq_mul, sqrt_hIdx, deg, Int.natAbs_natCast]
    ring
  · rw [← rpow_half (nf_pos hz hy), kap]
    have e : ∀ (r t : ℝ) (w : ℂ), (-Complex.I) ^ m.natAbs * ((r : ℂ) * Complex.I ^ m.natAbs * w / (t : ℂ)) = (r / t) • w := by
      intro r t w
      rw [Complex.real_smul, Complex.ofReal_div]
      calc _ = ((-Complex.I) ^ m.natAbs * Complex.I ^ m.natAbs) * ((r : ℂ) / (t : ℂ) * w) := by ring
        _ = _ := by rw [hI, one_mul]
    rw [e, map_smul, smul_eq_mul, nf]
    ring

private theorem inner_point (m : ℤ) {x : Seq2} {y : Space3} (hy : ‖y‖ ≤ 1)
    (hx : ∀ j, x j = sharm j y / √(2 * (Nat.sqrt j : ℝ) + 1)) (z : ℝ) (hz : |z| < 1) :
    ⟪kvec m.natAbs z hz, blk x m⟫_ℝ = kap m y / √(nf z y) ^ (2 * m.natAbs + 1) := by
  apply (hasSum_kvec m.natAbs z hz (blk x m)).unique
  simp only [blk_apply, hx]
  exact hasSum_block m y hy z hz

/-! ### The Möbius map in coordinates -/

private theorem axis3_zero : axis3 0 = 0 := by simp [axis3]
private theorem axis3_one : axis3 1 = 0 := by simp [axis3]
private theorem axis3_two : axis3 2 = 1 := by simp [axis3]

private theorem dist_axis {s : ℝ} (hs : 0 < s) (y : Space3) : dist y (s⁻¹ • axis3) = √(nf s y) / s := by
  have h : dist y (s⁻¹ • axis3) ^ 2 = nf s y / s ^ 2 := by
    rw [dist_eq_norm, norm_sq3, nf, norm_sq3]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis3_zero, axis3_one, axis3_two]
    field_simp
    ring
  rw [← Real.sqrt_sq (dist_nonneg (x := y) (y := s⁻¹ • axis3)), h, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]

private theorem mobFactor_eq {s : ℝ} (hs : 0 < s) (y : Space3) : mobFactor s y = √(1 - s ^ 2) / √(nf s y) := by
  rw [mobFactor, dist_axis hs]
  field_simp

private theorem mob_coord {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) (i : Fin 3) :
    mob s y i = (1 - s ^ 2) / nf s y * (y i - s⁻¹ * axis3 i) + s⁻¹ * axis3 i := by
  have hn : 0 < nf s y := nf_pos (by rwa [abs_of_pos hs]) hy
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h : (√(1 - s ^ 2) / s / dist y (s⁻¹ • axis3)) ^ 2 = (1 - s ^ 2) / nf s y := by
    change mobFactor s y ^ 2 = _
    rw [mobFactor_eq hs, div_pow, Real.sq_sqrt h1, Real.sq_sqrt hn.le]
  rw [mob, EuclideanGeometry.inversion, h]
  simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem norm_mob_real {s a b c D : ℝ} (hs : s ≠ 0) (hD : D ≠ 0) (hDe : D = 1 - 2 * s * c + s ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) :
    1 - (((1 - s ^ 2) / D * a) ^ 2 + ((1 - s ^ 2) / D * b) ^ 2 + ((1 - s ^ 2) / D * (c - s⁻¹) + s⁻¹) ^ 2) =
      (1 - s ^ 2) / D * (1 - (a ^ 2 + b ^ 2 + c ^ 2)) := by
  field_simp
  rw [hDe]
  ring

private theorem nf_mob_real {s z a b c D : ℝ} (hs : s ≠ 0) (hD : D ≠ 0) (hz : 1 - s * z ≠ 0)
    (hDe : D = 1 - 2 * s * c + s ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) :
    (1 - s * z) ^ 2 * (1 - 2 * ((s - z) / (1 - s * z)) * c + ((s - z) / (1 - s * z)) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) =
      D * (1 - 2 * z * ((1 - s ^ 2) / D * (c - s⁻¹) + s⁻¹) +
        z ^ 2 * (((1 - s ^ 2) / D * a) ^ 2 + ((1 - s ^ 2) / D * b) ^ 2 + ((1 - s ^ 2) / D * (c - s⁻¹) + s⁻¹) ^ 2)) := by
  have h1 : (1 - s * z) ^ 2 * (1 - 2 * ((s - z) / (1 - s * z)) * c + ((s - z) / (1 - s * z)) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) =
      (1 - s * z) ^ 2 - 2 * (s - z) * (1 - s * z) * c + (s - z) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    field_simp
  have h2 := norm_mob_real hs hD hDe
  have h3 : ((1 - s ^ 2) / D * a) ^ 2 + ((1 - s ^ 2) / D * b) ^ 2 + ((1 - s ^ 2) / D * (c - s⁻¹) + s⁻¹) ^ 2 =
      1 - (1 - s ^ 2) / D * (1 - (a ^ 2 + b ^ 2 + c ^ 2)) := by linarith
  rw [h1, h3]
  field_simp
  rw [hDe]
  ring

private theorem norm_mob_le' {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) : ‖mob s y‖ ≤ 1 := by
  have hn : 0 < nf s y := nf_pos (by rwa [abs_of_pos hs]) hy
  have h0 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h := norm_mob_real (a := y 0) (b := y 1) (c := y 2) hs.ne' hn.ne' (by rw [nf, norm_sq3])
  have h2 : ‖mob s y‖ ^ 2 ≤ 1 := by
    have h3 : 0 ≤ (1 - s ^ 2) / nf s y * (1 - ‖y‖ ^ 2) := mul_nonneg (div_nonneg h1 hn.le) (by linarith)
    rw [norm_sq3] at h3
    rw [norm_sq3, mob_coord hs hs1 y hy, mob_coord hs hs1 y hy, mob_coord hs hs1 y hy, axis3_zero, axis3_one, axis3_two]
    simp only [mul_zero, sub_zero, add_zero, mul_one]
    linarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2

private theorem nf_mob {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (y : Space3) (hy : ‖y‖ ≤ 1) (z : ℝ) (hz : |z| < 1) :
    (1 - s * z) ^ 2 * nf ((s - z) / (1 - s * z)) y = nf s y * nf z (mob s y) := by
  have hn : 0 < nf s y := nf_pos (by rwa [abs_of_pos hs]) hy
  have h := nf_mob_real (a := y 0) (b := y 1) (c := y 2) hs.ne' hn.ne' (denom_pos hs hs1 hz).ne' (by rw [nf, norm_sq3])
  have e : nf z (mob s y) = 1 - 2 * z * mob s y 2 + z ^ 2 * ‖mob s y‖ ^ 2 := rfl
  rw [nf, norm_sq3, h, e, norm_sq3, mob_coord hs hs1 y hy, mob_coord hs hs1 y hy, mob_coord hs hs1 y hy, axis3_zero,
    axis3_one, axis3_two]
  simp only [mul_zero, sub_zero, add_zero, mul_one]

private theorem scalar_identity (μ : ℕ) {A B w P Q K : ℝ} (hB : 0 < B) (hw : 0 < w) (hP : 0 < P) (hQ : 0 < Q)
    (h : w * P = B * Q) :
    A ^ (2 * μ + 1) / w ^ (2 * μ + 1) * (K / P ^ (2 * μ + 1)) = A / B * ((A ^ 2 / B ^ 2) ^ μ * K / Q ^ (2 * μ + 1)) := by
  have e : w ^ (2 * μ + 1) * P ^ (2 * μ + 1) = B ^ (2 * μ + 1) * Q ^ (2 * μ + 1) := by rw [← mul_pow, h, mul_pow]
  rw [div_mul_div_comm, e, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

/-- It maps the vector of a point `y` of the open ball to a multiple of the vector of `mob s y`. -/
theorem IsRealMoebius.apply_point {s : ℝ} {V : Seq2 →L[ℝ] Seq2} (hs : 0 < s) (hs1 : s < 1) (hV : IsRealMoebius s V)
    (y : Space3) (hy : ‖y‖ < 1) (x x' : Seq2) (hx : ∀ j, x j = sharm j y / √(2 * (Nat.sqrt j : ℝ) + 1))
    (hx' : ∀ j, x' j = sharm j (mob s y) / √(2 * (Nat.sqrt j : ℝ) + 1)) : V x = mobFactor s y • x' := by
  obtain ⟨W, hW⟩ := hV.blocks
  apply ext_blk
  intro m
  have hsm : blk (mobFactor s y • x') m = mobFactor s y • blk x' m := rfl
  rw [(hW m).2, hsm]
  apply kvec_total m.natAbs
  intro z hz
  have hs' : |s| < 1 := by rwa [abs_of_pos hs]
  have hn : 0 < nf s y := nf_pos hs' hy.le
  have hy' := norm_mob_le' hs hs1 y hy.le
  have hw := denom_pos hs hs1 hz
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  rw [← (hW m).1.symm hs hs1, moebius_kvec hs hs1 (hW m).1, real_inner_smul_left, real_inner_smul_right,
    inner_point m hy.le hx, inner_point m hy' hx', mobFactor_eq hs]
  have hk : kap m (mob s y) = ((1 - s ^ 2) / nf s y) ^ m.natAbs * kap m y := by
    apply kap_scale
    · rw [mob_coord hs hs1 y hy.le, axis3_zero]
      ring
    · rw [mob_coord hs hs1 y hy.le, axis3_one]
      ring
  have hP := nf_pos (transform_mem hs hs1 hz) hy.le
  have hQ := nf_pos hz hy'
  have h2 : (1 - s * z) * √(nf ((s - z) / (1 - s * z)) y) = √(nf s y) * √(nf z (mob s y)) := by
    rw [← Real.sqrt_mul hn.le, ← nf_mob hs hs1 y hy.le z hz, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le]
  have h3 := scalar_identity m.natAbs (A := √(1 - s ^ 2)) (K := kap m y) (Real.sqrt_pos.2 hn) hw (Real.sqrt_pos.2 hP)
    (Real.sqrt_pos.2 hQ) h2
  rw [Real.sq_sqrt h1, Real.sq_sqrt hn.le] at h3
  rw [h3, hk]

/-! ### The two-center matrix -/

private theorem blk_single_same (j : ℕ) :
    blk (lp.single 2 j (1 : ℝ)) (hOrd j) = (lp.single 2 (hNum j) (1 : ℝ) : Seq2) := by
  ext i
  rw [blk_apply]
  by_cases h : i = hNum j
  · rw [h, hIdx_hOrd_hNum, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne]
    intro h1
    apply h
    rw [← h1, hNum_hIdx]

private theorem blk_single_ne {m : ℤ} {j : ℕ} (h : m ≠ hOrd j) : blk (lp.single 2 j (1 : ℝ)) m = 0 := by
  ext i
  rw [blk_apply, lp.single_apply_ne _ _ _ (fun h1 => h (by rw [← h1, hOrd_hIdx]))]
  rfl

private theorem integral_pow_exp (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(d * t)) = (n.factorial : ℝ) / d ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := d) (by positivity) hd
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  have e : (1 / d) ^ ((n : ℝ) + 1) = (1 / d) ^ (n + 1) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [h, e, one_div, inv_pow, div_eq_mul_inv, mul_comm]

private theorem modeFun_mul (a b θa θb : ℝ) (μ i j : ℕ) (t : ℝ) :
    modeFun b θb μ i t * modeFun a θa μ j t =
      b ^ (i + μ) * a ^ (j + μ) / (√((i.factorial : ℝ) * ((i + 2 * μ).factorial : ℝ)) *
        √((j.factorial : ℝ) * ((j + 2 * μ).factorial : ℝ))) *
        (t ^ (i + μ + (j + μ)) * Real.exp (-((a * Real.cosh θa + b * Real.cosh θb) * t))) := by
  have e : Real.exp (-((a * Real.cosh θa + b * Real.cosh θb) * t)) =
      Real.exp (-(t * (b * Real.cosh θb))) * Real.exp (-(t * (a * Real.cosh θa))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, modeFun, modeFun, mul_pow, mul_pow, pow_add t (i + μ) (j + μ)]
  ring

private theorem inner_half {f g : Half2} {F G : ℝ → ℝ} (hf : (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] F)
    (hg : (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] G) : ⟪f, g⟫_ℝ = ∫ t in Set.Ioi (0 : ℝ), F t * G t := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The sum over one order. -/
private theorem block_sum (μ : ℕ) (a b d θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) {Wa Wb : Seq2 →L[ℝ] Seq2}
    (hWa : IsMoebius μ (Real.exp (-θa)) Wa) (hWb : IsMoebius μ (Real.exp (-θb)) Wb) (i j : ℕ) :
    ∑' n : ℕ, Wb (lp.single 2 i (1 : ℝ)) n * Real.exp (-((θa + θb) * ((n : ℝ) + μ))) * Wa (lp.single 2 j (1 : ℝ)) n =
      √(b * Real.exp θb) * √(a * Real.exp θa) *
        (b ^ (i + μ) * a ^ (j + μ) / (√((i.factorial : ℝ) * ((i + 2 * μ).factorial : ℝ)) *
          √((j.factorial : ℝ) * ((j + 2 * μ).factorial : ℝ)))) *
        (((i + μ + (j + μ)).factorial : ℝ) / d ^ (i + μ + (j + μ) + 1)) := by
  have hd0 : 0 < d := by
    rw [← hd]
    exact add_pos (mul_pos ha (Real.cosh_pos _)) (mul_pos hb (Real.cosh_pos _))
  obtain ⟨O, hO⟩ := oneSided_factorization_moebius μ (a * Real.sinh θa) (mul_pos ha (Real.sinh_pos_iff.2 hθa))
  obtain ⟨Va, Qa, hVa, hQa, hOa⟩ := hO a θa ha hθa rfl
  obtain ⟨Vb, Qb, hVb, hQb, hOb⟩ := hO b θb hb hθb hs.symm
  have e1 : Va = Wa := moebius_unique (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) hVa hWa
  have e2 : Vb = Wb := moebius_unique (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) hVb hWb
  rw [e1] at hOa
  rw [e2] at hOb
  calc ∑' n : ℕ, Wb (lp.single 2 i (1 : ℝ)) n * Real.exp (-((θa + θb) * ((n : ℝ) + μ))) * Wa (lp.single 2 j (1 : ℝ)) n
      = ⟪Qb (Wb (lp.single 2 i (1 : ℝ))), Qa (Wa (lp.single 2 j (1 : ℝ)))⟫_ℝ := by
        rw [lp.inner_eq_tsum]
        apply tsum_congr
        intro n
        have e : Real.exp (-((θa + θb) * ((n : ℝ) + μ))) =
            Real.exp (-(θb * ((n : ℝ) + μ))) * Real.exp (-(θa * ((n : ℝ) + μ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [RCLike.inner_apply, conj_trivial, hQa, hQb, e]
        ring
    _ = ⟪O (Qb (Wb (lp.single 2 i (1 : ℝ)))), O (Qa (Wa (lp.single 2 j (1 : ℝ))))⟫_ℝ := (O.inner_map_map _ _).symm
    _ = ∫ t in Set.Ioi (0 : ℝ), (√(b * Real.exp θb) * modeFun b θb μ i t) * (√(a * Real.exp θa) * modeFun a θa μ j t) :=
        inner_half (hOb i) (hOa j)
    _ = ∫ t in Set.Ioi (0 : ℝ), (√(b * Real.exp θb) * √(a * Real.exp θa) *
          (b ^ (i + μ) * a ^ (j + μ) / (√((i.factorial : ℝ) * ((i + 2 * μ).factorial : ℝ)) *
            √((j.factorial : ℝ) * ((j + 2 * μ).factorial : ℝ))))) *
          (t ^ (i + μ + (j + μ)) * Real.exp (-(d * t))) := by
        congr 1
        funext t
        have h := modeFun_mul a b θa θb μ i j t
        rw [hd] at h
        calc _ = √(b * Real.exp θb) * √(a * Real.exp θa) * (modeFun b θb μ i t * modeFun a θa μ j t) := by ring
          _ = _ := by rw [h, mul_assoc (√(b * Real.exp θb) * √(a * Real.exp θa))]
    _ = _ := by rw [integral_const_mul, integral_pow_exp _ hd0]

private theorem exp_sqrt_cancel {a b θa θb : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-((θa + θb) / 2)) / √(a * b) * (√(b * Real.exp θb) * √(a * Real.exp θa)) = 1 := by
  have ha' : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hb' : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have e : Real.exp (-((θa + θb) / 2)) * (Real.exp (θb / 2) * Real.exp (θa / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le, ← Real.exp_half, ← Real.exp_half]
  calc _ = Real.exp (-((θa + θb) / 2)) * (Real.exp (θb / 2) * Real.exp (θa / 2)) * ((√a / √a) * (√b / √b)) := by ring
    _ = 1 := by rw [e, div_self ha', div_self hb', one_mul, one_mul]

private theorem sqrt_split (l i μ : ℕ) :
    √(((2 * l + 1) * i.factorial * (i + 2 * μ).factorial : ℕ) : ℝ) =
      √(2 * (l : ℝ) + 1) * √((i.factorial : ℝ) * ((i + 2 * μ).factorial : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity)]
  push_cast
  rw [mul_assoc]

/-- Two involutions, one for each sphere, make the two-center matrix diagonal. -/
theorem IsRealMoebius.twoCenter_eq (a b d θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hθa : 0 < θa) (hθb : 0 < θb)
    (hd : a * Real.cosh θa + b * Real.cosh θb = d) (hs : a * Real.sinh θa = b * Real.sinh θb) {Va Vb : Seq2 →L[ℝ] Seq2}
    (hVa : IsRealMoebius (Real.exp (-θa)) Va) (hVb : IsRealMoebius (Real.exp (-θb)) Vb) (i j : ℕ) :
    twoCenter b a d i j = (-1) ^ hNum i * Real.exp (-((θa + θb) / 2)) / √(a * b) /
        (√(2 * (Nat.sqrt i : ℝ) + 1) * √(2 * (Nat.sqrt j : ℝ) + 1)) *
      ∑' k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * Real.exp (-((θa + θb) * Nat.sqrt k)) * Va (lp.single 2 j (1 : ℝ)) k := by
  obtain ⟨Wa, hWa⟩ := hVa.blocks
  obtain ⟨Wb, hWb⟩ := hVb.blocks
  have value : ∀ {V : Seq2 →L[ℝ] Seq2} {W : ℤ → Seq2 →L[ℝ] Seq2}, (∀ m x, blk (V x) m = W m (blk x m)) →
      ∀ q k : ℕ, hOrd k ≠ hOrd q → V (lp.single 2 q (1 : ℝ)) k = 0 := by
    intro V W hW q k h
    have h1 := congrArg (fun u : Seq2 => u (hNum k)) (hW (hOrd k) (lp.single 2 q (1 : ℝ)))
    simp only [blk_apply, hIdx_hOrd_hNum] at h1
    rw [h1, blk_single_ne h, map_zero]
    rfl
  by_cases h : hOrd i = hOrd j
  · have hsupp : Function.support (fun k : ℕ => Vb (lp.single 2 i (1 : ℝ)) k * Real.exp (-((θa + θb) * Nat.sqrt k)) *
        Va (lp.single 2 j (1 : ℝ)) k) ⊆ Set.range (hIdx (hOrd i)) := by
      intro k hk
      by_contra hr
      apply hk
      have h1 : hOrd k ≠ hOrd i := by
        intro h2
        apply hr
        exact ⟨hNum k, by rw [← h2, hIdx_hOrd_hNum]⟩
      change Vb (lp.single 2 i (1 : ℝ)) k * _ * _ = 0
      rw [value (fun m => (hWb m).2) i k h1, zero_mul, zero_mul]
    have hterm : ∀ n : ℕ, Vb (lp.single 2 i (1 : ℝ)) (hIdx (hOrd i) n) *
          Real.exp (-((θa + θb) * Nat.sqrt (hIdx (hOrd i) n))) * Va (lp.single 2 j (1 : ℝ)) (hIdx (hOrd i) n) =
        Wb (hOrd i) (lp.single 2 (hNum i) (1 : ℝ)) n * Real.exp (-((θa + θb) * ((n : ℝ) + (hOrd i).natAbs))) *
          Wa (hOrd i) (lp.single 2 (hNum j) (1 : ℝ)) n := by
      intro n
      rw [← blk_apply (Vb _), ← blk_apply (Va _), (hWb _).2, (hWa _).2, blk_single_same, sqrt_hIdx]
      rw [h, blk_single_same]
      push_cast
      rfl
    have hi := hNum_add_natAbs_hOrd i
    have hj := hNum_add_natAbs_hOrd j
    rw [← h] at hj
    rw [← (hIdx_injective (hOrd i)).tsum_eq hsupp, tsum_congr hterm,
      block_sum (hOrd i).natAbs a b d θa θb ha hb hθa hθb hd hs (hWa _).1 (hWb _).1, hi, hj, twoCenter, if_pos h, ← h,
      sqrt_split, sqrt_split]
    have e := exp_sqrt_cancel (θa := θa) (θb := θb) ha hb
    symm
    calc _ = (Real.exp (-((θa + θb) / 2)) / √(a * b) * (√(b * Real.exp θb) * √(a * Real.exp θa))) *
          ((-1) ^ hNum i * (((Nat.sqrt i + Nat.sqrt j).factorial : ℕ) : ℝ) * b ^ Nat.sqrt i * a ^ Nat.sqrt j /
          (d ^ (Nat.sqrt i + Nat.sqrt j + 1) *
            (√(2 * (Nat.sqrt i : ℝ) + 1) * √(((hNum i).factorial : ℝ) * ((hNum i + 2 * (hOrd i).natAbs).factorial : ℝ))) *
            (√(2 * (Nat.sqrt j : ℝ) + 1) * √(((hNum j).factorial : ℝ) * ((hNum j + 2 * (hOrd i).natAbs).factorial : ℝ))))) := by
          ring
      _ = _ := by rw [e, one_mul]
  · have h0 : ∀ k : ℕ, Vb (lp.single 2 i (1 : ℝ)) k * Real.exp (-((θa + θb) * Nat.sqrt k)) *
        Va (lp.single 2 j (1 : ℝ)) k = 0 := by
      intro k
      by_cases hk : hOrd k = hOrd i
      · rw [value (fun m => (hWa m).2) j k (by rw [hk]; exact h), mul_zero]
      · rw [value (fun m => (hWb m).2) i k hk, zero_mul, zero_mul]
    rw [twoCenter, if_neg h, tsum_congr h0, tsum_zero, mul_zero]

end MaxwellCapacity
