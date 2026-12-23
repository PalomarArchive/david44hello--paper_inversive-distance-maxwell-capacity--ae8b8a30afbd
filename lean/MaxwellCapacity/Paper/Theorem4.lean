/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapSums
public import MaxwellCapacity.Contact.GapLimit
public import MaxwellCapacity.Paper.Theorem2
public import MaxwellCapacity.Relays.OneRelay
public import MaxwellCapacity.Relays.RegionBlocks
public import MaxwellCapacity.Relays.RelayChain

/-! Theorem 4 in the form of the statements. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

section Legs

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem legs_antitone (X : E →L[ℂ] F) (Y : F →L[ℂ] G) : Antitone fun j => snum Y j * snum X j := fun _ n hmn =>
  mul_le_mul (snum_antitone Y hmn) (snum_antitone X hmn) (snum_nonneg X n) (snum_nonneg Y _)

private theorem legs_slope {X : E →L[ℂ] F} {Y : F →L[ℂ] G} {h₁ h₂ : ℝ} (hX : HasSlope X 2 h₁) (hY : HasSlope Y 2 h₂) :
    Tendsto (fun n : ℕ => -Real.log (snum Y n * snum X n) / √((n : ℝ) + 1)) atTop (𝓝 ((h₁ + h₂) / √2)) := by
  have h1 := hX.2.1.add hY.2.1
  rw [Nat.cast_ofNat, ← add_div] at h1
  refine h1.congr fun n => ?_
  rw [Real.log_mul (hY.1 n).ne' (hX.1 n).ne', ← add_div]
  congr 1
  ring

private theorem prod_legs_le (X : E →L[ℂ] F) (Y : F →L[ℂ] G) (T : F →L[ℂ] F) (τ : ℝ) (hT : ‖T‖ ≤ τ) (n : ℕ) :
    ∏ j ∈ Finset.range n, snum (Y ∘L T ∘L X) j ≤ ∏ j ∈ Finset.range n, ((|τ| + 1) * (snum Y j * snum X j)) := by
  have h1 : ∀ j, snum (T ∘L X) j ≤ (|τ| + 1) * snum X j := by
    intro j
    have h2 := snum_comp_le_mul T X 0 j
    rw [zero_add, snum_zero_eq_norm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (snum_nonneg X j))
    linarith [le_abs_self τ]
  refine (prod_snum_comp_le Y (T ∘L X) n).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (snum_nonneg Y j) (snum_nonneg _ j)) fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (h1 j) (snum_nonneg Y j)).trans (le_of_eq ?_)
  ring

/-- All relay responses of bounded norm at once. -/
private theorem limsup_relayed_le {X : E →L[ℂ] F} {Y : F →L[ℂ] G} {h₁ h₂ : ℝ} (hX : HasSlope X 2 h₁) (hY : HasSlope Y 2 h₂)
    (hh : 0 < h₁ + h₂) (τ : ℝ) :
    limsup (fun P : ℝ => (⨆ (T : F →L[ℂ] F) (_ : ‖T‖ ≤ τ), capacity (Y ∘L T ∘L X) P) / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (1 / (6 * (h₁ + h₂) ^ 2)) := by
  have h1 := limsup_iSup_capacity_le (fun T : {T : F →L[ℂ] F // ‖T‖ ≤ τ} => Y ∘L T.1 ∘L X) (fun j => snum Y j * snum X j) (|τ| + 1)
    (h₁ + h₂) hh (by positivity) (legs_antitone X Y) (fun n => mul_pos (hY.1 n) (hX.1 n)) (fun T n => prod_legs_le X Y T.1 τ T.2 n)
    (legs_slope hX hY)
  simpa only [iSup_subtype'] using h1

/-- One relay response and the direct field. -/
private theorem limsup_total_le {D : E →L[ℂ] G} {X : E →L[ℂ] F} {Y : F →L[ℂ] G} {h₀ h₁ h₂ : ℝ} (hD : HasSlope D 2 h₀) (hX : HasSlope X 2 h₁)
    (hY : HasSlope Y 2 h₂) (hh₀ : 0 < h₀) (hh : 0 < h₁ + h₂) (T : F →L[ℂ] F) :
    limsup (fun P : ℝ => capacity (D + Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (1 / (6 * h₀ ^ 2) + 1 / (6 * (h₁ + h₂) ^ 2)) := by
  have hD1 := hD.2.1
  rw [Nat.cast_ofNat] at hD1
  have h1 := limsup_capacity_sum_le ![D, Y ∘L T ∘L X] ![snum D, fun j => snum Y j * snum X j] ![1, |‖T‖| + 1] ![h₀, h₁ + h₂]
    (Fin.forall_fin_two.2 ⟨hh₀, hh⟩) (Fin.forall_fin_two.2 ⟨one_pos, by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity⟩)
    (Fin.forall_fin_two.2 ⟨snum_antitone D, legs_antitone X Y⟩)
    (Fin.forall_fin_two.2 ⟨hD.1, fun n => mul_pos (hY.1 n) (hX.1 n)⟩)
    (Fin.forall_fin_two.2 ⟨fun n => by simp, fun n => prod_legs_le X Y T ‖T‖ le_rfl n⟩)
    (Fin.forall_fin_two.2 ⟨hD1, legs_slope hX hY⟩)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h1

end Legs

/-- **Theorem 4, parts (1) and (2).** Three disjoint closed balls of positive radii, `k > 0`: `A` sends, `B` receives, `C`
is the relay. All limits are for `P → ∞`. For the scattered part alone the upper limit of `C(P)/(ln P)³` is at most `c₁`,
even if the response with `‖T‖ ≤ τ` may depend on `P`. For the total field it is at most `c₀ + c₁`, for every bounded
response `T`. One fixed strictly passive reciprocal material, with a response as weak as prescribed, gives the limit `c₁`
for the scattered part and a lower limit of at least `max c₀ c₁` for the total field. -/
theorem theorem4 (k : ℝ) (hk : 0 < k) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (cA cB cC : Space3)
    (hAB : a + b < dist cA cB) (hAC : a + c < dist cA cC) (hCB : c + b < dist cC cB) :
    let D := maxwellOp k (ballVol cA a) (ballVol cB b)
    let X := maxwellOp k (ballVol cA a) (ballVol cC c)
    let Y := maxwellOp k (ballVol cC c) (ballVol cB b)
    let S := selfOp k (Metric.closedBall cC c)
    let c₀ := 1 / (6 * inversiveDist a b (dist cA cB) ^ 2)
    let c₁ := 1 / (6 * (inversiveDist a c (dist cA cC) + inversiveDist c b (dist cC cB)) ^ 2)
    (∀ τ : ℝ, limsup (fun P : ℝ => (⨆ (T) (_ : ‖T‖ ≤ τ), capacity (Y ∘L T ∘L X) P) / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal c₁) ∧
    (∀ T, limsup (fun P : ℝ => capacity (D + Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (c₀ + c₁)) ∧
    ∀ τ > 0, ∃ χ T, ‖T‖ ≤ τ ∧ IsReciprocal χ ∧ (∃ η > 0, IsDissipative η χ) ∧ IsResponse χ S T ∧
      Tendsto (fun P : ℝ => capacity (Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop (𝓝 (ENNReal.ofReal c₁)) ∧
      ENNReal.ofReal (max c₀ c₁) ≤
        liminf (fun P : ℝ => capacity (D + Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
  intro D X Y S c₀ c₁
  have hD : HasSlope D 2 _ := hasSlope_ball_maxwell k a b hk ha hb cA cB hAB
  have hX : HasSlope X 2 _ := hasSlope_ball_maxwell k a c hk ha hc cA cC hAC
  have hY : HasSlope Y 2 _ := hasSlope_ball_maxwell k c b hk hc hb cC cB hCB
  have hh₀ := inversiveDist_pos a b _ ha hb hAB
  have hh : 0 < inversiveDist a c (dist cA cC) + inversiveDist c b (dist cC cB) :=
    add_pos (inversiveDist_pos a c _ ha hc hAC) (inversiveDist_pos c b _ hc hb hCB)
  refine ⟨fun τ => limsup_relayed_le hX hY hh τ, fun T => limsup_total_le hD hX hY hh₀ hh T, fun τ hτ => ?_⟩
  obtain ⟨_, _, hSr, hSd⟩ := selfOp_properties k hk (Metric.closedBall cC c) Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
  obtain ⟨κ, hκ, _, hrec⟩ := exists_fieldConj (ballVol cC c)
  obtain ⟨T, χ, hT, _, _, hχr, hdiss, hresp, hext, hpres⟩ := exists_one_relay (exists_orthonormal_of_snum_pos X hX.1) κ hκ S
    ((hrec S).2 hSr) (fun x => le_trans (by rw [zero_mul]) (hSd x)) τ hτ
    (E := fun _ : Fin 2 => Lp Vec3 2 (ballVol cA a)) (F := fun _ : Fin 2 => Lp Vec3 2 (ballVol cB b))
    (E' := fun _ : Fin 1 => Lp Vec3 2 (ballVol cA a)) (F' := fun _ : Fin 1 => Lp Vec3 2 (ballVol cB b))
    ![0, D] (fun _ => X) (fun _ => Y) (fun _ => inversiveDist a c (dist cA cC)) (fun _ => inversiveDist c b (dist cC cB))
    (fun _ => hX.hasLogVolume) (fun _ => hY.hasLogVolume) (fun _ => D) (fun _ => X) (fun _ => Y) (fun _ => inversiveDist a b (dist cA cB))
    (fun _ => hD.hasLogVolume)
  have h1 := hext 0
  have h2 := hext 1
  have h3 := hpres 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at h1 h2
  refine ⟨χ, T, hT, (hrec χ).1 hχr, hdiss, hresp, ?_, ?_⟩
  · refine tendsto_of_le_liminf_of_limsup_le (h1.le_liminf_capacity hh) ?_
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun P => ?_)) (limsup_relayed_le hX hY hh τ)
    exact ENNReal.div_le_div_right (le_iSup₂ (f := fun (T : Lp Vec3 2 (ballVol cC c) →L[ℂ] Lp Vec3 2 (ballVol cC c)) (_ : ‖T‖ ≤ τ) =>
      capacity (Y ∘L T ∘L X) P) T hT) _
  · rw [ENNReal.ofReal_max]
    exact max_le (h3.le_liminf_capacity hh₀) (h2.le_liminf_capacity hh)

/-! ## Three balls in a row -/

private theorem dist_axisPoint (s t : ℝ) : dist (axisPoint s) (axisPoint t) = |s - t| := by
  rw [dist_eq_norm, axisPoint, axisPoint, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

private theorem tendsto_far : Tendsto (fun g => inversiveDist 1 1 (4 + 2 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7)) := by
  have h1 : Tendsto (fun g : ℝ => ((4 + 2 * g) ^ 2 - 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1)) (𝓝[>] 0) (𝓝 7) := by
    have h2 : Continuous fun g : ℝ => ((4 + 2 * g) ^ 2 - 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h4 : ((4 + 2 * (0 : ℝ)) ^ 2 - 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = 7 := by norm_num
    rwa [h4] at h3
  exact ((Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds (by norm_num : (1 : ℝ) < 7))).tendsto).comp h1

private theorem tendsto_near : Tendsto (fun g => g / inversiveDist 1 1 (2 + g) ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have h1 := tendsto_gap_div_sq 1 1 one_pos one_pos
  have h2 : (1 : ℝ) * 1 / (2 * (1 + 1)) = 1 / 4 := by norm_num
  rw [h2] at h1
  refine h1.congr fun g => ?_
  norm_num

private theorem near_pos (g : ℝ) (hg : 0 < g) : 0 < inversiveDist 1 1 (2 + g) :=
  inversiveDist_pos 1 1 _ one_pos one_pos (by linarith)

private theorem far_pos (g : ℝ) (hg : 0 < g) : 0 < inversiveDist 1 1 (4 + 2 * g) :=
  inversiveDist_pos 1 1 _ one_pos one_pos (by linarith)

private theorem tendsto_ratio_near : Tendsto (fun g => inversiveDist 1 1 (2 + g) / (2 * √g)) (𝓝[>] 0) (𝓝 1) := by
  have h1 := ((tendsto_near.const_mul 4).inv₀ (by norm_num)).sqrt
  have h2 : √((4 * (1 / 4) : ℝ)⁻¹) = 1 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  have hn := near_pos g hg0
  have h3 : (4 * (g / inversiveDist 1 1 (2 + g) ^ 2))⁻¹ = (inversiveDist 1 1 (2 + g) / (2 * √g)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hg0.le]
    field_simp
    norm_num
  rw [h3, Real.sqrt_sq (by positivity)]

private theorem tendsto_gain : Tendsto (fun g => (1 / (6 * (2 * inversiveDist 1 1 (2 + g)) ^ 2)) / (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) *
    (16 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7 ^ 2)) := by
  have h1 := ((tendsto_far.pow 2).mul (tendsto_near.const_mul 4))
  have h2 : Real.arcosh 7 ^ 2 * (4 * (1 / 4)) = Real.arcosh 7 ^ 2 := by ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  have hn := near_pos g hg0
  have hf := far_pos g hg0
  field_simp
  ring

/-- For small gaps the relayed coefficient is more than `N` times the direct one. -/
private theorem exists_gap (N : ℝ) : ∃ G : ℝ, 0 < G ∧ ∀ g, 0 < g → g < G →
    N * (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) < 1 / (6 * (inversiveDist 1 1 (2 + g) + inversiveDist 1 1 (2 + g)) ^ 2) := by
  have h7 : 0 < Real.arcosh 7 ^ 2 := pow_pos (Real.arcosh_pos (by norm_num)) 2
  have h1 : Tendsto (fun g : ℝ => N * (16 * g)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun g : ℝ => N * (16 * g) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h3
  have h2 := h1.eventually_lt tendsto_gain h7
  obtain ⟨G, hG, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨G, hG, fun g hg hlt => ?_⟩
  have h3 : N * (16 * g) < (1 / (6 * (2 * inversiveDist 1 1 (2 + g)) ^ 2)) / (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) * (16 * g) :=
    hsub ⟨hg, hlt⟩
  have hf := far_pos g hg
  have h4 := lt_of_mul_lt_mul_right h3 (by positivity)
  rw [lt_div_iff₀ (by positivity)] at h4
  rw [← two_mul (inversiveDist 1 1 (2 + g))]
  exact h4

/-- **Theorem 4, part (3).** Three unit balls in a row, both gaps `g > 0`, and `k > 0`: as `g` tends to `0`, the direct
distance tends to `arcosh 7` and the relay distances behave like `2 √g`. With one strictly passive reciprocal relay material
for each gap the capacity is at least `N` times the direct one for all large `P`, for any factor `N`, as soon as the gap is
smaller than `G N`. -/
theorem theorem4_collinear (k : ℝ) (hk : 0 < k) :
    Tendsto (fun g => inversiveDist 1 1 (4 + 2 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7)) ∧
    Tendsto (fun g => inversiveDist 1 1 (2 + g) / (2 * √g)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun g => (1 / (6 * (2 * inversiveDist 1 1 (2 + g)) ^ 2)) / (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) *
      (16 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7 ^ 2)) ∧
    ∃ G : ℝ → ℝ, (∀ N, 0 < G N) ∧ ∀ g : ℝ, 0 < g →
      let A := ballVol (axisPoint 0) 1
      let C := ballVol (axisPoint (2 + g)) 1
      let B := ballVol (axisPoint (4 + 2 * g)) 1
      ∃ (χ T : Lp Vec3 2 C →L[ℂ] Lp Vec3 2 C), IsReciprocal χ ∧ (∃ η > 0, IsDissipative η χ) ∧
        IsResponse χ (selfOp k (Metric.closedBall (axisPoint (2 + g)) 1)) T ∧
        ∀ N : ℝ, g < G N → ∀ᶠ P : ℝ in atTop, ENNReal.ofReal N * capacity (maxwellOp k A B) P ≤
          capacity (maxwellOp k A B + maxwellOp k C B ∘L T ∘L maxwellOp k A C) P := by
  refine ⟨tendsto_far, tendsto_ratio_near, tendsto_gain, ?_⟩
  choose G hG hGlt using exists_gap
  refine ⟨G, hG, fun g hg => ?_⟩
  intro A C B
  have hAB : dist (axisPoint 0) (axisPoint (4 + 2 * g)) = 4 + 2 * g := by
    rw [dist_axisPoint, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have hAC : dist (axisPoint 0) (axisPoint (2 + g)) = 2 + g := by
    rw [dist_axisPoint, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have hCB : dist (axisPoint (2 + g)) (axisPoint (4 + 2 * g)) = 2 + g := by
    rw [dist_axisPoint, abs_sub_comm, abs_of_pos (by linarith)]
    ring
  obtain ⟨_, _, h3⟩ := theorem4 k hk 1 1 1 one_pos one_pos one_pos (axisPoint 0) (axisPoint (4 + 2 * g)) (axisPoint (2 + g))
    (by rw [hAB]; linarith) (by rw [hAC]; linarith) (by rw [hCB]; linarith)
  obtain ⟨χ, T, _, hrec, hdiss, hresp, _, hlow⟩ := h3 1 one_pos
  rw [hAB, hAC, hCB] at hlow
  refine ⟨χ, T, hrec, hdiss, hresp, fun N hN => ?_⟩
  rcases le_or_gt N 0 with hN0 | hN0
  · refine Eventually.of_forall fun P => ?_
    rw [ENNReal.ofReal_of_nonpos hN0, zero_mul]
    exact bot_le
  have hD := (hasSlope_ball_maxwell k 1 1 hk one_pos one_pos (axisPoint 0) (axisPoint (4 + 2 * g)) (by rw [hAB]; linarith)).2.2.2
  rw [hAB] at hD
  have hD2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal N) hD (Or.inr ENNReal.ofReal_ne_top)
  rw [← ENNReal.ofReal_mul hN0.le] at hD2
  have hfar := far_pos g hg
  have hval : N * (((2 : ℕ) : ℝ) / (12 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) = N * (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) := by
    push_cast
    field_simp
    norm_num
  rw [hval] at hD2
  have hnear := near_pos g hg
  have hlt : ENNReal.ofReal (N * (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2))) <
      ENNReal.ofReal (1 / (6 * (inversiveDist 1 1 (2 + g) + inversiveDist 1 1 (2 + g)) ^ 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hGlt N g hg hN)
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  have hlow' := hm2.trans_le ((ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans hlow)
  filter_upwards [hD2.eventually_lt_const hm1, eventually_lt_of_lt_liminf hlow', eventually_gt_atTop 1] with P h1 h2 hP
  have hL : 0 < Real.log P ^ 3 := pow_pos (Real.log_pos hP) 3
  have hL0 : ENNReal.ofReal (Real.log P ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have h4 := mul_le_mul_left (h1.trans h2).le (ENNReal.ofReal (Real.log P ^ 3))
  rw [mul_assoc, ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top, ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top] at h4
  exact h4

end MaxwellCapacity
