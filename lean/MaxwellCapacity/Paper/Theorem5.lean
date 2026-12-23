/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Paper.Theorem2
public import MaxwellCapacity.Relays.RegionBlocks
public import MaxwellCapacity.Relays.RelayChain

/-! Theorem 5 in the form of the statements. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- **Theorem 5, part (1).** Let `k > 0`. Every nonempty subsystem of relays with bounded strictly passive materials (one
`η > 0` for all) in disjoint closed balls is well posed, with an explicit bound and no smallness, and the inverse is the
response of the subsystem with all mutual reflections. -/
theorem theorem5_wellposed (k : ℝ) (hk : 0 < k) {M : ℕ} (N : RelaySystem M) (M₀ η : ℝ) (hη : 0 < η)
    (hM : ∀ i, ‖N.χ i‖ ≤ M₀) (hdiss : ∀ i, IsDissipative η (N.χ i)) (s : Finset (Fin M)) (hs : s.Nonempty) :
    IsUnit (N.material s) ∧ IsUnit (N.scattering k s) ∧ ‖Ring.inverse (N.scattering k s)‖ ≤ M₀ ^ 2 / η ∧
      IsResponse (N.material s) (selfOp k (N.region s)) (Ring.inverse (N.scattering k s)) := by
  obtain ⟨_, _, _, hS⟩ := selfOp_properties k hk (N.region s) (N.measurableSet_region s) (N.isBounded_region s)
  obtain ⟨h1, h2, _⟩ := N.material_properties s M₀ η hη hM hdiss
  exact isUnit_scattering (N.material s) (selfOp k (N.region s)) M₀ η hη h2 (h1 hs) fun x => le_trans (by rw [zero_mul]) (hS x)

/-! ## Lengths of paths -/

private theorem go_pos {M : ℕ} (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (h0 : ∀ i j, i ≠ j → 0 < h i j) (hB0 : ∀ i, 0 < hB i)
    (l : List (Fin M)) : ∀ a, (a :: l).Nodup → 0 < relayLength.go h hB a l := by
  induction l with
  | nil =>
      intro a _
      exact hB0 a
  | cons b l ih =>
      intro a ha
      have h1 := List.nodup_cons.1 ha
      have h2 : a ≠ b := fun h => h1.1 (by simp [h])
      exact add_pos (h0 a b h2) (ih b h1.2)

private theorem relayLength_pos {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (hA0 : ∀ i, 0 < hA i)
    (h0 : ∀ i j, i ≠ j → 0 < h i j) (hB0 : ∀ i, 0 < hB i) (l : List (Fin M)) (hl : l.Nodup) (hne : l ≠ []) :
    0 < relayLength hA h hB l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => exact add_pos (hA0 a) (go_pos h hB h0 hB0 l a hl)

private theorem pathLength_nil {M : ℕ} (N : RelaySystem M) (a b : ℝ) (cA cB : Space3) :
    N.pathLength (cA, a) (cB, b) [] = inversiveDist a b (dist cA cB) := by
  simp [RelaySystem.pathLength, RelaySystem.chainLength]

/-- The geometric data of a system together with the two bodies: all legs with their slopes, all lengths positive. -/
private theorem legs {M : ℕ} (k : ℝ) (hk : 0 < k) (N : RelaySystem M) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (cA cB : Space3) (hAB : a + b < dist cA cB) (hA : ∀ i, a + N.radius i < dist cA (N.center i))
    (hB : ∀ i, N.radius i + b < dist (N.center i) cB) : ∃ (lA : Fin M → ℝ) (l : Fin M → Fin M → ℝ) (lB : Fin M → ℝ),
    (∀ i, 0 < lA i) ∧ (∀ i j, i ≠ j → 0 < l i j) ∧ (∀ i, 0 < lB i) ∧
    (∀ i, HasSlope (N.blockProj Finset.univ i ∘L maxwellOp k (ballVol cA a) (volume.restrict (N.region Finset.univ))) 2 (lA i)) ∧
    (∀ i, HasSlope (maxwellOp k (volume.restrict (N.region Finset.univ)) (ballVol cB b) ∘L N.blockProj Finset.univ i) 2 (lB i)) ∧
    (∀ i j, i ≠ j → HasSlope (N.blockProj Finset.univ j ∘L selfOp k (N.region Finset.univ) ∘L N.blockProj Finset.univ i) 2 (l i j)) ∧
    (∀ p : List (Fin M), p ≠ [] → N.pathLength (cA, a) (cB, b) p = relayLength lA l lB p) ∧
    ∀ p : List (Fin M), p.Nodup → 0 < N.pathLength (cA, a) (cB, b) p := by
  have hB' : ∀ i, b + N.radius i < dist cB (N.center i) := fun i => by
    rw [dist_comm, add_comm]
    exact hB i
  obtain ⟨h1, _, h3⟩ := N.leg_slopes k hk a ha cA hA
  obtain ⟨_, h2, _⟩ := N.leg_slopes k hk b hb cB hB'
  have p1 : ∀ i, 0 < inversiveDist a (N.radius i) (dist cA (N.center i)) := fun i => inversiveDist_pos _ _ _ ha (N.radius_pos i) (hA i)
  have p2 : ∀ i j, i ≠ j → 0 < inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j)) := fun i j hij =>
    inversiveDist_pos _ _ _ (N.radius_pos i) (N.radius_pos j) (N.disjoint i j hij)
  have p3 : ∀ i, 0 < inversiveDist (N.radius i) b (dist (N.center i) cB) := fun i => inversiveDist_pos _ _ _ (N.radius_pos i) hb (hB i)
  refine ⟨_, fun i j => inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j)), _, p1, p2, p3, h1, h2, h3,
    fun p hp => N.pathLength_eq a b cA cB p hp, fun p hp => ?_⟩
  by_cases hne : p = []
  · rw [hne, pathLength_nil]
    exact inversiveDist_pos _ _ _ ha hb hAB
  · rw [N.pathLength_eq a b cA cB p hne]
    exact relayLength_pos _ _ _ p1 p2 p3 p hp hne

/-- **Theorem 5, part (2), upper bound.** Let `k > 0`, and let the closed balls of the sender, of the receiver and of the
`M ≥ 1` relays have positive radii and be pairwise disjoint. For all bounded strictly passive materials (one `η > 0` for
all) the upper limit of `C(P)/(ln P)³` is at most the sum of `1 / (6 H(π)²)` over the simple paths `π`, and at most the sum
over the paths with at least one relay if the direct field is subtracted. -/
theorem theorem5_upper (k : ℝ) (hk : 0 < k) {M : ℕ} (hM : 1 ≤ M) (N : RelaySystem M) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (cA cB : Space3) (hAB : a + b < dist cA cB) (hA : ∀ i, a + N.radius i < dist cA (N.center i))
    (hB : ∀ i, N.radius i + b < dist (N.center i) cB) (η : ℝ) (hη : 0 < η) (hdiss : ∀ i, IsDissipative η (N.χ i)) :
    let F := N.total k (ballVol cA a) (ballVol cB b)
    let G := maxwellOp k (ballVol cA a) (ballVol cB b)
    limsup (fun P : ℝ => capacity F P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (∑ l : {l : List (Fin M) // l.Nodup}, 1 / (6 * N.pathLength (cA, a) (cB, b) l.1 ^ 2)) ∧
    limsup (fun P : ℝ => capacity (F - G) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (∑ l : {l : List (Fin M) // l.Nodup}, if l.1 = [] then 0 else
        1 / (6 * N.pathLength (cA, a) (cB, b) l.1 ^ 2)) := by
  classical
  intro F G
  obtain ⟨lA, l, lB, _, _, _, hsA, hsB, hsS, hlen, hpos⟩ := legs k hk N a b ha hb cA cB hAB hA hB
  obtain ⟨X, hX⟩ : ∃ X, X = maxwellOp k (ballVol cA a) (volume.restrict (N.region Finset.univ)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = maxwellOp k (volume.restrict (N.region Finset.univ)) (ballVol cB b) := ⟨_, rfl⟩
  rw [← hX] at hsA
  rw [← hY] at hsB
  have hM₀ : ∀ i, ‖N.χ i‖ ≤ ∑ j, ‖N.χ j‖ := fun i => Finset.single_le_sum (f := fun j => ‖N.χ j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨_, hd, hcomm⟩ := N.material_properties Finset.univ _ η hη hM₀ hdiss
  obtain ⟨_, _, _, hSd⟩ := selfOp_properties k hk (N.region Finset.univ) (N.measurableSet_region _) (N.isBounded_region _)
  have hS : ∀ x, 0 ≤ (⟪x, selfOp k (N.region Finset.univ) x⟫_ℂ).im := fun x => le_trans (by rw [zero_mul]) (hSd x)
  obtain ⟨T, hT0, hT1, hT2⟩ := exists_path_expansion (N.blockProj Finset.univ) N.isBlocks_blockProj (N.material Finset.univ)
    (selfOp k (N.region Finset.univ)) (fun i => hcomm i (Finset.mem_univ i)) η hη hd hS
  -- the two sums
  have hrel : F - G = ∑ p : {p : List (Fin M) // p.Nodup}, Y ∘L T p.1 ∘L X := by
    have h1 : F = G + Y ∘L Ring.inverse (Ring.inverse (N.material Finset.univ) - selfOp k (N.region Finset.univ)) ∘L X := by
      rw [hX, hY]
      rfl
    rw [h1, add_sub_cancel_left, hT2]
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, map_sum]
  have hbound : ∀ p : {p : List (Fin M) // p.Nodup}, p.1 ≠ [] → ∃ (u : ℕ → ℝ) (c : ℝ), 0 < c ∧ Antitone u ∧ (∀ n, 0 < u n) ∧
      (∀ n, ∏ j ∈ Finset.range n, snum (Y ∘L T p.1 ∘L X) j ≤ ∏ j ∈ Finset.range n, (c * u j)) ∧
      Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (N.pathLength (cA, a) (cB, b) p.1 / √2)) := by
    intro p hp
    rw [hlen p.1 hp]
    exact IsChainOp.prod_snum_le (N.blockProj Finset.univ) N.isBlocks_blockProj (selfOp k (N.region Finset.univ)) X Y lA l lB hsA hsS hsB
      p.1 p.2 hp (T p.1) (hT1 p.1 p.2 hp)
  have hG : HasSlope G 2 (inversiveDist a b (dist cA cB)) := hasSlope_ball_maxwell k a b hk ha hb cA cB hAB
  constructor
  · let K : {p : List (Fin M) // p.Nodup} → Lp Vec3 2 (ballVol cA a) →L[ℂ] Lp Vec3 2 (ballVol cB b) := fun p =>
      if p.1 = [] then G else Y ∘L T p.1 ∘L X
    have hall : ∀ p : {p : List (Fin M) // p.Nodup}, ∃ (u : ℕ → ℝ) (c : ℝ), 0 < c ∧ Antitone u ∧ (∀ n, 0 < u n) ∧
        (∀ n, ∏ j ∈ Finset.range n, snum (K p) j ≤ ∏ j ∈ Finset.range n, (c * u j)) ∧
        Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (N.pathLength (cA, a) (cB, b) p.1 / √2)) := by
      intro p
      by_cases hp : p.1 = []
      · have h1 : K p = G := if_pos hp
        have h2 := hG.2.1
        rw [Nat.cast_ofNat] at h2
        rw [h1, hp, pathLength_nil]
        exact ⟨snum G, 1, one_pos, snum_antitone G, hG.1, fun n => by simp, h2⟩
      · have h1 : K p = Y ∘L T p.1 ∘L X := if_neg hp
        rw [h1]
        exact hbound p hp
    choose u c hc hu hu0 hprod hslope using hall
    have hF : F = ∑ p, K p := by
      have h1 : ∀ p : {p : List (Fin M) // p.Nodup}, K p = (if p = ⟨[], List.nodup_nil⟩ then G else 0) + Y ∘L T p.1 ∘L X := by
        intro p
        by_cases hp : p.1 = []
        · have h2 : p = ⟨[], List.nodup_nil⟩ := Subtype.ext hp
          have h3 : K p = G := if_pos hp
          rw [h3, hp, hT0, h2]
          simp
        · have h2 : p ≠ ⟨[], List.nodup_nil⟩ := fun h => hp (congrArg Subtype.val h)
          have h3 : K p = Y ∘L T p.1 ∘L X := if_neg hp
          rw [h3]
          simp [h2]
      rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← hrel, Finset.sum_ite_eq' Finset.univ]
      simp
    rw [hF]
    exact limsup_capacity_sum_le K u c (fun p => N.pathLength (cA, a) (cB, b) p.1) (fun p => hpos p.1 p.2) hc hu hu0 hprod hslope
  · let I := {p : {p : List (Fin M) // p.Nodup} // ¬ p.1 = []}
    choose u c hc hu hu0 hprod hslope using fun p : I => hbound p.1 p.2
    have hF : F - G = ∑ p : I, Y ∘L T p.1.1 ∘L X := by
      rw [hrel, ← Fintype.sum_subtype_add_sum_subtype (fun p : {p : List (Fin M) // p.Nodup} => p.1 = [])]
      have h1 : ∑ p : {p : {p : List (Fin M) // p.Nodup} // p.1 = []}, Y ∘L T p.1.1 ∘L X = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [p.2, hT0]
        simp
      rw [h1, zero_add]
    have hsum : ∑ p : {p : List (Fin M) // p.Nodup}, (if p.1 = [] then 0 else 1 / (6 * N.pathLength (cA, a) (cB, b) p.1 ^ 2)) =
        ∑ p : I, 1 / (6 * N.pathLength (cA, a) (cB, b) p.1.1 ^ 2) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun p : {p : List (Fin M) // p.Nodup} => p.1 = [])]
      have h1 : ∑ p : {p : {p : List (Fin M) // p.Nodup} // p.1 = []},
          (if p.1.1 = [] then 0 else 1 / (6 * N.pathLength (cA, a) (cB, b) p.1.1 ^ 2)) = 0 :=
        Finset.sum_eq_zero fun p _ => if_pos p.2
      rw [h1, zero_add]
      exact Finset.sum_congr rfl fun p _ => if_neg p.2
    rw [hF, hsum]
    exact limsup_capacity_sum_le (fun p : I => Y ∘L T p.1.1 ∘L X) u c (fun p => N.pathLength (cA, a) (cB, b) p.1.1)
      (fun p => hpos p.1.1 p.1.2) hc hu hu0 hprod hslope

/-! ## The lower bound -/

private theorem bilin_comm {μ : Measure Space3} (f g : Lp Vec3 2 μ) : bilin f g = bilin g f := by
  unfold bilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem bilin_transfer (A C : Set Space3) (hA : MeasurableSet A) (hC : MeasurableSet C) (hAC : A ⊆ C)
    (u : Lp Vec3 2 (volume.restrict C)) (g : Lp Vec3 2 (volume.restrict A)) : bilin (transfer C A u) g = bilin u (transfer A C g) := by
  have h1 : bilin (transfer C A u) g = ∫ x in A, ∑ i, u x i * g x i := by
    unfold bilin
    refine integral_congr_ae ?_
    filter_upwards [transfer_coe C A hC u, ae_restrict_mem hA] with x h1 hx
    rw [h1, Set.indicator_of_mem (hAC hx)]
  have h2 : bilin u (transfer A C g) = ∫ x in C, A.indicator (fun x => ∑ i, u x i * g x i) x := by
    unfold bilin
    refine integral_congr_ae ?_
    filter_upwards [transfer_coe A C hA g] with x h1
    rw [h1]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  rw [h1, h2, setIntegral_indicator hA, Set.inter_eq_right.2 hAC]

/-- A response on a larger set, cut down to a part: bound, reciprocity and dissipation stay. -/
private theorem cut_down (A C : Set Space3) (hA : MeasurableSet A) (hC : MeasurableSet C) (hAC : A ⊆ C)
    (χ' : Lp Vec3 2 (volume.restrict C) →L[ℂ] Lp Vec3 2 (volume.restrict C)) :
    ‖transfer C A ∘L χ' ∘L transfer A C‖ ≤ ‖χ'‖ ∧ (IsReciprocal χ' → IsReciprocal (transfer C A ∘L χ' ∘L transfer A C)) ∧
      ∀ η : ℝ, (∀ x, η * ‖transfer A C (transfer C A x)‖ ^ 2 ≤ (⟪x, χ' x⟫_ℂ).im) →
        IsDissipative η (transfer C A ∘L χ' ∘L transfer A C) := by
  refine ⟨?_, fun h f g => ?_, fun η h f => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖transfer C A (χ' (transfer A C f))‖ ≤ ‖χ'‖ * ‖f‖
    refine (norm_transfer_le _ _ hA hC hAC _).trans ((χ'.le_opNorm _).trans ?_)
    rw [norm_transfer _ _ hA hC hAC]
  · change bilin (transfer C A (χ' (transfer A C f))) g = bilin f (transfer C A (χ' (transfer A C g)))
    rw [bilin_transfer _ _ hA hC hAC, h, bilin_comm f, bilin_transfer _ _ hA hC hAC, bilin_comm]
  · have h1 := h (transfer A C f)
    rw [transfer_transfer A C hA hC hAC, norm_transfer A C hA hC hAC, inner_transfer] at h1
    exact h1

/-- The total field of a system with new materials on the same balls. -/
private theorem total_with (k : ℝ) {M : ℕ} (center : Fin M → Space3) (radius : Fin M → ℝ) (radius_pos : ∀ i, 0 < radius i)
    (disjoint : ∀ i j, i ≠ j → radius i + radius j < dist (center i) (center j))
    (χ : ∀ i, Lp Vec3 2 (ballVol (center i) (radius i)) →L[ℂ] Lp Vec3 2 (ballVol (center i) (radius i))) (A B : Measure Space3) :
    (RelaySystem.mk center radius radius_pos disjoint χ).total k A B = maxwellOp k A B +
      maxwellOp k (volume.restrict ((RelaySystem.mk center radius radius_pos disjoint χ).region Finset.univ)) B ∘L
        Ring.inverse (Ring.inverse ((RelaySystem.mk center radius radius_pos disjoint χ).material Finset.univ) -
          selfOp k ((RelaySystem.mk center radius radius_pos disjoint χ).region Finset.univ)) ∘L
        maxwellOp k A (volume.restrict ((RelaySystem.mk center radius radius_pos disjoint χ).region Finset.univ)) := rfl

/-- The family of responses on the union of the balls. -/
private theorem lower_core (k : ℝ) (hk : 0 < k) {M : ℕ} (N₀ : RelaySystem M) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (cA cB : Space3) (hAB : a + b < dist cA cB) (hA : ∀ i, a + N₀.radius i < dist cA (N₀.center i))
    (hB : ∀ i, N₀.radius i + b < dist (N₀.center i) cB) (τ : ℝ) (hτ : 0 < τ) :
    ∃ χ' : Fin M → Lp Vec3 2 (volume.restrict (N₀.region Finset.univ)) →L[ℂ] Lp Vec3 2 (volume.restrict (N₀.region Finset.univ)),
      (∀ i, N₀.blockProj Finset.univ i ∘L χ' i = χ' i ∧ χ' i ∘L N₀.blockProj Finset.univ i = χ' i ∧ ‖χ' i‖ ≤ τ ∧ IsReciprocal (χ' i)) ∧
      (∃ η > 0, ∀ i x, η * ‖N₀.blockProj Finset.univ i x‖ ^ 2 ≤ (⟪x, χ' i x⟫_ℂ).im) ∧
      ∀ F : Lp Vec3 2 (ballVol cA a) →L[ℂ] Lp Vec3 2 (ballVol cB b),
        F = maxwellOp k (ballVol cA a) (ballVol cB b) + maxwellOp k (volume.restrict (N₀.region Finset.univ)) (ballVol cB b) ∘L
          Ring.inverse (Ring.inverse (∑ i, χ' i) - selfOp k (N₀.region Finset.univ)) ∘L
          maxwellOp k (ballVol cA a) (volume.restrict (N₀.region Finset.univ)) →
        (∀ l : List (Fin M), l.Nodup → ENNReal.ofReal (1 / (6 * N₀.pathLength (cA, a) (cB, b) l ^ 2)) ≤
          liminf (fun P : ℝ => capacity F P / ENNReal.ofReal (Real.log P ^ 3)) atTop) ∧
        (∀ l : List (Fin M), l.Nodup → l ≠ [] → ENNReal.ofReal (1 / (6 * N₀.pathLength (cA, a) (cB, b) l ^ 2)) ≤
          liminf (fun P : ℝ => capacity (F - maxwellOp k (ballVol cA a) (ballVol cB b)) P / ENNReal.ofReal (Real.log P ^ 3)) atTop) := by
  classical
  obtain ⟨lA, l, lB, pA, pS, pB, hsA, hsB, hsS, hlen, hpos⟩ := legs k hk N₀ a b ha hb cA cB hAB hA hB
  obtain ⟨_, _, hSr, hSd⟩ := selfOp_properties k hk (N₀.region Finset.univ) (N₀.measurableSet_region Finset.univ) (N₀.isBounded_region _)
  obtain ⟨κ, hκ, hκc, hrec⟩ := exists_fieldConj (volume.restrict (N₀.region Finset.univ))
  have hκP : ∀ i x, κ (N₀.blockProj Finset.univ i x) = N₀.blockProj Finset.univ i (κ x) := by
    intro i f
    refine Lp.ext ?_
    filter_upwards [hκc (N₀.blockProj Finset.univ i f), N₀.blockProj_coe Finset.univ (Finset.mem_univ i) f,
      N₀.blockProj_coe Finset.univ (Finset.mem_univ i) (κ f), hκc f] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    by_cases hx : x ∈ N₀.ball i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      ext j
      simp
  have hG : HasSlope (maxwellOp k (ballVol cA a) (ballVol cB b)) 2 (inversiveDist a b (dist cA cB)) :=
    hasSlope_ball_maxwell k a b hk ha hb cA cB hAB
  obtain ⟨χ', hχ, hdiss, htot, hall⟩ := exists_relay_family (N₀.blockProj Finset.univ) N₀.isBlocks_blockProj κ hκ hκP
    (selfOp k (N₀.region Finset.univ)) ((hrec _).2 hSr) (fun x => le_trans (by rw [zero_mul]) (hSd x)) (maxwellOp k (ballVol cA a) (ballVol cB b))
    (maxwellOp k (ballVol cA a) (volume.restrict (N₀.region Finset.univ))) (maxwellOp k (volume.restrict (N₀.region Finset.univ)) (ballVol cB b))
    (inversiveDist a b (dist cA cB)) lA l lB (inversiveDist_pos _ _ _ ha hb hAB) pA pS pB hG.hasLogVolume (fun i => (hsA i).hasLogVolume)
    (fun i j hij => (hsS i j hij).hasLogVolume) (fun i => (hsB i).hasLogVolume) τ hτ
  refine ⟨χ', fun i => ⟨(hχ i).1, (hχ i).2.1, (hχ i).2.2.1, (hrec (χ' i)).1 (hχ i).2.2.2⟩, hdiss, fun F hF => ?_⟩
  have hlen0 : ∀ p : List (Fin M), p.Nodup → p ≠ [] → 0 < relayLength lA l lB p := fun p hp hne => by
    rw [← hlen p hne]
    exact hpos p hp
  refine ⟨fun p hp => ?_, fun p hp hne => ?_⟩
  · by_cases hne : p = []
    · have h1 := htot.le_liminf_capacity (inversiveDist_pos _ _ _ ha hb hAB)
      rw [← hF, ← pathLength_nil N₀ a b cA cB, ← hne] at h1
      exact h1
    · have h1 := (hall p hp hne).1.le_liminf_capacity (hlen0 p hp hne)
      rw [← hF, ← hlen p hne] at h1
      exact h1
  · have hFG := eq_sub_of_add_eq' hF.symm
    have h1 := (hall p hp hne).2.le_liminf_capacity (hlen0 p hp hne)
    rw [hFG, ← hlen p hne] at h1
    exact h1

private theorem comp_shape_cut {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) (R : E₂ →L[ℂ] E₁) (X : E₂ →L[ℂ] E₂) :
    T ∘L (R ∘L X ∘L T) ∘L R = (T ∘L R) ∘L X ∘L (T ∘L R) := rfl

/-- The material of a system whose responses are cut down from responses on the union of the balls. The two systems differ only in
their materials. -/
private theorem material_cut {M : ℕ} (center : Fin M → Space3) (radius : Fin M → ℝ) (radius_pos : ∀ i, 0 < radius i)
    (disjoint : ∀ i j, i ≠ j → radius i + radius j < dist (center i) (center j))
    (χ₀ χ₁ : ∀ i, Lp Vec3 2 (ballVol (center i) (radius i)) →L[ℂ] Lp Vec3 2 (ballVol (center i) (radius i)))
    (χ' : Fin M → Lp Vec3 2 (volume.restrict ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ)) →L[ℂ]
      Lp Vec3 2 (volume.restrict ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ)))
    (h0 : ∀ i, χ₁ i = transfer ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ)
      ((RelaySystem.mk center radius radius_pos disjoint χ₀).ball i) ∘L χ' i ∘L
        transfer ((RelaySystem.mk center radius radius_pos disjoint χ₀).ball i)
          ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ))
    (h1 : ∀ i, (RelaySystem.mk center radius radius_pos disjoint χ₀).blockProj Finset.univ i ∘L χ' i = χ' i)
    (h2 : ∀ i, χ' i ∘L (RelaySystem.mk center radius radius_pos disjoint χ₀).blockProj Finset.univ i = χ' i) :
    (RelaySystem.mk center radius radius_pos disjoint χ₁).material Finset.univ = ∑ i, χ' i := by
  have h3 : ∀ i, transfer ((RelaySystem.mk center radius radius_pos disjoint χ₀).ball i)
      ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ) ∘L χ₁ i ∘L
        transfer ((RelaySystem.mk center radius radius_pos disjoint χ₀).region Finset.univ)
          ((RelaySystem.mk center radius radius_pos disjoint χ₀).ball i) = χ' i := fun i => by
    have h4 : (RelaySystem.mk center radius radius_pos disjoint χ₀).blockProj Finset.univ i ∘L χ' i ∘L
        (RelaySystem.mk center radius radius_pos disjoint χ₀).blockProj Finset.univ i = χ' i := by
      rw [h2, h1]
    rw [h0 i]
    exact (comp_shape_cut _ _ _).trans h4
  exact Finset.sum_congr rfl fun i _ => h3 i

/-- **Theorem 5, part (2), lower bound.** Let `k > 0`, and let the closed balls of the sender, of the receiver and of the
`M ≥ 1` relays have positive radii and be pairwise disjoint. One fixed family of strictly passive reciprocal materials, as
weak as prescribed, brings the lower limit of `C(P)/(ln P)³` at least to the value `1 / (6 H(π)²)` of the best simple path
`π`, and at the same time without the direct field at least to that of the best path with at least one relay. -/
theorem theorem5_lower (k : ℝ) (hk : 0 < k) {M : ℕ} (hM : 1 ≤ M) (N₀ : RelaySystem M) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (cA cB : Space3) (hAB : a + b < dist cA cB) (hA : ∀ i, a + N₀.radius i < dist cA (N₀.center i))
    (hB : ∀ i, N₀.radius i + b < dist (N₀.center i) cB) (τ : ℝ) (hτ : 0 < τ) :
    ∃ χ : ∀ i, Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)) →L[ℂ] Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)),
      let N : RelaySystem M := { N₀ with χ := χ }
      let F := N.total k (ballVol cA a) (ballVol cB b)
      let G := maxwellOp k (ballVol cA a) (ballVol cB b)
      (∀ i, ‖χ i‖ ≤ τ ∧ IsReciprocal (χ i)) ∧ (∃ η > 0, ∀ i, IsDissipative η (χ i)) ∧
      (∀ l : List (Fin M), l.Nodup → ENNReal.ofReal (1 / (6 * N.pathLength (cA, a) (cB, b) l ^ 2)) ≤
        liminf (fun P : ℝ => capacity F P / ENNReal.ofReal (Real.log P ^ 3)) atTop) ∧
      (∀ l : List (Fin M), l.Nodup → l ≠ [] → ENNReal.ofReal (1 / (6 * N.pathLength (cA, a) (cB, b) l ^ 2)) ≤
        liminf (fun P : ℝ => capacity (F - G) P / ENNReal.ofReal (Real.log P ^ 3)) atTop) := by
  obtain ⟨χ', hχ, ⟨η, hη, hdiss⟩, hlow⟩ := lower_core k hk N₀ a b ha hb cA cB hAB hA hB τ hτ
  have hcut := fun i => cut_down (N₀.ball i) (N₀.region Finset.univ) (N₀.measurableSet_ball i) (N₀.measurableSet_region Finset.univ)
    (N₀.ball_subset (Finset.mem_univ i)) (χ' i)
  obtain ⟨χ₁, hχ₁⟩ : ∃ χ₁ : ∀ i, Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)) →L[ℂ] Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)),
      ∀ i, χ₁ i = transfer (N₀.region Finset.univ) (N₀.ball i) ∘L χ' i ∘L transfer (N₀.ball i) (N₀.region Finset.univ) := ⟨_, fun _ => rfl⟩
  have hbound : ∀ i, ‖χ₁ i‖ ≤ τ ∧ IsReciprocal (χ₁ i) := fun i => by
    rw [hχ₁ i]
    exact ⟨(hcut i).1.trans (hχ i).2.2.1, (hcut i).2.1 (hχ i).2.2.2⟩
  have hdis : ∀ i, IsDissipative η (χ₁ i) := fun i => by
    rw [hχ₁ i]
    exact (hcut i).2.2 η (hdiss i)
  clear hcut hdiss
  obtain ⟨center, radius, radius_pos, disjoint, χ₀⟩ := N₀
  have hmat := material_cut center radius radius_pos disjoint χ₀ χ₁ χ' hχ₁ (fun i => (hχ i).1) fun i => (hχ i).2.1
  have htot := total_with k center radius radius_pos disjoint χ₁ (ballVol cA a) (ballVol cB b)
  rw [hmat] at htot
  have hfin := hlow _ htot
  exact ⟨χ₁, hbound, ⟨η, hη, hdis⟩, hfin.1, hfin.2⟩

end MaxwellCapacity
