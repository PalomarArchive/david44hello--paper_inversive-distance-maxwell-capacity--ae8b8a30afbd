/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs

/-! From counting functions to one number that obeys exact rules: limits along ultrafilters. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

/-- The limit of `N((1 + ε) t) / t²` along `𝒰`, then `ε → 0`. -/
noncomputable def ultraCount (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) (𝒰 : Ultrafilter ℝ) (P Q : Set Space3) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), limsup (fun t => c P Q ((1 + ε) * t) / ENNReal.ofReal (t ^ 2)) (𝒰 : Filter ℝ)

/-- The limit along the ultrafilter for a fixed `ε`. -/
private noncomputable def ell (n : ℝ → ℝ≥0∞) (𝒰 : Ultrafilter ℝ) (ε : ℝ) : ℝ≥0∞ :=
  limsup (fun t => n ((1 + ε) * t) / ENNReal.ofReal (t ^ 2)) (𝒰 : Filter ℝ)

private theorem ultraCount_eq (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) (𝒰 : Ultrafilter ℝ) (P Q : Set Space3) :
    ultraCount c 𝒰 P Q = ⨅ (ε : ℝ) (_ : 0 < ε), ell (c P Q) 𝒰 ε := rfl

private theorem tendsto_ell (n : ℝ → ℝ≥0∞) (𝒰 : Ultrafilter ℝ) (ε : ℝ) :
    Tendsto (fun t => n ((1 + ε) * t) / ENNReal.ofReal (t ^ 2)) (𝒰 : Filter ℝ) (𝓝 (ell n 𝒰 ε)) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun t => n ((1 + ε) * t) / ENNReal.ofReal (t ^ 2))
    (by simp)
  have h1 : Tendsto (fun t => n ((1 + ε) * t) / ENNReal.ofReal (t ^ 2)) (𝒰 : Filter ℝ) (𝓝 x) := hx
  rw [ell, h1.limsup_eq]
  exact h1

private theorem ultraCount_le_ell (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) (𝒰 : Ultrafilter ℝ) (P Q : Set Space3) (ε : ℝ)
    (hε : 0 < ε) : ultraCount c 𝒰 P Q ≤ ell (c P Q) 𝒰 ε := by
  rw [ultraCount_eq]
  exact iInf₂_le ε hε

private theorem ell_mono (n : ℝ → ℝ≥0∞) (hn : Monotone n) (𝒰 : Ultrafilter ℝ) (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    Monotone (ell n 𝒰) := by
  intro ε ε' h
  refine le_of_tendsto_of_tendsto (tendsto_ell n 𝒰 ε) (tendsto_ell n 𝒰 ε') ?_
  filter_upwards [h𝒰 (eventually_ge_atTop 0)] with t ht
  have ht0 : 0 ≤ t := ht
  exact ENNReal.div_le_div_right (hn (mul_le_mul_of_nonneg_right (by linarith) ht0)) _

private theorem tendsto_ell_zero (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) (P Q : Set Space3) (hc : Monotone (c P Q))
    (𝒰 : Ultrafilter ℝ) (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    Tendsto (ell (c P Q) 𝒰) (𝓝[>] 0) (𝓝 (ultraCount c 𝒰 P Q)) := by
  have h := (ell_mono (c P Q) hc 𝒰 h𝒰).tendsto_nhdsGT 0
  rwa [sInf_image] at h

private theorem eventually_shift (ε ε' s : ℝ) (h : ε < ε') : ∀ᶠ t : ℝ in atTop, (1 + ε) * t + s ≤ (1 + ε') * t := by
  filter_upwards [eventually_ge_atTop (s / (ε' - ε))] with t ht
  have h1 : s ≤ t * (ε' - ε) := (div_le_iff₀ (by linarith)).1 ht
  linarith

private theorem ofReal_mul_sq (ε t : ℝ) :
    ENNReal.ofReal (((1 + ε) * t) ^ 2) = ENNReal.ofReal ((1 + ε) ^ 2) * ENNReal.ofReal (t ^ 2) := by
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

private theorem tendsto_factor : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Continuous fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2) := ENNReal.continuous_ofReal.comp (by fun_prop)
  have h2 := h1.tendsto 0
  simp only [add_zero, one_pow, ENNReal.ofReal_one] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- One rule for two terms: from the counting functions to the limits. -/
private theorem rule_two {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞} (hc : IsCountFamily C₀ c)
    (𝒰 : Ultrafilter ℝ) (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) (P Q P₁ Q₁ P₂ Q₂ : Set Space3) (s : ℝ)
    (h : ∀ t, c P Q t ≤ c P₁ Q₁ (t + s) + c P₂ Q₂ (t + s)) :
    ultraCount c 𝒰 P Q ≤ ultraCount c 𝒰 P₁ Q₁ + ultraCount c 𝒰 P₂ Q₂ := by
  refine ge_of_tendsto ((tendsto_ell_zero c P₁ Q₁ (hc.monotone _ _) 𝒰 h𝒰).add
    (tendsto_ell_zero c P₂ Q₂ (hc.monotone _ _) 𝒰 h𝒰)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  refine (ultraCount_le_ell c 𝒰 P Q (ε / 2) (by linarith)).trans ?_
  refine le_of_tendsto_of_tendsto (tendsto_ell _ 𝒰 _) ((tendsto_ell _ 𝒰 ε).add (tendsto_ell _ 𝒰 ε)) ?_
  filter_upwards [h𝒰 (eventually_shift (ε / 2) ε s (by linarith))] with t ht
  have ht' : (1 + ε / 2) * t + s ≤ (1 + ε) * t := ht
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right ((h _).trans (add_le_add (hc.monotone _ _ ht') (hc.monotone _ _ ht'))) _

theorem isCounting_ultraCount {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞} (hc : IsCountFamily C₀ c)
    (𝒰 : Ultrafilter ℝ) (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) : IsCounting C₀ (ultraCount c 𝒰) where
  empty_right P hP hPb := by
    refine le_antisymm ((ultraCount_le_ell c 𝒰 P ∅ 1 one_pos).trans ?_) bot_le
    refine le_of_tendsto (tendsto_ell _ 𝒰 1) (Eventually.of_forall fun t => ?_)
    rw [hc.empty_right P _ hP hPb, ENNReal.zero_div]
  mono P P' Q Q' hP hQ hA h1 h2 := by
    refine le_of_tendsto_of_tendsto' (tendsto_ell_zero c P Q (hc.monotone _ _) 𝒰 h𝒰)
      (tendsto_ell_zero c P' Q' (hc.monotone _ _) 𝒰 h𝒰) fun ε => ?_
    exact le_of_tendsto_of_tendsto' (tendsto_ell _ 𝒰 ε) (tendsto_ell _ 𝒰 ε) fun t =>
      ENNReal.div_le_div_right (hc.mono P P' Q Q' _ hP hQ hA h1 h2) _
  union_left P P' Q h1 h2 := by
    obtain ⟨s, hs⟩ := hc.union_left P P' Q h1 h2
    exact rule_two hc 𝒰 h𝒰 _ _ _ _ _ _ s hs
  union_right P Q Q' h1 h2 := by
    obtain ⟨s, hs⟩ := hc.union_right P Q Q' h1 h2
    exact rule_two hc 𝒰 h𝒰 _ _ _ _ _ _ s hs
  blocks ι _ P Q hP hQ hPd hQd hA := by
    obtain ⟨s, hs⟩ := hc.blocks ι P Q hP hQ hPd hQd hA
    refine ge_of_tendsto ((tendsto_ell_zero c _ _ (hc.monotone _ _) 𝒰 h𝒰).add
      (tendsto_finset_sum _ fun i _ => tendsto_ell_zero c _ _ (hc.monotone _ _) 𝒰 h𝒰)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    refine (Finset.sum_le_sum fun i _ => ultraCount_le_ell c 𝒰 (P i) (Q i) (ε / 2) (by linarith)).trans ?_
    refine le_of_tendsto_of_tendsto (tendsto_finset_sum _ fun i _ => tendsto_ell _ 𝒰 _)
      ((tendsto_ell _ 𝒰 ε).add (tendsto_finset_sum _ fun i _ => tendsto_ell _ 𝒰 ε)) ?_
    filter_upwards [h𝒰 (eventually_shift (ε / 2) ε s (by linarith))] with t ht
    have ht' : (1 + ε / 2) * t + s ≤ (1 + ε) * t := ht
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    refine mul_le_mul_left ((hs _).trans (add_le_add (hc.monotone _ _ ?_) (Finset.sum_le_sum fun i _ => hc.monotone _ _ ?_))) _
    · simpa only [div_eq_mul_inv] using ht'
    · simpa only [div_eq_mul_inv] using ht'
  small P Q x₀ r hr hA hQ hP := by
    have h1 := hc.small P Q x₀ r hr hA hQ hP
    have h2 : Tendsto (fun ε : ℝ => (C₀ : ℝ≥0∞) * ENNReal.ofReal ((1 + ε) ^ 2)) (𝓝[>] 0) (𝓝 C₀) := by
      have h3 := ENNReal.Tendsto.const_mul (a := (C₀ : ℝ≥0∞)) tendsto_factor (Or.inr ENNReal.coe_ne_top)
      rwa [mul_one] at h3
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    refine (ultraCount_le_ell c 𝒰 P Q ε hε0).trans (le_of_tendsto (tendsto_ell _ 𝒰 ε) ?_)
    have h4 : Tendsto (fun t : ℝ => (1 + ε) * t) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
    filter_upwards [h𝒰 (h4.eventually h1)] with t ht
    have ht' : c P Q ((1 + ε) * t) ≤ C₀ * ENNReal.ofReal (((1 + ε) * t) ^ 2) := ht
    rw [ofReal_mul_sq, ← mul_assoc] at ht'
    exact ENNReal.div_le_of_le_mul ht'
  translate v P Q hA := by
    rw [ultraCount, ultraCount]
    simp only [hc.translate v P Q _ hA]

/-- An ultrafilter at infinity that contains a frequent set. -/
private theorem exists_ultrafilter (S : Set ℝ) (hS : ∃ᶠ t in (atTop : Filter ℝ), t ∈ S) :
    ∃ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop ∧ S ∈ (𝒰 : Filter ℝ) := by
  haveI : NeBot (atTop ⊓ 𝓟 S) := frequently_mem_iff_neBot.1 hS
  exact ⟨Ultrafilter.of (atTop ⊓ 𝓟 S), (Ultrafilter.of_le _).trans inf_le_left,
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self S)⟩

theorem limsup_le_of_ultraCount {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞} (hc : IsCountFamily C₀ c)
    (P Q : Set Space3) (M : ℝ≥0∞) (h : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop → ultraCount c 𝒰 P Q ≤ M) :
    limsup (fun t : ℝ => c P Q t / ENNReal.ofReal (t ^ 2)) atTop ≤ M := by
  by_contra hcon
  obtain ⟨b, hb1, hb2⟩ := exists_between (not_le.1 hcon)
  obtain ⟨𝒰, h𝒰, hS⟩ := exists_ultrafilter {t | b < c P Q t / ENNReal.ofReal (t ^ 2)} (frequently_lt_of_lt_limsup (by isBoundedDefault) hb2)
  refine absurd (h 𝒰 h𝒰) (not_le.2 (hb1.trans_le ?_))
  rw [ultraCount_eq]
  refine le_iInf₂ fun ε hε => ge_of_tendsto (tendsto_ell _ 𝒰 ε) ?_
  filter_upwards [hS, h𝒰 (eventually_ge_atTop 0)] with t ht ht0
  have ht0' : 0 ≤ t := ht0
  have ht' : b < c P Q t / ENNReal.ofReal (t ^ 2) := ht
  exact ht'.le.trans (ENNReal.div_le_div_right (hc.monotone _ _ (by nlinarith)) _)

theorem le_liminf_of_ultraCount {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞} (hc : IsCountFamily C₀ c)
    (P Q : Set Space3) (M : ℝ≥0∞) (h : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop → M ≤ ultraCount c 𝒰 P Q) :
    M ≤ liminf (fun t : ℝ => c P Q t / ENNReal.ofReal (t ^ 2)) atTop := by
  by_contra hcon
  obtain ⟨b, hb1, hb2⟩ := exists_between (not_le.1 hcon)
  have hbtop : b ≠ ⊤ := (hb2.trans_le le_top).ne
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2) * b) (𝓝[>] 0) (𝓝 b) := by
    have h3 := ENNReal.Tendsto.mul_const (b := b) tendsto_factor (Or.inr hbtop)
    rwa [one_mul] at h3
  obtain ⟨ε, hε1, hε⟩ := ((h1.eventually (gt_mem_nhds hb2)).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hε2 : (0 : ℝ) < 1 + ε := by linarith
  obtain ⟨𝒱, h𝒱, hS⟩ := exists_ultrafilter {t | c P Q t / ENNReal.ofReal (t ^ 2) < b} (frequently_lt_of_liminf_lt (by isBoundedDefault) hb1)
  have h2 : ((𝒱.map fun t => t / (1 + ε) : Ultrafilter ℝ) : Filter ℝ) ≤ atTop :=
    (map_mono h𝒱).trans (tendsto_id.atTop_div_const hε2)
  refine absurd (h _ h2) (not_le.2 (lt_of_le_of_lt ?_ hε1))
  refine (ultraCount_le_ell c _ P Q ε hε0).trans (le_of_tendsto (tendsto_ell _ _ ε) ?_)
  change ∀ᶠ t in map (fun t => t / (1 + ε)) (𝒱 : Filter ℝ), _
  rw [eventually_map]
  filter_upwards [hS, h𝒱 (eventually_gt_atTop 0)] with t ht ht0
  have ht0' : 0 < t := ht0
  have ht' : c P Q t / ENNReal.ofReal (t ^ 2) < b := ht
  have h3 : (1 + ε) * (t / (1 + ε)) = t := by field_simp
  have h4 : c P Q t ≤ b * ENNReal.ofReal (t ^ 2) :=
    (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)).1 ht'.le
  have h5 : ENNReal.ofReal (t ^ 2) = ENNReal.ofReal ((1 + ε) ^ 2) * ENNReal.ofReal ((t / (1 + ε)) ^ 2) := by
    rw [← ofReal_mul_sq, h3]
  rw [h3]
  refine ENNReal.div_le_of_le_mul (h4.trans_eq ?_)
  rw [h5]
  ring

theorem ultraCount_eq_of_tendsto (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) (P Q : Set Space3) (x : ℝ≥0∞) (hx : x ≠ ⊤)
    (h : Tendsto (fun t : ℝ => c P Q t / ENNReal.ofReal (t ^ 2)) atTop (𝓝 x)) (𝒰 : Ultrafilter ℝ)
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) : ultraCount c 𝒰 P Q = x := by
  have h1 : ∀ ε : ℝ, 0 < ε → ell (c P Q) 𝒰 ε = ENNReal.ofReal ((1 + ε) ^ 2) * x := by
    intro ε hε
    have hε2 : (0 : ℝ) < 1 + ε := by linarith
    have h2 : Tendsto (fun t : ℝ => (1 + ε) * t) atTop atTop := tendsto_id.const_mul_atTop hε2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((1 + ε) ^ 2)) (h.comp h2) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_nhds_unique (tendsto_ell (c P Q) 𝒰 ε) ((h3.mono_left h𝒰).congr' ?_)
    filter_upwards with t
    simp only [Function.comp_apply]
    rw [ofReal_mul_sq, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
  have h4 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2) * x) (𝓝[>] 0) (𝓝 x) := by
    have h3 := ENNReal.Tendsto.mul_const (b := x) tendsto_factor (Or.inr hx)
    rwa [one_mul] at h3
  refine le_antisymm (ge_of_tendsto h4 ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ultraCount_le_ell c 𝒰 P Q ε hε).trans_eq (h1 ε hε)
  · rw [ultraCount_eq]
    refine le_iInf₂ fun ε hε => ?_
    rw [h1 ε hε]
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end MaxwellCapacity
