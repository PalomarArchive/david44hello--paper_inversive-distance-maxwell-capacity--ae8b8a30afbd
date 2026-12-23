/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! The two classes of admissible mass distributions are measurable sets of measures. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace MaxwellCapacity

/-- A finite measure on a closed ball integrates the coordinates. -/
private theorem integrable_sub (c : Space3) (a : ℝ) (μ : Measure Space3) [IsFiniteMeasure μ]
    (h : μ (Metric.closedBall c a)ᶜ = 0) : Integrable (fun y : Space3 => y - c) μ := by
  refine Integrable.mono' (integrable_const a) (by fun_prop) ?_
  have h1 : ∀ᵐ y ∂μ, y ∈ Metric.closedBall c a := h
  filter_upwards [h1] with y hy
  rwa [← dist_eq_norm, ← Metric.mem_closedBall]

/-- The center of mass in terms of integrals of nonnegative functions. -/
private theorem center_iff (c : Space3) (a : ℝ) (μ : Measure Space3) [IsFiniteMeasure μ]
    (h : μ (Metric.closedBall c a)ᶜ = 0) : ∫ y, (y - c) ∂μ = 0 ↔
      ∀ i : Fin 3, ∫⁻ y, ENNReal.ofReal (y i - c i) ∂μ = ∫⁻ y, ENNReal.ofReal (-(y i - c i)) ∂μ := by
  have hint := integrable_sub c a μ h
  have hi : ∀ i : Fin 3, Integrable (fun y : Space3 => y i - c i) μ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
  have h1 : ∀ i : Fin 3, (∫ y, (y - c) ∂μ) i = ∫ y, (y i - c i) ∂μ := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  have h2 : ∫ y, (y - c) ∂μ = 0 ↔ ∀ i : Fin 3, ∫ y, (y i - c i) ∂μ = 0 := by
    constructor
    · intro h3 i
      rw [← h1, h3]
      rfl
    · intro h3
      ext i
      rw [h1, h3]
      rfl
  rw [h2]
  refine forall_congr' fun i => ?_
  have hp : ∫⁻ y, ENNReal.ofReal (y i - c i) ∂μ ≠ ⊤ := (hi i).lintegral_lt_top.ne
  have hn : ∫⁻ y, ENNReal.ofReal (-(y i - c i)) ∂μ ≠ ⊤ := (hi i).neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi i), sub_eq_zero, ENNReal.toReal_eq_toReal_iff' hp hn]

theorem measurableSet_isMassSymbol (c : Space3) (a M : ℝ) : MeasurableSet {μ : Measure Space3 | IsMassSymbol c a M μ} := by
  have h1 : {μ : Measure Space3 | IsMassSymbol c a M μ} =
      ({μ | μ (Metric.closedBall c a)ᶜ = 0} ∩ {μ | μ Set.univ = ENNReal.ofReal M}) ∩
        ⋂ i : Fin 3, {μ | ∫⁻ y, ENNReal.ofReal (y i - c i) ∂μ = ∫⁻ y, ENNReal.ofReal (-(y i - c i)) ∂μ} := by
    ext μ
    simp only [IsMassSymbol, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    refine and_congr_right fun h2 => and_congr_right fun h3 => ?_
    haveI : IsFiniteMeasure μ := ⟨by rw [h3]; exact ENNReal.ofReal_lt_top⟩
    exact center_iff c a μ h2
  rw [h1]
  refine ((measurableSet_eq_fun (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet.compl) measurable_const).inter
    (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const)).inter (MeasurableSet.iInter fun i => ?_)
  have hm : Measurable fun y : Space3 => y i - c i := by fun_prop
  exact measurableSet_eq_fun (Measure.measurable_lintegral hm.ennreal_ofReal) (Measure.measurable_lintegral hm.neg.ennreal_ofReal)

/-- An inequality between measures is decided on the finite unions of a countable basis. -/
private theorem le_iff_finite_unions (ν : Measure Space3) [ν.OuterRegular] (μ : Measure Space3) :
    μ ≤ ν ↔ ∀ s : Finset (countableBasis Space3), μ (⋃ u ∈ s, (u : Set Space3)) ≤ ν (⋃ u ∈ s, (u : Set Space3)) := by
  refine ⟨fun h s => h _, fun h => ?_⟩
  have hopen : ∀ U : Set Space3, IsOpen U → μ U ≤ ν U := by
    intro U hU
    let S : Set (countableBasis Space3) := {u | (u : Set Space3) ⊆ U}
    have hUS : U = ⋃ u : S, ((u : countableBasis Space3) : Set Space3) := by
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun u => u.2)
      obtain ⟨v, hv, hxv, hvU⟩ := (isBasis_countableBasis Space3).exists_subset_of_mem_open hx hU
      exact Set.mem_iUnion.2 ⟨⟨⟨v, hv⟩, hvU⟩, hxv⟩
    have hle : ∀ t : Finset S, μ (⋃ u ∈ t, ((u : countableBasis Space3) : Set Space3)) ≤ ν U := by
      intro t
      have h1 := h (t.map (Function.Embedding.subtype _))
      have h2 : (⋃ u ∈ t.map (Function.Embedding.subtype _), (u : Set Space3)) =
          ⋃ u ∈ t, ((u : countableBasis Space3) : Set Space3) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_map, exists_prop]
        constructor
        · rintro ⟨u, ⟨v, hv, rfl⟩, hx⟩
          exact ⟨v, hv, hx⟩
        · rintro ⟨v, hv, hx⟩
          exact ⟨v, ⟨v, hv, rfl⟩, hx⟩
      rw [h2] at h1
      exact h1.trans (measure_mono (Set.iUnion₂_subset fun u _ => u.2))
    haveI : Countable S := inferInstance
    have hmono : Monotone fun t : Finset S => ⋃ u ∈ t, ((u : countableBasis Space3) : Set Space3) :=
      fun t t' ht => Set.biUnion_subset_biUnion_left ht
    have h2 : μ U = ⨆ t : Finset S, μ (⋃ u ∈ t, ((u : countableBasis Space3) : Set Space3)) := by
      conv_lhs => rw [hUS, Set.iUnion_eq_iUnion_finset]
      exact hmono.directed_le.measure_iUnion
    rw [h2]
    exact iSup_le hle
  refine Measure.le_iff.2 fun A _ => ?_
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun U hAU => le_iInf fun hU => (measure_mono hAU).trans (hopen U hU)

theorem measurableSet_isCappedSymbol (c : Space3) (a M B : ℝ) :
    MeasurableSet {μ : Measure Space3 | IsCappedSymbol c a M B μ} := by
  haveI : (ENNReal.ofReal B • (volume : Measure Space3)).OuterRegular := Measure.OuterRegular.smul _ ENNReal.ofReal_ne_top
  have h1 : {μ : Measure Space3 | IsCappedSymbol c a M B μ} = {μ | IsMassSymbol c a M μ} ∩
      ⋂ s : Finset (countableBasis Space3), {μ | μ (⋃ u ∈ s, (u : Set Space3)) ≤
        (ENNReal.ofReal B • (volume : Measure Space3)) (⋃ u ∈ s, (u : Set Space3))} := by
    ext μ
    simp only [IsCappedSymbol, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => le_iff_finite_unions _ μ
  rw [h1]
  haveI : Countable (countableBasis Space3) := (countable_countableBasis Space3).to_subtype
  refine (measurableSet_isMassSymbol c a M).inter (MeasurableSet.iInter fun s => ?_)
  refine measurableSet_le (Measure.measurable_coe ?_) measurable_const
  exact s.measurableSet_biUnion fun u _ => (isOpen_of_mem_countableBasis u.2).measurableSet

end MaxwellCapacity
