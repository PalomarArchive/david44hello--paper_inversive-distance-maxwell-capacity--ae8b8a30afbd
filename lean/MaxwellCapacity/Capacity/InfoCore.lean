/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.External.KLTools

/-! Mutual information of a channel with additive noise: golden formula, dependence on the signal alone, data processing. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MaxwellCapacity

theorem isProbabilityMeasure_map' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {π : Measure X}
    [IsProbabilityMeasure π] {f : X → Y} (hf : Measurable f) : IsProbabilityMeasure (π.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

section
variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]

/-- The joint law of the input `x` and of the output `a x + z` with independent noise `z` of law `ν`. -/
noncomputable def noisyLaw (ν : Measure G) (π : Measure X) (a : X → G) : Measure (X × G) :=
  (π.prod ν).map fun q => (q.1, a q.1 + q.2)

/-- The kernel `b ↦ law of b + z`. -/
noncomputable def shiftKernel (ν : Measure G) [SFinite ν] : Kernel G G :=
  (Kernel.id ×ₖ Kernel.const G ν).map fun q => q.1 + q.2

theorem shiftKernel_apply (ν : Measure G) [SFinite ν] (b : G) : shiftKernel ν b = ν.map fun z => b + z := by
  rw [shiftKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

instance (ν : Measure G) [IsProbabilityMeasure ν] : IsMarkovKernel (shiftKernel ν) :=
  Kernel.IsMarkovKernel.map _ measurable_add

variable {ν : Measure G} [IsProbabilityMeasure ν] {π : Measure X} [IsProbabilityMeasure π] {a : X → G}

theorem measurable_noisy (ha : Measurable a) : Measurable fun q : X × G => (q.1, a q.1 + q.2) :=
  measurable_fst.prodMk ((ha.comp measurable_fst).add measurable_snd)

theorem isProbabilityMeasure_noisyLaw (ha : Measurable a) : IsProbabilityMeasure (noisyLaw ν π a) :=
  isProbabilityMeasure_map' (measurable_noisy ha)

theorem noisyLaw_eq_compProd (ha : Measurable a) : noisyLaw ν π a = π ⊗ₘ (shiftKernel ν).comap a ha := by
  ext s hs
  rw [noisyLaw, Measure.map_apply (measurable_noisy ha) hs, Measure.prod_apply ((measurable_noisy ha) hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  rw [Kernel.comap_apply, shiftKernel_apply, Measure.map_apply (measurable_const_add (a x)) (measurable_prodMk_left hs)]
  rfl

theorem noisyLaw_fst (ha : Measurable a) : (noisyLaw ν π a).fst = π := by
  rw [noisyLaw_eq_compProd ha, Measure.fst_compProd]

theorem noisyLaw_snd (ha : Measurable a) : (noisyLaw ν π a).snd = (noisyLaw ν (π.map a) id).snd := by
  have hh : Measurable fun q : X × G => (a q.1, q.2) := (ha.comp measurable_fst).prodMk measurable_snd
  have h1 : (π.map a).prod ν = (π.prod ν).map fun q => (a q.1, q.2) := by
    have := Measure.map_prod_map π ν ha measurable_id
    rw [Measure.map_id] at this
    exact this
  rw [Measure.snd, Measure.snd, noisyLaw, noisyLaw, Measure.map_map measurable_snd (measurable_noisy ha),
    Measure.map_map measurable_snd (measurable_noisy measurable_id), h1,
    Measure.map_map (measurable_snd.comp (measurable_noisy measurable_id)) hh]
  rfl

variable [MeasurableSpace.CountablyGenerated G]

theorem klDiv_noisyLaw_prod (ha : Measurable a) (Q : Measure G) [IsProbabilityMeasure Q] :
    klDiv (noisyLaw ν π a) (π.prod Q) = ∫⁻ x, klDiv (ν.map fun z => a x + z) Q ∂π := by
  have : MeasurableSpace.CountableOrCountablyGenerated X G := ⟨Or.inr inferInstance⟩
  rw [noisyLaw_eq_compProd ha, ← Measure.compProd_const, OAI.PosteriorReplicas.klDiv_compProd_kernel]
  refine lintegral_congr fun x => ?_
  rw [Kernel.comap_apply, shiftKernel_apply, Kernel.const_apply]

/-- The information is the mean divergence of the output law for one input from the mean output law. -/
theorem info_eq_lintegral (ha : Measurable a) :
    klDiv (noisyLaw ν π a) ((noisyLaw ν π a).fst.prod (noisyLaw ν π a).snd) =
      ∫⁻ x, klDiv (ν.map fun z => a x + z) (noisyLaw ν π a).snd ∂π := by
  have := isProbabilityMeasure_noisyLaw (ν := ν) (π := π) ha
  rw [noisyLaw_fst ha, klDiv_noisyLaw_prod ha]

theorem lintegral_klDiv_map (ha : Measurable a) (Q : Measure G) [IsProbabilityMeasure Q] :
    ∫⁻ x, klDiv (ν.map fun z => a x + z) Q ∂π = ∫⁻ b, klDiv (ν.map fun z => b + z) Q ∂(π.map a) := by
  have : MeasurableSpace.CountableOrCountablyGenerated G G := ⟨Or.inr inferInstance⟩
  have h := OAI.PosteriorReplicas.measurable_kernel_klDiv (shiftKernel ν) (Kernel.const G Q)
  simp only [shiftKernel_apply, Kernel.const_apply] at h
  rw [lintegral_map h ha]

/-- The information depends only on the law of the signal. -/
theorem info_eq_info_signal (ha : Measurable a) :
    klDiv (noisyLaw ν π a) ((noisyLaw ν π a).fst.prod (noisyLaw ν π a).snd) =
      klDiv (noisyLaw ν (π.map a) id) ((noisyLaw ν (π.map a) id).fst.prod (noisyLaw ν (π.map a) id).snd) := by
  have : IsProbabilityMeasure (π.map a) := isProbabilityMeasure_map' ha
  have := isProbabilityMeasure_noisyLaw (ν := ν) (π := π) ha
  rw [info_eq_lintegral ha, info_eq_lintegral measurable_id, lintegral_klDiv_map ha, noisyLaw_snd ha]
  rfl

/-- The golden formula. -/
theorem info_add_klDiv [StandardBorelSpace G] (ha : Measurable a) (Q : Measure G) [IsProbabilityMeasure Q] :
    klDiv (noisyLaw ν π a) ((noisyLaw ν π a).fst.prod (noisyLaw ν π a).snd) + klDiv (noisyLaw ν π a).snd Q =
      ∫⁻ x, klDiv (ν.map fun z => a x + z) Q ∂π := by
  have : IsProbabilityMeasure (π.map a) := isProbabilityMeasure_map' ha
  have := isProbabilityMeasure_noisyLaw (ν := ν) (π := π.map a) measurable_id
  have : Nonempty G := ⟨0⟩
  rw [info_eq_info_signal ha, noisyLaw_snd ha, lintegral_klDiv_map ha]
  have h := OAI.PosteriorReplicas.klDiv_prod_decomposition (noisyLaw ν (π.map a) id) (π.map a) Q
  rw [noisyLaw_fst measurable_id, klDiv_self, zero_add] at h
  have h2 := klDiv_noisyLaw_prod (ν := ν) (π := π.map a) measurable_id Q
  rw [h2] at h
  rw [noisyLaw_fst measurable_id, add_comm]
  exact h.symm

/-- An upper bound for the information, for every reference law `Q`. -/
theorem info_le_lintegral [StandardBorelSpace G] (ha : Measurable a) (Q : Measure G) [IsProbabilityMeasure Q] :
    klDiv (noisyLaw ν π a) ((noisyLaw ν π a).fst.prod (noisyLaw ν π a).snd) ≤ ∫⁻ x, klDiv (ν.map fun z => a x + z) Q ∂π := by
  rw [← info_add_klDiv ha Q]
  exact le_self_add

end

end MaxwellCapacity
