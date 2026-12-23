/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapGauss
public import MaxwellCapacity.Capacity.InfoCore
public import MaxwellCapacity.Defs

/-! The golden formula and the divergence of complex Gaussian laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MaxwellCapacity

private theorem noiseLaw_map_coordinatewise {n : ℕ}
    (f : Fin n → ℂ → ℂ) (hf : ∀ i, Measurable (f i)) :
    (noiseLaw n).map (fun z i => f i (z i)) =
      Measure.pi (fun i => complexGaussian.map (f i)) := by
  unfold noiseLaw
  exact Measure.pi_map_pi (fun i => (hf i).aemeasurable)

private theorem probabilityMeasure_eq_of_subsingleton {Y : Type*}
    [MeasurableSpace Y] [Subsingleton Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  classical
  ext s hs
  by_cases h : s.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hs' : s = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      have hyz : y = z := Subsingleton.elim _ _
      exact hyz ▸ hy
    simp [hs']
  · have hs' : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [hs']

private theorem klDiv_map_eq_of_measurable_leftInverse
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  have hcomp : g ∘ f = id := funext fun x => hgf x
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have h := klDiv_map_le (μ.map f) (ν.map f) hg
  simpa only [Measure.map_map hg hf, hcomp, Measure.map_id] using h

private theorem klDiv_prod_common_right
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) (τ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    klDiv (μ.prod τ) (ν.prod τ) = klDiv μ ν := by
  simpa only [Measure.compProd_const] using
    (klDiv_compProd_left μ ν (Kernel.const A τ))

private theorem klDiv_prod_common_left
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (τ : Measure A) (μ ν : Measure B)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (τ.prod μ) (τ.prod ν) = klDiv μ ν := by
  have h := klDiv_map_eq_of_measurable_leftInverse
    (τ.prod μ) (τ.prod ν)
    (Prod.swap : A × B → B × A) (Prod.swap : B × A → A × B)
    (measurable_snd.prodMk measurable_fst)
    (measurable_snd.prodMk measurable_fst)
    (by intro x; rfl)
  rw [Measure.prod_swap, Measure.prod_swap] at h
  exact h.symm.trans (klDiv_prod_common_right μ ν τ)

private theorem klDiv_prod_add
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) (τ σ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure σ] :
    klDiv (μ.prod τ) (ν.prod σ) = klDiv μ ν + klDiv τ σ := by
  calc
    klDiv (μ.prod τ) (ν.prod σ) =
        klDiv μ ν + klDiv (μ.prod τ) (μ.prod σ) := by
      simpa only [Measure.compProd_const] using
        (klDiv_compProd_eq_add
          (μ := μ) (ν := ν) (κ := Kernel.const A τ) (η := Kernel.const A σ))
    _ = klDiv μ ν + klDiv τ σ := by
      rw [klDiv_prod_common_left μ τ σ]

/-- Tensorization of divergence for finite products of probability measures. -/
theorem klDiv_pi_fin {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (μ ν : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  classical
  induction n with
  | zero =>
      have h := probabilityMeasure_eq_of_subsingleton (Measure.pi μ) (Measure.pi ν)
      rw [h]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 1) => Y) (0 : Fin (n + 1))
      have hμ :
          (Measure.pi μ).map e =
            (μ 0).prod (Measure.pi fun j : Fin n => μ j.succ) := by
        simpa [e] using
          (measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))).map_eq
      have hν :
          (Measure.pi ν).map e =
            (ν 0).prod (Measure.pi fun j : Fin n => ν j.succ) := by
        simpa [e] using
          (measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))).map_eq
      have h := klDiv_map_eq_of_measurable_leftInverse
        (Measure.pi μ) (Measure.pi ν) e e.symm e.measurable e.symm.measurable
        (by intro z; exact e.symm_apply_apply z)
      calc
        klDiv (Measure.pi μ) (Measure.pi ν) =
            klDiv ((Measure.pi μ).map e) ((Measure.pi ν).map e) := h.symm
        _ = klDiv
            ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ))
            ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := by
          rw [hμ, hν]
        _ = klDiv (μ 0) (ν 0) +
            klDiv (Measure.pi fun j : Fin n => μ j.succ)
              (Measure.pi fun j : Fin n => ν j.succ) :=
          klDiv_prod_add _ _ _ _
        _ = klDiv (μ 0) (ν 0) +
            ∑ j : Fin n, klDiv (μ j.succ) (ν j.succ) := by
          rw [ih (fun j => μ j.succ) (fun j => ν j.succ)]
        _ = ∑ i, klDiv (μ i) (ν i) :=
          (Fin.sum_univ_succ
            (fun i : Fin (n + 1) => klDiv (μ i) (ν i))).symm

private theorem klDiv_map_add_left {n : ℕ}
    (μ ν : Measure (Fin n → ℂ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : Fin n → ℂ) :
    klDiv (μ.map (fun z => b + z)) (ν.map (fun z => b + z)) =
      klDiv μ ν := by
  exact klDiv_map_eq_of_measurable_leftInverse μ ν
    (fun z => b + z) (fun z => -b + z)
    (measurable_const.add measurable_id)
    (measurable_const.add measurable_id)
    (by
      intro z
      simp)

private theorem klDiv_map_add_left_eq {n : ℕ}
    (μ Q : Measure (Fin n → ℂ)) [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (b : Fin n → ℂ) :
    klDiv (μ.map (fun z => b + z)) Q =
      klDiv μ (Q.map (fun z => -b + z)) := by
  have h := klDiv_map_add_left μ (Q.map (fun z => -b + z)) b
  have hplus : Measurable (fun z : Fin n → ℂ => b + z) :=
    measurable_const.add measurable_id
  have hminus : Measurable (fun z : Fin n → ℂ => -b + z) :=
    measurable_const.add measurable_id
  have hcomp :
      (fun z : Fin n → ℂ => b + z) ∘
        (fun z : Fin n → ℂ => -b + z) = id := by
    funext z
    simp [Function.comp_def]
  rw [Measure.map_map hplus hminus, hcomp, Measure.map_id] at h
  exact h

/-- The golden formula. -/
theorem mutualInfo_add_klDiv {X : Type*} [MeasurableSpace X] {n : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (a : X → Fin n → ℂ) (ha : Measurable a) (Q : Measure (Fin n → ℂ)) [IsProbabilityMeasure Q] :
    mutualInfo (channelLaw π a) + klDiv (channelLaw π a).snd Q =
      ∫⁻ x, klDiv ((noiseLaw n).map fun z => a x + z) Q ∂π := by
  exact info_add_klDiv (ν := noiseLaw n) (π := π) ha Q

theorem mutualInfo_le_lintegral {X : Type*} [MeasurableSpace X] {n : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (a : X → Fin n → ℂ) (ha : Measurable a) (Q : Measure (Fin n → ℂ)) [IsProbabilityMeasure Q] :
    mutualInfo (channelLaw π a) ≤ ∫⁻ x, klDiv ((noiseLaw n).map fun z => a x + z) Q ∂π := by
  rw [← mutualInfo_add_klDiv π a ha Q]
  exact le_add_of_nonneg_right zero_le

private theorem shifted_noise_summand_nonneg (b : ℂ) {u : ℝ} (hu : 0 < u) :
    0 ≤ Real.log u + (1 + ‖b‖ ^ 2) / u - 1 := by
  have hlog : -Real.log u ≤ u⁻¹ - 1 := by
    simpa only [Real.log_inv] using
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hu))
  have hsq : 0 ≤ ‖b‖ ^ 2 / u :=
    div_nonneg (sq_nonneg _) hu.le
  rw [add_div, one_div]
  linarith

/-- The remaining Gaussian calculation, with the first measure centerd and unscaled. -/
private theorem klDiv_noise_affine {n : ℕ}
    (b : Fin n → ℂ) (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    klDiv (noiseLaw n)
      ((noiseLaw n).map (fun z i => (√(u i) : ℂ) * z i - b i)) =
      ENNReal.ofReal (∑ i, (Real.log (u i) + (1 + ‖b i‖ ^ 2) / u i - 1)) := by
  rw [noiseLaw_map_coordinatewise
    (fun i z => (√(u i) : ℂ) * z - b i)
    (by intro i; fun_prop)]
  unfold noiseLaw
  rw [klDiv_pi_fin]
  trans ∑ i, ENNReal.ofReal
    (Real.log (u i) + (1 + ‖b i‖ ^ 2) / u i - 1)
  · apply Finset.sum_congr rfl
    intro i hi
    exact klDiv_complexGaussian_affine (b i) (u i) (hu i)
  · rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => shifted_noise_summand_nonneg (b i) (hu i))]

/-- Divergence of a shifted noise vector from a centerd one with other variances. -/
theorem klDiv_shifted_noise {n : ℕ} (b : Fin n → ℂ) (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    klDiv ((noiseLaw n).map fun z => b + z) ((noiseLaw n).map fun z i => (√(u i) : ℂ) * z i) =
      ENNReal.ofReal (∑ i, (Real.log (u i) + (1 + ‖b i‖ ^ 2) / u i - 1)) := by
  have hscale :
      Measurable (fun z : Fin n → ℂ => fun i => (√(u i) : ℂ) * z i) := by
    fun_prop
  have htranslate : Measurable (fun z : Fin n → ℂ => -b + z) :=
    measurable_const.add measurable_id
  have hcomp :
      (fun z : Fin n → ℂ => -b + z) ∘
        (fun z : Fin n → ℂ => fun i => (√(u i) : ℂ) * z i) =
      (fun z : Fin n → ℂ => fun i => (√(u i) : ℂ) * z i - b i) := by
    funext z i
    simp [Function.comp_def, sub_eq_add_neg, add_comm]
  rw [klDiv_map_add_left_eq]
  rw [Measure.map_map htranslate hscale, hcomp]
  exact klDiv_noise_affine b u hu

end MaxwellCapacity
