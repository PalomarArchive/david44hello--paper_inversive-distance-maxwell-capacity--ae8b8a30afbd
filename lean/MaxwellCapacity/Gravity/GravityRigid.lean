/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.GravityDefs
public import MaxwellCapacity.Kernels.KernelOps

/-! Rigid motions do not change the capacity of Theorem 6. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MaxwellCapacity

/-! ### The linear part of an isometry -/

private theorem exists_linear_part_local (e : Space3 ≃ᵢ Space3) : ∃ Λ : Space3 ≃ₗᵢ[ℝ] Space3, ∀ x y, e y - e x = Λ (y - x) :=
  ⟨e.toRealAffineIsometryEquiv.linearIsometryEquiv, fun x y =>
    (e.toRealAffineIsometryEquiv.map_vsub y x).symm⟩

private noncomputable def isoEquiv (e : Space3 ≃ᵢ Space3) : Space3 ≃ᵐ Space3 := e.toHomeomorph.toMeasurableEquiv

private theorem isoEquiv_coe (e : Space3 ≃ᵢ Space3) : ⇑(isoEquiv e) = e := rfl

private theorem map_volume (e : Space3 ≃ᵢ Space3) : (volume : Measure Space3).map e = volume := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part_local e
  have h1 : (e : Space3 → Space3) = (fun y => y + e 0) ∘ Λ := by
    funext y
    have := hΛ 0 y
    rw [sub_zero] at this
    simp only [Function.comp_apply, ← this, sub_add_cancel]
  rw [h1]
  exact ((measurePreserving_add_right volume (e 0)).comp Λ.measurePreserving).map_eq

private theorem map_map_symm (e : Space3 ≃ᵢ Space3) (μ : Measure Space3) : (μ.map e).map e.symm = μ := by
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  have : (e.symm : Space3 → Space3) ∘ e = id := by
    funext y
    simp
  rw [this, Measure.map_id]

theorem isMassSymbol_isometry (e : Space3 ≃ᵢ Space3) (c : Space3) (a M : ℝ) (μ : Measure Space3) :
    IsMassSymbol c a M μ ↔ IsMassSymbol (e c) a M (μ.map e) := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part_local e
  have h1 : (μ.map e) (Metric.closedBall (e c) a)ᶜ = μ (Metric.closedBall c a)ᶜ := by
    rw [← isoEquiv_coe, (isoEquiv e).map_apply]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, isoEquiv_coe, e.isometry.dist_eq]
  have h2 : (μ.map e) Set.univ = μ Set.univ := by
    rw [← isoEquiv_coe, (isoEquiv e).map_apply, Set.preimage_univ]
  have h3 : ∫ y, (y - e c) ∂(μ.map e) = Λ (∫ y, (y - c) ∂μ) := by
    rw [← isoEquiv_coe, integral_map_equiv (isoEquiv e), isoEquiv_coe]
    simp only [hΛ]
    exact Λ.toContinuousLinearEquiv.integral_comp_comm _
  rw [IsMassSymbol, IsMassSymbol, h1, h2, h3, LinearIsometryEquiv.map_eq_zero_iff]

theorem isCappedSymbol_isometry (e : Space3 ≃ᵢ Space3) (c : Space3) (a M B : ℝ) (μ : Measure Space3) :
    IsCappedSymbol c a M B μ ↔ IsCappedSymbol (e c) a M B (μ.map e) := by
  have key : ∀ (e' : Space3 ≃ᵢ Space3) (μ' : Measure Space3), μ' ≤ ENNReal.ofReal B • volume →
      μ'.map e' ≤ ENNReal.ofReal B • volume := by
    intro e' μ' h
    have h1 := Measure.map_mono h e'.continuous.measurable
    rwa [Measure.map_smul _ e'.continuous.measurable.aemeasurable, map_volume] at h1
  have h1 : μ ≤ ENNReal.ofReal B • volume ↔ μ.map e ≤ ENNReal.ofReal B • volume := by
    refine ⟨key e μ, fun h => ?_⟩
    have := key e.symm (μ.map e) h
    rwa [map_map_symm] at this
  rw [IsCappedSymbol, IsCappedSymbol, ← isMassSymbol_isometry, h1]

/-! ### Mutual information under maps of the input -/

private theorem mutualInfo_map_le {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (φ : X → X') (hφ : Measurable φ) :
    mutualInfo (ρ.map (Prod.map φ id)) ≤ mutualInfo ρ := by
  have hm : Measurable (Prod.map φ (id : Y → Y)) := hφ.prodMap measurable_id
  have h1 : (ρ.map (Prod.map φ id)).fst = ρ.fst.map φ := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hm, Measure.map_map hφ measurable_fst]
    rfl
  have h2 : (ρ.map (Prod.map φ id)).snd = ρ.snd.map id := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hm, Measure.map_map measurable_id measurable_snd]
    rfl
  rw [mutualInfo, mutualInfo, h1, h2, Measure.map_prod_map _ _ hφ measurable_id]
  exact InformationTheory.klDiv_map_le ρ (ρ.fst.prod ρ.snd) hm

/-- Images under a map between two measurable equivalences. -/
private theorem map_equiv_comp {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Y'] (μ : Measure X) (Ψ₁ : X ≃ᵐ X') (F : X' → Y) (Ψ₂ : Y ≃ᵐ Y') (h : AEMeasurable (Ψ₂ ∘ F ∘ Ψ₁) μ) :
    ((μ.map Ψ₁).map F).map Ψ₂ = μ.map (Ψ₂ ∘ F ∘ Ψ₁) := by
  have hF : AEMeasurable F (μ.map Ψ₁) := by
    rw [Ψ₁.measurableEmbedding.aemeasurable_map_iff]
    have h1 := Ψ₂.symm.measurable.comp_aemeasurable h
    have h2 : (Ψ₂.symm : Y' → Y) ∘ (Ψ₂ ∘ F ∘ Ψ₁) = F ∘ Ψ₁ := by
      funext x
      simp
    rwa [h2] at h1
  rw [AEMeasurable.map_map_of_aemeasurable Ψ₂.measurable.aemeasurable hF,
    AEMeasurable.map_map_of_aemeasurable (Ψ₂.measurable.comp_aemeasurable hF) Ψ₁.measurable.aemeasurable]
  rfl

private theorem mutualInfo_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (q : X × Y) :
    mutualInfo (Measure.dirac q) = 0 := by
  have h1 : (Measure.dirac q).fst = Measure.dirac q.1 := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  have h2 : (Measure.dirac q).snd = Measure.dirac q.2 := by
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  rw [mutualInfo, h1, h2, Measure.dirac_prod_dirac]
  exact InformationTheory.klDiv_self _

private theorem mutualInfo_channel_le {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] {n : ℕ} (π : Measure X)
    [IsProbabilityMeasure π] (Φ : X ≃ᵐ X') (a : X → Fin n → ℝ) (a' : X' → Fin n → ℝ) (h : ∀ x, a' (Φ x) = a x) (σ : ℝ) :
    mutualInfo (realChannelLaw π a σ) ≤ mutualInfo (realChannelLaw (π.map Φ) a' σ) := by
  haveI : IsProbabilityMeasure (realNoise n σ) := by
    unfold realNoise
    infer_instance
  by_cases hF : AEMeasurable (fun q : X × (Fin n → ℝ) => (q.1, a q.1 + q.2)) (π.prod (realNoise n σ))
  swap
  · rw [realChannelLaw, Measure.map_of_not_aemeasurable_of_ne_zero hF (IsProbabilityMeasure.ne_zero _), mutualInfo_dirac]
    exact bot_le
  haveI : IsFiniteMeasure (realChannelLaw (π.map Φ) a' σ) := by
    unfold realChannelLaw
    infer_instance
  have h1 : realChannelLaw π a σ = (realChannelLaw (π.map Φ) a' σ).map (Prod.map Φ.symm id) := by
    have h2 : (π.map Φ).prod (realNoise n σ) =
        (π.prod (realNoise n σ)).map (Φ.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) := by
      conv_lhs => rw [← Measure.map_id (μ := realNoise n σ)]
      rw [Measure.map_prod_map _ _ Φ.measurable measurable_id]
      rfl
    rw [realChannelLaw, realChannelLaw, h2]
    have h4 : (fun q : X × (Fin n → ℝ) => (q.1, a q.1 + q.2)) = (Φ.symm.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) ∘
        (fun q : X' × (Fin n → ℝ) => (q.1, a' q.1 + q.2)) ∘ (Φ.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) := by
      funext q
      refine Prod.ext ?_ ?_
      · exact (Φ.symm_apply_apply q.1).symm
      · change a q.1 + q.2 = a' (Φ q.1) + q.2
        rw [h]
    rw [h4] at hF ⊢
    exact (map_equiv_comp (π.prod (realNoise n σ)) (Φ.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) _
      (Φ.symm.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) hF).symm
  rw [h1]
  exact mutualInfo_map_le _ _ Φ.symm.measurable

/-! ### The capacity -/

private theorem normalAcceleration_isometry (e : Space3 ≃ᵢ Space3) (c : Space3) (b : ℝ) (μ : Measure Space3) (x : Space3) :
    normalAcceleration c b (μ.map e.symm) x = normalAcceleration (e c) b μ (e x) := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part_local e
  rw [normalAcceleration, normalAcceleration, ← isoEquiv_coe e.symm, integral_map_equiv (isoEquiv e.symm), isoEquiv_coe]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h1 : y - e x = Λ (e.symm y - x) := by
    rw [← hΛ, e.apply_symm_apply]
  simp only
  rw [h1, hΛ, ← LinearIsometryEquiv.map_smul, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

/-- Images of measures under an isometry, as a measurable equivalence. -/
private noncomputable def measureEquiv (e : Space3 ≃ᵢ Space3) : Measure Space3 ≃ᵐ Measure Space3 where
  toFun μ := μ.map e.symm
  invFun μ := μ.map e
  left_inv μ := map_map_symm e.symm μ
  right_inv μ := map_map_symm e μ
  measurable_toFun := Measure.measurable_map _ e.symm.continuous.measurable
  measurable_invFun := Measure.measurable_map _ e.continuous.measurable

private theorem gravityCapacity_le (e : Space3 ≃ᵢ Space3) (Adm Adm' : Measure Space3 → Prop)
    (h : ∀ μ, Adm' μ → Adm (μ.map e.symm)) (c : Space3) (b σ : ℝ) (r : ℕ∞) :
    gravityCapacity Adm' (e c) b σ r ≤ gravityCapacity Adm c b σ r := by
  rw [gravityCapacity]
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun f => iSup_le fun hf => iSup_le fun π => iSup_le fun hπ =>
    iSup_le fun hadm => ?_
  have hmp : MeasurePreserving e (sphereArea c b) (sphereArea (e c) b) :=
    ⟨e.continuous.measurable, sphereArea_map_isometry e c b⟩
  have hf' : Orthonormal ℝ fun i => Lp.compMeasurePreservingₗᵢ ℝ e hmp (f i) := hf.comp_linearIsometry _
  have hπ' : IsProbabilityMeasure (π.map (measureEquiv e)) := inferInstance
  have hadm' : ∀ᵐ μ ∂(π.map (measureEquiv e)), Adm μ := by
    rw [(measureEquiv e).measurableEmbedding.ae_map_iff]
    filter_upwards [hadm] with μ hμ
    exact h μ hμ
  refine le_trans ?_ (le_iSup_of_le n <| le_iSup_of_le hn <| le_iSup_of_le _ <| le_iSup_of_le hf' <|
    le_iSup_of_le _ <| le_iSup_of_le hπ' <| le_iSup_of_le hadm' le_rfl)
  refine mutualInfo_channel_le π (measureEquiv e) _ _ (fun μ => ?_) σ
  funext i
  refine Eq.trans ?_ (hmp.integral_comp (isoEquiv e).measurableEmbedding fun x => f i x * normalAcceleration (e c) b μ x)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (f i) hmp] with x hx
  change Lp.compMeasurePreserving e hmp (f i) x * normalAcceleration c b (μ.map e.symm) x = _
  rw [hx, normalAcceleration_isometry]
  rfl

theorem gravityCapacity_isometry (e : Space3 ≃ᵢ Space3) (Adm Adm' : Measure Space3 → Prop)
    (h : ∀ μ, Adm μ ↔ Adm' (μ.map e)) (c : Space3) (b σ : ℝ) (hb : 0 < b) (r : ℕ∞) :
    gravityCapacity Adm' (e c) b σ r = gravityCapacity Adm c b σ r := by
  refine le_antisymm (gravityCapacity_le e Adm Adm' (fun μ hμ => ?_) c b σ r) ?_
  · rw [h]
    have := map_map_symm e.symm μ
    rw [IsometryEquiv.symm_symm] at this
    rwa [this]
  · have h1 := gravityCapacity_le e.symm Adm' Adm (fun μ hμ => (h μ).1 hμ) (e c) b σ r
    rwa [e.symm_apply_apply] at h1

end MaxwellCapacity
