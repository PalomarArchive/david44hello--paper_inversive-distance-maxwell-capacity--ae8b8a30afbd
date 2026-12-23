/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.OneSided

/-! The one-sided factorization for all orders together, in complex function space. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped Nat

namespace MaxwellCapacity

/-- Square-summable families over the indices `(m, i)`, degree `l = i + |m|`. -/
abbrev HarmSeq : Type := lp (fun _ : ℤ × ℕ => ℂ) 2

/-- The measure `dt dα` on `(0, ∞) × (0, 2π]`. -/
noncomputable def ampMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

/-- Basis vector with the index `(m, i)`. -/
noncomputable def harmUnit (m : ℤ) (i : ℕ) : HarmSeq := lp.single 2 (m, i) (1 : ℂ)

/-! ### Sequences of one order inside `HarmSeq` -/

private lemma pairInj (m : ℤ) : Function.Injective (fun j : ℕ => (m, j)) :=
  fun _ _ h => (Prod.mk.inj h).2

private lemma fst_ne_of_notMem {m : ℤ} {k : ℤ × ℕ} (hk : k ∉ Set.range (fun j : ℕ => (m, j))) : k.1 ≠ m := by
  rintro rfl
  exact hk ⟨k.2, rfl⟩

/-- Coordinates of a real sequence placed at the order `m`. -/
private noncomputable def embFun (m : ℤ) (x : ℕ → ℝ) (k : ℤ × ℕ) : ℂ := if k.1 = m then (x k.2 : ℂ) else 0

private lemma memℓp_embFun (m : ℤ) (x : Seq2) : Memℓp (embFun m x) 2 := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  apply memℓp_gen
  rw [← (pairInj m).summable_iff]
  · refine ((lp.memℓp x).summable h2).congr fun j => ?_
    simp [embFun]
  · intro k hk
    simp [embFun, fst_ne_of_notMem hk]

private noncomputable def emb (m : ℤ) (x : Seq2) : HarmSeq := ⟨embFun m x, memℓp_embFun m x⟩

private lemma emb_apply (m : ℤ) (x : Seq2) (m' : ℤ) (j : ℕ) :
    emb m x (m', j) = if m' = m then (x j : ℂ) else 0 := rfl

private lemma hasSum_emb_inner (m : ℤ) (x : Seq2) (z : HarmSeq) :
    HasSum (fun j => (x j : ℂ) * z (m, j)) (inner ℂ (emb m x) z) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (emb m x) z
  rw [← (pairInj m).hasSum_iff] at h
  · refine h.congr_fun fun j => ?_
    simp [emb_apply, mul_comm]
  · rintro ⟨m', j⟩ hk
    have : m' ≠ m := fst_ne_of_notMem hk
    simp [emb_apply, this]

private lemma emb_inner_same (m : ℤ) (x y : Seq2) : inner ℂ (emb m x) (emb m y) = ((inner ℝ x y : ℝ) : ℂ) := by
  refine (hasSum_emb_inner m x (emb m y)).unique ?_
  have h := Complex.hasSum_ofReal.mpr (lp.hasSum_inner (𝕜 := ℝ) x y)
  refine h.congr_fun fun j => ?_
  simp [emb_apply, mul_comm]

private lemma emb_inner_ne {m m' : ℤ} (hm : m ≠ m') (x y : Seq2) : inner ℂ (emb m x) (emb m' y) = 0 := by
  refine (hasSum_emb_inner m x (emb m' y)).unique ?_
  refine hasSum_zero.congr_fun fun j => ?_
  simp [emb_apply, hm]

private lemma norm_emb (m : ℤ) (x : Seq2) : ‖emb m x‖ = ‖x‖ := by
  have h : ((‖emb m x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← real_inner_self_eq_norm_sq x, ← emb_inner_same m x x, inner_self_eq_norm_sq_to_K]
    simp
  have h' : ‖emb m x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- The embedding of the real sequences as the sequences of order `m`. -/
private noncomputable def embL (m : ℤ) : Seq2 →ₗᵢ[ℝ] HarmSeq where
  toFun := emb m
  map_add' x y := by
    apply lp.ext
    funext k
    obtain ⟨m', j⟩ := k
    simp only [lp.coeFn_add, Pi.add_apply, emb_apply]
    split_ifs <;> simp
  map_smul' r x := by
    apply lp.ext
    funext k
    obtain ⟨m', j⟩ := k
    simp only [lp.coeFn_smul, Pi.smul_apply, emb_apply]
    split_ifs <;> simp
  norm_map' x := norm_emb m x

private lemma embL_apply (m : ℤ) (x : Seq2) (m' : ℤ) (j : ℕ) :
    embL m x (m', j) = if m' = m then (x j : ℂ) else 0 := rfl

private lemma embL_single (m : ℤ) (j : ℕ) (r : ℝ) :
    embL m (lp.single 2 j r) = (r : ℂ) • harmUnit m j := by
  apply lp.ext
  funext k
  obtain ⟨m', i⟩ := k
  simp only [lp.coeFn_smul, Pi.smul_apply, embL_apply, harmUnit, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : m' = m <;> by_cases h2 : i = j <;> simp [h1, h2]

/-! ### The unitary operator `V` and the diagonal operator `Q` -/

private lemma eq_zero_of_inner_units (U : Seq2 ≃ₗᵢ[ℝ] Seq2) (w : Seq2)
    (h : ∀ i : ℕ, inner ℝ (U (lp.single 2 i (1 : ℝ))) w = 0) : w = 0 := by
  have h0 : U.symm w = 0 := by
    apply lp.ext
    funext i
    have h1 := h i
    rw [← U.apply_symm_apply w, U.inner_map_map, lp.inner_single_left] at h1
    simpa using h1
  simpa using congrArg U h0

private lemma memℓp_row (z : HarmSeq) (m : ℤ) : Memℓp (fun j : ℕ => z (m, j)) 2 := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  apply memℓp_gen
  exact ((lp.memℓp z).summable h2).comp_injective (pairInj m)

private noncomputable def rowRe (z : HarmSeq) (m : ℤ) : Seq2 :=
  ⟨fun j => (z (m, j)).re, (memℓp_row z m).mono' fun _ => Complex.abs_re_le_norm _⟩

private noncomputable def rowIm (z : HarmSeq) (m : ℤ) : Seq2 :=
  ⟨fun j => (z (m, j)).im, (memℓp_row z m).mono' fun _ => Complex.abs_im_le_norm _⟩

private lemma inner_rowRe (z : HarmSeq) (m : ℤ) (x : Seq2) : inner ℝ x (rowRe z m) = (inner ℂ (embL m x) z).re := by
  refine (lp.hasSum_inner (𝕜 := ℝ) x (rowRe z m)).unique ?_
  refine (Complex.hasSum_re (hasSum_emb_inner m x z)).congr_fun fun j => ?_
  simp [rowRe, mul_comm]

private lemma inner_rowIm (z : HarmSeq) (m : ℤ) (x : Seq2) : inner ℝ x (rowIm z m) = (inner ℂ (embL m x) z).im := by
  refine (lp.hasSum_inner (𝕜 := ℝ) x (rowIm z m)).unique ?_
  refine (Complex.hasSum_im (hasSum_emb_inner m x z)).congr_fun fun j => ?_
  simp [rowIm, mul_comm]

private lemma row_eq_zero (U : Seq2 ≃ₗᵢ[ℝ] Seq2) (z : HarmSeq) (m : ℤ)
    (h : ∀ i : ℕ, inner ℂ (embL m (U (lp.single 2 i (1 : ℝ)))) z = 0) (j : ℕ) : z (m, j) = 0 := by
  have hre : rowRe z m = 0 := eq_zero_of_inner_units U _ fun i => by rw [inner_rowRe, h i, Complex.zero_re]
  have him : rowIm z m = 0 := eq_zero_of_inner_units U _ fun i => by rw [inner_rowIm, h i, Complex.zero_im]
  apply Complex.ext
  · exact congrArg (fun w : Seq2 => w j) hre
  · exact congrArg (fun w : Seq2 => w j) him

private lemma inner_unit_unit (i j : ℕ) :
    inner ℝ (lp.single 2 i (1 : ℝ) : Seq2) (lp.single 2 j (1 : ℝ)) = if i = j then (1 : ℝ) else 0 := by
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  simp

private lemma orthonormal_embL (U : ℕ → Seq2 ≃ₗᵢ[ℝ] Seq2) :
    Orthonormal ℂ (fun k : ℤ × ℕ => embL k.1 (U k.1.natAbs (lp.single 2 k.2 (1 : ℝ)))) := by
  rw [orthonormal_iff_ite]
  rintro ⟨m, i⟩ ⟨m', i'⟩
  by_cases hm : m = m'
  · subst hm
    refine (emb_inner_same m _ _).trans ?_
    rw [LinearIsometryEquiv.inner_map_map, inner_unit_unit]
    by_cases hi : i = i' <;> simp [hi]
  · refine (emb_inner_ne hm _ _).trans ?_
    simp [hm]

private lemma exists_blockUnitary (U : ℕ → Seq2 ≃ₗᵢ[ℝ] Seq2) :
    ∃ V : HarmSeq ≃ₗᵢ[ℂ] HarmSeq, ∀ (m : ℤ) (i : ℕ),
      V (harmUnit m i) = embL m (U m.natAbs (lp.single 2 i (1 : ℝ))) := by
  have hbot : (Submodule.span ℂ (Set.range fun k : ℤ × ℕ =>
      embL k.1 (U k.1.natAbs (lp.single 2 k.2 (1 : ℝ)))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    apply lp.ext
    funext k
    obtain ⟨m, j⟩ := k
    exact row_eq_zero (U m.natAbs) z m (fun i => hz _ (Submodule.subset_span ⟨(m, i), rfl⟩)) j
  let b := HilbertBasis.mkOfOrthogonalEqBot (orthonormal_embL U) hbot
  refine ⟨b.repr.symm, fun m i => ?_⟩
  have h := b.repr_symm_single (m, i)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  exact h

private lemma exists_diag (d : ℤ × ℕ → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1) :
    ∃ Q : HarmSeq →L[ℂ] HarmSeq, ∀ (x : HarmSeq) (k : ℤ × ℕ), Q x k = d k * x k := by
  refine ⟨lp.mapCLM 2 (fun k => d k • ContinuousLinearMap.id ℂ ℂ) zero_le_one fun k => ?_, fun x k => ?_⟩
  · refine (norm_smul_le _ _).trans ?_
    simpa using hd k
  · simp [lp.mapCLM_apply_coe]

/-! ### Functions with the angular dependence `e^{imα}` -/

/-- The function `(2π)^{-1/2} g(t) e^{imα}`. -/
private noncomputable def angFun (m : ℤ) (g : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((g p.1 / √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2)

private lemma ae_fst {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), P t) :
    ∀ᵐ p ∂ampMeasure, P p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

private lemma norm_phase (m : ℤ) (α : ℝ) : ‖cexp (I * m * α)‖ = 1 := by
  have h : I * (m : ℂ) * (α : ℂ) = ((m * α : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma memLp_angFun (m : ℤ) (g : Half2) : MemLp (angFun m g) 2 ampMeasure := by
  have h1 : MemLp (fun p : ℝ × ℝ => g p.1) 2 ampMeasure := (Lp.memLp g).comp_fst _
  have h2 : MemLp (fun p : ℝ × ℝ => g p.1 / √(2 * Real.pi)) 2 ampMeasure := by
    simpa only [div_eq_mul_inv] using h1.mul_const (√(2 * Real.pi))⁻¹
  refine h2.of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine (Complex.continuous_ofReal.comp_aestronglyMeasurable h2.aestronglyMeasurable).mul ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (I * m * p.2)).aestronglyMeasurable
  · rw [angFun, norm_mul, norm_phase, mul_one, Complex.norm_real]

private noncomputable def ang (m : ℤ) (g : Half2) : Lp ℂ 2 ampMeasure := (memLp_angFun m g).toLp

private lemma coeFn_ang (m : ℤ) (g : Half2) : ang m g =ᵐ[ampMeasure] angFun m g := MemLp.coeFn_toLp _

private lemma integral_phase (m m' : ℤ) :
    ∫ α in Ioc (0 : ℝ) (2 * Real.pi), ((2 * Real.pi : ℝ) : ℂ)⁻¹ * cexp (I * ((m' : ℂ) - m) * α) =
      if m = m' then 1 else 0 := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  by_cases hm : m = m'
  · subst hm
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, ite_true,intervalIntegral.integral_const, sub_zero]
    rw [Complex.real_smul, mul_one, inv_mul_cancel₀ hpi]
  · have hc : I * ((m' : ℂ) - m) ≠ 0 := by
      refine mul_ne_zero I_ne_zero (sub_ne_zero.mpr ?_)
      exact_mod_cast Ne.symm hm
    have hper : cexp (I * ((m' : ℂ) - m) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨m' - m, by push_cast; ring⟩
    rw [integral_exp_mul_complex hc, hper]
    simp [hm]

private lemma inner_angFun (m m' : ℤ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    inner ℂ (angFun m f p) (angFun m' g p) =
      ((f p.1 * g p.1 : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * cexp (I * ((m' : ℂ) - m) * p.2)) := by
  have hs : ((√(2 * Real.pi) : ℝ) : ℂ) * ((√(2 * Real.pi) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]
  have hconj : (starRingEnd ℂ) (cexp (I * m * p.2)) = cexp (-(I * m * p.2)) := by
    rw [← Complex.exp_conj]
    simp
  have hexp : cexp (I * ((m' : ℂ) - m) * p.2) = cexp (I * m' * p.2) * cexp (-(I * m * p.2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [RCLike.inner_apply, angFun, angFun, map_mul, Complex.conj_ofReal, hconj, hexp, ← hs]
  push_cast
  rw [mul_inv]
  ring

private lemma ang_inner (m m' : ℤ) (f g : Half2) :
    inner ℂ (ang m f) (ang m' g) = if m = m' then ((inner ℝ f g : ℝ) : ℂ) else 0 := by
  have h1 : inner ℂ (ang m f) (ang m' g) = ∫ p, ((f p.1 * g p.1 : ℝ) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * cexp (I * ((m' : ℂ) - m) * p.2)) ∂ampMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ang m f, coeFn_ang m' g] with p hf hg
    rw [hf, hg, inner_angFun]
  have h2 : (inner ℝ f g : ℝ) = ∫ t in Ioi (0 : ℝ), f t * g t := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp [mul_comm]
  rw [h1, ampMeasure, integral_prod_mul (fun t : ℝ => ((f t * g t : ℝ) : ℂ))
    (fun α : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * cexp (I * ((m' : ℂ) - m) * α)), integral_phase, h2, integral_complex_ofReal]
  by_cases hm : m = m' <;> simp [hm]

private lemma norm_ang (m : ℤ) (g : Half2) : ‖ang m g‖ = ‖g‖ := by
  have h : ((‖ang m g‖ ^ 2 : ℝ) : ℂ) = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := ang_inner m m g g
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    simp
  have h' : ‖ang m g‖ ^ 2 = ‖g‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- The real-linear isometry `g ↦ (2π)^{-1/2} g(t) e^{imα}`. -/
private noncomputable def angL (m : ℤ) : Half2 →ₗᵢ[ℝ] Lp ℂ 2 ampMeasure where
  toFun := ang m
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coeFn_ang m (f + g), coeFn_ang m f, coeFn_ang m g, Lp.coeFn_add (ang m f) (ang m g),
      ae_fst (Lp.coeFn_add f g)] with p h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, angFun, angFun, angFun, h5, Pi.add_apply]
    push_cast
    ring
  map_smul' r g := by
    apply Lp.ext
    filter_upwards [coeFn_ang m (r • g), coeFn_ang m g, Lp.coeFn_smul r (ang m g),
      ae_fst (Lp.coeFn_smul r g)] with p h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, angFun, angFun, h4, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  norm_map' g := norm_ang m g

private lemma coeFn_angL (m : ℤ) (g : Half2) : angL m g =ᵐ[ampMeasure] angFun m g := coeFn_ang m g

private lemma angL_congr (m : ℤ) (g : Half2) (f : ℝ → ℝ) (h : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] f) :
    angL m g =ᵐ[ampMeasure] angFun m f := by
  filter_upwards [coeFn_angL m g, ae_fst h] with p h1 h2
  rw [h1, angFun, angFun, h2]

/-! ### The isometry `O` -/

private lemma orthonormal_angL (T : ℕ → Seq2 →ₗᵢ[ℝ] Half2) :
    Orthonormal ℂ (fun k : ℤ × ℕ => angL k.1 (T k.1.natAbs (lp.single 2 k.2 (1 : ℝ)))) := by
  rw [orthonormal_iff_ite]
  rintro ⟨m, i⟩ ⟨m', i'⟩
  refine (ang_inner m m' _ _).trans ?_
  by_cases hm : m = m'
  · subst hm
    rw [ite_eq_left rfl, LinearIsometry.inner_map_map, inner_unit_unit]
    by_cases hi : i = i' <;> simp [hi]
  · simp [hm]

private lemma exists_blockIsometry (T : ℕ → Seq2 →ₗᵢ[ℝ] Half2) :
    ∃ O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure, ∀ (m : ℤ) (i : ℕ),
      O (harmUnit m i) = angL m (T m.natAbs (lp.single 2 i (1 : ℝ))) := by
  refine ⟨(orthonormal_angL T).orthogonalFamily.linearIsometry, fun m i => ?_⟩
  rw [harmUnit, OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]

private lemma ofReal_smul_Lp (r : ℝ) (F : Lp ℂ 2 ampMeasure) : (r : ℂ) • F = r • F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r : ℂ) F, Lp.coeFn_smul r F] with p h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- An isometry with the right values on the unit vectors has the right values on all sequences of one order. -/
private lemma blockIsometry_embL (T : ℕ → Seq2 →ₗᵢ[ℝ] Half2) (O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure)
    (hO : ∀ (m : ℤ) (i : ℕ), O (harmUnit m i) = angL m (T m.natAbs (lp.single 2 i (1 : ℝ))))
    (m : ℤ) (y : Seq2) : O (embL m y) = angL m (T m.natAbs y) := by
  have hy : HasSum (fun j => (lp.single 2 j (y j) : Seq2)) y := lp.hasSum_single ENNReal.ofNat_ne_top y
  have h1 : HasSum (fun j => O (embL m (lp.single 2 j (y j)))) (O (embL m y)) :=
    (hy.map (embL m) (embL m).continuous).map O O.continuous
  have h2 : HasSum (fun j => angL m (T m.natAbs (lp.single 2 j (y j)))) (angL m (T m.natAbs y)) :=
    (hy.map (T m.natAbs) (T m.natAbs).continuous).map (angL m) (angL m).continuous
  refine h1.unique (h2.congr_fun fun j => ?_)
  have hs : (lp.single 2 j (y j) : Seq2) = y j • lp.single 2 j (1 : ℝ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [embL_single, map_smul, hO, hs, map_smul, map_smul, ofReal_smul_Lp]

private lemma factorization_core (c : ℝ) (hc : 0 < c) :
    ∃ O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure,
      (∀ (m : ℤ) (i : ℕ), ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        O (harmUnit m i) =ᵐ[ampMeasure] fun p => (g p.1 : ℂ) * cexp (I * m * p.2)) ∧
      ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
        ∃ (V : HarmSeq ≃ₗᵢ[ℂ] HarmSeq) (Q : HarmSeq →L[ℂ] HarmSeq),
          (∀ (x : HarmSeq) (m : ℤ) (i : ℕ), Q x (m, i) = (Real.exp (-(θ * (i + m.natAbs))) : ℂ) * x (m, i)) ∧
          (∀ (m : ℤ) (i : ℕ) (m' : ℤ) (i' : ℕ), m' ≠ m → V (harmUnit m i) (m', i') = 0) ∧
          ∀ (m : ℤ) (i : ℕ), O (Q (V (harmUnit m i))) =ᵐ[ampMeasure]
            fun p => ((√(a * Real.exp θ) * modeFun a θ m.natAbs i p.1 / √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2) := by
  choose T hT using fun μ : ℕ => oneSided_factorization μ c hc
  obtain ⟨O, hO⟩ := exists_blockIsometry T
  refine ⟨O, fun m i => ?_, fun a θ ha hθ hac => ?_⟩
  · refine ⟨fun t => T m.natAbs (lp.single 2 i (1 : ℝ)) t / √(2 * Real.pi), ?_, ?_⟩
    · simpa only [div_eq_mul_inv] using
        (Lp.memLp (T m.natAbs (lp.single 2 i (1 : ℝ)))).mul_const (√(2 * Real.pi))⁻¹
    · rw [hO]
      exact coeFn_angL m _
  · choose U R hR hform using fun μ : ℕ => hT μ a θ ha hθ hac
    obtain ⟨V, hV⟩ := exists_blockUnitary U
    obtain ⟨Q, hQ⟩ := exists_diag (fun k => (Real.exp (-(θ * (k.2 + k.1.natAbs))) : ℂ)) fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
      positivity
    refine ⟨V, Q, fun x m i => hQ x (m, i), fun m i m' i' hm => ?_, fun m i => ?_⟩
    · rw [hV, embL_apply]
      simp [hm]
    · have hq : ∀ y : Seq2, Q (embL m y) = embL m (R m.natAbs y) := by
        intro y
        apply lp.ext
        funext k
        obtain ⟨m', j⟩ := k
        rw [hQ, embL_apply, embL_apply, hR]
        by_cases hm : m' = m
        · subst hm
          simp
        · simp [hm]
      rw [hV, hq, blockIsometry_embL T O hO]
      exact angL_congr m _ _ (hform m.natAbs i)

/-- One isometry serves all pairs `(a, θ)` with the same `c = a sinh θ`, for all orders `m` together. -/
theorem lifted_factorization (c : ℝ) (hc : 0 < c) :
    ∃ O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure, ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
      ∃ (V : HarmSeq ≃ₗᵢ[ℂ] HarmSeq) (Q : HarmSeq →L[ℂ] HarmSeq),
        (∀ (x : HarmSeq) (m : ℤ) (i : ℕ), Q x (m, i) = (Real.exp (-(θ * (i + m.natAbs))) : ℂ) * x (m, i)) ∧
        (∀ (m : ℤ) (i : ℕ) (m' : ℤ) (i' : ℕ), m' ≠ m → V (harmUnit m i) (m', i') = 0) ∧
        ∀ (m : ℤ) (i : ℕ), O (Q (V (harmUnit m i))) =ᵐ[ampMeasure]
          fun p => ((√(a * Real.exp θ) * modeFun a θ m.natAbs i p.1 / √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2) := by
  obtain ⟨O, _, h⟩ := factorization_core c hc
  exact ⟨O, h⟩

/-- The isometry respects the order `m`: images of vectors of order `m` have the angular dependence `e^{imα}`. -/
theorem lifted_factorization_order (c : ℝ) (hc : 0 < c) :
    ∃ O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure,
      (∀ (m : ℤ) (i : ℕ), ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        O (harmUnit m i) =ᵐ[ampMeasure] fun p => (g p.1 : ℂ) * cexp (I * m * p.2)) ∧
      ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
        ∃ (V : HarmSeq ≃ₗᵢ[ℂ] HarmSeq) (Q : HarmSeq →L[ℂ] HarmSeq),
          (∀ (x : HarmSeq) (m : ℤ) (i : ℕ), Q x (m, i) = (Real.exp (-(θ * (i + m.natAbs))) : ℂ) * x (m, i)) ∧
          (∀ (m : ℤ) (i : ℕ) (m' : ℤ) (i' : ℕ), m' ≠ m → V (harmUnit m i) (m', i') = 0) ∧
          ∀ (m : ℤ) (i : ℕ), O (Q (V (harmUnit m i))) =ᵐ[ampMeasure]
            fun p => ((√(a * Real.exp θ) * modeFun a θ m.natAbs i p.1 / √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2) := by
  exact factorization_core c hc

end MaxwellCapacity
