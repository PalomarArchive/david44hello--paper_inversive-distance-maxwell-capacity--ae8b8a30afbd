/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs
public import MaxwellCapacity.Waves.Lifted

/-! Multipliers that act on each angular frequency by a function of `t`, and the radical plane of two spheres. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped InnerProductSpace

namespace MaxwellCapacity

/-- Square-integrable functions of the radial variable. -/
private abbrev RadL2 : Type := Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))

private instance : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- The pure mode `g(t) e^{imα} / √(2π)`. -/
private noncomputable def modeRaw (m : ℤ) (g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  g p.1 * (((√(2 * Real.pi))⁻¹ : ℝ) * cexp (I * m * p.2))

private theorem norm_modeRaw (m : ℤ) (g : ℝ → ℂ) (p : ℝ × ℝ) : ‖modeRaw m g p‖ = ‖g p.1‖ * (√(2 * Real.pi))⁻¹ := by
  have h : ‖cexp (I * m * p.2)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [modeRaw, norm_mul, norm_mul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem memLp_modeRaw (m : ℤ) (g : RadL2) : MemLp (modeRaw m g) 2 ampMeasure := by
  have hmeas : AEStronglyMeasurable (modeRaw m g) ampMeasure := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ((Lp.stronglyMeasurable g).comp_measurable measurable_fst).aestronglyMeasurable
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have h1 : Integrable (fun t => ‖g t‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have h2 : Integrable (fun _ : ℝ => ((√(2 * Real.pi))⁻¹) ^ 2) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    integrable_const _
  refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [norm_modeRaw, mul_pow]

private theorem ae_fst {q : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), q t) : ∀ᵐ p ∂ampMeasure, q p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

private noncomputable def modeLin (m : ℤ) : RadL2 →ₗ[ℂ] Lp ℂ 2 ampMeasure where
  toFun g := (memLp_modeRaw m g).toLp
  map_add' g g' := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_modeRaw m (g + g')), MemLp.coeFn_toLp (memLp_modeRaw m g),
      MemLp.coeFn_toLp (memLp_modeRaw m g'), Lp.coeFn_add ((memLp_modeRaw m g).toLp) ((memLp_modeRaw m g').toLp),
      ae_fst (Lp.coeFn_add g g')] with p h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, modeRaw, h5, Pi.add_apply, add_mul]
    rfl
  map_smul' z g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_modeRaw m (z • g)), MemLp.coeFn_toLp (memLp_modeRaw m g),
      Lp.coeFn_smul z ((memLp_modeRaw m g).toLp), ae_fst (Lp.coeFn_smul z g)] with p h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, modeRaw, h4, Pi.smul_apply, smul_mul_assoc]
    rfl

private theorem modeLin_coe (m : ℤ) (g : RadL2) : modeLin m g =ᵐ[ampMeasure] modeRaw m g :=
  MemLp.coeFn_toLp (memLp_modeRaw m g)

private theorem integral_angle (n : ℤ) :
    ∫ α in Ioc (0 : ℝ) (2 * Real.pi), cexp (I * n * α) = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hn
  · subst hn
    simp
  · have hc : I * (n : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hn)
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [h1]
    simp

private theorem inner_modeLin (m m' : ℤ) (g g' : RadL2) :
    ⟪modeLin m g, modeLin m' g'⟫_ℂ = if m = m' then ⟪g, g'⟫_ℂ else 0 := by
  rw [L2.inner_def, L2.inner_def]
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : (fun p => ⟪modeLin m g p, modeLin m' g' p⟫_ℂ) =ᵐ[ampMeasure]
      fun p => ⟪g p.1, g' p.1⟫_ℂ * (((2 * Real.pi)⁻¹ : ℝ) * cexp (I * ((m' - m : ℤ) : ℂ) * p.2)) := by
    filter_upwards [modeLin_coe m g, modeLin_coe m' g'] with p h1 h2
    rw [h1, h2, modeRaw, modeRaw]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_intCast]
    have h3 : cexp (I * ((m' - m : ℤ) : ℂ) * p.2) = cexp (I * m' * p.2) * cexp (-I * m * p.2) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h4 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((√(2 * Real.pi))⁻¹ : ℝ) * ((√(2 * Real.pi))⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpi.le]
    rw [h3, h4]
    ring
  rw [integral_congr_ae h1, ampMeasure, integral_prod_mul (fun t => ⟪g t, g' t⟫_ℂ)
    (fun α : ℝ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * cexp (I * ((m' - m : ℤ) : ℂ) * α)), integral_const_mul, integral_angle]
  by_cases h : m = m'
  · subst h
    have h5 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpi.ne', Complex.ofReal_one]
    simp only [sub_self, if_true, h5, mul_one]
  · have h6 : m' - m ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp only [h, h6, if_false, mul_zero]

private noncomputable def modeIso (m : ℤ) : RadL2 →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure :=
  (modeLin m).isometryOfInner fun g g' => by rw [inner_modeLin, if_pos rfl]

private theorem modeIso_coe (m : ℤ) (g : RadL2) : modeIso m g =ᵐ[ampMeasure] modeRaw m g := modeLin_coe m g

private theorem modeIso_orthogonal : OrthogonalFamily ℂ (fun _ : ℤ => RadL2) modeIso := by
  intro m m' h g g'
  change ⟪modeLin m g, modeLin m' g'⟫_ℂ = 0
  rw [inner_modeLin, if_neg h]

/-- Multiplication by a bounded real function on the radial space. -/
private theorem exists_radial_mul (s : ℝ → ℝ) (hs : Measurable s) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ t, 0 < t → |s t| ≤ C) :
    ∃ S : RadL2 →L[ℂ] RadL2, ‖S‖ ≤ C ∧ ∀ g : RadL2, S g =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => (s t : ℂ) * g t := by
  have hb : ∀ g : RadL2, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖(s t : ℂ) * g t‖ ≤ C * ‖g t‖ := by
    intro g
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)
  have hm : ∀ g : RadL2, MemLp (fun t => (s t : ℂ) * g t) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    intro g
    refine MemLp.of_le_mul (Lp.memLp g) ?_ (hb g)
    exact (Complex.measurable_ofReal.comp hs).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  let L : RadL2 →ₗ[ℂ] RadL2 :=
    { toFun := fun g => (hm g).toLp
      map_add' := by
        intro g g'
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (hm (g + g')), MemLp.coeFn_toLp (hm g), MemLp.coeFn_toLp (hm g'),
          Lp.coeFn_add ((hm g).toLp) ((hm g').toLp), Lp.coeFn_add g g'] with t h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := by
        intro z g
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (hm (z • g)), MemLp.coeFn_toLp (hm g),
          Lp.coeFn_smul z ((hm g).toLp), Lp.coeFn_smul z g] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  have hL : ∀ g : RadL2, ‖L g‖ ≤ C * ‖g‖ := by
    intro g
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [MemLp.coeFn_toLp (hm g), hb g] with t h1 h2
    change ‖(hm g).toLp _ t‖ ≤ _
    rw [h1]
    exact h2
  exact ⟨L.mkContinuous C hL, L.mkContinuous_norm_le hC0 hL, fun g => MemLp.coeFn_toLp (hm g)⟩

private theorem adjoint_isometry_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Φ : E →ₗᵢ[ℂ] F) (x : E) :
    ContinuousLinearMap.adjoint Φ.toContinuousLinearMap (Φ x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact Φ.inner_map_map y x

/-- A square-integrable pure mode has a square-integrable radial part. -/
private theorem memLp_radial (m : ℤ) (g : ℝ → ℂ) (F : Lp ℂ 2 ampMeasure) (hg : Measurable g)
    (hF : F =ᵐ[ampMeasure] (fun p => g p.1 * cexp (I * m * p.2))) : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  have h1 : Integrable (fun p => ‖F p‖ ^ 2) ampMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  have h2 : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ ^ 2) ampMeasure := by
    refine h1.congr ?_
    filter_upwards [hF] with p hp
    have h : ‖cexp (I * m * p.2)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [hp, norm_mul, h, mul_one]
  have h3 := h2.prod_left_ae
  have hne : (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    simp [Real.pi_pos]
  haveI : (ae (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).NeBot := ae_neBot.2 hne
  obtain ⟨_, h4⟩ := h3.exists
  exact h4

theorem exists_angular_multiplier (s : ℤ → ℝ → ℝ) (hs : ∀ m, Measurable (s m)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ m t, 0 < t → |s m t| ≤ C) :
    ∃ W : Lp ℂ 2 ampMeasure →L[ℂ] Lp ℂ 2 ampMeasure, ‖W‖ ≤ C ∧
      ∀ (m : ℤ) (g : ℝ → ℂ) (F : Lp ℂ 2 ampMeasure), Measurable g → F =ᵐ[ampMeasure] (fun p => g p.1 * cexp (I * m * p.2)) →
        W F =ᵐ[ampMeasure] fun p => (s m p.1 : ℂ) * g p.1 * cexp (I * m * p.2) := by
  classical
  choose S hS1 hS2 using fun m => exists_radial_mul (s m) (hs m) C hC0 (hC m)
  let Φ : lp (fun _ : ℤ => RadL2) 2 →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure := modeIso_orthogonal.linearIsometry
  let D : lp (fun _ : ℤ => RadL2) 2 →L[ℂ] lp (fun _ : ℤ => RadL2) 2 := lp.mapCLM 2 S hC0 hS1
  have hD : ‖D‖ ≤ C := lp.norm_mapCLM_le 2 S hC0 hS1
  have hΦ : ‖Φ.toContinuousLinearMap‖ ≤ 1 := Φ.norm_toContinuousLinearMap_le
  refine ⟨Φ.toContinuousLinearMap ∘L D ∘L ContinuousLinearMap.adjoint Φ.toContinuousLinearMap, ?_, ?_⟩
  · calc _ ≤ ‖Φ.toContinuousLinearMap‖ * (‖D‖ * ‖ContinuousLinearMap.adjoint Φ.toContinuousLinearMap‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (C * 1) := by
          have h : ‖ContinuousLinearMap.adjoint Φ.toContinuousLinearMap‖ ≤ 1 := by
            rw [LinearIsometryEquiv.norm_map]
            exact hΦ
          gcongr
      _ = C := by ring
  · intro m g F hg hF
    have hmem := memLp_radial m g F hg hF
    have hmem' : MemLp (fun t => ((√(2 * Real.pi) : ℝ) : ℂ) * g t) 2 (volume.restrict (Ioi (0 : ℝ))) := hmem.const_mul _
    have hpi : ((√(2 * Real.pi) : ℝ) : ℂ) * (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have h1 : F = Φ (lp.single 2 m hmem'.toLp) := by
      rw [show Φ (lp.single 2 m hmem'.toLp) = modeIso m hmem'.toLp from
        modeIso_orthogonal.linearIsometry_apply_single _]
      refine Lp.ext ?_
      filter_upwards [hF, modeIso_coe m hmem'.toLp, ae_fst (MemLp.coeFn_toLp hmem')] with p h1 h2 h3
      rw [h1, h2, modeRaw, h3]
      linear_combination (-(g p.1 * cexp (I * m * p.2))) * hpi
    have h2 : D (lp.single 2 m hmem'.toLp) = lp.single 2 m (S m hmem'.toLp) := by
      ext1
      funext j
      change S j ((lp.single 2 m hmem'.toLp : lp (fun _ : ℤ => RadL2) 2) j) =
        (lp.single 2 m (S m hmem'.toLp) : lp (fun _ : ℤ => RadL2) 2) j
      rw [lp.single_apply, lp.single_apply]
      by_cases h : j = m
      · subst h
        simp
      · simp [h]
    have h3 : (Φ.toContinuousLinearMap ∘L D ∘L ContinuousLinearMap.adjoint Φ.toContinuousLinearMap) F =
        modeIso m (S m hmem'.toLp) := by
      rw [h1]
      change Φ (D (ContinuousLinearMap.adjoint Φ.toContinuousLinearMap (Φ _))) = _
      rw [adjoint_isometry_apply, h2]
      exact modeIso_orthogonal.linearIsometry_apply_single _
    rw [h3]
    filter_upwards [modeIso_coe m (S m hmem'.toLp), ae_fst (hS2 m hmem'.toLp), ae_fst (MemLp.coeFn_toLp hmem')]
      with p h1 h2 h3
    rw [h1, modeRaw, h2, h3]
    linear_combination ((s m p.1 : ℂ) * g p.1 * cexp (I * m * p.2)) * hpi

/-- The plane between two disjoint spheres for which both half-distances add up to the inversive distance. -/
theorem exists_radical_plane (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) :
    ∃ θa θb : ℝ, 0 < θa ∧ 0 < θb ∧ a * Real.cosh θa + b * Real.cosh θb = d ∧ a * Real.sinh θa = b * Real.sinh θb ∧
      θa + θb = inversiveDist a b d := by
  have hab : 0 < 2 * a * b := by positivity
  have hx : 1 < (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
    rw [lt_div_iff₀ hab]
    nlinarith
  obtain ⟨h, hh⟩ : ∃ h, h = inversiveDist a b d := ⟨_, rfl⟩
  have hcosh : Real.cosh h = (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
    rw [hh, inversiveDist, Real.cosh_arcosh hx.le]
  have hpos : 0 < h := by
    rw [hh, inversiveDist]
    exact Real.arcosh_pos hx
  have hcont : ContinuousOn (fun θ : ℝ => a * Real.sinh θ - b * Real.sinh (h - θ)) (Icc 0 h) := by fun_prop
  have hsinh : 0 < Real.sinh h := Real.sinh_pos_iff.2 hpos
  have hmem : (0 : ℝ) ∈ Ioo (a * Real.sinh 0 - b * Real.sinh (h - 0)) (a * Real.sinh h - b * Real.sinh (h - h)) := by
    constructor
    · simp only [Real.sinh_zero, mul_zero, sub_zero, zero_sub, neg_lt_zero]
      positivity
    · simp only [sub_self, Real.sinh_zero, mul_zero, sub_zero]
      positivity
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Ioo hpos.le hcont hmem
  have h0 : a * Real.sinh θ - b * Real.sinh (h - θ) = 0 := hθ0
  refine ⟨θ, h - θ, hθ.1, sub_pos.2 hθ.2, ?_, by linarith, by rw [← hh]; ring⟩
  have hadd : Real.cosh h = Real.cosh θ * Real.cosh (h - θ) + Real.sinh θ * Real.sinh (h - θ) := by
    rw [← Real.cosh_add]
    congr 1
    ring
  have hd2 : a ^ 2 + b ^ 2 + 2 * a * b * Real.cosh h = d ^ 2 := by
    rw [hcosh]
    field_simp
    ring
  have hsq : (a * Real.cosh θ + b * Real.cosh (h - θ)) ^ 2 = d ^ 2 := by
    rw [← hd2, hadd]
    have h1 := Real.cosh_sq θ
    have h2 := Real.cosh_sq (h - θ)
    linear_combination a ^ 2 * h1 + b ^ 2 * h2 + (a * Real.sinh θ - b * Real.sinh (h - θ)) * h0
  have hp : 0 < a * Real.cosh θ + b * Real.cosh (h - θ) := by
    have := Real.cosh_pos θ
    have := Real.cosh_pos (h - θ)
    positivity
  exact (pow_left_inj₀ hp.le (by linarith) two_ne_zero).1 hsq

end MaxwellCapacity
