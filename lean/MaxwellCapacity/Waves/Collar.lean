/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.HarmCoef
public import MaxwellCapacity.Harmonics.HarmOrth
public import MaxwellCapacity.Harmonics.HarmTotal
public import MaxwellCapacity.Waves.Lifted

/-! Every current in a smaller ball radiates like a square-summable family on the larger sphere.

The coefficients are found without the harmonics: the plane wave at a point `y` is expanded directly in the functions
`λ^{|m|} t^i e^{imα}` (`hasSum_planeWave`). Cauchy's estimate on the torus `|t| = R`, `|U| = S` with the best radii
(`sq_norm_dco_le`) bounds the coefficients with respect to `modeAmp k b` by `(2l+1)² (|y|/b)^l`, up to a constant.
A polynomial in the wave vector is a convolution with a derivative of the reproducing bump (`exists_polynomial_bump`). -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat

namespace MaxwellCapacity

/-! ### Auxiliary facts on plane waves and polar coordinates -/

private theorem continuous_planeWave (w : Fin 3 → ℂ) : Continuous (planeWave w) := by
  unfold planeWave cdot
  fun_prop

private theorem planeWave_smul (w : Fin 3 → ℂ) (r : ℝ) (x : E3) :
    planeWave w (r • x) = planeWave (fun i => (r : ℂ) * w i) x := by
  unfold planeWave cdot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private theorem planeWave_sub (w : Fin 3 → ℂ) (y z : E3) :
    planeWave w (y - z) = planeWave w y * planeWave (fun i => -w i) z := by
  unfold planeWave cdot
  rw [← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, ofReal_sub]
  ring

private theorem integral_toSphere_eq (f : Metric.sphere (0 : E3) 1 → ℂ) :
    ∫ θ, f θ ∂(volume : Measure E3).toSphere =
      (((volume : Measure E3).toSphere Set.univ).toReal : ℂ) * ∫ θ, f θ ∂sphereMeasure := by
  have h0 : (volume : Measure E3).toSphere Set.univ ≠ 0 := fun h =>
    Measure.toSphere_ne_zero (volume : Measure E3) (Measure.measure_univ_eq_zero.mp h)
  have h1 : (volume : Measure E3).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have h2 : ((volume : Measure E3).toSphere Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel₀ h2, ofReal_one, one_mul]

private theorem integral_polar (F : E3 → ℂ) (hF : Integrable F) :
    ∫ z, F z = ∫ r : Set.Ioi (0 : ℝ), ∫ θ : Metric.sphere (0 : E3) 1, F ((r : ℝ) • (θ : E3))
      ∂(volume : Measure E3).toSphere ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
  let G : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) → ℂ := fun x => F ((x.2 : ℝ) • (x.1 : E3))
  have hG : ∀ x : ({(0)}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = F x := by
    intro x
    have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    simp [G, smul_smul, hx]
  have h1 : ∫ z, F z = ∫ x : ({(0)}ᶜ : Set E3), F x ∂((volume : Measure E3).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have hInt : Integrable G ((volume : Measure E3).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have h2 : G ∘ (homeomorphUnitSphereProd E3) = F ∘ (Subtype.val : ({(0)}ᶜ : Set E3) → E3) := funext hG
    rw [h2]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hF.integrableOn
  rw [h1, ← integral_prod_symm G hInt, ← hmp.integral_comp hemb G]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hG x).symm)

/-- The integral of a radial function against a plane wave depends only on `w · w`. -/
private theorem integral_radial_planeWave_congr (g : ℝ → ℝ) (hg : Continuous fun z : E3 => g ‖z‖)
    (hc : HasCompactSupport fun z : E3 => g ‖z‖)
    (w w' : Fin 3 → ℂ) (h : ∑ i, w i ^ 2 = ∑ i, w' i ^ 2) :
    ∫ z : E3, (g ‖z‖ : ℂ) * planeWave w z = ∫ z : E3, (g ‖z‖ : ℂ) * planeWave w' z := by
  have key : ∀ v : Fin 3 → ℂ, ∫ z : E3, (g ‖z‖ : ℂ) * planeWave v z =
      ∫ r : Set.Ioi (0 : ℝ), (g r : ℂ) * ((((volume : Measure E3).toSphere Set.univ).toReal : ℂ) *
        ∑' j : ℕ, ((r : ℝ) ^ 2 * ∑ i, v i ^ 2) ^ j / ((2 * j + 1)! : ℂ))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) := by
    intro v
    have hint : Integrable fun z : E3 => (g ‖z‖ : ℂ) * planeWave v z := by
      refine Continuous.integrable_of_hasCompactSupport
        ((continuous_ofReal.comp hg).mul (continuous_planeWave v)) ?_
      exact HasCompactSupport.mul_right (hc.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero)
    rw [integral_polar _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hr : ‖(r : ℝ)‖ = r := by rw [Real.norm_eq_abs, abs_of_pos r.2]
    have h1 : ∀ θ : Metric.sphere (0 : E3) 1, (g ‖(r : ℝ) • (θ : E3)‖ : ℂ) * planeWave v ((r : ℝ) • (θ : E3)) =
        (g r : ℂ) * planeWave (fun i => ((r : ℝ) : ℂ) * v i) θ := by
      intro θ
      rw [planeWave_smul, norm_smul, hr, norm_eq_of_mem_sphere, mul_one]
    simp only [h1]
    rw [integral_const_mul, integral_toSphere_eq, integral_sphere_planeWave]
    congr 3
    funext j
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key w, key w', h]

private noncomputable def bump0 (δ : ℝ) (x : ℝ) : ℝ := Real.smoothTransition (δ ^ 2 - x ^ 2)

private theorem bump0_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun z : E3 => bump0 δ ‖z‖ := by
  unfold bump0
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem bump0_tsupport (δ : ℝ) (hδ : 0 < δ) :
    tsupport (fun z : E3 => bump0 δ ‖z‖) ⊆ Metric.closedBall 0 δ := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push_neg at hlt
  apply hz
  have : δ ^ 2 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
  exact Real.smoothTransition.zero_of_nonpos this

/-- A smooth function of small support that reproduces all plane waves on the cone `w · w = κ` by convolution. -/
theorem exists_reproducing_bump (κ ε : ℝ) (hε : 0 < ε) :
    ∃ η : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ tsupport η ⊆ Metric.closedBall 0 ε ∧
      ∀ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = (κ : ℂ) → ∀ y : E3, ∫ z, (η z : ℂ) * planeWave w (y - z) = planeWave w y := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = (κ : ℂ) := IsAlgClosed.exists_pow_nat_eq _ two_pos
  obtain ⟨δ, hδ, hδε, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ‖s‖ * δ ≤ 1 := by
    refine ⟨min ε (1 / (‖s‖ + 1)), lt_min hε (by positivity), min_le_left _ _, ?_⟩
    calc ‖s‖ * min ε (1 / (‖s‖ + 1)) ≤ (‖s‖ + 1) * (1 / (‖s‖ + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = 1 := by field_simp
  have hsm := bump0_contDiff δ
  have hsupp := bump0_tsupport δ hδ
  have hcs : HasCompactSupport fun z : E3 => bump0 δ ‖z‖ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) δ)
      ((subset_tsupport _).trans hsupp)
  have hint : ∀ w : Fin 3 → ℂ, Integrable fun z : E3 => (bump0 δ ‖z‖ : ℂ) * planeWave w z := fun w =>
    Continuous.integrable_of_hasCompactSupport
      ((continuous_ofReal.comp hsm.continuous).mul (continuous_planeWave w))
      (HasCompactSupport.mul_right (hcs.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero))
  set w₀ : Fin 3 → ℂ := ![s, 0, 0] with hw₀
  have hw₀2 : ∑ i, w₀ i ^ 2 = (κ : ℂ) := by simp [hw₀, Fin.sum_univ_three, hs]
  set c : ℂ := ∫ z : E3, (bump0 δ ‖z‖ : ℂ) * planeWave w₀ z with hc
  have hcw : ∀ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = (κ : ℂ) → ∫ z : E3, (bump0 δ ‖z‖ : ℂ) * planeWave w z = c :=
    fun w hw => integral_radial_planeWave_congr _ hsm.continuous hcs _ _ (hw.trans hw₀2.symm)
  -- the constant is real
  have hreal : (starRingEnd ℂ) c = c := by
    have h1 : (starRingEnd ℂ) c = ∫ z : E3, (bump0 δ ‖z‖ : ℂ) * planeWave (fun i => (starRingEnd ℂ) (w₀ i)) z := by
      rw [hc, ← integral_conj]
      congr 1
      funext z
      rw [map_mul, conj_ofReal]
      congr 1
      unfold planeWave cdot
      rw [← Complex.exp_conj, map_sum]
      simp only [map_mul, conj_ofReal]
    rw [h1]
    refine hcw _ ?_
    have h2 := congrArg (starRingEnd ℂ) hw₀2
    rw [map_sum, conj_ofReal] at h2
    simpa only [map_pow] using h2
  have hcre : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
  -- the constant is positive
  have hpos : 0 < c.re := by
    have h1 : c.re = ∫ z : E3, bump0 δ ‖z‖ * (Real.exp (s.re * z 0) * Real.cos (s.im * z 0)) := by
      have h2 := reCLM.integral_comp_comm (hint w₀)
      simp only [reCLM_apply] at h2
      rw [hc, ← h2]
      congr 1
      funext z
      rw [re_ofReal_mul]
      congr 1
      simp [planeWave, cdot, hw₀, Fin.sum_univ_three, Complex.exp_re]
    rw [h1]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_ ?_
    · have := hsm.continuous
      fun_prop
    · exact hcs.mul_right
    · intro z
      show 0 ≤ bump0 δ ‖z‖ * (Real.exp (s.re * z 0) * Real.cos (s.im * z 0))
      by_cases hz : ‖z‖ ≤ δ
      · refine mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (Real.exp_pos _).le ?_)
        have h3 : |s.im * z 0| ≤ 1 := by
          rw [abs_mul]
          calc |s.im| * |z 0| ≤ ‖s‖ * δ := by
                gcongr
                · exact abs_im_le_norm s
                · exact (PiLp.norm_apply_le z 0).trans hz
            _ ≤ 1 := hδs
        have h4 := abs_le.mp h3
        have h5 := Real.pi_gt_three
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      · have h3 : bump0 δ ‖z‖ = 0 := by
          push_neg at hz
          exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
        rw [h3, zero_mul]
    · have h3 : 0 < bump0 δ ‖(0 : E3)‖ := Real.smoothTransition.pos_of_pos (by simp; positivity)
      simpa using h3.ne'
  refine ⟨fun z => c.re⁻¹ * bump0 δ ‖z‖, contDiff_const.mul hsm, ?_, ?_⟩
  · exact ((tsupport_mul_subset_right (f := fun _ : E3 => c.re⁻¹)).trans hsupp).trans
      (Metric.closedBall_subset_closedBall hδε)
  · intro w hw y
    have h1 : ∀ z : E3, ((c.re⁻¹ * bump0 δ ‖z‖ : ℝ) : ℂ) * planeWave w (y - z) =
        ((c.re : ℂ)⁻¹ * planeWave w y) * ((bump0 δ ‖z‖ : ℂ) * planeWave (fun i => -w i) z) := by
      intro z
      rw [planeWave_sub]
      push_cast
      ring
    simp only [h1]
    rw [integral_const_mul, hcw _ (by simpa using hw), hcre, mul_right_comm,
      inv_mul_cancel₀ (by rw [← hcre]; exact_mod_cast hpos.ne'), one_mul]

/-! ### The polynomial factor -/

private theorem fderiv_planeWave_sub (w : Fin 3 → ℂ) (y z : E3) (j : Fin 3) :
    DifferentiableAt ℝ (fun z' : E3 => planeWave w (y - z')) z ∧
    fderiv ℝ (fun z' : E3 => planeWave w (y - z')) z (EuclideanSpace.single j 1) =
      -(w j * planeWave w (y - z)) := by
  have hco : ∀ i : Fin 3, HasFDerivAt (fun z' : E3 => ((z' i : ℝ) : ℂ))
      (ofRealCLM ∘L (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) z := fun i =>
    (ofRealCLM ∘L (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)).hasFDerivAt
  have h1 : HasFDerivAt (fun z' : E3 => cdot w (y - z'))
      (∑ i, w i • (-(ofRealCLM ∘L (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)))) z := by
    unfold cdot
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h2 := ((hco i).const_sub ((y i : ℝ) : ℂ)).const_mul (w i)
    simpa only [PiLp.sub_apply, ofReal_sub] using h2
  have h3 := h1.cexp
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : fderiv ℝ (fun z' : E3 => planeWave w (y - z')) z = _ := h3.fderiv
  have hpj : ∀ i : Fin 3, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) =
      if i = j then (1 : ℝ) else 0 := by
    intro i
    show (EuclideanSpace.single j (1 : ℝ) : E3) i = _
    simp [Pi.single_apply]
  rw [h4]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, hpj]
  have h5 : ∑ i, w i • -(((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) = -w j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [h5]
  simp only [smul_eq_mul, planeWave]
  ring

/-- Multiplication of a plane wave by a polynomial of the wave vector is a convolution with a smooth function. -/
private theorem exists_polynomial_bump (κ ε : ℝ) (hε : 0 < ε) (q : MvPolynomial (Fin 3) ℂ) :
    ∃ η : E3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) η ∧ tsupport η ⊆ Metric.closedBall 0 ε ∧
      ∀ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = (κ : ℂ) → ∀ y : E3,
        ∫ z, η z * planeWave w (y - z) = MvPolynomial.eval w q * planeWave w y := by
  have hcs : ∀ η : E3 → ℂ, tsupport η ⊆ Metric.closedBall 0 ε → HasCompactSupport η := fun η h =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ε) ((subset_tsupport _).trans h)
  have hwc : ∀ (w : Fin 3 → ℂ) (y : E3), Continuous fun z : E3 => planeWave w (y - z) := fun w y =>
    (continuous_planeWave w).comp (continuous_const.sub continuous_id)
  have hint : ∀ η : E3 → ℂ, Continuous η → tsupport η ⊆ Metric.closedBall 0 ε → ∀ (w : Fin 3 → ℂ) (y : E3),
      Integrable fun z => η z * planeWave w (y - z) := fun η h1 h2 w y =>
    (h1.mul (hwc w y)).integrable_of_hasCompactSupport (hcs η h2).mul_right
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨η, h1, h2, h3⟩ := exists_reproducing_bump κ ε hε
    have h4 : tsupport (fun z : E3 => ((η z : ℝ) : ℂ)) ⊆ tsupport η :=
      closure_mono fun z hz => fun h0 => hz (by simp [h0])
    refine ⟨fun z => a * (η z : ℂ), contDiff_const.mul (ofRealCLM.contDiff.comp h1), ?_, fun w hw y => ?_⟩
    · exact ((tsupport_mul_subset_right (f := fun _ : E3 => a)).trans h4).trans h2
    · simp only [mul_assoc, MvPolynomial.eval_C]
      rw [integral_const_mul, h3 w hw y]
  | add p q hp hq =>
    obtain ⟨η, h1, h2, h3⟩ := hp
    obtain ⟨θ, k1, k2, k3⟩ := hq
    refine ⟨fun z => η z + θ z, h1.add k1, ?_, fun w hw y => ?_⟩
    · exact (tsupport_add η θ).trans (Set.union_subset h2 k2)
    · simp only [add_mul, map_add]
      rw [integral_add (hint η h1.continuous h2 w y) (hint θ k1.continuous k2 w y), h3 w hw y, k3 w hw y]
  | mul_X p j hp =>
    obtain ⟨η, h1, h2, h3⟩ := hp
    have hd : ContDiff ℝ (⊤ : ℕ∞) fun z => fderiv ℝ η z (EuclideanSpace.single j 1) :=
      (h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hds : tsupport (fun z => fderiv ℝ η z (EuclideanSpace.single j 1)) ⊆ Metric.closedBall 0 ε :=
      (tsupport_fderiv_apply_subset ℝ _).trans h2
    refine ⟨_, hd, hds, fun w hw y => ?_⟩
    have hp1 := hint η h1.continuous h2 w y
    have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
      (f := η) (g := fun z => planeWave w (y - z)) (v := EuclideanSpace.single j 1)
      (hint _ hd.continuous hds w y)
      (by
        simp only [(fderiv_planeWave_sub w y _ j).2]
        refine (hp1.const_mul (-w j)).congr (Filter.Eventually.of_forall fun z => ?_)
        simp only
        ring)
      hp1 (fun z _ => (h1.differentiable (by simp)).differentiableAt) (fun z _ => (fderiv_planeWave_sub w y z j).1)
    simp only [(fderiv_planeWave_sub w y _ j).2] at h4
    have h5 : ∫ z, η z * -(w j * planeWave w (y - z)) = -(w j * ∫ z, η z * planeWave w (y - z)) := by
      rw [← integral_const_mul, ← integral_neg]
      congr 1
      funext z
      ring
    rw [h5, neg_inj, h3 w hw y] at h4
    rw [← h4, map_mul, MvPolynomial.eval_X]
    ring

/-- The amplitude of the index `(m, i)` for the radius `r`: `β_l(r) λ^{|m|} t^i e^{imα}`, `λ = √(t² + k²)`. -/
noncomputable def modeAmp (k r : ℝ) (m : ℤ) (i : ℕ) (t α : ℝ) : ℂ :=
  ((betaLM r (deg m i) m.natAbs * √(t ^ 2 + k ^ 2) ^ m.natAbs * t ^ i : ℝ) : ℂ) * cexp (I * m * α)

/-! ### The generating function of the angular modes -/

private def signedPairs : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv p := by rcases p with ⟨m, j⟩; ext <;> simp <;> omega
  right_inv p := by rcases p with ⟨m, j⟩; ext <;> simp <;> omega

private noncomputable def genTerm (X Y : ℂ) (p : ℤ × ℕ) : ℂ :=
  X ^ (p.1.toNat + p.2) / ((p.1.toNat + p.2)! : ℂ) * (Y ^ ((-p.1).toNat + p.2) / (((-p.1).toNat + p.2)! : ℂ))

private noncomputable def expTerm (X Y : ℂ) (q : ℕ × ℕ) : ℂ := X ^ q.1 / (q.1 ! : ℂ) * (Y ^ q.2 / (q.2 ! : ℂ))

private theorem genTerm_eq (X Y : ℂ) : genTerm X Y = expTerm X Y ∘ signedPairs := by
  funext p
  rfl

private theorem summable_norm_expOne (X : ℂ) : Summable fun n : ℕ => ‖X ^ n / (n ! : ℂ)‖ :=
  NormedSpace.norm_expSeries_div_summable X

private theorem hasSum_expOne (X : ℂ) : HasSum (fun n : ℕ => X ^ n / (n ! : ℂ)) (cexp X) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp X

private theorem summable_norm_expTerm (X Y : ℂ) : Summable fun q : ℕ × ℕ => ‖expTerm X Y q‖ := by
  unfold expTerm
  exact Summable.mul_norm (f := fun n : ℕ => X ^ n / (n ! : ℂ)) (g := fun n : ℕ => Y ^ n / (n ! : ℂ))
    (summable_norm_expOne X) (summable_norm_expOne Y)

private theorem hasSum_expTerm (X Y : ℂ) : HasSum (expTerm X Y) (cexp X * cexp Y) :=
  HasSum.mul (f := fun n : ℕ => X ^ n / (n ! : ℂ)) (g := fun n : ℕ => Y ^ n / (n ! : ℂ))
    (hasSum_expOne X) (hasSum_expOne Y) (summable_norm_expTerm X Y).of_norm

private theorem summable_norm_genTerm (X Y : ℂ) : Summable fun p => ‖genTerm X Y p‖ := by
  rw [genTerm_eq]
  exact (signedPairs.summable_iff (f := fun q => ‖expTerm X Y q‖)).mpr (summable_norm_expTerm X Y)

private theorem hasSum_genTerm (X Y : ℂ) : HasSum (genTerm X Y) (cexp (X + Y)) := by
  rw [Complex.exp_add, genTerm_eq]
  exact (signedPairs.hasSum_iff (f := expTerm X Y)).mpr (hasSum_expTerm X Y)

/-- The Bessel type series of order `|m|`. -/
private noncomputable def bes (m : ℤ) (x : ℂ) : ℂ :=
  ∑' j : ℕ, x ^ j / (((m.toNat + j)! : ℂ) * ((-m).toNat + j)!)

private theorem norm_besTerm_le (m : ℤ) (x : ℂ) (j : ℕ) :
    ‖x ^ j / (((m.toNat + j)! : ℂ) * ((-m).toNat + j)!)‖ ≤ ‖x‖ ^ j / j ! := by
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h0 : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast j.factorial_pos
  gcongr
  have h1 : (1 : ℝ) ≤ ((m.toNat + j)! : ℝ) := by exact_mod_cast (Nat.factorial_pos _)
  have h2 : (j ! : ℝ) ≤ (((-m).toNat + j)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  nlinarith

private theorem summable_besTerm (m : ℤ) (x : ℂ) :
    Summable fun j : ℕ => x ^ j / (((m.toNat + j)! : ℂ) * ((-m).toNat + j)!) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) (norm_besTerm_le m x)

private theorem differentiable_bes (m : ℤ) : Differentiable ℂ (bes m) := by
  intro x
  have h : DifferentiableOn ℂ (bes m) (Metric.ball 0 (‖x‖ + 1)) := by
    unfold bes
    refine differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (‖x‖ + 1))
      (fun j => by fun_prop) Metric.isOpen_ball fun j w hw => ?_
    refine (norm_besTerm_le m w j).trans ?_
    rw [mem_ball_zero_iff] at hw
    gcongr
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The Laurent coefficient of `exp (X u + Y / u)`. -/
private noncomputable def gen (m : ℤ) (X Y : ℂ) : ℂ := X ^ m.toNat * Y ^ (-m).toNat * bes m (X * Y)

private theorem hasSum_genTerm_fiber (X Y : ℂ) (m : ℤ) : HasSum (fun j : ℕ => genTerm X Y (m, j)) (gen m X Y) := by
  have h := ((summable_besTerm m (X * Y)).hasSum).mul_left (X ^ m.toNat * Y ^ (-m).toNat)
  refine h.congr_fun ?_
  intro j
  unfold genTerm
  simp only [pow_add, mul_pow]
  ring

private theorem hasSum_gen (X Y : ℂ) : HasSum (fun m => gen m X Y) (cexp (X + Y)) :=
  (hasSum_genTerm X Y).prod_fiberwise (hasSum_genTerm_fiber X Y)

private theorem summable_norm_gen (X Y : ℂ) : Summable fun m => ‖gen m X Y‖ := by
  have h := (summable_norm_genTerm X Y)
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) h.prod
  rw [← (hasSum_genTerm_fiber X Y m).tsum_eq]
  exact norm_tsum_le_tsum_norm (h.prod_factor m)

private theorem zpow_toNat (u : ℂ) (hu : u ≠ 0) (m : ℤ) : u ^ m = u ^ m.toNat * (u⁻¹) ^ (-m).toNat := by
  have h : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
  conv_lhs => rw [h]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private theorem gen_rot (m : ℤ) (X Y u : ℂ) (hu : u ≠ 0) : gen m (X * u) (Y * u⁻¹) = u ^ m * gen m X Y := by
  unfold gen
  have h : X * u * (Y * u⁻¹) = X * Y := by field_simp
  rw [h, zpow_toNat u hu, mul_pow, mul_pow]
  ring

private theorem integral_exp_zpow (n : ℤ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), cexp (ψ * I) ^ n = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have h1 : ∀ ψ : ℝ, cexp (ψ * I) ^ n = cexp ((n * I) * ψ) := by
      intro ψ
      rw [← Complex.exp_int_mul]
      congr 1
      ring
    simp only [h1]
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast h) I_ne_zero)]
    have h2 : cexp (n * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [h2]
    simp

/-- The coefficients of an absolutely convergent trigonometric series are bounded by the supremum of the sum. -/
private theorem norm_coeff_le_of_hasSum (g : ℤ → ℂ) (hg : Summable fun n => ‖g n‖) (F : ℝ → ℂ)
    (hF : ∀ ψ : ℝ, HasSum (fun n : ℤ => cexp (ψ * I) ^ n * g n) (F ψ)) (M : ℝ) (hM : ∀ ψ, ‖F ψ‖ ≤ M) (m : ℤ) :
    ‖g m‖ ≤ M := by
  have hu : ∀ (ψ : ℝ) (n : ℤ), ‖cexp (ψ * I) ^ n‖ = 1 := by
    intro ψ n
    rw [norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow]
  have hcont : ∀ n : ℤ, Continuous fun ψ : ℝ => cexp (ψ * I) ^ n := fun n =>
    Continuous.zpow₀ (by fun_prop) n fun ψ => Or.inl (Complex.exp_ne_zero _)
  have h1 : HasSum (fun n : ℤ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), cexp (ψ * I) ^ n * g n * cexp (ψ * I) ^ (-m))
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ * cexp (ψ * I) ^ (-m)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => ‖g n‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (((hcont n).mul continuous_const).mul (hcont (-m))).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ψ _ => ?_
      rw [norm_mul, norm_mul, hu, hu, one_mul, mul_one]
    · exact Filter.Eventually.of_forall fun ψ _ => hg
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun ψ _ => (hF ψ).mul_right _
  have h2 : ∀ n : ℤ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), cexp (ψ * I) ^ n * g n * cexp (ψ * I) ^ (-m) =
      if n = m then (2 * Real.pi : ℂ) * g m else 0 := by
    intro n
    have h3 : ∀ ψ : ℝ, cexp (ψ * I) ^ n * g n * cexp (ψ * I) ^ (-m) = cexp (ψ * I) ^ (n - m) * g n := by
      intro ψ
      rw [sub_eq_add_neg, zpow_add₀ (Complex.exp_ne_zero _)]
      ring
    simp only [h3]
    rw [intervalIntegral.integral_mul_const, integral_exp_zpow]
    by_cases hnm : n = m
    · subst hnm
      simp
    · rw [if_neg (sub_ne_zero.mpr hnm), if_neg hnm, zero_mul]
  simp only [h2] at h1
  have h3 := h1.unique (hasSum_ite_eq m _)
  have h4 : ‖∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ * cexp (ψ * I) ^ (-m)‖ ≤ M * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ _ => ?_
    rw [norm_mul, hu, mul_one]
    exact hM ψ
  have hpi := Real.pi_pos
  rw [h3, norm_mul, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h4
  have h5 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    simp
  rw [h5, mul_comm] at h4
  exact le_of_mul_le_mul_right h4 (by positivity)

private theorem norm_gen_le (m : ℤ) (X Y : ℂ) (M : ℝ)
    (hM : ∀ ψ : ℝ, ‖cexp (X * cexp (ψ * I) + Y * (cexp (ψ * I))⁻¹)‖ ≤ M) : ‖gen m X Y‖ ≤ M := by
  refine norm_coeff_le_of_hasSum (fun n => gen n X Y) (summable_norm_gen X Y) _ (fun ψ => ?_) M hM m
  have h := hasSum_gen (X * cexp (ψ * I)) (Y * (cexp (ψ * I))⁻¹)
  simpa only [gen_rot _ _ _ _ (Complex.exp_ne_zero _)] using h

/-! ### The growth of a plane wave with complex `t` -/

private theorem re_phase_le (x1 x2 x3 r S : ℝ) (t u : ℂ) (hr : 0 ≤ r) (hS : 0 < S)
    (hx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ r ^ 2) (hu : ‖u‖ = 1) :
    (t * x3 + I / 2 * (x1 - I * x2) * S * u + I / 2 * (x1 + I * x2) * (t ^ 2 / S) * (starRingEnd ℂ) u).re ≤
      r * ((S + ‖t‖ ^ 2 / S) / 2) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S⁻¹ := ⟨_, rfl⟩
  have hSs : S * s = 1 := by rw [hs, mul_inv_cancel₀ hS.ne']
  have hs0 : 0 < s := by rw [hs]; positivity
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    linarith
  have ht2 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set T1 : ℝ := (t.re ^ 2 - t.im ^ 2) * u.re + 2 * t.re * t.im * u.im with hT1
  set T2 : ℝ := 2 * t.re * t.im * u.re - (t.re ^ 2 - t.im ^ 2) * u.im with hT2
  have h1 : (t * x3 + I / 2 * (x1 - I * x2) * S * u + I / 2 * (x1 + I * x2) * (t ^ 2 / S) * (starRingEnd ℂ) u).re =
      x1 * (-(S * u.im + s * T2) / 2) + x2 * ((S * u.re - s * T1) / 2) + x3 * t.re := by
    have e1 : t ^ 2 / (S : ℂ) = t ^ 2 * ((s : ℝ) : ℂ) := by rw [hs, ofReal_inv, div_eq_mul_inv]
    have e2 : I / 2 = I * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, hT1, hT2]
    simp [pow_two]
    ring
  rw [h1, div_eq_mul_inv (‖t‖ ^ 2), ← hs, ht2]
  set v1 : ℝ := -(S * u.im + s * T2) / 2 with hv1
  set v2 : ℝ := (S * u.re - s * T1) / 2 with hv2
  have h2 : v1 ^ 2 + v2 ^ 2 + t.re ^ 2 = ((S + (t.re ^ 2 + t.im ^ 2) * s) / 2) ^ 2 := by
    have e1 : T1 ^ 2 + T2 ^ 2 = (t.re ^ 2 + t.im ^ 2) ^ 2 := by
      rw [hT1, hT2]
      linear_combination (t.re ^ 2 + t.im ^ 2) ^ 2 * hu2
    have e2 : u.im * T2 - u.re * T1 = -(t.re ^ 2 - t.im ^ 2) := by
      rw [hT1, hT2]
      linear_combination -(t.re ^ 2 - t.im ^ 2) * hu2
    rw [hv1, hv2]
    linear_combination (S ^ 2 / 4) * hu2 + (s ^ 2 / 4) * e1 + (S * s / 2) * e2 - (t.re ^ 2) * hSs
  have h3 : (x1 * v1 + x2 * v2 + x3 * t.re) ^ 2 ≤ (r * ((S + (t.re ^ 2 + t.im ^ 2) * s) / 2)) ^ 2 := by
    rw [mul_pow, ← h2]
    have e3 : (x1 * v1 + x2 * v2 + x3 * t.re) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + t.re ^ 2) := by
      nlinarith [sq_nonneg (x1 * v2 - x2 * v1), sq_nonneg (x1 * t.re - x3 * v1), sq_nonneg (x2 * t.re - x3 * v2)]
    exact e3.trans (mul_le_mul_of_nonneg_right hx (by positivity))
  exact le_of_abs_le (abs_le_of_sq_le_sq h3 (by positivity))

/-! ### The coefficients of a plane wave -/

private noncomputable def zp (y : E3) : ℂ := I / 2 * ((y 0 : ℂ) - I * (y 1 : ℂ))

private noncomputable def zm (y : E3) : ℂ := I / 2 * ((y 0 : ℂ) + I * (y 1 : ℂ))

/-- `λ^{-|m|}` times the `m`-th Fourier coefficient of the plane wave, an entire function of `t`. -/
private noncomputable def ang (k : ℝ) (m : ℤ) (y : E3) (t : ℂ) : ℂ :=
  cexp (t * (y 2 : ℂ)) * (zp y ^ m.toNat * zm y ^ (-m).toNat * bes m (zp y * zm y * (t ^ 2 + (k : ℂ) ^ 2)))

private theorem natAbs_eq_add (m : ℤ) : m.natAbs = m.toNat + (-m).toNat := by omega

private theorem hasSum_ang (k : ℝ) (y : E3) (t lam : ℝ) (α : ℝ) (hlam : lam ^ 2 = t ^ 2 + k ^ 2) :
    HasSum (fun m : ℤ => (lam : ℂ) ^ m.natAbs * cexp (I * m * α) * ang k m y t)
      (planeWave (waveVec (lam : ℂ) (t : ℂ) α) y) := by
  have hu : cexp (α * I) ≠ 0 := Complex.exp_ne_zero _
  have h := (hasSum_gen (zp y * lam * cexp (α * I)) (zm y * lam * (cexp (α * I))⁻¹)).mul_left
    (cexp ((t : ℂ) * (y 2 : ℂ)))
  have e1 : planeWave (waveVec (lam : ℂ) (t : ℂ) α) y = cexp ((t : ℂ) * (y 2 : ℂ)) *
      cexp (zp y * lam * cexp (α * I) + zm y * lam * (cexp (α * I))⁻¹) := by
    rw [← Complex.exp_add]
    unfold planeWave cdot waveVec zp zm
    congr 1
    have h1 : cexp (α * I) = Complex.cos α + Complex.sin α * I := Complex.exp_mul_I _
    have h2 : (cexp (α * I))⁻¹ = Complex.cos α - Complex.sin α * I := by
      rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h2, h1, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, ofReal_cos, ofReal_sin]
    linear_combination ((lam : ℂ) * I * Complex.sin α * (y 1 : ℂ)) * I_sq
  rw [e1]
  refine h.congr_fun fun m => ?_
  rw [gen_rot _ _ _ _ hu]
  unfold ang gen
  have e2 : cexp (I * m * α) = cexp (α * I) ^ m := by
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have e3 : zp y * (lam : ℂ) * (zm y * lam) = zp y * zm y * ((t : ℂ) ^ 2 + (k : ℂ) ^ 2) := by
    have : (lam : ℂ) ^ 2 = (t : ℂ) ^ 2 + (k : ℂ) ^ 2 := by exact_mod_cast hlam
    rw [← this]
    ring
  rw [e2, e3, natAbs_eq_add, pow_add, mul_pow, mul_pow]
  ring

private theorem E3_sq_sum_le (y : E3) (r : ℝ) (hy : ‖y‖ ≤ r) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ r ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at h
  rw [← h]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

private theorem norm_half_le (x1 x2 r : ℝ) (hr : 0 ≤ r) (h : x1 ^ 2 + x2 ^ 2 ≤ r ^ 2) :
    ‖I / 2 * ((x1 : ℂ) + I * (x2 : ℂ))‖ ≤ r / 2 := by
  have h1 : ‖(x1 : ℂ) + I * (x2 : ℂ)‖ ≤ r := by
    refine le_of_sq_le_sq ?_ hr
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linarith
  rw [norm_mul, norm_div, Complex.norm_I]
  simp only [Complex.norm_ofNat]
  linarith

/-- The exponent on the torus `|t| = R`, `|U| = S`. -/
private theorem norm_exp_phase_le (k x1 x2 x3 r S : ℝ) (t : ℂ) (hr : 0 ≤ r) (hS : 0 < S)
    (hx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ r ^ 2) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖cexp (I / 2 * ((x1 : ℂ) - I * x2) * S * u + I / 2 * ((x1 : ℂ) + I * x2) * ((t ^ 2 + (k : ℂ) ^ 2) / S) * u⁻¹)‖ ≤
      Real.exp (r * ((S + ‖t‖ ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S) - (t * x3).re) := by
  have hinv : u⁻¹ = (starRingEnd ℂ) u := Complex.inv_eq_conj hu
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 := re_phase_le x1 x2 x3 r S t u hr hS hx hu
  have h2 : ‖I / 2 * ((x1 : ℂ) + I * x2) * ((k : ℂ) ^ 2 / S) * (starRingEnd ℂ) u‖ ≤ r / 2 * (k ^ 2 / S) := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, hu, mul_one]
    have h3 : ‖((k : ℂ) ^ 2 / S)‖ = k ^ 2 / S := by
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        abs_of_pos hS]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (norm_half_le x1 x2 r hr (by nlinarith [sq_nonneg x3])) (by positivity)
  have h4 := (Complex.re_le_norm _).trans h2
  have h5 : I / 2 * ((x1 : ℂ) - I * x2) * S * u + I / 2 * ((x1 : ℂ) + I * x2) * ((t ^ 2 + (k : ℂ) ^ 2) / S) * u⁻¹ =
      (t * x3 + I / 2 * (x1 - I * x2) * S * u + I / 2 * (x1 + I * x2) * (t ^ 2 / S) * (starRingEnd ℂ) u) +
      I / 2 * ((x1 : ℂ) + I * x2) * ((k : ℂ) ^ 2 / S) * (starRingEnd ℂ) u - t * x3 := by
    rw [hinv]
    ring
  rw [h5, Complex.sub_re, Complex.add_re]
  linarith

private theorem norm_ang_le (k : ℝ) (m : ℤ) (y : E3) (t : ℂ) (r S : ℝ) (hy : ‖y‖ ≤ r) (hS : 0 < S) :
    ‖ang k m y t‖ ≤ Real.exp (r * ((S + ‖t‖ ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S)) / S ^ m.natAbs := by
  have hr : 0 ≤ r := (norm_nonneg y).trans hy
  have hy2 := E3_sq_sum_le y r hy
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hnS : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS]
  set B : ℝ := r * ((S + ‖t‖ ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S) with hB
  -- it is enough to bound one Laurent coefficient
  have key : ∀ X Y : ℂ, X * Y = zp y * zm y * (t ^ 2 + (k : ℂ) ^ 2) →
      X ^ m.toNat * Y ^ (-m).toNat = zp y ^ m.toNat * zm y ^ (-m).toNat * (S : ℂ) ^ m.natAbs →
      (∀ ψ : ℝ, ‖cexp (X * cexp (ψ * I) + Y * (cexp (ψ * I))⁻¹)‖ ≤ Real.exp (B - (t * (y 2 : ℂ)).re)) →
      ‖ang k m y t‖ ≤ Real.exp B / S ^ m.natAbs := by
    intro X Y h1 h2 h3
    have h4 := norm_gen_le m X Y _ h3
    have h5 : ang k m y t * (S : ℂ) ^ m.natAbs = cexp (t * (y 2 : ℂ)) * gen m X Y := by
      unfold ang gen
      rw [h1, h2]
      ring
    rw [le_div_iff₀ (by positivity)]
    calc ‖ang k m y t‖ * S ^ m.natAbs = ‖ang k m y t * (S : ℂ) ^ m.natAbs‖ := by rw [norm_mul, norm_pow, hnS]
      _ = Real.exp (t * (y 2 : ℂ)).re * ‖gen m X Y‖ := by rw [h5, norm_mul, Complex.norm_exp]
      _ ≤ Real.exp (t * (y 2 : ℂ)).re * Real.exp (B - (t * (y 2 : ℂ)).re) := by gcongr
      _ = Real.exp B := by rw [← Real.exp_add]; congr 1; ring
  rcases le_total 0 m with hm | hm
  · have hm0 : (-m).toNat = 0 := by omega
    refine key (zp y * S) (zm y * ((t ^ 2 + (k : ℂ) ^ 2) / S)) (by field_simp) ?_ fun ψ => ?_
    · rw [natAbs_eq_add, hm0]
      simp [mul_pow]
    · exact norm_exp_phase_le k (y 0) (y 1) (y 2) r S t hr hS hy2 _ (Complex.norm_exp_ofReal_mul_I ψ)
  · have hm0 : m.toNat = 0 := by omega
    refine key (zp y * ((t ^ 2 + (k : ℂ) ^ 2) / S)) (zm y * S) (by field_simp) ?_ fun ψ => ?_
    · rw [natAbs_eq_add, hm0]
      simp [mul_pow]
    · have h1 := norm_exp_phase_le k (y 0) (-y 1) (y 2) r S t hr hS (by linarith [neg_sq (y 1)]) (cexp (ψ * I))⁻¹
        (by rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one])
      refine le_trans (le_of_eq ?_) h1
      unfold zp zm
      rw [inv_inv]
      congr 2
      push_cast
      ring

private theorem differentiable_ang (k : ℝ) (m : ℤ) (y : E3) : Differentiable ℂ (ang k m y) := by
  unfold ang
  have h := differentiable_bes m
  fun_prop

/-- The coefficient of `λ^{|m|} t^i e^{imα}` in the plane wave at the point `y`. -/
private noncomputable def dco (k : ℝ) (m : ℤ) (i : ℕ) (y : E3) : ℂ := (i ! : ℂ)⁻¹ * iteratedDeriv i (ang k m y) 0

private theorem hasSum_dco (k : ℝ) (m : ℤ) (y : E3) (t : ℂ) : HasSum (fun i => dco k m i y * t ^ i) (ang k m y t) := by
  refine (Complex.hasSum_taylorSeries_of_entire (differentiable_ang k m y) 0 t).congr_fun fun i => ?_
  simp only [dco, smul_eq_mul, sub_zero]
  ring

private theorem norm_dco_le (k : ℝ) (m : ℤ) (i : ℕ) (y : E3) (r S R : ℝ) (hy : ‖y‖ ≤ r) (hS : 0 < S) (hR : 0 < R) :
    ‖dco k m i y‖ ≤ Real.exp (r * ((S + R ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S)) / (S ^ m.natAbs * R ^ i) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) i hR
    (differentiable_ang k m y).diffContOnCl
    (C := Real.exp (r * ((S + R ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S)) / S ^ m.natAbs) (fun z hz => by
      have h1 := norm_ang_le k m y z r S hy hS
      rwa [mem_sphere_zero_iff_norm.mp hz] at h1)
  have hf : (0 : ℝ) < (i ! : ℝ) := by exact_mod_cast i.factorial_pos
  unfold dco
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (i ! : ℝ)⁻¹ * ‖iteratedDeriv i (ang k m y) 0‖ ≤ (i ! : ℝ)⁻¹ *
          (i ! * (Real.exp (r * ((S + R ^ 2 / S) / 2) + r / 2 * (k ^ 2 / S)) / S ^ m.natAbs) / R ^ i) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

private theorem continuous_dco (k : ℝ) (m : ℤ) (i : ℕ) : Continuous (dco k m i) := by
  have h1 : ∀ y : E3, dco k m i y = (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ * (1 / (circleMap 0 1 θ) ^ (i + 1) * ang k m y (circleMap 0 1 θ)) := by
    intro y
    have h := (differentiable_ang k m y).differentiableOn.circleIntegral_one_div_sub_center_pow_smul
      (c := 0) (R := 1) one_pos i
    unfold circleIntegral at h
    simp only [smul_eq_mul, sub_zero] at h
    rw [h]
    unfold dco
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hf : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    field_simp
  rw [funext h1]
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  have hb : Continuous (bes m) := (differentiable_bes m).continuous
  have hne : ∀ p : E3 × ℝ, circleMap 0 1 p.2 ^ (i + 1) ≠ 0 := fun p => pow_ne_zero _ (circleMap_ne_center one_ne_zero)
  simp only [deriv_circleMap]
  unfold ang zp zm Function.uncurry
  refine Continuous.mul (by fun_prop) (Continuous.mul (continuous_const.div (by fun_prop) hne) (by fun_prop))

private theorem summable_geom_deg (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun p : ℤ × ℕ => ρ ^ p.1.natAbs * ρ ^ p.2 := by
  have hn := summable_geometric_of_lt_one h0 h1
  have hz : Summable fun m : ℤ => ρ ^ m.natAbs := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩ <;> simpa using hn
  exact hz.mul_of_nonneg hn (fun _ => pow_nonneg h0 _) (fun _ => pow_nonneg h0 _)

/-- The bound of one term of the expansion for fixed `t`, uniform in the ball. -/
private noncomputable def termBound (k r t lam : ℝ) (p : ℤ × ℕ) : ℝ :=
  Real.exp (r * ((2 * lam + (2 * t) ^ 2 / (2 * lam)) / 2) + r / 2 * (k ^ 2 / (2 * lam))) *
    ((1 / 2 : ℝ) ^ p.1.natAbs * (1 / 2 : ℝ) ^ p.2)

private theorem summable_termBound (k r t lam : ℝ) : Summable (termBound k r t lam) :=
  (summable_geom_deg (1 / 2) (by norm_num) (by norm_num)).mul_left _

private theorem norm_dco_term_le (k r t lam α : ℝ) (ht : 0 < t) (hlam : 0 < lam) (y : E3) (hy : ‖y‖ ≤ r)
    (p : ℤ × ℕ) :
    ‖dco k p.1 p.2 y * ((lam : ℂ) ^ p.1.natAbs * (t : ℂ) ^ p.2 * cexp (I * p.1 * α))‖ ≤ termBound k r t lam p := by
  have h := norm_dco_le k p.1 p.2 y r (2 * lam) (2 * t) hy (by positivity) (by positivity)
  have h1 : ‖cexp (I * p.1 * α)‖ = 1 := by
    have : I * p.1 * α = ((p.1 * α : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, norm_mul, h1, mul_one, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hlam]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  unfold termBound
  generalize Real.exp (r * ((2 * lam + (2 * t) ^ 2 / (2 * lam)) / 2) + r / 2 * (k ^ 2 / (2 * lam))) = E
  simp only [mul_pow, div_pow, one_pow]
  field_simp

/-- The expansion of a plane wave with real `t`. -/
private theorem hasSum_planeWave (k t lam α : ℝ) (ht : 0 < t) (hlam : 0 < lam) (h : lam ^ 2 = t ^ 2 + k ^ 2) (y : E3) :
    HasSum (fun p : ℤ × ℕ => dco k p.1 p.2 y * ((lam : ℂ) ^ p.1.natAbs * (t : ℂ) ^ p.2 * cexp (I * p.1 * α)))
      (planeWave (waveVec (lam : ℂ) (t : ℂ) α) y) := by
  have hs : Summable fun p : ℤ × ℕ =>
      dco k p.1 p.2 y * ((lam : ℂ) ^ p.1.natAbs * (t : ℂ) ^ p.2 * cexp (I * p.1 * α)) :=
    Summable.of_norm_bounded (summable_termBound k ‖y‖ t lam)
      (fun p => norm_dco_term_le k ‖y‖ t lam α ht hlam y le_rfl p)
  have h1 := hs.hasSum.prod_fiberwise (g := fun m : ℤ => (lam : ℂ) ^ m.natAbs * cexp (I * m * α) * ang k m y t)
    (fun m => ((hasSum_dco k m y t).mul_left ((lam : ℂ) ^ m.natAbs * cexp (I * m * α))).congr_fun
      (fun i => by simp only; ring))
  rw [← h1.unique (hasSum_ang k y t lam α h)]
  exact hs.hasSum

/-! ### The bound at the optimal radii -/

private theorem factorial_mul_exp_le (n : ℕ) :
    (n ! : ℝ) * Real.exp ((n : ℝ) + 1) ≤ Real.exp 1 * ((n : ℝ) + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Real.exp 1 * ((n : ℝ) + 1) ^ (n + 2) ≤ ((n : ℝ) + 2) ^ (n + 2) := by
      have h2 := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 2) / (n + 1)) (by positivity)
      have h3 : 1 ≤ ((n : ℝ) + 2) * Real.log (((n : ℝ) + 2) / (n + 1)) := by
        have h5 : 1 - (((n : ℝ) + 2) / (n + 1))⁻¹ = 1 / (n + 2) := by
          field_simp
          ring
        rw [h5, div_le_iff₀ (by positivity)] at h2
        linarith
      have h4 : Real.exp 1 ≤ (((n : ℝ) + 2) / (n + 1)) ^ (n + 2) := by
        have h6 : 0 < (((n : ℝ) + 2) / (n + 1)) ^ (n + 2) := by positivity
        rw [← Real.exp_log h6, Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        exact h3
      rwa [div_pow, le_div_iff₀ (by positivity)] at h4
    have h5 : Real.exp ((n : ℝ) + 1 + 1) = Real.exp 1 * Real.exp ((n : ℝ) + 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Nat.factorial_succ]
    push_cast
    calc ((n : ℝ) + 1) * (n ! : ℝ) * Real.exp ((n : ℝ) + 1 + 1)
        = ((n : ℝ) + 1) * Real.exp 1 * ((n ! : ℝ) * Real.exp ((n : ℝ) + 1)) := by rw [h5]; ring
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * ((n : ℝ) + 1) ^ (n + 1)) := by gcongr
      _ = Real.exp 1 * (Real.exp 1 * ((n : ℝ) + 1) ^ (n + 2)) := by ring
      _ ≤ Real.exp 1 * ((n : ℝ) + 2) ^ (n + 2) := by gcongr
      _ = Real.exp 1 * ((n : ℝ) + 1 + 1) ^ (n + 1 + 1) := by
          have : (n : ℝ) + 1 + 1 = n + 2 := by ring
          rw [this]

private theorem sq_norm_dco_le (k : ℝ) (m : ℤ) (i : ℕ) (y : E3) (r : ℝ) (hr : 0 < r) (hy : ‖y‖ ≤ r) :
    ‖dco k m i y‖ ^ 2 * ((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ)) ≤
      Real.exp (k ^ 2 * r ^ 2) * (Real.exp 1 ^ 2 * (((i : ℝ) + 1) * (((i + 2 * m.natAbs : ℕ) : ℝ) + 1))) *
        (r ^ (i + m.natAbs)) ^ 2 := by
  set μ := m.natAbs with hμ
  have f1 := factorial_mul_exp_le i
  have f2 := factorial_mul_exp_le (i + 2 * μ)
  set N : ℝ := ((i + 2 * μ : ℕ) : ℝ) + 1 with hN
  set J : ℝ := (i : ℝ) + 1 with hJ
  have hN0 : 0 < N := by positivity
  have hN1 : 1 ≤ N := by rw [hN]; linarith [Nat.cast_nonneg (α := ℝ) (i + 2 * μ)]
  have hJ0 : 0 < J := by positivity
  have hR2 : (√(J * N) / r) ^ 2 = J * N / r ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]
  have h := norm_dco_le k m i y r (N / r) (√(J * N) / r) hy (by positivity) (by positivity)
  rw [← hμ] at h
  have hA : r * ((N / r + (√(J * N) / r) ^ 2 / (N / r)) / 2) + r / 2 * (k ^ 2 / (N / r)) ≤
      (N + J + k ^ 2 * r ^ 2) / 2 := by
    rw [hR2]
    have e1 : r * ((N / r + J * N / r ^ 2 / (N / r)) / 2) + r / 2 * (k ^ 2 / (N / r)) =
        (N + J + k ^ 2 * r ^ 2 / N) / 2 := by field_simp
    have e2 : k ^ 2 * r ^ 2 / N ≤ k ^ 2 * r ^ 2 := div_le_self (by positivity) hN1
    rw [e1]
    linarith
  have hD : ((N / r) ^ μ * (√(J * N) / r) ^ i) ^ 2 = J ^ i * N ^ (i + 2 * μ) / (r ^ (i + μ)) ^ 2 := by
    rw [mul_pow, ← pow_mul (√(J * N) / r), mul_comm i 2, pow_mul (√(J * N) / r), hR2, div_pow, div_pow, div_pow,
      mul_pow]
    field_simp
    ring
  have h2 : ‖dco k m i y‖ ^ 2 ≤ Real.exp N * Real.exp J * Real.exp (k ^ 2 * r ^ 2) /
      (J ^ i * N ^ (i + 2 * μ) / (r ^ (i + μ)) ^ 2) := by
    have h3 : ‖dco k m i y‖ ≤ Real.exp ((N + J + k ^ 2 * r ^ 2) / 2) / ((N / r) ^ μ * (√(J * N) / r) ^ i) :=
      h.trans (by gcongr)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
    rw [div_pow, hD, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring
  calc ‖dco k m i y‖ ^ 2 * ((i ! : ℝ) * ((i + 2 * μ)! : ℝ))
      ≤ Real.exp N * Real.exp J * Real.exp (k ^ 2 * r ^ 2) /
      (J ^ i * N ^ (i + 2 * μ) / (r ^ (i + μ)) ^ 2) * ((i ! : ℝ) * ((i + 2 * μ)! : ℝ)) := by gcongr
    _ = ((i ! : ℝ) * Real.exp J) * (((i + 2 * μ)! : ℝ) * Real.exp N) *
        (Real.exp (k ^ 2 * r ^ 2) * (r ^ (i + μ)) ^ 2 / (J ^ i * N ^ (i + 2 * μ))) := by field_simp
    _ ≤ (Real.exp 1 * J ^ (i + 1)) * (Real.exp 1 * N ^ (i + 2 * μ + 1)) *
        (Real.exp (k ^ 2 * r ^ 2) * (r ^ (i + μ)) ^ 2 / (J ^ i * N ^ (i + 2 * μ))) := by gcongr
    _ = _ := by
      rw [pow_succ J i, pow_succ N (i + 2 * μ)]
      field_simp

/-- The coefficients with respect to `modeAmp k b`. -/
private noncomputable def cco (k b : ℝ) (p : ℤ × ℕ) (y : E3) : ℂ :=
  dco k p.1 p.2 y / (betaLM b (deg p.1 p.2) p.1.natAbs : ℂ)

private theorem norm_cco_le (k b r : ℝ) (hb : 0 < b) (hr : 0 < r) (p : ℤ × ℕ) (y : E3) (hy : ‖y‖ ≤ r) :
    ‖cco k b p y‖ ≤ Real.exp (k ^ 2 * r ^ 2 / 2 + 1) *
      ((2 * ((p.2 + p.1.natAbs : ℕ) : ℝ) + 1) ^ 2 * (r / b) ^ (p.2 + p.1.natAbs)) := by
  obtain ⟨m, i⟩ := p
  have h := sq_norm_dco_le k m i y r hr hy
  simp only [cco, betaLM, deg]
  have e1 : i + m.natAbs - m.natAbs = i := by omega
  have e2 : i + m.natAbs + m.natAbs = i + 2 * m.natAbs := by omega
  rw [e1, e2]
  set μ := m.natAbs with hμ
  set l := i + μ with hl
  have hF : (0 : ℝ) < (((2 * l + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) := by
    have := i.factorial_pos
    have := (i + 2 * μ).factorial_pos
    exact_mod_cast (by positivity)
  have hbeta : ‖((b ^ l / √(((2 * l + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) : ℝ) : ℂ)‖ =
      b ^ l / √(((2 * l + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_div, hbeta]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, div_pow, Real.sq_sqrt hF.le]
  have hi : (i : ℝ) + 1 ≤ 2 * (l : ℝ) + 1 := by
    have : i ≤ 2 * l := by omega
    exact_mod_cast Nat.succ_le_succ this
  have hj : ((i + 2 * μ : ℕ) : ℝ) + 1 ≤ 2 * (l : ℝ) + 1 := by
    have : i + 2 * μ ≤ 2 * l := by omega
    exact_mod_cast Nat.succ_le_succ this
  have hexp : Real.exp (k ^ 2 * r ^ 2 / 2 + 1) ^ 2 = Real.exp (k ^ 2 * r ^ 2) * Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hl1 : 1 ≤ 2 * (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  calc ‖dco k m i y‖ ^ 2 / ((b ^ l) ^ 2 / (((2 * l + 1) * i ! * (i + 2 * μ)! : ℕ) : ℝ))
      = (‖dco k m i y‖ ^ 2 * ((i ! : ℝ) * ((i + 2 * μ)! : ℝ))) * ((2 * (l : ℝ) + 1) / (b ^ l) ^ 2) := by
        push_cast
        field_simp
    _ ≤ (Real.exp (k ^ 2 * r ^ 2) * (Real.exp 1 ^ 2 * (((i : ℝ) + 1) * (((i + 2 * μ : ℕ) : ℝ) + 1))) *
        (r ^ l) ^ 2) * ((2 * (l : ℝ) + 1) / (b ^ l) ^ 2) := by gcongr
    _ ≤ (Real.exp (k ^ 2 * r ^ 2) * (Real.exp 1 ^ 2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 1))) *
        (r ^ l) ^ 2) * ((2 * (l : ℝ) + 1) ^ 2 / (b ^ l) ^ 2) := by
        gcongr
        exact le_self_pow₀ hl1 two_ne_zero
    _ = _ := by
        rw [mul_pow, mul_pow, hexp, div_pow]
        field_simp

private theorem exists_geom_bound (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ σ K : ℝ, 0 ≤ σ ∧ σ < 1 ∧ 0 ≤ K ∧ ∀ l : ℕ, (2 * (l : ℝ) + 1) ^ 2 * ρ ^ l ≤ K * σ ^ l := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (ρ + 1) / 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hx0 : 0 ≤ ρ / σ := by positivity
  have hx1 : ρ / σ < 1 := by rw [div_lt_one hσ0, hσ]; linarith
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (by rwa [abs_of_nonneg hx0] : |ρ / σ| < 1)).bddAbove_range
  have hB' : ∀ l : ℕ, (l : ℝ) ^ 2 * (ρ / σ) ^ l ≤ B := fun l => hB ⟨l, rfl⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB' 0)
  refine ⟨σ, 8 * B + 2, hσ0.le, by rw [hσ]; linarith, by positivity, fun l => ?_⟩
  have e1 : ρ ^ l = (ρ / σ) ^ l * σ ^ l := by rw [← mul_pow, div_mul_cancel₀ _ hσ0.ne']
  rw [e1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e2 : (ρ / σ) ^ l ≤ 1 := pow_le_one₀ hx0 hx1.le
  have e3 : 0 ≤ (ρ / σ) ^ l := by positivity
  have e4 : (2 * (l : ℝ) + 1) ^ 2 ≤ 8 * (l : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg (2 * (l : ℝ) - 1)]
  calc (2 * (l : ℝ) + 1) ^ 2 * (ρ / σ) ^ l ≤ (8 * (l : ℝ) ^ 2 + 2) * (ρ / σ) ^ l := by gcongr
    _ = 8 * ((l : ℝ) ^ 2 * (ρ / σ) ^ l) + 2 * (ρ / σ) ^ l := by ring
    _ ≤ 8 * B + 2 := by linarith [hB' l]

/-! ### The operator -/

private theorem exists_functional (μ : Measure E3) [IsFiniteMeasure μ] (e : E3 → ℂ) (he : AEStronglyMeasurable e μ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ᵐ y ∂μ, ‖e y‖ ≤ B) :
    ∃ L : Lp ℂ 2 μ →L[ℂ] ℂ, (∀ f : Lp ℂ 2 μ, L f = ∫ y, e y * f y ∂μ) ∧
      ‖L‖ ≤ (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * B := by
  have hs : AEStronglyMeasurable (fun y => (starRingEnd ℂ) (e y)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable he
  have hsb : ∀ᵐ y ∂μ, ‖(starRingEnd ℂ) (e y)‖ ≤ B := by
    filter_upwards [hb] with y hy
    rwa [RCLike.norm_conj]
  have hm : MemLp (fun y => (starRingEnd ℂ) (e y)) 2 μ := MemLp.of_bound hs B hsb
  refine ⟨innerSL ℂ (hm.toLp _), fun f => ?_, ?_⟩
  · rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
    simp [mul_comm]
  · rw [innerSL_apply_norm]
    refine Lp.norm_le_of_ae_bound hB ?_
    filter_upwards [hm.coeFn_toLp, hsb] with y hy h2
    rwa [hy]

private theorem exists_lp_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℤ × ℕ → E →L[ℂ] ℂ) (h : Summable fun p => ‖L p‖) :
    ∃ C : E →L[ℂ] HarmSeq, ∀ f p, C f p = L p f := by
  let T : ℤ × ℕ → E →L[ℂ] HarmSeq := fun p => (L p).smulRight (lp.single 2 p (1 : ℂ))
  have hT : Summable T := by
    refine Summable.of_norm_bounded h fun p => le_of_eq ?_
    simp only [T]
    rw [ContinuousLinearMap.norm_smulRight_apply, lp.norm_single (by norm_num), norm_one, mul_one]
  refine ⟨∑' p, T p, fun f p => ?_⟩
  have h1 := (lp.evalCLM ℂ (fun _ : ℤ × ℕ => ℂ) 2 p).hasSum
    ((ContinuousLinearMap.apply ℂ HarmSeq f).hasSum hT.hasSum)
  have h2 : ∀ p', (lp.evalCLM ℂ (fun _ : ℤ × ℕ => ℂ) 2 p) ((ContinuousLinearMap.apply ℂ HarmSeq f) (T p')) =
      if p' = p then L p f else 0 := by
    intro p'
    show (L p' f • lp.single 2 p' (1 : ℂ) : HarmSeq) p = _
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
    by_cases hp : p' = p
    · subst hp
      simp
    · simp [hp, Pi.single_apply, Ne.symm hp]
  simp only [h2] at h1
  exact h1.unique (hasSum_ite_eq p _)

/-- A family with a summable bound may be integrated against an integrable function. -/
private theorem hasSum_integral_mul {X : Type*} [MeasurableSpace X] (ν : Measure X) (g : X → ℂ) (hg : Integrable g ν)
    (F : ℤ × ℕ → X → ℂ) (hF : ∀ p, AEStronglyMeasurable (F p) ν) (s : X → ℂ) (B : ℤ × ℕ → ℝ) (hB : Summable B)
    (hb : ∀ p, ∀ᵐ x ∂ν, g x ≠ 0 → ‖F p x‖ ≤ B p) (hs : ∀ᵐ x ∂ν, g x ≠ 0 → HasSum (fun p => F p x) (s x)) :
    HasSum (fun p => ∫ x, g x * F p x ∂ν) (∫ x, g x * s x ∂ν) := by
  refine hasSum_integral_of_dominated_convergence (fun p x => ‖g x‖ * B p)
    (fun p => hg.aestronglyMeasurable.mul (hF p)) (fun p => ?_)
    (Filter.Eventually.of_forall fun x => hB.mul_left _) ?_ ?_
  · filter_upwards [hb p] with x hx
    rw [norm_mul]
    by_cases h0 : g x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hx h0) (norm_nonneg _)
  · simp only [tsum_mul_left]
    exact hg.norm.mul_const _
  · filter_upwards [hs] with x hx
    by_cases h0 : g x = 0
    · simp only [h0, zero_mul]
      exact hasSum_zero
    · exact (hx h0).mul_left _

private theorem norm_integral_mul_le (g F : E3 → ℂ) (hg : Integrable g) (B : ℝ)
    (hb : ∀ x, g x ≠ 0 → ‖F x‖ ≤ B) : ‖∫ x, g x * F x‖ ≤ (∫ x, ‖g x‖) * B := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  by_cases h0 : g x = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (hb x h0) (norm_nonneg _)

private theorem waveVec_sq (k t lam α : ℝ) (h : lam ^ 2 = t ^ 2 + k ^ 2) :
    ∑ i, waveVec (lam : ℂ) (t : ℂ) α i ^ 2 = ((-k ^ 2 : ℝ) : ℂ) := by
  have h1 : (lam : ℂ) ^ 2 = (t : ℂ) ^ 2 + (k : ℂ) ^ 2 := by exact_mod_cast h
  have h2 : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq α
  rw [Fin.sum_univ_three]
  simp only [waveVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast at h2 ⊢
  linear_combination (lam : ℂ) ^ 2 * I ^ 2 * h2 + (lam : ℂ) ^ 2 * I_sq - h1

/-- Currents on a finite measure in the closed ball of radius `a < b`, also with a polynomial factor in the wave vector. -/
theorem exists_mode_coefficients (k a b : ℝ) (hab : a < b) (hb : 0 < b) (μ : Measure E3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (q : MvPolynomial (Fin 3) ℂ) :
    ∃ C : Lp ℂ 2 μ →L[ℂ] HarmSeq, ∀ (f : Lp ℂ 2 μ) (t α : ℝ), 0 < t →
      HasSum (fun p : ℤ × ℕ => C f p * modeAmp k b p.1 p.2 t α)
        (MvPolynomial.eval (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α) q *
          ∫ y, planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α) y * f y ∂μ) := by
  set a' := max a 0 with ha'
  have hab' : a' < b := max_lt hab hb
  have ha0 : 0 ≤ a' := le_max_right _ _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (b - a') / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = a' + ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := by linarith
  have hr0 : 0 < r := by linarith
  have hrb : r < b := by linarith
  have hμa : ∀ᵐ y ∂μ, ‖y‖ ≤ a' := by
    have h1 : ∀ᵐ y ∂μ, y ∉ (Metric.closedBall (0 : E3) a)ᶜ := measure_eq_zero_iff_ae_notMem.mp hμ
    filter_upwards [h1] with y hy
    rw [Set.notMem_compl_iff, mem_closedBall_zero_iff] at hy
    exact hy.trans (le_max_left _ _)
  -- the polynomial factor as a convolution
  obtain ⟨η, h1, h2, h3⟩ := exists_polynomial_bump (-k ^ 2) ε hε0 q
  have hηc : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ε) ((subset_tsupport _).trans h2)
  have hηi : Integrable η := h1.continuous.integrable_of_hasCompactSupport hηc
  have hball : ∀ y z : E3, ‖y‖ ≤ a' → η z ≠ 0 → ‖y - z‖ ≤ r := by
    intro y z hy hz
    have h4 : z ∈ Metric.closedBall (0 : E3) ε := h2 (subset_tsupport _ hz)
    rw [mem_closedBall_zero_iff] at h4
    rw [hr]
    exact (norm_sub_le y z).trans (add_le_add hy h4)
  -- the coefficients and their bounds
  obtain ⟨σ, K, hσ0, hσ1, hK0, hK⟩ := exists_geom_bound (r / b) (by positivity) ((div_lt_one hb).mpr hrb)
  have hcont : ∀ p, Continuous (cco k b p) := fun p => (continuous_dco k p.1 p.2).div_const _
  let B : ℤ × ℕ → ℝ := fun p => Real.exp (k ^ 2 * r ^ 2 / 2 + 1) * (K * (σ ^ p.1.natAbs * σ ^ p.2))
  have hBs : Summable B := ((summable_geom_deg σ hσ0 hσ1).mul_left K).mul_left _
  have hB0 : ∀ p, 0 ≤ B p := fun p => by positivity
  have hcb : ∀ p y, ‖y‖ ≤ r → ‖cco k b p y‖ ≤ B p := by
    intro p y hy
    refine (norm_cco_le k b r hb hr0 p y hy).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (hK (p.2 + p.1.natAbs)).trans (le_of_eq ?_)
    rw [pow_add, mul_comm (σ ^ p.2)]
  let e : ℤ × ℕ → E3 → ℂ := fun p y => ∫ z, η z * cco k b p (y - z)
  have hem : ∀ p, AEStronglyMeasurable (e p) μ := by
    intro p
    have h4 : Continuous (Function.uncurry fun (y z : E3) => η z * cco k b p (y - z)) :=
      (h1.continuous.comp continuous_snd).mul ((hcont p).comp (continuous_fst.sub continuous_snd))
    exact (h4.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  have hI0 : 0 ≤ ∫ z, ‖η z‖ := integral_nonneg fun z => norm_nonneg _
  have heb : ∀ p y, ‖y‖ ≤ a' → ‖e p y‖ ≤ (∫ z, ‖η z‖) * B p := fun p y hy =>
    norm_integral_mul_le η _ hηi _ fun z hz => hcb p _ (hball y z hy hz)
  -- the operator
  choose L hL hLn using fun p => exists_functional μ (e p) (hem p) ((∫ z, ‖η z‖) * B p) (mul_nonneg hI0 (hB0 p))
    (by filter_upwards [hμa] with y hy using heb p y hy)
  have hLs : Summable fun p => ‖L p‖ :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hLn ((hBs.mul_left _).mul_left _)
  obtain ⟨C, hC⟩ := exists_lp_operator L hLs
  refine ⟨C, fun f t α ht => ?_⟩
  -- the expansion
  have hlam : √(t ^ 2 + k ^ 2) ^ 2 = t ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hlam0 : 0 < √(t ^ 2 + k ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ (p : ℤ × ℕ) (y : E3), cco k b p y * modeAmp k b p.1 p.2 t α =
      dco k p.1 p.2 y * (((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ p.1.natAbs * (t : ℂ) ^ p.2 * cexp (I * p.1 * α)) := by
    intro p y
    have h4 : (betaLM b (deg p.1 p.2) p.1.natAbs : ℂ) ≠ 0 := by
      have h5 : (0 : ℝ) < (((2 * deg p.1 p.2 + 1) * (deg p.1 p.2 - p.1.natAbs)! *
          (deg p.1 p.2 + p.1.natAbs)! : ℕ) : ℝ) := by
        have := (deg p.1 p.2 - p.1.natAbs).factorial_pos
        have := (deg p.1 p.2 + p.1.natAbs).factorial_pos
        exact_mod_cast (by positivity)
      have h6 : 0 < betaLM b (deg p.1 p.2) p.1.natAbs := by
        unfold betaLM
        exact div_pos (pow_pos hb _) (Real.sqrt_pos.mpr h5)
      exact_mod_cast h6.ne'
    unfold cco modeAmp
    rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_pow]
    field_simp
  generalize √(t ^ 2 + k ^ 2) = lam at hlam hlam0 hterm ⊢
  have hw := waveVec_sq k t lam α hlam
  set w := waveVec (lam : ℂ) (t : ℂ) α with hwdef
  have s0 : ∀ (p : ℤ × ℕ) (y : E3), e p y * modeAmp k b p.1 p.2 t α =
      ∫ z, η z * (cco k b p (y - z) * modeAmp k b p.1 p.2 t α) := by
    intro p y
    simp only [e, ← mul_assoc]
    rw [integral_mul_const]
  have s1 : ∀ y : E3, ‖y‖ ≤ a' →
      HasSum (fun p : ℤ × ℕ => e p y * modeAmp k b p.1 p.2 t α) (MvPolynomial.eval w q * planeWave w y) := by
    intro y hy
    have h4 := hasSum_integral_mul volume η hηi (fun p z => cco k b p (y - z) * modeAmp k b p.1 p.2 t α)
      (fun p => (((hcont p).comp (continuous_const.sub continuous_id)).mul continuous_const).aestronglyMeasurable)
      (fun z => planeWave w (y - z)) (termBound k r t lam) (summable_termBound k r t lam)
      (fun p => Filter.Eventually.of_forall fun z hz => by
        rw [hterm]
        exact norm_dco_term_le k r t lam α ht hlam0 _ (hball y z hy hz) p)
      (Filter.Eventually.of_forall fun z _ => by
        simp only [hterm]
        exact hasSum_planeWave k t lam α ht hlam0 hlam (y - z))
    rw [h3 w hw y] at h4
    simpa only [s0] using h4
  have s2 : ∀ (p : ℤ × ℕ) (y : E3), ‖y‖ ≤ a' →
      ‖e p y * modeAmp k b p.1 p.2 t α‖ ≤ (∫ z, ‖η z‖) * termBound k r t lam p := by
    intro p y hy
    rw [s0]
    refine norm_integral_mul_le η _ hηi _ fun z hz => ?_
    rw [hterm]
    exact norm_dco_term_le k r t lam α ht hlam0 _ (hball y z hy hz) p
  have hfi : Integrable (fun y => f y) μ := (Lp.memLp f).integrable one_le_two
  have s3 := hasSum_integral_mul μ (fun y => f y) hfi (fun p y => e p y * modeAmp k b p.1 p.2 t α)
    (fun p => (hem p).mul_const _) (fun y => MvPolynomial.eval w q * planeWave w y)
    (fun p => (∫ z, ‖η z‖) * termBound k r t lam p) ((summable_termBound k r t lam).mul_left _)
    (fun p => by filter_upwards [hμa] with y hy using fun _ => s2 p y hy)
    (by filter_upwards [hμa] with y hy using fun _ => s1 y hy)
  have s4 : ∀ p : ℤ × ℕ, C f p * modeAmp k b p.1 p.2 t α = ∫ y, f y * (e p y * modeAmp k b p.1 p.2 t α) ∂μ := by
    intro p
    rw [hC, hL, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  have s5 : MvPolynomial.eval w q * ∫ y, planeWave w y * f y ∂μ =
      ∫ y, f y * (MvPolynomial.eval w q * planeWave w y) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [s5]
  simpa only [s4] using s3

end MaxwellCapacity
