/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.SphereInt
public import MaxwellCapacity.Kernels.KernelBasics

/-! The imaginary part of the dyadic kernel is a superposition of transverse plane waves over the unit sphere. -/

@[expose] public section

open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate InnerProductSpace Nat

namespace MaxwellCapacity

namespace SphereKernel

/-! ### Second derivatives -/

theorem hessian_congr {f g : Space3 → ℂ} {z : Space3} (h : f =ᶠ[𝓝 z] g) : hessian f z = hessian g z := by
  ext i j
  have h1 := h.fderiv (𝕜 := ℝ)
  have h2 : (fun w => fderiv ℝ f w (EuclideanSpace.single j 1)) =ᶠ[𝓝 z] fun w => fderiv ℝ g w (EuclideanSpace.single j 1) := by
    filter_upwards [h1] with w hw
    rw [hw]
  change fderiv ℝ (fun w => fderiv ℝ f w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [h2.fderiv_eq]
  rfl

theorem hessian_sub {f g : Space3 → ℂ} {z : Space3} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    hessian (fun w => f w - g w) z = hessian f z - hessian g z := by
  ext i j
  have hev : ∀ {f : Space3 → ℂ}, ContDiffAt ℝ 2 f z → ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := fun h => by
    filter_upwards [h.eventually (by simp)] with w hw
    exact hw.differentiableAt (by simp)
  have h2 : (fun w => fderiv ℝ (fun w => f w - g w) w (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
      fun w => fderiv ℝ f w (EuclideanSpace.single j 1) - fderiv ℝ g w (EuclideanSpace.single j 1) := by
    filter_upwards [hev hf, hev hg] with w hw1 hw2
    rw [fderiv_fun_sub hw1 hw2]
    rfl
  have h3 : ∀ {f : Space3 → ℂ}, ContDiffAt ℝ 2 f z → DifferentiableAt ℝ (fun w => fderiv ℝ f w (EuclideanSpace.single j 1)) z := fun h =>
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun w => fderiv ℝ (fun w => f w - g w) w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [h2.fderiv_eq, fderiv_fun_sub (h3 hf) (h3 hg)]
  rfl

theorem hessian_conj (f : Space3 → ℂ) (z : Space3) (i j : Fin 3) : hessian (fun w => conj (f w)) z i j = conj (hessian f z i j) := by
  have h1 : ∀ (f : Space3 → ℂ) (w e : Space3), fderiv ℝ (fun w => conj (f w)) w e = conj (fderiv ℝ f w e) := fun f w e => by
    have h := Complex.conjCLE.comp_fderiv (f := f) (x := w)
    exact congrArg (fun L : Space3 →L[ℝ] ℂ => L e) h
  change fderiv ℝ (fun w => fderiv ℝ (fun w => conj (f w)) w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [show (fun w => fderiv ℝ (fun w => conj (f w)) w (EuclideanSpace.single j 1)) = fun w => conj (fderiv ℝ f w (EuclideanSpace.single j 1))
    from funext fun w => h1 f w _, h1]
  rfl

theorem hessian_const_mul (c : ℂ) {f : Space3 → ℂ} {z : Space3} (hf : ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    hessian (fun w => c * f w) z i j = c * hessian f z i j := by
  have h2 : (fun w => fderiv ℝ (fun w => c * f w) w (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
      fun w => c * fderiv ℝ f w (EuclideanSpace.single j 1) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    rw [fderiv_const_mul (hw.differentiableAt (by simp))]
    rfl
  have h3 : DifferentiableAt ℝ (fun w => fderiv ℝ f w (EuclideanSpace.single j 1)) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun w => fderiv ℝ (fun w => c * f w) w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [h2.fderiv_eq, fderiv_const_mul h3]
  rfl

/-! ### Superpositions of plane waves over the sphere -/

/-- `Σ_i ω_i z_i` for a point of the sphere. -/
noncomputable def dotR (ω : Metric.sphere (0 : E3) 1) (z : Space3) : ℝ := ∑ i, (ω : E3) i * z i

/-- `∫ h(ω) e^{ikω·z} dσ(ω)`. -/
noncomputable def superpose (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (z : Space3) : ℂ :=
  ∫ ω, h ω * cexp (I * k * (dotR ω z : ℂ)) ∂sphereMeasure

private theorem continuous_coord (i : Fin 3) : Continuous fun ω : Metric.sphere (0 : E3) 1 => (ω : E3) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

private theorem continuous_dotR (z : Space3) : Continuous fun ω => dotR ω z :=
  continuous_finsetSum _ fun i _ => (continuous_coord i).mul continuous_const

private noncomputable def dotL (ω : Metric.sphere (0 : E3) 1) : Space3 →L[ℝ] ℝ := ∑ i, (ω : E3) i • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)

private theorem dotL_apply (ω : Metric.sphere (0 : E3) 1) (z : Space3) : dotL ω z = dotR ω z := by
  simp only [dotL, dotR, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

private theorem continuous_dotL : Continuous dotL :=
  continuous_finsetSum _ fun i _ => (continuous_coord i).smul continuous_const

private theorem continuous_dotC (k : ℝ) : Continuous fun ω => (I * (k : ℂ)) • (Complex.ofRealCLM.comp (dotL ω)) := by
  have h : Continuous fun ω => Complex.ofRealCLM.comp (dotL ω) :=
    ((ContinuousLinearMap.compL ℝ Space3 ℝ ℂ) Complex.ofRealCLM).continuous.comp continuous_dotL
  exact h.const_smul (I * (k : ℂ))

private theorem norm_wave (k s : ℝ) : ‖cexp (I * k * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem integrable_cont {F : Type*} [NormedAddCommGroup F] {h : Metric.sphere (0 : E3) 1 → F} (hh : Continuous h) :
    Integrable h sphereMeasure := by
  obtain ⟨K, hK⟩ := (isCompact_range hh).isBounded.exists_norm_le
  exact Integrable.of_bound hh.aestronglyMeasurable K (Eventually.of_forall fun ω => hK _ (mem_range_self ω))

private theorem hasFDerivAt_superpose (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (hh : Continuous h) (z : Space3) :
    HasFDerivAt (superpose k h) (∫ ω, (h ω * cexp (I * k * (dotR ω z : ℂ))) • ((I * (k : ℂ)) • (Complex.ofRealCLM.comp (dotL ω))) ∂sphereMeasure) z := by
  obtain ⟨K, hK⟩ := (isCompact_range (hh.norm.mul (continuous_dotL.norm.const_mul |k|))).isBounded.exists_norm_le
  have hF : ∀ z : Space3, Continuous fun ω => h ω * cexp (I * k * (dotR ω z : ℂ)) := fun z =>
    hh.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dotR z))))
  have hL := continuous_dotC k
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun z ω => h ω * cexp (I * k * (dotR ω z : ℂ)))
    (F' := fun z ω => (h ω * cexp (I * k * (dotR ω z : ℂ))) • ((I * (k : ℂ)) • (Complex.ofRealCLM.comp (dotL ω))))
    (s := univ) (bound := fun ω => ‖h ω‖ * (|k| * ‖dotL ω‖)) univ_mem (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    (integrable_cont (hF z)) ((hF z).smul hL).aestronglyMeasurable (Eventually.of_forall fun ω z _ => ?_)
    (integrable_cont (hh.norm.mul (continuous_dotL.norm.const_mul |k|))) (Eventually.of_forall fun ω z _ => ?_)
  · rw [norm_smul, norm_mul, norm_wave, mul_one, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
  · have h1 : HasFDerivAt (fun z : Space3 => ((dotR ω z : ℝ) : ℂ)) (Complex.ofRealCLM.comp (dotL ω)) z := by
      have h2 := (Complex.ofRealCLM.comp (dotL ω)).hasFDerivAt (x := z)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change ((dotR ω w : ℝ) : ℂ) = ((dotL ω w : ℝ) : ℂ)
      rw [dotL_apply]
    have h3 := ((h1.const_mul (I * (k : ℂ))).cexp).const_mul (h ω)
    refine h3.congr_fderiv ?_
    rw [smul_smul]

private theorem dotL_single (ω : Metric.sphere (0 : E3) 1) (j : Fin 3) : dotL ω (EuclideanSpace.single j 1) = (ω : E3) j := by
  rw [dotL_apply, dotR, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

private theorem fderiv_superpose (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (hh : Continuous h) (z : Space3) (j : Fin 3) :
    fderiv ℝ (superpose k h) z (EuclideanSpace.single j 1) = superpose k (fun ω => h ω * (I * k * ((ω : E3) j : ℂ))) z := by
  have hL : Continuous fun ω => (h ω * cexp (I * k * (dotR ω z : ℂ))) • ((I * (k : ℂ)) • (Complex.ofRealCLM.comp (dotL ω))) :=
    (hh.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dotR z))))).smul
      (continuous_dotC k)
  rw [(hasFDerivAt_superpose k h hh z).fderiv, ContinuousLinearMap.integral_apply (integrable_cont hL)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change h ω * cexp (I * k * (dotR ω z : ℂ)) * (I * k * ((dotL ω (EuclideanSpace.single j 1) : ℝ) : ℂ)) = _
  rw [dotL_single]
  ring

/-- The second derivatives of a superposition. -/
theorem hessian_superpose (k : ℝ) (z : Space3) (i j : Fin 3) :
    hessian (superpose k fun _ => 1) z i j = -(k : ℂ) ^ 2 * superpose k (fun ω => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z := by
  have hj : Continuous fun ω : Metric.sphere (0 : E3) 1 => (1 : ℂ) * (I * k * ((ω : E3) j : ℂ)) :=
    continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_coord j)))
  change fderiv ℝ (fun w => fderiv ℝ (superpose k fun _ => 1) w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  rw [show (fun w => fderiv ℝ (superpose k fun _ => 1) w (EuclideanSpace.single j 1)) =
    superpose k (fun ω => 1 * (I * k * ((ω : E3) j : ℂ))) from funext fun w => fderiv_superpose k _ continuous_const w j,
    fderiv_superpose k _ hj z i,
    superpose, superpose, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  linear_combination (k : ℂ) ^ 2 * ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ) * cexp (I * k * (dotR ω z : ℂ)) * I_sq

private theorem contDiffAt_superpose (k : ℝ) (z : Space3) : ContDiffAt ℝ 2 (superpose k fun _ => 1) z := by
  have hd : ∀ (h : Metric.sphere (0 : E3) 1 → ℂ), Continuous h → Differentiable ℝ (superpose k h) := fun h hh w =>
    (hasFDerivAt_superpose k h hh w).differentiableAt
  have hcoord : ∀ j : Fin 3, Continuous fun ω : Metric.sphere (0 : E3) 1 => (I * k * ((ω : E3) j : ℂ)) := fun j =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_coord j))
  have hbasis : ∀ (h : Metric.sphere (0 : E3) 1 → ℂ) (hh : Continuous h), fderiv ℝ (superpose k h) =
      fun w => ∑ j, superpose k (fun ω => h ω * (I * k * ((ω : E3) j : ℂ))) w • (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ)) := by
    intro h hh
    funext w
    ext v
    have h1 : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, fderiv_superpose k h hh]
    change ((v j : ℝ)) • _ = _ * ((v j : ℝ) : ℂ)
    rw [Complex.real_smul, mul_comm]
  have hone : ∀ (h : Metric.sphere (0 : E3) 1 → ℂ), Continuous h → ContDiff ℝ 1 (superpose k h) := by
    intro h hh
    refine contDiff_one_iff_fderiv.2 ⟨hd h hh, ?_⟩
    rw [hbasis h hh]
    exact continuous_finsetSum _ fun j _ => (hd _ (hh.mul (hcoord j))).continuous.smul continuous_const
  refine ContDiff.contDiffAt ?_
  refine (contDiff_succ_iff_fderiv (n := 1)).2 ⟨hd _ continuous_const, by simp, ?_⟩
  rw [hbasis _ continuous_const]
  exact ContDiff.sum fun j _ => (hone _ (continuous_const.mul (hcoord j))).smul contDiff_const

/-! ### The imaginary part of the Green function -/

private theorem superpose_one (k : ℝ) (z : Space3) : superpose k (fun _ => 1) z * (k * ‖z‖) = Complex.sin (k * ‖z‖) := by
  have h1 : superpose k (fun _ => 1) z = ∫ θ : Metric.sphere (0 : E3) 1, planeWave (fun i => I * k * (z i : ℂ)) (θ : E3) ∂sphereMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change 1 * cexp (I * k * (dotR ω z : ℂ)) = planeWave _ _
    rw [one_mul, planeWave, cdot, dotR]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (I * k * (z i : ℂ)) ^ 2 = -((k : ℂ) * ‖z‖) ^ 2 := by
    have h3 : ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ i, (z i : ℂ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      push_cast
      rfl
    push_cast at h3
    rw [mul_pow, h3, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (k : ℂ) ^ 2 * (z i : ℂ) ^ 2 * I_sq
  rw [h1, integral_sphere_planeWave, h2, ← tsum_mul_right, ← (Complex.hasSum_sin _).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [neg_pow, ← pow_mul, pow_succ]
  ring

/-- `G - conj G` is a superposition of plane waves. -/
theorem green_sub_conj (k : ℝ) (hk : 0 < k) {z : Space3} (hz : z ≠ 0) :
    green k z - conj (green k z) = 2 * I * (k / (4 * Real.pi)) * superpose k (fun _ => 1) z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : superpose k (fun _ => 1) z = Complex.sin (k * ‖z‖) / (k * ‖z‖) := by
    rw [← superpose_one k z, mul_div_assoc, div_self (mul_ne_zero hk' hn), mul_one]
  have h2 : conj (green k z) = cexp (-(I * k * ‖z‖)) / ‖z‖ / (4 * Real.pi) := by
    rw [green, outgoing, map_div₀, map_div₀, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, map_ofNat]
  rw [h1, h2, green, outgoing, Complex.sin]
  have e1 : cexp (-(↑k * ↑‖z‖) * I) = cexp (-(I * k * ‖z‖)) := by
    congr 1
    ring
  have e2 : cexp (↑k * ↑‖z‖ * I) = cexp (I * k * ‖z‖) := by
    congr 1
    ring
  rw [e1, e2]
  field_simp
  linear_combination (cexp (I * k * ‖z‖) - cexp (-(I * k * ‖z‖))) * I_sq

private theorem conj_green_zero (z : Space3) : conj (green 0 z) = green 0 z := by
  have h4 : conj (4 : ℂ) = 4 := Complex.conj_eq_iff_real.2 ⟨4, by norm_num⟩
  rw [green, outgoing]
  simp [h4]

/-- The imaginary part of the regular dyadic kernel away from the origin. -/
theorem dyadicRegular_sub_conj (k : ℝ) (hk : 0 < k) {z : Space3} (hz : z ≠ 0) (i j : Fin 3) :
    dyadicRegular k z i j - conj (dyadicRegular k z i j) = 2 * I * (k / (4 * Real.pi)) *
      superpose k (fun ω => (if i = j then 1 else 0) - ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hC : ∀ k : ℝ, ContDiffAt ℝ 2 (green k) z := fun k => (KernelBasics.green_contDiffAt k hz).of_le (by norm_cast)
  have hCc : ContDiffAt ℝ 2 (fun w => conj (green k w)) z := Complex.conjCLE.contDiff.contDiffAt.comp z (hC k)
  have h1 : hessian (fun w => green k w - conj (green k w)) z i j =
      2 * I * (k / (4 * Real.pi)) * (-(k : ℂ) ^ 2 * superpose k (fun ω => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z) := by
    have h2 : (fun w => green k w - conj (green k w)) =ᶠ[𝓝 z] fun w => 2 * I * (k / (4 * Real.pi)) * superpose k (fun _ => 1) w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact green_sub_conj k hk hw
    rw [hessian_congr h2, hessian_const_mul _ (contDiffAt_superpose k z), hessian_superpose]
  have h3 : hessian (green 0) z i j = conj (hessian (green 0) z i j) := by
    rw [← hessian_conj]
    simp only [conj_green_zero]
  have h4 : hessian (green k) z i j - conj (hessian (green k) z i j) =
      2 * I * (k / (4 * Real.pi)) * (-(k : ℂ) ^ 2 * superpose k (fun ω => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z) := by
    rw [← h1, hessian_sub (hC k) hCc, Matrix.sub_apply, hessian_conj]
  have h5 : superpose k (fun ω => (if i = j then 1 else 0) - ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z =
      (if i = j then 1 else 0) * superpose k (fun _ => 1) z - superpose k (fun ω => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z := by
    have hw : Continuous fun ω => cexp (I * k * (dotR ω z : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dotR z)))
    have hij : Continuous fun ω : Metric.sphere (0 : E3) 1 => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_coord i)).mul (Complex.continuous_ofReal.comp (continuous_coord j))
    have i1 : Integrable (fun ω => (if i = j then (1 : ℂ) else 0) * (1 * cexp (I * k * (dotR ω z : ℂ)))) sphereMeasure :=
      integrable_cont (continuous_const.mul (continuous_const.mul hw))
    have i2 : Integrable (fun ω : Metric.sphere (0 : E3) 1 => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ) * cexp (I * k * (dotR ω z : ℂ))) sphereMeasure :=
      integrable_cont (hij.mul hw)
    rw [superpose, superpose, superpose, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    ring
  have h6 : dyadicRegular k z i j = green k z * (if i = j then 1 else 0) + ((k : ℂ) ^ 2)⁻¹ * (hessian (green k) z i j - hessian (green 0) z i j) := by
    rw [dyadicRegular, hessian_sub (hC k) (hC 0), Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply,
      smul_eq_mul, smul_eq_mul]
  have h7 := green_sub_conj k hk hz
  rw [h5, h6]
  simp only [map_add, map_mul, map_sub, map_inv₀, map_pow, Complex.conj_ofReal, ← h3]
  have h8 : conj (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by split_ifs <;> simp
  rw [h8]
  have h9 : ((k : ℂ) ^ 2)⁻¹ * (k : ℂ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hk')
  linear_combination (if i = j then (1 : ℂ) else 0) * h7 + ((k : ℂ) ^ 2)⁻¹ * h4 -
    2 * I * (k / (4 * Real.pi)) * superpose k (fun ω => ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)) z * h9

theorem continuous_superpose (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (hh : Continuous h) : Continuous (superpose k h) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_superpose k h hh z).continuousAt

theorem norm_superpose_le (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (K : ℝ) (hK : ∀ ω, ‖h ω‖ ≤ K) (z : Space3) : ‖superpose k h z‖ ≤ K := by
  refine (norm_integral_le_of_norm_le_const (C := K) (Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_wave, mul_one]
    exact hK ω
  · simp

/-- The kernel of a superposition splits into waves at the two points. -/
theorem superpose_eq_integral (k : ℝ) (h : Metric.sphere (0 : E3) 1 → ℂ) (x y : Space3) :
    superpose k h (x - y) = ∫ ω, h ω * (conj (planeWave (fun i => -(I * k * ((ω : E3) i : ℂ))) x) *
      planeWave (fun i => -(I * k * ((ω : E3) i : ℂ))) y) ∂sphereMeasure := by
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change h ω * cexp (I * k * (dotR ω (x - y) : ℂ)) = h ω * (conj (cexp (cdot (fun i => -(I * k * ((ω : E3) i : ℂ))) x)) *
    cexp (cdot (fun i => -(I * k * ((ω : E3) i : ℂ))) y))
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  rw [cdot, cdot, map_sum, ← Finset.sum_add_distrib, dotR]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, PiLp.sub_apply]
  push_cast
  ring

end SphereKernel

end MaxwellCapacity
