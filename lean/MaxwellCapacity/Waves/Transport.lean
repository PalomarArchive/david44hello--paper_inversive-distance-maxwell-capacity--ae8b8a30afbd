/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelBasics
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! Transport of square-integrable functions, vectors and the two kernels by rigid motions. -/

@[expose] public section

open MeasureTheory Complex Set
open scoped ENNReal InnerProductSpace Pointwise

namespace MaxwellCapacity
namespace Transport

/-! ### Unitary maps between spaces of square-integrable functions -/

section
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- Composition with a measure preserving equivalence. -/
noncomputable def moveLp {μ ν : Measure Space3} (e : Space3 ≃ᵐ Space3) (h : MeasurePreserving e μ ν) :
    Lp F 2 ν ≃ₗᵢ[ℂ] Lp F 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e h) (by
    intro f
    have h' : MeasurePreserving e.symm ν μ := h.symm e
    refine ⟨Lp.compMeasurePreserving e.symm h' f, ?_⟩
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm h' f) h,
      h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f h')] with x h1 h2
    change Lp.compMeasurePreserving e h _ x = _
    rw [h1, Function.comp_apply, h2, Function.comp_apply, e.symm_apply_apply])

theorem moveLp_coe {μ ν : Measure Space3} (e : Space3 ≃ᵐ Space3) (h : MeasurePreserving e μ ν) (g : Lp F 2 ν) :
    moveLp e h g =ᵐ[μ] fun x => g (e x) := Lp.coeFn_compMeasurePreserving g h

noncomputable def postLp (μ : Measure Space3) (R : F ≃ₗᵢ[ℂ] F') : Lp F 2 μ →L[ℂ] Lp F' 2 μ :=
  (R.toContinuousLinearEquiv : F →L[ℂ] F').compLpL 2 μ

private theorem postLp_coe (μ : Measure Space3) (R : F ≃ₗᵢ[ℂ] F') (g : Lp F 2 μ) : postLp μ R g =ᵐ[μ] fun x => R (g x) :=
  ContinuousLinearMap.coeFn_compLpL _ g

/-- Composition with a unitary map of the values. -/
noncomputable def mapLp (μ : Measure Space3) (R : F ≃ₗᵢ[ℂ] F') : Lp F 2 μ ≃ₗᵢ[ℂ] Lp F' 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (postLp μ R).toLinearMap
      norm_map' := fun g => by
        refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
        · filter_upwards [postLp_coe μ R g] with x hx
          change ‖postLp μ R g x‖ ≤ _
          rw [hx, R.norm_map]
        · filter_upwards [postLp_coe μ R g] with x hx
          change _ ≤ ‖postLp μ R g x‖
          rw [hx, R.norm_map] }
    (by
      intro f
      refine ⟨postLp μ R.symm f, ?_⟩
      refine Lp.ext ?_
      filter_upwards [postLp_coe μ R (postLp μ R.symm f), postLp_coe μ R.symm f] with x h1 h2
      change postLp μ R _ x = _
      rw [h1, h2, R.apply_symm_apply])

theorem mapLp_coe (μ : Measure Space3) (R : F ≃ₗᵢ[ℂ] F') (g : Lp F 2 μ) : mapLp μ R g =ᵐ[μ] fun x => R (g x) :=
  postLp_coe μ R g

end

/-- Operators that are intertwined by unitary maps have the same singular numbers. -/
theorem snum_conj {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F'] (J : E ≃ₗᵢ[ℂ] E') (J' : F ≃ₗᵢ[ℂ] F')
    (T : E →L[ℂ] F) (T' : E' →L[ℂ] F') (h : ∀ x, T' (J x) = J' (T x)) (n : ℕ) : snum T' n = snum T n := by
  have h1 : T' = J'.toLinearIsometry.toContinuousLinearMap ∘L
      (T ∘L ContinuousLinearMap.adjoint J.toLinearIsometry.toContinuousLinearMap) := by
    ext y
    obtain ⟨x, rfl⟩ := J.surjective y
    have h2 : ContinuousLinearMap.adjoint J.toLinearIsometry.toContinuousLinearMap (J x) = x := by
      refine ext_inner_left ℂ fun z => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact J.inner_map_map z x
    change T' (J x) = J' (T (ContinuousLinearMap.adjoint J.toLinearIsometry.toContinuousLinearMap (J x)))
    rw [h2, h]
  rw [h1, snum_isometry_comp, snum_comp_adjoint_isometry]

/-! ### Rotations of vectors with complex components -/

/-- The matrix of a linear isometry, with complex entries. -/
noncomputable def rotMat (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ((Λ (EuclideanSpace.single j 1) i : ℝ) : ℂ)

theorem rotMat_transpose_mul (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : (rotMat Λ).transpose * rotMat Λ = 1 := by
  ext a b
  have h1 : ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ = if a = b then 1 else 0 := by
    rw [Λ.inner_map_map, EuclideanSpace.inner_single_left]
    simp [Pi.single_apply]
  rw [PiLp.inner_apply] at h1
  simp only [RCLike.inner_apply, conj_trivial] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, rotMat, Matrix.of_apply]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
  push_cast at h2
  rw [show (if a = b then (1 : ℂ) else 0) = ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) by split_ifs <;> simp, ← h2]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem rotMat_mul_transpose (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : rotMat Λ * (rotMat Λ).transpose = 1 :=
  mul_eq_one_comm.1 (rotMat_transpose_mul Λ)

private theorem star_rotMat (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : star (rotMat Λ) = (rotMat Λ).transpose := by
  ext i j
  simp only [Matrix.star_apply, Matrix.transpose_apply, rotMat, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]

noncomputable def rotCLM (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : Vec3 →L[ℂ] Vec3 := Matrix.toEuclideanCLM (𝕜 := ℂ) (rotMat Λ)

private theorem rotCLM_apply (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (v : Vec3) :
    rotCLM Λ v = WithLp.toLp 2 ((rotMat Λ).mulVec v) := Matrix.toEuclideanCLM_toLp (rotMat Λ) (WithLp.ofLp v)

theorem rotCLM_inner (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (v w : Vec3) : ⟪rotCLM Λ v, rotCLM Λ w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have h1 : star (rotCLM Λ) * rotCLM Λ = 1 := by
    rw [rotCLM, ← map_star, ← map_mul, star_rotMat, rotMat_transpose_mul, map_one]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪v, (star (rotCLM Λ) * rotCLM Λ) w⟫_ℂ = _
  rw [h1]
  rfl

/-- A linear isometry of space, acting on vectors with complex components. -/
noncomputable def rotVec (Λ : Space3 ≃ₗᵢ[ℝ] Space3) : Vec3 ≃ₗᵢ[ℂ] Vec3 :=
  LinearIsometryEquiv.ofSurjective ((rotCLM Λ).toLinearMap.isometryOfInner (rotCLM_inner Λ)) (by
    intro v
    refine ⟨WithLp.toLp 2 ((rotMat Λ).transpose.mulVec v), ?_⟩
    change rotCLM Λ _ = v
    rw [rotCLM_apply, Matrix.mulVec_mulVec, rotMat_mul_transpose, Matrix.one_mulVec])

theorem rotVec_apply (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (v : Vec3) : rotVec Λ v = WithLp.toLp 2 ((rotMat Λ).mulVec v) :=
  rotCLM_apply Λ v

theorem rot_coord (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) (i : Fin 3) :
    ((Λ z i : ℝ) : ℂ) = (rotMat Λ).mulVec (fun a => ((z a : ℝ) : ℂ)) i := by
  have h1 : z = ∑ a, z a • EuclideanSpace.single a (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have h2 : Λ z i = ∑ a, z a * Λ (EuclideanSpace.single a 1) i := by
    conv_lhs => rw [h1]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    rfl
  rw [h2, Matrix.mulVec, dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The bilinear product of a real and a complex vector is invariant. -/
theorem rot_bilinear (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) (v : Vec3) :
    ∑ i, ((Λ z i : ℝ) : ℂ) * rotVec Λ v i = ∑ i, ((z i : ℝ) : ℂ) * v i := by
  have h1 : ∑ i, ((Λ z i : ℝ) : ℂ) * rotVec Λ v i =
      (rotMat Λ).mulVec (fun a => ((z a : ℝ) : ℂ)) ⬝ᵥ (rotMat Λ).mulVec v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rot_coord, rotVec_apply]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, rotMat_transpose_mul, Matrix.one_mulVec]
  rfl

/-! ### The dyadic kernel -/

private theorem green_rot (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) : green k (Λ z) = green k z := by
  rw [green, green, outgoing, outgoing, Λ.norm_map]

private theorem fderiv_green_rot (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) :
    fderiv ℝ (green k) z = (fderiv ℝ (green k) (Λ z)).comp (Λ.toContinuousLinearEquiv : Space3 →L[ℝ] Space3) := by
  have h1 : green k ∘ Λ.toContinuousLinearEquiv = green k := funext fun w => green_rot k Λ w
  have h2 := Λ.toContinuousLinearEquiv.comp_right_fderiv (f := green k) (x := z)
  rw [h1] at h2
  exact h2

private theorem second_rot (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) (hz : z ≠ 0) (u v : Space3) :
    fderiv ℝ (fderiv ℝ (green k)) z u v = fderiv ℝ (fderiv ℝ (green k)) (Λ z) (Λ u) (Λ v) := by
  have hz' : Λ z ≠ 0 := by
    rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
    exact hz
  have hd : DifferentiableAt ℝ (fderiv ℝ (green k)) (Λ z) :=
    ((KernelBasics.green_contDiffAt k hz').fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  let Φ : (Space3 →L[ℝ] ℂ) →L[ℝ] (Space3 →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ Space3 Space3 ℂ).flip (Λ.toContinuousLinearEquiv : Space3 →L[ℝ] Space3)
  have h1 : fderiv ℝ (green k) = fun w => Φ (fderiv ℝ (green k) (Λ w)) := funext fun w => fderiv_green_rot k Λ w
  have h2 : HasFDerivAt (fun w => Φ (fderiv ℝ (green k) (Λ w)))
      (Φ.comp ((fderiv ℝ (fderiv ℝ (green k)) (Λ z)).comp (Λ.toContinuousLinearEquiv : Space3 →L[ℝ] Space3))) z :=
    Φ.hasFDerivAt.comp z (hd.hasFDerivAt.comp z Λ.toContinuousLinearEquiv.hasFDerivAt)
  rw [← h1] at h2
  rw [h2.fderiv]
  rfl

private theorem hessian_eq_second (k : ℝ) (z : Space3) (hz : z ≠ 0) (i j : Fin 3) :
    hessian (green k) z i j =
      fderiv ℝ (fderiv ℝ (green k)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (green k)) z :=
    ((KernelBasics.green_contDiffAt k hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  rw [hessian, Matrix.of_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private theorem symm_single (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (i : Fin 3) :
    Λ.symm (EuclideanSpace.single i 1) = ∑ a, Λ (EuclideanSpace.single a 1) i • EuclideanSpace.single a (1 : ℝ) := by
  ext a
  have h1 : Λ.symm (EuclideanSpace.single i 1) a = ⟪EuclideanSpace.single a (1 : ℝ), Λ.symm (EuclideanSpace.single i 1)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have h2 : ⟪EuclideanSpace.single a (1 : ℝ), Λ.symm (EuclideanSpace.single i 1)⟫_ℝ = Λ (EuclideanSpace.single a 1) i := by
    rw [← Λ.inner_map_map, Λ.apply_symm_apply, EuclideanSpace.inner_single_right]
    simp
  rw [h1, h2]
  simp [Pi.single_apply]

private theorem hessian_rot (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) (hz : z ≠ 0) :
    hessian (green k) (Λ z) = rotMat Λ * hessian (green k) z * (rotMat Λ).transpose := by
  have hz' : Λ z ≠ 0 := by
    rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
    exact hz
  ext i j
  have h1 := second_rot k Λ z hz (Λ.symm (EuclideanSpace.single i 1)) (Λ.symm (EuclideanSpace.single j 1))
  rw [Λ.apply_symm_apply, Λ.apply_symm_apply] at h1
  have h2 : fderiv ℝ (fderiv ℝ (green k)) z (Λ.symm (EuclideanSpace.single i 1)) (Λ.symm (EuclideanSpace.single j 1)) =
      ∑ b, ∑ a, ((Λ (EuclideanSpace.single b 1) j : ℝ) : ℂ) * (((Λ (EuclideanSpace.single a 1) i : ℝ) : ℂ) * hessian (green k) z a b) := by
    rw [symm_single, symm_single, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, Complex.real_smul, ← Finset.mul_sum]
    congr 1
    rw [map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, Complex.real_smul, hessian_eq_second k z hz]
  rw [hessian_eq_second k (Λ z) hz', ← h1, h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.transpose_apply, rotMat, Matrix.of_apply]
  ring

/-- The first derivatives of the Green function are unbounded near the origin. -/
private theorem not_continuousAt_fderiv_green (k : ℝ) (j : Fin 3) :
    ¬ ContinuousAt (fun z => fderiv ℝ (green k) z (EuclideanSpace.single j 1)) 0 := by
  intro hcont
  have hline : ∀ t : ℝ, 0 < t → ‖fderiv ℝ (green k) (t • EuclideanSpace.single j 1) (EuclideanSpace.single j 1)‖ =
      √((k * t) ^ 2 + 1) / t ^ 2 / (4 * Real.pi) := by
    intro t ht
    have hne : t • (EuclideanSpace.single j 1 : Space3) ≠ 0 := by
      rw [smul_ne_zero_iff]
      refine ⟨ht.ne', fun h => ?_⟩
      have h0 := congrArg (fun v : Space3 => v j) h
      simp at h0
    have h1 : HasDerivAt (fun s : ℝ => s • (EuclideanSpace.single j 1 : Space3)) (EuclideanSpace.single j 1) t := by
      have h := (hasDerivAt_id' t).smul_const (EuclideanSpace.single j 1 : Space3)
      rwa [one_smul] at h
    have h2 := (((KernelBasics.green_contDiffAt k hne).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => cexp (I * k * s) / s / (4 * Real.pi))
        (((cexp (I * k * t) * (I * k)) * t - cexp (I * k * t) * 1) / t ^ 2 / (4 * Real.pi)) t := by
      have h4 : HasDerivAt (fun s : ℝ => cexp (I * k * s)) (cexp (I * k * t) * (I * k)) t := by
        have h5 : HasDerivAt (fun s : ℝ => I * k * (s : ℂ)) (I * k) t := by
          have h6 := ((hasDerivAt_id' t).ofReal_comp).const_mul (I * (k : ℂ))
          simpa using h6
        exact h5.cexp
      have h7 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by simpa using (hasDerivAt_id' t).ofReal_comp
      exact (h4.div h7 (by exact_mod_cast ht.ne')).div_const _
    have h8 : (green k ∘ fun s : ℝ => s • (EuclideanSpace.single j 1 : Space3)) =ᶠ[nhds t]
        fun s : ℝ => cexp (I * k * s) / s / (4 * Real.pi) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      have h9 : ‖s • (EuclideanSpace.single j 1 : Space3)‖ = s := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hs.le]
      simp only [Function.comp_apply, green, outgoing, h9]
    have h10 := (h3.congr_of_eventuallyEq h8).unique h2
    rw [← h10, norm_div, norm_div]
    have h11 : (cexp (I * k * t) * (I * k)) * t - cexp (I * k * t) * 1 = cexp (I * k * t) * (-1 + (k * t : ℝ) * I) := by
      push_cast
      ring
    have h12 : ‖cexp (I * k * t)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have h13 : ‖(-1 : ℂ) + (k * t : ℝ) * I‖ = √((k * t) ^ 2 + 1) := by
      have h14 := Complex.norm_add_mul_I (-1) (k * t)
      rw [show ((-1 : ℝ) : ℂ) = -1 by simp] at h14
      rw [h14]
      congr 1
      ring
    rw [h11, norm_mul, h12, one_mul, h13]
    congr 1
    · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      simp
  have hto : Filter.Tendsto (fun t : ℝ => t • (EuclideanSpace.single j 1 : Space3)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Continuous fun t : ℝ => t • (EuclideanSpace.single j 1 : Space3) := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h1 := (hcont.tendsto.comp hto).norm
  have h2 : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ / (4 * Real.pi)) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
    refine Filter.Tendsto.atTop_div_const (by positivity) ?_
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h3 : Continuous fun t : ℝ => t ^ 2 := by fun_prop
      have h4 := h3.tendsto 0
      rw [zero_pow two_ne_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (show (0 : ℝ) < t from ht) 2
  refine not_tendsto_nhds_of_tendsto_atTop (Filter.tendsto_atTop_mono' _ ?_ h2) _ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  simp only [Function.comp_apply]
  rw [hline t ht0]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (k * t)]

private theorem dyadic_zero (k : ℝ) : dyadic k 0 = 0 := by
  have h1 : hessian (green k) 0 = 0 := by
    ext i j
    rw [hessian, Matrix.of_apply, fderiv_zero_of_not_differentiableAt]
    · rfl
    · exact fun h => not_continuousAt_fderiv_green k j h.continuousAt
  have h2 : green k 0 = 0 := by simp [green, outgoing]
  rw [dyadic, h1, h2, zero_smul, smul_zero, add_zero]

theorem dyadic_rot (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) :
    dyadic k (Λ z) = rotMat Λ * dyadic k z * (rotMat Λ).transpose := by
  by_cases hz : z = 0
  · rw [hz, map_zero, dyadic_zero, mul_zero, zero_mul]
  · rw [dyadic, dyadic, hessian_rot k Λ z hz, green_rot, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      rotMat_mul_transpose, Matrix.mul_smul, Matrix.smul_mul]

/-- The dyadic kernel commutes with rotations. -/
theorem rotVec_dyadic (k : ℝ) (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3) (v : Vec3) :
    rotVec Λ (WithLp.toLp 2 ((dyadic k z).mulVec v)) = WithLp.toLp 2 ((dyadic k (Λ z)).mulVec (rotVec Λ v)) := by
  rw [rotVec_apply, rotVec_apply, dyadic_rot]
  congr 1
  change (rotMat Λ).mulVec ((dyadic k z).mulVec v) = (rotMat Λ * dyadic k z * (rotMat Λ).transpose).mulVec ((rotMat Λ).mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc _ (rotMat Λ).transpose, rotMat_transpose_mul, mul_one]

/-! ### Isometries of space -/

theorem exists_linear_part (e : Space3 ≃ᵢ Space3) : ∃ Λ : Space3 ≃ₗᵢ[ℝ] Space3, ∀ x y, e y - e x = Λ (y - x) :=
  ⟨e.toRealAffineIsometryEquiv.linearIsometryEquiv, fun x y => (e.toRealAffineIsometryEquiv.map_vsub y x).symm⟩

private def sphereRot (Λ : Space3 ≃ₗᵢ[ℝ] Space3) (θ : Metric.sphere (0 : Space3) 1) : Metric.sphere (0 : Space3) 1 :=
  ⟨Λ θ, by
    rw [mem_sphere_zero_iff_norm, Λ.norm_map]
    exact mem_sphere_zero_iff_norm.1 θ.2⟩

private theorem toSphere_map_rot (Λ : Space3 ≃ₗᵢ[ℝ] Space3) :
    (volume : Measure Space3).toSphere.map (sphereRot Λ) = (volume : Measure Space3).toSphere := by
  have hm : Measurable (sphereRot Λ) := by
    refine Measurable.subtype_mk ?_
    exact Λ.continuous.measurable.comp measurable_subtype_coe
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (hm hs)]
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • ((fun x : Metric.sphere (0 : Space3) 1 => (x : Space3)) '' (sphereRot Λ ⁻¹' s)) =
      Λ ⁻¹' (Ioo (0 : ℝ) 1 • ((fun x : Metric.sphere (0 : Space3) 1 => (x : Space3)) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sphereRot Λ θ, hθ, rfl⟩, (Λ.map_smul r (θ : Space3)).symm⟩
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hx⟩
      have h2 : sphereRot Λ (sphereRot Λ.symm θ) = θ := Subtype.ext (Λ.apply_symm_apply (θ : Space3))
      refine ⟨r, hr, _, ⟨sphereRot Λ.symm θ, ?_, rfl⟩, ?_⟩
      · rw [h2]
        exact hθ
      · apply Λ.injective
        rw [Λ.map_smul, ← hx]
        congr 1
        exact Λ.apply_symm_apply (θ : Space3)
  rw [h1]
  exact Λ.measurePreserving.measure_preimage_equiv (f := Λ.toHomeomorph.toMeasurableEquiv) _

theorem sphereArea_map (e : Space3 ≃ᵢ Space3) (c : Space3) (r : ℝ) : (sphereArea c r).map e = sphereArea (e c) r := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_part e
  have hm : Measurable (sphereRot Λ) := by
    refine Measurable.subtype_mk ?_
    exact Λ.continuous.measurable.comp measurable_subtype_coe
  have h1 : ∀ c' : Space3, Measurable fun θ : Metric.sphere (0 : Space3) 1 => c' + r • (θ : Space3) := fun c' => by fun_prop
  rw [sphereArea, sphereArea, Measure.map_smul _ e.continuous.measurable.aemeasurable, Measure.map_map e.continuous.measurable (h1 c)]
  congr 1
  conv_rhs => rw [← toSphere_map_rot Λ, Measure.map_map (h1 (e c)) hm]
  congr 1
  funext θ
  have h2 := hΛ c (c + r • (θ : Space3))
  rw [add_sub_cancel_left, Λ.map_smul] at h2
  simp only [Function.comp_apply]
  exact sub_eq_iff_eq_add'.1 h2

end Transport
end MaxwellCapacity
