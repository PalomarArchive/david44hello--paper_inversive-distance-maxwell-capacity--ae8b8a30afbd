/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Paper.Theorem1

/-! Theorem 2 in the form of the statement. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- A subspace with an orthogonal projection is complete. -/
theorem completeSpace_of_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [V.HasOrthogonalProjection] : CompleteSpace V := by
  have hc : IsClosed (V : Set E) := by
    rw [← Submodule.orthogonal_orthogonal V]
    exact Submodule.isClosed_orthogonal _
  exact hc.completeSpace_coe

section
variable (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb)
include hk ha hb hd

/-- Theorem 2 for volume currents and fields. -/
theorem hasSlope_ball_maxwell :
    HasSlope (maxwellOp k (ballVol ca a) (ballVol cb b)) 2 (inversiveDist a b (dist ca cb)) := by
  haveI := isFiniteMeasure_ballVol 0 a
  haveI := isFiniteMeasure_ballVol 0 b
  obtain ⟨U, W, hUW⟩ := facing_maxwell_ball k a b hk ha hb ca cb hd
  have hh := inversiveDist_pos a b _ ha hb hd
  refine HasSlope.congr_snum two_pos hh (snum_unitary (maxwellOp k (ballVol ca a) (ballVol cb b)) U W).symm ?_
  exact hasSlope_maxwell k a b _ hk ha hb hd _ _ (aperture_ball_maxwell k a hk ha) (aperture_ball_maxwell k b hk hb) _
    (maxwell_split k a b _ hk hd _ _ (ballVol_compl_closedBall a) (ballVol_compl_closedBall b) _ hUW)

/-- Surface currents, restricted to subspaces of sources and receivers that the unitary maps respect. -/
theorem hasSlope_sphere_maxwell :
    HasSlope (maxwellOp k (sphereArea ca a) (sphereArea cb b)) 2 (inversiveDist a b (dist ca cb)) ∧
    HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L maxwellOp k (sphereArea ca a) (sphereArea cb b) ∘L
      (tangential ca a).subtypeL) 2 (inversiveDist a b (dist ca cb)) ∧
    HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L maxwellOp k (sphereArea ca a) (sphereArea cb b)) 2
      (inversiveDist a b (dist ca cb)) ∧
    HasSlope (maxwellOp k (sphereArea ca a) (sphereArea cb b) ∘L (tangential ca a).subtypeL) 2
      (inversiveDist a b (dist ca cb)) := by
  haveI := isFiniteMeasure_sphereArea 0 a
  haveI := isFiniteMeasure_sphereArea 0 b
  obtain ⟨U, W, hUW, hU, hW⟩ := facing_maxwell_sphere k a b hk ha hb ca cb hd
  set T := maxwellOp k (sphereArea ca a) (sphereArea cb b) with hT
  have hh := inversiveDist_pos a b _ ha hb hd
  let K : Lp Vec3 2 (sphereArea 0 a) →L[ℂ] Lp Vec3 2 (sphereArea 0 b) :=
    (W : Lp Vec3 2 (sphereArea cb b) →L[ℂ] Lp Vec3 2 (sphereArea 0 b)) ∘L T ∘L
      (U : Lp Vec3 2 (sphereArea 0 a) →L[ℂ] Lp Vec3 2 (sphereArea ca a))
  have hform : HasWaveForm k (dist ca cb) 1 2 polSign (polAmp k (sphereArea 0 a)) (polAmp k (sphereArea 0 b)) K :=
    maxwell_split k a b _ hk hd _ _ (sphereArea_compl_closedBall a ha) (sphereArea_compl_closedBall b hb) _ hUW
  -- the unitary maps between the tangential subspaces
  have hUmap : (tangential 0 a).map (U.toLinearEquiv : Lp Vec3 2 (sphereArea 0 a) →ₗ[ℂ] Lp Vec3 2 (sphereArea ca a)) = tangential ca a := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (hU g).mp hg
    · intro hf
      exact ⟨U.symm f, (hU _).mpr (by simpa using hf), by simp⟩
  have hWmap : (tangential cb b).map (W.toLinearEquiv : Lp Vec3 2 (sphereArea cb b) →ₗ[ℂ] Lp Vec3 2 (sphereArea 0 b)) = tangential 0 b := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (hW g).mp hg
    · intro hf
      exact ⟨W.symm f, (hW _).mpr (by simpa using hf), by simp⟩
  let Ut : tangential 0 a ≃ₗᵢ[ℂ] tangential ca a := (U.submoduleMap (tangential 0 a)).trans (LinearIsometryEquiv.ofEq _ _ hUmap)
  let Wt : tangential cb b ≃ₗᵢ[ℂ] tangential 0 b := (W.submoduleMap (tangential cb b)).trans (LinearIsometryEquiv.ofEq _ _ hWmap)
  have hUt : ∀ f, ((Ut f : tangential ca a) : Lp Vec3 2 (sphereArea ca a)) = U f := fun f => rfl
  have hWt : ∀ f, ((Wt f : tangential 0 b) : Lp Vec3 2 (sphereArea 0 b)) = W f := fun f => rfl
  have hadj : ∀ (V : Submodule ℂ (Lp Vec3 2 (sphereArea 0 b))) [V.HasOrthogonalProjection] [CompleteSpace V],
      ContinuousLinearMap.adjoint V.subtypeL = V.orthogonalProjectionOnto := fun V _ _ => by
    exact Submodule.adjoint_subtypeL V
  haveI : CompleteSpace (tangential 0 a) := completeSpace_of_projection _
  haveI : CompleteSpace (tangential 0 b) := completeSpace_of_projection _
  haveI : CompleteSpace (tangential ca a) := completeSpace_of_projection _
  haveI : CompleteSpace (tangential cb b) := completeSpace_of_projection _
  have hproj : ∀ h, Wt ((tangential cb b).orthogonalProjectionOnto h) = (tangential 0 b).orthogonalProjectionOnto (W h) := by
    intro h
    refine ext_inner_right ℂ fun g => ?_
    obtain ⟨g', rfl⟩ := Wt.surjective g
    rw [LinearIsometryEquiv.inner_map_map, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hWt, LinearIsometryEquiv.inner_map_map]
  have ha1 := aperture_sphere_maxwell k a hk ha
  have hb1 := aperture_sphere_maxwell k b hk hb
  have ha2 := aperture_tangential k a hk ha
  have hb2 := aperture_tangential k b hk hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact HasSlope.congr_snum two_pos hh (snum_unitary T U W).symm (hasSlope_maxwell k a b _ hk ha hb hd _ _ ha1 hb1 K hform)
  · refine HasSlope.congr_snum two_pos hh (snum_unitary _ Ut Wt).symm ?_
    have h1 := hform.restrict (tangential 0 a).subtypeL (tangential 0 b).subtypeL
    rw [hadj] at h1
    have h2 := hasSlope_maxwell k a b _ hk ha hb hd _ _ ha2 hb2 _ h1
    convert h2 using 1
    ext1 f
    exact hproj _
  · refine HasSlope.congr_snum two_pos hh (snum_unitary _ U Wt).symm ?_
    have h1 := hform.restrict (ContinuousLinearMap.id ℂ _) (tangential 0 b).subtypeL
    rw [hadj] at h1
    have h2 := hasSlope_maxwell k a b _ hk ha hb hd _ _ ha1 hb2 _ h1
    convert h2 using 1
    ext1 f
    exact hproj _
  · refine HasSlope.congr_snum two_pos hh (snum_unitary _ Ut W).symm ?_
    have h1 := hform.restrict (tangential 0 a).subtypeL (ContinuousLinearMap.id ℂ _)
    rw [ContinuousLinearMap.adjoint_id] at h1
    exact hasSlope_maxwell k a b _ hk ha hb hd _ _ ha2 hb1 _ h1

/-- Theorem 2 for scalar densities on the balls. -/
theorem hasSlope_green :
    HasSlope (scalarOp (green k) (ballVol ca a) (ballVol cb b)) 1 (inversiveDist a b (dist ca cb)) := by
  haveI := isFiniteMeasure_ballVol ca a
  haveI := isFiniteMeasure_ballVol cb b
  have hh := inversiveDist_pos a b _ ha hb hd
  have hK := hasKernels k a b ha hb ca cb hd
  have h0 := slope_scalar_ball k hk.le a b ha hb ca cb hd
  have hop : scalarOp (green k) (ballVol ca a) (ballVol cb b) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) • scalarOp (outgoing k) (ballVol ca a) (ballVol cb b) := by
    refine HasScalarKernel.unique hK.2.2.1 fun f => ?_
    filter_upwards [Lp.coeFn_smul ((1 / (4 * Real.pi) : ℝ) : ℂ) (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b) f),
      hK.2.1 f] with x h1 h2
    rw [ContinuousLinearMap.smul_apply, h1, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [green]
    push_cast
    ring
  have hs : ∀ n, snum (scalarOp (green k) (ballVol ca a) (ballVol cb b)) n =
      (1 / (4 * Real.pi)) * snum (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b)) n := by
    intro n
    rw [hop, snum_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := slope_const_mul _ _ _ _ (show (0 : ℝ) < 1 / (4 * Real.pi) by positivity) hs h0.1 h0.2
  refine hasSlope_of_slope _ 1 one_pos _ hh h1.1 ?_
  simpa using h1.2

end

/-- **Theorem 2.** The electric dyadic Green operator between two disjoint closed balls of radii `a, b > 0`, for `k > 0`:
volume currents and fields, full surface currents and fields, tangential currents and fields, and both mixed cases have the
slope with `p = 2`. The scalar Green function on the solid balls has `p = 1`. -/
theorem theorem2 (k : ℝ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    let h := inversiveDist a b (dist ca cb)
    let V := maxwellOp k (ballVol ca a) (ballVol cb b)
    let F := maxwellOp k (sphereArea ca a) (sphereArea cb b)
    let G := scalarOp (green k) (ballVol ca a) (ballVol cb b)
    0 < h ∧ HasMatrixKernel (dyadic k) V ∧ HasMatrixKernel (dyadic k) F ∧ HasScalarKernel (green k) G ∧
      HasSlope V 2 h ∧ HasSlope F 2 h ∧
      HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L F ∘L (tangential ca a).subtypeL) 2 h ∧
      HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L F) 2 h ∧
      HasSlope (F ∘L (tangential ca a).subtypeL) 2 h ∧
      HasSlope G 1 h := by
  have hK := hasKernels k a b ha hb ca cb hd
  have hS := hasSlope_sphere_maxwell k a b hk ha hb ca cb hd
  exact ⟨inversiveDist_pos a b _ ha hb hd, hK.2.2.2.1, hK.2.2.2.2, hK.2.2.1, hasSlope_ball_maxwell k a b hk ha hb ca cb hd,
    hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hasSlope_green k a b hk ha hb ca cb hd⟩

end MaxwellCapacity
