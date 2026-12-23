/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.KernelFamilies
public import MaxwellCapacity.Kernels.FieldConj
public import MaxwellCapacity.Kernels.Transfer
public import MaxwellCapacity.Paper.Lemma51
public import MaxwellCapacity.Paper.Theorem2
public import MaxwellCapacity.Relays.NetworkDefs
public import MaxwellCapacity.SelfOperator.StaticOffdiag

/-! The union of the relay balls as a Hilbert space with blocks. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- The kernel operator between smaller sets is a compression. -/
theorem maxwellOp_restrict (k : ℝ) (A B A' B' : Set Space3) (h : Apart A B) (hA : MeasurableSet A') (hB : MeasurableSet B')
    (hAA : A' ⊆ A) (hBB : B' ⊆ B) :
    maxwellOp k (volume.restrict A') (volume.restrict B') =
      transfer B B' ∘L maxwellOp k (volume.restrict A) (volume.restrict B) ∘L transfer A' A :=
  (hasMatrixKernel_maxwellOp k A' B' (h.subset hA hB hAA hBB)).unique
    ((hasMatrixKernel_maxwellOp k A B h).compress h.measurable_right hA hB hAA hBB)

/-- Restriction in two steps. -/
private theorem transfer_comp_restrictField (A C : Set Space3) (hC : MeasurableSet C) (hAC : A ⊆ C) :
    transfer C A ∘L restrictField C = restrictField A := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  by_cases hA : MeasurableSet A
  · filter_upwards [transfer_coe C A hC (restrictField C f), ae_restrict_of_ae_restrict_of_subset hAC (restrictField_coe C f),
      restrictField_coe A f, ae_restrict_mem hA] with x h1 h2 h3 hx
    change transfer C A (restrictField C f) x = _
    rw [h1, Set.indicator_of_mem (hAC hx), h2, h3]
  · filter_upwards [transfer_coe C A hC (restrictField C f), ae_restrict_of_ae_restrict_of_subset hAC (restrictField_coe C f),
      restrictField_coe A f, ae_restrict_of_ae_restrict_of_subset hAC (ae_restrict_mem hC)] with x h1 h2 h3 hx
    change transfer C A (restrictField C f) x = _
    rw [h1, Set.indicator_of_mem hx, h2, h3]

/-- The two splittings of the kernel away from the origin. -/
private theorem dyadicRegular_eq (k : ℝ) (z : Space3) (hz : z ≠ 0) :
    dyadicRegular k z = dyadic k z - ((k : ℂ) ^ 2)⁻¹ • hessian (green 0) z := by
  have hd : ∀ (k : ℝ) (w : Space3), w ≠ 0 → DifferentiableAt ℝ (green k) w := fun k w hw =>
    (KernelBasics.green_contDiffAt k hw).differentiableAt (by simp)
  have h1 : hessian (fun z' => green k z' - green 0 z') z = hessian (green k) z - hessian (green 0) z := by
    ext i j
    have h2 : (fun w => fderiv ℝ (fun z' => green k z' - green 0 z') w (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (green k) w (EuclideanSpace.single j 1) - fderiv ℝ (green 0) w (EuclideanSpace.single j 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [fderiv_fun_sub (hd k w hw) (hd 0 w hw)]
      rfl
    have h3 : ∀ k : ℝ, DifferentiableAt ℝ (fun w => fderiv ℝ (green k) w (EuclideanSpace.single j 1)) z := fun k => by
      have h4 : ContDiffAt ℝ 1 (fderiv ℝ (green k)) z := (KernelBasics.green_contDiffAt k hz).fderiv_right (by norm_cast)
      exact (h4.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    change fderiv ℝ (fun w => fderiv ℝ (fun z' => green k z' - green 0 z') w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
    rw [h2.fderiv_eq, fderiv_fun_sub (h3 k) (h3 0)]
    rfl
  rw [dyadicRegular, dyadic, h1, smul_sub]
  abel

private theorem integrable_kernel (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : Measurable κ)
    (hc : ContinuousOn κ {z : Space3 | z ≠ 0}) (A B : Set Space3) (h : Apart A B) (x : Space3) (hx : x ∈ B)
    (f : Lp Vec3 2 (volume.restrict A)) : Integrable (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y))) (volume.restrict A) := by
  haveI := KernelBasics.finiteMeasure_restrict_of_bounded h.bounded_left
  have hc' : ContinuousOn (fun z => (Matrix.toEuclideanCLM (𝕜 := ℂ) (κ z) : Vec3 →L[ℂ] Vec3)) {z : Space3 | z ≠ 0} :=
    KernelBasics.matrix_toEuclideanCLM_continuous.comp_continuousOn hc
  obtain ⟨M, _, hM⟩ := KernelBasics.kernel_bound_on_apart _ (KernelBasics.continuousOn_shell_bound _ hc') A B h
  have hf : Integrable f (volume.restrict A) := (Lp.memLp f).integrable one_le_two
  have hm : AEStronglyMeasurable (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y))) (volume.restrict A) := by
    have h1 : Measurable fun y => (Matrix.toEuclideanCLM (𝕜 := ℂ) (κ (x - y)) : Vec3 →L[ℂ] Vec3) :=
      KernelBasics.matrix_toEuclideanCLM_continuous.measurable.comp (hκ.comp (measurable_const.sub measurable_id))
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec3) (F := Vec3)).continuous.comp_aestronglyMeasurable
      (h1.stronglyMeasurable.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))
  refine (hf.norm.const_mul M).mono' hm ?_
  filter_upwards [ae_restrict_mem h.measurable_left] with y hy
  exact ((Matrix.toEuclideanCLM (𝕜 := ℂ) (κ (x - y)) : Vec3 →L[ℂ] Vec3).le_opNorm (f y)).trans
    (mul_le_mul_of_nonneg_right (hM x hx y hy) (norm_nonneg _))

private theorem integrable_dyadic (k : ℝ) (A B : Set Space3) (h : Apart A B) (x : Space3) (hx : x ∈ B) (f : Lp Vec3 2 (volume.restrict A)) :
    Integrable (fun y => WithLp.toLp 2 ((dyadic k (x - y)).mulVec (f y))) (volume.restrict A) := by
  refine integrable_kernel (dyadic k) (KernelBasics.dyadic_measurable k) ?_ A B h x hx f
  have hc : ContinuousOn (fun _ : Space3 => ((k : ℂ) ^ 2)⁻¹) {z : Space3 | z ≠ 0} := continuousOn_const
  unfold dyadic
  exact ((KernelBasics.green_continuousOn k).smul continuousOn_const).add (hc.smul (KernelBasics.green_hessian_continuousOn k))

private theorem integrable_static (_k : ℝ) (A B : Set Space3) (h : Apart A B) (x : Space3) (hx : x ∈ B) (f : Lp Vec3 2 (volume.restrict A)) :
    Integrable (fun y => WithLp.toLp 2 ((-hessian (green 0) (x - y)).mulVec (f y))) (volume.restrict A) :=
  integrable_kernel (fun z => -hessian (green 0) z) (KernelBasics.hessian_measurable (green 0)).neg (KernelBasics.green_hessian_continuousOn 0).neg
    A B h x hx f

/-- The regular kernel minus the static dipole kernel is the full kernel. -/
private theorem hasMatrixKernel_offdiag (k : ℝ) (A B : Set Space3) (hAB : Apart A B)
    (T₁ T₂ : Lp Vec3 2 (volume.restrict A) →L[ℂ] Lp Vec3 2 (volume.restrict B)) (h1 : HasMatrixKernel (dyadicRegular k) T₁)
    (h2 : HasMatrixKernel (fun z => -hessian (green 0) z) T₂) : HasMatrixKernel (dyadic k) (T₁ - ((k : ℂ) ^ 2)⁻¹ • T₂) := by
  intro f
  filter_upwards [h1 f, h2 f, Lp.coeFn_sub (T₁ f) (((k : ℂ) ^ 2)⁻¹ • T₂ f), Lp.coeFn_smul ((k : ℂ) ^ 2)⁻¹ (T₂ f),
    ae_restrict_mem hAB.measurable_right] with x hx1 hx2 hx3 hx4 hxB
  change (T₁ f - ((k : ℂ) ^ 2)⁻¹ • T₂ f) x = _
  rw [hx3, Pi.sub_apply, hx4, Pi.smul_apply, hx1, hx2]
  obtain ⟨ρ, hρ, hd⟩ := hAB.dist_pos
  have hne : ∀ y ∈ A, x - y ≠ 0 := fun y hy h0 => by
    have h3 := hd y hy x hxB
    rw [dist_comm, dist_eq_norm, h0, norm_zero] at h3
    linarith
  have hi2 := integrable_static k A B hAB x hxB f
  have hi1 := integrable_dyadic k A B hAB x hxB f
  rw [← integral_smul]
  have h4 : ∫ y in A, WithLp.toLp 2 ((dyadicRegular k (x - y)).mulVec (f y)) =
      ∫ y in A, (WithLp.toLp 2 ((dyadic k (x - y)).mulVec (f y)) + ((k : ℂ) ^ 2)⁻¹ • WithLp.toLp 2 ((-hessian (green 0) (x - y)).mulVec (f y))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hAB.measurable_left] with y hy
    rw [dyadicRegular_eq k (x - y) (hne y hy)]
    ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring
  have hi3 : Integrable (fun y => ((k : ℂ) ^ 2)⁻¹ • WithLp.toLp 2 ((-hessian (green 0) (x - y)).mulVec (f y))) (volume.restrict A) :=
    hi2.smul (((k : ℂ) ^ 2)⁻¹)
  rw [h4, integral_add hi1 hi3, add_sub_cancel_right]

/-- The self-operator between two parts of the body. -/
private theorem selfOp_compress (k : ℝ) (C A B : Set Space3) (hC : MeasurableSet C) (hAC : A ⊆ C) (hBC : B ⊆ C) :
    transfer C B ∘L selfOp k C ∘L transfer A C =
      transfer C B ∘L matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) ∘L transfer A C -
        ((k : ℂ) ^ 2)⁻¹ • (restrictField B ∘L gradProj ∘L ContinuousLinearMap.adjoint (restrictField A)) := by
  have hright : ContinuousLinearMap.adjoint (restrictField C) ∘L transfer A C = ContinuousLinearMap.adjoint (restrictField A) := by
    have h1 := congrArg ContinuousLinearMap.adjoint (transfer_comp_restrictField A C hC hAC)
    have h2 : ContinuousLinearMap.adjoint (transfer C A ∘L restrictField C) =
        ContinuousLinearMap.adjoint (restrictField C) ∘L ContinuousLinearMap.adjoint (transfer C A) := ContinuousLinearMap.adjoint_comp _ _
    exact (congrArg (fun R => ContinuousLinearMap.adjoint (restrictField C) ∘L R) (adjoint_transfer C A)).symm.trans (h2.symm.trans h1)
  refine ContinuousLinearMap.ext fun f => ?_
  have e1 : ContinuousLinearMap.adjoint (restrictField C) (transfer A C f) = ContinuousLinearMap.adjoint (restrictField A) f :=
    congrArg (fun R => R f) hright
  have e2 : ∀ g, transfer C B (restrictField C g) = restrictField B g := fun g =>
    congrArg (fun R => R g) (transfer_comp_restrictField B C hC hBC)
  change transfer C B (selfOp k C (transfer A C f)) = transfer C B (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C)
    (transfer A C f)) - ((k : ℂ) ^ 2)⁻¹ • restrictField B (gradProj (ContinuousLinearMap.adjoint (restrictField A) f))
  rw [← e1, ← e2, ← map_smul, ← map_sub]
  rfl

/-- The self-operator of a union of two separated pieces: diagonal blocks are self-operators, the others kernel operators. -/
theorem selfOp_restrict (k : ℝ) (hk : 0 < k) (C A B : Set Space3) (hC : MeasurableSet C) (hb : Bornology.IsBounded C) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAC : A ⊆ C) (hBC : B ⊆ C) :
    transfer C A ∘L selfOp k C ∘L transfer A C = selfOp k A ∧
      (Apart A B → transfer C B ∘L selfOp k C ∘L transfer A C = maxwellOp k (volume.restrict A) (volume.restrict B)) := by
  have hMC := (selfOp_properties k hk C hC hb).1
  have hMA := (selfOp_properties k hk A hA (hb.subset hAC)).1
  constructor
  · have h1 := (hMC.compress hC hA hA hAC hAC).unique hMA
    exact (selfOp_compress k C A A hC hAC hAC).trans ((congrArg (fun R => R - ((k : ℂ) ^ 2)⁻¹ •
      (restrictField A ∘L gradProj ∘L ContinuousLinearMap.adjoint (restrictField A))) h1).trans (selfOp_eq k A).symm)
  · intro hAB
    exact (selfOp_compress k C A B hC hAC hBC).trans ((hasMatrixKernel_offdiag k A B hAB _ _ (hMC.compress hC hA hB hAC hBC)
      (gradProj_offdiag A B hAB)).unique (hasMatrixKernel_maxwellOp k A B hAB))

namespace RelaySystem

variable {M : ℕ} (N : RelaySystem M)

/-- The block projection of the relay number `i` on the union of the balls in `s`. -/
noncomputable def blockProj (s : Finset (Fin M)) (i : Fin M) :
    Lp Vec3 2 (volume.restrict (N.region s)) →L[ℂ] Lp Vec3 2 (volume.restrict (N.region s)) :=
  transfer (N.ball i) (N.region s) ∘L transfer (N.region s) (N.ball i)

theorem measurableSet_ball (i : Fin M) : MeasurableSet (N.ball i) := Metric.isClosed_closedBall.measurableSet

theorem measurableSet_region (s : Finset (Fin M)) : MeasurableSet (N.region s) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => N.measurableSet_ball i

theorem ball_subset {s : Finset (Fin M)} {i : Fin M} (hi : i ∈ s) : N.ball i ⊆ N.region s := fun x hx =>
  Set.mem_iUnion₂.2 ⟨i, hi, hx⟩

theorem disjoint_ball {i j : Fin M} (hij : i ≠ j) {x : Space3} (hi : x ∈ N.ball i) : x ∉ N.ball j := by
  intro hj
  have h1 := N.disjoint i j hij
  have h2 : dist x (N.center i) ≤ N.radius i := hi
  have h3 : dist x (N.center j) ≤ N.radius j := hj
  have h4 := dist_triangle_left (N.center i) (N.center j) x
  linarith

theorem isBounded_region (s : Finset (Fin M)) : Bornology.IsBounded (N.region s) :=
  (Bornology.isBounded_biUnion_finset s).2 fun _ _ => Metric.isBounded_closedBall

/-- Fields of one ball vanish on the others. -/
theorem transfer_other (s : Finset (Fin M)) {i j : Fin M} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (g : Lp Vec3 2 (volume.restrict (N.ball j))) : transfer (N.region s) (N.ball i) (transfer (N.ball j) (N.region s) g) = 0 := by
  refine Lp.ext ?_
  filter_upwards [transfer_coe (N.region s) (N.ball i) (N.measurableSet_region s) (transfer (N.ball j) (N.region s) g),
    ae_restrict_of_ae_restrict_of_subset (N.ball_subset hi) (transfer_coe (N.ball j) (N.region s) (N.measurableSet_ball j) g),
    ae_restrict_mem (N.measurableSet_ball i), Lp.coeFn_zero Vec3 2 (volume.restrict (N.ball i))] with x h1 h2 hx h3
  rw [h1, Set.indicator_of_mem (N.ball_subset hi hx), h2, Set.indicator_of_notMem (N.disjoint_ball hij hx), h3]
  rfl

/-- The block projection is the restriction to the ball. -/
theorem blockProj_coe (s : Finset (Fin M)) {i : Fin M} (hi : i ∈ s) (f : Lp Vec3 2 (volume.restrict (N.region s))) :
    N.blockProj s i f =ᵐ[volume.restrict (N.region s)] (N.ball i).indicator f := by
  have h2 := transfer_coe (N.region s) (N.ball i) (N.measurableSet_region s) f
  have h3 := transfer_coe (N.ball i) (N.region s) (N.measurableSet_ball i) (transfer (N.region s) (N.ball i) f)
  have h4 : ∀ᵐ x ∂volume.restrict (N.region s), x ∈ N.ball i → transfer (N.region s) (N.ball i) f x = (N.region s).indicator f x :=
    ae_restrict_of_ae ((ae_restrict_iff' (N.measurableSet_ball i)).1 h2)
  filter_upwards [h3, h4] with x hx3 hx4
  change transfer (N.ball i) (N.region s) (transfer (N.region s) (N.ball i) f) x = _
  rw [hx3]
  by_cases hx : x ∈ N.ball i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx4 hx, Set.indicator_of_mem (N.ball_subset hi hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The blocks of a subsystem sum up to the identity. -/
theorem sum_blocks (s : Finset (Fin M)) (f : Lp Vec3 2 (volume.restrict (N.region s))) : ∑ i ∈ s, N.blockProj s i f = f := by
  classical
  have h2 : ∀ᵐ x ∂volume.restrict (N.region s), ∀ i ∈ s, N.blockProj s i f x = (N.ball i).indicator f x :=
    (ae_ball_iff s.countable_toSet).2 fun i hi => N.blockProj_coe s hi f
  refine Lp.ext ?_
  filter_upwards [h2, Lp.coeFn_finsetSum s (fun i => N.blockProj s i f), ae_restrict_mem (N.measurableSet_region s)] with x hx2 hx3 hx
  rw [hx3, Finset.sum_apply]
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
  rw [Finset.sum_eq_single i]
  · rw [hx2 i hi, Set.indicator_of_mem hxi]
  · intro j hj hji
    rw [hx2 j hj, Set.indicator_of_notMem (N.disjoint_ball hji.symm hxi)]
  · intro h
    exact absurd hi h

/-- The square of the norm is the sum over the balls. -/
theorem sum_norm_sq (s : Finset (Fin M)) (f : Lp Vec3 2 (volume.restrict (N.region s))) :
    ∑ i ∈ s, ‖transfer (N.region s) (N.ball i) f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ⟪f, f⟫_ℂ = ∑ i ∈ s, ((‖transfer (N.region s) (N.ball i) f‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← N.sum_blocks s f, sum_inner, N.sum_blocks s f]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪transfer (N.ball i) (N.region s) (transfer (N.region s) (N.ball i) f), f⟫_ℂ = _
    rw [inner_transfer, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ((∑ i ∈ s, ‖transfer (N.region s) (N.ball i) f‖ ^ 2 : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← h1, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  exact Complex.ofReal_injective h2

/-- What the material does in one ball. -/
theorem transfer_material (s : Finset (Fin M)) {i : Fin M} (hi : i ∈ s) (f : Lp Vec3 2 (volume.restrict (N.region s))) :
    transfer (N.region s) (N.ball i) (N.material s f) = N.χ i (transfer (N.region s) (N.ball i) f) := by
  classical
  rw [material, ContinuousLinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
  · exact transfer_transfer _ _ (N.measurableSet_ball i) (N.measurableSet_region s) (N.ball_subset hi) _
  · intro j hj hji
    exact N.transfer_other s hi hj hji.symm _
  · intro h
    exact absurd hi h

theorem isBlocks_blockProj : IsBlocks (N.blockProj Finset.univ) := by
  have hsub : ∀ i, N.ball i ⊆ N.region Finset.univ := fun i => N.ball_subset (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · ext f : 1
    change transfer _ _ (transfer _ _ (transfer _ _ (transfer _ _ f))) = _
    rw [transfer_transfer _ _ (N.measurableSet_ball i) (N.measurableSet_region _) (hsub i)]
    rfl
  · exact (ContinuousLinearMap.adjoint_comp _ _).trans (congrArg₂ (fun R R' => R ∘L R') (adjoint_transfer _ _) (adjoint_transfer _ _))
  · ext f : 1
    change transfer _ _ (transfer _ _ (transfer _ _ (transfer _ _ f))) = 0
    rw [N.transfer_other Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hij, map_zero]
  · ext f : 1
    rw [ContinuousLinearMap.sum_apply]
    exact N.sum_blocks Finset.univ f

private theorem le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := (abs_le_of_sq_le_sq' h hy).2

/-- The material of a subsystem is dissipative, bounded and commutes with the block projections. -/
theorem material_properties (s : Finset (Fin M)) (M₀ η : ℝ) (hη : 0 < η) (hM : ∀ i, ‖N.χ i‖ ≤ M₀)
    (hdiss : ∀ i, IsDissipative η (N.χ i)) :
    (s.Nonempty → ‖N.material s‖ ≤ M₀) ∧ (∀ f, η * ‖f‖ ^ 2 ≤ (⟪f, N.material s f⟫_ℂ).im) ∧
      ∀ i ∈ s, N.blockProj s i ∘L N.material s = N.material s ∘L N.blockProj s i := by
  have hinner : ∀ f, ⟪f, N.material s f⟫_ℂ =
      ∑ i ∈ s, ⟪transfer (N.region s) (N.ball i) f, N.χ i (transfer (N.region s) (N.ball i) f)⟫_ℂ := by
    intro f
    conv_lhs => rw [← N.sum_blocks s f, sum_inner, N.sum_blocks s f]
    refine Finset.sum_congr rfl fun i hi => ?_
    change ⟪transfer (N.ball i) (N.region s) (transfer (N.region s) (N.ball i) f), N.material s f⟫_ℂ = _
    rw [inner_transfer, N.transfer_material s hi]
  refine ⟨fun hs => ?_, fun f => ?_, fun i hi => ?_⟩
  · obtain ⟨i₀, _⟩ := hs
    have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM i₀)
    refine ContinuousLinearMap.opNorm_le_bound _ hM₀ fun f => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← N.sum_norm_sq s (N.material s f), ← N.sum_norm_sq s f, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [N.transfer_material s hi, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((N.χ i).le_of_opNorm_le (hM i) _) 2
  · rw [hinner, Complex.im_sum, ← N.sum_norm_sq s f, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hdiss i _
  · classical
    ext f : 1
    change transfer _ _ (transfer _ _ (N.material s f)) = N.material s (transfer _ _ (transfer _ _ f))
    rw [N.transfer_material s hi, material, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
    · change _ = transfer _ _ (N.χ i (transfer _ _ (transfer _ _ (transfer _ _ f))))
      exact congrArg (fun u => transfer (N.ball i) (N.region s) (N.χ i u))
        (transfer_transfer _ _ (N.measurableSet_ball i) (N.measurableSet_region s) (N.ball_subset hi) (transfer (N.region s) (N.ball i) f)).symm
    · intro j hj hji
      have h1 := N.transfer_other s hj hi hji (transfer (N.region s) (N.ball i) f)
      exact (congrArg (fun u => transfer (N.ball j) (N.region s) (N.χ j u)) h1).trans
        ((congrArg (transfer (N.ball j) (N.region s)) (map_zero (N.χ j))).trans (map_zero _))
    · intro h
      exact absurd hi h

private theorem exists_pos_le (r : Fin M → ℝ) (hr : ∀ i, 0 < r i) : ∃ ρ > 0, ∀ i, ρ ≤ r i := by
  rcases isEmpty_or_nonempty (Fin M) with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min r
    exact ⟨r i, hr i, hi⟩

private theorem dist_balls (a b : ℝ) (cA cB x y : Space3) (hx : x ∈ Metric.closedBall cA a) (hy : y ∈ Metric.closedBall cB b) :
    dist cA cB - a - b ≤ dist x y := by
  have h1 : dist x cA ≤ a := hx
  have h2 : dist y cB ≤ b := hy
  have h3 := dist_triangle4 cA x y cB
  rw [dist_comm cA x] at h3
  linarith

/-- The body `A` is apart from the union of the relay balls. -/
theorem apart_region (a : ℝ) (cA : Space3) (hA : ∀ i, a + N.radius i < dist cA (N.center i)) :
    Apart (Metric.closedBall cA a) (N.region Finset.univ) := by
  obtain ⟨ρ, hρ, hle⟩ := exists_pos_le (fun i => dist cA (N.center i) - a - N.radius i) fun i => by linarith [hA i]
  refine ⟨Metric.isClosed_closedBall.measurableSet, N.measurableSet_region _, Metric.isBounded_closedBall, N.isBounded_region _, ρ, hρ,
    fun x hx y hy => ?_⟩
  obtain ⟨i, _, hyi⟩ := Set.mem_iUnion₂.1 hy
  exact (hle i).trans (dist_balls _ _ _ _ x y hx hyi)

theorem apart_balls {i j : Fin M} (hij : i ≠ j) : Apart (N.ball i) (N.ball j) :=
  ⟨N.measurableSet_ball i, N.measurableSet_ball j, Metric.isBounded_closedBall, Metric.isBounded_closedBall,
    dist (N.center i) (N.center j) - N.radius i - N.radius j, by linarith [N.disjoint i j hij], fun x hx y hy => dist_balls _ _ _ _ x y hx hy⟩

theorem _root_.MaxwellCapacity.Apart.symm {A B : Set Space3} (h : Apart A B) : Apart B A := by
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  exact ⟨h.measurable_right, h.measurable_left, h.bounded_right, h.bounded_left, ρ, hρ, fun x hx y hy => by
    rw [dist_comm]
    exact hd y hy x hx⟩

section Shapes

variable {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [NormedAddCommGroup E₄] [InnerProductSpace ℂ E₄]

private theorem comp_shape_right (S : E₃ →L[ℂ] E₄) (R : E₂ →L[ℂ] E₃) (T : E₁ →L[ℂ] E₂) (J : E₁ →L[ℂ] E₁) (hJ : ∀ f, J f = f) :
    (S ∘L R) ∘L T = S ∘L (R ∘L T ∘L J) := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, hJ]

private theorem comp_shape_left (J : E₄ →L[ℂ] E₄) (hJ : ∀ f, J f = f) (T : E₃ →L[ℂ] E₄) (S : E₂ →L[ℂ] E₃) (R : E₁ →L[ℂ] E₂) :
    T ∘L (S ∘L R) = (J ∘L T ∘L S) ∘L R := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, hJ]

private theorem comp_shape_both (S : E₂ →L[ℂ] E₃) (R : E₃ →L[ℂ] E₂) (T : E₃ →L[ℂ] E₃) (S' : E₁ →L[ℂ] E₃) (R' : E₃ →L[ℂ] E₁) :
    (S ∘L R) ∘L T ∘L (S' ∘L R') = S ∘L ((R ∘L T ∘L S') ∘L R') := rfl

end Shapes

private theorem leg_in (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) (cA : Space3) (hA : ∀ i, a + N.radius i < dist cA (N.center i))
    (i : Fin M) : HasSlope (N.blockProj Finset.univ i ∘L maxwellOp k (volume.restrict (Metric.closedBall cA a))
      (volume.restrict (N.region Finset.univ))) 2 (inversiveDist a (N.radius i) (dist cA (N.center i))) := by
  have hE : N.ball i ⊆ N.region Finset.univ := N.ball_subset (Finset.mem_univ i)
  have hR := N.measurableSet_region Finset.univ
  have hAm : MeasurableSet (Metric.closedBall cA a) := Metric.isClosed_closedBall.measurableSet
  have h2 := maxwellOp_restrict k _ _ _ _ (N.apart_region a cA hA) hAm (N.measurableSet_ball i) subset_rfl hE
  have h1 : N.blockProj Finset.univ i ∘L maxwellOp k (volume.restrict (Metric.closedBall cA a)) (volume.restrict (N.region Finset.univ)) =
      transfer (N.ball i) (N.region Finset.univ) ∘L
        maxwellOp k (volume.restrict (Metric.closedBall cA a)) (volume.restrict (N.ball i)) := by
    rw [h2, blockProj]
    exact comp_shape_right _ _ _ _ (transfer_self (Metric.closedBall cA a) hAm)
  rw [h1]
  refine HasSlope.congr_snum two_pos (inversiveDist_pos _ _ _ ha (N.radius_pos i) (hA i))
    (funext fun n => snum_transfer_comp _ _ (N.measurableSet_ball i) hR hE _ n) ?_
  exact hasSlope_ball_maxwell k a (N.radius i) hk ha (N.radius_pos i) cA (N.center i) (hA i)

private theorem leg_out (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) (cA : Space3) (hA : ∀ i, a + N.radius i < dist cA (N.center i))
    (i : Fin M) : HasSlope (maxwellOp k (volume.restrict (N.region Finset.univ)) (volume.restrict (Metric.closedBall cA a)) ∘L
      N.blockProj Finset.univ i) 2 (inversiveDist (N.radius i) a (dist (N.center i) cA)) := by
  have hE : N.ball i ⊆ N.region Finset.univ := N.ball_subset (Finset.mem_univ i)
  have hR := N.measurableSet_region Finset.univ
  have hAm : MeasurableSet (Metric.closedBall cA a) := Metric.isClosed_closedBall.measurableSet
  have hd : N.radius i + a < dist (N.center i) cA := by
    rw [dist_comm, add_comm]
    exact hA i
  have h2 := maxwellOp_restrict k _ _ _ _ (N.apart_region a cA hA).symm (N.measurableSet_ball i) hAm hE subset_rfl
  have h1 : maxwellOp k (volume.restrict (N.region Finset.univ)) (volume.restrict (Metric.closedBall cA a)) ∘L N.blockProj Finset.univ i =
      maxwellOp k (volume.restrict (N.ball i)) (volume.restrict (Metric.closedBall cA a)) ∘L transfer (N.region Finset.univ) (N.ball i) := by
    rw [h2, blockProj]
    exact comp_shape_left _ (transfer_self (Metric.closedBall cA a) hAm) _ _ _
  rw [h1]
  refine HasSlope.congr_snum two_pos (inversiveDist_pos _ _ _ (N.radius_pos i) ha hd)
    (funext fun n => snum_comp_transfer _ _ (N.measurableSet_ball i) hR hE _ n) ?_
  exact hasSlope_ball_maxwell k (N.radius i) a hk (N.radius_pos i) ha (N.center i) cA hd

private theorem leg_mid (k : ℝ) (hk : 0 < k) (i j : Fin M) (hij : i ≠ j) :
    HasSlope (N.blockProj Finset.univ j ∘L selfOp k (N.region Finset.univ) ∘L N.blockProj Finset.univ i) 2
      (inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j))) := by
  have hE : ∀ i, N.ball i ⊆ N.region Finset.univ := fun i => N.ball_subset (Finset.mem_univ i)
  have hR := N.measurableSet_region Finset.univ
  have h2 := (selfOp_restrict k hk _ _ _ hR (N.isBounded_region _) (N.measurableSet_ball i) (N.measurableSet_ball j) (hE i) (hE j)).2
    (N.apart_balls hij)
  have h1 : N.blockProj Finset.univ j ∘L selfOp k (N.region Finset.univ) ∘L N.blockProj Finset.univ i =
      transfer (N.ball j) (N.region Finset.univ) ∘L
        (maxwellOp k (volume.restrict (N.ball i)) (volume.restrict (N.ball j)) ∘L transfer (N.region Finset.univ) (N.ball i)) := by
    rw [← h2, blockProj, blockProj]
    exact comp_shape_both _ _ _ _ _
  rw [h1]
  refine HasSlope.congr_snum two_pos (inversiveDist_pos _ _ _ (N.radius_pos i) (N.radius_pos j) (N.disjoint i j hij))
    (funext fun n => (snum_transfer_comp _ _ (N.measurableSet_ball j) hR (hE j) _ n).trans
      (snum_comp_transfer _ _ (N.measurableSet_ball i) hR (hE i) _ n)) ?_
  exact hasSlope_ball_maxwell k (N.radius i) (N.radius j) hk (N.radius_pos i) (N.radius_pos j) (N.center i) (N.center j) (N.disjoint i j hij)

/-- The slopes of the legs. `A` and `B` are balls that do not meet the relays. -/
theorem leg_slopes (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) (cA : Space3) (hA : ∀ i, a + N.radius i < dist cA (N.center i)) :
    let P := N.blockProj Finset.univ
    let R := volume.restrict (N.region Finset.univ)
    (∀ i, HasSlope (P i ∘L maxwellOp k (ballVol cA a) R) 2 (inversiveDist a (N.radius i) (dist cA (N.center i)))) ∧
    (∀ i, HasSlope (maxwellOp k R (ballVol cA a) ∘L P i) 2 (inversiveDist (N.radius i) a (dist (N.center i) cA))) ∧
    ∀ i j, i ≠ j → HasSlope (P j ∘L selfOp k (N.region Finset.univ) ∘L P i) 2
      (inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j))) :=
  ⟨N.leg_in k hk a ha cA hA, N.leg_out k hk a ha cA hA, N.leg_mid k hk⟩

/-- The length of a chain that starts at the relay `i`. -/
private noncomputable def tailLength (B : Space3 × ℝ) (i : Fin M) (l : List (Fin M)) : ℝ :=
  chainLength ((N.center i, N.radius i) :: l.map (fun j => (N.center j, N.radius j)) ++ [B])

private theorem tailLength_eq (cB : Space3) (b : ℝ) (l : List (Fin M)) : ∀ i, N.tailLength (cB, b) i l =
    relayLength.go (fun i j => inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j)))
      (fun i => inversiveDist (N.radius i) b (dist (N.center i) cB)) i l := by
  induction l with
  | nil =>
      intro i
      simp [tailLength, chainLength, relayLength.go]
  | cons j l ih =>
      intro i
      change inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j)) + N.tailLength (cB, b) j l = _
      rw [ih j]
      rfl

theorem pathLength_eq (a b : ℝ) (cA cB : Space3) (l : List (Fin M)) (hl : l ≠ []) :
    N.pathLength (cA, a) (cB, b) l = relayLength (fun i => inversiveDist a (N.radius i) (dist cA (N.center i)))
      (fun i j => inversiveDist (N.radius i) (N.radius j) (dist (N.center i) (N.center j)))
      (fun i => inversiveDist (N.radius i) b (dist (N.center i) cB)) l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons i l =>
      change inversiveDist a (N.radius i) (dist cA (N.center i)) + N.tailLength (cB, b) i l = _
      rw [N.tailLength_eq]
      rfl

end RelaySystem

end MaxwellCapacity
