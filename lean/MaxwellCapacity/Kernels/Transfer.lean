/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.KernelFamilies
public import MaxwellCapacity.Relays.NetworkDefs

/-! Fields on a set and on a larger set: extension by zero, restriction, and the kernel operators between smaller sets. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

theorem restrictField_coe (C : Set Space3) (f : Lp Vec3 2 (volume : Measure Space3)) : restrictField C f =ᵐ[volume.restrict C] f :=
  LpToLpRestrictCLM_coeFn ℂ C f

/-- The adjoint of the restriction is the extension by zero. -/
theorem adjoint_restrictField_coe (C : Set Space3) (hC : MeasurableSet C) (g : Lp Vec3 2 (volume.restrict C)) :
    ContinuousLinearMap.adjoint (restrictField C) g =ᵐ[volume] C.indicator g := by
  have hm : MemLp (C.indicator g) 2 (volume : Measure Space3) := (memLp_indicator_iff_restrict hC.nullMeasurableSet).2 (Lp.memLp g)
  have h1 : ContinuousLinearMap.adjoint (restrictField C) g = hm.toLp _ := by
    refine ext_inner_right ℂ fun f => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    have h2 : ∫ x in C, ⟪g x, restrictField C f x⟫_ℂ = ∫ x in C, ⟪g x, f x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [restrictField_coe C f] with x hx
      rw [hx]
    rw [h2, ← integral_indicator hC]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxC : x ∈ C
    · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem hxC]
    · rw [Set.indicator_of_notMem hxC, Set.indicator_of_notMem hxC, inner_zero_left]
  rw [h1]
  exact hm.coeFn_toLp

theorem transfer_coe (A B : Set Space3) (hA : MeasurableSet A) (f : Lp Vec3 2 (volume.restrict A)) :
    transfer A B f =ᵐ[volume.restrict B] A.indicator f := by
  filter_upwards [restrictField_coe B (ContinuousLinearMap.adjoint (restrictField A) f),
    ae_restrict_of_ae (adjoint_restrictField_coe A hA f)] with x h1 h2
  change restrictField B (ContinuousLinearMap.adjoint (restrictField A) f) x = _
  rw [h1, h2]

theorem adjoint_transfer (A B : Set Space3) : ContinuousLinearMap.adjoint (transfer A B) = transfer B A := by
  rw [transfer, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem inner_transfer (A B : Set Space3) (f : Lp Vec3 2 (volume.restrict A)) (g : Lp Vec3 2 (volume.restrict B)) :
    ⟪transfer A B f, g⟫_ℂ = ⟪f, transfer B A g⟫_ℂ := by
  rw [← adjoint_transfer A B, ContinuousLinearMap.adjoint_inner_right]

theorem transfer_self (A : Set Space3) (hA : MeasurableSet A) (f : Lp Vec3 2 (volume.restrict A)) : transfer A A f = f := by
  refine Lp.ext ?_
  filter_upwards [transfer_coe A A hA f, ae_restrict_mem hA] with x h1 hx
  rw [h1, Set.indicator_of_mem hx]

/-- Out and back. -/
theorem transfer_transfer (A B : Set Space3) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (f : Lp Vec3 2 (volume.restrict A)) : transfer B A (transfer A B f) = f := by
  refine Lp.ext ?_
  filter_upwards [transfer_coe B A hB (transfer A B f), ae_restrict_of_ae_restrict_of_subset hAB (transfer_coe A B hA f), ae_restrict_mem hA]
    with x h1 h2 hx
  rw [h1, Set.indicator_of_mem (hAB hx), h2, Set.indicator_of_mem hx]

theorem norm_transfer (A B : Set Space3) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (f : Lp Vec3 2 (volume.restrict A)) :
    ‖transfer A B f‖ = ‖f‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (transfer A B)).2 ?_ f
  rw [adjoint_transfer]
  exact ContinuousLinearMap.ext fun g => transfer_transfer A B hA hB hAB g

theorem norm_transfer_le (A B : Set Space3) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (g : Lp Vec3 2 (volume.restrict B)) :
    ‖transfer B A g‖ ≤ ‖g‖ := by
  have h1 : ‖transfer B A g‖ ^ 2 ≤ ‖transfer B A g‖ * ‖g‖ := by
    have h2 : ‖⟪transfer A B (transfer B A g), g⟫_ℂ‖ = ‖transfer B A g‖ ^ 2 := by
      rw [inner_transfer, inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    rw [← h2]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_transfer A B hA hB hAB]
  rcases (norm_nonneg (transfer B A g)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h1
    exact le_of_mul_le_mul_left h1 h0

/-- The transfer into a larger set as an isometry. -/
noncomputable def transferIso (A B : Set Space3) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    Lp Vec3 2 (volume.restrict A) →ₗᵢ[ℂ] Lp Vec3 2 (volume.restrict B) where
  toLinearMap := (transfer A B).toLinearMap
  norm_map' := norm_transfer A B hA hB hAB

theorem snum_transfer_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A B : Set Space3) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (T : E →L[ℂ] Lp Vec3 2 (volume.restrict A)) (n : ℕ) :
    snum (transfer A B ∘L T) n = snum T n :=
  snum_isometry_comp (transferIso A B hA hB hAB) T n

theorem snum_comp_transfer {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A B : Set Space3) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (T : Lp Vec3 2 (volume.restrict A) →L[ℂ] F) (n : ℕ) :
    snum (T ∘L transfer B A) n = snum T n := by
  have h1 := snum_comp_adjoint_isometry (transferIso A B hA hB hAB) T n
  have h2 : ContinuousLinearMap.adjoint (transferIso A B hA hB hAB).toContinuousLinearMap = transfer B A := adjoint_transfer A B
  rwa [h2] at h1

/-- An integral operator between smaller sets is a compression. -/
theorem HasMatrixKernel.compress {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {A B A' B' : Set Space3}
    {T : Lp Vec3 2 (volume.restrict A) →L[ℂ] Lp Vec3 2 (volume.restrict B)} (hT : HasMatrixKernel κ T) (hB : MeasurableSet B)
    (hA' : MeasurableSet A') (hB' : MeasurableSet B') (hAA : A' ⊆ A) (hBB : B' ⊆ B) :
    HasMatrixKernel κ (transfer B B' ∘L T ∘L transfer A' A) := by
  intro f
  filter_upwards [transfer_coe B B' hB (T (transfer A' A f)), ae_restrict_of_ae_restrict_of_subset hBB (hT (transfer A' A f)),
    ae_restrict_mem hB'] with x h1 h2 hx
  change transfer B B' (T (transfer A' A f)) x = _
  rw [h1, Set.indicator_of_mem (hBB hx), h2]
  have h3 : ∫ y in A, WithLp.toLp 2 ((κ (x - y)).mulVec (transfer A' A f y)) =
      ∫ y in A, A'.indicator (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y))) y := by
    refine integral_congr_ae ?_
    filter_upwards [transfer_coe A' A hA' f] with y hy
    rw [hy]
    by_cases hyA : y ∈ A'
    · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA]
    · rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyA]
      have h4 : (κ (x - y)).mulVec ((0 : Vec3) : Fin 3 → ℂ) = 0 := Matrix.mulVec_zero _
      change WithLp.toLp 2 ((κ (x - y)).mulVec ((0 : Vec3) : Fin 3 → ℂ)) = 0
      rw [h4]
      rfl
  rw [h3, setIntegral_indicator hA', Set.inter_eq_right.2 hAA]

theorem Apart.subset {A B A' B' : Set Space3} (h : Apart A B) (hA : MeasurableSet A') (hB : MeasurableSet B') (hAA : A' ⊆ A) (hBB : B' ⊆ B) :
    Apart A' B' := by
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  exact ⟨hA, hB, h.bounded_left.subset hAA, h.bounded_right.subset hBB, ρ, hρ, fun x hx y hy => hd x (hAA hx) y (hBB hy)⟩

/-- The electric operator between separated sets has its kernel. -/
theorem hasMatrixKernel_maxwellOp (k : ℝ) (A B : Set Space3) (h : Apart A B) :
    HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict A) (volume.restrict B)) := by
  intro f
  have h1 := (isKernelFamily_maxwell k).apply A B h f
  simpa only [KernelBasics.dyadicKernel_apply] using h1

end MaxwellCapacity
