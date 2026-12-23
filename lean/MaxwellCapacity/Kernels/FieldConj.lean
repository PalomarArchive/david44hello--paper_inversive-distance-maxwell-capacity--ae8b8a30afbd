/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Relays.NetworkDefs

/-! Complex conjugation of square integrable fields. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

private theorem continuous_conjVec : Continuous fun v : Vec3 => (WithLp.toLp 2 fun i => starRingEnd ℂ (v i) : Vec3) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))

private theorem norm_conjVec (v : Vec3) : ‖(WithLp.toLp 2 fun i => starRingEnd ℂ (v i) : Vec3)‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq]

/-- Conjugation of the components as a bounded antilinear map. -/
private theorem exists_conj_map (μ : Measure Space3) : ∃ κ : Lp Vec3 2 μ →L⋆[ℂ] Lp Vec3 2 μ,
    ∀ f, κ f =ᵐ[μ] fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (f x i) := by
  have hm : ∀ f : Lp Vec3 2 μ, MemLp (fun x => (WithLp.toLp 2 fun i => starRingEnd ℂ (f x i) : Vec3)) 2 μ := fun f =>
    (Lp.memLp f).of_le (continuous_conjVec.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x => (norm_conjVec (f x)).le)
  let κ₀ : Lp Vec3 2 μ →ₛₗ[starRingEnd ℂ] Lp Vec3 2 μ :=
    { toFun := fun f => (hm f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        ext i
        change starRingEnd ℂ ((f + g) x i) = starRingEnd ℂ (f x i) + starRingEnd ℂ (g x i)
        rw [h4]
        exact map_add _ _ _
      map_smul' := fun z f => by
        refine Lp.ext ?_
        filter_upwards [(hm (z • f)).coeFn_toLp, (hm f).coeFn_toLp, Lp.coeFn_smul z f,
          Lp.coeFn_smul (starRingEnd ℂ z) ((hm f).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2]
        ext i
        change starRingEnd ℂ ((z • f) x i) = starRingEnd ℂ z * starRingEnd ℂ (f x i)
        rw [h3]
        exact map_mul _ _ _ }
  refine ⟨κ₀.mkContinuous 1 fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(hm f).coeFn_toLp] with x hx
  change ‖(hm f).toLp _ x‖ ≤ ‖f x‖
  rw [hx]
  exact (norm_conjVec (f x)).le

/-- Complex conjugation of fields, and the bilinear product. -/
theorem exists_fieldConj_bilin (μ : Measure Space3) : ∃ κ : Lp Vec3 2 μ →L⋆[ℂ] Lp Vec3 2 μ, IsConjugation κ ∧
    (∀ f, κ f =ᵐ[μ] fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (f x i)) ∧ ∀ f g, bilin f g = ⟪κ f, g⟫_ℂ := by
  obtain ⟨κ, hκ⟩ := exists_conj_map μ
  have hinv : ∀ f, κ (κ f) = f := by
    intro f
    refine Lp.ext ?_
    filter_upwards [hκ (κ f), hκ f] with x h1 h2
    rw [h1, h2]
    ext i
    simp
  have hbil : ∀ f g, bilin f g = ⟪κ f, g⟫_ℂ := by
    intro f g
    rw [bilin, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hκ f] with x h1
    rw [h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply, mul_comm]
  have hconj : IsConjugation κ := by
    refine ⟨hinv, fun f g => ?_⟩
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hκ f, hκ g] with x h1 h2
    rw [h1, h2, PiLp.inner_apply, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply]
  exact ⟨κ, hconj, hκ, hbil⟩

/-- Complex conjugation of fields, and reciprocity. -/
theorem exists_fieldConj (μ : Measure Space3) : ∃ κ : Lp Vec3 2 μ →L⋆[ℂ] Lp Vec3 2 μ, IsConjugation κ ∧
    (∀ f, κ f =ᵐ[μ] fun x => WithLp.toLp 2 fun i => starRingEnd ℂ (f x i)) ∧
    ∀ T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ, PassiveRelay.Reciprocal κ T ↔ IsReciprocal T := by
  obtain ⟨κ, hconj, hκ, hbil⟩ := exists_fieldConj_bilin μ
  refine ⟨κ, hconj, hκ, fun T => ?_⟩
  constructor
  · intro h f g
    rw [hbil, hbil, ← h f, hconj.involutive, ContinuousLinearMap.adjoint_inner_left]
  · intro h f
    have h1 : κ (T f) = ContinuousLinearMap.adjoint T (κ f) := by
      refine ext_inner_right ℂ fun g => ?_
      rw [← hbil, h, hbil, ContinuousLinearMap.adjoint_inner_left]
    change κ (ContinuousLinearMap.adjoint T (κ f)) = T f
    rw [← h1, hconj.involutive]

end MaxwellCapacity
