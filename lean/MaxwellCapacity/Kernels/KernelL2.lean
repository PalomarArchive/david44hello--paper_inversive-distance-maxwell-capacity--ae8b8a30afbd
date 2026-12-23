/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelBasics

/-! A square estimate for the norm of a matrix kernel gives a bounded operator on square integrable fields. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

theorem stronglyMeasurable_kernel (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j)
    (f : Space3 → Vec3) (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : Space3 × Space3 => (WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3) := by
  have h0 : Measurable κ := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hκ i j
  have h1 : Measurable fun p : Space3 × Space3 => (Matrix.toEuclideanCLM (𝕜 := ℂ) (κ (p.1 - p.2)) : Vec3 →L[ℂ] Vec3) :=
    KernelBasics.matrix_toEuclideanCLM_continuous.measurable.comp (h0.comp (measurable_fst.sub measurable_snd))
  exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec3) (F := Vec3)).continuous.comp_stronglyMeasurable
    (h1.stronglyMeasurable.prodMk (hf.comp_measurable measurable_snd))

private theorem sq_eLpNorm {μ : Measure Space3} {g : Space3 → Vec3} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hg
  simpa using h

private theorem le_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
  simpa using h1

/-- The integral operator of a matrix kernel is defined almost everywhere and bounded on `L²`, if the integrals of the norm of the
kernel satisfy the square estimate. -/
theorem matrixKernel_estimates_of_norm_square
    (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hκ : ∀ i j, Measurable fun z => κ z i j)
    (C : Set Space3)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hsquare : ∀ f : Lp Vec3 2 (volume.restrict C),
      (∫⁻ x in C,
        (∫⁻ y in C,
          ‖WithLp.toLp 2 ((κ (x - y)).mulVec (f y))‖ₑ) ^ 2) ≤
        ENNReal.ofReal B ^ 2 * ∫⁻ y in C, ‖f y‖ₑ ^ 2) :
    (∀ f : Lp Vec3 2 (volume.restrict C), ∀ᵐ x ∂volume.restrict C,
      Integrable (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y)))
        (volume.restrict C)) ∧
    ∃ hLp : ∀ f : Lp Vec3 2 (volume.restrict C),
      MemLp (fun x => ∫ y,
        WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂volume.restrict C)
        2 (volume.restrict C),
      ∀ f : Lp Vec3 2 (volume.restrict C),
        ‖(hLp f).toLp (fun x => ∫ y,
          WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂volume.restrict C)‖
          ≤ B * ‖f‖ := by
  have hsm := fun f : Lp Vec3 2 (volume.restrict C) => stronglyMeasurable_kernel κ hκ f (Lp.stronglyMeasurable f)
  have hf2 : ∀ f : Lp Vec3 2 (volume.restrict C), ∫⁻ y in C, ‖f y‖ₑ ^ 2 = eLpNorm f 2 (volume.restrict C) ^ 2 := fun f =>
    (sq_eLpNorm (Lp.aestronglyMeasurable f)).symm
  have hint : ∀ f : Lp Vec3 2 (volume.restrict C), ∀ᵐ x ∂volume.restrict C,
      Integrable (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y))) (volume.restrict C) := by
    intro f
    have hm : Measurable fun x => ∫⁻ y in C, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ := (hsm f).enorm.lintegral_prod_right'
    have hfin : ∫⁻ x in C, (∫⁻ y in C, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ) ^ 2 ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (hsquare f)
      rw [hf2]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))
    filter_upwards [ae_lt_top (hm.pow_const 2) hfin] with x hx
    refine ⟨((hsm f).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    exact (ENNReal.pow_lt_top_iff.1 hx).resolve_right two_ne_zero
  have hout : ∀ f : Lp Vec3 2 (volume.restrict C), StronglyMeasurable fun x => ∫ y in C, (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3) :=
    fun f => (hsm f).integral_prod_right'
  have hle : ∀ f : Lp Vec3 2 (volume.restrict C), eLpNorm (fun x => ∫ y in C, (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)) 2
      (volume.restrict C) ≤ ENNReal.ofReal B * eLpNorm f 2 (volume.restrict C) := by
    intro f
    refine le_of_sq_le ?_
    rw [sq_eLpNorm (hout f).aestronglyMeasurable, mul_pow, ← hf2]
    refine le_trans (lintegral_mono fun x => ?_) (hsquare f)
    exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
  have htop : ∀ f : Lp Vec3 2 (volume.restrict C), ENNReal.ofReal B * eLpNorm f 2 (volume.restrict C) ≠ ∞ := fun f =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hL : ∀ f : Lp Vec3 2 (volume.restrict C), MemLp (fun x => ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂volume.restrict C) 2
      (volume.restrict C) := fun f => lt_of_le_of_lt (hle f) (htop f).lt_top
  refine ⟨hint, hL, fun f => ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def]
  refine (ENNReal.toReal_mono (htop f) (hle f)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]

end MaxwellCapacity
