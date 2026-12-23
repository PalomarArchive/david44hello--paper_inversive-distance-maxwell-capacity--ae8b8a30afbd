/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! Two facts on complex Gaussian noise: the divergence of an affine image, and invariance under unitary maps. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace MaxwellCapacity

instance : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  refine ⟨?_⟩
  rw [Measure.map_apply
    Complex.measurableEquivRealProd.symm.measurable MeasurableSet.univ]
  simp

instance (n : ℕ) : IsProbabilityMeasure (noiseLaw n) := by
  unfold noiseLaw
  infer_instance

private theorem capGauss_absolutelyContinuous
    (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ :=
  (gaussianReal_absolutelyContinuous m₁ hv₁).trans
    (gaussianReal_absolutelyContinuous' m₂ hv₂)

private theorem capGauss_llr_ae_volume
    (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[volume]
      fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) -
        (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂) := by
  have hac₂ : volume ≪ gaussianReal m₂ v₂ :=
    gaussianReal_absolutelyContinuous' m₂ hv₂
  have hdiv :
      (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[volume]
        fun x ↦ (gaussianReal m₁ v₁).rnDeriv volume x /
          (gaussianReal m₂ v₂).rnDeriv volume x :=
    hac₂.ae_le
      (Measure.rnDeriv_eq_div
        (gaussianReal_absolutelyContinuous m₁ hv₁)
        (gaussianReal_absolutelyContinuous m₂ hv₂))
  filter_upwards [hdiv, rnDeriv_gaussianReal m₁ v₁,
    rnDeriv_gaussianReal m₂ v₂] with x hx h₁ h₂
  have hp₁ : 0 < gaussianPDFReal m₁ v₁ x :=
    gaussianPDFReal_pos m₁ v₁ x hv₁
  have hp₂ : 0 < gaussianPDFReal m₂ v₂ x :=
    gaussianPDFReal_pos m₂ v₂ x hv₂
  have hv₁' : (0 : ℝ) < v₁ :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rw [llr, hx, h₁, h₂, ENNReal.toReal_div,
    toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div hp₁.ne' hp₂.ne',
    gaussianPDFReal, gaussianPDFReal,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hv₁'.ne',
    Real.log_mul (by positivity) hv₂'.ne',
    Real.log_div hv₂'.ne' hv₁'.ne']
  ring

private theorem capGauss_integral_sub_sq (m c : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, (x - c) ^ 2 ∂gaussianReal m v) =
      (v : ℝ) + (m - c) ^ 2 := by
  have hid : MemLp id 2 (gaussianReal m v) :=
    memLp_id_gaussianReal 2
  have hid_int : Integrable id (gaussianReal m v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hsq :
      Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) :=
    hid.integrable_sq
  have hlin :
      Integrable (fun x : ℝ => (2 * c) * x) (gaussianReal m v) :=
    hid_int.const_mul (2 * c)
  have hconst :
      Integrable (fun _x : ℝ => c ^ 2) (gaussianReal m v) :=
    integrable_const _
  have hsecond :
      (∫ x : ℝ, x ^ 2 ∂gaussianReal m v) = (v : ℝ) + m ^ 2 := by
    have hvar := variance_eq_sub hid
    rw [variance_id_gaussianReal] at hvar
    change (v : ℝ) =
      (∫ x : ℝ, x ^ 2 ∂gaussianReal m v) -
        (∫ x : ℝ, x ∂gaussianReal m v) ^ 2 at hvar
    rw [integral_id_gaussianReal] at hvar
    linarith only [hvar]
  calc
    (∫ x : ℝ, (x - c) ^ 2 ∂gaussianReal m v) =
        ∫ x : ℝ, (x ^ 2 - (2 * c) * x) + c ^ 2
          ∂gaussianReal m v := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = (∫ x : ℝ, x ^ 2 ∂gaussianReal m v) -
        (2 * c) * (∫ x : ℝ, x ∂gaussianReal m v) + c ^ 2 := by
      have hadd := integral_add (hsq.sub hlin) hconst
      have hsub := integral_sub hsq hlin
      simp only [Pi.sub_apply, Pi.add_apply] at hadd hsub
      rw [hadd, hsub, integral_const_mul]
      simp
    _ = (v : ℝ) + (m - c) ^ 2 := by
      rw [hsecond, integral_id_gaussianReal]
      ring

/-- The divergence of two real Gaussian laws. -/
theorem klDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / v₂ - 1)) := by
  have hac : gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ :=
    capGauss_absolutelyContinuous m₁ m₂ hv₁ hv₂
  have hllr :
      llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁]
        fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) -
          (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂) :=
    (gaussianReal_absolutelyContinuous m₁ hv₁).ae_le
      (capGauss_llr_ae_volume m₁ m₂ hv₁ hv₂)
  have hsq₁ :
      Integrable (fun x : ℝ => (x - m₁) ^ 2) (gaussianReal m₁ v₁) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const m₁)).integrable_sq
  have hsq₂ :
      Integrable (fun x : ℝ => (x - m₂) ^ 2) (gaussianReal m₁ v₁) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const m₂)).integrable_sq
  have hconst :
      Integrable
        (fun _x : ℝ => 2⁻¹ * Real.log ((v₂ : ℝ) / v₁))
        (gaussianReal m₁ v₁) :=
    integrable_const _
  have hint_formula :
      Integrable
        (fun x : ℝ => 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) -
          (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂))
        (gaussianReal m₁ v₁) :=
    (hconst.sub (hsq₁.div_const _)).add (hsq₂.div_const _)
  have hint :
      Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂))
        (gaussianReal m₁ v₁) :=
    hint_formula.congr hllr.symm
  have hfinite :
      klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ⊤ :=
    klDiv_ne_top hac hint
  have hconstant :
      (∫ _x : ℝ, 2⁻¹ * Real.log ((v₂ : ℝ) / v₁)
        ∂gaussianReal m₁ v₁) =
        2⁻¹ * Real.log ((v₂ : ℝ) / v₁) := by
    simp
  have hIntegral :
      (∫ x : ℝ, llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) x
        ∂gaussianReal m₁ v₁) =
        2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
          ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / v₂ - 1) := by
    have hadd :=
      integral_add
        (hconst.sub (hsq₁.div_const (2 * (v₁ : ℝ))))
        (hsq₂.div_const (2 * (v₂ : ℝ)))
    have hsub :=
      integral_sub hconst (hsq₁.div_const (2 * (v₁ : ℝ)))
    simp only [Pi.sub_apply, Pi.add_apply] at hadd hsub
    rw [integral_congr_ae hllr, hadd, hsub,
      hconstant, integral_div, integral_div,
      capGauss_integral_sub_sq, capGauss_integral_sub_sq]
    simp only [sub_self, pow_two, zero_mul, add_zero]
    have hv₁' : (v₁ : ℝ) ≠ 0 := by
      exact_mod_cast hv₁
    have hv₂' : (v₂ : ℝ) ≠ 0 := by
      exact_mod_cast hv₂
    field_simp [hv₁', hv₂'] <;> ring
  calc
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
        ENNReal.ofReal
          (klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ = ENNReal.ofReal
        (∫ x : ℝ, llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) x
          ∂gaussianReal m₁ v₁) := by
      rw [toReal_klDiv_of_measure_eq hac (by simp)]
    _ = ENNReal.ofReal
        (2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
          ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / v₂ - 1)) :=
      congrArg ENNReal.ofReal hIntegral

private theorem capGauss_klDiv_map_equiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hcomp : (e.symm : β → α) ∘ (e : α → β) = id := by
    funext x
    exact e.symm_apply_apply x
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  simpa only [Measure.map_map e.symm.measurable e.measurable,
    hcomp, Measure.map_id] using h

private theorem capGauss_coordinate_divergence
    (c u : ℝ) (hu : 0 < u) :
    klDiv (gaussianReal 0 (1 / 2))
        (gaussianReal (-c) (u.toNNReal / 2)) =
      ENNReal.ofReal
        (2⁻¹ * (Real.log u + (1 + 2 * c ^ 2) / u - 1)) := by
  have huc : ((u.toNNReal / 2 : ℝ≥0) : ℝ) = u / 2 := by
    simp [Real.toNNReal_of_nonneg hu.le]
  have hv : (u.toNNReal / 2 : ℝ≥0) ≠ 0 := by
    intro h
    have hz : u / 2 = (0 : ℝ) := by
      rw [← huc, h]
      rfl
    linarith
  have hratio :
      ((u.toNNReal / 2 : ℝ≥0) : ℝ) /
        ((1 / 2 : ℝ≥0) : ℝ) = u := by
    rw [huc]
    norm_num <;> ring
  have hquot :
      (((1 / 2 : ℝ≥0) : ℝ) + (0 - (-c)) ^ 2) /
          ((u.toNNReal / 2 : ℝ≥0) : ℝ) =
        (1 + 2 * c ^ 2) / u := by
    rw [huc]
    norm_num <;> field_simp [hu.ne'] <;> ring
  simpa only [hratio, hquot] using
    (klDiv_gaussianReal 0 (-c)
      (v₁ := (1 / 2 : ℝ≥0)) (v₂ := u.toNNReal / 2)
      (by norm_num) hv)

private theorem capGauss_coordinate_nonneg
    (c u : ℝ) (hu : 0 < u) :
    0 ≤ 2⁻¹ * (Real.log u + (1 + 2 * c ^ 2) / u - 1) := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog
  have hbase : 0 ≤ Real.log u + (1 : ℝ) / u - 1 := by
    rw [one_div]
    linarith
  have hsquare : 0 ≤ (2 * c ^ 2) / u :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hu.le
  have hsplit :
      (1 + 2 * c ^ 2) / u = 1 / u + (2 * c ^ 2) / u :=
    add_div _ _ _
  apply mul_nonneg (by norm_num)
  rw [hsplit]
  linarith

/-- The scalar pushforward needed for each real coordinate. -/
private theorem capGauss_real_affine_map
    (c u : ℝ) (hu : 0 < u) :
    (gaussianReal 0 (1 / 2)).map (fun x : ℝ => √u * x - c) =
      gaussianReal (-c) (u.toNNReal / 2) := by
  have hv :
      NNReal.mk ((Real.sqrt u) ^ 2) (sq_nonneg (Real.sqrt u)) *
          (1 / 2 : ℝ≥0) =
        (u.toNNReal / 2 : ℝ≥0) := by
    apply NNReal.eq
    change (√u) ^ 2 * ((1 / 2 : ℝ≥0) : ℝ) =
      ((u.toNNReal / 2 : ℝ≥0) : ℝ)
    simp [Real.sq_sqrt hu.le, Real.toNNReal_of_nonneg hu.le,
      div_eq_mul_inv]
  calc
    (gaussianReal 0 (1 / 2)).map (fun x : ℝ => √u * x - c) =
        ((gaussianReal 0 (1 / 2)).map
          (fun x : ℝ => √u * x)).map (fun x : ℝ => x - c) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = gaussianReal (-c) (u.toNNReal / 2) := by
      rw [gaussianReal_map_const_mul, gaussianReal_map_sub_const]
      simp only [mul_zero, zero_sub, hv]

/-- Additivity of divergence for two real probability laws. -/
private theorem capGauss_klDiv_prod
    (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) =
      klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  have hchain := klDiv_compProd_eq_add μ₁ ν₁
    (Kernel.const ℝ μ₂) (Kernel.const ℝ ν₂)
  have hleft := klDiv_compProd_left μ₂ ν₂ (Kernel.const ℝ μ₁)
  simp only [Measure.compProd_const] at hchain hleft
  have hswap := capGauss_klDiv_map_equiv
    (μ₁.prod μ₂) (μ₁.prod ν₂)
    (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
  change
    klDiv ((μ₁.prod μ₂).map Prod.swap)
        ((μ₁.prod ν₂).map Prod.swap) =
      klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) at hswap
  rw [Measure.prod_swap, Measure.prod_swap] at hswap
  calc
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) =
        klDiv μ₁ ν₁ + klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) := hchain
    _ = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
      rw [← hswap, hleft]

/-- The complex affine pushforward expressed in real coordinates. -/
private theorem capGauss_affine_map
    (b : ℂ) (u : ℝ) (hu : 0 < u) :
    complexGaussian.map (fun z => (√u : ℂ) * z - b) =
      ((gaussianReal (-b.re) (u.toNNReal / 2)).prod
        (gaussianReal (-b.im) (u.toNNReal / 2))).map
          Complex.measurableEquivRealProd.symm := by
  let μ : Measure ℝ := gaussianReal 0 (1 / 2)
  let e : (ℝ × ℝ) ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm
  let f : ℝ → ℝ := fun x => √u * x - b.re
  let g : ℝ → ℝ := fun x => √u * x - b.im
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  have he_re (p : ℝ × ℝ) : (e p).re = p.1 := by
    exact congrArg Prod.fst (e.symm_apply_apply p)
  have he_im (p : ℝ × ℝ) : (e p).im = p.2 := by
    exact congrArg Prod.snd (e.symm_apply_apply p)
  have hfun :
      (fun z : ℂ => (√u : ℂ) * z - b) ∘ (e : ℝ × ℝ → ℂ) =
        (e : ℝ × ℝ → ℂ) ∘ Prod.map f g := by
    funext p
    apply Complex.ext <;>
      simp [Function.comp_apply, he_re, he_im, f, g,
        Complex.mul_re, Complex.mul_im]
  have hfmap :
      μ.map f = gaussianReal (-b.re) (u.toNNReal / 2) :=
    capGauss_real_affine_map b.re u hu
  have hgmap :
      μ.map g = gaussianReal (-b.im) (u.toNNReal / 2) :=
    capGauss_real_affine_map b.im u hu
  calc
    complexGaussian.map (fun z => (√u : ℂ) * z - b) =
        (μ.prod μ).map
          ((fun z : ℂ => (√u : ℂ) * z - b) ∘
            (e : ℝ × ℝ → ℂ)) := by
      exact Measure.map_map (by fun_prop) e.measurable
    _ = (μ.prod μ).map
        ((e : ℝ × ℝ → ℂ) ∘ Prod.map f g) := by
      rw [hfun]
    _ = ((μ.map f).prod (μ.map g)).map e := by
      rw [Measure.map_prod_map μ μ hf hg,
        Measure.map_map e.measurable (by fun_prop)]
    _ = ((gaussianReal (-b.re) (u.toNNReal / 2)).prod
        (gaussianReal (-b.im) (u.toNNReal / 2))).map e := by
      rw [hfmap, hgmap]

/-- The remaining measure-theoretic reduction to the two real coordinates. -/
private theorem capGauss_affine_klDiv_coordinates
    (b : ℂ) (u : ℝ) (hu : 0 < u) :
    klDiv complexGaussian
        (complexGaussian.map (fun z => (√u : ℂ) * z - b)) =
      klDiv (gaussianReal 0 (1 / 2))
          (gaussianReal (-b.re) (u.toNNReal / 2)) +
        klDiv (gaussianReal 0 (1 / 2))
          (gaussianReal (-b.im) (u.toNNReal / 2)) := by
  rw [capGauss_affine_map b u hu]
  unfold complexGaussian
  rw [capGauss_klDiv_map_equiv]
  exact capGauss_klDiv_prod _ _ _ _

theorem klDiv_complexGaussian_affine (b : ℂ) (u : ℝ) (hu : 0 < u) :
    klDiv complexGaussian (complexGaussian.map (fun z => (√u : ℂ) * z - b)) =
      ENNReal.ofReal (Real.log u + (1 + ‖b‖ ^ 2) / u - 1) := by
  rw [capGauss_affine_klDiv_coordinates b u hu,
    capGauss_coordinate_divergence b.re u hu,
    capGauss_coordinate_divergence b.im u hu,
    ← ENNReal.ofReal_add
      (capGauss_coordinate_nonneg b.re u hu)
      (capGauss_coordinate_nonneg b.im u hu)]
  apply congrArg ENNReal.ofReal
  have hnorm : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm]
  ring

/-- A real-linear functional on `ℂ` is determined by its values at `1` and `I`. -/
private theorem capGauss_apply_complex
    (L : StrongDual ℝ ℂ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) :=
      congrArg L hz.symm
    _ = z.re * L 1 + z.im * L Complex.I := by
      simp only [map_add, map_smul, smul_eq_mul]

/-- The corresponding coordinate expansion for a functional on the noise space. -/
private theorem capGauss_apply_pi_complex
    {n : ℕ} (L : StrongDual ℝ (Fin n → ℂ)) (z : Fin n → ℂ) :
    L z =
      ∑ i : Fin n,
        ((z i).re * L (Pi.single i 1) +
          (z i).im * L (Pi.single i Complex.I)) := by
  classical
  have hz : (∑ i : Fin n, Pi.single i (z i)) = z := by
    funext j
    simp
  calc
    L z = L (∑ i : Fin n, Pi.single i (z i)) :=
      congrArg L hz.symm
    _ = ∑ i : Fin n, L (Pi.single i (z i)) := by
      rw [map_sum]
    _ = ∑ i : Fin n,
        ((z i).re * L (Pi.single i 1) +
          (z i).im * L (Pi.single i Complex.I)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact capGauss_apply_complex
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i))
        (z i)

/-- A real-linear functional on `ℝ` is scalar multiplication. -/
private theorem capGauss_realDual_eq
    (L : StrongDual ℝ ℝ) :
    L = (L 1) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  change L x = L 1 * x
  have h : L (x • (1 : ℝ)) = x • L 1 := map_smul L x 1
  simpa [smul_eq_mul, mul_comm] using h

/-- The characteristic function of one complex coordinate factors into its two
real Gaussian characteristic functions. -/
private theorem capGauss_charFunDual_complexGaussian
    (L : StrongDual ℝ ℂ) :
    charFunDual complexGaussian L =
      charFunDual (gaussianReal 0 (1 / 2))
          ((L 1) • ContinuousLinearMap.id ℝ ℝ) *
        charFunDual (gaussianReal 0 (1 / 2))
          ((L Complex.I) • ContinuousLinearMap.id ℝ ℝ) := by
  let e : (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hleft :
      (L.comp e).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) =
        (L 1) • ContinuousLinearMap.id ℝ ℝ := by
    calc
      (L.comp e).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) =
          (((L.comp e).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) •
            ContinuousLinearMap.id ℝ ℝ :=
        capGauss_realDual_eq _
      _ = (L 1) • ContinuousLinearMap.id ℝ ℝ := by
        rfl
  have hright :
      (L.comp e).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
        (L Complex.I) • ContinuousLinearMap.id ℝ ℝ := by
    calc
      (L.comp e).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
          (((L.comp e).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1) •
            ContinuousLinearMap.id ℝ ℝ :=
        capGauss_realDual_eq _
      _ = (L Complex.I) • ContinuousLinearMap.id ℝ ℝ := by
        rfl
  change
    charFunDual
        (((gaussianReal 0 (1 / 2)).prod
          (gaussianReal 0 (1 / 2))).map e) L = _
  rw [charFunDual_map, charFunDual_prod, hleft, hright]

/-- The characteristic function of the noise is a product of `2n` scalar
Gaussian characteristic functions. -/
private theorem capGauss_charFunDual_noiseLaw
    {n : ℕ} (L : StrongDual ℝ (Fin n → ℂ)) :
    charFunDual (noiseLaw n) L =
      ∏ i : Fin n,
        (charFunDual (gaussianReal 0 (1 / 2))
            ((L (Pi.single i 1)) • ContinuousLinearMap.id ℝ ℝ) *
          charFunDual (gaussianReal 0 (1 / 2))
            ((L (Pi.single i Complex.I)) •
              ContinuousLinearMap.id ℝ ℝ)) := by
  classical
  change
    charFunDual (Measure.pi (fun _ : Fin n => complexGaussian)) L = _
  rw [charFunDual_pi]
  apply Finset.prod_congr rfl
  intro i hi
  exact capGauss_charFunDual_complexGaussian
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i))

/-- Evaluation of each real Gaussian factor. -/
private theorem capGauss_charFunDual_realGaussian
    (t : ℝ) :
    charFunDual (gaussianReal 0 (1 / 2))
        (t • ContinuousLinearMap.id ℝ ℝ) =
      Complex.exp (((-(t ^ 2) / 4 : ℝ) : ℂ)) := by
  rw [charFunDual_eq_charFun_map_one]
  change
    charFun
        ((gaussianReal 0 (1 / 2)).map (fun x : ℝ => t * x)) 1 = _
  rw [gaussianReal_map_const_mul, charFun_gaussianReal]
  congr 1
  norm_num <;> push_cast <;> ring

/-- Combine the real and imaginary factors of a single coordinate. -/
private theorem capGauss_charFunDual_realGaussian_pair
    (s t : ℝ) :
    charFunDual (gaussianReal 0 (1 / 2))
        (s • ContinuousLinearMap.id ℝ ℝ) *
      charFunDual (gaussianReal 0 (1 / 2))
        (t • ContinuousLinearMap.id ℝ ℝ) =
      Complex.exp (((-(s ^ 2 + t ^ 2) / 4 : ℝ) : ℂ)) := by
  rw [capGauss_charFunDual_realGaussian,
    capGauss_charFunDual_realGaussian, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The exponent is minus one quarter of the squared real-coordinate
coefficient length of the functional. -/
private theorem capGauss_charFunDual_noiseLaw_exp
    {n : ℕ} (L : StrongDual ℝ (Fin n → ℂ)) :
    charFunDual (noiseLaw n) L =
      Complex.exp
        (((-(∑ i : Fin n,
          ((L (Pi.single i 1)) ^ 2 +
            (L (Pi.single i Complex.I)) ^ 2)) / 4 : ℝ) : ℂ)) := by
  classical
  rw [capGauss_charFunDual_noiseLaw]
  simp_rw [capGauss_charFunDual_realGaussian_pair]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The remaining finite-dimensional algebra: precomposition by a unitary
matrix preserves the squared length of the real-coordinate coefficients. -/
private theorem capGauss_unitary_dual_energy
    {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (L : StrongDual ℝ (Fin n → ℂ)) :
    (∑ i : Fin n,
      ((L (U.mulVec (Pi.single i 1))) ^ 2 +
        (L (U.mulVec (Pi.single i Complex.I))) ^ 2)) =
      ∑ i : Fin n,
        ((L (Pi.single i 1)) ^ 2 +
          (L (Pi.single i Complex.I)) ^ 2) := by
  classical
  let c : Fin n → ℂ := fun i =>
    ⟨L (Pi.single i 1), L (Pi.single i Complex.I)⟩
  let d : Fin n → ℂ := (star U).mulVec c
  have hcolumn (j : Fin n) (w : ℂ) (k : Fin n) :
      U.mulVec (Pi.single j w) k = U k j * w := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have hre (j : Fin n) :
      (d j).re = L (U.mulVec (Pi.single j 1)) := by
    rw [capGauss_apply_pi_complex L (U.mulVec (Pi.single j (1 : ℂ)))]
    simp only [hcolumn, mul_one]
    change (∑ k : Fin n, star (U k j) * c k).re = _
    simp [c, Complex.mul_re]
  have him (j : Fin n) :
      (d j).im = L (U.mulVec (Pi.single j Complex.I)) := by
    rw [capGauss_apply_pi_complex L
      (U.mulVec (Pi.single j Complex.I))]
    simp only [hcolumn]
    change (∑ k : Fin n, star (U k j) * c k).im = _
    have hsum :
        (∑ k : Fin n, star (U k j) * c k).im =
          ∑ k : Fin n, (star (U k j) * c k).im := by
      simp
    rw [hsum]
    apply Finset.sum_congr rfl
    intro k hk
    simp [c, Complex.mul_re, Complex.mul_im] <;> ring
  have hUU : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hdot :
      dotProduct (star d) d = dotProduct (star c) c := by
    change dotProduct (star ((star U).mulVec c))
      ((star U).mulVec c) = dotProduct (star c) c
    rw [Matrix.star_mulVec]
    change dotProduct (Matrix.vecMul (star c) (star (star U)))
      ((star U).mulVec c) = dotProduct (star c) c
    rw [star_star, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hsq (v : Fin n → ℂ) :
      (dotProduct (star v) v).re =
        ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2) := by
    change (∑ i : Fin n, star (v i) * v i).re = _
    simp [Complex.mul_re, pow_two]
  have hreal := congrArg Complex.re hdot
  simpa only [hsq, hre, him, c] using hreal

/-- The noise is invariant under unitary maps. -/
theorem noiseLaw_map_unitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (noiseLaw n).map (fun z => U.mulVec z) = noiseLaw n := by
  classical
  let T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    { toLinearMap := U.mulVecLin.restrictScalars ℝ
      cont := (U.mulVecLin.restrictScalars ℝ).continuous_of_finiteDimensional }
  change (noiseLaw n).map T = noiseLaw n
  apply Measure.ext_of_charFunDual
  funext L
  have henergy :
      (∑ i : Fin n,
        (((L.comp T) (Pi.single i 1)) ^ 2 +
          ((L.comp T) (Pi.single i Complex.I)) ^ 2)) =
        ∑ i : Fin n,
          ((L (Pi.single i 1)) ^ 2 +
            (L (Pi.single i Complex.I)) ^ 2) := by
    exact capGauss_unitary_dual_energy U hU L
  rw [charFunDual_map, capGauss_charFunDual_noiseLaw_exp,
    capGauss_charFunDual_noiseLaw_exp, henergy]

end MaxwellCapacity
