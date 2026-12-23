/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelL2
public import MaxwellCapacity.Kernels.RegularHessian
public import MaxwellCapacity.SelfOperator.SelfOpSigns

/-! The self-operator of a bounded body: norm, reciprocity, nonnegative radiated power. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- An almost-everywhere kernel formula determines a continuous linear map uniquely. -/
private theorem hasMatrixKernel_ext
    {μ ν : Measure Space3}
    {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    {T U : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν}
    (hT : HasMatrixKernel κ T) (hU : HasMatrixKernel κ U) :
    T = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (hT f).trans (hU f).symm

/-- Whenever a kernel operator exists, `matrixOp` equals that operator. -/
private theorem matrixOp_eq_of_hasMatrixKernel
    {μ ν : Measure Space3}
    {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    {T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν}
    (hT : HasMatrixKernel κ T) :
    matrixOp κ μ ν = T := by
  classical
  have hex : ∃ U : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      HasMatrixKernel κ U := ⟨T, hT⟩
  unfold matrixOp
  rw [dif_pos hex]
  exact hasMatrixKernel_ext hex.choose_spec hT

/-- A bound for one realization of a kernel transfers to the chosen realization. -/
private theorem matrixOp_spec_of_exists_bound
    {μ ν : Measure Space3}
    {κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    {B : ℝ}
    (h : ∃ T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      HasMatrixKernel κ T ∧ ‖T‖ ≤ B) :
    HasMatrixKernel κ (matrixOp κ μ ν) ∧ ‖matrixOp κ μ ν‖ ≤ B := by
  obtain ⟨T, hT, hnorm⟩ := h
  rw [matrixOp_eq_of_hasMatrixKernel hT]
  exact ⟨hT, hnorm⟩

private theorem matrix_action_add
    (M : Matrix (Fin 3) (Fin 3) ℂ) (v w : Vec3) :
    WithLp.toLp 2 (M.mulVec (v + w)) =
      WithLp.toLp 2 (M.mulVec v) + WithLp.toLp 2 (M.mulVec w) := by
  ext i
  change (∑ j, M i j * ((v + w) j)) =
    (∑ j, M i j * v j) + ∑ j, M i j * w j
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem matrix_action_smul
    (M : Matrix (Fin 3) (Fin 3) ℂ) (a : ℂ) (v : Vec3) :
    WithLp.toLp 2 (M.mulVec (a • v)) =
      a • WithLp.toLp 2 (M.mulVec v) := by
  ext i
  change (∑ j, M i j * ((a • v) j)) =
    a * ∑ j, M i j * v j
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrix_action_matrix_add
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (v : Vec3) :
    WithLp.toLp 2 ((M + N).mulVec v) =
      WithLp.toLp 2 (M.mulVec v) + WithLp.toLp 2 (N.mulVec v) := by
  ext i
  change (∑ j, (M i j + N i j) * v j) =
    (∑ j, M i j * v j) + ∑ j, N i j * v j
  simp only [add_mul, Finset.sum_add_distrib]

private theorem matrix_action_matrix_smul
    (a : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (v : Vec3) :
    WithLp.toLp 2 ((a • M).mulVec v) =
      a • WithLp.toLp 2 (M.mulVec v) := by
  ext i
  change (∑ j, (a * M i j) * v j) =
    a * ∑ j, M i j * v j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrix_action_one (v : Vec3) :
    WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec v) = v := by
  ext i
  change ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec v) i = v i
  simp

/--
Once the analytic estimates are available, the integral formula defines a
bounded linear map. In particular, linearity is checked on representatives
using almost-everywhere equalities, rather than pointwise equalities of
chosen `Lp` representatives.
-/
private theorem bounded_matrixKernel_exists_of_estimates
    {μ ν : Measure Space3}
    (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hInt : ∀ f : Lp Vec3 2 μ, ∀ᵐ x ∂ν,
      Integrable (fun y => WithLp.toLp 2 ((κ (x - y)).mulVec (f y))) μ)
    (hLp : ∀ f : Lp Vec3 2 μ,
      MemLp (fun x => ∫ y,
        WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ) 2 ν)
    (hNorm : ∀ f : Lp Vec3 2 μ,
      ‖(hLp f).toLp (fun x => ∫ y,
        WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ)‖ ≤ B * ‖f‖) :
    ∃ T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      HasMatrixKernel κ T ∧ ‖T‖ ≤ B := by
  let F : Lp Vec3 2 μ → Space3 → Vec3 :=
    fun f x => ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ
  let A : Lp Vec3 2 μ → Lp Vec3 2 ν :=
    fun f => (hLp f).toLp (F f)
  have hA : ∀ f : Lp Vec3 2 μ, A f =ᵐ[ν] F f := by
    intro f
    exact (hLp f).coeFn_toLp
  let L : Lp Vec3 2 μ →ₗ[ℂ] Lp Vec3 2 ν :=
    { toFun := A
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hA (f + g), hA f, hA g,
          Lp.coeFn_add (A f) (A g), hInt f, hInt g] with
          x hfg hf hg hsum hif hig
        change A (f + g) x = (A f + A g) x
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        change
          (∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec ((f + g) y)) ∂μ) =
            (∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ) +
              ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (g y)) ∂μ
        rw [← integral_add hif hig]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy]
        exact matrix_action_add (κ (x - y)) (f y) (g y)
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hA (a • f), hA f,
          Lp.coeFn_smul a (A f)] with x haf hf hsmul
        change A (a • f) x = (a • A f) x
        rw [haf, hsmul, Pi.smul_apply, hf]
        change
          (∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec ((a • f) y)) ∂μ) =
            a • ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ
        calc
          _ = ∫ y, a • WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul a f] with y hy
            rw [hy]
            exact matrix_action_smul (κ (x - y)) a (f y)
          _ = _ := integral_smul a _ }
  have hLbound : ∀ f : Lp Vec3 2 μ, ‖L f‖ ≤ B * ‖f‖ := by
    intro f
    exact hNorm f
  let T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν :=
    L.mkContinuous B hLbound
  refine ⟨T, ?_, ?_⟩
  · intro f
    exact hA f
  · apply ContinuousLinearMap.opNorm_le_bound T hB0
    intro f
    exact hLbound f

/--
Translation and reflection put every row of the radial majorant inside the
same ball integral. No monotonicity of the radial weight is required.
-/
private theorem schur_row_lintegral_le_ball
    (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (C : Set Space3) (hC : MeasurableSet C)
    (D : ℝ) (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D)
    (x : Space3) (hx : x ∈ C) :
    (∫⁻ y in C, ENNReal.ofReal (ψ ‖x - y‖)) ≤
      ∫⁻ z in Metric.closedBall (0 : Space3) D,
        ENNReal.ofReal (ψ ‖z‖) := by
  classical
  let w : Space3 → ℝ≥0∞ := fun z => ENNReal.ofReal (ψ ‖z‖)
  let s : Set Space3 := Metric.closedBall (0 : Space3) D
  have hw : Measurable w := (hψ.comp measurable_norm).ennreal_ofReal
  have hs : MeasurableSet s := measurableSet_closedBall
  calc
    (∫⁻ y in C, ENNReal.ofReal (ψ ‖x - y‖)) =
        ∫⁻ y : Space3, C.indicator (fun y => w (x - y)) y ∂volume :=
      (lintegral_indicator hC (fun y => w (x - y))).symm
    _ ≤ ∫⁻ y : Space3, s.indicator w (x - y) ∂volume := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ C
      · have hxy : x - y ∈ s := by
          change x - y ∈ Metric.closedBall (0 : Space3) D
          simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
            sub_zero] using hD x hx y hy
        simpa only [Set.indicator_of_mem hy, Set.indicator_of_mem hxy] using
          (le_rfl : w (x - y) ≤ w (x - y))
      · rw [Set.indicator_of_notMem hy]
        exact bot_le
    _ = ∫⁻ z : Space3, s.indicator w z ∂volume := by
      first
      | exact (volume.measurePreserving_sub_left x).lintegral_comp
          (hw.indicator hs)
      | exact (volume.measurePreserving_sub_left x).lintegral_comp
          (hw.indicator hs).aemeasurable
    _ = ∫⁻ z in Metric.closedBall (0 : Space3) D,
        ENNReal.ofReal (ψ ‖z‖) :=
      lintegral_indicator hs w

/-- Squaring the nonnegative square root is valid also at infinity. -/
private theorem ennreal_half_pow_two (a : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Cauchy--Schwarz in a form that does not assume either integral is finite. -/
private theorem lintegral_mul_sq_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ≥0∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      (∫⁻ x, f x ^ 2 ∂μ) * (∫⁻ x, g x ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have htwo (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) :=
    ENNReal.rpow_natCast a 2
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
  have hsquare := pow_le_pow_left' h 2
  simpa only [Pi.mul_apply, htwo, mul_pow, ennreal_half_pow_two] using hsquare

/-- Weighted Cauchy--Schwarz, including zero and infinite weights. -/
private theorem lintegral_weighted_mul_sq_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w v : α → ℝ≥0∞)
    (hw : AEMeasurable w μ) (hv : AEMeasurable v μ) :
    (∫⁻ x, w x * v x ∂μ) ^ 2 ≤
      (∫⁻ x, w x ∂μ) * (∫⁻ x, w x * v x ^ 2 ∂μ) := by
  have hprod : ∀ x,
      w x ^ (1 / 2 : ℝ) * (w x ^ (1 / 2 : ℝ) * v x) =
        w x * v x := by
    intro x
    rw [← mul_assoc, ← pow_two, ennreal_half_pow_two]
  have h := lintegral_mul_sq_le μ
    (fun x => w x ^ (1 / 2 : ℝ))
    (fun x => w x ^ (1 / 2 : ℝ) * v x)
    (hw.pow_const _) ((hw.pow_const _).mul hv)
  simpa only [hprod, mul_pow, ennreal_half_pow_two] using h

/--
The scalar square estimate in the Schur test. Weighted Cauchy--Schwarz
handles each row, and Tonelli converts the remaining integral into the
column bound.
-/
private theorem schur_scalar_square_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (w : α → β → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (v : β → ℝ≥0∞) (hv : Measurable v)
    (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, w x y ∂ν) ≤ b)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, w x y ∂μ) ≤ b) :
    (∫⁻ x, (∫⁻ y, w x y * v y ∂ν) ^ 2 ∂μ) ≤
      b ^ 2 * ∫⁻ y, v y ^ 2 ∂ν := by
  have hwx (x : α) : Measurable (w x) := by
    exact hw.comp
      (show Measurable (fun y : β => (x, y)) from by fun_prop)
  have hmul : Measurable
      (fun p : α × β => w p.1 p.2 * v p.2 ^ 2) :=
    hw.mul ((hv.comp measurable_snd).pow_const 2)
  calc
    (∫⁻ x, (∫⁻ y, w x y * v y ∂ν) ^ 2 ∂μ) ≤
        ∫⁻ x, b * (∫⁻ y, w x y * v y ^ 2 ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hrow] with x hx
      refine (lintegral_weighted_mul_sq_le ν (w x) v
        (hwx x).aemeasurable hv.aemeasurable).trans ?_
      gcongr <;> assumption
    _ = b * ∫⁻ x, ∫⁻ y, w x y * v y ^ 2 ∂ν ∂μ := by
      first
      | exact lintegral_const_mul' _ _ hb
      | apply lintegral_const_mul
        first
        | exact hmul.lintegral_prod_right'
        | exact hmul.lintegral_prod_right
        | fun_prop
    _ = b * ∫⁻ y, ∫⁻ x, w x y * v y ^ 2 ∂μ ∂ν := by
      congr 1
      first
      | exact lintegral_lintegral_swap hmul.aemeasurable
      | exact lintegral_lintegral_swap hmul
      | exact lintegral_lintegral_swap _ hmul.aemeasurable
      | exact lintegral_lintegral_swap _ hmul
    _ ≤ b * ∫⁻ y, b * v y ^ 2 ∂ν := by
      gcongr 1
      apply lintegral_mono_ae
      filter_upwards [hcol] with y hy
      have hwy : Measurable (fun x => w x y) := by
        exact hw.comp
          (show Measurable (fun x : α => (x, y)) from by fun_prop)
      calc
        (∫⁻ x, w x y * v y ^ 2 ∂μ) =
            (∫⁻ x, w x y ∂μ) * v y ^ 2 := by
          first
          | exact lintegral_mul_const _ hwy
          | exact lintegral_mul_const _ hwy.aemeasurable
          | exact lintegral_mul_const hwy _
          | exact lintegral_mul_const hwy.aemeasurable _
        _ ≤ b * v y ^ 2 := by
          gcongr <;> assumption
    _ = b ^ 2 * ∫⁻ y, v y ^ 2 ∂ν := by
      have hpull :
          (∫⁻ y, b * v y ^ 2 ∂ν) = b * ∫⁻ y, v y ^ 2 ∂ν := by
        first
        | exact lintegral_const_mul' _ _ hb
        | exact lintegral_const_mul _ (hv.pow_const 2)
        | exact lintegral_const_mul _ (hv.pow_const 2).aemeasurable
      rw [hpull, ← mul_assoc, pow_two]

/-- The square estimate of the Schur test for the integral of the norm of the matrix kernel. -/
private theorem schur_norm_square
    (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hψ0 : ∀ r, 0 < r → 0 ≤ ψ r)
    (hbound : ∀ z, z ≠ 0 → ∀ v : Vec3, ‖WithLp.toLp 2 ((κ z).mulVec v)‖ ≤ ψ ‖z‖ * ‖v‖)
    (C : Set Space3) (hC : MeasurableSet C)
    (D : ℝ) (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D)
    (B : ℝ)
    (hB : ∫⁻ z in Metric.closedBall (0 : Space3) D, ENNReal.ofReal (ψ ‖z‖) ≤ ENNReal.ofReal B)
    (f : Lp Vec3 2 (volume.restrict C)) :
    (∫⁻ x in C, (∫⁻ y in C, ‖WithLp.toLp 2 ((κ (x - y)).mulVec (f y))‖ₑ) ^ 2) ≤
      ENNReal.ofReal B ^ 2 * ∫⁻ y in C, ‖f y‖ₑ ^ 2 := by
  have hrow : ∀ x ∈ C, (∫⁻ y in C, ENNReal.ofReal (ψ ‖x - y‖)) ≤ ENNReal.ofReal B := fun x hx =>
    (schur_row_lintegral_le_ball ψ hψ C hC D hD x hx).trans hB
  have hcol : ∀ y ∈ C, (∫⁻ x in C, ENNReal.ofReal (ψ ‖x - y‖)) ≤ ENNReal.ofReal B := fun y hy => by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hrow y hy)
    rw [norm_sub_rev]
  have hw : Measurable (Function.uncurry fun x y : Space3 => ENNReal.ofReal (ψ ‖x - y‖)) :=
    (hψ.comp (measurable_fst.sub measurable_snd).norm).ennreal_ofReal
  have hsquare := schur_scalar_square_bound (volume.restrict C) (volume.restrict C)
    (fun x y => ENNReal.ofReal (ψ ‖x - y‖)) hw (fun y => ‖f y‖ₑ) (Lp.stronglyMeasurable f).enorm
    (ENNReal.ofReal B) ENNReal.ofReal_ne_top ((ae_restrict_mem hC).mono hrow) ((ae_restrict_mem hC).mono hcol)
  refine le_trans (lintegral_mono fun x => pow_le_pow_left' (lintegral_mono_ae ?_) 2) hsquare
  have hne : ∀ᵐ y ∂volume.restrict C, y ≠ x := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (hψ0 _ (norm_pos_iff.mpr hxy))]
  exact ENNReal.ofReal_le_ofReal (hbound (x - y) hxy (f y))

/-- Schur test for matrix kernels that depend on the difference. -/
theorem matrixOp_of_schur (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j)
    (heven : ∀ z i j, κ (-z) i j = κ z i j) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hψ0 : ∀ r, 0 < r → 0 ≤ ψ r)
    (hbound : ∀ z, z ≠ 0 → ∀ v : Vec3, ‖WithLp.toLp 2 ((κ z).mulVec v)‖ ≤ ψ ‖z‖ * ‖v‖)
    (C : Set Space3) (hC : MeasurableSet C) (D : ℝ) (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∫⁻ z in Metric.closedBall (0 : Space3) D, ENNReal.ofReal (ψ ‖z‖) ≤ ENNReal.ofReal B) :
    HasMatrixKernel κ (matrixOp κ (volume.restrict C) (volume.restrict C)) ∧
      ‖matrixOp κ (volume.restrict C) (volume.restrict C)‖ ≤ B := by
  obtain ⟨hInt, hLp, hNorm⟩ := matrixKernel_estimates_of_norm_square κ hκ C B hB0
    (schur_norm_square κ ψ hψ hψ0 hbound C hC D hD B hB)
  exact matrixOp_spec_of_exists_bound (bounded_matrixKernel_exists_of_estimates κ B hB0 hInt hLp hNorm)

private theorem outgoing_neg (k : ℝ) (z : Space3) :
    outgoing k (-z) = outgoing k z := by
  simp only [outgoing, norm_neg]

private theorem green_neg (k : ℝ) (z : Space3) :
    green k (-z) = green k z := by
  simp only [green, outgoing_neg]

private theorem green_zero (k : ℝ) :
    green k (0 : Space3) = 0 := by
  simp [green, outgoing]

private theorem norm_outgoing (k : ℝ) (z : Space3) :
    ‖outgoing k z‖ = 1 / ‖z‖ := by
  simp [outgoing, norm_div, Complex.norm_exp, Complex.mul_re,
    Complex.mul_im, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]

private theorem norm_green (k : ℝ) (z : Space3) :
    ‖green k z‖ = 1 / (4 * Real.pi * ‖z‖) := by
  have hden : ‖(4 : ℂ) * (Real.pi : ℂ)‖ = 4 * Real.pi := by
    norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [green, norm_div, norm_outgoing, hden, div_div,
    mul_comm ‖z‖ (4 * Real.pi)]

private theorem outgoing_measurable (k : ℝ) :
    Measurable (outgoing k) := by
  have hn : Measurable (fun z : Space3 => (‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_norm
  unfold outgoing
  exact (Complex.continuous_exp.measurable.comp
    (measurable_const.mul hn)).div hn

private theorem green_measurable_local (k : ℝ) :
    Measurable (green k) := by
  unfold green
  exact (outgoing_measurable k).div measurable_const

/--
The totalized derivative of an even function is odd. The nondifferentiable
case is included, so no regularity assumption at the origin is needed.
-/
private theorem fderiv_even_apply
    (g : Space3 → ℂ) (hg : ∀ x, g (-x) = g x)
    (z v : Space3) :
    fderiv ℝ g (-z) v = -(fderiv ℝ g z v) := by
  have hcomp : (fun x : Space3 => g (-x)) = g := funext hg
  by_cases hd : DifferentiableAt ℝ g z
  · have houter : HasFDerivAt g (fderiv ℝ g z) (- - z) := by
      simpa only [neg_neg] using hd.hasFDerivAt
    have hderiv :
        HasFDerivAt (fun x : Space3 => g (-x))
          ((fderiv ℝ g z).comp (-(ContinuousLinearMap.id ℝ Space3))) (-z) := by
      exact houter.comp (-z) (hasFDerivAt_id (-z)).neg
    rw [hcomp] at hderiv
    simpa using
      congrArg (fun A : Space3 →L[ℝ] ℂ => A v) hderiv.fderiv
  · have hdneg : ¬ DifferentiableAt ℝ g (-z) := by
      intro h
      apply hd
      have hdiff : DifferentiableAt ℝ (fun x : Space3 => g (-x)) z := by
        exact h.comp z (hasFDerivAt_id z).neg.differentiableAt
      rwa [hcomp] at hdiff
    rw [fderiv_zero_of_not_differentiableAt hdneg,
      fderiv_zero_of_not_differentiableAt hd]
    simp

/-- The totalized derivative of an odd function is even. -/
private theorem fderiv_odd_apply
    (g : Space3 → ℂ) (hg : ∀ x, g (-x) = -g x)
    (z v : Space3) :
    fderiv ℝ g (-z) v = fderiv ℝ g z v := by
  have hcomp :
      (fun x : Space3 => g (-x)) = -g :=
    funext hg
  by_cases hd : DifferentiableAt ℝ g z
  · have houter : HasFDerivAt g (fderiv ℝ g z) (- - z) := by
      simpa only [neg_neg] using hd.hasFDerivAt
    have hderiv :
        HasFDerivAt (fun x : Space3 => g (-x))
          ((fderiv ℝ g z).comp (-(ContinuousLinearMap.id ℝ Space3))) (-z) := by
      exact houter.comp (-z) (hasFDerivAt_id (-z)).neg
    rw [hcomp] at hderiv
    have hderiv' :
        HasFDerivAt g
          (-((fderiv ℝ g z).comp (-(ContinuousLinearMap.id ℝ Space3)))) (-z) := by
      simpa only [neg_neg] using hderiv.neg
    simpa using
      congrArg (fun A : Space3 →L[ℝ] ℂ => A v) hderiv'.fderiv
  · have hdneg : ¬ DifferentiableAt ℝ g (-z) := by
      intro h
      apply hd
      have hdiff : DifferentiableAt ℝ (fun x : Space3 => g (-x)) z := by
        exact h.comp z (hasFDerivAt_id z).neg.differentiableAt
      rw [hcomp] at hdiff
      simpa only [neg_neg] using hdiff.neg
    simp [fderiv_zero_of_not_differentiableAt hdneg,
      fderiv_zero_of_not_differentiableAt hd]

/-- The Hessian of an even function is even, including its totalized values. -/
private theorem hessian_even
    (g : Space3 → ℂ) (hg : ∀ x, g (-x) = g x) (z : Space3) :
    hessian g (-z) = hessian g z := by
  ext i j
  change
    fderiv ℝ
        (fun x : Space3 => fderiv ℝ g x (EuclideanSpace.single j 1))
        (-z) (EuclideanSpace.single i 1) =
      fderiv ℝ
        (fun x : Space3 => fderiv ℝ g x (EuclideanSpace.single j 1))
        z (EuclideanSpace.single i 1)
  apply fderiv_odd_apply
  intro x
  exact fderiv_even_apply g hg x (EuclideanSpace.single j 1)

/-- Parity of the regular dyadic kernel does not require a Hessian estimate. -/
private theorem dyadicRegular_even (k : ℝ) (z : Space3) :
    dyadicRegular k (-z) = dyadicRegular k z := by
  have hg : ∀ x : Space3,
      (green k (-x) - green 0 (-x)) = (green k x - green 0 x) := by
    intro x
    rw [green_neg, green_neg]
  unfold dyadicRegular
  rw [green_neg, hessian_even (fun x => green k x - green 0 x) hg z]

/-- The totalized Fréchet derivative is measurable, even without smoothness. -/
private theorem hessian_measurable_local (g : Space3 → ℂ) (i j : Fin 3) :
    Measurable (fun z => hessian g z i j) := by
  change Measurable (fun z : Space3 =>
    fderiv ℝ
      (fun z' : Space3 => fderiv ℝ g z' (EuclideanSpace.single j 1))
      z (EuclideanSpace.single i 1))
  apply measurable_fderiv_apply_const

private theorem dyadicRegular_measurable_local (k : ℝ) :
    ∀ i j, Measurable (fun z => dyadicRegular k z i j) := by
  intro i j
  change Measurable (fun z : Space3 =>
    green k z * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
      ((k : ℂ) ^ 2)⁻¹ *
        hessian (fun z' => green k z' - green 0 z') z i j)
  exact ((green_measurable_local k).mul measurable_const).add
    (measurable_const.mul (hessian_measurable_local _ i j))

/-- Restricting a field cannot increase its operator norm. -/
private theorem restrictField_norm_le_one (C : Set Space3) :
    ‖restrictField C‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖((Lp.memLp f).restrict C).toLp f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_Lp_toLp_restrict_le C f

private instance gradientFields_hasOrthogonalProjection :
    gradientFields.HasOrthogonalProjection := by
  haveI : CompleteSpace gradientFields :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The compressed orthogonal projection in the static term is a contraction. -/
private theorem compressed_gradientProjection_norm_le_one (C : Set Space3) :
    ‖restrictField C ∘L gradientFields.starProjection ∘L
      ContinuousLinearMap.adjoint (restrictField C)‖ ≤ 1 := by
  let R := restrictField C
  have hR : ‖R‖ ≤ 1 := restrictField_norm_le_one C
  have hRadj_norm : ‖ContinuousLinearMap.adjoint R‖ = ‖R‖ := by
    first
    | exact ContinuousLinearMap.norm_adjoint R
    | exact ContinuousLinearMap.adjoint.norm_map R
    | exact?
  have hRadj : ‖ContinuousLinearMap.adjoint R‖ ≤ 1 := by
    rw [hRadj_norm]
    exact hR
  have hP : ‖gradientFields.starProjection‖ ≤ 1 := by
    first
    | exact Submodule.norm_starProjection_le _
    | exact Submodule.starProjection_norm_le _
    | exact Submodule.norm_starProjection_le_one _
    | exact Submodule.starProjection_norm_le_one _
    | apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      simp only [one_mul]
      first
      | exact Submodule.norm_starProjection_apply_le _ _
      | exact Submodule.norm_starProjection_le _ _
      | exact Submodule.starProjection_norm_le _ _
      | exact?
  have hPR : ‖gradientFields.starProjection ∘L
      ContinuousLinearMap.adjoint R‖ ≤ 1 := by
    calc
      _ ≤ ‖gradientFields.starProjection‖ *
          ‖ContinuousLinearMap.adjoint R‖ := by
        first
        | exact ContinuousLinearMap.opNorm_comp_le _ _
        | exact ContinuousLinearMap.norm_comp_le _ _
      _ ≤ 1 * 1 :=
        mul_le_mul hP hRadj (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  change ‖R ∘L gradientFields.starProjection ∘L
    ContinuousLinearMap.adjoint R‖ ≤ 1
  calc
    _ ≤ ‖R‖ * ‖gradientFields.starProjection ∘L
        ContinuousLinearMap.adjoint R‖ := by
      first
      | exact ContinuousLinearMap.opNorm_comp_le _ _
      | exact ContinuousLinearMap.norm_comp_le _ _
    _ ≤ 1 * 1 :=
      mul_le_mul hR hPR (norm_nonneg _) zero_le_one
    _ = 1 := by ring

/-- The static contribution has norm at most `k⁻²`. -/
private theorem selfOp_static_norm_le
    (k : ℝ) (hk : 0 < k) (C : Set Space3) :
    ‖((k : ℂ) ^ 2)⁻¹ •
      (restrictField C ∘L gradientFields.starProjection ∘L
        ContinuousLinearMap.adjoint (restrictField C))‖ ≤ 1 / k ^ 2 := by
  have hcoeff : ‖((k : ℂ) ^ 2)⁻¹‖ = 1 / k ^ 2 := by
    simp [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, one_div]
  rw [norm_smul, hcoeff]
  calc
    _ ≤ (1 / k ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left
        (compressed_gradientProjection_norm_le_one C) (by positivity)
    _ = 1 / k ^ 2 := mul_one _

/-- Only the regular-kernel estimate is needed for the remaining norm bound. -/
private theorem selfOp_norm_le_of_regular_norm
    (k : ℝ) (hk : 0 < k) (C : Set Space3) (B : ℝ)
    (hreg : ‖matrixOp (dyadicRegular k)
      (volume.restrict C) (volume.restrict C)‖ ≤ B) :
    ‖selfOp k C‖ ≤ 1 / k ^ 2 + B := by
  change
    ‖matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) -
      ((k : ℂ) ^ 2)⁻¹ •
        (restrictField C ∘L gradientFields.starProjection ∘L
          ContinuousLinearMap.adjoint (restrictField C))‖ ≤ _
  calc
    _ ≤ ‖matrixOp (dyadicRegular k)
          (volume.restrict C) (volume.restrict C)‖ +
        ‖((k : ℂ) ^ 2)⁻¹ •
          (restrictField C ∘L gradientFields.starProjection ∘L
            ContinuousLinearMap.adjoint (restrictField C))‖ :=
      norm_sub_le _ _
    _ ≤ B + 1 / k ^ 2 :=
      add_le_add hreg (selfOp_static_norm_le k hk C)
    _ = 1 / k ^ 2 + B := add_comm _ _

/-- The radial majorant used for the regular dyadic kernel. -/
private noncomputable def regularSchurWeight (k r : ℝ) : ℝ :=
  3 / (8 * Real.pi * r) + k / (12 * Real.pi)

private theorem regularSchurWeight_measurable (k : ℝ) :
    Measurable (regularSchurWeight k) := by
  unfold regularSchurWeight
  exact (measurable_const.div
    (measurable_const.mul measurable_id)).add measurable_const

private theorem regularSchurWeight_nonneg
    (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    0 ≤ regularSchurWeight k r := by
  unfold regularSchurWeight
  positivity

/-- Combine the scalar Green bound with a bound for the regular Hessian. -/
private theorem dyadicRegular_bound_of_hessian_bound
    (k : ℝ) (hk : 0 < k) (z : Space3) (hz : z ≠ 0)
    (hH : ∀ v : Vec3,
      ‖WithLp.toLp 2
        ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ ≤
        (k ^ 3 / (12 * Real.pi) +
          k ^ 2 / (8 * Real.pi * ‖z‖)) * ‖v‖) :
    ∀ v : Vec3,
      ‖WithLp.toLp 2 ((dyadicRegular k z).mulVec v)‖ ≤
        regularSchurWeight k ‖z‖ * ‖v‖ := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hp0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcoeff : ‖((k : ℂ) ^ 2)⁻¹‖ = 1 / k ^ 2 := by
    simp [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, one_div]
  have hweight :
      1 / (4 * Real.pi * ‖z‖) +
        (1 / k ^ 2) *
          (k ^ 3 / (12 * Real.pi) +
            k ^ 2 / (8 * Real.pi * ‖z‖)) =
        regularSchurWeight k ‖z‖ := by
    unfold regularSchurWeight
    field_simp [hk0, hp0, hz0] <;> ring
  intro v
  calc
    ‖WithLp.toLp 2 ((dyadicRegular k z).mulVec v)‖ =
        ‖green k z • v +
          ((k : ℂ) ^ 2)⁻¹ •
            WithLp.toLp 2
              ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ := by
      simp only [dyadicRegular, matrix_action_matrix_add,
        matrix_action_matrix_smul, matrix_action_one]
    _ ≤ ‖green k z • v‖ +
        ‖((k : ℂ) ^ 2)⁻¹ •
          WithLp.toLp 2
            ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ :=
      norm_add_le _ _
    _ = (1 / (4 * Real.pi * ‖z‖)) * ‖v‖ +
        (1 / k ^ 2) *
          ‖WithLp.toLp 2
            ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ := by
      simp only [norm_smul, norm_green, hcoeff]
    _ ≤ (1 / (4 * Real.pi * ‖z‖)) * ‖v‖ +
        (1 / k ^ 2) *
          ((k ^ 3 / (12 * Real.pi) +
            k ^ 2 / (8 * Real.pi * ‖z‖)) * ‖v‖) := by
      have hc : 0 ≤ (1 / k ^ 2 : ℝ) := by positivity
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hH v) hc)
    _ = regularSchurWeight k ‖z‖ * ‖v‖ := by
      rw [← mul_assoc, ← add_mul, hweight]

/-- The quantitative kernel calculations. -/
private theorem regular_hessian_bound_and_ball_estimate
    (k : ℝ) (hk : 0 < k) (D : ℝ) (hD : 0 ≤ D) :
    (∀ z, z ≠ 0 → ∀ v : Vec3,
      ‖WithLp.toLp 2
        ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ ≤
        (k ^ 3 / (12 * Real.pi) +
          k ^ 2 / (8 * Real.pi * ‖z‖)) * ‖v‖) ∧
    (∫⁻ z in Metric.closedBall (0 : Space3) D,
      ENNReal.ofReal (regularSchurWeight k ‖z‖) ≤
        ENNReal.ofReal (3 / 4 * D ^ 2 + 1 / 9 * k * D ^ 3)) := by
  exact ⟨fun z hz v => RegularHessian.norm_hessian_le k hk z hz v, RegularHessian.lintegral_weight_ball k hk D hD⟩

/--
The analytic kernel calculations: parity, the Hessian estimate,
and the radial integral. Measurability and the passage from the Hessian
estimate to the dyadic estimate are handled separately.
-/
private theorem regular_hessian_and_ball_data
    (k : ℝ) (hk : 0 < k) (D : ℝ) (hD : 0 ≤ D) :
    (∀ z i j, dyadicRegular k (-z) i j = dyadicRegular k z i j) ∧
    (∀ z, z ≠ 0 → ∀ v : Vec3,
      ‖WithLp.toLp 2
        ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ ≤
        (k ^ 3 / (12 * Real.pi) +
          k ^ 2 / (8 * Real.pi * ‖z‖)) * ‖v‖) ∧
    (∫⁻ z in Metric.closedBall (0 : Space3) D,
      ENNReal.ofReal (regularSchurWeight k ‖z‖) ≤
        ENNReal.ofReal (3 / 4 * D ^ 2 + 1 / 9 * k * D ^ 3)) := by
  refine ⟨?_, regular_hessian_bound_and_ball_estimate k hk D hD⟩
  intro z i j
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
    (dyadicRegular_even k z)

/--
The kernel calculations, independently of the body: measurability,
evenness, the radial majorant, and its integral over a ball.
-/
private theorem dyadicRegular_schur_data
    (k : ℝ) (hk : 0 < k) (D : ℝ) (hD : 0 ≤ D) :
    (∀ i j, Measurable fun z => dyadicRegular k z i j) ∧
    (∀ z i j, dyadicRegular k (-z) i j = dyadicRegular k z i j) ∧
    (∀ z, z ≠ 0 → ∀ v : Vec3,
      ‖WithLp.toLp 2 ((dyadicRegular k z).mulVec v)‖ ≤
        regularSchurWeight k ‖z‖ * ‖v‖) ∧
    (∫⁻ z in Metric.closedBall (0 : Space3) D,
      ENNReal.ofReal (regularSchurWeight k ‖z‖) ≤
        ENNReal.ofReal (3 / 4 * D ^ 2 + 1 / 9 * k * D ^ 3)) := by
  obtain ⟨heven, hH, hball⟩ := regular_hessian_and_ball_data k hk D hD
  refine ⟨dyadicRegular_measurable_local k, heven, ?_, hball⟩
  intro z hz
  exact dyadicRegular_bound_of_hessian_bound k hk z hz (hH z hz)

/-- Apply the general Schur test with the diameter of the body. -/
private theorem regular_matrixOp_properties
    (k : ℝ) (hk : 0 < k) (C : Set Space3)
    (hC : MeasurableSet C) (hb : Bornology.IsBounded C) :
    HasMatrixKernel (dyadicRegular k)
        (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C)) ∧
      ‖matrixOp (dyadicRegular k)
          (volume.restrict C) (volume.restrict C)‖ ≤
        3 / 4 * Metric.diam C ^ 2 +
          1 / 9 * k * Metric.diam C ^ 3 := by
  have hdiam : 0 ≤ Metric.diam C := Metric.diam_nonneg
  obtain ⟨hmeas, heven, hbound, hball⟩ :=
    dyadicRegular_schur_data k hk (Metric.diam C) hdiam
  have hdist : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Metric.diam C := by
    intro x hx y hy
    exact Metric.dist_le_diam_of_mem hb hx hy
  have hB0 :
      0 ≤ 3 / 4 * Metric.diam C ^ 2 +
        1 / 9 * k * Metric.diam C ^ 3 := by
    positivity
  exact matrixOp_of_schur (dyadicRegular k) hmeas heven
    (regularSchurWeight k) (regularSchurWeight_measurable k)
    (regularSchurWeight_nonneg k hk) hbound C hC
    (Metric.diam C) hdist
    (3 / 4 * Metric.diam C ^ 2 + 1 / 9 * k * Metric.diam C ^ 3)
    hB0 hball

/-- The bilinear pairing is symmetric, without any conjugation. -/
private theorem bilin_comm {μ : Measure Space3} (f g : Lp Vec3 2 μ) :
    bilin f g = bilin g f := by
  unfold bilin
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    Finset.sum_congr rfl fun i _ => mul_comm (f x i) (g x i)

/--
Reciprocity and the nonnegative radiated power.
-/
private theorem selfOp_reciprocity_dissipation_local
    (k : ℝ) (hk : 0 < k) (C : Set Space3)
    (hC : MeasurableSet C) (hb : Bornology.IsBounded C) :
    IsReciprocal (selfOp k C) ∧ IsDissipative 0 (selfOp k C) := by
  have hdist : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Metric.diam C := fun x hx y hy => Metric.dist_le_diam_of_mem hb hx hy
  obtain ⟨_, _, hbound, hball⟩ := dyadicRegular_schur_data k hk (Metric.diam C) Metric.diam_nonneg
  refine SelfOpSigns.selfOp_reciprocity_dissipation k hk C hb (regular_matrixOp_properties k hk C hC hb).1 fun f => ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (SelfOpSigns.lintegral_sq_ne_top f))
    (schur_norm_square (dyadicRegular k) (regularSchurWeight k) (regularSchurWeight_measurable k) (regularSchurWeight_nonneg k hk) hbound C hC
      (Metric.diam C) hdist _ hball f)

/-- **Lemma 5.1.** The self-operator of a bounded measurable body for `k > 0`: an explicit bound for its norm, reciprocity
and nonnegative radiated power. -/
theorem selfOp_properties (k : ℝ) (hk : 0 < k) (C : Set Space3) (hC : MeasurableSet C) (hb : Bornology.IsBounded C) :
    HasMatrixKernel (dyadicRegular k) (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C)) ∧
    ‖selfOp k C‖ ≤ 1 / k ^ 2 + 3 / 4 * Metric.diam C ^ 2 + 1 / 9 * k * Metric.diam C ^ 3 ∧
    IsReciprocal (selfOp k C) ∧ IsDissipative 0 (selfOp k C) := by
  obtain ⟨hkernel, hregular⟩ := regular_matrixOp_properties k hk C hC hb
  obtain ⟨hreciprocal, hdissipative⟩ :=
    selfOp_reciprocity_dissipation_local k hk C hC hb
  refine ⟨hkernel, ?_, hreciprocal, hdissipative⟩
  calc
    ‖selfOp k C‖ ≤
        1 / k ^ 2 +
          (3 / 4 * Metric.diam C ^ 2 +
            1 / 9 * k * Metric.diam C ^ 3) :=
      selfOp_norm_le_of_regular_norm k hk C _ hregular
    _ = 1 / k ^ 2 + 3 / 4 * Metric.diam C ^ 2 +
        1 / 9 * k * Metric.diam C ^ 3 := by ring

end MaxwellCapacity
