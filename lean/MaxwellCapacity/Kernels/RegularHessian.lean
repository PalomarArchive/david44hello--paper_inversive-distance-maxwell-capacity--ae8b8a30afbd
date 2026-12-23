/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.KernelBasics

/-! Second derivatives of the difference of the outgoing and the static Green function. -/

@[expose] public section

open MeasureTheory Complex Set
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

namespace RegularHessian

/-- `e^{ikr}`. -/
private noncomputable def phase (k r : ℝ) : ℂ := cexp (I * k * r)

private theorem hasDerivAt_phase (k r : ℝ) : HasDerivAt (phase k) (I * k * phase k r) r := by
  have h1 : HasDerivAt (fun s : ℝ => I * k * (s : ℂ)) (I * k) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (I * (k : ℂ))
  refine h1.cexp.congr_deriv ?_
  rw [phase]
  ring

private theorem norm_phase (k r : ℝ) : ‖phase k r‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

private theorem hasDerivAt_real (r : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

/-- The numerator of the first derivative. -/
private noncomputable def numOne (k r : ℝ) : ℂ := I * k * r * phase k r - phase k r + 1

/-- The numerator of the second derivative. -/
private noncomputable def numTwo (k r : ℝ) : ℂ := -(k : ℂ) ^ 2 * (r : ℂ) ^ 2 * phase k r - 2 * numOne k r

private theorem hasDerivAt_numOne (k r : ℝ) : HasDerivAt (numOne k) (-(k : ℂ) ^ 2 * r * phase k r) r := by
  have h1 := ((((hasDerivAt_real r).const_mul (I * (k : ℂ))).mul (hasDerivAt_phase k r)).sub (hasDerivAt_phase k r)).add_const (1 : ℂ)
  refine h1.congr_deriv ?_
  linear_combination (k : ℂ) ^ 2 * r * phase k r * I_sq

private theorem hasDerivAt_numTwo (k r : ℝ) : HasDerivAt (numTwo k) (-(I * (k : ℂ) ^ 3 * (r : ℂ) ^ 2 * phase k r)) r := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (r : ℂ)) r := by
    have h := (hasDerivAt_real r).mul (hasDerivAt_real r)
    refine (h.congr_deriv (g' := 2 * (r : ℂ)) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact sq _
  have h1 := ((h0.const_mul (-(k : ℂ) ^ 2)).mul (hasDerivAt_phase k r)).sub ((hasDerivAt_numOne k r).const_mul 2)
  refine h1.congr_deriv ?_
  ring

private theorem norm_numOne_le (k : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖numOne k r‖ ≤ k ^ 2 * r ^ 2 / 2 := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r) (f := numOne k)
    (f' := fun s => -(k : ℂ) ^ 2 * s * phase k s) (B := fun s => k ^ 2 * s ^ 2 / 2) (B' := fun s => k ^ 2 * s)
    (fun s _ => (hasDerivAt_numOne k s).continuousAt.continuousWithinAt) (fun s _ => (hasDerivAt_numOne k s).hasDerivWithinAt) ?_ ?_ ?_
    (right_mem_Icc.2 hr)
  · simp [numOne, phase]
  · intro s
    have h := ((hasDerivAt_pow 2 s).const_mul (k ^ 2)).div_const 2
    refine h.congr_deriv ?_
    norm_num
    ring
  · intro s hs
    rw [norm_mul, norm_mul, norm_phase, mul_one, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.norm_of_nonneg hs.1]

private theorem norm_numTwo_le (k : ℝ) (hk : 0 ≤ k) {r : ℝ} (hr : 0 ≤ r) : ‖numTwo k r‖ ≤ k ^ 3 * r ^ 3 / 3 := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r) (f := numTwo k)
    (f' := fun s => -(I * (k : ℂ) ^ 3 * (s : ℂ) ^ 2 * phase k s)) (B := fun s => k ^ 3 * s ^ 3 / 3) (B' := fun s => k ^ 3 * s ^ 2)
    (fun s _ => (hasDerivAt_numTwo k s).continuousAt.continuousWithinAt) (fun s _ => (hasDerivAt_numTwo k s).hasDerivWithinAt) ?_ ?_ ?_
    (right_mem_Icc.2 hr)
  · simp [numTwo, numOne, phase]
  · intro s
    have h := ((hasDerivAt_pow 3 s).const_mul (k ^ 3)).div_const 3
    refine h.congr_deriv ?_
    norm_num
    ring
  · intro s hs
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_I, one_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hk, Real.norm_of_nonneg hs.1]

/-- The difference of the Green functions as a function of the distance. -/
private noncomputable def prof (k r : ℝ) : ℂ := (phase k r - 1) / (4 * Real.pi * r)

/-- The first derivative divided by the distance. -/
private noncomputable def profOne (k r : ℝ) : ℂ := numOne k r / (4 * Real.pi * (r : ℂ) ^ 3)

private theorem green_sub_eq (k : ℝ) (z : Space3) : green k z - green 0 z = prof k ‖z‖ := by
  rw [green, green, outgoing, outgoing, prof, phase, ← sub_div, ← sub_div, div_div]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  congr 1
  ring

private theorem pi_ne : (4 * (Real.pi : ℂ)) ≠ 0 := by
  have h : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  exact mul_ne_zero (by norm_num) h

private theorem hasDerivAt_prof (k : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (prof k) ((r : ℂ) * profOne k r) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hp := pi_ne
  have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := ((hasDerivAt_phase k r).sub_const (1 : ℂ)).div ((hasDerivAt_real r).const_mul (4 * (Real.pi : ℂ))) (mul_ne_zero hp hr')
  refine h1.congr_deriv ?_
  rw [profOne, numOne]
  field_simp <;> ring

private theorem hasDerivAt_profOne (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (profOne k) ((-(k : ℂ) ^ 2 * (r : ℂ) ^ 2 * phase k r - 3 * numOne k r) / (4 * Real.pi * (r : ℂ) ^ 4)) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hp := pi_ne
  have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3) (3 * (r : ℂ) ^ 2) r := by
    have h := (hasDerivAt_real r).pow 3
    refine h.congr_deriv ?_
    norm_num
  have h1 := (hasDerivAt_numOne k r).div (h0.const_mul (4 * (Real.pi : ℂ))) (mul_ne_zero hp (pow_ne_zero 3 hr'))
  refine h1.congr_deriv ?_
  field_simp <;> ring

private theorem hasFDerivAt_norm' {z : Space3} (hz : z ≠ 0) : HasFDerivAt (fun w : Space3 => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))
  have h2 : (fun w : Space3 => √(‖w‖ ^ 2)) = fun w => ‖w‖ := funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [h2, Real.sqrt_sq (norm_nonneg z)] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have := norm_ne_zero_iff.2 hz
  push_cast
  field_simp

private theorem fderiv_radial (φ : ℝ → ℂ) (φ' : ℂ) {z : Space3} (hz : z ≠ 0) (h : HasDerivAt φ φ' ‖z‖) :
    HasFDerivAt (fun w : Space3 => φ ‖w‖) ((‖z‖⁻¹ • innerSL ℝ z).smulRight φ') z := by
  have h1 := h.hasFDerivAt.comp z (hasFDerivAt_norm' hz)
  refine h1.congr_fderiv ?_
  ext v
  simp [mul_assoc]

private theorem inner_single (z : Space3) (j : Fin 3) : ⟪z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = z j := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem first_derivative (k : ℝ) {z : Space3} (hz : z ≠ 0) (j : Fin 3) :
    fderiv ℝ (fun z' => green k z' - green 0 z') z (EuclideanSpace.single j 1) = z j • profOne k ‖z‖ := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have h0 : (fun z' : Space3 => green k z' - green 0 z') = fun w => prof k ‖w‖ := funext fun w => green_sub_eq k w
  rw [h0, (fderiv_radial (prof k) _ hz (hasDerivAt_prof k hn)).fderiv, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, inner_single, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp

/-- The matrix of second derivatives. -/
private theorem hessian_eq (k : ℝ) {z : Space3} (hz : z ≠ 0) (i j : Fin 3) :
    hessian (fun z' => green k z' - green 0 z') z i j = (if i = j then profOne k ‖z‖ else 0) +
      (z i : ℂ) * (z j : ℂ) * ((numTwo k ‖z‖ / (4 * Real.pi * (‖z‖ : ℂ) ^ 3) - profOne k ‖z‖) / (‖z‖ : ℂ) ^ 2) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  change fderiv ℝ (fun z' => fderiv ℝ (fun z' => green k z' - green 0 z') z' (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) = _
  have h1 : (fun z' => fderiv ℝ (fun z' => green k z' - green 0 z') z' (EuclideanSpace.single j 1)) =ᶠ[nhds z]
      fun w : Space3 => w j • profOne k ‖w‖ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact first_derivative k hw j
  have h2 : HasFDerivAt (fun w : Space3 => w j) (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun w : Space3 => w j • profOne k ‖w‖) _ z := h2.smul (fderiv_radial (profOne k) _ hz (hasDerivAt_profOne k hn))
  have h6 : (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
    change (EuclideanSpace.single i (1 : ℝ) : Space3) j = _
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [h1.fderiv_eq, h3.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_single, h6, Complex.real_smul, smul_eq_mul]
  rw [add_comm]
  congr 1
  · by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · rw [numTwo, profOne]
    push_cast
    field_simp
    ring

/-- Away from the origin the regular part of the dyadic kernel is symmetric and even. -/
theorem dyadicRegular_symm (k : ℝ) {z : Space3} (hz : z ≠ 0) (i j : Fin 3) : dyadicRegular k z i j = dyadicRegular k (-z) j i := by
  have h1 : green k (-z) = green k z := by simp only [green, outgoing, norm_neg]
  have h2 : (1 : Matrix (Fin 3) (Fin 3) ℂ) j i = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    simp only [Matrix.one_apply, eq_comm]
  have h3 : (if j = i then profOne k ‖z‖ else 0) = if i = j then profOne k ‖z‖ else 0 := by simp only [eq_comm]
  rw [dyadicRegular, dyadicRegular, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, h1, h2, hessian_eq k hz, hessian_eq k (neg_ne_zero.2 hz), norm_neg, h3]
  congr 3
  simp only [PiLp.neg_apply]
  push_cast
  ring

theorem dyadicRegular_measurable (k : ℝ) (i j : Fin 3) : Measurable fun z => dyadicRegular k z i j := by
  change Measurable fun z => green k z * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + ((k : ℂ) ^ 2)⁻¹ * hessian (fun z' => green k z' - green 0 z') z i j
  exact ((KernelBasics.green_measurable k).mul measurable_const).add
    (((measurable_pi_iff.1 (measurable_pi_iff.1 (KernelBasics.hessian_measurable _) i)) j).const_mul _)

private theorem norm_sub_proj_le (u v : Vec3) (hu : ‖u‖ = 1) : ‖v - ⟪u, v⟫_ℂ • u‖ ≤ ‖v‖ := by
  have h1 : ‖v - ⟪u, v⟫_ℂ • u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hu, mul_one, ← inner_conj_symm v u, RCLike.mul_conj]
    have h2 : RCLike.re (((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) ^ 2) = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    have h3 := sq_nonneg ‖⟪u, v⟫_ℂ‖
    simp only [Complex.coe_algebraMap] at h2 ⊢
    rw [h2]
    linarith
  exact (abs_le_of_sq_le_sq' h1 (norm_nonneg _)).2

/-- The norm of the matrix of second derivatives. -/
theorem norm_hessian_le (k : ℝ) (hk : 0 < k) (z : Space3) (hz : z ≠ 0) (v : Vec3) :
    ‖WithLp.toLp 2 ((hessian (fun z' => green k z' - green 0 z') z).mulVec v)‖ ≤
      (k ^ 3 / (12 * Real.pi) + k ^ 2 / (8 * Real.pi * ‖z‖)) * ‖v‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  obtain ⟨A, hA⟩ : ∃ A, A = profOne k ‖z‖ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = numTwo k ‖z‖ / (4 * Real.pi * (‖z‖ : ℂ) ^ 3) := ⟨_, rfl⟩
  let u : Vec3 := WithLp.toLp 2 fun i => ((z i / ‖z‖ : ℝ) : ℂ)
  have hu : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h2 : ∀ i, ‖u i‖ ^ 2 = z i ^ 2 / ‖z‖ ^ 2 := fun i => by
        change ‖((z i / ‖z‖ : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero 2 hn.ne')]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have huv : ⟪u, v⟫_ℂ = ∑ j, ((z j / ‖z‖ : ℝ) : ℂ) * v j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪((z j / ‖z‖ : ℝ) : ℂ), v j⟫_ℂ = _
    rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hdec : WithLp.toLp 2 ((hessian (fun z' => green k z' - green 0 z') z).mulVec v) = A • (v - ⟪u, v⟫_ℂ • u) + (B * ⟪u, v⟫_ℂ) • u := by
    ext i
    change ∑ j, hessian (fun z' => green k z' - green 0 z') z i j * v j = A * (v i - ⟪u, v⟫_ℂ * ((z i / ‖z‖ : ℝ) : ℂ)) +
      B * ⟪u, v⟫_ℂ * ((z i / ‖z‖ : ℝ) : ℂ)
    simp only [hessian_eq k hz, ← hA, ← hB, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 : ∑ j, (z i : ℂ) * (z j : ℂ) * ((B - A) / (‖z‖ : ℂ) ^ 2) * v j = (B - A) * ((z i / ‖z‖ : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
      rw [huv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    rw [h1]
    ring
  have hpi := Real.pi_pos
  have hden : ‖(4 * (Real.pi : ℂ) * (‖z‖ : ℂ) ^ 3)‖ = 4 * Real.pi * ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_of_nonneg hpi.le]
    norm_num
  have hAle : ‖A‖ ≤ k ^ 2 / (8 * Real.pi * ‖z‖) := by
    rw [hA, profOne, norm_div, hden, div_le_iff₀ (by positivity)]
    refine (norm_numOne_le k hn.le).trans (le_of_eq ?_)
    field_simp
    norm_num
  have hBle : ‖B‖ ≤ k ^ 3 / (12 * Real.pi) := by
    rw [hB, norm_div, hden, div_le_iff₀ (by positivity)]
    refine (norm_numTwo_le k hk.le hn.le).trans (le_of_eq ?_)
    field_simp
    norm_num
  have hin : ‖⟪u, v⟫_ℂ‖ ≤ ‖v‖ := (norm_inner_le_norm u v).trans (by rw [hu, one_mul])
  rw [hdec]
  calc _ ≤ ‖A • (v - ⟪u, v⟫_ℂ • u)‖ + ‖(B * ⟪u, v⟫_ℂ) • u‖ := norm_add_le _ _
    _ = ‖A‖ * ‖v - ⟪u, v⟫_ℂ • u‖ + ‖B‖ * ‖⟪u, v⟫_ℂ‖ := by rw [norm_smul, norm_smul, norm_mul, hu, mul_one]
    _ ≤ k ^ 2 / (8 * Real.pi * ‖z‖) * ‖v‖ + k ^ 3 / (12 * Real.pi) * ‖v‖ :=
        add_le_add (mul_le_mul hAle (norm_sub_proj_le u v hu) (norm_nonneg _) (by positivity))
          (mul_le_mul hBle hin (norm_nonneg _) (by positivity))
    _ = _ := by ring

private noncomputable def weight (k r : ℝ) : ℝ := 3 / (8 * Real.pi * r) + k / (12 * Real.pi)

/-- The integral of the radial majorant over a ball. -/
theorem lintegral_weight_ball (k : ℝ) (hk : 0 < k) (D : ℝ) (hD : 0 ≤ D) :
    ∫⁻ z in Metric.closedBall (0 : Space3) D, ENNReal.ofReal (3 / (8 * Real.pi * ‖z‖) + k / (12 * Real.pi)) ≤
      ENNReal.ofReal (3 / 4 * D ^ 2 + 1 / 9 * k * D ^ 3) := by
  have hpi := Real.pi_pos
  have h1 : ∫⁻ z in Metric.closedBall (0 : Space3) D, ENNReal.ofReal (3 / (8 * Real.pi * ‖z‖) + k / (12 * Real.pi)) =
      ∫⁻ z : Space3, ENNReal.ofReal ((Iic D).indicator (weight k) ‖z‖) := by
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : ‖z‖ ≤ D
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hz), indicator_of_mem (mem_Iic.2 hz), weight]
    · rw [indicator_of_notMem (fun h => hz (mem_closedBall_zero_iff.1 h)), indicator_of_notMem (fun h => hz (mem_Iic.1 h)), ENNReal.ofReal_zero]
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  have h2 : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ Space3 - 1) • (Iic D).indicator (weight k) y =
      (Ioc 0 D).indicator (fun y => 3 / (8 * Real.pi) * y + k / (12 * Real.pi) * y ^ 2) y := by
    intro y hy
    have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
    rw [hdim]
    by_cases hyD : y ≤ D
    · rw [indicator_of_mem (mem_Iic.2 hyD), indicator_of_mem (mem_Ioc.2 ⟨hy, hyD⟩), weight, smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem (fun h => hyD (mem_Iic.1 h)), indicator_of_notMem (fun h => hyD (mem_Ioc.1 h).2), smul_zero]
  have hcont : Continuous fun y : ℝ => 3 / (8 * Real.pi) * y + k / (12 * Real.pi) * y ^ 2 := by fun_prop
  have hint : Integrable (fun z : Space3 => (Iic D).indicator (weight k) ‖z‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure Space3) (f := (Iic D).indicator (weight k))).2 ?_
    refine IntegrableOn.congr_fun ?_ (fun y hy => (h2 y hy).symm) measurableSet_Ioi
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hcont.integrableOn_Icc (a := 0) (b := D)).mono_set Ioc_subset_Icc_self
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Space3 - 1) • (Iic D).indicator (weight k) y =
      3 / (8 * Real.pi) * (D ^ 2 / 2) + k / (12 * Real.pi) * (D ^ 3 / 3) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h2, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (fun y hy => mem_Ioi.2 (mem_Ioc.1 hy).1), ← intervalIntegral.integral_of_le hD,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  have h4 : (volume : Measure Space3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have h5 : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [integral_fun_norm_addHaar (volume : Measure Space3) ((Iic D).indicator (weight k)), h3, h4, h5]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  · refine Filter.Eventually.of_forall fun z => ?_
    change (0 : ℝ) ≤ (Iic D).indicator (weight k) ‖z‖
    by_cases hz : ‖z‖ ∈ Iic D
    · rw [indicator_of_mem hz]
      unfold weight
      positivity
    · rw [indicator_of_notMem hz]

end RegularHessian

end MaxwellCapacity
