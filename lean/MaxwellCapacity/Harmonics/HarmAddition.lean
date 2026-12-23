/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapGauss
public import MaxwellCapacity.Capacity.InfoCore
public import MaxwellCapacity.Harmonics.HarmRecursion

/-! The addition theorem for the solid harmonics on the diagonal. The powers of a quadratic form of two complex Gaussian variables are
expanded in monomials; a unitary change of the variables turns the form into a product of the two variables. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped Nat ENNReal NNReal ComplexConjugate

namespace MaxwellCapacity.HarmAdd

/-! ### Moments of complex Gaussian variables -/

private theorem complexGaussian_density :
    complexGaussian = (volume : Measure ℂ).withDensity fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hG : Measurable fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by fun_prop
  have hpdf : ∀ p : ℝ × ℝ, gaussianPDF 0 (1 / 2) p.1 * gaussianPDF 0 (1 / 2) p.2 =
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖Complex.measurableEquivRealProd.symm p‖ ^ 2)) := by
    intro p
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    have h1 : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change p.1 * p.1 + p.2 * p.2 = _
      ring
    rw [h1, gaussianPDFReal, gaussianPDFReal]
    have h2 : 2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by
      push_cast
      ring
    have h3 : (√Real.pi)⁻¹ * (√Real.pi)⁻¹ = Real.pi⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
    rw [h2]
    calc _ = (√Real.pi)⁻¹ * (√Real.pi)⁻¹ * (Real.exp (-(p.1 - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ))) *
          Real.exp (-(p.2 - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ)))) := by ring
      _ = _ := by
        rw [h3, ← Real.exp_add]
        congr 2
        push_cast
        ring
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p) := hf.comp (MeasurableEquiv.measurable _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hf, complexGaussian, lintegral_map hf (MeasurableEquiv.measurable _),
    gaussianReal_of_var_ne_zero _ hv, prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf',
    ← (Complex.volume_preserving_equiv_real_prod.symm _).lintegral_comp (hG.mul hf)]
  refine lintegral_congr fun p => ?_
  simp only [Pi.mul_apply]
  rw [hpdf]

theorem moment (p : ℕ) : ∫ z, ‖z‖ ^ (2 * p) ∂complexGaussian = (p ! : ℝ) := by
  rw [complexGaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * p : ℕ) : ℝ)) (by norm_num)
    (by linarith [(Nat.cast_nonneg (2 * p) : (0 : ℝ) ≤ ((2 * p : ℕ) : ℝ))])
  have h2 : ∀ z : ℂ, (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))).toReal • ‖z‖ ^ (2 * p) =
      Real.pi⁻¹ * (‖z‖ ^ (((2 * p : ℕ) : ℝ)) * Real.exp (-‖z‖ ^ (2 : ℝ))) := by
    intro z
    rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_natCast, Real.rpow_two, smul_eq_mul]
    ring
  simp only [h2]
  rw [integral_const_mul, h1]
  have h3 : (((2 * p : ℕ) : ℝ) + 2) / 2 = (p : ℝ) + 1 := by
    push_cast
    ring
  rw [h3, Real.Gamma_nat_eq_factorial]
  field_simp

instance : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  exact isProbabilityMeasure_map' (MeasurableEquiv.measurable _)

/-- The monomial `w₀^(n-k) w₁^k`. -/
private noncomputable def mono (n k : ℕ) (w : Fin 2 → ℂ) : ℂ := w 0 ^ (n - k) * w 1 ^ k

private theorem mono_measurable (n k : ℕ) : Measurable (mono n k) := by
  unfold mono
  fun_prop

theorem product_moment (p q : ℕ) : ∫ w, ‖w 0‖ ^ (2 * p) * ‖w 1‖ ^ (2 * q) ∂(noiseLaw 2) = (p ! : ℝ) * (q ! : ℝ) := by
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 2 => complexGaussian)
    (fun (i : Fin 2) (z : ℂ) => ‖z‖ ^ (2 * (if i = 0 then p else q)))
  simp only [Fin.prod_univ_two] at h1
  simp only [if_true, one_ne_zero, if_false, moment] at h1
  exact h1

private theorem product_integrable (p q : ℕ) : Integrable (fun w : Fin 2 → ℂ => ‖w 0‖ ^ (2 * p) * ‖w 1‖ ^ (2 * q)) (noiseLaw 2) := by
  by_contra h
  have h1 := product_moment p q
  rw [integral_undef h] at h1
  have h2 : (0 : ℝ) < (p ! : ℝ) * (q ! : ℝ) := mul_pos (by exact_mod_cast Nat.factorial_pos p) (by exact_mod_cast Nat.factorial_pos q)
  linarith

private theorem norm_mono_sq (n k : ℕ) (w : Fin 2 → ℂ) : ‖mono n k w‖ ^ 2 = ‖w 0‖ ^ (2 * (n - k)) * ‖w 1‖ ^ (2 * k) := by
  unfold mono
  rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - k), mul_comm k]

private theorem mono_integrable (n k k' : ℕ) : Integrable (fun w => conj (mono n k' w) * mono n k w) (noiseLaw 2) := by
  have h1 : ∀ j, Integrable (fun w => ‖mono n j w‖ ^ 2) (noiseLaw 2) := fun j => by
    simp only [norm_mono_sq]
    exact product_integrable _ _
  refine ((h1 k').add (h1 k)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((Complex.continuous_conj.measurable.comp (mono_measurable n k')).mul (mono_measurable n k)).aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖mono n k' w‖ - ‖mono n k w‖), sq_nonneg (‖mono n k' w‖), sq_nonneg (‖mono n k w‖)]

/-- Different monomials are orthogonal, because a rotation of the second variable changes the sign. -/
private theorem mono_orthogonal (n k k' : ℕ) (hk : k ≠ k') : ∫ w, conj (mono n k' w) * mono n k w ∂(noiseLaw 2) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = (k : ℂ) - k' := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact_mod_cast hk
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi / ((k : ℝ) - k') := ⟨_, rfl⟩
  have hdr : ((k : ℝ) - k') ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hk
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = cexp (θ * I) := ⟨_, rfl⟩
  have hc : conj ω = cexp (-(θ * I)) := by
    rw [hω, ← Complex.exp_conj]
    simp
  have hωω : conj ω * ω = 1 := by
    rw [hc, hω, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsign : conj ω ^ k' * ω ^ k = -1 := by
    rw [hc, hω, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    have h1 : (θ : ℂ) * ((k : ℂ) - k') = Real.pi := by
      rw [hθ]
      push_cast
      rw [← hd]
      field_simp
    linear_combination I * h1
  have hU : Matrix.diagonal ![1, ω] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simp
    · exact hωω
  have h2 := noiseLaw_map_unitary _ hU
  have hm : Measurable fun w : Fin 2 → ℂ => (Matrix.diagonal ![1, ω]).mulVec w :=
    (Matrix.mulVecLin (Matrix.diagonal ![1, ω])).continuous_of_finiteDimensional.measurable
  have h3 : ∫ w, conj (mono n k' w) * mono n k w ∂(noiseLaw 2) = -∫ w, conj (mono n k' w) * mono n k w ∂(noiseLaw 2) := by
    have hF : Measurable fun w : Fin 2 → ℂ => conj (mono n k' w) * mono n k w :=
      (Complex.continuous_conj.measurable.comp (mono_measurable n k')).mul (mono_measurable n k)
    conv_lhs => rw [← h2]
    rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have e : ∀ j, mono n j ((Matrix.diagonal ![1, ω]).mulVec w) = ω ^ j * mono n j w := by
      intro j
      unfold mono
      simp only [Matrix.mulVec_diagonal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_pow]
      ring
    change conj (mono n k' ((Matrix.diagonal ![1, ω]).mulVec w)) * mono n k ((Matrix.diagonal ![1, ω]).mulVec w) = _
    rw [e, e, map_mul, map_pow]
    linear_combination (conj (mono n k' w) * mono n k w) * hsign
  exact self_eq_neg.1 h3

/-- The square mean of a homogeneous polynomial. -/
theorem polynomial_sq_mean (n : ℕ) (c : ℕ → ℂ) :
    ∫ w : Fin 2 → ℂ, ‖∑ k ∈ Finset.range (n + 1), c k * (w 0 ^ (n - k) * w 1 ^ k)‖ ^ 2 ∂(noiseLaw 2) =
      ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 * (((n - k)! : ℝ) * (k ! : ℝ)) := by
  have h1 : ∀ w : Fin 2 → ℂ, ((‖∑ k ∈ Finset.range (n + 1), c k * (w 0 ^ (n - k) * w 1 ^ k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k' ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), conj (c k') * c k * (conj (mono n k' w) * mono n k w) := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
    unfold mono
    rw [map_mul]
    ring
  have h2 : ((∫ w : Fin 2 → ℂ, ‖∑ k ∈ Finset.range (n + 1), c k * (w 0 ^ (n - k) * w 1 ^ k)‖ ^ 2 ∂(noiseLaw 2) : ℝ) : ℂ) =
      ((∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 * (((n - k)! : ℝ) * (k ! : ℝ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_finsetSum _ fun k' _ => integrable_finsetSum _ fun k _ => (mono_integrable n k k').const_mul _]
    push_cast
    refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [integral_finsetSum _ fun k _ => (mono_integrable n k k').const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_eq_single k' (fun k _ hk => by rw [mono_orthogonal n k k' hk, mul_zero]) fun h => absurd hk' h]
    have h3 : ∫ w, conj (mono n k' w) * mono n k' w ∂(noiseLaw 2) = (((n - k')! : ℝ) * (k' ! : ℝ) : ℝ) := by
      rw [← product_moment, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      change conj (mono n k' w) * mono n k' w = ((‖w 0‖ ^ (2 * (n - k')) * ‖w 1‖ ^ (2 * k') : ℝ) : ℂ)
      rw [← norm_mono_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [h3, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  exact_mod_cast h2

/-! ### The quadratic form -/

/-- The quadratic form of the point `x`. -/
private noncomputable def form (x : E3) (w : Fin 2 → ℂ) : ℂ :=
  (x 2 : ℂ) * (w 0 * w 1) + (I / 2) * (((x 0 : ℂ) - I * (x 1 : ℂ)) * w 1 ^ 2 + ((x 0 : ℂ) + I * (x 1 : ℂ)) * w 0 ^ 2)

/-- The powers of the form are the homogeneous polynomials with the Fourier coefficients. -/
private theorem form_pow (x : E3) (w : Fin 2 → ℂ) (l : ℕ) :
    form x w ^ l = ∑ k ∈ Finset.range (2 * l + 1), HarmRec.coef ((k : ℤ) - l) l x * (w 0 ^ (2 * l - k) * w 1 ^ k) := by
  induction l with
  | zero => simp [HarmRec.coef_zero]
  | succ l ih =>
    obtain ⟨d, hd⟩ : ∃ d : ℤ → ℂ, d = fun j => HarmRec.coef (j - l) l x := ⟨_, rfl⟩
    have hlow : ∀ j : ℤ, j < 0 → d j = 0 := fun j hj => by
      rw [hd]
      exact HarmRec.coef_eq_zero l _ x (by omega)
    have hhigh : ∀ j : ℤ, 2 * (l : ℤ) < j → d j = 0 := fun j hj => by
      rw [hd]
      exact HarmRec.coef_eq_zero l _ x (by omega)
    have hS : form x w ^ l = ∑ k ∈ Finset.range (2 * l + 1), d k * (w 0 ^ (2 * l - k) * w 1 ^ k) := by
      rw [ih, hd]
    have hstep : ∀ k : ℕ, HarmRec.coef ((k : ℤ) - (l + 1 : ℕ)) (l + 1) x = (x 2 : ℂ) * d ((k : ℤ) - 1) +
        (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ)) * d ((k : ℤ) - 2) + (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ)) * d k := by
      intro k
      rw [HarmRec.coef_succ, hd]
      have e1 : (k : ℤ) - (l + 1 : ℕ) = (k : ℤ) - 1 - l := by push_cast; ring
      have e2 : (k : ℤ) - (l + 1 : ℕ) - 1 = (k : ℤ) - 2 - l := by push_cast; ring
      have e3 : (k : ℤ) - (l + 1 : ℕ) + 1 = (k : ℤ) - l := by push_cast; ring
      rw [e2, e3, e1]
    have t0 : ∑ k ∈ Finset.range (2 * (l + 1) + 1), d k * (w 0 ^ (2 * (l + 1) - k) * w 1 ^ k) = w 0 ^ 2 * form x w ^ l := by
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        hhigh ((2 * l + 1 : ℕ) : ℤ) (by push_cast; omega), hhigh ((2 * l + 1 + 1 : ℕ) : ℤ) (by push_cast; omega), zero_mul, zero_mul,
        add_zero, add_zero, hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [show 2 * (l + 1) - k = (2 * l - k) + 2 by omega, pow_add]
      ring
    have t1 : ∑ k ∈ Finset.range (2 * (l + 1) + 1), d ((k : ℤ) - 1) * (w 0 ^ (2 * (l + 1) - k) * w 1 ^ k) = w 0 * w 1 * form x w ^ l := by
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Finset.sum_range_succ', hlow (((0 : ℕ) : ℤ) - 1) (by simp), zero_mul, add_zero,
        Finset.sum_range_succ, hhigh (((2 * l + 1 + 1 : ℕ) : ℤ) - 1) (by push_cast; omega), zero_mul, add_zero, hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [show 2 * (l + 1) - (k + 1) = (2 * l - k) + 1 by omega, pow_succ, pow_succ,
        show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
      ring
    have t2 : ∑ k ∈ Finset.range (2 * (l + 1) + 1), d ((k : ℤ) - 2) * (w 0 ^ (2 * (l + 1) - k) * w 1 ^ k) = w 1 ^ 2 * form x w ^ l := by
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Finset.sum_range_succ', hlow (((0 : ℕ) : ℤ) - 2) (by simp), zero_mul, add_zero,
        Finset.sum_range_succ', hlow (((0 + 1 : ℕ) : ℤ) - 2) (by simp), zero_mul, add_zero, hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [show 2 * (l + 1) - (k + 1 + 1) = 2 * l - k by omega, pow_succ, pow_succ, show ((k + 1 + 1 : ℕ) : ℤ) - 2 = k by push_cast; ring]
      ring
    have hsum : ∑ k ∈ Finset.range (2 * (l + 1) + 1), HarmRec.coef ((k : ℤ) - (l + 1 : ℕ)) (l + 1) x *
        (w 0 ^ (2 * (l + 1) - k) * w 1 ^ k) = (x 2 : ℂ) * (w 0 * w 1 * form x w ^ l) +
          (I / 2) * ((x 0 : ℂ) - I * (x 1 : ℂ)) * (w 1 ^ 2 * form x w ^ l) +
          (I / 2) * ((x 0 : ℂ) + I * (x 1 : ℂ)) * (w 0 ^ 2 * form x w ^ l) := by
      rw [← t0, ← t1, ← t2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hstep]
      ring
    rw [hsum, pow_succ]
    nth_rewrite 2 [form]
    ring

/-- Off the axis the form is, up to a phase, the product of the two coordinates in an orthonormal basis. -/
private theorem form_unitary (x : E3) (hx : ‖x‖ = 1) (haxis : ¬(x 0 = 0 ∧ x 1 = 0)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ w : Fin 2 → ℂ, ‖form x w‖ = ‖(U.mulVec w) 0‖ * ‖(U.mulVec w) 1‖ := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = x 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (x 0 : ℂ) + I * (x 1 : ℂ) := ⟨_, rfl⟩
  have hcu : conj u = (x 0 : ℂ) - I * (x 1 : ℂ) := by
    rw [hu]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_three] at h1
    linarith
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases not_and_or.1 haxis with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0)]
  have huu : u * conj u = 1 - (z : ℂ) ^ 2 := by
    rw [hcu, hu, hz]
    have h1 : ((x 0 : ℂ)) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 = 1 := by
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) hsq
      push_cast at h2
      exact h2
    linear_combination h1 - (x 1 : ℂ) ^ 2 * Complex.I_sq
  have hz2 : z ^ 2 < 1 := by
    rw [hz]
    linarith
  have hz1 : 0 < 1 - z := by nlinarith [sq_nonneg (z + 1)]
  have hz1' : 0 < 1 + z := by nlinarith [sq_nonneg (z - 1)]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huu
    have h1 : (1 : ℝ) - z ^ 2 = 0 := by exact_mod_cast huu.symm
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (√(2 * (1 - z)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (√(2 * (1 + z)))⁻¹ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hp2 : p ^ 2 * (2 * (1 - z)) = 1 := by
    rw [hp, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hq2 : q ^ 2 * (2 * (1 + z)) = 1 := by
    rw [hq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hp2c : (p : ℂ) ^ 2 * (2 * (1 - (z : ℂ))) = 1 := by exact_mod_cast hp2
  have hq2c : (q : ℂ) ^ 2 * (2 * (1 + (z : ℂ))) = 1 := by exact_mod_cast hq2
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U = !![(p : ℂ) * u, (p : ℂ) * (I * (1 - z)); (q : ℂ) * u, (q : ℂ) * (-(I * (1 + z)))] := ⟨_, rfl⟩
  refine ⟨U, ?_, fun w => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, hU]
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    have hI := Complex.I_sq
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.star_def, map_mul, map_neg, map_sub, map_add, map_one, Complex.conj_ofReal, Complex.conj_I,
        Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
    · linear_combination hp2c + (p : ℂ) ^ 2 * huu - (p : ℂ) ^ 2 * (1 - (z : ℂ)) ^ 2 * hI
    · linear_combination (p : ℂ) * (q : ℂ) * huu + (p : ℂ) * (q : ℂ) * (1 - (z : ℂ)) * (1 + (z : ℂ)) * hI
    · linear_combination (p : ℂ) * (q : ℂ) * huu + (p : ℂ) * (q : ℂ) * (1 - (z : ℂ)) * (1 + (z : ℂ)) * hI
    · linear_combination hq2c + (q : ℂ) ^ 2 * huu - (q : ℂ) ^ 2 * (1 + (z : ℂ)) ^ 2 * hI
  · have h1 : (U.mulVec w) 0 = (p : ℂ) * (u * w 0 + I * (1 - z) * w 1) := by
      rw [hU]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have h2 : (U.mulVec w) 1 = (q : ℂ) * (u * w 0 - I * (1 + z) * w 1) := by
      rw [hU]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have h3 : 2 * u * form x w = I * ((u * w 0 + I * (1 - z) * w 1) * (u * w 0 - I * (1 + z) * w 1)) := by
      unfold form
      rw [← hu, ← hcu, ← hz]
      linear_combination (I * w 1 ^ 2) * huu + (I * w 1 ^ 2 * (1 - (z : ℂ) ^ 2) + 2 * (z : ℂ) * u * w 0 * w 1) * Complex.I_sq
    have hnu : ‖u‖ ^ 2 = 1 - z ^ 2 := by
      have h4 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((1 - z ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, huu]
        push_cast
        ring
      exact_mod_cast h4
    have hnu0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h5 : 2 * ‖u‖ * (p * q) = 1 := by
      have h6 : (2 * ‖u‖ * (p * q)) ^ 2 = 1 := by
        calc (2 * ‖u‖ * (p * q)) ^ 2 = 4 * ‖u‖ ^ 2 * p ^ 2 * q ^ 2 := by ring
          _ = (p ^ 2 * (2 * (1 - z))) * (q ^ 2 * (2 * (1 + z))) := by rw [hnu]; ring
          _ = 1 := by rw [hp2, hq2, one_mul]
      exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h6
    have h7 := congrArg norm h3
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul] at h7
    rw [show ‖(2 : ℂ)‖ = 2 by simp] at h7
    rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hq0.le]
    calc ‖form x w‖ = 2 * ‖u‖ * (p * q) * ‖form x w‖ := by rw [h5, one_mul]
      _ = p * q * (2 * ‖u‖ * ‖form x w‖) := by ring
      _ = _ := by
        rw [h7]
        ring

/-- The weighted square sum of the Fourier coefficients. -/
theorem sum_coef_sq (l : ℕ) (x : E3) (hx : ‖x‖ = 1) (haxis : ¬(x 0 = 0 ∧ x 1 = 0)) :
    ∑ k ∈ Finset.range (2 * l + 1), ‖HarmRec.coef ((k : ℤ) - l) l x‖ ^ 2 * (((2 * l - k)! : ℝ) * (k ! : ℝ)) = (l ! : ℝ) ^ 2 := by
  obtain ⟨U, hU, hform⟩ := form_unitary x hx haxis
  rw [← polynomial_sq_mean]
  have hm : Measurable fun w : Fin 2 → ℂ => U.mulVec w := (Matrix.mulVecLin U).continuous_of_finiteDimensional.measurable
  have h1 : ∀ w : Fin 2 → ℂ, ‖∑ k ∈ Finset.range (2 * l + 1), HarmRec.coef ((k : ℤ) - l) l x * (w 0 ^ (2 * l - k) * w 1 ^ k)‖ ^ 2 =
      ‖(U.mulVec w) 0‖ ^ (2 * l) * ‖(U.mulVec w) 1‖ ^ (2 * l) := by
    intro w
    rw [← form_pow, norm_pow, hform, ← pow_mul, mul_pow, mul_comm l 2]
  simp only [h1]
  have h2 := integral_map (μ := noiseLaw 2) hm.aemeasurable
    (f := fun w : Fin 2 → ℂ => ‖w 0‖ ^ (2 * l) * ‖w 1‖ ^ (2 * l)) (by fun_prop)
  rw [noiseLaw_map_unitary U hU] at h2
  rw [← h2, product_moment]
  ring

/-- The addition theorem on the diagonal, on the unit sphere off the axis. -/
theorem sum_harm_sq (l : ℕ) (x : E3) (hx : ‖x‖ = 1) (haxis : ¬(x 0 = 0 ∧ x 1 = 0)) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 = 2 * (l : ℝ) + 1 := by
  have hl : (0 : ℝ) < (l ! : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hterm : ∀ m ∈ Finset.Icc (-(l : ℤ)) l, ‖harm m (l - m.natAbs) x‖ ^ 2 =
      (2 * (l : ℝ) + 1) / (l ! : ℝ) ^ 2 * (‖HarmRec.coef m l x‖ ^ 2 * ((((l : ℤ) - m).toNat ! : ℝ) * (((l : ℤ) + m).toNat ! : ℝ))) := by
    intro m hm
    have hm' := Finset.mem_Icc.1 hm
    obtain ⟨i, hi⟩ : ∃ i, i = l - m.natAbs := ⟨_, rfl⟩
    have hdeg : deg m i = l := by unfold deg; omega
    have h1 : harm m i x = ((√((2 * (l : ℝ) + 1) * ((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) : ℝ) : ℂ) / (l ! : ℂ) * HarmRec.coef m l x := by
      unfold harm HarmRec.coef
      have h4 : ∀ α : ℝ, cdot (waveVec 1 1 α) x ^ (deg m i) / ((deg m i)! : ℂ) * cexp (-(I * m * α)) =
          ((deg m i)! : ℂ)⁻¹ * (cdot (waveVec 1 1 α) x ^ (deg m i) * cexp (-(I * m * α))) := fun α => by ring
      have h5 : (((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) = (2 * (l : ℝ) + 1) * ((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ)) := by
        rw [hdeg]
        push_cast
        ring
      simp only [h4]
      rw [h5, intervalIntegral.integral_const_mul, hdeg]
      ring
    have h2 : (i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ) = (((l : ℤ) - m).toNat ! : ℝ) * (((l : ℤ) + m).toNat ! : ℝ) := by
      rcases le_total 0 m with h | h
      · rw [show ((l : ℤ) - m).toNat = i by omega, show ((l : ℤ) + m).toNat = i + 2 * m.natAbs by omega]
      · rw [show ((l : ℤ) - m).toNat = i + 2 * m.natAbs by omega, show ((l : ℤ) + m).toNat = i by omega, mul_comm]
    rw [← hi, h1, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
      Real.sq_sqrt (by positivity), h2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h3 : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖HarmRec.coef m l x‖ ^ 2 * ((((l : ℤ) - m).toNat ! : ℝ) * (((l : ℤ) + m).toNat ! : ℝ)) =
      (l ! : ℝ) ^ 2 := by
    rw [← sum_coef_sq l x hx haxis]
    symm
    refine Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ) - l) (fun k hk => ?_) (fun a _ b _ h => by simpa using h) (fun m hm => ?_) fun k hk => ?_
    · have := Finset.mem_range.1 hk
      rw [Finset.mem_Icc]
      omega
    · have hm' := Finset.mem_Icc.1 hm
      refine ⟨(m + l).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · have := Finset.mem_range.1 hk
      rw [show ((l : ℤ) - ((k : ℤ) - l)).toNat = 2 * l - k by omega, show ((l : ℤ) + ((k : ℤ) - l)).toNat = k by omega]
  rw [h3]
  field_simp

end MaxwellCapacity.HarmAdd
