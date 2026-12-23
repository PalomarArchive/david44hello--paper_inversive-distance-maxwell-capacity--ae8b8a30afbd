/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.FieldConj
public import MaxwellCapacity.Kernels.KernelL2
public import MaxwellCapacity.Kernels.RegularHessian
public import MaxwellCapacity.Kernels.SphereKernel
public import MaxwellCapacity.Waves.WaveFubini

/-! Reciprocity of the self-operator of a bounded body, and its nonnegative radiated power. -/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MaxwellCapacity

namespace SelfOpSigns

/-! ### Matrix kernels as double integrals -/

private theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul_left h b
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := mul_le_mul_right h a
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

/-- The square estimate for the integral of the norm of the kernel. -/
def SquareFinite (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (μ : Measure Space3) (f : Space3 → Vec3) : Prop :=
  ∫⁻ x, (∫⁻ y, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ ∂μ) ^ 2 ∂μ ≠ ∞

private theorem ae_integrable (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j) (μ : Measure Space3)
    [SFinite μ] (f : Lp Vec3 2 μ) (hf : SquareFinite κ μ f) :
    ∀ᵐ x ∂μ, Integrable (fun y => (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)) μ := by
  have hsm := stronglyMeasurable_kernel κ hκ f (Lp.stronglyMeasurable f)
  have hm : Measurable fun x => ∫⁻ y, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ ∂μ := hsm.enorm.lintegral_prod_right'
  filter_upwards [ae_lt_top (hm.pow_const 2) hf] with x hx
  refine ⟨(hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  exact (ENNReal.pow_lt_top_iff.1 hx).resolve_right two_ne_zero

/-- The pairing of the output of a kernel operator with a field is a double integral. -/
private theorem pairing (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j) (μ : Measure Space3)
    [SFinite μ] (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) (hT : HasMatrixKernel κ T) (f : Lp Vec3 2 μ) (hf : SquareFinite κ μ f)
    (h : Space3 → Vec3) (hh : StronglyMeasurable h) (hh2 : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ ≠ ∞) :
    Integrable (fun p : Space3 × Space3 => ∑ i, (WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3) i * h p.1 i) (μ.prod μ) ∧
      ∫ x, ∑ i, T f x i * h x i ∂μ = ∫ p : Space3 × Space3, ∑ i, (WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3) i * h p.1 i ∂μ.prod μ := by
  have hsm := stronglyMeasurable_kernel κ hκ f (Lp.stronglyMeasurable f)
  have hm : Measurable fun x => ∫⁻ y, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ ∂μ := hsm.enorm.lintegral_prod_right'
  have hdom : Integrable (fun p : Space3 × Space3 => ‖(WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3)‖ * ‖h p.1‖) (μ.prod μ) := by
    have hme : StronglyMeasurable fun p : Space3 × Space3 => ‖(WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3)‖ * ‖h p.1‖ :=
      hsm.norm.mul (hh.comp_measurable measurable_fst).norm
    refine ⟨hme.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hme.enorm.aemeasurable]
    have h1 : ∀ x, ∫⁻ y, ‖‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ * ‖h x‖‖ₑ ∂μ ≤
        (∫⁻ y, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ ∂μ) ^ 2 + ‖h x‖ₑ ^ 2 := by
      intro x
      have h2 : ∫⁻ y, ‖‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ * ‖h x‖‖ₑ ∂μ =
          (∫⁻ y, ‖(WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3)‖ₑ ∂μ) * ‖h x‖ₑ := by
        rw [← lintegral_mul_const' _ _ enorm_ne_top]
        refine lintegral_congr fun y => ?_
        rw [enorm_mul, enorm_norm, enorm_norm]
      rw [h2]
      exact mul_le_sq_add_sq _ _
    refine lt_of_le_of_lt (lintegral_mono h1) ?_
    rw [lintegral_add_left (hm.pow_const 2)]
    exact ENNReal.add_lt_top.2 ⟨hf.lt_top, hh2.lt_top⟩
  have hcoord : ∀ i, Continuous fun v : Vec3 => v i := fun i => PiLp.continuous_apply 2 _ i
  have hint : Integrable (fun p : Space3 × Space3 => ∑ i, (WithLp.toLp 2 ((κ (p.1 - p.2)).mulVec (f p.2)) : Vec3) i * h p.1 i) (μ.prod μ) := by
    refine integrable_finset_sum _ fun i _ => hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hcoord i).comp_stronglyMeasurable hsm).mul ((hcoord i).comp_stronglyMeasurable (hh.comp_measurable measurable_fst))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le _ i) (PiLp.norm_apply_le _ i) (norm_nonneg _) (norm_nonneg _)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hT f, ae_integrable κ hκ μ f hf] with x hx hix
  rw [hx]
  have h3 : ∀ i, Integrable (fun y => (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3) i) μ := fun i =>
    (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).integrable_comp hix
  have h4 : ∀ i, (∫ y, (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3) ∂μ) i =
      ∫ y, (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3) i ∂μ := fun i =>
    ((EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).integral_comp_comm hix).symm
  change _ = ∫ y, ∑ i, (WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) : Vec3) i * h x i ∂μ
  rw [integral_finset_sum _ fun i _ => (h3 i).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h4, integral_mul_const]

private theorem ae_ne_diagonal (μ : Measure Space3) [SFinite μ] [NullSingletonClass μ] : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  have h1 : (μ.prod μ) {p : Space3 × Space3 | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine Eventually.of_forall fun x => ?_
    have h2 : Prod.mk x ⁻¹' {p : Space3 × Space3 | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    change μ (Prod.mk x ⁻¹' {p : Space3 × Space3 | p.1 = p.2}) = 0
    rw [h2]
    exact measure_singleton x
  rw [ae_iff]
  simpa using h1

theorem lintegral_sq_ne_top {μ : Measure Space3} (f : Lp Vec3 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ∞ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  have h2 : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by simpa using h
  rw [← h2]
  exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)

private theorem kernel_coord (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (z : Space3) (v : Vec3) (i : Fin 3) :
    (WithLp.toLp 2 ((κ z).mulVec v) : Vec3) i = ∑ j, κ z i j * v j := rfl

private theorem mulVec_coord (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (i : Fin 3) : A.mulVec v i = ∑ j, A i j * v j := rfl

/-- An operator with a symmetric even kernel is reciprocal. -/
private theorem reciprocal_of_symm (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (hκ : ∀ i j, Measurable fun z => κ z i j) (μ : Measure Space3)
    [SFinite μ] [NullSingletonClass μ] (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) (hT : HasMatrixKernel κ T) (hf : ∀ f : Lp Vec3 2 μ, SquareFinite κ μ f)
    (hsym : ∀ z, z ≠ 0 → ∀ i j, κ z i j = κ (-z) j i) : IsReciprocal T := by
  intro f g
  have h1 := (pairing κ hκ μ T hT f (hf f) g (Lp.stronglyMeasurable g) (lintegral_sq_ne_top g)).2
  have h2 := (pairing κ hκ μ T hT g (hf g) f (Lp.stronglyMeasurable f) (lintegral_sq_ne_top f)).2
  have h3 : bilin f (T g) = ∫ x, ∑ i, T g x i * f x i ∂μ := by
    unfold bilin
    exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [h3, h2, bilin, h1, ← integral_prod_swap]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_diagonal μ] with p hp
  change ∑ i, (WithLp.toLp 2 ((κ (p.2 - p.1)).mulVec (f p.1)) : Vec3) i * g p.2 i = _
  simp only [mulVec_coord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym _ (sub_ne_zero.2 hp.symm) i j, neg_sub]
  ring

/-! ### Radiated power -/

private noncomputable def wvec (k : ℝ) (ω : Metric.sphere (0 : E3) 1) : Fin 3 → ℂ := fun i => -(I * k * ((ω : E3) i : ℂ))

private noncomputable def rho (i j : Fin 3) (ω : Metric.sphere (0 : E3) 1) : ℂ := (if i = j then 1 else 0) - ((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)

private theorem continuous_rho (i j : Fin 3) : Continuous (rho i j) := by
  have h : ∀ i : Fin 3, Continuous fun ω : Metric.sphere (0 : E3) 1 => ((ω : E3) i : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  exact continuous_const.sub ((h i).mul (h j))

private theorem abs_coord_le (ω : Metric.sphere (0 : E3) 1) (i : Fin 3) : ‖((ω : E3) i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le _ i).trans (mem_sphere_zero_iff_norm.1 ω.2).le

private theorem norm_rho_le (i j : Fin 3) (ω : Metric.sphere (0 : E3) 1) : ‖rho i j ω‖ ≤ 2 := by
  have h1 : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have h2 : ‖((ω : E3) i : ℂ) * ((ω : E3) j : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (abs_coord_le ω i) (norm_nonneg _) (abs_coord_le ω j)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_wave (k : ℝ) (ω : Metric.sphere (0 : E3) 1) (x : Space3) : ‖planeWave (wvec k ω) x‖ = 1 := by
  rw [planeWave, Complex.norm_exp, cdot, Complex.re_sum]
  have h : ∀ i, (wvec k ω i * (x i : ℂ)).re = 0 := fun i => by simp [wvec]
  simp [h]

/-- The transverse part of an amplitude has nonnegative energy. -/
private theorem transverse_nonneg (ω : Metric.sphere (0 : E3) 1) (F : Fin 3 → ℂ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∑ i, ∑ j, rho i j ω * (conj (F i) * F j) = (Q : ℂ) := by
  refine ⟨∑ i, ‖F i‖ ^ 2 - ‖∑ i, ((ω : E3) i : ℂ) * F i‖ ^ 2, ?_, ?_⟩
  · have h1 : ‖∑ i, ((ω : E3) i : ℂ) * F i‖ ≤ ∑ i, |(ω : E3) i| * ‖F i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |(ω : E3) i|) fun i => ‖F i‖
    have h3 : ∑ i, |(ω : E3) i| ^ 2 = 1 := by
      have h4 := EuclideanSpace.real_norm_sq_eq (ω : E3)
      rw [mem_sphere_zero_iff_norm.1 ω.2, one_pow] at h4
      rw [Finset.sum_congr rfl fun i _ => sq_abs ((ω : E3) i)]
      exact h4.symm
    rw [h3, one_mul] at h2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  · have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_sub, h1, Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => h1 (F i), map_sum]
    simp only [rho, map_mul, Complex.conj_ofReal, Fin.sum_univ_three]
    simp
    ring

/-- One entry of the imaginary part of the kernel, integrated against two densities. -/
private theorem entry_fubini (k : ℝ) (i j : Fin 3) (μ : Measure Space3) [IsFiniteMeasure μ] (a : ℝ) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (f g : Space3 → ℂ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : Space3 × Space3 => conj (g p.1) * (SphereKernel.superpose k (rho i j) (p.1 - p.2) * f p.2)) (μ.prod μ) ∧
    Integrable (fun ω => rho i j ω * (conj (∫ x, planeWave (wvec k ω) x * g x ∂μ) * ∫ y, planeWave (wvec k ω) y * f y ∂μ)) sphereMeasure ∧
    ∫ p : Space3 × Space3, conj (g p.1) * (SphereKernel.superpose k (rho i j) (p.1 - p.2) * f p.2) ∂μ.prod μ =
      ∫ ω, rho i j ω * (conj (∫ x, planeWave (wvec k ω) x * g x ∂μ) * ∫ y, planeWave (wvec k ω) y * f y ∂μ) ∂sphereMeasure := by
  have hcg : Integrable (fun x => conj (g x)) μ := Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have h1 : Integrable (fun p : Space3 × Space3 => conj (g p.1) * (SphereKernel.superpose k (rho i j) (p.1 - p.2) * f p.2)) (μ.prod μ) := by
    have h2 := (hcg.mul_prod hf).bdd_mul (c := 2)
      (((SphereKernel.continuous_superpose k _ (continuous_rho i j)).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        (μ := μ.prod μ)) (Eventually.of_forall fun p => SphereKernel.norm_superpose_le k _ 2 (norm_rho_le i j) _)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    change SphereKernel.superpose k (rho i j) (p.1 - p.2) * (conj (g p.1) * f p.2) = _
    ring
  have hw : Measurable (wvec k) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_const.mul (Complex.measurable_ofReal.comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable)).neg
  have h3 := wave_fubini sphereMeasure μ μ a a hμ hμ (wvec k) (wvec k) hw hw (rho i j) (continuous_rho i j).measurable (fun _ => 2)
    (integrable_const _) (Eventually.of_forall fun ω x _ y _ => by
      rw [norm_wave, norm_wave, mul_one, mul_one]
      exact norm_rho_le i j ω) f g hf hg
  refine ⟨h1, h3.1, ?_⟩
  rw [integral_prod _ h1, ← h3.2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ y, conj (g x) * (SphereKernel.superpose k (rho i j) (x - y) * f y) ∂μ = _
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change SphereKernel.superpose k (rho i j) (x - y) * f y = _
  rw [SphereKernel.superpose_eq_integral]
  rfl

private theorem integrable_coord (μ : Measure Space3) [IsFiniteMeasure μ] (f : Lp Vec3 2 μ) (i : Fin 3) : Integrable (fun x => f x i) μ :=
  (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).integrable_comp ((Lp.memLp f).integrable one_le_two)

/-- The regular part radiates a nonnegative power. -/
private theorem im_inner_nonneg (k : ℝ) (hk : 0 < k) (μ : Measure Space3) [IsFiniteMeasure μ] [NullSingletonClass μ] (a : ℝ)
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) (hT : HasMatrixKernel (dyadicRegular k) T)
    (f : Lp Vec3 2 μ) (hf : SquareFinite (dyadicRegular k) μ f) : 0 ≤ (⟪f, T f⟫_ℂ).im := by
  let h : Space3 → Vec3 := fun x => WithLp.toLp 2 fun i => conj (f x i)
  have hh : StronglyMeasurable h := by
    have h1 : Continuous fun v : Vec3 => (WithLp.toLp 2 fun i => conj (v i) : Vec3) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))
    exact h1.comp_stronglyMeasurable (Lp.stronglyMeasurable f)
  have hh2 : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ ≠ ∞ := by
    have h1 : ∀ x, ‖h x‖ₑ = ‖f x‖ₑ := fun x => by
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
      congr 1
      simp [h, EuclideanSpace.norm_eq]
    simp only [h1]
    exact lintegral_sq_ne_top f
  obtain ⟨hint, heq⟩ := pairing (dyadicRegular k) (RegularHessian.dyadicRegular_measurable k) μ T hT f hf h hh hh2
  let Φ : Space3 × Space3 → ℂ := fun p => ∑ i, (WithLp.toLp 2 ((dyadicRegular k (p.1 - p.2)).mulVec (f p.2)) : Vec3) i * h p.1 i
  have hq : ⟪f, T f⟫_ℂ = ∫ p, Φ p ∂μ.prod μ := by
    refine Eq.trans ?_ heq
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ⟪f x, T f x⟫_ℂ = _
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hcq : conj ⟪f, T f⟫_ℂ = ∫ p, conj (Φ p.swap) ∂μ.prod μ := by
    rw [integral_prod_swap (fun p => conj (Φ p)), integral_conj, hq]
  have hswap : Integrable (fun p : Space3 × Space3 => conj (Φ p.swap)) (μ.prod μ) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint.swap
  let c : ℂ := 2 * I * (k / (4 * Real.pi))
  have hdiff : ⟪f, T f⟫_ℂ - conj ⟪f, T f⟫_ℂ = ∫ p : Space3 × Space3, ∑ i, ∑ j,
      c * (conj (f p.1 i) * (SphereKernel.superpose k (rho i j) (p.1 - p.2) * f p.2 j)) ∂μ.prod μ := by
    rw [hcq, hq, ← integral_sub hint hswap]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_diagonal μ] with p hp
    have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have e1 : Φ p = ∑ i, ∑ j, dyadicRegular k (p.1 - p.2) i j * (conj (f p.1 i) * f p.2 j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kernel_coord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ * _ * conj (f p.1 i) = _
      ring
    have e2 : conj (Φ p.swap) = ∑ i, ∑ j, conj (dyadicRegular k (p.1 - p.2) i j) * (conj (f p.1 i) * f p.2 j) := by
      change conj (∑ i, (WithLp.toLp 2 ((dyadicRegular k (p.2 - p.1)).mulVec (f p.1)) : Vec3) i * conj (f p.2 i)) = _
      simp only [mulVec_coord, Finset.sum_mul, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [RegularHessian.dyadicRegular_symm k hz i j, neg_sub, map_mul, map_mul, Complex.conj_conj]
      ring
    change Φ p - conj (Φ p.swap) = _
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := SphereKernel.dyadicRegular_sub_conj k hk hz i j
    change _ = c * SphereKernel.superpose k (rho i j) (p.1 - p.2) at h1
    linear_combination (conj (f p.1 i) * f p.2 j) * h1
  have hent := fun i j => entry_fubini k i j μ a hμ (fun x => f x j) (fun x => f x i) (integrable_coord μ f j) (integrable_coord μ f i)
  let F : Metric.sphere (0 : E3) 1 → Fin 3 → ℂ := fun ω i => ∫ y, planeWave (wvec k ω) y * f y i ∂μ
  choose Q hQ0 hQ using fun ω => transverse_nonneg ω (F ω)
  have htot : ⟪f, T f⟫_ℂ - conj ⟪f, T f⟫_ℂ = c * ((∫ ω, Q ω ∂sphereMeasure : ℝ) : ℂ) := by
    rw [hdiff, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hent i j).1.const_mul c]
    have h1 : ∀ i, ∫ p : Space3 × Space3, ∑ j, c * (conj (f p.1 i) * (SphereKernel.superpose k (rho i j) (p.1 - p.2) * f p.2 j)) ∂μ.prod μ =
        ∑ j, c * ∫ ω, rho i j ω * (conj (F ω i) * F ω j) ∂sphereMeasure := fun i => by
      rw [integral_finset_sum _ fun j _ => (hent i j).1.const_mul c]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (hent i j).2.2]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← integral_complex_ofReal, ← integral_congr_ae (Eventually.of_forall hQ),
      integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hent i j).2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hent i j).2.1, Finset.mul_sum]
  have h1 : (⟪f, T f⟫_ℂ).im = k / (4 * Real.pi) * ∫ ω, Q ω ∂sphereMeasure := by
    have h2 := congrArg Complex.im htot
    have h3 : c * ((∫ ω, Q ω ∂sphereMeasure : ℝ) : ℂ) = ((2 * (k / (4 * Real.pi) * ∫ ω, Q ω ∂sphereMeasure) : ℝ) : ℂ) * I := by
      simp only [c]
      push_cast
      ring
    rw [h3, Complex.sub_im, Complex.conj_im, Complex.im_ofReal_mul, Complex.I_im] at h2
    linarith
  rw [h1]
  have hpi := Real.pi_pos
  exact mul_nonneg (by positivity) (integral_nonneg hQ0)

/-! ### The static part -/

private theorem conj_mem_gradientFields (κ : Lp Vec3 2 (volume : Measure Space3) →L⋆[ℂ] Lp Vec3 2 (volume : Measure Space3))
    (hκ : ∀ f, κ f =ᵐ[volume] fun x => WithLp.toLp 2 fun i => conj (f x i)) (u : Lp Vec3 2 (volume : Measure Space3))
    (hu : u ∈ gradientFields) : κ u ∈ gradientFields := by
  unfold gradientFields at hu ⊢
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu ⊢
  refine map_mem_closure κ.continuous hu fun v hv => ?_
  rw [SetLike.mem_coe] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨φ, h1, h2, h3⟩ := hf
      refine Submodule.subset_span ⟨fun x => conj (φ x), Complex.conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
      filter_upwards [hκ f, h3] with x h4 h5
      rw [h4, h5]
      ext i
      have h := Complex.conjCLE.comp_fderiv (f := φ) (x := x)
      exact (congrArg (fun L : Space3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h).symm
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | add f g _ _ h1 h2 =>
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
  | smul c f _ h1 =>
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ h1

private theorem conj_projection [gradientFields.HasOrthogonalProjection]
    (κ : Lp Vec3 2 (volume : Measure Space3) →L⋆[ℂ] Lp Vec3 2 (volume : Measure Space3)) (hκc : IsConjugation κ)
    (hκ : ∀ f, κ f =ᵐ[volume] fun x => WithLp.toLp 2 fun i => conj (f x i)) (u : Lp Vec3 2 (volume : Measure Space3)) :
    κ (gradientFields.starProjection u) = gradientFields.starProjection (κ u) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (conj_mem_gradientFields κ hκ _ (Submodule.starProjection_apply_mem _ u)) ?_
  intro w hw
  rw [← map_sub, ← hκc.involutive w, hκc.inner_conj, Submodule.starProjection_inner_eq_zero u _ (conj_mem_gradientFields κ hκ w hw), map_zero]

/-- A projection that commutes with a conjugation, compressed to another space. -/
private theorem compressed_projection {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (κ : E →L⋆[ℂ] E) (κ' : F →L⋆[ℂ] F) (hκ : IsConjugation κ)
    (hκ' : IsConjugation κ') (R : E →L[ℂ] F) (hR : ∀ x, κ' (R x) = R (κ x)) (P : E →L[ℂ] E) (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hPP : ∀ x, P (P x) = P x) (hκP : ∀ x, κ (P x) = P (κ x)) :
    (∀ f g, ⟪κ' (R (P (ContinuousLinearMap.adjoint R f))), g⟫_ℂ = ⟪κ' f, R (P (ContinuousLinearMap.adjoint R g))⟫_ℂ) ∧
      ∀ f, (⟪f, R (P (ContinuousLinearMap.adjoint R f))⟫_ℂ).im = 0 := by
  have h1 : ∀ f, κ (ContinuousLinearMap.adjoint R f) = ContinuousLinearMap.adjoint R (κ' f) := fun f => by
    refine ext_inner_right ℂ fun y => ?_
    have h2 := hκ.inner_conj (ContinuousLinearMap.adjoint R f) (κ y)
    rw [hκ.involutive, ContinuousLinearMap.adjoint_inner_left, ← hR] at h2
    have h3 := hκ'.inner_conj f (κ' (R y))
    rw [hκ'.involutive] at h3
    rw [h2, ContinuousLinearMap.adjoint_inner_left, h3]
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · rw [hR, hκP, h1, ← ContinuousLinearMap.adjoint_inner_right, hP, ContinuousLinearMap.adjoint_inner_left]
  · rw [← ContinuousLinearMap.adjoint_inner_left, ← hPP, ← hP]
    exact inner_self_im (𝕜 := ℂ) _

private theorem projection_facts [gradientFields.HasOrthogonalProjection] :
    ∃ P : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3), P = gradientFields.starProjection ∧
      (∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) ∧ (∀ x, P (P x) = P x) ∧
      ∀ κ : Lp Vec3 2 (volume : Measure Space3) →L⋆[ℂ] Lp Vec3 2 (volume : Measure Space3), IsConjugation κ →
        (∀ f, κ f =ᵐ[volume] fun x => WithLp.toLp 2 fun i => conj (f x i)) → ∀ u, κ (P u) = P (κ u) :=
  ⟨_, rfl, Submodule.inner_starProjection_left_eq_right _, fun x =>
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x), fun κ h1 h2 => conj_projection κ h1 h2⟩

private theorem static_abstract (C : Set Space3) (P : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3))
    (R : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume.restrict C)) (hR : ∀ F, R F =ᵐ[volume.restrict C] F)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (hPP : ∀ x, P (P x) = P x)
    (hκP : ∀ κ : Lp Vec3 2 (volume : Measure Space3) →L⋆[ℂ] Lp Vec3 2 (volume : Measure Space3), IsConjugation κ →
        (∀ f, κ f =ᵐ[volume] fun x => WithLp.toLp 2 fun i => conj (f x i)) → ∀ u, κ (P u) = P (κ u))
    (A : Lp Vec3 2 (volume.restrict C) →L[ℂ] Lp Vec3 2 (volume.restrict C)) (hA : ∀ f, A f = R (P (ContinuousLinearMap.adjoint R f))) :
    IsReciprocal A ∧ ∀ f, (⟪f, A f⟫_ℂ).im = 0 := by
  obtain ⟨κ, hκc, hκ, _⟩ := exists_fieldConj_bilin (volume : Measure Space3)
  obtain ⟨κ', hκc', hκ', hbil'⟩ := exists_fieldConj_bilin (volume.restrict C)
  have hres : ∀ F, κ' (R F) = R (κ F) := by
    intro F
    refine Lp.ext ?_
    filter_upwards [hκ' (R F), hR F, hR (κ F), ae_restrict_of_ae (hκ F)] with x h1 h2 h3 h4
    rw [h1, h3, h4, h2]
  obtain ⟨h1, h2⟩ := compressed_projection κ κ' hκc hκc' R hres P hP hPP (hκP κ hκc hκ)
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · rw [hbil', hbil', hA, hA]
    exact h1 f g
  · rw [hA]
    exact h2 f

private theorem static_part [gradientFields.HasOrthogonalProjection] (C : Set Space3) (A : Lp Vec3 2 (volume.restrict C) →L[ℂ] Lp Vec3 2 (volume.restrict C))
    (hA : A = restrictField C ∘L gradientFields.starProjection ∘L ContinuousLinearMap.adjoint (restrictField C)) :
    IsReciprocal A ∧ ∀ f, (⟪f, A f⟫_ℂ).im = 0 := by
  obtain ⟨P, hPdef, hP, hPP, hκP⟩ := projection_facts
  rw [← hPdef] at hA
  refine static_abstract C P (restrictField C) (fun F => LpToLpRestrictCLM_coeFn ℂ C F) hP hPP hκP A fun f => ?_
  rw [hA]
  rfl

/-- Reciprocity and dissipation of the self-operator of a bounded body. -/
theorem selfOp_reciprocity_dissipation (k : ℝ) (hk : 0 < k) (C : Set Space3) (hb : Bornology.IsBounded C)
    (hT : HasMatrixKernel (dyadicRegular k) (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C)))
    (hf : ∀ f : Lp Vec3 2 (volume.restrict C), SquareFinite (dyadicRegular k) (volume.restrict C) f) :
    IsReciprocal (selfOp k C) ∧ IsDissipative 0 (selfOp k C) := by
  haveI := KernelBasics.finiteMeasure_restrict_of_bounded hb
  haveI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  obtain ⟨T, hTdef⟩ : ∃ T, T = matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = restrictField C ∘L gradientFields.starProjection ∘L ContinuousLinearMap.adjoint (restrictField C) := ⟨_, rfl⟩
  have hS : ∀ f, selfOp k C f = T f - ((k : ℂ) ^ 2)⁻¹ • A f := fun f => by
    rw [hTdef, hA]
    rfl
  rw [← hTdef] at hT
  have h1 := static_part C A hA
  have h2 := reciprocal_of_symm (dyadicRegular k) (RegularHessian.dyadicRegular_measurable k) (volume.restrict C) T hT hf
    fun z hz i j => RegularHessian.dyadicRegular_symm k hz i j
  obtain ⟨κ, _, _, hbil⟩ := exists_fieldConj_bilin (volume.restrict C)
  have hcomm : ∀ f g : Lp Vec3 2 (volume.restrict C), bilin f g = bilin g f := fun f g => by
    unfold bilin
    exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hlin : ∀ (f u v : Lp Vec3 2 (volume.restrict C)) (c : ℂ), bilin f (u - c • v) = bilin f u - c * bilin f v := fun f u v c => by
    rw [hbil, hbil, hbil, inner_sub_right, inner_smul_right]
  constructor
  · intro f g
    rw [hS, hS, hcomm (T f - _) g, hlin, hlin, hcomm g, hcomm g, h2 f g, h1.1 f g]
  · intro f
    obtain ⟨a, ha⟩ := hb.subset_closedBall (0 : Space3)
    have hμ : volume.restrict C (Metric.closedBall (0 : Space3) a)ᶜ = 0 := by
      rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
      have h3 : (Metric.closedBall (0 : Space3) a)ᶜ ∩ C = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hx hC => hx (ha hC)
      rw [h3, measure_empty]
    have h4 := im_inner_nonneg k hk (volume.restrict C) a hμ T hT f (hf f)
    have h5 : ((k : ℂ) ^ 2)⁻¹ = (((k ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [zero_mul, hS, inner_sub_right, inner_smul_right, Complex.sub_im, h5, Complex.im_ofReal_mul, h1.2 f, mul_zero, sub_zero]
    exact h4

end SelfOpSigns

end MaxwellCapacity
