/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Kernels.Transfer
public import MaxwellCapacity.Paper.Lemma51
public import MaxwellCapacity.SelfOperator.FarPotential
public import MaxwellCapacity.SelfOperator.NewtonKernel

/-! The static part of the self-operator: minus the second derivatives of the Newtonian potential is the projection onto the
gradient fields. -/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- Measurability does not require removing the singular point: division in
`ℂ` is defined at zero. -/
theorem green_measurable_for_convolution (k : ℝ) :
    Measurable (green k) := by
  unfold green outgoing
  fun_prop

/-- The Green kernel has the Newtonian norm, including at zero under the
convention for division by zero. -/
theorem green_norm_for_convolution (k : ℝ) (z : Space3) :
    ‖green k z‖ = (4 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
  have hexp :
      ‖cexp (I * (k : ℂ) * (‖z‖ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  calc
    ‖green k z‖ = (1 / ‖z‖) / (4 * Real.pi) := by
      simp [green, outgoing, norm_div, norm_mul, hexp,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    _ = (4 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
      simp only [div_eq_mul_inv, one_mul]
      exact mul_comm _ _

/-- The singularity `1 / ‖z‖` is locally integrable in three dimensions. -/
theorem green_locallyIntegrable_for_convolution (k : ℝ) :
    LocallyIntegrable (green k) (volume : Measure Space3) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by
    simp [Space3]
  refine locallyIntegrable_of_norm_le_rpow
    (μ := (volume : Measure Space3))
    (C := (4 * Real.pi)⁻¹) (α := (1 : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [hdim]
  · norm_num [hdim]
  · filter_upwards [] with z
    rw [green_norm_for_convolution]
    simp only [Real.rpow_neg_one]
    exact le_rfl
  · exact (green_measurable_for_convolution k).aestronglyMeasurable

/-- The source-variable integral defining the vector potential is integrable
at every observation point. -/
theorem vectorPotential_integrable
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) :
    Integrable (fun y => green k (x - y) • φ y) := by
  have hexists :
      ConvolutionExistsAt (green k) φ x
        (ContinuousLinearMap.lsmul ℝ ℂ :
          ℂ →L[ℝ] Vec3 →L[ℝ] Vec3)
        (volume : Measure Space3) :=
    hs.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℂ :
        ℂ →L[ℝ] Vec3 →L[ℝ] Vec3)
      (green_locallyIntegrable_for_convolution k) hφ.continuous x
  exact hexists.integrable_swap

/-- The regular scalar kernel also gives an integrable source-variable
integrand, by subtraction of the two Green integrands. -/
theorem regular_green_integrable_on_current
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) :
    Integrable (fun y =>
      (green k (x - y) - green 0 (x - y)) • φ y) := by
  have hsub :=
    (vectorPotential_integrable k φ hφ hs x).sub
      (vectorPotential_integrable 0 φ hφ hs x)
  exact hsub.congr (by
    filter_upwards [] with y
    exact (sub_smul (green k (x - y)) (green 0 (x - y)) (φ y)).symm)

/-- Splitting the outgoing potential into its static and regular parts is
justified by integrability of both Green integrands. -/
theorem vectorPotential_sub_eq_regular_integral
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) :
    vectorPotential k φ x - vectorPotential 0 φ x =
      ∫ y, (green k (x - y) - green 0 (x - y)) • φ y := by
  change
    (∫ y, green k (x - y) • φ y) -
        (∫ y, green 0 (x - y) • φ y) =
      ∫ y, (green k (x - y) - green 0 (x - y)) • φ y
  simp_rw [sub_smul]
  exact
    (integral_sub
      (vectorPotential_integrable k φ hφ hs x)
      (vectorPotential_integrable 0 φ hφ hs x)).symm

/-- Rewrite the source-variable integral in Mathlib's convolution convention. -/
theorem vectorPotential_eq_scalar_convolution
    (k : ℝ) (φ : Space3 → Vec3) :
    vectorPotential k φ =
      MeasureTheory.convolution (green k) φ
        (ContinuousLinearMap.lsmul ℝ ℂ :
          ℂ →L[ℝ] Vec3 →L[ℝ] Vec3)
        volume := by
  have h := convolution_flip
    (L := (ContinuousLinearMap.lsmul ℝ ℂ :
      ℂ →L[ℝ] Vec3 →L[ℝ] Vec3))
    (f := green k) (g := φ) (μ := (volume : Measure Space3))
  first
  | exact h
  | exact h.symm

/-- Smoothness follows by putting all derivatives on the compactly supported
current, once local integrability of the scalar kernel is available. -/
theorem vectorPotential_contDiff_of_locallyIntegrable
    (k : ℝ) (hgreen : LocallyIntegrable (green k) (volume : Measure Space3))
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorPotential k φ) := by
  rw [vectorPotential_eq_scalar_convolution]
  exact hs.contDiff_convolution_right _ hgreen hφ

/-- Both the outgoing and static vector potentials of a smooth compactly
supported current are smooth on all of space. -/
theorem vectorPotential_contDiff
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorPotential k φ) := by
  exact vectorPotential_contDiff_of_locallyIntegrable k
    (green_locallyIntegrable_for_convolution k) φ hφ hs

/-- The first derivative can be placed on the smooth compactly supported
current without differentiating the singular Green kernel. -/
theorem vectorPotential_hasFDerivAt
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x : Space3) :
    HasFDerivAt (vectorPotential k φ)
      ((MeasureTheory.convolution (green k) (fderiv ℝ φ)
        ((ContinuousLinearMap.lsmul ℝ ℂ :
          ℂ →L[ℝ] Vec3 →L[ℝ] Vec3).precompR Space3)
        volume) x) x := by
  rw [vectorPotential_eq_scalar_convolution]
  exact hs.hasFDerivAt_convolution_right _
    (green_locallyIntegrable_for_convolution k)
    (hφ.of_le (by simp)) x

/-- Evaluating the derivative convolution in a fixed direction gives the
potential of the corresponding directional derivative of the current. -/
theorem vectorPotential_fderiv_apply
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x v : Space3) :
    fderiv ℝ (vectorPotential k φ) x v =
      vectorPotential k (fun y => fderiv ℝ φ y v) x := by
  rw [(vectorPotential_hasFDerivAt k φ hφ hs x).fderiv]
  rw [vectorPotential_eq_scalar_convolution]
  exact convolution_precompR_apply
    (L := (ContinuousLinearMap.lsmul ℝ ℂ :
      ℂ →L[ℝ] Vec3 →L[ℝ] Vec3))
    (green_locallyIntegrable_for_convolution k)
    (hs.fderiv ℝ) (hφ.continuous_fderiv (by simp)) x v

/-- The derivative-on-current integral is integrable at every observation
point, since a fixed directional derivative still has compact support. -/
theorem vectorPotential_directional_current_integrable
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x v : Space3) :
    Integrable (fun y => green k (x - y) • fderiv ℝ φ y v) := by
  have hdcont : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hexists :
      ConvolutionExistsAt (green k) (fun y => fderiv ℝ φ y v) x
        (ContinuousLinearMap.lsmul ℝ ℂ :
          ℂ →L[ℝ] Vec3 →L[ℝ] Vec3)
        (volume : Measure Space3) :=
    (hs.fderiv_apply ℝ v).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℂ :
        ℂ →L[ℝ] Vec3 →L[ℝ] Vec3)
      (green_locallyIntegrable_for_convolution k) hdcont x
  exact hexists.integrable_swap

/-- The directional derivative formula in the original source-variable
integral convention. -/
theorem vectorPotential_fderiv_apply_integral
    (k : ℝ) (φ : Space3 → Vec3)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (x v : Space3) :
    fderiv ℝ (vectorPotential k φ) x v =
      ∫ y, green k (x - y) • fderiv ℝ φ y v := by
  exact vectorPotential_fderiv_apply k φ hφ hs x v

/-- A smooth compactly supported current has a global `L²` representative. -/
theorem smooth_current_global_Lp
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ∃ Φ : Lp Vec3 2 (volume : Measure Space3), Φ =ᵐ[volume] φ := by
  have hmem : MemLp φ 2 (volume : Measure Space3) :=
    hφ.continuous.memLp_of_hasCompactSupport hs
  exact ⟨hmem.toLp φ, hmem.coeFn_toLp⟩

/-- To prove orthogonality to the closed gradient space, it suffices to test
against gradients of smooth compactly supported scalar functions. The tests
may be expressed using any almost-everywhere representative of the field. -/
theorem gradientFields_orthogonal_of_test_integrals
    (w : Lp Vec3 2 (volume : Measure Space3)) (F : Space3 → Vec3)
    (hw : w =ᵐ[volume] F)
    (htest : ∀ χ : Space3 → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∫ x, ⟪cgrad χ x, F x⟫_ℂ) = 0) :
    w ∈ gradientFieldsᗮ := by
  let S : Set (Lp Vec3 2 (volume : Measure Space3)) :=
    {f | ∃ χ : Space3 → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        f =ᵐ[volume] fun x =>
          WithLp.toLp 2 fun i =>
            fderiv ℝ χ x (EuclideanSpace.single i 1)}
  let K : Submodule ℂ (Lp Vec3 2 (volume : Measure Space3)) :=
    { carrier := {u | ⟪u, w⟫_ℂ = 0}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        change ⟪u, w⟫_ℂ = 0 at hu
        change ⟪v, w⟫_ℂ = 0 at hv
        change ⟪u + v, w⟫_ℂ = 0
        rw [inner_add_left, hu, hv, add_zero]
      smul_mem' := by
        intro a u hu
        change ⟪u, w⟫_ℂ = 0 at hu
        change ⟪a • u, w⟫_ℂ = 0
        simp only [inner_smul_left, hu, mul_zero] }
  have hspan : Submodule.span ℂ S ≤ K := by
    apply Submodule.span_le.mpr
    intro u hu
    rcases hu with ⟨χ, hχ, hsχ, hu⟩
    have huχ : u =ᵐ[volume] cgrad χ := hu
    change ⟪u, w⟫_ℂ = 0
    rw [L2.inner_def]
    calc
      (∫ x, ⟪u x, w x⟫_ℂ) =
          ∫ x, ⟪cgrad χ x, F x⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [huχ, hw] with x hux hwx
        rw [hux, hwx]
      _ = 0 := htest χ hχ hsχ
  have hclosed :
      IsClosed (K : Set (Lp Vec3 2 (volume : Measure Space3))) := by
    change IsClosed
      {u : Lp Vec3 2 (volume : Measure Space3) | ⟪u, w⟫_ℂ = 0}
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  first
  | change ∀ u ∈ gradientFields, ⟪u, w⟫_ℂ = 0
  | rw [Submodule.mem_orthogonal]
  intro u hu
  change u ∈ closure
    (Submodule.span ℂ S : Set (Lp Vec3 2 (volume : Measure Space3))) at hu
  have hsubset :
      (Submodule.span ℂ S : Set (Lp Vec3 2 (volume : Measure Space3))) ⊆
        (K : Set (Lp Vec3 2 (volume : Measure Space3))) := hspan
  exact closure_minimal hsubset hclosed hu

open FarPotential

/-! ### The gradient of the Newtonian potential of a divergence -/

private theorem static_green_locallyIntegrable : LocallyIntegrable (green 0) (volume : Measure Space3) :=
  green_locallyIntegrable_for_convolution 0

private theorem norm_le_sum (w : Vec3) : ‖w‖ ≤ ∑ i, ‖w i‖ := by
  have h1 : ∑ i, EuclideanSpace.single i (w i) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖w‖ = ‖∑ i, EuclideanSpace.single i (w i)‖ := by rw [h1]
    _ ≤ ∑ i, ‖(EuclideanSpace.single i (w i) : Vec3)‖ := norm_sum_le _ _
    _ = ∑ i, ‖w i‖ := Finset.sum_congr rfl fun i _ => by simp

private theorem coord_contDiff {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun y => φ y j :=
  ((EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hφ

private theorem coord_support {φ : Space3 → Vec3} (hs : HasCompactSupport φ) (j : Fin 3) : HasCompactSupport fun y => φ y j :=
  hs.comp_left (g := fun w : Vec3 => w j) rfl

private theorem fderiv_coordinate {u : Space3 → Vec3} {x : Space3} (hu : DifferentiableAt ℝ u x) (v : Space3) (j : Fin 3) :
    fderiv ℝ u x v j = fderiv ℝ (fun x' => u x' j) x v := by
  have h1 : HasFDerivAt (fun x' => u x' j) (((EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).restrictScalars ℝ) ∘L fderiv ℝ u x) x :=
    ((EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  rw [h1.fderiv]
  rfl

/-- The directional derivative of a smooth function. -/
private theorem dir_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Space3 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : Space3) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => fderiv ℝ φ y v :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem divergence_contDiff {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (divergence φ) :=
  ContDiff.sum fun i _ => coord_contDiff (dir_contDiff hφ _) i

private theorem divergence_support {φ : Space3 → Vec3} (hs : HasCompactSupport φ) : HasCompactSupport (divergence φ) := by
  refine HasCompactSupport.intro hs.isCompact fun y hy => ?_
  unfold divergence
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]
  exact Finset.sum_eq_zero fun i _ => rfl

private theorem divergence_potential_sum {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (x : Space3) :
    divergence (vectorPotential 0 φ) x = ∑ i, pot (green 0) (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1) i) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vectorPotential_fderiv_apply_integral 0 φ hφ hs]
  have h2 := (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).integral_comp_comm
    (vectorPotential_directional_current_integrable 0 φ hφ hs x (EuclideanSpace.single i 1))
  refine h2.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  change green 0 (x - y) * fderiv ℝ φ y (EuclideanSpace.single i 1) i = fderiv ℝ φ y (EuclideanSpace.single i 1) i * green 0 (x - y)
  exact mul_comm _ _

/-- The divergence of the potential is the potential of the divergence. -/
private theorem divergence_potential {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    divergence (vectorPotential 0 φ) = pot (green 0) (divergence φ) := by
  funext x
  rw [divergence_potential_sum hφ hs]
  unfold pot
  rw [← integral_finsetSum _ fun i _ => pot_integrable static_green_locallyIntegrable (coord_contDiff (dir_contDiff hφ _) i).continuous
    (coord_support (hs.fderiv_apply ℝ _) i) x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact (Finset.sum_smul ..).symm

private theorem potential_decay {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ x, ‖divergence (vectorPotential 0 φ) x‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹) ∧
      ∀ x i, ‖fderiv ℝ (divergence (vectorPotential 0 φ)) x (EuclideanSpace.single i 1)‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹ := by
  have hG := static_green_locallyIntegrable
  choose a ha0 ha using fun i : Fin 3 => pot_derivative_decay hG (coord_contDiff hφ i) (coord_support hs i) (EuclideanSpace.single i 1)
  choose b hb0 hb using fun i : Fin 3 => pot_derivative_decay hG (divergence_contDiff hφ) (divergence_support hs) (EuclideanSpace.single i 1)
  have hsa : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  have hsb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb0 i
  refine ⟨∑ i, a i + ∑ i, b i, add_nonneg hsa hsb, fun x => ?_, fun x i => ?_⟩
  · have hW : 0 ≤ ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
    rw [divergence_potential_sum hφ hs]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ i, ‖pot (green 0) (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1) i) x‖ ≤ ∑ i, a i * ((1 + ‖x‖) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := ha i x
      simp only [← fderiv_coordinate ((hφ.differentiable (by simp)) _)] at h2
      exact h2
    refine h1.trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hW
  · have hW : 0 ≤ ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
    rw [divergence_potential hφ hs, pot_fderiv_density hG (divergence_contDiff hφ) (divergence_support hs)]
    refine (hb i x).trans (mul_le_mul_of_nonneg_right ?_ hW)
    have h1 := Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)
    linarith

private theorem cgrad_contDiff {q : Space3 → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Continuous (cgrad q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (dir_contDiff hq (EuclideanSpace.single i 1)).continuous)

private theorem space_finrank : Module.finrank ℝ Space3 = 3 := by simp [Space3]

/-- Functions with the decay `1/(1+|x|)²` are square integrable in dimension three. -/
private theorem memLp_of_decay {E : Type*} [NormedAddCommGroup E] {F : Space3 → E} (hF : AEStronglyMeasurable F volume) {c : ℝ}
    (hc : ∀ x, ‖F x‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹) : MemLp F 2 (volume : Measure Space3) := by
  rw [memLp_two_iff_integrable_sq_norm hF]
  have h1 := (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 4) (by rw [space_finrank]; norm_num)).const_mul (c ^ 2)
  refine h1.mono' (hF.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2).trans (le_of_eq ?_)
  have h2 : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖x‖) 4
  rw [Real.rpow_neg (by positivity), h2, mul_pow, inv_pow, ← pow_mul]

/-- Cutoff functions that are one on larger and larger balls. -/
private theorem exists_cutoff : ∃ (ζ : ℕ → Space3 → ℂ) (C : ℝ), 0 ≤ C ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ζ n)) ∧
    (∀ n, HasCompactSupport (ζ n)) ∧ (∀ n x, ‖ζ n x‖ ≤ 1) ∧
    (∀ n x (i : Fin 3), ‖fderiv ℝ (ζ n) x (EuclideanSpace.single i 1)‖ ≤ C) ∧
    ∀ x, ∀ᶠ n in Filter.atTop, ζ n =ᶠ[nhds x] fun _ => 1 := by
  obtain ⟨η, hη1⟩ : ∃ η : ContDiffBump (0 : Space3), η.rIn = 1 := ⟨⟨1, 2, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℂ, g = fun x => ((η x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg]
    exact Complex.ofRealCLM.contDiff.comp η.contDiff
  have hgc : HasCompactSupport g := by
    rw [hg]
    exact η.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    rw [hg]
    change ‖((η x : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg η.nonneg]
    exact η.le_one
  have hgone : ∀ x ∈ Metric.ball (0 : Space3) 1, g x = 1 := by
    intro x hx
    rw [hg]
    change ((η x : ℝ) : ℂ) = 1
    rw [η.one_of_mem_closedBall (by rw [hη1]; exact Metric.ball_subset_closedBall hx), Complex.ofReal_one]
  obtain ⟨C, hC⟩ := (hgs.continuous_fderiv (by simp)).bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have ha : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  refine ⟨fun n x => g (((n : ℝ) + 1)⁻¹ • x), C, hC0, fun n => hgs.comp (contDiff_const_smul _), fun n => hgc.comp_smul (ha n).ne',
    fun n x => hg1 _, fun n x i => ?_, fun x => ?_⟩
  · have h1 : fderiv ℝ (fun x => g (((n : ℝ) + 1)⁻¹ • x)) x = ((n : ℝ) + 1)⁻¹ • fderiv ℝ g (((n : ℝ) + 1)⁻¹ • x) := fderiv_comp_smul _
    rw [h1, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (ha n).le]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h3 : ‖fderiv ℝ g (((n : ℝ) + 1)⁻¹ • x) (EuclideanSpace.single i 1)‖ ≤ C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h4 : ‖(EuclideanSpace.single i (1 : ℝ) : Space3)‖ = 1 := by simp
      rw [h4, mul_one]
      exact hC _
    calc ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ g (((n : ℝ) + 1)⁻¹ • x) (EuclideanSpace.single i 1)‖ ≤ 1 * C :=
          mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hxn : ‖x‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hxn : x ∈ Metric.ball (0 : Space3) ((n : ℝ) + 1))] with y hy
    refine hgone _ ?_
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (ha n).le, inv_mul_lt_one₀ (by positivity)]
    exact hy

/-- The gradient of a smooth function that decays with its gradient like `1/|x|²` is a limit of gradients of test functions. -/
private theorem gradient_mem {q : Space3 → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ x, ‖q x‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹)
    (h1 : ∀ x (i : Fin 3), ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ≤ c * ((1 + ‖x‖) ^ 2)⁻¹)
    (v : Lp Vec3 2 (volume : Measure Space3)) (hv : v =ᵐ[volume] cgrad q) : v ∈ gradientFields := by
  haveI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  suffices h : v ∈ gradientFieldsᗮᗮ by
    rwa [Submodule.orthogonal_orthogonal] at h
  rw [Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨ζ, C, hC, hζ, hζs, hζ1, hζd, hζe⟩ := exists_cutoff
  have hqn : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun x => ζ n x * q x := fun n => (hζ n).mul hq
  have hqs : ∀ n, HasCompactSupport fun x => ζ n x * q x := fun n => (hζs n).mul_right
  have hzero : ∀ n, ∫ x, ⟪w x, cgrad (fun x => ζ n x * q x) x⟫_ℂ = 0 := by
    intro n
    have hsupp : HasCompactSupport (cgrad (fun x => ζ n x * q x)) := by
      refine HasCompactSupport.intro (hqs n).isCompact fun y hy => ?_
      unfold cgrad
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]
      rfl
    have hmem : MemLp (cgrad (fun x => ζ n x * q x)) 2 (volume : Measure Space3) :=
      (cgrad_contDiff (hqn n)).memLp_of_hasCompactSupport hsupp
    have hK : hmem.toLp _ ∈ gradientFields :=
      subset_closure (Submodule.subset_span ⟨_, hqn n, hqs n, hmem.coeFn_toLp⟩)
    have h2 : ⟪w, hmem.toLp _⟫_ℂ = 0 := by
      rw [← inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal _ _).1 hw _ hK
    rw [L2.inner_def] at h2
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  have hWm : MemLp (fun x : Space3 => ((1 + ‖x‖) ^ 2)⁻¹) 2 (volume : Measure Space3) := by
    have hcont : Continuous fun x : Space3 => ((1 + ‖x‖) ^ 2)⁻¹ :=
      ((continuous_const.add continuous_norm).pow 2).inv₀ fun x => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖x‖) 2).ne'
    refine memLp_of_decay (c := 1) hcont.aestronglyMeasurable fun x => ?_
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
  have hbound : Integrable fun x => ‖w x‖ * ((1 + ‖x‖) ^ 2)⁻¹ := (Lp.memLp w).norm.integrable_mul hWm
  have hlim : Filter.Tendsto (fun n => ∫ x, ⟪w x, cgrad (fun x => ζ n x * q x) x⟫_ℂ) Filter.atTop (nhds (∫ x, ⟪w x, cgrad q x⟫_ℂ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 3 * (c + C * c) * (‖w x‖ * ((1 + ‖x‖) ^ 2)⁻¹)) (fun n => ?_)
      (hbound.const_mul _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (Lp.aestronglyMeasurable w).inner (cgrad_contDiff (hqn n)).aestronglyMeasurable
    · have hW : 0 ≤ ((1 + ‖x‖) ^ 2)⁻¹ := by positivity
      have h2 : ‖cgrad (fun x => ζ n x * q x) x‖ ≤ 3 * (c + C * c) * ((1 + ‖x‖) ^ 2)⁻¹ := by
        refine (norm_le_sum _).trans ?_
        have h3 : ∀ i ∈ Finset.univ, ‖cgrad (fun x => ζ n x * q x) x i‖ ≤ (c + C * c) * ((1 + ‖x‖) ^ 2)⁻¹ := by
          intro i _
          have h4 : cgrad (fun x => ζ n x * q x) x i =
              ζ n x * fderiv ℝ q x (EuclideanSpace.single i 1) + q x * fderiv ℝ (ζ n) x (EuclideanSpace.single i 1) := by
            change fderiv ℝ (fun x => ζ n x * q x) x (EuclideanSpace.single i 1) = _
            rw [fderiv_fun_mul ((hζ n).differentiable (by simp) x) (hq.differentiable (by simp) x)]
            rfl
          rw [h4]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have h5 : ‖ζ n x‖ * ‖fderiv ℝ q x (EuclideanSpace.single i 1)‖ ≤ 1 * (c * ((1 + ‖x‖) ^ 2)⁻¹) :=
            mul_le_mul (hζ1 n x) (h1 x i) (norm_nonneg _) zero_le_one
          have h6 : ‖q x‖ * ‖fderiv ℝ (ζ n) x (EuclideanSpace.single i 1)‖ ≤ (c * ((1 + ‖x‖) ^ 2)⁻¹) * C :=
            mul_le_mul (h0 x) (hζd n x i) (norm_nonneg _) (by positivity)
          linarith
        refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖w x‖ * ‖cgrad (fun x => ζ n x * q x) x‖ ≤ ‖w x‖ * (3 * (c + C * c) * ((1 + ‖x‖) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = 3 * (c + C * c) * (‖w x‖ * ((1 + ‖x‖) ^ 2)⁻¹) := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hζe x] with n hn
      have h2 : (fun x => ζ n x * q x) =ᶠ[nhds x] q := by
        filter_upwards [hn] with y hy
        rw [hy, one_mul]
      have h3 : cgrad (fun x => ζ n x * q x) x = cgrad q x := by
        unfold cgrad
        rw [h2.fderiv_eq]
      rw [h3]
  simp only [hzero] at hlim
  have h2 : ∫ x, ⟪w x, cgrad q x⟫_ℂ = 0 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  rw [L2.inner_def, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [hv] with x hx
  rw [hx]

private theorem static_green_even (z : Space3) : green 0 (-z) = green 0 z := by
  unfold green outgoing
  rw [norm_neg]

/-- Fubini for the potential of one test function against another. -/
private theorem potential_fubini {f g : Space3 → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g)
    (hgs : HasCompactSupport g) : ∫ x, g x * pot (green 0) f x = ∫ y, f y * ∫ x, green 0 (y - x) * g x := by
  have hG := static_green_locallyIntegrable
  obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : Space3)
  obtain ⟨S, hS⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : Space3)
  have hGB : Integrable ((Metric.closedBall (0 : Space3) (R + S)).indicator (green 0)) :=
    (hG.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hfi : Integrable f (volume : Measure Space3) := hf.integrable_of_hasCompactSupport hfs
  have h1 := hfi.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hGB
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  have h2 := h1.bdd_mul (f := fun p : Space3 × Space3 => g p.1) (c := C) (hg.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p => hC p.1)
  have h3 : Integrable (Function.uncurry fun x y => g x * (f y * green 0 (x - y))) ((volume : Measure Space3).prod volume) := by
    refine h2.congr (ae_of_all _ fun p => ?_)
    change g p.1 * (f p.2 * (Metric.closedBall (0 : Space3) (R + S)).indicator (green 0) (p.1 - p.2)) =
      g p.1 * (f p.2 * green 0 (p.1 - p.2))
    by_cases hx : p.1 ∈ tsupport g
    · by_cases hy : p.2 ∈ tsupport f
      · have h4 : ‖p.1‖ ≤ R := by simpa using hR hx
        have h5 : ‖p.2‖ ≤ S := by simpa using hS hy
        have h6 : p.1 - p.2 ∈ Metric.closedBall (0 : Space3) (R + S) := by
          rw [mem_closedBall_zero_iff]
          linarith [norm_sub_le p.1 p.2]
        rw [Set.indicator_of_mem h6]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have h4 := integral_integral_swap h3
  have h5 : ∀ x, g x * pot (green 0) f x = ∫ y, g x * (f y * green 0 (x - y)) := fun x => (integral_const_mul _ _).symm
  have h6 : ∀ y, f y * ∫ x, green 0 (y - x) * g x = ∫ x, g x * (f y * green 0 (x - y)) := by
    intro y
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h7 : green 0 (y - x) = green 0 (x - y) := by
      rw [← static_green_even (x - y), neg_sub]
    change f y * (green 0 (y - x) * g x) = g x * (f y * green 0 (x - y))
    rw [h7]
    ring
  simp only [h5, h6]
  exact h4

/-- Parts, with one factor of compact support. -/
private theorem parts {f g : Space3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfs : HasCompactSupport f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : Space3) :
    ∫ x, fderiv ℝ f x v * g x = -∫ x, f x * fderiv ℝ g x v := by
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (f := f) (g := g) (v := v)
    (((dir_contDiff hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport (hfs.fderiv_apply ℝ v).mul_right)
    ((hf.continuous.mul (dir_contDiff hg v).continuous).integrable_of_hasCompactSupport hfs.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfs.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  rw [h1, neg_neg]

/-- The current plus the gradient of the divergence of its potential is orthogonal to gradients. -/
private theorem weak_identity {φ : Space3 → Vec3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) {χ : Space3 → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχs : HasCompactSupport χ) :
    ∫ x, ⟪cgrad χ x, φ x + cgrad (divergence (vectorPotential 0 φ)) x⟫_ℂ = 0 := by
  rw [divergence_potential hφ hs]
  have hG := static_green_locallyIntegrable
  have hf := divergence_contDiff hφ
  have hfs := divergence_support hs
  obtain ⟨q, hqdef⟩ : ∃ q, q = pot (green 0) (divergence φ) := ⟨_, rfl⟩
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [hqdef]
    exact pot_contDiff hG hf hfs
  rw [← hqdef]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Space3 → ℂ, ψ = fun x => (starRingEnd ℂ) (χ x) := ⟨_, rfl⟩
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [hψdef]
    exact Complex.conjCLE.contDiff.comp hχ
  have hψs : HasCompactSupport ψ := by
    rw [hψdef]
    exact hχs.comp_left (g := starRingEnd ℂ) (map_zero _)
  have hd : ∀ x v, fderiv ℝ ψ x v = (starRingEnd ℂ) (fderiv ℝ χ x v) := by
    intro x v
    have h1 : HasFDerivAt ψ (Complex.conjCLE.toContinuousLinearMap ∘L fderiv ℝ χ x) x := by
      rw [hψdef]
      exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hint1 : ∀ i : Fin 3, Integrable fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x i := fun i =>
    ((dir_contDiff hψ _).continuous.mul (coord_contDiff hφ i).continuous).integrable_of_hasCompactSupport (hψs.fderiv_apply ℝ _).mul_right
  have hint2 : ∀ i : Fin 3, Integrable fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) * fderiv ℝ q x (EuclideanSpace.single i 1) :=
    fun i => ((dir_contDiff hψ _).continuous.mul (dir_contDiff hq _).continuous).integrable_of_hasCompactSupport
      (hψs.fderiv_apply ℝ _).mul_right
  have hsplit : ∀ x, ⟪cgrad χ x, φ x + cgrad q x⟫_ℂ = ∑ i, (fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x i +
      fderiv ℝ ψ x (EuclideanSpace.single i 1) * fderiv ℝ q x (EuclideanSpace.single i 1)) := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd, ← mul_add, mul_comm]
    rfl
  simp only [hsplit]
  have hint3 : ∀ i : Fin 3, Integrable fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x i +
      fderiv ℝ ψ x (EuclideanSpace.single i 1) * fderiv ℝ q x (EuclideanSpace.single i 1) := fun i => (hint1 i).add (hint2 i)
  rw [integral_finsetSum _ fun i _ => hint3 i]
  have h1 : ∀ i : Fin 3, ∫ x, (fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x i +
      fderiv ℝ ψ x (EuclideanSpace.single i 1) * fderiv ℝ q x (EuclideanSpace.single i 1)) =
      -(∫ x, ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) i) +
        -∫ x, fderiv ℝ (fun x' => fderiv ℝ ψ x' (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * q x := by
    intro i
    rw [integral_add (hint1 i) (hint2 i), parts hψ hψs (coord_contDiff hφ i),
      parts (dir_contDiff hψ (EuclideanSpace.single i 1)) (hψs.fderiv_apply ℝ _) hq, neg_neg]
    simp only [fderiv_coordinate (hφ.differentiable (by simp) _)]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  have h2 : ∑ i : Fin 3, ∫ x, ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) i = ∫ x, divergence φ x * ψ x := by
    have hint4 : ∀ i : Fin 3, Integrable fun x => ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) i := fun i => (hψ.continuous.mul
      (coord_contDiff (dir_contDiff hφ (EuclideanSpace.single i 1)) i).continuous).integrable_of_hasCompactSupport hψs.mul_right
    rw [← integral_finsetSum _ fun i _ => hint4 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ∑ i, ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) i = (∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) i) * ψ x
    rw [← Finset.mul_sum, mul_comm]
  obtain ⟨L, hLdef⟩ : ∃ L : Space3 → ℂ, L = fun x => ∑ i, fderiv ℝ (fun x' => fderiv ℝ ψ x' (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1) := ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hLdef]
    exact continuous_finsetSum _ fun i _ => (dir_contDiff (dir_contDiff hψ _) _).continuous
  have hLs : HasCompactSupport L := by
    refine HasCompactSupport.intro hψs.isCompact fun y hy => ?_
    rw [hLdef]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 : y ∉ tsupport fun x' => fderiv ℝ ψ x' (EuclideanSpace.single i 1) := fun h4 =>
      hy (closure_minimal (fun z hz => by
        by_contra h5
        refine hz ?_
        change fderiv ℝ ψ z (EuclideanSpace.single i 1) = 0
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h5]
        rfl) (isClosed_tsupport ψ) h4)
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h3]
    rfl
  have h3 : ∑ i : Fin 3, ∫ x, fderiv ℝ (fun x' => fderiv ℝ ψ x' (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * q x =
      ∫ x, L x * q x := by
    have hint5 : ∀ i : Fin 3, Integrable fun x =>
        fderiv ℝ (fun x' => fderiv ℝ ψ x' (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * q x := fun i =>
      ((dir_contDiff (dir_contDiff hψ _) _).continuous.mul hq.continuous).integrable_of_hasCompactSupport
        ((hψs.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_right
    rw [← integral_finsetSum _ fun i _ => hint5 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hLdef]
    exact (Finset.sum_mul ..).symm
  have h4 : ∫ x, L x * q x = -∫ x, divergence φ x * ψ x := by
    rw [hqdef, potential_fubini hf.continuous hfs hLc hLs, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change divergence φ y * ∫ x, green 0 (y - x) * L x = -(divergence φ y * ψ y)
    have h5 : ∫ x, green 0 (y - x) * L x = -ψ y := by
      rw [hLdef]
      exact newton_representation ψ hψ hψs y
    rw [h5, mul_neg]
  rw [h2, h3, h4]
  ring

/-- The static analytic input only needs the Newtonian gradient field and
the integration-by-parts identity against compactly supported scalar tests.
Passing from these tests to the closed gradient space is handled separately. -/
theorem newtonian_gradient_weak_candidate
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ∃ v : Lp Vec3 2 (volume : Measure Space3),
      (v =ᵐ[volume] fun x =>
        -cgrad (divergence (vectorPotential 0 φ)) x) ∧
      v ∈ gradientFields ∧
      ∀ χ : Space3 → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        (∫ x, ⟪cgrad χ x,
          φ x + cgrad (divergence (vectorPotential 0 φ)) x⟫_ℂ) = 0 := by
  obtain ⟨c, hc, h0, h1⟩ := potential_decay hφ hs
  have hq : ContDiff ℝ (⊤ : ℕ∞) (divergence (vectorPotential 0 φ)) := divergence_contDiff (vectorPotential_contDiff 0 φ hφ hs)
  have hdec : ∀ x, ‖cgrad (divergence (vectorPotential 0 φ)) x‖ ≤ (3 * c) * ((1 + ‖x‖) ^ 2)⁻¹ := by
    intro x
    refine (norm_le_sum _).trans ((Finset.sum_le_sum fun i _ => h1 x i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hmem : MemLp (cgrad (divergence (vectorPotential 0 φ))) 2 (volume : Measure Space3) :=
    memLp_of_decay (cgrad_contDiff hq).aestronglyMeasurable hdec
  refine ⟨-hmem.toLp _, ?_, neg_mem (gradient_mem hq hc h0 h1 _ hmem.coeFn_toLp), fun χ hχ hχs => weak_identity hφ hs hχ hχs⟩
  filter_upwards [Lp.coeFn_neg (hmem.toLp _), hmem.coeFn_toLp] with x h2 h3
  rw [h2, Pi.neg_apply, h3]

/-- The remaining static analytic problem, with the global current already
represented in `L²`. -/
theorem newtonian_gradient_candidate
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ)
    (Φ : Lp Vec3 2 (volume : Measure Space3))
    (hΦ : Φ =ᵐ[volume] φ) :
    ∃ v : Lp Vec3 2 (volume : Measure Space3),
      (v =ᵐ[volume] fun x =>
        -cgrad (divergence (vectorPotential 0 φ)) x) ∧
      v ∈ gradientFields ∧
      Φ - v ∈ gradientFieldsᗮ := by
  obtain ⟨v, hvf, hv, htest⟩ :=
    newtonian_gradient_weak_candidate φ hφ hs
  refine ⟨v, hvf, hv, ?_⟩
  refine gradientFields_orthogonal_of_test_integrals (Φ - v)
    (fun x => φ x + cgrad (divergence (vectorPotential 0 φ)) x) ?_ htest
  filter_upwards [Lp.coeFn_sub Φ v, hΦ, hvf] with x hsub hcur hpot
  calc
    (Φ - v) x = Φ x - v x := hsub
    _ = φ x + cgrad (divergence (vectorPotential 0 φ)) x := by
      rw [hcur, hpot, sub_neg_eq_add]

/-- Global analytic core of the static identity. The negative Newtonian
gradient-divergence is a square-integrable gradient field, and subtracting it
from the current leaves a field orthogonal to all gradient fields.

This statement is independent of the body and of restriction operators. -/
theorem newtonian_gradient_decomposition
    (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    ∃ Φ v : Lp Vec3 2 (volume : Measure Space3),
      (Φ =ᵐ[volume] φ) ∧
      (v =ᵐ[volume] fun x =>
        -cgrad (divergence (vectorPotential 0 φ)) x) ∧
      v ∈ gradientFields ∧
      Φ - v ∈ gradientFieldsᗮ := by
  obtain ⟨Φ, hΦ⟩ := smooth_current_global_Lp φ hφ hs
  obtain ⟨v, hvf, hv, horth⟩ :=
    newtonian_gradient_candidate φ hφ hs Φ hΦ
  exact ⟨Φ, v, hΦ, hvf, hv, horth⟩

/-- The orthogonal projection onto the gradient fields. -/
noncomputable def gradProj : Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume : Measure Space3) :=
  haveI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  gradientFields.starProjection

theorem selfOp_eq (k : ℝ) (C : Set Space3) : selfOp k C = matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) -
    ((k : ℂ) ^ 2)⁻¹ • (restrictField C ∘L gradProj ∘L ContinuousLinearMap.adjoint (restrictField C)) := rfl

/-- The projection of a smooth current with compact support. -/
theorem gradProj_smooth (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (Φ : Lp Vec3 2 (volume : Measure Space3)) (hΦ : Φ =ᵐ[volume] φ) :
    gradProj Φ =ᵐ[volume] fun x => -cgrad (divergence (vectorPotential 0 φ)) x := by
  obtain ⟨v, hvf, hv, horth⟩ := newtonian_gradient_candidate φ hφ hs Φ hΦ
  letI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    infer_instance
  have heq : gradProj Φ = v := gradientFields.eq_starProjection_of_mem_orthogonal hv horth
  rw [heq]
  exact hvf

end MaxwellCapacity
