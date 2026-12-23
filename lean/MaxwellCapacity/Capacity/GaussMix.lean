/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapGauss
public import MaxwellCapacity.Capacity.InfoCore
public import MaxwellCapacity.Defs
public import MaxwellCapacity.External.KLTools

/-! Divergence of a shifted Gaussian noise law from a mixture of Gaussian laws that are diagonal in a common orthonormal basis. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal InnerProductSpace

namespace MaxwellCapacity.GaussMix

private theorem klDiv_prod_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  have hchain := klDiv_compProd_eq_add μ₁ ν₁ (Kernel.const X μ₂) (Kernel.const X ν₂)
  simp only [Measure.compProd_const] at hchain
  rw [hchain, OAI.PosteriorReplicas.klDiv_prod_right]

private theorem klDiv_pi_aux (r : ℕ) : ∀ (μ ν : Fin r → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (μ i))
    (_ : ∀ i, IsProbabilityMeasure (ν i)), klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  induction r with
  | zero =>
    intro μ ν _ _
    have h1 : Measure.pi μ = Measure.pi ν := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [h1, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    intro μ ν _ _
    have h1 := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have h2 := (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← OAI.PosteriorReplicas.klDiv_map_equiv (Measure.pi μ) (Measure.pi ν) (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0), h1, h2,
      klDiv_prod_prod, ih _ _ (fun i => inferInstance) (fun i => inferInstance), Fin.sum_univ_succ]
    rfl

/-- The divergence of two finite product measures is the sum of the divergences. -/
theorem klDiv_pi {r : ℕ} (μ ν : Fin r → Measure ℝ) [hμ : ∀ i, IsProbabilityMeasure (μ i)] [hν : ∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := klDiv_pi_aux r μ ν hμ hν

/-- The uniform law on `Fin n`. -/
private noncomputable def uni (n : ℕ) : Measure (Fin n) := ∑ j : Fin n, ((n : ℝ≥0∞)⁻¹) • Measure.dirac j

private theorem uni_singleton {n : ℕ} (i : Fin n) : uni n {i} = (n : ℝ≥0∞)⁻¹ := by
  rw [uni, Measure.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem uni_prob {n : ℕ} (i : Fin n) : IsProbabilityMeasure (uni n) := by
  constructor
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := fun h0 => by subst h0; exact i.elim0
    exact_mod_cast this
  rw [uni, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n)

private theorem klDiv_dirac_uni {n : ℕ} (i : Fin n) : klDiv (Measure.dirac i) (uni n) = ENNReal.ofReal (Real.log n) := by
  haveI := uni_prob i
  have hn : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := fun h0 => by subst h0; exact i.elim0
    exact_mod_cast this
  have hac : Measure.dirac i ≪ uni n := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.dirac_apply' _ hs]
    refine Set.indicator_of_notMem (fun hi => ?_) _
    have h1 : uni n {i} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hi) h0
    rw [uni_singleton] at h1
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n) h1
  have hd : (Measure.dirac i).rnDeriv (uni n) i = n := by
    have h1 := Measure.setLIntegral_rnDeriv hac {i}
    rw [lintegral_singleton, uni_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton i)] at h1
    calc (Measure.dirac i).rnDeriv (uni n) i = (Measure.dirac i).rnDeriv (uni n) i * ((n : ℝ≥0∞)⁻¹ * n) := by
          rw [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top n), mul_one]
      _ = n := by rw [← mul_assoc, h1, one_mul]
  have hint : Integrable (llr (Measure.dirac i) (uni n)) (Measure.dirac i) := integrable_dirac (by simp)
  rw [klDiv_of_ac_of_integrable hac hint, integral_dirac]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [llr, hd, ENNReal.toReal_natCast]

/-- The divergence from a uniform mixture is at most the divergence from one component plus the logarithm of their number. -/
theorem klDiv_mixture {n : ℕ} {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] (κ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (κ i)] (N : Measure Y) [IsProbabilityMeasure N] (i : Fin n) :
    klDiv N (∑ j, ((n : ℝ≥0∞)⁻¹) • κ j) ≤ ENNReal.ofReal (Real.log n) + klDiv N (κ i) := by
  haveI := uni_prob i
  obtain ⟨K, hK⟩ : ∃ K : Kernel (Fin n) Y, ∀ j, K j = κ j := ⟨Kernel.ofFunOfCountable κ, fun j => rfl⟩
  haveI : IsMarkovKernel K := ⟨fun j => by rw [hK]; infer_instance⟩
  have h1 : (Measure.dirac i ⊗ₘ Kernel.const (Fin n) N).map Prod.snd = N := by
    rw [Measure.compProd_const]
    exact Measure.snd_prod
  have h2 : (uni n ⊗ₘ K).map Prod.snd = ∑ j, ((n : ℝ≥0∞)⁻¹) • κ j := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs), uni, lintegral_finsetSum_measure,
      Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply, hK]
    rfl
  have h3 : klDiv (Measure.dirac i ⊗ₘ Kernel.const (Fin n) N) (uni n ⊗ₘ K) = ENNReal.ofReal (Real.log n) + klDiv N (κ i) := by
    rw [klDiv_compProd_eq_add, klDiv_dirac_uni, OAI.PosteriorReplicas.klDiv_compProd_kernel, lintegral_dirac, hK, Kernel.const_apply]
  rw [← h3]
  conv_lhs => rw [← h1, ← h2]
  exact klDiv_map_le _ _ measurable_snd

theorem mixture_prob {n : ℕ} {Y : Type*} [MeasurableSpace Y] (κ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (κ i)] (hn : n ≠ 0) :
    IsProbabilityMeasure (∑ j, ((n : ℝ≥0∞)⁻¹) • κ j) := by
  constructor
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

variable {r : ℕ}

/-- Coordinates in an orthonormal basis, as a map of `Fin r → ℝ`. -/
noncomputable def coords (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin r → ℝ)).trans e.repr.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm

theorem coords_apply (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (x : Fin r → ℝ) (j : Fin r) :
    coords e x j = ⟪e j, WithLp.toLp 2 x⟫_ℝ := e.repr_apply_apply (WithLp.toLp 2 x) j

theorem coords_add (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (x y : Fin r → ℝ) :
    coords e (x + y) = coords e x + coords e y := by
  funext j
  rw [Pi.add_apply, coords_apply, coords_apply, coords_apply, WithLp.toLp_add, inner_add_right]

theorem coords_smul (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (c : ℝ) (x : Fin r → ℝ) :
    coords e (c • x) = c • coords e x := by
  funext j
  rw [Pi.smul_apply, coords_apply, coords_apply, WithLp.toLp_smul, real_inner_smul_right, smul_eq_mul]

private theorem std_coords (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) :
    (Measure.pi fun _ : Fin r => gaussianReal 0 1).map (coords e) = Measure.pi fun _ : Fin r => gaussianReal 0 1 := by
  obtain ⟨P, hP⟩ : ∃ P, P = Measure.pi fun _ : Fin r => gaussianReal 0 1 := ⟨_, rfl⟩
  have h1 : P.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin r)) := by
    rw [hP]
    exact map_pi_eq_stdGaussian
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin r))).map e.repr = stdGaussian (EuclideanSpace ℝ (Fin r)) := stdGaussian_map e.repr
  have h3 : (stdGaussian (EuclideanSpace ℝ (Fin r))).map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm = P := by
    rw [← h1]
    exact (MeasurableEquiv.toLp 2 (Fin r → ℝ)).map_symm_map
  have h4 : Measurable (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r)) := (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable
  rw [← hP]
  calc P.map (coords e) = ((P.map (WithLp.toLp 2)).map e.repr).map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm := by
        rw [Measure.map_map e.repr.continuous.measurable h4,
          Measure.map_map (MeasurableEquiv.measurable _) (e.repr.continuous.measurable.comp h4)]
        rfl
    _ = P := by rw [h1, h2, h3]

private theorem noise_scale (σ : ℝ) :
    realNoise r σ = (Measure.pi fun _ : Fin r => gaussianReal 0 1).map fun x => σ • x := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 1) (f := fun _ => fun x : ℝ => σ * x) (fun _ => by fun_prop)
  have h2 : (gaussianReal 0 1).map (fun x : ℝ => σ * x) = gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg σ)).symm
  rw [h2] at h1
  exact h1.symm

theorem noise_coords (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (σ : ℝ) :
    (realNoise r σ).map (coords e) = realNoise r σ := by
  rw [noise_scale, Measure.map_map (coords e).measurable (measurable_const_smul σ)]
  have h1 : (coords e ∘ fun x : Fin r → ℝ => σ • x) = (fun x : Fin r → ℝ => σ • x) ∘ coords e := funext fun x => coords_smul e σ x
  rw [h1, ← Measure.map_map (measurable_const_smul σ) (coords e).measurable, std_coords]

/-- The shifted noise in the coordinates of an orthonormal basis. -/
theorem shifted_coords (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (σ : ℝ) (m : Fin r → ℝ) :
    ((realNoise r σ).map fun z => m + z).map (coords e) = Measure.pi fun j => gaussianReal (coords e m j) (Real.toNNReal (σ ^ 2)) := by
  rw [Measure.map_map (coords e).measurable (measurable_const_add m)]
  have h1 : (coords e ∘ fun z : Fin r → ℝ => m + z) = (fun z : Fin r → ℝ => coords e m + z) ∘ coords e := funext fun z => coords_add e m z
  rw [h1, ← Measure.map_map (measurable_const_add _) (coords e).measurable, noise_coords]
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
    (f := fun j => fun x : ℝ => coords e m j + x) (fun _ => by fun_prop)
  simp only [gaussianReal_map_const_add, zero_add] at h2
  exact h2

/-- One Gaussian law that is diagonal in the basis `e`. -/
noncomputable def diagLaw (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (a : Fin r → ℝ) (v : Fin r → ℝ) : Measure (Fin r → ℝ) :=
  (Measure.pi fun j => gaussianReal (a j) (Real.toNNReal (v j))).map (coords e).symm

instance (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (a v : Fin r → ℝ) : IsProbabilityMeasure (diagLaw e a v) :=
  isProbabilityMeasure_map' (coords e).symm.measurable

theorem scalar_nonneg {σ v d : ℝ} (hσ : 0 < σ) (hv : 0 < v) : 0 ≤ (Real.log (v / σ ^ 2) + (σ ^ 2 + d ^ 2) / v - 1) / 2 := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hv hσ2)
  have h2 : (v / σ ^ 2)⁻¹ = σ ^ 2 / v := inv_div _ _
  have h3 : (σ ^ 2 + d ^ 2) / v = σ ^ 2 / v + d ^ 2 / v := add_div _ _ _
  have h4 : 0 ≤ d ^ 2 / v := by positivity
  rw [h2] at h1
  rw [h3]
  linarith

/-- The divergence of shifted noise from a diagonal Gaussian law. -/
theorem klDiv_diagLaw (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) {σ : ℝ} (hσ : 0 < σ) (m a v : Fin r → ℝ) (hv : ∀ j, 0 < v j) :
    klDiv ((realNoise r σ).map fun z => m + z) (diagLaw e a v) =
      ENNReal.ofReal (∑ j, (Real.log (v j / σ ^ 2) + (σ ^ 2 + (coords e m j - a j) ^ 2) / v j - 1) / 2) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  haveI : IsProbabilityMeasure (realNoise r σ) := by
    unfold realNoise
    infer_instance
  haveI : IsProbabilityMeasure ((realNoise r σ).map fun z => m + z) :=
    isProbabilityMeasure_map' (measurable_const_add m)
  have h1 : (diagLaw e a v).map (coords e) = Measure.pi fun j => gaussianReal (a j) (Real.toNNReal (v j)) := by
    rw [diagLaw]
    exact (coords e).map_map_symm
  rw [← OAI.PosteriorReplicas.klDiv_map_equiv _ _ (coords e), shifted_coords, h1, klDiv_pi,
    ENNReal.ofReal_sum_of_nonneg fun j _ => scalar_nonneg hσ (hv j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [klDiv_gaussianReal _ _ (Real.toNNReal_pos.2 hσ2).ne' (Real.toNNReal_pos.2 (hv j)).ne', Real.coe_toNNReal _ hσ2.le,
    Real.coe_toNNReal _ (hv j).le]
  congr 1
  ring

end MaxwellCapacity.GaussMix
