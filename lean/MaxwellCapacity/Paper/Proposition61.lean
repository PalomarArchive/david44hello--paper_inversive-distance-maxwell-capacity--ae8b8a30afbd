/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapGauss
public import MaxwellCapacity.Capacity.CapInfo
public import MaxwellCapacity.Capacity.InfoCore

/-! Proposition 6.1: what two symbols can carry. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MaxwellCapacity

/-- A law below `c` times another law has divergence at most `ln c`. -/
theorem klDiv_le_log_of_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : ℝ) (hc : 1 ≤ c) (h : μ ≤ ENNReal.ofReal c • ν) : klDiv μ ν ≤ ENNReal.ofReal (Real.log c) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  have hle : μ.rnDeriv ν ≤ᵐ[ν] fun _ => ENNReal.ofReal c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν) fun s _ _ => ?_
    refine (Measure.setLIntegral_rnDeriv_le s).trans ((h s).trans (le_of_eq ?_))
    rw [setLIntegral_const, Measure.smul_apply, smul_eq_mul]
  have hc0 : 0 < c := by linarith
  have hpoint : ∀ᵐ x ∂ν, 0 ≤ (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal ∧
      ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ≤ ENNReal.ofReal ((μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) := by
    filter_upwards [hle] with x hx
    have hx' : μ.rnDeriv ν x ≤ ENNReal.ofReal c := hx
    have h1 : (μ.rnDeriv ν x).toReal ≤ c := ENNReal.toReal_le_of_le_ofReal hc0.le hx'
    have h0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have h2 : klFun (μ.rnDeriv ν x).toReal ≤ (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal := by
      rw [klFun]
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3]
        simp
      · have := mul_le_mul_of_nonneg_left (Real.log_le_log h3 h1) h0
        linarith
    exact ⟨(klFun_nonneg h0).trans h2, ENNReal.ofReal_le_ofReal h2⟩
  have hint : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine (lintegral_mono_ae (hpoint.mono fun x hx => hx.2)).trans (le_of_eq ?_)
  have hint1 : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log c + 1) ν := (hint.mul_const _).add (integrable_const 1)
  have hint2 : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ν := hint1.sub hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (hpoint.mono fun x hx => hx.1)]
  congr 1
  rw [integral_sub hint1 hint, integral_add (hint.mul_const _) (integrable_const 1), integral_mul_const, Measure.integral_toReal_rnDeriv hac]
  simp

/-! ## A finite input -/

section Finite

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]

private theorem uniform_singleton (x : X) : uniformOn (Set.univ : Set X) {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

private theorem isProbabilityMeasure_uniform [Nonempty X] : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- A set of pairs, sorted by the first entry. -/
private theorem measure_eq_sum (ρ : Measure (X × Y)) {s : Set (X × Y)} (hs : MeasurableSet s) :
    ρ s = ∑ x, ρ (s ∩ Prod.fst ⁻¹' {x}) := by
  have h1 : s = ⋃ x ∈ (Finset.univ : Finset X), s ∩ Prod.fst ⁻¹' {x} := by
    ext q
    simp
  conv_lhs => rw [h1]
  refine measure_biUnion_finset (fun x _ y _ hxy => ?_) fun x _ => hs.inter (measurable_fst (measurableSet_singleton x))
  refine Set.disjoint_left.2 fun q hq hq' => hxy ?_
  exact hq.2.symm.trans hq'.2

private theorem le_card_smul [Nonempty X] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    ρ ≤ ENNReal.ofReal (Fintype.card X) • (uniformOn (Set.univ : Set X)).prod ρ.snd := by
  haveI := isProbabilityMeasure_uniform (X := X)
  refine Measure.le_iff.2 fun s hs => ?_
  have hN : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply hs, lintegral_fintype, measure_eq_sum ρ hs, Finset.mul_sum, ENNReal.ofReal_natCast]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [uniform_singleton, mul_comm (ρ.snd _), ← mul_assoc, ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), one_mul,
    Measure.snd_apply (measurable_prodMk_left hs)]
  refine measure_mono fun q hq => ?_
  have h1 : q.1 = x := hq.2
  change (x, q.2) ∈ s
  rw [← h1]
  exact hq.1

/-- The law of the second entry when the first one is `x`. -/
private noncomputable def slice (ρ : Measure (X × Y)) (x : X) : Measure Y := (ρ.restrict (Prod.fst ⁻¹' {x})).snd

private theorem slice_apply (ρ : Measure (X × Y)) (x : X) {E : Set Y} (hE : MeasurableSet E) :
    slice ρ x E = ρ (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' {x}) := by
  rw [slice, Measure.snd_apply hE, Measure.restrict_apply (measurable_snd hE)]

private theorem slice_univ (ρ : Measure (X × Y)) (x : X) : slice ρ x Set.univ = ρ.fst {x} := by
  rw [slice_apply ρ x MeasurableSet.univ, Set.preimage_univ, Set.univ_inter, Measure.fst_apply (measurableSet_singleton x)]

open Classical in
private noncomputable def conditional (ρ : Measure (X × Y)) : Kernel X Y :=
  Kernel.ofFunOfCountable fun x => if ρ.fst {x} = 0 then ρ.snd else (ρ.fst {x})⁻¹ • slice ρ x

private theorem conditional_of_zero (ρ : Measure (X × Y)) (x : X) (h : ρ.fst {x} = 0) : conditional ρ x = ρ.snd := if_pos h

private theorem conditional_of_ne (ρ : Measure (X × Y)) (x : X) (h : ρ.fst {x} ≠ 0) : conditional ρ x = (ρ.fst {x})⁻¹ • slice ρ x := if_neg h

private theorem isMarkovKernel_conditional (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : IsMarkovKernel (conditional ρ) := by
  classical
  refine ⟨fun x => ⟨?_⟩⟩
  by_cases h : ρ.fst {x} = 0
  · rw [conditional_of_zero ρ x h, measure_univ]
  · rw [conditional_of_ne ρ x h, Measure.smul_apply, slice_univ, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

private theorem compProd_conditional (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : ρ.fst ⊗ₘ conditional ρ = ρ := by
  classical
  haveI := isMarkovKernel_conditional ρ
  refine Measure.ext fun s hs => ?_
  rw [Measure.compProd_apply hs, lintegral_fintype, measure_eq_sum ρ hs]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hE : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have h1 : slice ρ x (Prod.mk x ⁻¹' s) = ρ (s ∩ Prod.fst ⁻¹' {x}) := by
    rw [slice_apply ρ x hE]
    congr 1
    ext q
    constructor
    · rintro ⟨h2, h3⟩
      have h4 : q.1 = x := h3
      have h5 : (x, q.2) ∈ s := h2
      rw [← h4] at h5
      exact ⟨h5, h3⟩
    · rintro ⟨h2, h3⟩
      have h4 : q.1 = x := h3
      refine ⟨?_, h3⟩
      change (x, q.2) ∈ s
      rw [← h4]
      exact h2
  by_cases h : ρ.fst {x} = 0
  · have h2 : slice ρ x (Prod.mk x ⁻¹' s) = 0 := le_antisymm ((measure_mono (Set.subset_univ _)).trans (by rw [slice_univ, h])) bot_le
    rw [h, mul_zero, ← h1, h2]
  · rw [conditional_of_ne ρ x h, Measure.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul, h1]

end Finite

/-- An input with `N` possible values carries at most `ln N` nats. -/
theorem mutualInfo_le_log_card {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  haveI := isProbabilityMeasure_uniform (X := X)
  haveI := isMarkovKernel_conditional ρ
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h1 := klDiv_le_log_of_le ρ ((uniformOn (Set.univ : Set X)).prod ρ.snd) _ hcard (le_card_smul ρ)
  have h2 := klDiv_compProd_eq_add ρ.fst (uniformOn (Set.univ : Set X)) (conditional ρ) (Kernel.const X ρ.snd)
  rw [Measure.compProd_const, Measure.compProd_const, compProd_conditional] at h2
  rw [h2] at h1
  exact le_add_self.trans h1

/-- Equally likely inputs that are read without noise carry `ln N` nats. -/
theorem mutualInfo_diagonal {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    mutualInfo ((uniformOn (Set.univ : Set X)).map fun x => (x, x)) = ENNReal.ofReal (Real.log (Fintype.card X)) := by
  classical
  haveI := isProbabilityMeasure_uniform (X := X)
  have hm : Measurable fun x : X => (x, x) := measurable_id.prodMk measurable_id
  obtain ⟨U, hU⟩ : ∃ U : Measure X, U = uniformOn (Set.univ : Set X) := ⟨_, rfl⟩
  have hUs : ∀ x, U {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := fun x => by rw [hU, uniform_singleton]
  rw [← hU]
  haveI : IsProbabilityMeasure U := by
    rw [hU]
    infer_instance
  have hfst : (U.map fun x => (x, x)).fst = U := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have hsnd : (U.map fun x => (x, x)).snd = U := by
    rw [Measure.snd, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  rw [mutualInfo, hfst, hsnd]
  have hN : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNt : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let g : X × X → ℝ≥0∞ := fun q => if q.1 = q.2 then Fintype.card X else 0
  have hg : Measurable g := measurable_of_finite g
  have hdens : U.map (fun x => (x, x)) = (U.prod U).withDensity g := by
    refine Measure.ext_of_singleton fun q => ?_
    obtain ⟨a, b⟩ := q
    rw [Measure.map_apply hm (measurableSet_singleton _), withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, hUs, hUs]
    by_cases hab : a = b
    · subst hab
      have h1 : (fun x => (x, x)) ⁻¹' ({a} ×ˢ {a} : Set (X × X)) = {a} := by
        ext x
        simp
      have h2 : g (a, a) = Fintype.card X := if_pos rfl
      rw [h1, hUs, h2, ← mul_assoc, ENNReal.mul_inv_cancel hN hNt, one_mul]
    · have h1 : (fun x => (x, x)) ⁻¹' ({a} ×ˢ {b} : Set (X × X)) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h2 h3 => hab (h2.symm.trans h3)
      have h2 : g (a, b) = 0 := if_neg hab
      rw [h1, measure_empty, h2, zero_mul]
  have hac : U.map (fun x => (x, x)) ≪ U.prod U := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  haveI : IsProbabilityMeasure (U.map fun x => (x, x)) := isProbabilityMeasure_map' hm
  have hllr : llr (U.map fun x => (x, x)) (U.prod U) =ᵐ[U.map fun x => (x, x)] fun _ => Real.log (Fintype.card X) := by
    have h1 : (U.map fun x => (x, x)).rnDeriv (U.prod U) =ᵐ[U.prod U] g := by
      rw [hdens]
      exact Measure.rnDeriv_withDensity _ hg
    have h2 : ∀ᵐ q ∂(U.map fun x => (x, x)), q.1 = q.2 := by
      rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)]
      exact Filter.Eventually.of_forall fun x => rfl
    filter_upwards [hac.ae_le h1, h2] with q hq1 hq2
    have h3 : g q = Fintype.card X := if_pos hq2
    rw [llr, hq1, h3, ENNReal.toReal_natCast]
  rw [klDiv_of_ac_of_integrable hac ((integrable_const _).congr hllr.symm), integral_congr_ae hllr]
  simp

/-! ## Two levels in Gaussian noise -/

/-- An isometry of the space of samples that sends the vector `(1, …, 1)` to `√n` times the first unit vector. -/
private theorem exists_rotation (k : ℕ) : ∃ J : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
    ∀ c : ℝ, J (WithLp.toLp 2 fun _ => c) = EuclideanSpace.single 0 (√((k + 1 : ℕ) : ℝ) * c) := by
  classical
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hs : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hn
  let u : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun _ => (√((k + 1 : ℕ) : ℝ))⁻¹
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [u, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn.le]
    rw [mul_inv_cancel₀ hn.ne', Real.sqrt_one]
  have horth : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict fun _ => u) := by
    refine ⟨fun _ => hu, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = u := hb 0 rfl
  refine ⟨b.repr, fun c => ?_⟩
  have h1 : (WithLp.toLp 2 fun _ => c : EuclideanSpace ℝ (Fin (k + 1))) = (√((k + 1 : ℕ) : ℝ) * c) • b 0 := by
    rw [hb0]
    ext i
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [h1, map_smul, b.repr_self]
  ext i
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

/-- The noise does not change under isometries. -/
private theorem realNoise_map (n : ℕ) (σ : ℝ) (J : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (realNoise n σ).map (fun z => WithLp.ofLp (J (WithLp.toLp 2 z))) = realNoise n σ := by
  have hscale : realNoise n σ = (Measure.pi fun _ : Fin n => gaussianReal 0 1).map fun z i => σ * z i := by
    rw [Measure.pi_map_pi fun i => (measurable_const_mul σ).aemeasurable, realNoise]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := WithLp.measurable_ofLp 2 _
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := WithLp.measurable_toLp 2 _
  have hJ : Measurable J := J.continuous.measurable
  have hmul : Measurable fun (z : Fin n → ℝ) i => σ * z i := by fun_prop
  have hstd : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z => WithLp.ofLp (J (WithLp.toLp 2 z))) =
      Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    have h1 := stdGaussian_map J
    rw [← map_pi_eq_stdGaussian, Measure.map_map hJ hto] at h1
    have h2 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)) h1
    rw [Measure.map_map hof (hJ.comp hto), Measure.map_map hof hto] at h2
    refine h2.trans ?_
    exact Measure.map_id
  have hF : Measurable fun z : Fin n → ℝ => WithLp.ofLp (J (WithLp.toLp 2 z)) := hof.comp (hJ.comp hto)
  conv_lhs => rw [hscale, Measure.map_map hF hmul]
  have h3 : (fun z => WithLp.ofLp (J (WithLp.toLp 2 z))) ∘ (fun (z : Fin n → ℝ) i => σ * z i) =
      (fun (z : Fin n → ℝ) i => σ * z i) ∘ fun z => WithLp.ofLp (J (WithLp.toLp 2 z)) := by
    funext z i
    have h4 : (WithLp.toLp 2 fun i => σ * z i : EuclideanSpace ℝ (Fin n)) = σ • WithLp.toLp 2 z := rfl
    simp only [Function.comp_apply]
    rw [h4, map_smul]
    rfl
  rw [h3, ← Measure.map_map hmul hF, hstd, ← hscale]

private theorem realNoise_shift (n : ℕ) (σ : ℝ) (c : Fin n → ℝ) :
    (realNoise n σ).map (fun z => c + z) = Measure.pi fun i => gaussianReal (c i) (Real.toNNReal (σ ^ 2)) := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 (Real.toNNReal (σ ^ 2))) (f := fun i z => c i + z)
    fun i => (measurable_const_add (c i)).aemeasurable
  rw [realNoise]
  refine h1.trans ?_
  congr 1
  funext i
  rw [gaussianReal_map_const_add, zero_add]

/-- Two equally likely levels at distance `Δ`, seen in `n₀` independent Gaussian samples of variance `v`. -/
theorem mutualInfo_two_levels_le (n₀ : ℕ) (v Δ y₀ : ℝ) (hv : 0 < v) :
    mutualInfo (realChannelLaw (uniformOn (Set.univ : Set Bool)) (fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0) (√v)) ≤
      ENNReal.ofReal (Real.log (1 + n₀ * Δ ^ 2 / (4 * v)) / 2) := by
  classical
  haveI := isProbabilityMeasure_uniform (X := Bool)
  haveI hnoise : ∀ n : ℕ, IsProbabilityMeasure (realNoise n (√v)) := fun n => by
    unfold realNoise
    infer_instance
  have hm : ∀ n : ℕ, Measurable fun (s : Bool) (_ : Fin n) => y₀ + if s then Δ else 0 := fun n => measurable_of_finite _
  cases n₀ with
  | zero =>
      refine (info_le_lintegral (ν := realNoise 0 (√v)) (π := uniformOn (Set.univ : Set Bool)) (hm 0) (realNoise 0 (√v))).trans ?_
      have h1 : ∀ c : Fin 0 → ℝ, (realNoise 0 (√v)).map (fun z => c + z) = realNoise 0 (√v) := by
        intro c
        have h2 : (fun z : Fin 0 → ℝ => c + z) = id := funext fun z => Subsingleton.elim _ _
        rw [h2, Measure.map_id]
      simp only [h1, klDiv_self, lintegral_zero]
      exact bot_le
  | succ k =>
      obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
      have hn0 : 0 < n := by
        rw [hn]
        positivity
      obtain ⟨J, hJ⟩ := exists_rotation k
      obtain ⟨w, hw⟩ : ∃ w, w = v + n * Δ ^ 2 / 4 := ⟨_, rfl⟩
      have hw0 : 0 < w := by
        rw [hw]
        positivity
      -- the reference law, before the rotation
      let Q' : Measure (Fin (k + 1) → ℝ) := Measure.pi fun i =>
        if i = 0 then gaussianReal (√n * (y₀ + Δ / 2)) (Real.toNNReal w) else gaussianReal 0 (Real.toNNReal v)
      haveI hQi : ∀ i : Fin (k + 1), IsProbabilityMeasure
          (if i = 0 then gaussianReal (√n * (y₀ + Δ / 2)) (Real.toNNReal w) else gaussianReal 0 (Real.toNNReal v)) := fun i => by
        split_ifs <;> infer_instance
      let Φ : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
        ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).trans J.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm
      have hΦ : ∀ z, Φ z = WithLp.ofLp (J (WithLp.toLp 2 z)) := fun z => rfl
      haveI : IsProbabilityMeasure (Q'.map Φ.symm) := isProbabilityMeasure_map' Φ.symm.measurable
      refine (info_le_lintegral (ν := realNoise (k + 1) (√v)) (π := uniformOn (Set.univ : Set Bool)) (hm (k + 1)) (Q'.map Φ.symm)).trans ?_
      have hval : ∀ s : Bool, klDiv ((realNoise (k + 1) (√v)).map fun z => (fun _ => y₀ + if s then Δ else 0) + z) (Q'.map Φ.symm) =
          ENNReal.ofReal (Real.log (1 + ((k + 1 : ℕ) : ℝ) * Δ ^ 2 / (4 * v)) / 2) := by
        intro s
        obtain ⟨c, hc⟩ : ∃ c : ℝ, c = y₀ + if s then Δ else 0 := ⟨_, rfl⟩
        rw [← hc]
        have hshift : Measurable fun z : Fin (k + 1) → ℝ => (fun _ => c) + z := measurable_const_add _
        haveI : IsProbabilityMeasure ((realNoise (k + 1) (√v)).map fun z => (fun _ => c) + z) := isProbabilityMeasure_map' hshift
        rw [← OAI.PosteriorReplicas.klDiv_map_equiv _ _ Φ]
        have h1 : (Q'.map Φ.symm).map Φ = Q' := by
          rw [Measure.map_map Φ.measurable Φ.symm.measurable, Φ.self_comp_symm, Measure.map_id]
        have h2 : ((realNoise (k + 1) (√v)).map fun z => (fun _ => c) + z).map Φ =
            Measure.pi fun i : Fin (k + 1) => gaussianReal (if i = 0 then √n * c else 0) (Real.toNNReal v) := by
          rw [Measure.map_map Φ.measurable hshift]
          have h3 : (Φ ∘ fun z : Fin (k + 1) → ℝ => (fun _ => c) + z) =
              (fun z => (fun i : Fin (k + 1) => if i = 0 then √n * c else 0) + z) ∘ Φ := by
            funext z i
            simp only [Function.comp_apply, hΦ]
            have h4 : (WithLp.toLp 2 ((fun _ => c) + z) : EuclideanSpace ℝ (Fin (k + 1))) =
                (WithLp.toLp 2 fun _ => c) + WithLp.toLp 2 z := rfl
            rw [h4, map_add, hJ, ← hn]
            by_cases hi : i = 0
            · subst hi
              simp
            · simp [hi]
          have h5 : (Φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ) = fun z => WithLp.ofLp (J (WithLp.toLp 2 z)) := funext hΦ
          rw [h3, ← Measure.map_map (measurable_const_add _) Φ.measurable, h5, realNoise_map, realNoise_shift, Real.sq_sqrt hv.le]
        rw [h1, h2, klDiv_pi_fin, Finset.sum_eq_single 0]
        · simp only [if_true]
          have hvn : Real.toNNReal v ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
          have hwn : Real.toNNReal w ≠ 0 := (Real.toNNReal_pos.2 hw0).ne'
          rw [klDiv_gaussianReal _ _ hvn hwn, Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hw0.le, ← hn]
          congr 1
          have h6 : (√n * c - √n * (y₀ + Δ / 2)) ^ 2 = n * Δ ^ 2 / 4 := by
            have h7 : (√n * c - √n * (y₀ + Δ / 2)) ^ 2 = √n ^ 2 * (c - (y₀ + Δ / 2)) ^ 2 := by ring
            rw [h7, Real.sq_sqrt hn0.le, hc]
            cases s <;> simp <;> ring
          have h8 : w / v = 1 + n * Δ ^ 2 / (4 * v) := by
            rw [hw]
            field_simp
          rw [h6, ← hw, div_self hw0.ne', h8]
          ring
        · intro i _ hi
          simp only [hi, if_false, klDiv_self]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp only [hval, lintegral_const, measure_univ, mul_one, le_refl]

/-- **Proposition 6.1.** With two symbols, `n` uses carry at most `n ln 2` nats, whatever the output is, and this is
attained by equally likely symbols that are read without noise. If `n₀` independent Gaussian samples of variance `v > 0`
separate two equally likely levels at distance `Δ`, the information is at most `ln 2` and at most `½ ln (1 + n₀ Δ² / (4 v))`
nats. Divide by `ln 2` for bits. -/
theorem proposition6_1 :
    (∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (ρ : Measure ((Fin n → Bool) × Y)) [IsProbabilityMeasure ρ],
      mutualInfo ρ ≤ ENNReal.ofReal (n * Real.log 2)) ∧
    (∀ n : ℕ, mutualInfo ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Bool))).map fun x => (x, x)) =
      ENNReal.ofReal (n * Real.log 2)) ∧
    ∀ (n₀ : ℕ) (v Δ y₀ : ℝ), 0 < v →
      mutualInfo (realChannelLaw (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        (fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0) (√v)) ≤
      ENNReal.ofReal (min (Real.log 2) (Real.log (1 + n₀ * Δ ^ 2 / (4 * v)) / 2)) := by
  have hcard : ∀ n : ℕ, Real.log (Fintype.card (Fin n → Bool)) = n * Real.log 2 := by
    intro n
    simp [Real.log_pow]
  refine ⟨fun n Y _ ρ _ => ?_, fun n => ?_, fun n₀ v Δ y₀ hv => ?_⟩
  · have := mutualInfo_le_log_card ρ
    rwa [hcard] at this
  · have := mutualInfo_diagonal (X := Fin n → Bool)
    rwa [hcard] at this
  · have : IsProbabilityMeasure (realNoise n₀ (√v)) := by
      unfold realNoise
      infer_instance
    have hm : Measurable fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0 := measurable_of_finite _
    have hp : IsProbabilityMeasure (realChannelLaw (uniformOn (Set.univ : Set Bool))
        (fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0) (√v)) :=
      isProbabilityMeasure_noisyLaw (ν := realNoise n₀ (√v)) (π := uniformOn (Set.univ : Set Bool)) hm
    have h1 := mutualInfo_le_log_card (realChannelLaw (uniformOn (Set.univ : Set Bool))
      (fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0) (√v))
    rw [Fintype.card_bool] at h1
    rw [ENNReal.ofReal_min]
    exact le_min (by exact_mod_cast h1) (mutualInfo_two_levels_le n₀ v Δ y₀ hv)

end MaxwellCapacity
