/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.Triangular
public import MaxwellCapacity.Waves.ModeShift

/-! The scalar densities on a sphere are a full aperture. -/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped ENNReal ComplexConjugate

namespace MaxwellCapacity

/-- A polynomial in the wave vector times the amplitude of a density in a smaller ball. -/
theorem exists_modes_of_density (k a r : ℝ) (har : a < r) (hr : 0 < r) (μ : Measure Space3) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (q : MvPolynomial (Fin 3) ℂ) :
    ∃ C : Lp ℂ 2 μ →L[ℂ] HarmSeq, ∀ f t α, 0 < t →
      MvPolynomial.eval (wv k t α) q * scalarAmp k μ f t α = modeSum k r (C f) t α := by
  obtain ⟨C, hC⟩ := exists_mode_coefficients k a r har hr μ hμ q
  refine ⟨C, ?_⟩
  intro f t α ht
  simpa only [wv, scalarAmp, modeSum] using (hC f t α ht).tsum_eq.symm

theorem isFiniteMeasure_sphereArea (c : Space3) (a : ℝ) : IsFiniteMeasure (sphereArea c a) := by
  haveI : IsFiniteMeasure ((volume : Measure Space3).toSphere) := by
    constructor
    apply lt_top_iff_ne_top.mpr
    intro htop
    have hnorm := sphereMeasure_univ
    simp [sphereMeasure, Measure.smul_apply, htop] at hnorm
  have hf : Measurable
      (fun θ : Metric.sphere (0 : Space3) 1 => c + a • (θ : Space3)) := by
    have hs : Continuous
        (fun θ : Metric.sphere (0 : Space3) 1 => a • (θ : Space3)) :=
      (continuous_const :
        Continuous (fun _ : Metric.sphere (0 : Space3) 1 => a)).smul
          (continuous_subtype_val :
            Continuous (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)))
    exact ((continuous_const :
      Continuous (fun _ : Metric.sphere (0 : Space3) 1 => c)).add hs).measurable
  unfold sphereArea
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top (by simp) ?_
  rw [Measure.map_apply hf MeasurableSet.univ]
  simpa only [Set.preimage_univ] using
    (measure_lt_top ((volume : Measure Space3).toSphere) Set.univ)

theorem sphereArea_compl_closedBall (a : ℝ) (ha : 0 < a) : sphereArea 0 a (Metric.closedBall 0 a)ᶜ = 0 := by
  have hf : Measurable
      (fun θ : Metric.sphere (0 : Space3) 1 => a • (θ : Space3)) := by
    exact ((continuous_const :
      Continuous (fun _ : Metric.sphere (0 : Space3) 1 => a)).smul
        (continuous_subtype_val :
          Continuous (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)))).measurable
  have hset : MeasurableSet (Metric.closedBall (0 : Space3) a)ᶜ := by
    have hc : IsClosed (Metric.closedBall (0 : Space3) a) :=
      isClosed_le (continuous_id.dist continuous_const) continuous_const
    exact hc.measurableSet.compl
  have hpre :
      (fun θ : Metric.sphere (0 : Space3) 1 => a • (θ : Space3)) ⁻¹'
        (Metric.closedBall (0 : Space3) a)ᶜ = ∅ := by
    apply Set.ext
    intro θ
    constructor
    · intro hθ
      have hnorm : ‖(θ : Space3)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
      have hmem : a • (θ : Space3) ∈ Metric.closedBall (0 : Space3) a := by
        simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos ha, hnorm, mul_one] using (le_refl a)
      exact hθ hmem
    · intro hθ
      exact False.elim hθ
  simp only [sphereArea, zero_add]
  rw [Measure.smul_apply, Measure.map_apply hf hset, hpre, measure_empty, smul_zero]

/-- A finite-dimensional range remains finite-dimensional after composition on either side. -/
private theorem sphere_finiteDimensional_range_sandwich
    (A F C : HarmSeq →L[ℂ] HarmSeq)
    (hF : FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq))) :
    FiniteDimensional ℂ
      (LinearMap.range ((A ∘L F ∘L C) : HarmSeq →ₗ[ℂ] HarmSeq)) := by
  let W : Submodule ℂ HarmSeq := LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)
  letI : FiniteDimensional ℂ W := hF
  let L : W →ₗ[ℂ] HarmSeq :=
    (A : HarmSeq →ₗ[ℂ] HarmSeq).comp W.subtype
  haveI : FiniteDimensional ℂ (LinearMap.range L) := inferInstance
  let J :
      LinearMap.range ((A ∘L F ∘L C) : HarmSeq →ₗ[ℂ] HarmSeq) →ₗ[ℂ]
        LinearMap.range L :=
    { toFun := fun x =>
        ⟨(x : HarmSeq), by
          rcases x.property with ⟨y, hy⟩
          refine ⟨⟨F (C y), ⟨C y, rfl⟩⟩, ?_⟩
          change A (F (C y)) = (x : HarmSeq)
          exact hy⟩
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro z x
        rfl }
  have hJ : Function.Injective J := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.range L => (z : HarmSeq)) hxy
  exact Module.Finite.of_injective J hJ

private theorem sphere_harmUnit_apply (m m' : ℤ) (i j : ℕ) :
    harmUnit m i (m', j) = if (m', j) = (m, i) then 1 else 0 := by
  classical
  simp only [harmUnit, lp.coeFn_single]
  by_cases h : (m', j) = (m, i)
  · rw [h]
    simp
  · simp [Pi.single_eq_of_ne h, h]

private theorem sphere_modeSum_harmUnit (k a : ℝ) (m : ℤ) (i : ℕ) (t α : ℝ) :
    modeSum k a (harmUnit m i) t α = modeAmp k a m i t α := by
  classical
  change (∑' p : ℤ × ℕ, harmUnit m i p * modeAmp k a p.1 p.2 t α) = _
  have hterm :
      (fun p : ℤ × ℕ => harmUnit m i p * modeAmp k a p.1 p.2 t α) =
        (fun p => if p = (m, i) then modeAmp k a m i t α else 0) := by
    funext p
    by_cases hp : p = (m, i)
    · subst p
      simp [sphere_harmUnit_apply]
    · rcases p with ⟨m', j⟩
      simp only [sphere_harmUnit_apply, if_neg hp, zero_mul]
  rw [hterm]
  exact (hasSum_ite_eq (m, i) (modeAmp k a m i t α)).tsum_eq

private theorem sphere_seq_finset_sum_apply {ι : Type*}
    (s : Finset ι) (v : ι → HarmSeq) (p : ℤ × ℕ) :
    (∑ q ∈ s, v q) p = ∑ q ∈ s, v q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb, lp.coeFn_add, Pi.add_apply, ih]

private theorem sphere_modeSum_finset_sum {ι : Type*}
    (k a : ℝ) (ha : 0 < a) (s : Finset ι) (v : ι → HarmSeq) (t α : ℝ) :
    modeSum k a (∑ q ∈ s, v q) t α =
      ∑ q ∈ s, modeSum k a (v q) t α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modeSum]
  | @insert b s hb ih =>
      rw [Finset.sum_insert hb, modeSum_add k a ha, ih, Finset.sum_insert hb]

/-- Continuous linear maps out of `HarmSeq` are determined by the harmonic units. -/
private theorem sphere_clm_ext_on_harmUnits
    (T S : HarmSeq →L[ℂ] ℂ)
    (h : ∀ (m : ℤ) (i : ℕ), T (harmUnit m i) = S (harmUnit m i)) :
    T = S := by
  classical
  ext c
  have hs : HasSum
      (fun p : ℤ × ℕ => c p • harmUnit p.1 p.2) c := by
    convert (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) c) using 1
    funext p
    rcases p with ⟨m, i⟩
    ext p'
    by_cases hp : p' = (m, i)
    · subst p'
      simp [harmUnit, lp.coeFn_single, lp.coeFn_smul]
    · simp [harmUnit, lp.coeFn_single, lp.coeFn_smul, Pi.single_eq_of_ne hp]
  have hT := hs.map T.toLinearMap.toAddMonoidHom T.continuous
  have hS := hs.map S.toLinearMap.toAddMonoidHom S.continuous
  change HasSum
    (fun p : ℤ × ℕ => T (c p • harmUnit p.1 p.2)) (T c) at hT
  change HasSum
    (fun p : ℤ × ℕ => S (c p • harmUnit p.1 p.2)) (S c) at hS
  have hterms :
      (fun p : ℤ × ℕ => T (c p • harmUnit p.1 p.2)) =
        (fun p : ℤ × ℕ => S (c p • harmUnit p.1 p.2)) := by
    funext p
    simp only [map_smul, h p.1 p.2]
  rw [hterms] at hT
  exact hT.unique hS

private noncomputable def sphere_triangularCoeff
    (k a : ℝ) (m : ℤ) (i q : ℕ) : ℂ :=
  ((radialFactor (deg m i) ((k * a) ^ 2) *
    TEntry k a (deg m i) m.natAbs q : ℝ) : ℂ)

/-- On a harmonic unit, the transposed triangular operator is a finite sum.
This is the only reindexing needed in the synthesis argument. -/
private theorem sphere_triangular_on_unit
    (k a : ℝ) (N F : HarmSeq →L[ℂ] HarmSeq)
    (hNF : ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
      HasSum (fun q : ℕ =>
        ((radialFactor (deg m (j + 2 * q)) ((k * a) ^ 2) *
          TEntry k a (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) *
            c (m, j + 2 * q))
        ((c + N c + F c) (m, j)))
    (m : ℤ) (i : ℕ) :
    harmUnit m i + N (harmUnit m i) + F (harmUnit m i) =
      ∑ q ∈ Finset.range (i / 2 + 1),
        sphere_triangularCoeff k a m i q • harmUnit m (i - 2 * q) := by
  classical
  have hentry (q : ℕ) (hq : 2 * q ≤ i) :
      (harmUnit m i + N (harmUnit m i) + F (harmUnit m i))
          (m, i - 2 * q) =
        sphere_triangularCoeff k a m i q := by
    apply (hNF (harmUnit m i) m (i - 2 * q)).unique
    convert (hasSum_ite_eq q (sphere_triangularCoeff k a m i q)) using 1
    funext q'
    by_cases hq' : q' = q
    · subst q'
      have hi : i - 2 * q + 2 * q = i := Nat.sub_add_cancel hq
      simp [hi, sphere_harmUnit_apply, sphere_triangularCoeff]
    · have hp : (m, i - 2 * q + 2 * q') ≠ (m, i) := by
        intro hp
        have hi := congrArg Prod.snd hp
        exact hq' (by omega)
      simp only [sphere_harmUnit_apply, if_neg hp, mul_zero, if_neg hq']
  have hzero (m' : ℤ) (j : ℕ)
      (hno : ∀ q : ℕ, (m', j + 2 * q) ≠ (m, i)) :
      (harmUnit m i + N (harmUnit m i) + F (harmUnit m i)) (m', j) = 0 := by
    apply (hNF (harmUnit m i) m' j).unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    funext q
    rw [sphere_harmUnit_apply, if_neg (hno q), mul_zero]
  ext p
  rcases p with ⟨m', j⟩
  rw [sphere_seq_finset_sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hex :
      ∃ q ∈ Finset.range (i / 2 + 1), (m', j) = (m, i - 2 * q)
  · rcases hex with ⟨q, hq, hpair⟩
    have hm : m' = m := congrArg Prod.fst hpair
    have hj : j = i - 2 * q := congrArg Prod.snd hpair
    subst m'
    subst j
    have hqi : 2 * q ≤ i := by
      have h := Finset.mem_range.mp hq
      omega
    rw [hentry q hqi]
    rw [Finset.sum_eq_single q]
    · rw [sphere_harmUnit_apply, if_pos rfl, mul_one]
    · intro q' hq' hne
      have hq'i : 2 * q' ≤ i := by
        have h := Finset.mem_range.mp hq'
        omega
      have hp : (m, i - 2 * q) ≠ (m, i - 2 * q') := by
        intro hp
        have hi := congrArg Prod.snd hp
        exact hne (by omega)
      rw [sphere_harmUnit_apply, if_neg hp, mul_zero]
    · intro hn
      exact False.elim (hn hq)
  · have hno : ∀ q : ℕ, (m', j + 2 * q) ≠ (m, i) := by
      intro q hp
      have hm : m' = m := congrArg Prod.fst hp
      have hj : j + 2 * q = i := congrArg Prod.snd hp
      have hq : q ∈ Finset.range (i / 2 + 1) := by
        apply Finset.mem_range.mpr
        omega
      apply hex
      refine ⟨q, hq, ?_⟩
      apply Prod.ext
      · exact hm
      · dsimp
        omega
    rw [hzero m' j hno]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    have hp : (m', j) ≠ (m, i - 2 * q) := by
      intro hp
      exact hex ⟨q, hq, hp⟩
    rw [sphere_harmUnit_apply, if_neg hp, mul_zero]

/-- The triangular formula agrees with the plane-wave coefficient on every unit. -/
private theorem sphere_triangular_unit_amplitude
    (k a : ℝ) (ha : 0 < a) (N F : HarmSeq →L[ℂ] HarmSeq)
    (hNF : ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
      HasSum (fun q : ℕ =>
        ((radialFactor (deg m (j + 2 * q)) ((k * a) ^ 2) *
          TEntry k a (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) *
            c (m, j + 2 * q))
        ((c + N c + F c) (m, j)))
    (m : ℤ) (i : ℕ) (t α : ℝ) :
    modeSum k a (harmUnit m i + N (harmUnit m i) + F (harmUnit m i)) t α =
      ∫ θ : Metric.sphere (0 : E3) 1,
        conj (harm m i (θ : E3)) *
          planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α)
            (a • (θ : E3)) ∂sphereMeasure := by
  classical
  rw [sphere_triangular_on_unit k a N F hNF m i,
    sphere_modeSum_finset_sum k a ha]
  simp_rw [modeSum_smul, sphere_modeSum_harmUnit]
  rw [harm_coef_planeWave k t α a ha m i]
  simp only [sphere_triangularCoeff, modeAmp]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hqi : 2 * q ≤ i := by
    have h := Finset.mem_range.mp hq
    omega
  have hdeg : deg m (i - 2 * q) = deg m i - 2 * q := by
    unfold deg
    omega
  rw [hdeg]
  ring

/-- Mode evaluation is continuous: finite coordinate sums converge pointwise,
so Banach–Steinhaus supplies continuity of their limit. -/
private theorem sphere_modeSum_functional
    (k a : ℝ) (ha : 0 < a) (t α : ℝ) :
    ∃ M : HarmSeq →L[ℂ] ℂ, ∀ c, M c = modeSum k a c t α := by
  classical
  let ev (p : ℤ × ℕ) : HarmSeq →L[ℂ] ℂ :=
    lp.evalCLM ℂ (fun _ : ℤ × ℕ => ℂ) 2 p
  let T (s : Finset (ℤ × ℕ)) : HarmSeq →L[ℂ] ℂ :=
    ∑ p ∈ s, modeAmp k a p.1 p.2 t α • ev p
  have hT_apply (s : Finset (ℤ × ℕ)) (c : HarmSeq) :
      T s c = ∑ p ∈ s, c p * modeAmp k a p.1 p.2 t α := by
    simp only [T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro p hp
    change modeAmp k a p.1 p.2 t α * c p =
      c p * modeAmp k a p.1 p.2 t α
    exact mul_comm _ _
  have hconv :
      Tendsto (fun s c => T s c) atTop (𝓝 (fun c => modeSum k a c t α)) := by
    rw [tendsto_pi_nhds]
    intro c
    have hc :
        HasSum (fun p : ℤ × ℕ => c p * modeAmp k a p.1 p.2 t α)
          (modeSum k a c t α) :=
      ((summable_modeSum k a t α ha c).of_norm).hasSum
    change Tendsto
      (fun s : Finset (ℤ × ℕ) => ∑ p ∈ s, c p * modeAmp k a p.1 p.2 t α)
      atTop (𝓝 (modeSum k a c t α)) at hc
    simpa only [hT_apply] using hc
  refine ⟨continuousLinearMapOfTendsto T hconv, ?_⟩
  intro c
  rfl

/-- Scalar amplitude evaluation is bounded, by factorization through modes
at any larger radius. -/
private theorem sphere_scalarAmp_functional
    (k a : ℝ) (ha : 0 < a) (t α : ℝ) (ht : 0 < t) :
    ∃ A : Lp ℂ 2 (sphereArea 0 a) →L[ℂ] ℂ,
      ∀ f, A f = scalarAmp k (sphereArea 0 a) f t α := by
  letI : IsFiniteMeasure (sphereArea (0 : Space3) a) :=
    isFiniteMeasure_sphereArea 0 a
  obtain ⟨C, hC⟩ :=
    exists_modes_of_density k a (a + 1) (by linarith) (by linarith)
      (sphereArea 0 a) (sphereArea_compl_closedBall a ha)
      (1 : MvPolynomial (Fin 3) ℂ)
  obtain ⟨M, hM⟩ := sphere_modeSum_functional k (a + 1) (by linarith) t α
  refine ⟨M ∘L C, ?_⟩
  intro f
  change M (C f) = scalarAmp k (sphereArea 0 a) f t α
  rw [hM]
  simpa using (hC f t α ht).symm

/-- The normalization converting area integrals to probability integrals on
the unit sphere. It avoids needing the explicit value of the unit sphere's area. -/
private noncomputable def sphere_scalar_density_normalizer (a : ℝ) : ℝ :=
  (a ^ 2)⁻¹ * (((volume : Measure Space3).toSphere Set.univ).toReal)⁻¹

/-- Transport a normalized continuous integrand from the sphere of radius `a`
to the probability measure on the unit sphere. -/
private theorem sphere_integral_normalized
    (a : ℝ) (ha : 0 < a) (f : Space3 → ℂ) (hf : Continuous f) :
    (∫ x, sphere_scalar_density_normalizer a • f x ∂sphereArea 0 a) =
      ∫ θ : Metric.sphere (0 : Space3) 1,
        f (a • (θ : Space3)) ∂sphereMeasure := by
  have hg : Measurable
      (fun θ : Metric.sphere (0 : Space3) 1 => a • (θ : Space3)) :=
    ((continuous_const :
      Continuous (fun _ : Metric.sphere (0 : Space3) 1 => a)).smul
        (continuous_subtype_val :
          Continuous (fun θ : Metric.sphere (0 : Space3) 1 => (θ : Space3)))).measurable
  rw [integral_smul]
  rw [sphereArea, integral_smul_measure]
  simp only [zero_add]
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]
  rw [sphereMeasure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (sq_nonneg a), ENNReal.toReal_inv, smul_smul]
  have hscale :
      sphere_scalar_density_normalizer a * a ^ 2 =
        (((volume : Measure Space3).toSphere Set.univ).toReal)⁻¹ := by
    unfold sphere_scalar_density_normalizer
    calc
      ((a ^ 2)⁻¹ * (((volume : Measure Space3).toSphere Set.univ).toReal)⁻¹) *
          a ^ 2 =
          ((a ^ 2)⁻¹ * a ^ 2) *
            (((volume : Measure Space3).toSphere Set.univ).toReal)⁻¹ := by ring
      _ = (((volume : Measure Space3).toSphere Set.univ).toReal)⁻¹ := by
        rw [inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt ha)), one_mul]
  rw [hscale]

private theorem sphere_scalar_density_normalizer_pos
    (a : ℝ) (ha : 0 < a) :
    0 < sphere_scalar_density_normalizer a := by
  have hzero : (volume : Measure Space3).toSphere Set.univ ≠ 0 := by
    intro hz
    have h := sphereMeasure_univ
    simp [sphereMeasure, Measure.smul_apply, hz] at h
  have htop : (volume : Measure Space3).toSphere Set.univ ≠ ⊤ := by
    intro ht
    have h := sphereMeasure_univ
    simp [sphereMeasure, Measure.smul_apply, ht] at h
  have hpos : 0 < ((volume : Measure Space3).toSphere Set.univ).toReal :=
    ENNReal.toReal_pos hzero htop
  unfold sphere_scalar_density_normalizer
  exact mul_pos (inv_pos.mpr (pow_pos ha 2)) (inv_pos.mpr hpos)

/-- The prescribed continuous columns of scalar synthesis. -/
private noncomputable def sphere_scalar_density_column
    (a : ℝ) (p : ℤ × ℕ) (x : Space3) : ℂ :=
  sphere_scalar_density_normalizer a •
    conj (harm p.1 p.2 (a⁻¹ • x))

private theorem sphere_scalar_density_column_continuous
    (a : ℝ) (p : ℤ × ℕ) :
    Continuous (sphere_scalar_density_column a p) := by
  have hh : Continuous (fun x : Space3 => harm p.1 p.2 (a⁻¹ • x)) :=
    (harm_continuous p.1 p.2).comp
      ((continuous_const :
        Continuous (fun _ : Space3 => a⁻¹)).smul continuous_id)
  unfold sphere_scalar_density_column
  exact (continuous_const :
    Continuous (fun _ : Space3 => sphere_scalar_density_normalizer a)).smul
      (continuous_star.comp hh)

/-- The normalized conjugate-harmonic columns have a constant positive
diagonal Gram matrix for the area measure. -/
private theorem sphere_scalar_density_column_gram
    (a : ℝ) (ha : 0 < a) (p q : ℤ × ℕ) :
    (∫ x, conj (sphere_scalar_density_column a p x) *
        sphere_scalar_density_column a q x ∂sphereArea 0 a) =
      if p = q then (sphere_scalar_density_normalizer a : ℂ) else 0 := by
  classical
  let h (r : ℤ × ℕ) (x : Space3) : ℂ :=
    harm r.1 r.2 (a⁻¹ • x)
  have hh (r : ℤ × ℕ) : Continuous (h r) := by
    exact (harm_continuous r.1 r.2).comp
      ((continuous_const :
        Continuous (fun _ : Space3 => a⁻¹)).smul continuous_id)
  let f : Space3 → ℂ := fun x => conj (h q x) * h p x
  have hf : Continuous f := (continuous_star.comp (hh q)).mul (hh p)
  calc
    (∫ x, conj (sphere_scalar_density_column a p x) *
        sphere_scalar_density_column a q x ∂sphereArea 0 a) =
        sphere_scalar_density_normalizer a •
          ∫ x, sphere_scalar_density_normalizer a • f x ∂sphereArea 0 a := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp [sphere_scalar_density_column, f, h, Algebra.smul_def,
        mul_comm, mul_left_comm, mul_assoc]
    _ = sphere_scalar_density_normalizer a •
        ∫ θ : Metric.sphere (0 : Space3) 1,
          conj (harm q.1 q.2 (θ : Space3)) *
            harm p.1 p.2 (θ : Space3) ∂sphereMeasure := by
      rw [sphere_integral_normalized a ha f hf]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with θ
      dsimp only [f, h]
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
    _ = if p = q then (sphere_scalar_density_normalizer a : ℂ) else 0 := by
      rw [harm_orthonormal q.1 p.1 q.2 p.2]
      by_cases hpq : p = q
      · subst q
        simp [Algebra.smul_def]
      · have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := by
          intro heq
          exact hpq (Prod.ext heq.1.symm heq.2.symm)
        simp only [if_neg hne, smul_zero, if_neg hpq]

/-- Abstract synthesis from a positive constant integral Gram matrix.
The nonzero diagonal integrals first give square integrability; after
normalization, orthogonal Hilbert-sum synthesis supplies the bounded map. -/
private theorem sphere_synthesis_of_positive_gram
    (μ : Measure Space3) [IsFiniteMeasure μ]
    (v : ℤ × ℕ → Space3 → ℂ)
    (hv : ∀ p, Continuous (v p))
    (b : ℝ) (hb : 0 < b)
    (hgram : ∀ p q,
      (∫ x, conj (v p x) * v q x ∂μ) =
        if p = q then (b : ℂ) else 0) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 μ,
      ∀ (m : ℤ) (i : ℕ),
        U (harmUnit m i) =ᵐ[μ] v (m, i) := by
  classical
  have hdiag (p : ℤ × ℕ) :
      Integrable (fun x => conj (v p x) * v p x) μ := by
    have hnonzero :
        (∫ x, conj (v p x) * v p x ∂μ) ≠ 0 := by
      rw [hgram p p, if_pos rfl]
      exact_mod_cast (ne_of_gt hb)
    by_contra hn
    exact hnonzero (integral_undef hn)
  have hvLp (p : ℤ × ℕ) : MemLp (v p) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (hv p).aestronglyMeasurable).mpr
    simpa only [norm_mul, Complex.norm_conj, ← pow_two] using (hdiag p).norm
  let w : ℤ × ℕ → Lp ℂ 2 μ := fun p => (hvLp p).toLp (v p)
  have hw (p : ℤ × ℕ) : w p =ᵐ[μ] v p :=
    (hvLp p).coeFn_toLp
  have hwgram (p q : ℤ × ℕ) :
      inner ℂ (w p) (w q) = if p = q then (b : ℂ) else 0 := by
    rw [L2.inner_def]
    calc
      (∫ x, inner ℂ (w p x) (w q x) ∂μ) =
          ∫ x, conj (v p x) * v q x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hw p, hw q] with x hp hq
        rw [hp, hq, RCLike.inner_apply']
      _ = _ := hgram p q
  have hroot : (Real.sqrt b : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hb))
  have hroot_sq : (Real.sqrt b : ℂ) ^ 2 = (b : ℂ) := by
    exact_mod_cast (Real.sq_sqrt hb.le)
  let z : ℤ × ℕ → Lp ℂ 2 μ :=
    fun p => (Real.sqrt b : ℂ)⁻¹ • w p
  have hz : Orthonormal ℂ z := by
    apply orthonormal_iff_ite.mpr
    intro p q
    change inner ℂ ((Real.sqrt b : ℂ)⁻¹ • w p)
      ((Real.sqrt b : ℂ)⁻¹ • w q) = _
    rw [inner_smul_left, inner_smul_right, hwgram]
    simp only [map_inv₀, Complex.conj_ofReal]
    by_cases hpq : p = q
    · simp only [if_pos hpq]
      rw [← hroot_sq]
      field_simp [hroot]
    · simp only [if_neg hpq, mul_zero]
  let W : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    hz.orthogonalFamily.linearIsometry
  have hsingle (m : ℤ) (i : ℕ) :
      W (harmUnit m i) = z (m, i) := by
    change hz.orthogonalFamily.linearIsometry
      (lp.single 2 (m, i) (1 : ℂ)) = z (m, i)
    rw [OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul]
  refine ⟨(Real.sqrt b : ℂ) • W.toContinuousLinearMap, ?_⟩
  intro m i
  have hcolumn :
      ((Real.sqrt b : ℂ) • W.toContinuousLinearMap) (harmUnit m i) =
        w (m, i) := by
    change (Real.sqrt b : ℂ) • W (harmUnit m i) = w (m, i)
    rw [hsingle]
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hroot, one_smul]
  rw [hcolumn]
  exact hw (m, i)

/-- The remaining geometric synthesis construction. The prescribed columns
are normalized conjugate harmonics, with no wave-vector parameter involved.
Their orthogonality gives bounded synthesis; totality is not needed. -/
private theorem sphere_scalar_density_synthesis (a : ℝ) (ha : 0 < a) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a),
      ∀ (m : ℤ) (i : ℕ),
        U (harmUnit m i) =ᵐ[sphereArea 0 a]
          fun x => sphere_scalar_density_normalizer a •
            conj (harm m i (a⁻¹ • x)) := by
  letI : IsFiniteMeasure (sphereArea (0 : Space3) a) :=
    isFiniteMeasure_sphereArea 0 a
  obtain ⟨U, hU⟩ := sphere_synthesis_of_positive_gram
    (sphereArea 0 a)
    (sphere_scalar_density_column a)
    (sphere_scalar_density_column_continuous a)
    (sphere_scalar_density_normalizer a)
    (sphere_scalar_density_normalizer_pos a ha)
    (sphere_scalar_density_column_gram a ha)
  refine ⟨U, ?_⟩
  intro m i
  filter_upwards [hU m i] with x hx
  dsimp only [sphere_scalar_density_column] at hx
  exact hx

/-- Normalized conjugate harmonic synthesis has the prescribed amplitudes
on harmonic units. -/
private theorem sphere_scalar_synthesis_units (k a : ℝ) (ha : 0 < a) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a),
      ∀ (m : ℤ) (i : ℕ) (t α : ℝ), 0 < t →
        scalarAmp k (sphereArea 0 a) (U (harmUnit m i)) t α =
          ∫ θ : Metric.sphere (0 : E3) 1,
            conj (harm m i (θ : E3)) *
              planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α)
                (a • (θ : E3)) ∂sphereMeasure := by
  obtain ⟨U, hU⟩ := sphere_scalar_density_synthesis a ha
  refine ⟨U, ?_⟩
  intro m i t α ht
  let f : Space3 → ℂ := fun x =>
    conj (harm m i (a⁻¹ • x)) * planeWave (wv k t α) x
  have hh : Continuous (fun x : Space3 => harm m i (a⁻¹ • x)) :=
    (harm_continuous m i).comp
      ((continuous_const : Continuous (fun _ : Space3 => a⁻¹)).smul continuous_id)
  have hw : Continuous (planeWave (wv k t α)) := by
    unfold planeWave cdot
    fun_prop
  have hf : Continuous f := by
    dsimp only [f]
    exact (continuous_star.comp hh).mul hw
  change (∫ x, planeWave (wv k t α) x * U (harmUnit m i) x
    ∂sphereArea 0 a) = _
  calc
    (∫ x, planeWave (wv k t α) x * U (harmUnit m i) x ∂sphereArea 0 a) =
        ∫ x, sphere_scalar_density_normalizer a • f x ∂sphereArea 0 a := by
      apply integral_congr_ae
      filter_upwards [hU m i] with x hx
      rw [hx]
      dsimp only [f]
      simp only [Algebra.smul_def]
      ring
    _ = ∫ θ : Metric.sphere (0 : Space3) 1,
        f (a • (θ : Space3)) ∂sphereMeasure :=
      sphere_integral_normalized a ha f hf
    _ = _ := by
      dsimp only [f, wv]
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]

/-- The remaining synthesis input contains no assertion about continuity of
mode evaluation. The normalization absorbs the sphere's total area. -/
private theorem sphere_scalar_synthesis_core (k a : ℝ) (ha : 0 < a) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a),
      ∀ t α, 0 < t →
        ∃ A : HarmSeq →L[ℂ] ℂ,
          (∀ c, A c = scalarAmp k (sphereArea 0 a) (U c) t α) ∧
          ∀ (m : ℤ) (i : ℕ),
            A (harmUnit m i) =
              ∫ θ : Metric.sphere (0 : E3) 1,
                conj (harm m i (θ : E3)) *
                  planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α)
                    (a • (θ : E3)) ∂sphereMeasure := by
  obtain ⟨U, hU⟩ := sphere_scalar_synthesis_units k a ha
  refine ⟨U, ?_⟩
  intro t α ht
  obtain ⟨A, hA⟩ := sphere_scalarAmp_functional k a ha t α ht
  refine ⟨A ∘L U, ?_, ?_⟩
  · intro c
    exact hA (U c)
  · intro m i
    change A (U (harmUnit m i)) = _
    rw [hA]
    exact hU m i t α ht

/-- The analytic part of synthesis: normalized conjugate harmonics give a
bounded synthesis map, amplitudes are bounded functionals, and mode evaluation
is a bounded functional. No triangular operator occurs in this statement. -/
private theorem sphere_scalar_synthesis_analytic (k a : ℝ) (ha : 0 < a) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a),
      ∀ t α, 0 < t →
        ∃ A M : HarmSeq →L[ℂ] ℂ,
          (∀ c, A c = scalarAmp k (sphereArea 0 a) (U c) t α) ∧
          (∀ c, M c = modeSum k a c t α) ∧
          ∀ (m : ℤ) (i : ℕ),
            A (harmUnit m i) =
              ∫ θ : Metric.sphere (0 : E3) 1,
                conj (harm m i (θ : E3)) *
                  planeWave (waveVec (√(t ^ 2 + k ^ 2) : ℝ) (t : ℝ) α)
                    (a • (θ : E3)) ∂sphereMeasure := by
  obtain ⟨U, hU⟩ := sphere_scalar_synthesis_core k a ha
  refine ⟨U, ?_⟩
  intro t α ht
  obtain ⟨A, hA, hunit⟩ := hU t α ht
  obtain ⟨M, hM⟩ := sphere_modeSum_functional k a ha t α
  exact ⟨A, M, hA, hM, hunit⟩

/-- Bounded harmonic synthesis realizes the transposed triangular coefficient
operator as the scalar amplitude on the sphere. The synthesis is scaled to
absorb the total area of the sphere. -/
private theorem sphere_scalar_synthesis (k a : ℝ) (ha : 0 < a)
    (N F : HarmSeq →L[ℂ] HarmSeq)
    (hNF : ∀ (c : HarmSeq) (m : ℤ) (j : ℕ),
      HasSum (fun q : ℕ =>
        ((radialFactor (deg m (j + 2 * q)) ((k * a) ^ 2) *
          TEntry k a (deg m (j + 2 * q)) m.natAbs q : ℝ) : ℂ) *
            c (m, j + 2 * q))
        ((c + N c + F c) (m, j))) :
    ∃ U : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a),
      ∀ c t α, 0 < t →
        scalarAmp k (sphereArea 0 a) (U c) t α =
          modeSum k a (c + N c + F c) t α := by
  obtain ⟨U, hU⟩ := sphere_scalar_synthesis_analytic k a ha
  refine ⟨U, ?_⟩
  intro c t α ht
  obtain ⟨A, M, hA, hM, hunit⟩ := hU t α ht
  let P : HarmSeq →L[ℂ] HarmSeq :=
    ContinuousLinearMap.id ℂ HarmSeq + N + F
  have hAP : A = M ∘L P := by
    apply sphere_clm_ext_on_harmUnits
    intro m i
    change A (harmUnit m i) =
      M (harmUnit m i + N (harmUnit m i) + F (harmUnit m i))
    rw [hunit m i, hM]
    exact (sphere_triangular_unit_amplitude k a ha N F hNF m i t α).symm
  calc
    scalarAmp k (sphereArea 0 a) (U c) t α = A c := (hA c).symm
    _ = M (P c) :=
      congrArg (fun T : HarmSeq →L[ℂ] ℂ => T c) hAP
    _ = modeSum k a (c + N c + F c) t α := by
      change M (P c) = modeSum k a (P c) t α
      exact hM (P c)

/-- At the sphere's own radius, scalar synthesis has a bounded right parametrix
up to a finite-dimensional correction. -/
private theorem sphere_scalar_parametrix (k a : ℝ) (ha : 0 < a) :
    ∃ (B₀ : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a))
      (R : HarmSeq →L[ℂ] HarmSeq),
      FiniteDimensional ℂ (LinearMap.range (R : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ c t α, 0 < t →
        scalarAmp k (sphereArea 0 a) (B₀ c) t α =
          modeSum k a (c + R c) t α := by
  obtain ⟨N, F, hN, hF, hNF⟩ := triangular_decomposition k a ha
  obtain ⟨U, hU⟩ := sphere_scalar_synthesis k a ha N F hNF
  have hsmall : ‖-N‖ < 1 := by
    rw [norm_neg]
    linarith
  have hunit : IsUnit (1 + N) := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one hsmall)
  obtain ⟨u, hu⟩ := hunit
  let G : HarmSeq →L[ℂ] HarmSeq := ↑(u⁻¹)
  have hG : (1 + N) * G = 1 := by
    calc
      (1 + N) * G =
          (↑u : HarmSeq →L[ℂ] HarmSeq) * ↑(u⁻¹) :=
        congrArg (fun T : HarmSeq →L[ℂ] HarmSeq => T * G) hu.symm
      _ = ((u * u⁻¹ : (HarmSeq →L[ℂ] HarmSeq)ˣ) :
          HarmSeq →L[ℂ] HarmSeq) := rfl
      _ = 1 := by simp
  have hG_apply (c : HarmSeq) : G c + N (G c) = c := by
    have h := congrArg (fun T : HarmSeq →L[ℂ] HarmSeq => T c) hG
    change G c + N (G c) = c at h
    exact h
  refine ⟨U ∘L G, (ContinuousLinearMap.id ℂ HarmSeq) ∘L F ∘L G,
    sphere_finiteDimensional_range_sandwich
      (ContinuousLinearMap.id ℂ HarmSeq) F G hF, ?_⟩
  intro c t α ht
  change scalarAmp k (sphereArea 0 a) (U (G c)) t α =
    modeSum k a (c + F (G c)) t α
  rw [hU (G c) t α ht, hG_apply c]

/-- The remaining scalar full-aperture construction, with the singleton polarization removed. -/
private theorem sphere_scalar_full (k a : ℝ) (ha : 0 < a)
    (r' r : ℝ) (hr' : 0 < r') (hr'a : r' < a) (har : a < r) :
    ∃ (B : HarmSeq →L[ℂ] Lp ℂ 2 (sphereArea 0 a))
      (F : HarmSeq →L[ℂ] HarmSeq),
      FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)) ∧
      ∀ c t α, 0 < t →
        scalarAmp k (sphereArea 0 a) (B c) t α =
          modeSum k r' c t α + modeSum k r (F c) t α := by
  obtain ⟨B₀, R, hR, hB₀⟩ := sphere_scalar_parametrix k a ha
  obtain ⟨E₁, hE₁⟩ := exists_radius_change k r' a hr' hr'a.le
  obtain ⟨E₂, hE₂⟩ := exists_radius_change k a r ha har.le
  refine ⟨B₀ ∘L E₁, E₂ ∘L R ∘L E₁,
    sphere_finiteDimensional_range_sandwich E₂ R E₁ hR, ?_⟩
  intro c t α ht
  change scalarAmp k (sphereArea 0 a) (B₀ (E₁ c)) t α =
    modeSum k r' c t α + modeSum k r (E₂ (R (E₁ c))) t α
  calc
    scalarAmp k (sphereArea 0 a) (B₀ (E₁ c)) t α =
        modeSum k a (E₁ c + R (E₁ c)) t α := hB₀ (E₁ c) t α ht
    _ = modeSum k a (E₁ c) t α + modeSum k a (R (E₁ c)) t α :=
      modeSum_add k a ha (E₁ c) (R (E₁ c)) t α
    _ = modeSum k r' c t α + modeSum k r (E₂ (R (E₁ c))) t α := by
      rw [← hE₁ c t α, hE₂ (R (E₁ c)) t α]

theorem aperture_sphere_scalar (k a : ℝ) (ha : 0 < a) : IsAperture k a 0 1 (fun _ => scalarAmp k (sphereArea 0 a)) := by
  letI : IsFiniteMeasure (sphereArea (0 : Space3) a) :=
    isFiniteMeasure_sphereArea 0 a
  constructor
  · intro r har s
    obtain ⟨C, hC⟩ :=
      exists_modes_of_density k a r har (lt_trans ha har)
        (sphereArea 0 a) (sphereArea_compl_closedBall a ha)
        (1 : MvPolynomial (Fin 3) ℂ)
    refine ⟨C, ?_⟩
    intro f t α ht
    simpa using hC f t α ht
  · intro r' r hr' hr'a har
    obtain ⟨B, F, hF, hBF⟩ := sphere_scalar_full k a ha r' r hr' hr'a har
    refine ⟨(fun _ => B), (fun _ _ => F), ?_, ?_⟩
    · intro s s'
      exact hF
    · intro s s' c t α ht
      have hss : s = s' := Subsingleton.elim _ _
      simpa [hss] using hBF c t α ht

end MaxwellCapacity
