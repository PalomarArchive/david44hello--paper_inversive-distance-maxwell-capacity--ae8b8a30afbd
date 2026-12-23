/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.InfoCore
public import MaxwellCapacity.Defs

/-! A lower bound for the mutual information of a linear channel with uniform inputs from a cube and real Gaussian noise. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MaxwellCapacity

/-- The uniform law on the cube `[-ε, ε]^n`. -/
noncomputable def cubeLaw (n : ℕ) (ε : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => (ENNReal.ofReal (2 * ε))⁻¹ • volume.restrict (Set.Icc (-ε) ε)

theorem isProbabilityMeasure_cubeLaw (n : ℕ) (ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (cubeLaw n ε) := by
  have hmass : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvolume : volume (Set.Icc (-ε) ε) = ENNReal.ofReal (2 * ε) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have : IsProbabilityMeasure ((ENNReal.ofReal (2 * ε))⁻¹ • volume.restrict (Set.Icc (-ε) ε)) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, hvolume, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hmass ENNReal.ofReal_ne_top
  unfold cubeLaw
  infer_instance

instance (r : ℕ) (σ : ℝ) : IsProbabilityMeasure (realNoise r σ) := by
  unfold realNoise
  infer_instance

private theorem log_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Real.log (gaussianPDFReal m (Real.toNNReal (σ ^ 2)) x) =
      -(Real.log σ + Real.log (2 * Real.pi) / 2) - (x - m) ^ 2 * (2 * σ ^ 2)⁻¹ := by
  have hv : ((Real.toNNReal (σ ^ 2) : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, hv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

private theorem integrable_sq_gaussian (m : ℝ) (v : NNReal) :
    Integrable (fun x => (x - m) ^ 2) (gaussianReal m v) := by
  have h : MemLp (fun x : ℝ => x - m) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const m)
  exact h.integrable_sq

private theorem integral_sq_gaussian (m : ℝ) (v : NNReal) : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = v := by
  have h := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  exact h

private theorem integrable_log_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x => Real.log (gaussianPDFReal m (Real.toNNReal (σ ^ 2)) x))
      (gaussianReal m (Real.toNNReal (σ ^ 2))) := by
  simp only [log_gaussianPDFReal m hσ]
  exact (integrable_const _).sub ((integrable_sq_gaussian m _).mul_const _)

private theorem integral_log_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, Real.log (gaussianPDFReal m (Real.toNNReal (σ ^ 2)) x) ∂(gaussianReal m (Real.toNNReal (σ ^ 2))) =
      -(Real.log σ + Real.log (2 * Real.pi * Real.exp 1) / 2) := by
  have hv : ((Real.toNNReal (σ ^ 2) : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  simp only [log_gaussianPDFReal m hσ]
  rw [integral_sub (integrable_const _) ((integrable_sq_gaussian m _).mul_const _), integral_mul_const,
    integral_sq_gaussian, hv, integral_const, probReal_univ, one_smul,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

private theorem realNoise_map_add (r : ℕ) (m : Fin r → ℝ) (σ : ℝ) :
    ((realNoise r σ).map fun z => m + z) = Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (σ ^ 2)) := by
  have h (i : Fin r) : (gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x => m i + x) =
      gaussianReal (m i) (Real.toNNReal (σ ^ 2)) := by
    rw [gaussianReal_map_const_add, zero_add]
  have hs (i : Fin r) : SigmaFinite ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x => m i + x)) := by
    rw [h i]
    infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
    (f := fun i x => m i + x) (fun i => (measurable_const_add (m i)).aemeasurable)
  simp only [h] at h2
  exact h2

/-- The variational inequality: a lower bound for the divergence from a test function `f`. -/
private theorem integral_sub_log_le_klDiv {X : Type*} [MeasurableSpace X] (N R : Measure X) [IsProbabilityMeasure N]
    [IsProbabilityMeasure R] (f : X → ℝ) (hfN : Integrable f N) (hfR : Integrable (fun x => Real.exp (f x)) R) :
    ENNReal.ofReal (∫ x, f x ∂N - Real.log (∫ x, Real.exp (f x) ∂R)) ≤ klDiv N R := by
  by_cases htop : klDiv N R = ∞
  · rw [htop]
    exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 htop
  have := isProbabilityMeasure_tilted hfR
  have h1 := integral_llr_add_sub_measure_univ_nonneg (hac.trans (absolutelyContinuous_tilted hfR))
    (integrable_llr_tilted_right hac hfN hint hfR)
  rw [integral_llr_tilted_right hac hfN hfR hint, probReal_univ, probReal_univ] at h1
  rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The divergence of a shifted Gaussian law from a law with bounded density: at least minus the entropy minus the logarithm of the
bound. -/
theorem le_klDiv_of_le_volume (r : ℕ) (m : Fin r → ℝ) (σ : ℝ) (hσ : 0 < σ) (R : Measure (Fin r → ℝ)) [IsProbabilityMeasure R]
    (D : ℝ) (hD : 0 < D) (hR : R ≤ ENNReal.ofReal D • volume) :
    ENNReal.ofReal (-Real.log D - r * (Real.log σ + Real.log (2 * Real.pi * Real.exp 1) / 2)) ≤
      klDiv ((realNoise r σ).map fun z => m + z) R := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  rw [realNoise_map_add]
  have hexp : (fun y : Fin r → ℝ => Real.exp (∑ i, Real.log (gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i)))) =
      fun y => ∏ i, gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i) := by
    funext y
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (gaussianPDFReal_pos _ _ _ hv)
  have hvol : Integrable (fun y : Fin r → ℝ => ∏ i, gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i)) volume :=
    Integrable.fintype_prod fun i => integrable_gaussianPDFReal (m i) _
  have hone : ∫ y : Fin r → ℝ, ∏ i, gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod fun i => gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2))]
    exact Finset.prod_eq_one fun i _ => integral_gaussianPDFReal_eq_one (m i) hv
  have hDvol := hvol.smul_measure (ENNReal.ofReal_ne_top (r := D))
  have hfR : Integrable (fun y : Fin r → ℝ =>
      Real.exp (∑ i, Real.log (gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i)))) R := by
    rw [hexp]
    exact hDvol.mono_measure hR
  have hZ : ∫ y, Real.exp (∑ i, Real.log (gaussianPDFReal (m i) (Real.toNNReal (σ ^ 2)) (y i))) ∂R ≤ D := by
    rw [hexp]
    refine (integral_mono_measure hR (Filter.Eventually.of_forall fun y =>
      Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _) hDvol).trans ?_
    rw [integral_smul_measure, hone, ENNReal.toReal_ofReal hD.le, smul_eq_mul, mul_one]
  have hZpos := integral_exp_pos hfR
  have hfi (i : Fin r) := integrable_comp_eval (μ := fun i => gaussianReal (m i) (Real.toNNReal (σ ^ 2)))
    (integrable_log_gaussianPDFReal (m i) hσ)
  have hfN := integrable_finsetSum Finset.univ fun i _ => hfi i
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (integral_sub_log_le_klDiv _ R _ hfN hfR)
  have hint (i : Fin r) := integral_comp_eval (μ := fun i => gaussianReal (m i) (Real.toNNReal (σ ^ 2)))
    (integrable_log_gaussianPDFReal (m i) hσ).aestronglyMeasurable
  rw [integral_finsetSum _ fun i _ => hfi i]
  simp only [hint, integral_log_gaussianPDFReal _ hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := Real.log_le_log hZpos hZ
  linarith

/-- The uniform law on the interval `[-ε, ε]`. -/
private noncomputable def edgeLaw (ε : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * ε))⁻¹ • volume.restrict (Set.Icc (-ε) ε)

private theorem isProbabilityMeasure_edgeLaw (ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (edgeLaw ε) := by
  constructor
  rw [edgeLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show ε - -ε = 2 * ε by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

private theorem pi_edgeLaw_le (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi fun _ : Fin r => edgeLaw ε) ≤ ((ENNReal.ofReal (2 * ε))⁻¹ ^ r) • volume := by
  have := isProbabilityMeasure_edgeLaw ε hε
  have h : (Measure.pi fun _ : Fin r => edgeLaw ε) =
      ((ENNReal.ofReal (2 * ε))⁻¹ ^ r) • volume.restrict (Set.univ.pi fun _ : Fin r => Set.Icc (-ε) ε) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [volume_pi, Measure.restrict_pi_pi, Measure.smul_apply, Measure.pi_pi]
    simp only [edgeLaw, Measure.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h]
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

/-- Splitting of the coordinates into two groups. -/
private theorem measurePreserving_split {r n : ℕ} {K : Type*} [Fintype K] (μ : Measure ℝ) [SigmaFinite μ]
    (e : Fin r ⊕ K ≃ Fin n) :
    MeasurePreserving (fun p : (Fin r → ℝ) × (K → ℝ) => fun j => Sum.elim p.1 p.2 (e.symm j))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ : Fin r ⊕ K => μ)
  convert h using 1
  funext p j
  obtain ⟨s, rfl⟩ := e.surjective j
  rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  cases s <;> rfl

private theorem mulVec_split {r n : ℕ} {K : Type*} [Fintype K] (A : Matrix (Fin r) (Fin n) ℝ) (e : Fin r ⊕ K ≃ Fin n)
    (x : Fin r → ℝ) (y : K → ℝ) :
    A.mulVec (fun j => Sum.elim x y (e.symm j)) =
      (A.submatrix id (e ∘ Sum.inl)).mulVec x + (A.submatrix id (e ∘ Sum.inr)).mulVec y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp

private theorem volume_affine_preimage {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (hB : B.det ≠ 0) (w : Fin r → ℝ)
    {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    volume {x : Fin r → ℝ | w + B.mulVec x ∈ E} = ENNReal.ofReal |B.det|⁻¹ * volume E := by
  have hw : MeasurableSet ((fun h => w + h) ⁻¹' E) := measurable_const_add w hE
  have hl : Measurable (Matrix.toLin' B) := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
  have h := congrArg (fun μ : Measure (Fin r → ℝ) => μ ((fun h => w + h) ⁻¹' E))
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hB)
  simp only [Measure.map_apply hl hw, Measure.smul_apply, measure_preimage_add, smul_eq_mul, abs_inv] at h
  exact h

/-- The image of the cube law under an affine map has a bounded density, with the coordinates split by `e`. -/
private theorem cube_affine_le {r n : ℕ} {K : Type*} [Fintype K] (A : Matrix (Fin r) (Fin n) ℝ) (e : Fin r ⊕ K ≃ Fin n)
    (hB : (A.submatrix id (e ∘ Sum.inl)).det ≠ 0) (ε : ℝ) (hε : 0 < ε) (w : Fin r → ℝ) {E : Set (Fin r → ℝ)}
    (hE : MeasurableSet E) :
    cubeLaw n ε {c | w + A.mulVec c ∈ E} ≤
      ENNReal.ofReal (((2 * ε) ^ r * |(A.submatrix id (e ∘ Sum.inl)).det|)⁻¹) * volume E := by
  have := isProbabilityMeasure_edgeLaw ε hε
  have hm : Measurable fun c : Fin n → ℝ => w + A.mulVec c := by
    change Measurable fun c : Fin n → ℝ => fun i : Fin r => w i + ∑ j : Fin n, A i j * c j
    fun_prop
  have hS : MeasurableSet {c : Fin n → ℝ | w + A.mulVec c ∈ E} := hm hE
  have hsplit := measurePreserving_split (edgeLaw ε) e
  have hcube : cubeLaw n ε = Measure.pi fun _ => edgeLaw ε := rfl
  have hconst : (ENNReal.ofReal (2 * ε))⁻¹ ^ r * (ENNReal.ofReal |(A.submatrix id (e ∘ Sum.inl)).det|⁻¹ * volume E) =
      ENNReal.ofReal (((2 * ε) ^ r * |(A.submatrix id (e ∘ Sum.inl)).det|)⁻¹) * volume E := by
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), inv_pow, ← mul_inv]
  rw [hcube, ← hsplit.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (hsplit.measurable hS), ← hconst]
  refine (lintegral_mono fun y => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hset : (fun x : Fin r → ℝ => (x, y)) ⁻¹' ((fun p : (Fin r → ℝ) × (K → ℝ) => fun j =>
      Sum.elim p.1 p.2 (e.symm j)) ⁻¹' {c : Fin n → ℝ | w + A.mulVec c ∈ E}) =
      {x | (w + (A.submatrix id (e ∘ Sum.inr)).mulVec y) + (A.submatrix id (e ∘ Sum.inl)).mulVec x ∈ E} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [mulVec_split, add_assoc, add_comm ((A.submatrix id (e ∘ Sum.inr)).mulVec y)]
  rw [hset]
  refine (pi_edgeLaw_le r ε hε _).trans_eq ?_
  rw [Measure.smul_apply, smul_eq_mul, volume_affine_preimage _ hB _ hE]

/-- The same bound for a choice `T` of `r` columns. -/
private theorem cube_affine_le_embedding {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (T : Fin r ↪ Fin n)
    (hT : (A.submatrix id T).det ≠ 0) (ε : ℝ) (hε : 0 < ε) (w : Fin r → ℝ) {E : Set (Fin r → ℝ)}
    (hE : MeasurableSet E) :
    cubeLaw n ε {c | w + A.mulVec c ∈ E} ≤
      ENNReal.ofReal (((2 * ε) ^ r * |(A.submatrix id T).det|)⁻¹) * volume E := by
  classical
  let e : Fin r ⊕ ((Set.range T)ᶜ : Set (Fin n)) ≃ Fin n :=
    ((Equiv.ofInjective T T.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range T))
  have he : (e ∘ Sum.inl : Fin r → Fin n) = T := by
    funext i
    rfl
  have h := cube_affine_le A e (by rw [he]; exact hT) ε hε w hE
  rwa [he] at h

/-- The output of the channel has a bounded density. -/
theorem output_le_volume (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ) (T : Fin r ↪ Fin n)
    (hT : (A.submatrix id T).det ≠ 0) (ε σ : ℝ) (hε : 0 < ε) :
    (noisyLaw (realNoise r σ) (cubeLaw n ε) fun c => b + A.mulVec c).snd ≤
      ENNReal.ofReal (((2 * ε) ^ r * |(A.submatrix id T).det|)⁻¹) • volume := by
  have := isProbabilityMeasure_cubeLaw n ε hε
  have hm : Measurable fun c : Fin n → ℝ => b + A.mulVec c := by
    change Measurable fun c : Fin n → ℝ => fun i : Fin r => b i + ∑ j : Fin n, A i j * c j
    fun_prop
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.snd_apply hE, noisyLaw, Measure.map_apply (measurable_noisy hm) (measurable_snd hE),
    Measure.prod_apply_symm ((measurable_noisy hm) (measurable_snd hE)), Measure.smul_apply, smul_eq_mul]
  refine (lintegral_mono fun z => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hset : (fun c : Fin n → ℝ => (c, z)) ⁻¹' ((fun q : (Fin n → ℝ) × (Fin r → ℝ) =>
      (q.1, b + A.mulVec q.1 + q.2)) ⁻¹' (Prod.snd ⁻¹' E)) = {c | (b + z) + A.mulVec c ∈ E} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [add_right_comm]
  rw [hset]
  exact cube_affine_le_embedding A T hT ε hε (b + z) hE

/-- The information is at least the logarithm of the volume of the image, for any choice of `r` columns. -/
theorem le_mutualInfo_cube (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ) (T : Fin r ↪ Fin n)
    (hT : (A.submatrix id T).det ≠ 0) (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) :
    ENNReal.ofReal (Real.log |(A.submatrix id T).det| +
        r * (Real.log (2 * ε) - Real.log σ - Real.log (2 * Real.pi * Real.exp 1) / 2)) ≤
      mutualInfo (realChannelLaw (cubeLaw n ε) (fun c => b + A.mulVec c) σ) := by
  have := isProbabilityMeasure_cubeLaw n ε hε
  have hm : Measurable fun c : Fin n → ℝ => b + A.mulVec c := by
    change Measurable fun c : Fin n → ℝ => fun i : Fin r => b i + ∑ j : Fin n, A i j * c j
    fun_prop
  have hp := isProbabilityMeasure_noisyLaw (ν := realNoise r σ) (π := cubeLaw n ε) hm
  have hd : 0 < |(A.submatrix id T).det| := abs_pos.2 hT
  have hD : 0 < ((2 * ε) ^ r * |(A.submatrix id T).det|)⁻¹ := by positivity
  have h := info_eq_lintegral (ν := realNoise r σ) (π := cubeLaw n ε) hm
  calc _ = ∫⁻ _, ENNReal.ofReal (Real.log |(A.submatrix id T).det| +
        r * (Real.log (2 * ε) - Real.log σ - Real.log (2 * Real.pi * Real.exp 1) / 2)) ∂(cubeLaw n ε) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        refine lintegral_mono fun c => ?_
        refine le_trans (le_of_eq ?_) (le_klDiv_of_le_volume r (b + A.mulVec c) σ hσ _ _ hD (output_le_volume r n A b T hT ε σ hε))
        congr 1
        rw [Real.log_inv, Real.log_mul (by positivity) hd.ne', Real.log_pow]
        ring
    _ = _ := h.symm

/-- Data processing: a channel that sees the input `c` only through `g c`. -/
theorem mutualInfo_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {r : ℕ} (π : Measure X)
    [IsProbabilityMeasure π] (g : X → Y) (hg : Measurable g) (a : Y → Fin r → ℝ) (ha : Measurable a) (σ : ℝ) :
    mutualInfo (realChannelLaw π (fun c => a (g c)) σ) ≤ mutualInfo (realChannelLaw (π.map g) a σ) := by
  have := isProbabilityMeasure_map' (π := π) hg
  have h1 := info_eq_info_signal (ν := realNoise r σ) (π := π) (ha.comp hg)
  have h2 := info_eq_info_signal (ν := realNoise r σ) (π := π.map g) ha
  rw [Measure.map_map ha hg] at h2
  exact le_of_eq (h1.trans h2.symm)

end MaxwellCapacity
