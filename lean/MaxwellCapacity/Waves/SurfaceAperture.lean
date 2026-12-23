/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.BallAperture
public import MaxwellCapacity.Waves.Tangential

/-! Surface currents on a sphere, all of them and the tangential ones, are full apertures. -/

@[expose] public section

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

/-! ### Finite sums of modes -/

private lemma modeSum_zero' (k r : ℝ) (t α : ℝ) : modeSum k r 0 t α = 0 := by
  have h := modeSum_smul k r 0 0 t α
  rwa [zero_smul, zero_mul] at h

private lemma modeSum_sum (k r : ℝ) (hr : 0 < r) {ι : Type*} (S : Finset ι) (c : ι → HarmSeq) (t α : ℝ) :
    modeSum k r (∑ j ∈ S, c j) t α = ∑ j ∈ S, modeSum k r (c j) t α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modeSum_zero']
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, modeSum_add k r hr, ih]

private lemma modeSum_sub' (k r : ℝ) (hr : 0 < r) (c c' : HarmSeq) (t α : ℝ) :
    modeSum k r (c - c') t α = modeSum k r c t α - modeSum k r c' t α := by
  have h : c - c' = c + (-1 : ℂ) • c' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, modeSum_add k r hr, modeSum_smul]
  ring

private lemma finiteDimensional_range_add_sum {n : ℕ} (F : HarmSeq →L[ℂ] HarmSeq)
    (hF : FiniteDimensional ℂ (LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq)))
    (m : Fin n → HarmSeq →L[ℂ] ℂ) (z : Fin n → HarmSeq) :
    FiniteDimensional ℂ (LinearMap.range ((F + ∑ j, (m j).smulRight (z j) : HarmSeq →L[ℂ] HarmSeq) : HarmSeq →ₗ[ℂ] HarmSeq)) := by
  haveI := hF
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range z)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
  refine Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range (F : HarmSeq →ₗ[ℂ] HarmSeq) ⊔ Submodule.span ℂ (Set.range z)) ?_
  rintro _ ⟨c, rfl⟩
  have h : (F + ∑ j, (m j).smulRight (z j) : HarmSeq →L[ℂ] HarmSeq) c = F c + ∑ j, m j c • z j := by
    simp
  change (F + ∑ j, (m j).smulRight (z j) : HarmSeq →L[ℂ] HarmSeq) c ∈ _
  rw [h]
  refine Submodule.add_mem_sup ⟨c, rfl⟩ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨j, rfl⟩

/-- A bounded map that keeps the amplitudes of an aperture up to finitely many mode sums carries the full aperture over. -/
theorem IsAperture.transfer {X' : Type*} [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] (k a : ℝ) (e p : ℕ) (ha : 0 < a)
    (φ' : Fin p → X' → ℝ → ℝ → ℂ)
    (hmodes : ∀ r, a < r → ∀ s, ∃ C : X' →L[ℂ] HarmSeq, ∀ x t α, 0 < t → φ' s x t α = modeSum k r (C x) t α)
    (h : ∀ a₁, 0 < a₁ → a₁ < a → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
      (φ : Fin p → X → ℝ → ℝ → ℂ) (_ : IsAperture k a₁ e p φ) (R : X →L[ℂ] X') (n : ℕ) (l : Fin n → X →L[ℂ] ℂ),
      ∀ r, a < r → ∃ z : Fin p → Fin n → HarmSeq, ∀ s x t α, 0 < t →
        φ' s (R x) t α = φ s x t α + ∑ j, l j x * modeSum k r (z s j) t α) :
    IsAperture k a e p φ' := by
  refine ⟨hmodes, ?_⟩
  intro r' r hr' hr'a har
  have hr : 0 < r := ha.trans har
  obtain ⟨a₁, h1, h2⟩ := exists_between hr'a
  obtain ⟨X, iX, iX', φ, hφ, R, n, l, hl⟩ := h a₁ (hr'.trans h1) h2
  obtain ⟨z, hz⟩ := hl r har
  obtain ⟨B, F, hF, hBF⟩ := hφ.full r' r hr' h1 (h2.trans har)
  refine ⟨fun s => R ∘L B s, fun s s' => F s s' + ∑ j, (l j ∘L B s').smulRight (z s j), ?_, ?_⟩
  · intro s s'
    exact finiteDimensional_range_add_sum (F s s') (hF s s') (fun j => l j ∘L B s') (z s)
  · intro s s' c t α ht
    have h3 : (F s s' + ∑ j, (l j ∘L B s').smulRight (z s j) : HarmSeq →L[ℂ] HarmSeq) c =
        F s s' c + ∑ j, l j (B s' c) • z s j := by
      simp
    rw [h3, modeSum_add k r hr, modeSum_sum k r hr, ContinuousLinearMap.comp_apply, hz s _ t α ht, hBF s s' c t α ht]
    simp only [modeSum_smul]
    ring

/-! ### Conjugation and transposes -/

/-- Componentwise conjugation. -/
private noncomputable def conjVec : Vec3 →L⋆[ℂ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun i => conj (v i)
      map_add' := by intro u v; ext i; simp
      map_smul' := by intro z v; ext i; simp } 1 (by
        intro v
        simp [EuclideanSpace.norm_eq])

private lemma conjVec_apply (v : Vec3) (i : Fin 3) : conjVec v i = conj (v i) := rfl

private noncomputable def conjLp (μ : Measure Space3) : Lp Vec3 2 μ →L⋆[ℂ] Lp Vec3 2 μ := conjVec.compLpL 2 μ

variable {μ ν : Measure Space3}

private lemma conjLp_ae (f : Lp Vec3 2 μ) : ∀ᵐ x ∂μ, ∀ i, conjLp μ f x i = conj (f x i) := by
  filter_upwards [conjVec.coeFn_compLpL (p := 2) (μ := μ) f] with x hx i
  unfold conjLp
  rw [hx, conjVec_apply]

private lemma conjLp_conjLp (f : Lp Vec3 2 μ) : conjLp μ (conjLp μ f) = f := by
  apply Lp.ext
  filter_upwards [conjLp_ae f, conjLp_ae (conjLp μ f)] with x h1 h2
  ext i
  rw [h2, h1, Complex.conj_conj]

private lemma inner_conjLp (f g : Lp Vec3 2 μ) : ⟪conjLp μ f, g⟫_ℂ = bilin f g := by
  rw [L2.inner_def, bilin]
  refine integral_congr_ae ?_
  filter_upwards [conjLp_ae f] with x hx
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, hx, Complex.conj_conj, mul_comm]

private lemma bilin_comm (f g : Lp Vec3 2 μ) : bilin f g = bilin g f := by
  unfold bilin
  simp only [mul_comm]

/-- The transpose without complex conjugation. -/
private noncomputable def transp (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν) : Lp Vec3 2 ν →L[ℂ] Lp Vec3 2 μ :=
  (conjLp μ).comp ((ContinuousLinearMap.adjoint T).comp (conjLp ν))

private lemma transp_apply (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν) (J : Lp Vec3 2 ν) :
    transp T J = conjLp μ (ContinuousLinearMap.adjoint T (conjLp ν J)) := rfl

private lemma bilin_transp (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν) (J : Lp Vec3 2 ν) (F : Lp Vec3 2 μ) :
    bilin (transp T J) F = bilin J (T F) := by
  rw [← inner_conjLp, transp_apply, conjLp_conjLp, ContinuousLinearMap.adjoint_inner_left, inner_conjLp]

/-! ### Wave fields -/

private lemma continuous_planeWave (w : Fin 3 → ℂ) : Continuous (planeWave w) := by
  unfold planeWave cdot
  fun_prop

private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {a : ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (g : Space3 → E) (hg : Continuous g) : MemLp g 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) a).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  have h : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Space3) a := hμ
  filter_upwards [h] with x hx using hC x hx

private lemma exists_waveField {a : ℝ} [IsFiniteMeasure μ] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (p w : Fin 3 → ℂ) :
    ∃ F : Lp Vec3 2 μ, IsWaveField p w F := by
  have hc : Continuous fun x : Space3 => (WithLp.toLp 2 fun i => p i * planeWave w x : Vec3) := by
    have := continuous_planeWave w
    fun_prop
  exact ⟨(memLp_of_continuous hμ _ hc).toLp _, MemLp.coeFn_toLp _⟩

private lemma exists_scalarWave {a : ℝ} [IsFiniteMeasure μ] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (w : Fin 3 → ℂ) :
    ∃ F : Lp ℂ 2 μ, F =ᵐ[μ] planeWave w :=
  ⟨(memLp_of_continuous hμ _ (continuous_planeWave w)).toLp _, MemLp.coeFn_toLp _⟩

private lemma memLp_comp (f : Lp Vec3 2 μ) (i : Fin 3) : MemLp (fun x => f x i) 2 μ :=
  (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).comp_memLp' (Lp.memLp f)

/-- The amplitude is the bilinear product with the polarized wave. -/
private lemma polAmp_eq_bilin (k : ℝ) (s : Fin 2) (t α : ℝ) (f F : Lp Vec3 2 μ)
    (hF : IsWaveField (pol k s (wv k t α)) (wv k t α) F) : polAmp k μ s f t α = bilin f F := by
  unfold polAmp bilin fieldAmp
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x => f x i * F x i) μ := fun i _ =>
    (memLp_comp f i).integrable_mul (memLp_comp F i)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF] with x hx
  rw [hx]
  ring

private lemma wv_cone (k t α : ℝ) : ∑ i, wv k t α i ^ 2 = -(k : ℂ) ^ 2 := by
  have h1 : (((√(t ^ 2 + k ^ 2) : ℝ) : ℂ)) ^ 2 = (t : ℂ) ^ 2 + (k : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have h2 : ((Real.sin α : ℝ) : ℂ) ^ 2 + ((Real.cos α : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  have h3 : ∑ i, wv k t α i ^ 2 = I ^ 2 * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 *
      (((Real.sin α : ℝ) : ℂ) ^ 2 + ((Real.cos α : ℝ) : ℂ) ^ 2) + (t : ℂ) ^ 2 := by
    rw [Fin.sum_univ_three]
    change (I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * ((Real.cos α : ℝ) : ℂ)) ^ 2 +
      (I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * ((Real.sin α : ℝ) : ℂ)) ^ 2 + (t : ℂ) ^ 2 = _
    ring
  rw [h3, h2, h1, I_sq]
  ring

private lemma pol_orth (k : ℝ) (s : Fin 2) (w : Fin 3 → ℂ) : ∑ i, pol k s w i * w i = 0 := by
  rw [Fin.sum_univ_three]
  unfold pol
  split_ifs
  · change w 1 * w 0 + -w 0 * w 1 + 0 * w 2 = 0
    ring
  · change w 2 * w 0 / k * w 0 + w 2 * w 1 / k * w 1 + -(w 0 ^ 2 + w 1 ^ 2) / k * w 2 = 0
    ring

/-! ### The amplitudes of a transposed current -/

private lemma isFiniteMeasure_ballVol_local (b : ℝ) : IsFiniteMeasure (ballVol 0 b) :=
  isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne

private lemma ballVol_compl (b : ℝ) : ballVol 0 b (Metric.closedBall 0 b)ᶜ = 0 := by
  unfold ballVol
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
  simp

/-- Expansion of the bilinear product with an element of a finite-dimensional space. -/
private lemma bilin_expand (Z : Submodule ℂ (Lp Vec3 2 ν)) [FiniteDimensional ℂ Z] (J D : Lp Vec3 2 ν) (hD : D ∈ Z) :
    bilin J D = ∑ j, bilin J (stdOrthonormalBasis ℂ Z j : Lp Vec3 2 ν) * ⟪(stdOrthonormalBasis ℂ Z j : Lp Vec3 2 ν), D⟫_ℂ := by
  have h := congrArg (Subtype.val) ((stdOrthonormalBasis ℂ Z).sum_repr' ⟨D, hD⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  simp only [Submodule.coe_smul, Submodule.coe_inner] at h
  rw [← inner_conjLp]
  conv_lhs => rw [← h]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_conjLp, mul_comm]

private lemma exists_transfer_data (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hba : b < a)
    (T : Lp Vec3 2 (sphereArea 0 a) →L[ℂ] Lp Vec3 2 (ballVol 0 b)) (Z : Submodule ℂ (Lp Vec3 2 (ballVol 0 b)))
    (hZ : FiniteDimensional ℂ Z)
    (hT : ∀ (s : Fin 2) (t α : ℝ) (F : Lp Vec3 2 (sphereArea 0 a)) (G : Lp Vec3 2 (ballVol 0 b)),
      IsWaveField (pol k s (wv k t α)) (wv k t α) F → IsWaveField (pol k s (wv k t α)) (wv k t α) G → G - T F ∈ Z) :
    ∃ (n : ℕ) (l : Fin n → Lp Vec3 2 (ballVol 0 b) →L[ℂ] ℂ), ∀ r, a < r → ∃ z : Fin 2 → Fin n → HarmSeq,
      ∀ s J t α, 0 < t → polAmp k (sphereArea 0 a) s (transp T J) t α =
        polAmp k (ballVol 0 b) s J t α + ∑ j, l j J * modeSum k r (z s j) t α := by
  haveI := isFiniteMeasure_sphereArea 0 a
  haveI := isFiniteMeasure_ballVol_local b
  have hμ := sphereArea_compl_closedBall a ha
  have hν := ballVol_compl b
  set u : Fin (Module.finrank ℂ Z) → Lp Vec3 2 (ballVol 0 b) := fun j => (stdOrthonormalBasis ℂ Z j : Lp Vec3 2 (ballVol 0 b))
    with hu
  refine ⟨Module.finrank ℂ Z, fun j => -innerSL ℂ (conjLp _ (u j)), fun r har => ?_⟩
  have hr : 0 < r := ha.trans har
  choose Cμ hCμ using exists_modes_of_current k a r hk har hr (sphereArea 0 a) hμ
  choose Cν hCν using exists_modes_of_current k b r hk (hba.trans har) hr (ballVol 0 b) hν
  refine ⟨fun s j => Cν s (conjLp _ (u j)) - Cμ s (transp T (conjLp _ (u j))), fun s J t α ht => ?_⟩
  obtain ⟨F, hF⟩ := exists_waveField hμ (pol k s (wv k t α)) (wv k t α)
  obtain ⟨G, hG⟩ := exists_waveField hν (pol k s (wv k t α)) (wv k t α)
  have hsub : ∀ J' : Lp Vec3 2 (ballVol 0 b), bilin J' (G - T F) = bilin J' G - bilin J' (T F) := fun J' => by
    rw [← inner_conjLp, inner_sub_right, inner_conjLp, inner_conjLp]
  have hz : ∀ j, modeSum k r (Cν s (conjLp _ (u j)) - Cμ s (transp T (conjLp _ (u j)))) t α = ⟪u j, G - T F⟫_ℂ := fun j => by
    rw [modeSum_sub' k r hr, ← hCν s _ t α ht, ← hCμ s _ t α ht, polAmp_eq_bilin k s t α _ F hF, polAmp_eq_bilin k s t α _ G hG,
      bilin_transp, ← hsub, ← inner_conjLp, conjLp_conjLp]
  have hl : ∀ j, (-innerSL ℂ (conjLp _ (u j)) : Lp Vec3 2 (ballVol 0 b) →L[ℂ] ℂ) J = -bilin J (u j) := fun j => by
    rw [ContinuousLinearMap.neg_apply, innerSL_apply_apply, inner_conjLp, bilin_comm]
  have hexp := bilin_expand Z J (G - T F) (hT s t α F G hF hG)
  simp only [hz, hl, neg_mul, Finset.sum_neg_distrib]
  rw [polAmp_eq_bilin k s t α _ F hF, polAmp_eq_bilin k s t α _ G hG, bilin_transp, ← hexp, hsub]
  ring

/-! ### All currents on the sphere -/

/-- The inclusion of one component. -/
private noncomputable def injVec (i : Fin 3) : ℂ →L[ℂ] Vec3 := ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i 1)

private lemma injVec_apply (i j : Fin 3) (z : ℂ) : injVec i z j = if j = i then z else 0 := by
  simp [injVec, Pi.single_apply]

private noncomputable def injLp (μ : Measure Space3) (i : Fin 3) : Lp ℂ 2 μ →L[ℂ] Lp Vec3 2 μ := (injVec i).compLpL 2 μ

private noncomputable def projLp (μ : Measure Space3) (i : Fin 3) : Lp Vec3 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).compLpL 2 μ

private lemma projLp_ae (i : Fin 3) (f : Lp Vec3 2 μ) : ∀ᵐ x ∂μ, projLp μ i f x = f x i := by
  filter_upwards [(EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := μ) f] with x hx
  unfold projLp
  rw [hx]
  rfl

private lemma projLp_wave (i : Fin 3) (p w : Fin 3 → ℂ) (F : Lp Vec3 2 μ) (hF : IsWaveField p w F) (E : Lp ℂ 2 μ)
    (hE : E =ᵐ[μ] planeWave w) : projLp μ i F = p i • E := by
  apply Lp.ext
  filter_upwards [projLp_ae i F, hF, hE, Lp.coeFn_smul (p i) E] with x h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, smul_eq_mul]

private lemma injLp_ae (i : Fin 3) (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, injLp μ i f x = injVec i (f x) := by
  filter_upwards [(injVec i).coeFn_compLpL (p := 2) (μ := μ) f] with x hx
  unfold injLp
  rw [hx]

private lemma sum_injLp_projLp (f : Lp Vec3 2 μ) : ∑ i, injLp μ i (projLp μ i f) = f := by
  rw [Fin.sum_univ_three]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (injLp μ 0 (projLp μ 0 f) + injLp μ 1 (projLp μ 1 f)) (injLp μ 2 (projLp μ 2 f)),
    Lp.coeFn_add (injLp μ 0 (projLp μ 0 f)) (injLp μ 1 (projLp μ 1 f)), injLp_ae 0 (projLp μ 0 f), injLp_ae 1 (projLp μ 1 f),
    injLp_ae 2 (projLp μ 2 f), projLp_ae 0 f, projLp_ae 1 f, projLp_ae 2 f] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, h6, h7, h8]
  ext j
  simp only [PiLp.add_apply, injVec_apply]
  fin_cases j <;> simp

/-- The recovery of scalar waves in each component. -/
private lemma exists_recovery_vec (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    ∃ (T : Lp Vec3 2 (sphereArea 0 a) →L[ℂ] Lp Vec3 2 (ballVol 0 b)) (Z : Submodule ℂ (Lp Vec3 2 (ballVol 0 b))),
      FiniteDimensional ℂ Z ∧
      ∀ (p w : Fin 3 → ℂ) (F : Lp Vec3 2 (sphereArea 0 a)) (G : Lp Vec3 2 (ballVol 0 b)),
        ∑ i, w i ^ 2 = -(k : ℂ) ^ 2 → IsWaveField p w F → IsWaveField p w G → G - T F ∈ Z := by
  haveI := isFiniteMeasure_sphereArea 0 a
  haveI := isFiniteMeasure_ballVol_local b
  obtain ⟨L, Z, hZ, hL⟩ := exists_recovery_scalar k a b hb hba
  haveI := hZ
  refine ⟨∑ i, injLp _ i ∘L L ∘L projLp _ i, ⨆ i : Fin 3, Z.map (injLp (ballVol 0 b) i : Lp ℂ 2 (ballVol 0 b) →ₗ[ℂ] _),
    inferInstance, ?_⟩
  intro p w F G hw hF hG
  obtain ⟨E, hE⟩ := exists_scalarWave (sphereArea_compl_closedBall a ha) w
  obtain ⟨E', hE'⟩ := exists_scalarWave (ballVol_compl b) w
  have h1 : G - (∑ i, injLp _ i ∘L L ∘L projLp _ i : Lp Vec3 2 (sphereArea 0 a) →L[ℂ] Lp Vec3 2 (ballVol 0 b)) F =
      ∑ i, injLp _ i (p i • (E' - L E)) := by
    conv_lhs => rw [← sum_injLp_projLp G]
    rw [ContinuousLinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projLp_wave i p w F hF E hE,
      projLp_wave i p w G hG E' hE', ← map_sub, map_smul, smul_sub]
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.mem_iSup_of_mem i ⟨p i • (E' - L E), Z.smul_mem _ (hL w E E' hw hE hE'), rfl⟩

theorem aperture_sphere_maxwell (k a : ℝ) (hk : 0 < k) (ha : 0 < a) : IsAperture k a 1 2 (polAmp k (sphereArea 0 a)) := by
  haveI := isFiniteMeasure_sphereArea 0 a
  refine IsAperture.transfer k a 1 2 ha _ (fun r har s => ?_) fun b hb hba => ?_
  · exact exists_modes_of_current k a r hk har (ha.trans har) _ (sphereArea_compl_closedBall a ha) s
  · obtain ⟨T, Z, hZ, hT⟩ := exists_recovery_vec k a b ha hb hba
    obtain ⟨n, l, hl⟩ := exists_transfer_data k a b hk ha hba T Z hZ fun s t α F G hF hG => hT _ _ F G (wv_cone k t α) hF hG
    exact ⟨Lp Vec3 2 (ballVol 0 b), inferInstance, inferInstance, polAmp k (ballVol 0 b), aperture_ball_maxwell k b hk hb,
      transp T, n, l, hl⟩

/-! ### Tangential currents -/

private lemma conjLp_mem_tangential (c : Space3) (a : ℝ) (f : Lp Vec3 2 (sphereArea c a)) (hf : f ∈ tangential c a) :
    conjLp _ f ∈ tangential c a := by
  change ∀ᵐ x ∂sphereArea c a, ∑ i, ((x i - c i : ℝ) : ℂ) * conjLp _ f x i = 0
  have hf' : ∀ᵐ x ∂sphereArea c a, ∑ i, ((x i - c i : ℝ) : ℂ) * f x i = 0 := hf
  filter_upwards [hf', conjLp_ae f] with x h1 h2
  have h3 := congrArg conj h1
  rw [map_sum, map_zero] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, map_mul, Complex.conj_ofReal]

private lemma transp_mem_tangential (a : ℝ) (L : tangential 0 a →L[ℂ] Lp Vec3 2 ν) (J : Lp Vec3 2 ν) :
    transp (L ∘L (tangential 0 a).orthogonalProjectionOnto) J ∈ tangential 0 a := by
  rw [transp_apply]
  refine conjLp_mem_tangential 0 a _ ?_
  refine (Submodule.orthogonal_orthogonal (tangential 0 a)).le ((Submodule.mem_orthogonal _ _).2 fun v hv => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hv, map_zero, inner_zero_left]

theorem aperture_tangential (k a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    IsAperture k a 1 2 (fun s (x : tangential 0 a) => polAmp k (sphereArea 0 a) s (x : Lp Vec3 2 (sphereArea 0 a))) := by
  haveI := isFiniteMeasure_sphereArea 0 a
  refine IsAperture.transfer k a 1 2 ha _ (fun r har s => ?_) fun b hb hba => ?_
  · obtain ⟨C, hC⟩ := exists_modes_of_current k a r hk har (ha.trans har) _ (sphereArea_compl_closedBall a ha) s
    exact ⟨C ∘L (tangential 0 a).subtypeL, fun x t α ht => hC x t α ht⟩
  · obtain ⟨L, Z, hZ, hL⟩ := exists_recovery k a b hk hb hba
    obtain ⟨n, l, hl⟩ := exists_transfer_data k a b hk ha hba (L ∘L (tangential 0 a).orthogonalProjectionOnto) Z hZ
      fun s t α F G hF hG => hL _ _ F G (wv_cone k t α) (pol_orth k s _) hF hG
    exact ⟨Lp Vec3 2 (ballVol 0 b), inferInstance, inferInstance, polAmp k (ballVol 0 b), aperture_ball_maxwell k b hk hb,
      (transp (L ∘L (tangential 0 a).orthogonalProjectionOnto)).codRestrict (tangential 0 a) (transp_mem_tangential a L),
      n, l, hl⟩

end MaxwellCapacity
