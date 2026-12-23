/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapInfo
public import MaxwellCapacity.Defs
public import MaxwellCapacity.SingularNumbers.SNumHorn
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! Two-sided bounds of the capacity by the singular numbers. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The scalar estimate used after diagonalizing the output covariance. -/
private theorem gaussian_scalar_le
    (P s t e : ℝ) (hP : 0 < P) (hs : 0 ≤ s) (hst : s ≤ t)
    (he : 0 ≤ e) :
    Real.log (1 + P * s ^ 2) +
        (1 + s ^ 2 * e) / (1 + P * s ^ 2) - 1 ≤
      Real.log (1 + P * t ^ 2) + e / P := by
  have hPs : 0 ≤ P * s ^ 2 := mul_nonneg hP.le (sq_nonneg s)
  have hu : 0 < 1 + P * s ^ 2 := by
    linarith
  have hsq : s ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst)
      (add_nonneg (hs.trans hst) hs)]
  have hlog :
      Real.log (1 + P * s ^ 2) ≤ Real.log (1 + P * t ^ 2) := by
    apply Real.log_le_log hu
    exact add_le_add (le_refl (1 : ℝ))
      (mul_le_mul_of_nonneg_left hsq hP.le)
  have hone : 1 / (1 + P * s ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hu).2
    nlinarith
  have hratio : s ^ 2 / (1 + P * s ^ 2) ≤ 1 / P := by
    apply (div_le_div_iff₀ hu hP).2
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hratio he
  calc
    Real.log (1 + P * s ^ 2) +
        (1 + s ^ 2 * e) / (1 + P * s ^ 2) - 1 =
        (Real.log (1 + P * s ^ 2) +
          (1 / (1 + P * s ^ 2) - 1)) +
          (s ^ 2 / (1 + P * s ^ 2)) * e := by
      ring
    _ ≤ (Real.log (1 + P * t ^ 2) + 0) + (1 / P) * e :=
      add_le_add (add_le_add hlog (sub_nonpos.mpr hone)) hmul
    _ = Real.log (1 + P * t ^ 2) + e / P := by
      ring

/-! ### Orthogonal families and the rotated output frame -/

/-- The inner product of a member of an orthogonal family with a linear combination. -/
private theorem inner_sum_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) (s : ι → ℝ)
    (hv : ∀ a b, ⟪v a, v b⟫_ℂ = if a = b then ((s a ^ 2 : ℝ) : ℂ) else 0) (c : ι → ℂ) (a : ι) :
    ⟪v a, ∑ b, c b • v b⟫_ℂ = c a * ((s a ^ 2 : ℝ) : ℂ) := by
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [inner_smul_right, hv]; simp
  · intro b _ hb
    rw [inner_smul_right, hv]; simp [Ne.symm hb]
  · simp

/-- The norm of a linear combination of an orthogonal family. -/
private theorem norm_sq_sum_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) (s : ι → ℝ)
    (hv : ∀ a b, ⟪v a, v b⟫_ℂ = if a = b then ((s a ^ 2 : ℝ) : ℂ) else 0) (c : ι → ℂ) :
    ‖∑ a, c a • v a‖ ^ 2 = ∑ a, ‖c a‖ ^ 2 * s a ^ 2 := by
  have h1 : ((‖∑ a, c a • v a‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖c a‖ ^ 2 * s a ^ 2 : ℝ) : ℂ) := by
    have h2 : ((‖∑ a, c a • v a‖ ^ 2 : ℝ) : ℂ) = ⟪∑ a, c a • v a, ∑ b, c b • v b⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h2, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_left, inner_sum_orth v s hv, ← mul_assoc, mul_comm ((starRingEnd ℂ) (c a)), Complex.mul_conj']
    push_cast
    ring
  exact_mod_cast h1

/-- The channel seen through a family `g`, after the diagonalization of the output covariance: a unitary change `U` of
the output coordinates, numbers `σ` in decreasing order, orthogonal vectors `w i` of length `σ i`, and the rotated
family `h`, with `⟪h i, K x⟫ = ⟪w i, x⟫`. -/
private structure RotatedFrame (K : E →L[ℂ] F) {n : ℕ} (g : Fin n → F) where
  U : Matrix (Fin n) (Fin n) ℂ
  σ : Fin n → ℝ
  w : Fin n → E
  h : Fin n → F
  hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ
  nonneg : ∀ i, 0 ≤ σ i
  anti : Antitone σ
  inner_w : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then ((σ i ^ 2 : ℝ) : ℂ) else 0
  orth : Orthonormal ℂ h
  inner_h : ∀ i x, ⟪h i, K x⟫_ℂ = ⟪w i, x⟫_ℂ
  coord : ∀ i y, ⟪h i, y⟫_ℂ = (star U).mulVec (fun k => ⟪g k, y⟫_ℂ) i

private theorem exists_rotatedFrame (K : E →L[ℂ] F) {n : ℕ} (g : Fin n → F) (hg : Orthonormal ℂ g) :
    Nonempty (RotatedFrame K g) := by
  classical
  let T : EuclideanSpace ℂ (Fin n) →L[ℂ] E :=
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ fun k => ContinuousLinearMap.adjoint K (g k))
  have hT : ∀ c : EuclideanSpace ℂ (Fin n), T c = ∑ k, c k • ContinuousLinearMap.adjoint K (g k) := by
    intro c
    change ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
      fun k => ContinuousLinearMap.adjoint K (g k)) c = _
    rw [Module.Basis.constr_apply_fintype]
    simp
  let S : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    ((ContinuousLinearMap.adjoint T ∘L T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  have hS : S.IsSymmetric := by
    intro x y
    change ⟪ContinuousLinearMap.adjoint T (T x), y⟫_ℂ = ⟪x, ContinuousLinearMap.adjoint T (T y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let b := hS.eigenvectorBasis hn
  let l := hS.eigenvalues hn
  have hTT : ∀ i j, ⟪T (b i), T (b j)⟫_ℂ = if i = j then (l i : ℂ) else 0 := by
    intro i j
    have h1 : ⟪T (b i), T (b j)⟫_ℂ = ⟪b i, S (b j)⟫_ℂ := by
      change _ = ⟪b i, ContinuousLinearMap.adjoint T (T (b j))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
    have h2 : S (b j) = (l j : ℂ) • b j := hS.apply_eigenvectorBasis hn j
    rw [h1, h2, inner_smul_right, b.inner_eq_ite]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hl : ∀ i, 0 ≤ l i := by
    intro i
    have h1 := hTT i i
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖T (b i)‖ ^ 2 = l i := by
      have h3 : ((‖T (b i)‖ : ℂ)) ^ 2 = (l i : ℂ) := by simpa using h1
      exact_mod_cast h3
    rw [← h2]; positivity
  have hbb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then (1 : ℂ) else 0 := by
    intro i j
    rw [← b.inner_eq_ite i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hhy : ∀ i y, ⟪∑ k, b i k • g k, y⟫_ℂ = ∑ k, star (b i k) * ⟪g k, y⟫_ℂ := by
    intro i y
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left]; rfl
  refine ⟨{ U := Matrix.of fun k i => b i k
            σ := fun i => √(l i)
            w := fun i => T (b i)
            h := fun i => ∑ k, b i k • g k
            hU := ?_
            nonneg := fun i => Real.sqrt_nonneg _
            anti := fun i j hij => Real.sqrt_le_sqrt (hS.eigenvalues_antitone hn hij)
            inner_w := ?_
            orth := ?_
            inner_h := ?_
            coord := ?_ }⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hbb i j
  · intro i j
    rw [hTT, Real.sq_sqrt (hl i)]
  · rw [orthonormal_iff_ite]
    intro i j
    rw [hg.inner_sum]
    exact hbb i j
  · intro i x
    rw [hhy, hT, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left]; rfl
  · intro i y
    rw [hhy]; rfl

namespace RotatedFrame

variable {K : E →L[ℂ] F} {n : ℕ} {g : Fin n → F}

/-- The numbers `σ` are at most the singular numbers. -/
private theorem le_snum (R : RotatedFrame K g) (i : Fin n) : R.σ i ≤ snum K i := by
  classical
  rcases (R.nonneg i).eq_or_lt with h0 | hpos
  · rw [← h0]; exact snum_nonneg K i
  let emb : Fin (i + 1) → Fin n := Fin.castLE i.isLt
  have hemb : Function.Injective emb := Fin.castLE_injective i.isLt
  have hle : ∀ a, R.σ i ≤ R.σ (emb a) := fun a =>
    R.anti (Fin.le_def.mpr (Nat.lt_succ_iff.mp a.isLt))
  let v : Fin (i + 1) → E := fun a => R.w (emb a)
  have hv : ∀ a b, ⟪v a, v b⟫_ℂ = if a = b then ((R.σ (emb a) ^ 2 : ℝ) : ℂ) else 0 := by
    intro a b
    simp only [v, R.inner_w, hemb.eq_iff]
  have hne : ∀ a, v a ≠ 0 := by
    intro a h
    have h1 := hv a a
    rw [h, inner_zero_left] at h1
    have h2 : (R.σ (emb a) ^ 2 : ℝ) = 0 := by
      have h3 : ((R.σ (emb a) ^ 2 : ℝ) : ℂ) = 0 := by simpa using h1.symm
      exact_mod_cast h3
    exact (pow_pos (hpos.trans_le (hle a)) 2).ne' h2
  have hli : LinearIndependent ℂ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hne fun a b hab => by
      change ⟪v a, v b⟫_ℂ = 0
      rw [hv]; simp [hab]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine le_snum_of_subspace K i (Submodule.span ℂ (Set.range v)) ?_ ?_
  · rw [finrank_span_eq_card hli, Fintype.card_fin]; exact Nat.lt_succ_self _
  · intro x hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    have h1 := inner_sum_orth v (fun a => R.σ (emb a)) hv c
    have h2 := norm_sq_sum_orth v (fun a => R.σ (emb a)) hv c
    have h5 : ∑ a, ‖⟪v a, ∑ b, c b • v b⟫_ℂ‖ ^ 2 ≤ ‖K (∑ b, c b • v b)‖ ^ 2 := by
      have horth : Orthonormal ℂ (R.h ∘ emb) := R.orth.comp emb hemb
      have h6 := horth.sum_inner_products_le (x := K (∑ b, c b • v b)) (s := Finset.univ)
      simpa only [Function.comp, R.inner_h] using h6
    have h6 : (R.σ i * ‖∑ b, c b • v b‖) ^ 2 ≤ ‖K (∑ b, c b • v b)‖ ^ 2 := by
      refine le_trans ?_ h5
      rw [mul_pow, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have h7 : R.σ i ^ 2 ≤ R.σ (emb a) ^ 2 := pow_le_pow_left₀ (R.nonneg i) (hle a) 2
      calc R.σ i ^ 2 * (‖c a‖ ^ 2 * R.σ (emb a) ^ 2)
          ≤ R.σ (emb a) ^ 2 * (‖c a‖ ^ 2 * R.σ (emb a) ^ 2) := by gcongr
        _ = ‖c a‖ ^ 2 * (R.σ (emb a) ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg (R.nonneg i) (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp h6

/-- The determinants of the frame matrices are at most the product of the numbers `σ`. -/
private theorem norm_det_le (R : RotatedFrame K g) (v : Fin n → E) (hv : Orthonormal ℂ v) :
    ‖(frameMatrix K g v).det‖ ≤ ∏ i, R.σ i := by
  classical
  have h1 : star R.U * frameMatrix K g v = frameMatrix (ContinuousLinearMap.id ℂ E) R.w v := by
    ext i j
    change _ = ⟪R.w i, v j⟫_ℂ
    rw [← R.inner_h, R.coord]; rfl
  have h2 : ‖(star R.U).det‖ = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, norm_star]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary R.hU)
  have h3 : ‖(frameMatrix K g v).det‖ = ‖(frameMatrix (ContinuousLinearMap.id ℂ E) R.w v).det‖ := by
    rw [← h1, Matrix.det_mul, norm_mul, h2, one_mul]
  have h4 := norm_det_frameMatrix_sq_le (ContinuousLinearMap.id ℂ E) R.w v
  have h5 : Matrix.gram ℂ v = 1 := by
    ext i j
    rw [Matrix.gram_apply, Matrix.one_apply]
    exact orthonormal_iff_ite.mp hv i j
  have h6 : Matrix.gram ℂ R.w = Matrix.diagonal fun i => ((R.σ i ^ 2 : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.gram_apply, R.inner_w, Matrix.diagonal_apply]
  have h7 : ∏ j ∈ Finset.range n, snum (ContinuousLinearMap.id ℂ E) j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => snum_nonneg _ j) fun j _ =>
      (snum_le_norm _ j).trans ContinuousLinearMap.norm_id_le
  have h8 : 0 ≤ ∏ j ∈ Finset.range n, snum (ContinuousLinearMap.id ℂ E) j :=
    Finset.prod_nonneg fun j _ => snum_nonneg _ j
  have h9 : ‖(Matrix.gram ℂ R.w).det‖ = (∏ i, R.σ i) ^ 2 := by
    rw [h6, Matrix.det_diagonal, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [h5, h9, Matrix.det_one, norm_one, mul_one] at h4
  have h10 : ‖(frameMatrix K g v).det‖ ^ 2 ≤ (∏ i, R.σ i) ^ 2 := by
    rw [h3]
    refine h4.trans ?_
    calc (∏ j ∈ Finset.range n, snum (ContinuousLinearMap.id ℂ E) j) ^ 2 * (∏ i, R.σ i) ^ 2
        ≤ 1 ^ 2 * (∏ i, R.σ i) ^ 2 := by gcongr
      _ = (∏ i, R.σ i) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => R.nonneg i) two_ne_zero).mp h10

end RotatedFrame

/-! ### Gaussian noise under rotations and sums -/

private theorem klDiv_map_leftInverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : A → B) (f' : B → A)
    (hf : Measurable f) (hf' : Measurable f') (hff : ∀ x, f' (f x) = x) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  have hcomp : f' ∘ f = id := funext hff
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have h := klDiv_map_le (μ.map f) (ν.map f) hf'
  simpa only [Measure.map_map hf' hf, hcomp, Measure.map_id] using h

private theorem measurable_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Measurable fun z : Fin n → ℂ => U.mulVec z :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- The divergence of the shifted noise from a rotated diagonal Gaussian law. -/
private theorem klDiv_rotated {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (a : Fin n → ℂ) (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    klDiv ((noiseLaw n).map fun z => a + z)
        ((noiseLaw n).map fun z => U.mulVec fun i => (√(u i) : ℂ) * z i) =
      ENNReal.ofReal (∑ i, (Real.log (u i) + (1 + ‖(star U).mulVec a i‖ ^ 2) / u i - 1)) := by
  have hm := measurable_mulVec U
  have hm' := measurable_mulVec (star U)
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hs : Measurable fun (z : Fin n → ℂ) (i : Fin n) => (√(u i) : ℂ) * z i := by fun_prop
  have h1 : (noiseLaw n).map (fun z => a + z) =
      ((noiseLaw n).map fun z => (star U).mulVec a + z).map fun z => U.mulVec z := by
    have h2 : (noiseLaw n).map (fun z => a + z) =
        ((noiseLaw n).map fun z => U.mulVec z).map fun z => a + z := by
      rw [noiseLaw_map_unitary U hU]
    rw [h2, Measure.map_map (measurable_const_add _) hm, Measure.map_map hm (measurable_const_add _)]
    congr 1
    funext z
    simp only [Function.comp_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h3 : ((noiseLaw n).map fun z => U.mulVec fun i => (√(u i) : ℂ) * z i) =
      ((noiseLaw n).map fun z i => (√(u i) : ℂ) * z i).map fun z => U.mulVec z :=
    (Measure.map_map hm hs).symm
  have h4 : IsProbabilityMeasure ((noiseLaw n).map fun z i => (√(u i) : ℂ) * z i) := isProbabilityMeasure_map' hs
  have h5 : IsProbabilityMeasure ((noiseLaw n).map fun z => (star U).mulVec a + z) :=
    isProbabilityMeasure_map' (measurable_const_add _)
  rw [h1, h3, klDiv_map_leftInverse _ _ _ (fun z => (star U).mulVec z) hm hm'
    (fun z => by simp only [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]), klDiv_shifted_noise _ u hu]

/-- The sum of a scaled complex Gaussian variable and an independent one. -/
private theorem complexGaussian_pair (s : ℝ) :
    (complexGaussian.prod complexGaussian).map (fun q : ℂ × ℂ => (s : ℂ) * q.1 + q.2) =
      complexGaussian.map (fun z => (√(1 + s ^ 2) : ℂ) * z) := by
  have hu : 0 < 1 + s ^ 2 := by positivity
  obtain ⟨r, hr, hr0, hr2⟩ : ∃ r : ℝ, r = √(1 + s ^ 2) ∧ 0 < r ∧ r ^ 2 = 1 + s ^ 2 :=
    ⟨_, rfl, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  rw [← hr]
  obtain ⟨α, β, hα, hβ, h1⟩ : ∃ α β : ℝ, r * α = s ∧ r * β = 1 ∧ α * α + β * β = 1 := by
    refine ⟨s / r, 1 / r, by field_simp, by field_simp, ?_⟩
    field_simp
    linarith
  have hαc : (r : ℂ) * α = s := by exact_mod_cast hα
  have hβc : (r : ℂ) * β = 1 := by exact_mod_cast hβ
  have h1c : (α : ℂ) * α + β * β = 1 := by exact_mod_cast h1
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![(α : ℂ), (β : ℂ); -(β : ℂ), (α : ℂ)]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | linear_combination h1c | ring
  have h2 : complexGaussian.prod complexGaussian = (noiseLaw 2).map (fun z => (z 0, z 1)) :=
    ((measurePreserving_finTwoArrow complexGaussian).map_eq).symm
  have hm1 : Measurable fun q : ℂ × ℂ => (s : ℂ) * q.1 + q.2 := by fun_prop
  have hm2 : Measurable fun z : Fin 2 → ℂ => (z 0, z 1) := by fun_prop
  have hm3 : Measurable fun z : Fin 2 → ℂ => (r : ℂ) * z 0 := by fun_prop
  have h3 : ((fun q : ℂ × ℂ => (s : ℂ) * q.1 + q.2) ∘ fun z : Fin 2 → ℂ => (z 0, z 1)) =
      (fun z : Fin 2 → ℂ => (r : ℂ) * z 0) ∘ fun z => U.mulVec z := by
    funext z
    simp only [Function.comp_apply, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    linear_combination (-(z 0)) * hαc - z 1 * hβc
  rw [h2, Measure.map_map hm1 hm2, h3, ← Measure.map_map hm3 (measurable_mulVec U), noiseLaw_map_unitary U hU]
  have h4 : (noiseLaw 2).map (fun z => z 0) = complexGaussian :=
    (measurePreserving_eval (fun _ : Fin 2 => complexGaussian) 0).map_eq
  have h5 : (noiseLaw 2).map (fun z => (r : ℂ) * z 0) =
      ((noiseLaw 2).map (fun z => z 0)).map (fun y => (r : ℂ) * y) :=
    (Measure.map_map (by fun_prop) (by fun_prop)).symm
  rw [h5, h4]

/-- The sum of a diagonally scaled noise vector and an independent one. -/
private theorem noiseLaw_pair {n : ℕ} (s : Fin n → ℝ) :
    ((noiseLaw n).prod (noiseLaw n)).map (fun q i => (s i : ℂ) * q.1 i + q.2 i) =
      (noiseLaw n).map (fun z i => (√(1 + s i ^ 2) : ℂ) * z i) := by
  have h2 : (noiseLaw n).prod (noiseLaw n) =
      (Measure.pi fun _ : Fin n => complexGaussian.prod complexGaussian).map
        (fun f => (fun i => (f i).1, fun i => (f i).2)) :=
    ((measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n) (fun _ => complexGaussian)
      (fun _ => complexGaussian)).map_eq).symm
  have hm : ∀ i, Measurable fun q : ℂ × ℂ => (s i : ℂ) * q.1 + q.2 := fun i => by fun_prop
  have hm' : ∀ i, Measurable fun z : ℂ => (√(1 + s i ^ 2) : ℂ) * z := fun i => by fun_prop
  have i1 : ∀ i, IsProbabilityMeasure
      ((complexGaussian.prod complexGaussian).map fun q : ℂ × ℂ => (s i : ℂ) * q.1 + q.2) :=
    fun i => isProbabilityMeasure_map' (hm i)
  have i2 : ∀ i, IsProbabilityMeasure (complexGaussian.map fun z : ℂ => (√(1 + s i ^ 2) : ℂ) * z) :=
    fun i => isProbabilityMeasure_map' (hm' i)
  have h3 : (Measure.pi fun _ : Fin n => complexGaussian.prod complexGaussian).map
      (fun f i => (s i : ℂ) * (f i).1 + (f i).2) =
      Measure.pi fun i => (complexGaussian.prod complexGaussian).map fun q : ℂ × ℂ => (s i : ℂ) * q.1 + q.2 :=
    Measure.pi_map_pi (μ := fun _ : Fin n => complexGaussian.prod complexGaussian)
      (f := fun i (q : ℂ × ℂ) => (s i : ℂ) * q.1 + q.2) fun i => (hm i).aemeasurable
  have h4 : (noiseLaw n).map (fun z i => (√(1 + s i ^ 2) : ℂ) * z i) =
      Measure.pi fun i => complexGaussian.map fun z : ℂ => (√(1 + s i ^ 2) : ℂ) * z :=
    Measure.pi_map_pi (μ := fun _ : Fin n => complexGaussian)
      (f := fun i (z : ℂ) => (√(1 + s i ^ 2) : ℂ) * z) fun i => (hm' i).aemeasurable
  rw [h2, Measure.map_map (by fun_prop) (by fun_prop), h4]
  refine Eq.trans h3 ?_
  congr 1
  funext i
  exact complexGaussian_pair (s i)

private theorem lintegral_sq_gaussianReal :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 (1 / 2) = ENNReal.ofReal (1 / 2) := by
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (1 / 2)) := (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x)]
  congr 1
  have h := variance_id_gaussianReal (μ := 0) (v := 1 / 2)
  rw [variance_of_integral_eq_zero aemeasurable_id
    (by simpa using integral_id_gaussianReal (μ := 0) (v := 1 / 2))] at h
  simpa using h

private theorem lintegral_sq_complexGaussian : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂complexGaussian = 1 := by
  unfold complexGaussian
  rw [lintegral_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  have h1 : ∀ q : ℝ × ℝ, ENNReal.ofReal (‖Complex.measurableEquivRealProd.symm q‖ ^ 2) =
      ENNReal.ofReal (q.1 ^ 2) + ENNReal.ofReal (q.2 ^ 2) := by
    intro q
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    change ‖(⟨q.1, q.2⟩ : ℂ)‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  simp_rw [h1]
  have h2 : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2) ∂(gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
    rw [← lintegral_sq_gaussianReal]
    exact measurePreserving_fst.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop)
  have h3 : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.2 ^ 2) ∂(gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
    rw [← lintegral_sq_gaussianReal]
    exact measurePreserving_snd.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop)
  rw [lintegral_add_left (by fun_prop), h2, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Every coordinate of the noise has variance one. -/
private theorem lintegral_sq_noiseLaw {n : ℕ} (i : Fin n) :
    ∫⁻ z, ENNReal.ofReal (‖z i‖ ^ 2) ∂noiseLaw n = 1 := by
  rw [← lintegral_sq_complexGaussian]
  exact (measurePreserving_eval (fun _ : Fin n => complexGaussian) i).lintegral_comp
    (f := fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) (by fun_prop)

/-- The mean of the divergences: the quadratic terms cancel when the energies have the means `p`. -/
private theorem lintegral_log_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    (e : X → Fin n → ℝ) (he : ∀ i, Measurable fun x => e x i) (he0 : ∀ x i, 0 ≤ e x i) (p σ : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hint : ∀ i, ∫⁻ x, ENNReal.ofReal (e x i) ∂μ = ENNReal.ofReal (p i)) :
    ∫⁻ x, ENNReal.ofReal (∑ i, (Real.log (1 + p i * σ i ^ 2) +
        (1 + σ i ^ 2 * e x i) / (1 + p i * σ i ^ 2) - 1)) ∂μ =
      ENNReal.ofReal (∑ i, Real.log (1 + p i * σ i ^ 2)) := by
  have hu : ∀ i, 0 < 1 + p i * σ i ^ 2 := fun i => by
    have := mul_nonneg (hp i) (sq_nonneg (σ i)); linarith
  let C : ℝ := ∑ i, (Real.log (1 + p i * σ i ^ 2) + (1 + p i * σ i ^ 2)⁻¹ - 1)
  let k : Fin n → ℝ := fun i => σ i ^ 2 / (1 + p i * σ i ^ 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hu i))
    rw [Real.log_inv] at h
    linarith
  have hk : ∀ i, 0 ≤ k i := fun i => div_nonneg (sq_nonneg _) (hu i).le
  have hgen : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
      ENNReal.ofReal (∑ i, (Real.log (1 + p i * σ i ^ 2) + (1 + σ i ^ 2 * f i) / (1 + p i * σ i ^ 2) - 1)) =
        ENNReal.ofReal C + ∑ i, ENNReal.ofReal (k i) * ENNReal.ofReal (f i) := by
    intro f hf
    have h1 : ∑ i, (Real.log (1 + p i * σ i ^ 2) + (1 + σ i ^ 2 * f i) / (1 + p i * σ i ^ 2) - 1) =
        C + ∑ i, k i * f i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [k]
      ring
    rw [h1, ENNReal.ofReal_add hC (Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (hf i)),
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hk i) (hf i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hk i)
  have hme : ∀ i, Measurable fun x => ENNReal.ofReal (e x i) := fun i => (he i).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (∑ i, (Real.log (1 + p i * σ i ^ 2) +
        (1 + σ i ^ 2 * e x i) / (1 + p i * σ i ^ 2) - 1)) ∂μ
      = ∫⁻ x, ENNReal.ofReal C + ∑ i, ENNReal.ofReal (k i) * ENNReal.ofReal (e x i) ∂μ :=
        lintegral_congr fun x => hgen (e x) (he0 x)
    _ = ENNReal.ofReal C + ∑ i, ENNReal.ofReal (k i) * ENNReal.ofReal (p i) := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun i _ => (hme i).const_mul _]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul _ (hme i), hint i]
    _ = ENNReal.ofReal (∑ i, (Real.log (1 + p i * σ i ^ 2) +
          (1 + σ i ^ 2 * p i) / (1 + p i * σ i ^ 2) - 1)) := (hgen p hp).symm
    _ = ENNReal.ofReal (∑ i, Real.log (1 + p i * σ i ^ 2)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (σ i ^ 2) (p i), div_self (hu i).ne']
        ring

namespace RotatedFrame

variable {K : E →L[ℂ] F} {n : ℕ} {g : Fin n → F}

/-- The energy of `x` in the direction of `w i`. -/
private noncomputable def energy (R : RotatedFrame K g) (x : E) (i : Fin n) : ℝ := ‖⟪R.w i, x⟫_ℂ‖ ^ 2 / R.σ i ^ 2

private theorem energy_nonneg (R : RotatedFrame K g) (x : E) (i : Fin n) : 0 ≤ R.energy x i :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem sq_mul_energy (R : RotatedFrame K g) (x : E) (i : Fin n) :
    R.σ i ^ 2 * R.energy x i = ‖⟪R.w i, x⟫_ℂ‖ ^ 2 := by
  unfold energy
  by_cases h : R.σ i = 0
  · have h1 : ⟪R.w i, R.w i⟫_ℂ = 0 := by rw [R.inner_w]; simp [h]
    have h2 : R.w i = 0 := inner_self_eq_zero.mp h1
    simp [h, h2]
  · field_simp

/-- Bessel's inequality for the directions with `σ i ≠ 0`. -/
private theorem sum_energy_le (R : RotatedFrame K g) (x : E) : ∑ i, R.energy x i ≤ ‖x‖ ^ 2 := by
  classical
  let q : {i // R.σ i ≠ 0} → E := fun i => (((R.σ i)⁻¹ : ℝ) : ℂ) • R.w i
  have hq : Orthonormal ℂ q := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [q]
    rw [inner_smul_left, inner_smul_right, R.inner_w, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have h1 : (R.σ i)⁻¹ * ((R.σ i)⁻¹ * R.σ i ^ 2) = 1 := by
        have := i.2
        field_simp
      simp only [ite_true]
      exact_mod_cast h1
    · have h1 : (i : Fin n) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, h1]
  have h1 : ∑ i, R.energy x i = ∑ i : {i // R.σ i ≠ 0}, R.energy x i := by
    rw [← Finset.sum_filter_of_ne (p := fun i => R.σ i ≠ 0) (s := Finset.univ)]
    · exact Finset.sum_subtype _ (by simp) _
    · intro i _ h h0
      exact h (by simp [energy, h0])
  rw [h1]
  refine le_trans (le_of_eq ?_) (hq.sum_inner_products_le (x := x) (s := Finset.univ))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [q]
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, energy,
    inv_pow]
  ring

/-- The reference output law for the division `p` of the power. -/
private noncomputable def ref (R : RotatedFrame K g) (p : Fin n → ℝ) : Measure (Fin n → ℂ) :=
  (noiseLaw n).map fun z => R.U.mulVec fun i => (√(1 + p i * R.σ i ^ 2) : ℂ) * z i

private theorem isProbabilityMeasure_ref (R : RotatedFrame K g) (p : Fin n → ℝ) : IsProbabilityMeasure (R.ref p) :=
  isProbabilityMeasure_map' ((measurable_mulVec R.U).comp (by fun_prop))

private theorem klDiv_ref (R : RotatedFrame K g) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (x : E) :
    klDiv ((noiseLaw n).map fun z => (fun i => ⟪g i, K x⟫_ℂ) + z) (R.ref p) =
      ENNReal.ofReal (∑ i, (Real.log (1 + p i * R.σ i ^ 2) +
        (1 + R.σ i ^ 2 * R.energy x i) / (1 + p i * R.σ i ^ 2) - 1)) := by
  have hu : ∀ i, 0 < 1 + p i * R.σ i ^ 2 := fun i => by
    have := mul_nonneg (hp i) (sq_nonneg (R.σ i)); linarith
  rw [ref, klDiv_rotated R.U R.hU _ _ hu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.sq_mul_energy, ← R.coord i (K x), R.inner_h]

/-- The Gaussian input that puts the power `p j` in the direction of `w j`. -/
private noncomputable def input (R : RotatedFrame K g) (p : Fin n → ℝ) (z : Fin n → ℂ) : E :=
  ∑ j, (((√(p j) / R.σ j : ℝ) : ℂ) * z j) • R.w j

private theorem continuous_input (R : RotatedFrame K g) (p : Fin n → ℝ) : Continuous (R.input p) := by
  unfold input
  fun_prop

private theorem inner_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ) (z : Fin n → ℂ) (i : Fin n) :
    ⟪R.w i, R.input p z⟫_ℂ = ((√(p i) * R.σ i : ℝ) : ℂ) * z i := by
  classical
  rw [input, inner_sum_orth R.w R.σ R.inner_w]
  have h := (hσ i).ne'
  have h1 : √(p i) / R.σ i * R.σ i ^ 2 = √(p i) * R.σ i := by field_simp
  rw [mul_right_comm, ← Complex.ofReal_mul, h1]

private theorem norm_sq_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (z : Fin n → ℂ) : ‖R.input p z‖ ^ 2 = ∑ i, p i * ‖z i‖ ^ 2 := by
  classical
  rw [input, norm_sq_sum_orth R.w R.σ R.inner_w]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hσ i).ne'
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hp i)]
  field_simp

private theorem energy_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (z : Fin n → ℂ) (i : Fin n) : R.energy (R.input p z) i = p i * ‖z i‖ ^ 2 := by
  have h := (hσ i).ne'
  rw [energy, R.inner_input hσ, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hp i)]
  field_simp

private theorem ofReal_norm_sq (x : E) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
  simp only [pow_two, ENNReal.ofReal_mul (norm_nonneg x), ofReal_norm]

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurable_energy (R : RotatedFrame K g) (i : Fin n) : Measurable fun x => R.energy x i := by
  apply Continuous.measurable
  unfold energy
  fun_prop

omit [CompleteSpace E] [CompleteSpace F] in
private theorem measurable_signal (K : E →L[ℂ] F) (g : Fin n → F) :
    Measurable (fun x : E => fun i : Fin n => ⟪g i, K x⟫_ℂ) := by
  apply Continuous.measurable
  fun_prop

/-- The mean divergence from the reference law whose division of the power is the mean energy. -/
private theorem lintegral_klDiv_ref (R : RotatedFrame K g) (π : Measure E) [IsProbabilityMeasure π] (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hint : ∀ i, ∫⁻ x, ENNReal.ofReal (R.energy x i) ∂π = ENNReal.ofReal (p i)) :
    ∫⁻ x, klDiv ((noiseLaw n).map fun z => (fun i => ⟪g i, K x⟫_ℂ) + z) (R.ref p) ∂π =
      ENNReal.ofReal (∑ i, Real.log (1 + p i * R.σ i ^ 2)) := by
  rw [lintegral_congr fun x => R.klDiv_ref p hp x]
  exact lintegral_log_sum π R.energy R.measurable_energy R.energy_nonneg p R.σ hp hint

/-- Every input law divides its power among the directions `w i`. -/
private theorem exists_power_division (R : RotatedFrame K g) (P : ℝ) (hP : 0 ≤ P) (π : Measure E)
    [IsProbabilityMeasure π] (hpow : ∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ P ∧
      mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ) ≤
        ENNReal.ofReal (∑ i, Real.log (1 + p i * R.σ i ^ 2)) := by
  let m : Fin n → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (R.energy x i) ∂π
  have hsum : ∑ i, m i ≤ ENNReal.ofReal P := by
    simp only [m]
    rw [← lintegral_finsetSum _ fun i _ => (R.measurable_energy i).ennreal_ofReal]
    refine (lintegral_mono fun x => ?_).trans hpow
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => R.energy_nonneg x i, ← ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal (R.sum_energy_le x)
  have hfin : ∀ i, m i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans hsum)
  refine ⟨fun i => (m i).toReal, fun i => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [← ENNReal.toReal_sum fun i _ => hfin i]
    exact ENNReal.toReal_le_of_le_ofReal hP hsum
  · have := R.isProbabilityMeasure_ref fun i => (m i).toReal
    refine (mutualInfo_le_lintegral π _ (measurable_signal K g) (R.ref fun i => (m i).toReal)).trans (le_of_eq ?_)
    exact R.lintegral_klDiv_ref π _ (fun i => ENNReal.toReal_nonneg) fun i =>
      (ENNReal.ofReal_toReal (hfin i)).symm

private theorem isProbabilityMeasure_input (R : RotatedFrame K g) (p : Fin n → ℝ) :
    IsProbabilityMeasure ((noiseLaw n).map (R.input p)) :=
  isProbabilityMeasure_map' (R.continuous_input p).measurable

/-- The power of the Gaussian input. -/
private theorem lintegral_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(noiseLaw n).map (R.input p) = ENNReal.ofReal (∑ i, p i) := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → ℂ => ENNReal.ofReal (‖z i‖ ^ 2) := fun i => by fun_prop
  rw [lintegral_map (by fun_prop) (R.continuous_input p).measurable]
  have h1 : ∀ z, ‖R.input p z‖ₑ ^ 2 = ∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (‖z i‖ ^ 2) := by
    intro z
    rw [← ofReal_norm_sq, R.norm_sq_input hσ p hp,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hp i)
  rw [lintegral_congr h1, lintegral_finsetSum _ fun i _ => (hm i).const_mul _,
    ENNReal.ofReal_sum_of_nonneg fun i _ => hp i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hm i), lintegral_sq_noiseLaw, mul_one]

private theorem lintegral_energy_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    ∫⁻ x, ENNReal.ofReal (R.energy x i) ∂(noiseLaw n).map (R.input p) = ENNReal.ofReal (p i) := by
  have hm : Measurable fun z : Fin n → ℂ => ENNReal.ofReal (‖z i‖ ^ 2) := by fun_prop
  rw [lintegral_map (R.measurable_energy i).ennreal_ofReal (R.continuous_input p).measurable]
  have h1 : ∀ z, ENNReal.ofReal (R.energy (R.input p z) i) =
      ENNReal.ofReal (p i) * ENNReal.ofReal (‖z i‖ ^ 2) := by
    intro z
    rw [R.energy_input hσ p hp, ENNReal.ofReal_mul (hp i)]
  rw [lintegral_congr h1, lintegral_const_mul _ hm, lintegral_sq_noiseLaw, mul_one]

/-- The output law of the Gaussian input is the reference law. -/
private theorem channelLaw_input_snd (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (channelLaw ((noiseLaw n).map (R.input p)) fun x i => ⟪g i, K x⟫_ℂ).snd = R.ref p := by
  have hX : Measurable (R.input p) := (R.continuous_input p).measurable
  have ha := measurable_signal K g
  have hU := measurable_mulVec R.U
  have hUU : R.U * star R.U = 1 := Matrix.mem_unitaryGroup_iff.mp R.hU
  have h1 : ∀ z, (fun i => ⟪g i, K (R.input p z)⟫_ℂ) =
      R.U.mulVec fun i => ((√(p i) * R.σ i : ℝ) : ℂ) * z i := by
    intro z
    have h2 : (star R.U).mulVec (fun i => ⟪g i, K (R.input p z)⟫_ℂ) =
        fun i => ((√(p i) * R.σ i : ℝ) : ℂ) * z i := by
      funext i
      rw [← R.coord, R.inner_h, R.inner_input hσ]
    rw [← h2, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h0 : ((noiseLaw n).map (R.input p)).prod (noiseLaw n) =
      ((noiseLaw n).prod (noiseLaw n)).map (Prod.map (R.input p) fun z => R.U.mulVec z) := by
    rw [← Measure.map_prod_map _ _ hX hU, noiseLaw_map_unitary R.U R.hU]
  have hm1 : Measurable fun q : E × (Fin n → ℂ) => (q.1, (fun i => ⟪g i, K q.1⟫_ℂ) + q.2) :=
    measurable_fst.prodMk ((ha.comp measurable_fst).add measurable_snd)
  have hs : Measurable fun (q : (Fin n → ℂ) × (Fin n → ℂ)) (i : Fin n) =>
      ((√(p i) * R.σ i : ℝ) : ℂ) * q.1 i + q.2 i := by fun_prop
  have h3 : R.ref p = ((noiseLaw n).map fun z i => (√(1 + (√(p i) * R.σ i) ^ 2) : ℂ) * z i).map
      fun z => R.U.mulVec z := by
    rw [Measure.map_map hU (by fun_prop), ref]
    congr 1
    funext z
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (hp _)]
  rw [h3, ← noiseLaw_pair, Measure.map_map hU hs, Measure.snd, channelLaw, h0,
    Measure.map_map hm1 (hX.prodMap hU), Measure.map_map measurable_snd (hm1.comp (hX.prodMap hU))]
  congr 1
  funext q
  change (fun i => ⟪g i, K (R.input p q.1)⟫_ℂ) + R.U.mulVec q.2 = R.U.mulVec _
  rw [h1, ← Matrix.mulVec_add]
  rfl

/-- The information of the Gaussian input. -/
private theorem mutualInfo_input (R : RotatedFrame K g) (hσ : ∀ i, 0 < R.σ i) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    mutualInfo (channelLaw ((noiseLaw n).map (R.input p)) fun x i => ⟪g i, K x⟫_ℂ) =
      ENNReal.ofReal (∑ i, Real.log (1 + p i * R.σ i ^ 2)) := by
  have i1 := R.isProbabilityMeasure_input p
  have i2 := R.isProbabilityMeasure_ref p
  have h := mutualInfo_add_klDiv ((noiseLaw n).map (R.input p)) (fun x i => ⟪g i, K x⟫_ℂ)
    (measurable_signal K g) (R.ref p)
  rw [R.channelLaw_input_snd hσ p hp, klDiv_self, add_zero] at h
  rw [h, R.lintegral_klDiv_ref _ p hp (R.lintegral_energy_input hσ p hp)]

end RotatedFrame

/-- The channel seen through a finite orthonormal family `g`. There are numbers `σ i`, at most the singular numbers, whose
product bounds all determinants with `g` on the output side. Every input law of power at most `P` has at most the
information `∑ ln (1 + p i σ i²)` for some division `p` of the power, and if all `σ i` are positive, every division `p`
has an input law of power `∑ p i` with at least this information. -/
theorem exists_channel_data (K : E →L[ℂ] F) (n : ℕ) (g : Fin n → F) (hg : Orthonormal ℂ g) :
    letI : MeasurableSpace E := borel E
    ∃ σ : Fin n → ℝ, (∀ i, 0 ≤ σ i) ∧ (∀ i, σ i ≤ snum K i) ∧
      (∀ v : Fin n → E, Orthonormal ℂ v → ‖(frameMatrix K g v).det‖ ≤ ∏ i, σ i) ∧
      (∀ (P : ℝ) (π : Measure E), 0 ≤ P → IsProbabilityMeasure π → ∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P →
        ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ P ∧
          mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ) ≤
            ENNReal.ofReal (∑ i, Real.log (1 + p i * σ i ^ 2))) ∧
      ((∀ i, 0 < σ i) → ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
        ∃ π : Measure E, IsProbabilityMeasure π ∧ ∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal (∑ i, p i) ∧
          ENNReal.ofReal (∑ i, Real.log (1 + p i * σ i ^ 2)) ≤
            mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ)) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨R⟩ := exists_rotatedFrame K g hg
  refine ⟨R.σ, R.nonneg, R.le_snum, R.norm_det_le, ?_, ?_⟩
  · intro P π hP hπ hpow
    exact R.exists_power_division P hP π hpow
  · intro hσ p hp
    exact ⟨(noiseLaw n).map (R.input p), R.isProbabilityMeasure_input p, (R.lintegral_input hσ p hp).le,
      (R.mutualInfo_input hσ p hp).ge⟩

/-- Spectral data for a reference Gaussian output law.

The energies are the squared coefficients in the nonzero right singular
directions, extended by zero. Thus their sum is bounded by Bessel's inequality.
The final equality is the diagonal Gaussian divergence formula transported
through the unitary output change of coordinates. -/
private theorem exists_channel_spectral_data
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (g : Fin n → F) (hg : Orthonormal ℂ g) :
    ∃ (σ : ℕ → ℝ) (e : E → ℕ → ℝ) (Q : Measure (Fin n → ℂ)),
      (∀ j < n, 0 ≤ σ j) ∧
      (∀ j < n, σ j ≤ snum K j) ∧
      (∀ x j, 0 ≤ e x j) ∧
      (∀ x, ∑ j ∈ Finset.range n, e x j ≤ ‖x‖ ^ 2) ∧
      IsProbabilityMeasure Q ∧
      ∀ x : E,
        klDiv
            ((noiseLaw n).map fun z => (fun i => ⟪g i, K x⟫_ℂ) + z) Q =
          ENNReal.ofReal
            (∑ j ∈ Finset.range n,
              (Real.log (1 + P * σ j ^ 2) +
                (1 + σ j ^ 2 * e x j) / (1 + P * σ j ^ 2) - 1)) := by
  classical
  obtain ⟨R⟩ := exists_rotatedFrame K g hg
  refine ⟨fun j => if h : j < n then R.σ ⟨j, h⟩ else 0, fun x j => if h : j < n then R.energy x ⟨j, h⟩ else 0,
    R.ref fun _ => P, ?_, ?_, ?_, ?_, R.isProbabilityMeasure_ref _, ?_⟩
  · intro j hj
    simp only [hj, dite_true]
    exact R.nonneg _
  · intro j hj
    simp only [hj, dite_true]
    exact R.le_snum ⟨j, hj⟩
  · intro x j
    dsimp only
    split_ifs
    exacts [R.energy_nonneg _ _, le_rfl]
  · intro x
    rw [Finset.sum_range]
    simpa using R.sum_energy_le x
  · intro x
    rw [R.klDiv_ref _ (fun _ => hP.le), Finset.sum_range]
    simp

/-- The spectral part of the upper bound: a reference output law with a
pointwise divergence estimate. This does not depend on the input law. -/
private theorem exists_channel_reference
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (g : Fin n → F) (hg : Orthonormal ℂ g) :
    ∃ Q : Measure (Fin n → ℂ), IsProbabilityMeasure Q ∧
      ∀ x : E,
        klDiv
            ((noiseLaw n).map fun z => (fun i => ⟪g i, K x⟫_ℂ) + z) Q ≤
          (∑ j ∈ Finset.range n,
            ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2))) +
            (ENNReal.ofReal P)⁻¹ * ‖x‖ₑ ^ 2 := by
  classical
  obtain ⟨σ, e, Q, hσ0, hσle, he0, henergy, hQ, hKL⟩ :=
    exists_channel_spectral_data K P hP n g hg
  refine ⟨Q, hQ, ?_⟩
  intro x
  have hlog_nonneg (j : ℕ) :
      0 ≤ Real.log (1 + P * snum K j ^ 2) := by
    apply Real.log_nonneg
    have h := mul_nonneg hP.le (sq_nonneg (snum K j))
    linarith
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2) :=
    Finset.sum_nonneg fun j _ => hlog_nonneg j
  have hreal :
      (∑ j ∈ Finset.range n,
        (Real.log (1 + P * σ j ^ 2) +
          (1 + σ j ^ 2 * e x j) / (1 + P * σ j ^ 2) - 1)) ≤
        (∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2)) +
          ‖x‖ ^ 2 / P := by
    calc
      (∑ j ∈ Finset.range n,
          (Real.log (1 + P * σ j ^ 2) +
            (1 + σ j ^ 2 * e x j) / (1 + P * σ j ^ 2) - 1)) ≤
          ∑ j ∈ Finset.range n,
            (Real.log (1 + P * snum K j ^ 2) + e x j / P) := by
        apply Finset.sum_le_sum
        intro j hj
        exact gaussian_scalar_le P (σ j) (snum K j) (e x j) hP
          (hσ0 j (Finset.mem_range.mp hj))
          (hσle j (Finset.mem_range.mp hj)) (he0 x j)
      _ = (∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2)) +
          (∑ j ∈ Finset.range n, e x j) / P := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2)) +
          ‖x‖ ^ 2 / P :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_right (henergy x) hP.le)
  have hnorm :
      ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
    simp only [pow_two, ENNReal.ofReal_mul (norm_nonneg x), ofReal_norm]
  rw [hKL x]
  calc
    ENNReal.ofReal
        (∑ j ∈ Finset.range n,
          (Real.log (1 + P * σ j ^ 2) +
            (1 + σ j ^ 2 * e x j) / (1 + P * σ j ^ 2) - 1)) ≤
        ENNReal.ofReal
          ((∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2)) +
            ‖x‖ ^ 2 / P) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal
          (∑ j ∈ Finset.range n, Real.log (1 + P * snum K j ^ 2)) +
          ENNReal.ofReal (‖x‖ ^ 2 / P) :=
      ENNReal.ofReal_add hsum_nonneg (div_nonneg (sq_nonneg ‖x‖) hP.le)
    _ = (∑ j ∈ Finset.range n,
          ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2))) +
          (ENNReal.ofReal P)⁻¹ * ‖x‖ₑ ^ 2 := by
      congr 1
      · exact ENNReal.ofReal_sum_of_nonneg fun j _ => hlog_nonneg j
      · rw [ENNReal.ofReal_div_of_pos hP, hnorm, div_eq_mul_inv, mul_comm]

/-- The remaining upper-bound problem, for a fixed finite family and input law. -/
private theorem channel_mutualInfo_le
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (g : Fin n → F) (hg : Orthonormal ℂ g) :
    letI : MeasurableSpace E := borel E
    ∀ (π : Measure E), IsProbabilityMeasure π →
      (∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P) →
      mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ) ≤
        1 + ∑ j ∈ Finset.range n,
          ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2)) := by
  classical
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  intro π hπ hpower
  letI : IsProbabilityMeasure π := hπ
  obtain ⟨Q, hQ, hbound⟩ := exists_channel_reference K P hP n g hg
  letI : IsProbabilityMeasure Q := hQ
  let S : ℝ≥0∞ :=
    ∑ j ∈ Finset.range n,
      ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2))
  have ha : Measurable (fun x : E => fun i : Fin n => ⟪g i, K x⟫_ℂ) := by
    apply Continuous.measurable
    fun_prop
  have hnorm : Measurable (fun x : E => ‖x‖ₑ ^ 2) := by
    fun_prop
  have hp0 : ENNReal.ofReal P ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hP).ne'
  calc
    mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ) ≤
        ∫⁻ x,
          klDiv
            ((noiseLaw n).map fun z => (fun i => ⟪g i, K x⟫_ℂ) + z) Q ∂π :=
      mutualInfo_le_lintegral π (fun x i => ⟪g i, K x⟫_ℂ) ha Q
    _ ≤ ∫⁻ x, S + (ENNReal.ofReal P)⁻¹ * ‖x‖ₑ ^ 2 ∂π :=
      lintegral_mono hbound
    _ = S + (ENNReal.ofReal P)⁻¹ * (∫⁻ x, ‖x‖ₑ ^ 2 ∂π) := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul _ hnorm]
      simp
    _ ≤ S + (ENNReal.ofReal P)⁻¹ * ENNReal.ofReal P := by
      gcongr
    _ = 1 + S := by
      rw [ENNReal.inv_mul_cancel hp0 ENNReal.ofReal_ne_top, add_comm]

/-- The deterministic logarithmic estimate converting a Gaussian information
sum into the determinant lower bound. -/
private theorem gaussian_logdet_le_sum
    (n : ℕ) (a : ℝ) (ha : 0 < a)
    (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    (n : ℝ) * Real.log a + 2 * Real.log (∏ i, σ i) ≤
      ∑ i, Real.log (1 + a * σ i ^ 2) := by
  classical
  have hprodlog :
      Real.log (∏ i, σ i) = ∑ i, Real.log (σ i) := by
    apply Real.log_prod
    intro i hi
    exact ne_of_gt (hσ i)
  have hconstant :
      (n : ℝ) * Real.log a = ∑ _i : Fin n, Real.log a := by
    simp [nsmul_eq_mul]
  rw [hprodlog, Finset.mul_sum, hconstant, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hpos : 0 < a * σ i ^ 2 :=
    mul_pos ha (pow_pos (hσ i) 2)
  calc
    Real.log a + 2 * Real.log (σ i) =
        Real.log (a * σ i ^ 2) := by
      rw [Real.log_mul (ne_of_gt ha) (pow_ne_zero 2 (ne_of_gt (hσ i))),
        Real.log_pow]
      norm_num
    _ ≤ Real.log (1 + a * σ i ^ 2) :=
      Real.log_le_log hpos (by linarith)

/-- The finite-dimensional Gaussian construction needed for the lower bound.
The numbers `σ` have a product at least the frame determinant, and the input
law achieves at least the corresponding Gaussian information sum. -/
private theorem exists_frame_gaussian_input
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (hn : 0 < n) (u : Fin n → F) (v : Fin n → E)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hdet : 0 < ‖(frameMatrix K u v).det‖) :
    letI : MeasurableSpace E := borel E
    ∃ (σ : Fin n → ℝ) (π : Measure E),
      (∀ i, 0 < σ i) ∧
      ‖(frameMatrix K u v).det‖ ≤ ∏ i, σ i ∧
      IsProbabilityMeasure π ∧
      (∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P) ∧
      ENNReal.ofReal
          (∑ i, Real.log (1 + (P / n) * σ i ^ 2)) ≤
        mutualInfo (channelLaw π fun x i => ⟪u i, K x⟫_ℂ) := by
  letI : MeasurableSpace E := borel E
  obtain ⟨σ, hσ0, -, hσdet, -, hinput⟩ := exists_channel_data K n u hu
  have hσ : ∀ i, 0 < σ i := by
    intro i
    refine (hσ0 i).lt_of_ne fun h => ?_
    have h1 : ∏ i, σ i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
    have h2 := hσdet v hv
    linarith
  obtain ⟨π, hπ, hpower, hinfo⟩ :=
    hinput hσ (fun _ => P / n) fun _ => div_nonneg hP.le (Nat.cast_nonneg n)
  refine ⟨σ, π, hσ, hσdet v hv, hπ, ?_, hinfo⟩
  have h1 : ∑ _i : Fin n, P / n = P := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rwa [h1] at hpower

/-- The remaining lower-bound problem: a Gaussian input supported on a fixed
finite-dimensional input frame gives the determinant bound. -/
private theorem exists_frame_input
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (hn : 0 < n) (u : Fin n → F) (v : Fin n → E)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hdet : 0 < ‖(frameMatrix K u v).det‖) :
    letI : MeasurableSpace E := borel E
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      (∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P) ∧
      ENNReal.ofReal
          ((n : ℝ) * Real.log (P / n) +
            2 * Real.log ‖(frameMatrix K u v).det‖) ≤
        mutualInfo (channelLaw π fun x i => ⟪u i, K x⟫_ℂ) := by
  classical
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  by_cases hnonpos :
      (n : ℝ) * Real.log (P / n) +
        2 * Real.log ‖(frameMatrix K u v).det‖ ≤ 0
  · refine ⟨Measure.dirac (0 : E), inferInstance, ?_, ?_⟩
    · simp
    · rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
      exact bot_le
  · obtain ⟨σ, π, hσ, hprod, hπ, hpower, hinfo⟩ :=
      exists_frame_gaussian_input K P hP n hn u v hu hv hdet
    refine ⟨π, hπ, hpower, ?_⟩
    have hlogbound :
        (n : ℝ) * Real.log (P / n) +
            2 * Real.log ‖(frameMatrix K u v).det‖ ≤
          ∑ i, Real.log (1 + (P / n) * σ i ^ 2) := by
      have h1 := gaussian_logdet_le_sum n (P / n)
        (div_pos hP (Nat.cast_pos.mpr hn)) σ hσ
      have h2 := Real.log_le_log hdet hprod
      linarith
    exact (ENNReal.ofReal_le_ofReal hlogbound).trans hinfo

private theorem frame_log_le_capacity
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P)
    (n : ℕ) (hn : 0 < n) (u : Fin n → F) (v : Fin n → E)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hdet : 0 < ‖(frameMatrix K u v).det‖) :
    ENNReal.ofReal
        ((n : ℝ) * Real.log (P / n) +
          2 * Real.log ‖(frameMatrix K u v).det‖) ≤
      capacity K P := by
  classical
  letI : MeasurableSpace E := borel E
  obtain ⟨π, hπ, hpower, hinfo⟩ :=
    exists_frame_input K P hP n hn u v hu hv hdet
  refine hinfo.trans ?_
  unfold capacity
  exact le_iSup_of_le n <|
    le_iSup_of_le u <|
      le_iSup_of_le hu <|
        le_iSup_of_le π <|
          le_iSup_of_le hπ <|
            le_iSup_of_le hpower le_rfl

theorem capacity_le (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P) :
    capacity K P ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2)) := by
  classical
  letI : MeasurableSpace E := borel E
  unfold capacity
  refine iSup_le fun n => iSup_le fun g => iSup_le fun hg =>
    iSup_le fun π => iSup_le fun hπ => iSup_le fun hpower => ?_
  have hsum :
      (∑ j ∈ Finset.range n,
        ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2))) ≤
        ∑' j : ℕ, ENNReal.ofReal (Real.log (1 + P * snum K j ^ 2)) := by
    apply ENNReal.sum_le_tsum
  exact (channel_mutualInfo_le K P hP n g hg π hπ hpower).trans
    (add_le_add (le_refl (1 : ℝ≥0∞)) hsum)

theorem ofReal_le_capacity (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P) (n : ℕ) (hn : ∀ j < n, 0 < snum K j) :
    ENNReal.ofReal (n * Real.log (P / n) + 2 * ∑ j ∈ Finset.range n, Real.log (snum K j)) ≤ capacity K P := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp
  by_cases hcap : capacity K P = ⊤
  · simp [hcap]
  let b : ℝ := (n : ℝ) * Real.log (P / n)
  let c : ℝ := (capacity K P).toReal
  let D : Set ℝ :=
    {d | ∃ (v : Fin n → E) (u : Fin n → F),
      Orthonormal ℂ v ∧ Orthonormal ℂ u ∧
        d = ‖(frameMatrix K u v).det‖}
  have hprod : 0 < ∏ j ∈ Finset.range n, snum K j := by
    exact Finset.prod_pos fun j hj => hn j (Finset.mem_range.mp hj)
  have hDpos : 0 < sSup D := by
    change 0 < frameDet K n
    rw [← prod_snum_eq_frameDet K n]
    exact hprod
  have hDne : D.Nonempty := by
    by_contra h
    have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hDempty, Real.sSup_empty] at hDpos
    linarith
  have hframe : frameDet K n ≤ Real.exp ((c - b) / 2) := by
    change sSup D ≤ _
    refine csSup_le hDne ?_
    rintro d ⟨v, u, hv, hu, rfl⟩
    by_cases hd : 0 < ‖(frameMatrix K u v).det‖
    · have hbound :
          ENNReal.ofReal
              (b + 2 * Real.log ‖(frameMatrix K u v).det‖) ≤
            capacity K P := by
        simpa only [b] using
          frame_log_le_capacity K P hP n (Nat.pos_of_ne_zero hn0) u v hu hv hd
      have hreal :
          b + 2 * Real.log ‖(frameMatrix K u v).det‖ ≤ c := by
        by_cases hnonneg :
            0 ≤ b + 2 * Real.log ‖(frameMatrix K u v).det‖
        · have ht := ENNReal.toReal_mono hcap hbound
          simpa only [ENNReal.toReal_ofReal hnonneg] using ht
        · have hc : 0 ≤ c := ENNReal.toReal_nonneg
          linarith
      calc
        ‖(frameMatrix K u v).det‖ =
            Real.exp (Real.log ‖(frameMatrix K u v).det‖) :=
          (Real.exp_log hd).symm
        _ ≤ Real.exp ((c - b) / 2) := by
          apply Real.exp_le_exp.mpr
          linarith
    · exact le_trans (le_of_not_gt hd) (Real.exp_pos _).le
  have hprod_le :
      (∏ j ∈ Finset.range n, snum K j) ≤ Real.exp ((c - b) / 2) := by
    rw [prod_snum_eq_frameDet K n]
    exact hframe
  have hlog :
      Real.log (∏ j ∈ Finset.range n, snum K j) =
        ∑ j ∈ Finset.range n, Real.log (snum K j) := by
    apply Real.log_prod
    intro j hj
    exact ne_of_gt (hn j (Finset.mem_range.mp hj))
  have hlog_le :
      Real.log (∏ j ∈ Finset.range n, snum K j) ≤ (c - b) / 2 := by
    calc
      Real.log (∏ j ∈ Finset.range n, snum K j) ≤
          Real.log (Real.exp ((c - b) / 2)) :=
        Real.log_le_log hprod hprod_le
      _ = (c - b) / 2 := Real.log_exp _
  rw [hlog] at hlog_le
  have hvalue :
      (n : ℝ) * Real.log (P / n) +
          2 * ∑ j ∈ Finset.range n, Real.log (snum K j) ≤ c := by
    dsimp only [b] at hlog_le
    linarith
  calc
    ENNReal.ofReal
        ((n : ℝ) * Real.log (P / n) +
          2 * ∑ j ∈ Finset.range n, Real.log (snum K j)) ≤
        ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal hvalue
    _ = capacity K P := ENNReal.ofReal_toReal hcap

end MaxwellCapacity
