/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumBridge

/-! The product of the first `n` singular numbers is the largest `n × n` determinant, and Horn's product inequality. -/

@[expose] public section

open scoped InnerProductSpace

namespace MaxwellCapacity

section
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

private lemma snum_nonneg_aux (T : E →L[𝕜] F) (n : ℕ) :
    0 ≤ snum T n := by
  unfold snum
  apply le_csInf
  · refine ⟨‖T - (0 : E →L[𝕜] F)‖, ?_⟩
    refine ⟨0, ?_, rfl⟩
    simp
  · rintro c ⟨R, _, rfl⟩
    exact norm_nonneg _

/-- Each admissible finite-rank approximation bounds the singular number above. -/
private lemma snum_le_norm_sub_aux
    (T : E →L[𝕜] F) {n : ℕ} (R : E →L[𝕜] F)
    (hR : LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal)) :
    snum T n ≤ ‖T - R‖ := by
  unfold snum
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q, _, rfl⟩
    exact norm_nonneg _
  · exact ⟨R, hR, rfl⟩

private lemma snum_le_norm_aux (T : E →L[𝕜] F) (n : ℕ) :
    snum T n ≤ ‖T‖ := by
  simpa using
    (snum_le_norm_sub_aux T (n := n) (0 : E →L[𝕜] F) (by simp))

/-- The only rank-zero approximation is the zero operator. -/
private lemma snum_zero_aux (T : E →L[𝕜] F) :
    snum T 0 = ‖T‖ := by
  apply le_antisymm
  · exact snum_le_norm_aux T 0
  · unfold snum
    apply le_csInf
    · refine ⟨‖T - (0 : E →L[𝕜] F)‖, ?_⟩
      refine ⟨0, ?_, rfl⟩
      simp
    · rintro c ⟨R, hR, rfl⟩
      have hrank : LinearMap.rank (R : E →ₗ[𝕜] F) = 0 :=
        le_antisymm (by simpa using hR) zero_le
      have hrange : LinearMap.range (R : E →ₗ[𝕜] F) = ⊥ := by
        simpa using hrank
      have hRzero : R = 0 := by
        ext x
        have hx : R x ∈ LinearMap.range (R : E →ₗ[𝕜] F) := ⟨x, rfl⟩
        rw [hrange] at hx
        simpa using hx
      simp [hRzero]

/-- An invertible frame matrix forces independence of its input family. -/
private lemma frameMatrix_det_ne_zero_linearIndependent_right_aux
    (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) {v : Fin n → E}
    (hdet : (frameMatrix T u v).det ≠ 0) :
    LinearIndependent 𝕜 v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin n) (Fin n) 𝕜 := frameMatrix T u v
  have hMc : M.mulVec c = 0 := by
    ext i
    change (∑ j : Fin n, ⟪u i, T (v j)⟫_𝕜 * c j) = 0
    calc
      (∑ j : Fin n, ⟪u i, T (v j)⟫_𝕜 * c j) =
          ⟪u i, T (∑ j : Fin n, c j • v j)⟫_𝕜 := by
            simp [inner_sum, inner_smul_right, mul_comm]
      _ = 0 := by
        rw [hc]
        simp
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hc0 : c = 0 := by
    calc
      c = (1 : Matrix (Fin n) (Fin n) 𝕜).mulVec c := by simp
      _ = (M⁻¹ * M).mulVec c := by rw [hinv]
      _ = (M⁻¹).mulVec (M.mulVec c) := by
        simp only [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hMc]
        simp
  exact fun i => congrFun hc0 i

/-
The geometric existence step is confined to the finite-dimensional
span of a linearly independent family.
-/
private lemma exists_orthonormal_basis_span_aux
    {n : ℕ} {z : Fin n → F} (hz : LinearIndependent 𝕜 z) :
    Nonempty (OrthonormalBasis (Fin n) 𝕜
      (Submodule.span 𝕜 (Set.range z))) := by
  classical
  letI : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range z)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  have hdim :
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range z)) =
        Fintype.card (Fin n) :=
    finrank_span_eq_card hz
  let z' : Fin n → Submodule.span 𝕜 (Set.range z) :=
    fun i => ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩
  first
  | exact ⟨gramSchmidtOrthonormalBasis hdim z'⟩
  | exact ⟨InnerProductSpace.gramSchmidtOrthonormalBasis hdim z'⟩

private lemma orthonormal_expansion_of_linearIndependent_aux
    {n : ℕ} {z : Fin n → F} (hz : LinearIndependent 𝕜 z) :
    ∃ w : Fin n → F, Orthonormal 𝕜 w ∧
      ∀ j, z j = ∑ k : Fin n, ⟪w k, z j⟫_𝕜 • w k := by
  classical
  obtain ⟨b⟩ := exists_orthonormal_basis_span_aux hz
  refine ⟨(fun i => (b i : F)), ?_, ?_⟩
  · exact b.orthonormal
  · intro j
    let x : Submodule.span 𝕜 (Set.range z) :=
      ⟨z j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hsum :
        (∑ k : Fin n, ⟪b k, x⟫_𝕜 • b k) = x := by
      simpa using b.sum_repr' x
    have hcoe := congrArg
      (fun y : Submodule.span 𝕜 (Set.range z) => (y : F)) hsum
    simpa [x] using hcoe.symm

/-- Every determinant of `T` between orthonormal frames is at most the product of the singular numbers. -/
theorem norm_det_frameMatrix_le (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖(frameMatrix T u v).det‖ ≤ ∏ j ∈ Finset.range n, snum T j := norm_det_frameMatrix_le_prod T hu hv

private lemma frameMatrix_det_ne_zero_linearIndependent_left_aux
    (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F} (v : Fin n → E)
    (hdet : (frameMatrix T u v).det ≠ 0) :
    LinearIndependent 𝕜 u := by
  classical
  have hadj :
      frameMatrix T.adjoint v u = (frameMatrix T u v).conjTranspose := by
    ext i j
    change ⟪v i, T.adjoint (u j)⟫_𝕜 =
      star ⟪u j, T (v i)⟫_𝕜
    rw [ContinuousLinearMap.adjoint_inner_right]
    first
    | exact (inner_conj_symm _ _).symm
    | exact inner_conj_symm _ _
  have hdet' : (frameMatrix T.adjoint v u).det ≠ 0 := by
    rw [hadj, Matrix.det_conjTranspose]
    simpa using hdet
  exact frameMatrix_det_ne_zero_linearIndependent_right_aux T.adjoint v hdet'

private lemma frameMatrix_expansion_left_aux
    (T : E →L[𝕜] F) {n : ℕ}
    (u : Fin n → F) (v : Fin n → E) (w : Fin n → F)
    (hw : ∀ i, u i = ∑ k : Fin n, ⟪w k, u i⟫_𝕜 • w k) :
    frameMatrix T u v =
      (frameMatrix (ContinuousLinearMap.id 𝕜 F) w u).conjTranspose *
        frameMatrix T w v := by
  classical
  ext i j
  change ⟪u i, T (v j)⟫_𝕜 =
    ∑ k : Fin n, star ⟪w k, u i⟫_𝕜 * ⟪w k, T (v j)⟫_𝕜
  calc
    ⟪u i, T (v j)⟫_𝕜 =
        ⟪∑ k : Fin n, ⟪w k, u i⟫_𝕜 • w k, T (v j)⟫_𝕜 :=
      congrArg (fun x : F => ⟪x, T (v j)⟫_𝕜) (hw i)
    _ = ∑ k : Fin n, star ⟪w k, u i⟫_𝕜 * ⟪w k, T (v j)⟫_𝕜 := by
      simp [sum_inner, inner_smul_left]

private lemma frameMatrix_expansion_right_aux
    (T : E →L[𝕜] F) {n : ℕ}
    (u : Fin n → F) (v : Fin n → E) (w : Fin n → E)
    (hw : ∀ j, v j = ∑ k : Fin n, ⟪w k, v j⟫_𝕜 • w k) :
    frameMatrix T u v =
      frameMatrix T u w * frameMatrix (ContinuousLinearMap.id 𝕜 E) w v := by
  classical
  ext i j
  change ⟪u i, T (v j)⟫_𝕜 =
    ∑ k : Fin n, ⟪u i, T (w k)⟫_𝕜 * ⟪w k, v j⟫_𝕜
  calc
    ⟪u i, T (v j)⟫_𝕜 =
        ⟪u i, T (∑ k : Fin n, ⟪w k, v j⟫_𝕜 • w k)⟫_𝕜 :=
      congrArg (fun x : E => ⟪u i, T x⟫_𝕜) (hw j)
    _ = ∑ k : Fin n, ⟪u i, T (w k)⟫_𝕜 * ⟪w k, v j⟫_𝕜 := by
      simp [inner_sum, inner_smul_right, mul_comm]

private lemma norm_det_gram_expansion_aux
    {n : ℕ} (z w : Fin n → F)
    (hw : ∀ j, z j = ∑ k : Fin n, ⟪w k, z j⟫_𝕜 • w k) :
    ‖(Matrix.gram 𝕜 z).det‖ =
      ‖(frameMatrix (ContinuousLinearMap.id 𝕜 F) w z).det‖ ^ 2 := by
  classical
  have hgram :
      Matrix.gram 𝕜 z =
        (frameMatrix (ContinuousLinearMap.id 𝕜 F) w z).conjTranspose *
          frameMatrix (ContinuousLinearMap.id 𝕜 F) w z := by
    change frameMatrix (ContinuousLinearMap.id 𝕜 F) z z = _
    exact frameMatrix_expansion_left_aux
      (ContinuousLinearMap.id 𝕜 F) z z w hw
  rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul]
  simp only [norm_star, pow_two]

private lemma norm_det_frameMatrix_sq_le_of_linearIndependent_right_aux
    (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) (v : Fin n → E)
    (hv : LinearIndependent 𝕜 v) :
    ‖(frameMatrix T u v).det‖ ^ 2 ≤
      (∏ j ∈ Finset.range n, snum T j) ^ 2 *
        ‖(Matrix.gram 𝕜 u).det‖ * ‖(Matrix.gram 𝕜 v).det‖ := by
  classical
  by_cases hdet : (frameMatrix T u v).det = 0
  · rw [hdet]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  have hu : LinearIndependent 𝕜 u :=
    frameMatrix_det_ne_zero_linearIndependent_left_aux T v hdet
  obtain ⟨e, he, hexp⟩ := orthonormal_expansion_of_linearIndependent_aux hu
  obtain ⟨f, hf, hfexp⟩ := orthonormal_expansion_of_linearIndependent_aux hv
  let A : Matrix (Fin n) (Fin n) 𝕜 :=
    frameMatrix (ContinuousLinearMap.id 𝕜 F) e u
  let B : Matrix (Fin n) (Fin n) 𝕜 :=
    frameMatrix (ContinuousLinearMap.id 𝕜 E) f v
  let N : Matrix (Fin n) (Fin n) 𝕜 := frameMatrix T e f
  have hfactor : frameMatrix T u v = A.conjTranspose * N * B := by
    dsimp only [A, N, B]
    rw [frameMatrix_expansion_right_aux T u v f hfexp,
      frameMatrix_expansion_left_aux T u f e hexp]
  have hnorm :
      ‖(frameMatrix T u v).det‖ = ‖A.det‖ * ‖N.det‖ * ‖B.det‖ := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [norm_mul, norm_star]
  have hgramu : ‖(Matrix.gram 𝕜 u).det‖ = ‖A.det‖ ^ 2 :=
    norm_det_gram_expansion_aux u e hexp
  have hgramv : ‖(Matrix.gram 𝕜 v).det‖ = ‖B.det‖ ^ 2 :=
    norm_det_gram_expansion_aux v f hfexp
  have hbound : ‖N.det‖ ≤ ∏ j ∈ Finset.range n, snum T j :=
    norm_det_frameMatrix_le T he hf
  have hsq : ‖N.det‖ ^ 2 ≤ (∏ j ∈ Finset.range n, snum T j) ^ 2 := by
    have hN : 0 ≤ ‖N.det‖ := norm_nonneg _
    have hP : 0 ≤ ∏ j ∈ Finset.range n, snum T j :=
      Finset.prod_nonneg (fun j _ => snum_nonneg_aux T j)
    nlinarith
  rw [hnorm, hgramu, hgramv]
  calc
    (‖A.det‖ * ‖N.det‖ * ‖B.det‖) ^ 2 =
        ‖N.det‖ ^ 2 * ‖A.det‖ ^ 2 * ‖B.det‖ ^ 2 := by ring
    _ ≤ (∏ j ∈ Finset.range n, snum T j) ^ 2 *
        ‖A.det‖ ^ 2 * ‖B.det‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (sq_nonneg _)

/-- The same for arbitrary families, with their Gram determinants. -/
theorem norm_det_frameMatrix_sq_le (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) (v : Fin n → E) :
    ‖(frameMatrix T u v).det‖ ^ 2 ≤
      (∏ j ∈ Finset.range n, snum T j) ^ 2 * ‖(Matrix.gram 𝕜 u).det‖ * ‖(Matrix.gram 𝕜 v).det‖ := by
  classical
  by_cases hv : LinearIndependent 𝕜 v
  · exact norm_det_frameMatrix_sq_le_of_linearIndependent_right_aux T u v hv
  · have hzero : (frameMatrix T u v).det = 0 := by
      by_contra hdet
      exact hv (frameMatrix_det_ne_zero_linearIndependent_right_aux T u hdet)
    rw [hzero]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (norm_nonneg _)

private lemma frameDet_values_bddAbove_aux (T : E →L[𝕜] F) (n : ℕ) :
    BddAbove {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → F),
      Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
        c = ‖(frameMatrix T u v).det‖} := by
  refine ⟨∏ j ∈ Finset.range n, snum T j, ?_⟩
  rintro c ⟨v, u, hv, hu, rfl⟩
  exact norm_det_frameMatrix_le T hu hv

private lemma frameDet_nonneg_aux (T : E →L[𝕜] F) (n : ℕ) :
    0 ≤ frameDet T n := by
  classical
  let D : Set ℝ := {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → F),
    Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
      c = ‖(frameMatrix T u v).det‖}
  change 0 ≤ sSup D
  by_cases hD : D.Nonempty
  · obtain ⟨c, hc⟩ := hD
    have hc0 : 0 ≤ c := by
      rcases hc with ⟨v, u, hv, hu, rfl⟩
      exact norm_nonneg _
    exact hc0.trans (le_csSup (frameDet_values_bddAbove_aux T n) hc)
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
    simp [hDempty, Real.sSup_empty]

/-- Each orthonormal frame contributes a value to the defining supremum. -/
private lemma norm_det_frameMatrix_le_frameDet_aux
    (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖(frameMatrix T u v).det‖ ≤ frameDet T n := by
  apply le_csSup (frameDet_values_bddAbove_aux T n)
  exact ⟨v, u, hv, hu, rfl⟩

/--
The Gram-determinant bound also holds with `frameDet` itself.
This uses only orthonormal expansion and the definition of the supremum,
not the product formula.
-/
private lemma norm_det_frameMatrix_sq_le_frameDet_aux
    (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) (v : Fin n → E) :
    ‖(frameMatrix T u v).det‖ ^ 2 ≤
      frameDet T n ^ 2 * ‖(Matrix.gram 𝕜 u).det‖ *
        ‖(Matrix.gram 𝕜 v).det‖ := by
  classical
  by_cases hdet : (frameMatrix T u v).det = 0
  · rw [hdet]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  have hu : LinearIndependent 𝕜 u :=
    frameMatrix_det_ne_zero_linearIndependent_left_aux T v hdet
  have hv : LinearIndependent 𝕜 v :=
    frameMatrix_det_ne_zero_linearIndependent_right_aux T u hdet
  obtain ⟨e, he, hexp⟩ := orthonormal_expansion_of_linearIndependent_aux hu
  obtain ⟨f, hf, hfexp⟩ := orthonormal_expansion_of_linearIndependent_aux hv
  let A : Matrix (Fin n) (Fin n) 𝕜 :=
    frameMatrix (ContinuousLinearMap.id 𝕜 F) e u
  let B : Matrix (Fin n) (Fin n) 𝕜 :=
    frameMatrix (ContinuousLinearMap.id 𝕜 E) f v
  let N : Matrix (Fin n) (Fin n) 𝕜 := frameMatrix T e f
  have hfactor : frameMatrix T u v = A.conjTranspose * N * B := by
    dsimp only [A, N, B]
    rw [frameMatrix_expansion_right_aux T u v f hfexp,
      frameMatrix_expansion_left_aux T u f e hexp]
  have hnorm :
      ‖(frameMatrix T u v).det‖ = ‖A.det‖ * ‖N.det‖ * ‖B.det‖ := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [norm_mul, norm_star]
  have hgramu : ‖(Matrix.gram 𝕜 u).det‖ = ‖A.det‖ ^ 2 :=
    norm_det_gram_expansion_aux u e hexp
  have hgramv : ‖(Matrix.gram 𝕜 v).det‖ = ‖B.det‖ ^ 2 :=
    norm_det_gram_expansion_aux v f hfexp
  have hbound : ‖N.det‖ ≤ frameDet T n :=
    norm_det_frameMatrix_le_frameDet_aux T he hf
  have hsq : ‖N.det‖ ^ 2 ≤ frameDet T n ^ 2 := by
    have hN : 0 ≤ ‖N.det‖ := norm_nonneg _
    have hD : 0 ≤ frameDet T n := frameDet_nonneg_aux T n
    nlinarith
  rw [hnorm, hgramu, hgramv]
  calc
    (‖A.det‖ * ‖N.det‖ * ‖B.det‖) ^ 2 =
        ‖N.det‖ ^ 2 * ‖A.det‖ ^ 2 * ‖B.det‖ ^ 2 := by ring
    _ ≤ frameDet T n ^ 2 * ‖A.det‖ ^ 2 * ‖B.det‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (sq_nonneg _)

/--
Families with Gram determinants of modulus at most one need not be
orthonormal to give a determinant bounded by `frameDet`.
-/
private lemma norm_det_frameMatrix_le_frameDet_of_gram_le_one_aux
    (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) (v : Fin n → E)
    (hu : ‖(Matrix.gram 𝕜 u).det‖ ≤ 1)
    (hv : ‖(Matrix.gram 𝕜 v).det‖ ≤ 1) :
    ‖(frameMatrix T u v).det‖ ≤ frameDet T n := by
  have hgram :
      ‖(Matrix.gram 𝕜 u).det‖ * ‖(Matrix.gram 𝕜 v).det‖ ≤ 1 := by
    calc
      ‖(Matrix.gram 𝕜 u).det‖ * ‖(Matrix.gram 𝕜 v).det‖ ≤
          1 * ‖(Matrix.gram 𝕜 v).det‖ :=
        mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ ≤ 1 := by simpa using hv
  have hsq :
      ‖(frameMatrix T u v).det‖ ^ 2 ≤ frameDet T n ^ 2 := by
    calc
      ‖(frameMatrix T u v).det‖ ^ 2 ≤
          frameDet T n ^ 2 * ‖(Matrix.gram 𝕜 u).det‖ *
            ‖(Matrix.gram 𝕜 v).det‖ :=
        norm_det_frameMatrix_sq_le_frameDet_aux T u v
      _ = frameDet T n ^ 2 *
          (‖(Matrix.gram 𝕜 u).det‖ * ‖(Matrix.gram 𝕜 v).det‖) :=
        mul_assoc _ _ _
      _ ≤ frameDet T n ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hgram (sq_nonneg _)
      _ = frameDet T n ^ 2 := mul_one _
  have hM : 0 ≤ ‖(frameMatrix T u v).det‖ := norm_nonneg _
  have hD : 0 ≤ frameDet T n := frameDet_nonneg_aux T n
  nlinarith

/-- Normalized one-vector frames recover the operator norm from below. -/
private lemma norm_le_frameDet_one_aux (T : E →L[𝕜] F) :
    ‖T‖ ≤ frameDet T 1 := by
  classical
  apply T.opNorm_le_bound (frameDet_nonneg_aux T 1)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg (frameDet_nonneg_aux T 1) (norm_nonneg _)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hTxnorm : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr hTx
  let v : Fin 1 → E := fun _ => (‖x‖ : 𝕜)⁻¹ • x
  let u : Fin 1 → F := fun _ => (‖T x‖ : 𝕜)⁻¹ • T x
  have hv : Orthonormal 𝕜 v := by
    constructor
    · intro i
      simp [v, norm_smul, hxnorm]
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  have hu : Orthonormal 𝕜 u := by
    constructor
    · intro i
      simp [u, norm_smul, hTxnorm]
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  have hentry :
      ‖⟪u (0 : Fin 1), T (v (0 : Fin 1))⟫_𝕜‖ * ‖x‖ = ‖T x‖ := by
    calc
      ‖⟪u (0 : Fin 1), T (v (0 : Fin 1))⟫_𝕜‖ * ‖x‖ =
          (‖T x‖⁻¹ * (‖x‖⁻¹ * ‖T x‖ ^ 2)) * ‖x‖ := by
            simp [u, v, map_smul, inner_smul_left, inner_smul_right,
              inner_self_eq_norm_sq_to_K, norm_mul, pow_two, mul_assoc] <;> ring
      _ = ‖T x‖ := by
        field_simp [hxnorm, hTxnorm]
        <;> ring
  have hD : ‖(frameMatrix T u v).det‖ ≤ frameDet T 1 := by
    apply le_csSup (frameDet_values_bddAbove_aux T 1)
    exact ⟨v, u, hv, hu, rfl⟩
  have hD' :
      ‖⟪u (0 : Fin 1), T (v (0 : Fin 1))⟫_𝕜‖ ≤ frameDet T 1 := by
    simpa [frameMatrix, Matrix.det_fin_one] using hD
  calc
    ‖T x‖ =
        ‖⟪u (0 : Fin 1), T (v (0 : Fin 1))⟫_𝕜‖ * ‖x‖ := hentry.symm
    _ ≤ frameDet T 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right hD' (norm_nonneg _)

/-- Schur's formula for a matrix with one more row and one more column. -/
private lemma det_bordered_aux {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (M : Matrix (Fin m) (Fin m) 𝕜)
    (hM : M.det ≠ 0) (hB : ∀ i j : Fin m, B i.castSucc j.castSucc = M i j) :
    B.det = M.det * (B (Fin.last m) (Fin.last m) -
      ∑ i : Fin m, ∑ j : Fin m,
        B (Fin.last m) i.castSucc * (M⁻¹ i j * B j.castSucc (Fin.last m))) := by
  classical
  letI : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hM)
  have hblock : B.submatrix (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) finSumFinEquiv =
      Matrix.fromBlocks M
        (Matrix.of fun (i : Fin m) (_ : Fin 1) => B i.castSucc (Fin.last m))
        (Matrix.of fun (_ : Fin 1) (j : Fin m) => B (Fin.last m) j.castSucc)
        (Matrix.of fun (_ _ : Fin 1) => B (Fin.last m) (Fin.last m)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact hB i j
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) B,
    hblock, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]
  congr 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Appending a vector orthogonal to an orthonormal family. -/
private lemma norm_det_gram_snoc_le_one_aux {m : ℕ} {v : Fin m → E}
    (hv : Orthonormal 𝕜 v) (x : E) (hx : ∀ k, ⟪v k, x⟫_𝕜 = 0) (hx1 : ‖x‖ ≤ 1) :
    ‖(Matrix.gram 𝕜 (Fin.snoc v x : Fin (m + 1) → E)).det‖ ≤ 1 := by
  classical
  rw [det_bordered_aux (Matrix.gram 𝕜 (Fin.snoc v x : Fin (m + 1) → E)) 1 (by simp)
    (fun i j => by
      simp only [Matrix.gram_apply, Fin.snoc_castSucc, Matrix.one_apply]
      exact orthonormal_iff_ite.mp hv i j)]
  simp only [Matrix.gram_apply, Fin.snoc_castSucc, Fin.snoc_last, hx, mul_zero,
    Finset.sum_const_zero, sub_zero, Matrix.det_one, one_mul]
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  exact pow_le_one₀ (norm_nonneg _) hx1

/-- Removing the components along an orthonormal family. -/
private lemma residual_aux {m : ℕ} {v : Fin m → E} (hv : Orthonormal 𝕜 v) (x₀ : E) :
    (∀ k, ⟪v k, x₀ - ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j⟫_𝕜 = 0) ∧
      ‖x₀ - ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j‖ ≤ ‖x₀‖ := by
  classical
  have horth : ∀ k, ⟪v k, x₀ - ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j⟫_𝕜 = 0 := by
    intro k
    rw [inner_sub_right, hv.inner_right_fintype, sub_self]
  refine ⟨horth, ?_⟩
  set x : E := x₀ - ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j with hxdef
  have hself : ⟪x₀, x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    have hx₀ : x₀ = x + ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j := by
      rw [hxdef, sub_add_cancel]
    calc
      ⟪x₀, x⟫_𝕜 = ⟪x + ∑ j : Fin m, ⟪v j, x₀⟫_𝕜 • v j, x⟫_𝕜 :=
        congrArg (fun z : E => ⟪z, x⟫_𝕜) hx₀
      _ = ⟪x, x⟫_𝕜 := by
        rw [inner_add_left, sum_inner]
        simp [inner_smul_left, horth]
  have hsq : ‖x‖ * ‖x‖ ≤ ‖x₀‖ * ‖x‖ := by
    calc
      ‖x‖ * ‖x‖ = ‖⟪x, x⟫_𝕜‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]
      _ = ‖⟪x₀, x⟫_𝕜‖ := by rw [hself]
      _ ≤ ‖x₀‖ * ‖x‖ := norm_inner_le_norm _ _
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))

/-- The finite-rank operator that interpolates `T` on two frames. -/
private lemma exists_interpolating_operator_aux (T : E →L[𝕜] F) {m : ℕ}
    (u : Fin m → F) (v : Fin m → E) (hdet : (frameMatrix T u v).det ≠ 0) :
    ∃ R : E →L[𝕜] F,
      LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (m : Cardinal) ∧
      (∀ z, R z = ∑ i : Fin m, ∑ j : Fin m,
        ((frameMatrix T u v)⁻¹ i j * ⟪u j, T z⟫_𝕜) • T (v i)) ∧
      (∀ k, (T - R) (v k) = 0) ∧
      (∀ k z, ⟪u k, (T - R) z⟫_𝕜 = 0) := by
  classical
  set M : Matrix (Fin m) (Fin m) 𝕜 := frameMatrix T u v with hMdef
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hentry : ∀ i j, ⟪u i, T (v j)⟫_𝕜 = M i j := fun _ _ => rfl
  let R : E →L[𝕜] F := ∑ i : Fin m, ∑ j : Fin m,
    (M⁻¹ i j) • ((innerSL 𝕜 (u j)) ∘L T).smulRight (T (v i))
  have hR : ∀ z, R z = ∑ i : Fin m, ∑ j : Fin m,
      (M⁻¹ i j * ⟪u j, T z⟫_𝕜) • T (v i) := by
    intro z
    simp [R, ContinuousLinearMap.sum_apply, smul_smul]
  refine ⟨R, ?_, hR, ?_, ?_⟩
  · have hrange : LinearMap.range (R : E →ₗ[𝕜] F) ≤
        Submodule.span 𝕜 (Set.range fun i => T (v i)) := by
      rintro _ ⟨z, rfl⟩
      change R z ∈ _
      rw [hR z]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine (Submodule.rank_mono hrange).trans ((rank_span_le _).trans ?_)
    simpa using Cardinal.mk_range_le_lift (f := fun i : Fin m => T (v i))
  · intro k
    have hRk : R (v k) = T (v k) := by
      rw [hR]
      calc
        (∑ i : Fin m, ∑ j : Fin m, (M⁻¹ i j * ⟪u j, T (v k)⟫_𝕜) • T (v i)) =
            ∑ i : Fin m, ((M⁻¹ * M) i k) • T (v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_smul, Matrix.mul_apply]
              rfl
        _ = T (v k) := by
          rw [Matrix.nonsing_inv_mul M hunit]
          simp [Matrix.one_apply]
    rw [ContinuousLinearMap.sub_apply, hRk, sub_self]
  · intro k z
    have hRz : ⟪u k, R z⟫_𝕜 = ⟪u k, T z⟫_𝕜 := by
      rw [hR]
      calc
        ⟪u k, ∑ i : Fin m, ∑ j : Fin m, (M⁻¹ i j * ⟪u j, T z⟫_𝕜) • T (v i)⟫_𝕜 =
            ∑ i : Fin m, ∑ j : Fin m, (M k i * M⁻¹ i j) * ⟪u j, T z⟫_𝕜 := by
              simp only [inner_sum, inner_smul_right, hentry]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = ∑ j : Fin m, ((M * M⁻¹) k j) * ⟪u j, T z⟫_𝕜 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul, Matrix.mul_apply]
        _ = ⟪u k, T z⟫_𝕜 := by
          rw [Matrix.mul_nonsing_inv M hunit]
          simp [Matrix.one_apply]
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, hRz, sub_self]

/-- The bordered determinant is the old one times a matrix entry of `T - R`. -/
private lemma det_frameMatrix_snoc_aux (T R : E →L[𝕜] F) {m : ℕ}
    (u : Fin m → F) (v : Fin m → E) (hdet : (frameMatrix T u v).det ≠ 0)
    (hR : ∀ z, R z = ∑ i : Fin m, ∑ j : Fin m,
      ((frameMatrix T u v)⁻¹ i j * ⟪u j, T z⟫_𝕜) • T (v i)) (x : E) (y : F) :
    (frameMatrix T (Fin.snoc u y : Fin (m + 1) → F) (Fin.snoc v x : Fin (m + 1) → E)).det =
      (frameMatrix T u v).det * ⟪y, (T - R) x⟫_𝕜 := by
  classical
  rw [det_bordered_aux _ (frameMatrix T u v) hdet
    (fun i j => by simp only [frameMatrix, Matrix.of_apply, Fin.snoc_castSucc])]
  congr 1
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, hR x]
  simp only [inner_sum, inner_smul_right]
  have hlast : ∀ i j, frameMatrix T (Fin.snoc u y : Fin (m + 1) → F)
      (Fin.snoc v x : Fin (m + 1) → E) i j =
        ⟪(Fin.snoc u y : Fin (m + 1) → F) i, T ((Fin.snoc v x : Fin (m + 1) → E) j)⟫_𝕜 :=
    fun _ _ => rfl
  simp only [hlast, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/--
The bordered-determinant construction. The appended families need
only have Gram determinants bounded by one: orthogonalization and
normalization are handled separately by the Gram-determinant bound.
-/
private lemma exists_bordered_frame_large_det_aux
    (T : E →L[𝕜] F) {n : ℕ}
    {u : Fin (n + 1) → F} {v : Fin (n + 1) → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hdet : (frameMatrix T u v).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hεs : ε < snum T (n + 1)) :
    ∃ (x : E) (y : F),
      ‖(Matrix.gram 𝕜 (Fin.snoc u y)).det‖ ≤ 1 ∧
      ‖(Matrix.gram 𝕜 (Fin.snoc v x)).det‖ ≤ 1 ∧
      (snum T (n + 1) - ε) * ‖(frameMatrix T u v).det‖ ≤
        ‖(frameMatrix T (Fin.snoc u y) (Fin.snoc v x)).det‖ := by
  classical
  obtain ⟨R, hrank, hR, hRv, hRu⟩ := exists_interpolating_operator_aux T u v hdet
  have hnorm : snum T (n + 1) - ε < ‖T - R‖ :=
    (sub_lt_self _ hε).trans_le (snum_le_norm_sub_aux T R hrank)
  obtain ⟨x₀, hx₀, hlarge⟩ := (T - R).exists_lt_apply_of_lt_opNorm hnorm
  have hwpos : 0 < ‖(T - R) x₀‖ := (sub_pos.mpr hεs).trans hlarge
  set w : F := (T - R) x₀ with hwdef
  let y₀ : F := ((‖w‖ : 𝕜)⁻¹) • w
  have hy₀ : ‖y₀‖ = 1 := by
    simp [y₀, norm_smul, hwpos.ne']
  have hy₀w : ‖⟪y₀, w⟫_𝕜‖ = ‖w‖ := by
    have hw0 : ‖w‖ ≠ 0 := hwpos.ne'
    simp only [y₀, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
      norm_inv, norm_pow, RCLike.norm_ofReal, abs_norm]
    field_simp
  obtain ⟨hxorth, hxnorm⟩ := residual_aux hv x₀
  obtain ⟨hyorth, hynorm⟩ := residual_aux hu y₀
  set x : E := x₀ - ∑ j : Fin (n + 1), ⟪v j, x₀⟫_𝕜 • v j with hxdef
  set y : F := y₀ - ∑ j : Fin (n + 1), ⟪u j, y₀⟫_𝕜 • u j with hydef
  have hTx : (T - R) x = w := by
    rw [hxdef, map_sub, map_sum]
    simp only [map_smul, hRv, smul_zero, Finset.sum_const_zero, sub_zero]
    exact hwdef.symm
  have hyw : ⟪y, w⟫_𝕜 = ⟪y₀, w⟫_𝕜 := by
    have huw : ∀ k, ⟪u k, w⟫_𝕜 = 0 := fun k => hRu k x₀
    rw [hydef, inner_sub_left, sum_inner]
    simp only [inner_smul_left, huw, mul_zero, Finset.sum_const_zero, sub_zero]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · exact norm_det_gram_snoc_le_one_aux hu y hyorth (hynorm.trans hy₀.le)
  · exact norm_det_gram_snoc_le_one_aux hv x hxorth (hxnorm.trans hx₀.le)
  · rw [det_frameMatrix_snoc_aux T R u v hdet hR x y, hTx, hyw, norm_mul, hy₀w, mul_comm]
    exact mul_le_mul_of_nonneg_left hlarge.le (norm_nonneg _)

/--
The geometric core of the lower step, before removing the approximation
parameter. The positive-size case reduces to a bordered determinant.
-/
private lemma snum_sub_mul_norm_det_frameMatrix_le_aux
    (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (ε : ℝ) (hε : 0 < ε) :
    (snum T n - ε) * ‖(frameMatrix T u v).det‖ ≤
      frameDet T (n + 1) := by
  by_cases hs : snum T n ≤ ε
  · exact le_trans
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (norm_nonneg _))
      (frameDet_nonneg_aux T (n + 1))
  by_cases hdet : (frameMatrix T u v).det = 0
  · rw [hdet, norm_zero, mul_zero]
    exact frameDet_nonneg_aux T (n + 1)
  cases n with
  | zero =>
      have hnorm : ‖T‖ - ε ≤ frameDet T 1 :=
        (sub_le_self _ (le_of_lt hε)).trans (norm_le_frameDet_one_aux T)
      simpa [frameMatrix, snum_zero_aux] using hnorm
  | succ n =>
      obtain ⟨x, y, hgu, hgv, hlarge⟩ :=
        exists_bordered_frame_large_det_aux T hu hv hdet ε hε (lt_of_not_ge hs)
      exact hlarge.trans
        (norm_det_frameMatrix_le_frameDet_of_gram_le_one_aux T
          (Fin.snoc u y) (Fin.snoc v x) hgu hgv)

/-- Remove the approximation parameter for each fixed pair of frames. -/
private lemma snum_mul_norm_det_frameMatrix_le_aux
    (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    snum T n * ‖(frameMatrix T u v).det‖ ≤ frameDet T (n + 1) := by
  by_cases hdet : (frameMatrix T u v).det = 0
  · rw [hdet, norm_zero, mul_zero]
    exact frameDet_nonneg_aux T (n + 1)
  have hD : 0 < ‖(frameMatrix T u v).det‖ :=
    norm_pos_iff.mpr hdet
  by_contra hle
  have hgap :
      0 < snum T n * ‖(frameMatrix T u v).det‖ - frameDet T (n + 1) :=
    sub_pos.mpr (lt_of_not_ge hle)
  let ε : ℝ :=
    (snum T n * ‖(frameMatrix T u v).det‖ - frameDet T (n + 1)) /
      (2 * ‖(frameMatrix T u v).det‖)
  have hden : 0 < 2 * ‖(frameMatrix T u v).det‖ :=
    mul_pos (by norm_num) hD
  have hε : 0 < ε := div_pos hgap hden
  have happrox :=
    snum_sub_mul_norm_det_frameMatrix_le_aux T hu hv ε hε
  have hid :
      ε * (2 * ‖(frameMatrix T u v).det‖) =
        snum T n * ‖(frameMatrix T u v).det‖ - frameDet T (n + 1) := by
    dsimp only [ε]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  nlinarith

/-- One step of the lower bound. No compactness is needed. -/
theorem snum_mul_frameDet_le (T : E →L[𝕜] F) (n : ℕ) :
    snum T n * frameDet T n ≤ frameDet T (n + 1) := by
  by_cases hs : snum T n = 0
  · rw [hs, zero_mul]
    exact frameDet_nonneg_aux T (n + 1)
  by_cases hd : frameDet T n = 0
  · rw [hd, mul_zero]
    exact frameDet_nonneg_aux T (n + 1)
  have hspos : 0 < snum T n :=
    lt_of_le_of_ne (snum_nonneg_aux T n) (Ne.symm hs)
  let D : Set ℝ := {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → F),
    Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
      c = ‖(frameMatrix T u v).det‖}
  have hD : D.Nonempty := by
    by_contra hD
    have hempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
    apply hd
    change sSup D = 0
    rw [hempty, Real.sSup_empty]
  have hbound :
      frameDet T n ≤ frameDet T (n + 1) / snum T n := by
    change sSup D ≤ _
    refine csSup_le hD ?_
    rintro c ⟨v, u, hv, hu, rfl⟩
    apply (le_div_iff₀ hspos).2
    simpa only [mul_comm] using
      (snum_mul_norm_det_frameMatrix_le_aux T hu hv)
  calc
    snum T n * frameDet T n = frameDet T n * snum T n := mul_comm _ _
    _ ≤ frameDet T (n + 1) := (le_div_iff₀ hspos).mp hbound

private lemma frameDet_le_prod_aux (T : E →L[𝕜] F) (n : ℕ) :
    frameDet T n ≤ ∏ j ∈ Finset.range n, snum T j := by
  classical
  let D : Set ℝ := {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → F),
    Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
      c = ‖(frameMatrix T u v).det‖}
  change sSup D ≤ ∏ j ∈ Finset.range n, snum T j
  by_cases hD : D.Nonempty
  · refine csSup_le hD ?_
    rintro c ⟨v, u, hv, hu, rfl⟩
    exact norm_det_frameMatrix_le T hu hv
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
    rw [hDempty, Real.sSup_empty]
    exact Finset.prod_nonneg (fun j _ => snum_nonneg_aux T j)

private lemma frameDet_zero_aux (T : E →L[𝕜] F) :
    frameDet T 0 = 1 := by
  classical
  apply le_antisymm
  · simpa using frameDet_le_prod_aux T 0
  · change (1 : ℝ) ≤ sSup {c : ℝ | ∃ (v : Fin 0 → E) (u : Fin 0 → F),
      Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
        c = ‖(frameMatrix T u v).det‖}
    apply le_csSup (frameDet_values_bddAbove_aux T 0)
    refine ⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_, ?_, ?_⟩
    · simp [Orthonormal, Pairwise]
    · simp [Orthonormal, Pairwise]
    · simp [frameMatrix]

theorem prod_snum_eq_frameDet (T : E →L[𝕜] F) (n : ℕ) :
    ∏ j ∈ Finset.range n, snum T j = frameDet T n := by
  induction n with
  | zero =>
      simpa using (frameDet_zero_aux T).symm
  | succ n ih =>
      apply le_antisymm
      · calc
          (∏ j ∈ Finset.range (n + 1), snum T j) =
              snum T n * frameDet T n := by
                rw [Finset.prod_range_succ, ih, mul_comm]
          _ ≤ frameDet T (n + 1) := snum_mul_frameDet_le T n
      · exact frameDet_le_prod_aux T (n + 1)

private lemma frameMatrix_comp_eq_mul_aux
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) {n : ℕ}
    (u : Fin n → G) (v : Fin n → E) (w : Fin n → F)
    (hw : ∀ j, T (v j) = ∑ k : Fin n, ⟪w k, T (v j)⟫_𝕜 • w k) :
    frameMatrix (S ∘L T) u v =
      frameMatrix S u w * frameMatrix T w v := by
  classical
  ext i j
  change ⟪u i, S (T (v j))⟫_𝕜 =
    ∑ k : Fin n, ⟪u i, S (w k)⟫_𝕜 * ⟪w k, T (v j)⟫_𝕜
  calc
    ⟪u i, S (T (v j))⟫_𝕜 =
        ⟪u i, S (∑ k : Fin n, ⟪w k, T (v j)⟫_𝕜 • w k)⟫_𝕜 :=
      congrArg (fun x : F => ⟪u i, S x⟫_𝕜) (hw j)
    _ = ∑ k : Fin n, ⟪u i, S (w k)⟫_𝕜 * ⟪w k, T (v j)⟫_𝕜 := by
      simp [inner_sum, inner_smul_right, mul_comm]

private lemma orthonormal_expansion_or_frame_det_zero_aux
    (S : F →L[𝕜] G) {n : ℕ} (u : Fin n → G) (z : Fin n → F) :
    (frameMatrix S u z).det = 0 ∨
      ∃ w : Fin n → F, Orthonormal 𝕜 w ∧
        ∀ j, z j = ∑ k : Fin n, ⟪w k, z j⟫_𝕜 • w k := by
  classical
  by_cases hdet : (frameMatrix S u z).det = 0
  · exact Or.inl hdet
  · exact Or.inr (orthonormal_expansion_of_linearIndependent_aux
      (frameMatrix_det_ne_zero_linearIndependent_right_aux S u hdet))

private lemma norm_det_frameMatrix_comp_le_aux
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) {n : ℕ}
    {u : Fin n → G} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖(frameMatrix (S ∘L T) u v).det‖ ≤
      (∏ j ∈ Finset.range n, snum S j) *
        ∏ j ∈ Finset.range n, snum T j := by
  classical
  have hSnonneg : 0 ≤ ∏ j ∈ Finset.range n, snum S j :=
    Finset.prod_nonneg (fun j _ => snum_nonneg_aux S j)
  have hTnonneg : 0 ≤ ∏ j ∈ Finset.range n, snum T j :=
    Finset.prod_nonneg (fun j _ => snum_nonneg_aux T j)
  rcases orthonormal_expansion_or_frame_det_zero_aux S u (fun j => T (v j)) with
      hzero | ⟨w, hw, hexp⟩
  · have hzero' : (frameMatrix (S ∘L T) u v).det = 0 := hzero
    rw [hzero', norm_zero]
    exact mul_nonneg hSnonneg hTnonneg
  · calc
      ‖(frameMatrix (S ∘L T) u v).det‖ =
          ‖(frameMatrix S u w).det‖ * ‖(frameMatrix T w v).det‖ := by
            rw [frameMatrix_comp_eq_mul_aux S T u v w hexp,
              Matrix.det_mul, norm_mul]
      _ ≤ (∏ j ∈ Finset.range n, snum S j) *
          ∏ j ∈ Finset.range n, snum T j :=
        mul_le_mul
          (norm_det_frameMatrix_le S hu hw)
          (norm_det_frameMatrix_le T hw hv)
          (norm_nonneg _) hSnonneg

/-- Horn's product inequality. -/
theorem prod_snum_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    ∏ j ∈ Finset.range n, snum (S ∘L T) j ≤
      (∏ j ∈ Finset.range n, snum S j) * ∏ j ∈ Finset.range n, snum T j := by
  classical
  rw [prod_snum_eq_frameDet (S ∘L T) n]
  let D : Set ℝ := {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → G),
    Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
      c = ‖(frameMatrix (S ∘L T) u v).det‖}
  change sSup D ≤
    (∏ j ∈ Finset.range n, snum S j) * ∏ j ∈ Finset.range n, snum T j
  by_cases hD : D.Nonempty
  · refine csSup_le hD ?_
    rintro c ⟨v, u, hv, hu, rfl⟩
    exact norm_det_frameMatrix_comp_le_aux S T hu hv
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
    rw [hDempty, Real.sSup_empty]
    exact mul_nonneg
      (Finset.prod_nonneg (fun j _ => snum_nonneg_aux S j))
      (Finset.prod_nonneg (fun j _ => snum_nonneg_aux T j))

end

end MaxwellCapacity
