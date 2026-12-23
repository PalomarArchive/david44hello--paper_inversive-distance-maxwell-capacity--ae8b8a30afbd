/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumHorn
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! Singular numbers of diagonal operators and of products `Q_b P Q_a` with a positive operator `P` between them. -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace MaxwellCapacity

/-! ### The list of the indices by their degree -/

/-- The indices `(m, i)`, listed by their degree `i + |m|`. -/
private def degreeEquiv : ℕ ≃ ℤ × ℕ where
  toFun n := ((n : ℤ) - (Nat.sqrt n * Nat.sqrt n : ℕ) - (Nat.sqrt n : ℤ),
    Nat.sqrt n - ((n : ℤ) - (Nat.sqrt n * Nat.sqrt n : ℕ) - (Nat.sqrt n : ℤ)).natAbs)
  invFun q := (((q.2 + q.1.natAbs) * (q.2 + q.1.natAbs) : ℕ) + ((q.2 + q.1.natAbs : ℕ) + q.1 : ℤ).toNat)
  left_inv n := by
    have h1 := Nat.sqrt_le n
    have h2 := Nat.sqrt_le_add n
    obtain ⟨l, hl⟩ : ∃ l, l = Nat.sqrt n := ⟨_, rfl⟩
    simp only [← hl] at h1 h2 ⊢
    obtain ⟨sq, hsq⟩ : ∃ sq, sq = l * l := ⟨_, rfl⟩
    rw [← hsq] at h1 h2 ⊢
    have h3 : l - ((n : ℤ) - (sq : ℕ) - (l : ℤ)).natAbs + ((n : ℤ) - (sq : ℕ) - (l : ℤ)).natAbs = l := by omega
    rw [h3, ← hsq]
    omega
  right_inv q := by
    obtain ⟨m, i⟩ := q
    simp only
    have h1 : Nat.sqrt ((i + m.natAbs) * (i + m.natAbs) + ((i + m.natAbs : ℕ) + m : ℤ).toNat) = i + m.natAbs :=
      Nat.sqrt_add_eq _ (by omega)
    rw [h1]
    obtain ⟨sq, hsq⟩ : ∃ sq, sq = (i + m.natAbs) * (i + m.natAbs) := ⟨_, rfl⟩
    rw [← hsq]
    have h2 : (((sq + ((i + m.natAbs : ℕ) + m : ℤ).toNat : ℕ) : ℤ) - (sq : ℕ) - ((i + m.natAbs : ℕ) : ℤ)) = m := by
      omega
    rw [h2]
    refine Prod.ext rfl ?_
    simp

private theorem degreeEquiv_degree (n : ℕ) : (degreeEquiv n).2 + (degreeEquiv n).1.natAbs = Nat.sqrt n := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.sqrt_le_add n
  change Nat.sqrt n - ((n : ℤ) - (Nat.sqrt n * Nat.sqrt n : ℕ) - (Nat.sqrt n : ℤ)).natAbs +
    ((n : ℤ) - (Nat.sqrt n * Nat.sqrt n : ℕ) - (Nat.sqrt n : ℤ)).natAbs = Nat.sqrt n
  obtain ⟨sq, hsq⟩ : ∃ sq, sq = Nat.sqrt n * Nat.sqrt n := ⟨_, rfl⟩
  rw [← hsq] at h1 h2 ⊢
  omega

/-- The indices `(m, i)` of degree `i + |m|`, in `p` copies, can be listed so that the `n`-th one has degree `√(n / p)`. -/
theorem exists_degree_enumeration (p : ℕ) (hp : 0 < p) :
    ∃ e : ℕ ≃ Fin p × ℤ × ℕ, ∀ n : ℕ, (e n).2.2 + (e n).2.1.natAbs = Nat.sqrt (n / p) := by
  haveI : NeZero p := ⟨hp.ne'⟩
  refine ⟨((Nat.divModEquiv p).trans (degreeEquiv.prodCongr (Equiv.refl (Fin p)))).trans (Equiv.prodComm _ _), fun n => ?_⟩
  exact degreeEquiv_degree (n / p)

/-! ### Diagonal operators -/

section
variable {ι : Type*} [DecidableEq ι]

private abbrev Seq (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2

private noncomputable def unitVec (i : ι) : Seq ι := lp.single 2 i (1 : ℂ)

private theorem inner_unitVec (i : ι) (x : Seq ι) : ⟪unitVec i, x⟫_ℂ = x i := by
  rw [unitVec, lp.inner_single_left]
  simp

private theorem unitVec_apply (i j : ι) : unitVec i j = if j = i then 1 else 0 := by
  rw [unitVec, lp.single_apply, Pi.single_apply]

private theorem orthonormal_unitVec : Orthonormal ℂ (unitVec : ι → Seq ι) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_unitVec, unitVec_apply]

private theorem norm_diag_le (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i) (D : Seq ι →L[ℂ] Seq ι) (hD : ∀ x i, D x i = (d i : ℂ) * x i)
    (c : ℝ) (hc : 0 ≤ c) (x : Seq ι) (h : ∀ i, x i = 0 ∨ d i ≤ c) : ‖D x‖ ≤ c * ‖x‖ := by
  have h1 : ‖D x‖ ≤ ‖(c : ℂ) • x‖ := by
    refine lp.norm_mono two_ne_zero fun i => ?_
    rw [hD, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hd0 i), Real.norm_of_nonneg hc]
    rcases h i with h | h
    · rw [h, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at h1

private theorem le_norm_diag (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i) (D : Seq ι →L[ℂ] Seq ι) (hD : ∀ x i, D x i = (d i : ℂ) * x i)
    (c : ℝ) (hc : 0 ≤ c) (x : Seq ι) (h : ∀ i, x i = 0 ∨ c ≤ d i) : c * ‖x‖ ≤ ‖D x‖ := by
  have h1 : ‖(c : ℂ) • x‖ ≤ ‖D x‖ := by
    refine lp.norm_mono two_ne_zero fun i => ?_
    rw [hD, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hd0 i), Real.norm_of_nonneg hc]
    rcases h i with h | h
    · rw [h, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at h1

/-- The span of the first `n` unit vectors in the order `e`. -/
private noncomputable def firstSpan (e : ℕ ≃ ι) (n : ℕ) : Submodule ℂ (Seq ι) :=
  Submodule.span ℂ (Set.range fun j : Fin n => unitVec (e j))

private instance (e : ℕ ≃ ι) (n : ℕ) : FiniteDimensional ℂ (firstSpan e n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private theorem finrank_firstSpan (e : ℕ ≃ ι) (n : ℕ) : Module.finrank ℂ (firstSpan e n) = n := by
  have h1 : Orthonormal ℂ fun j : Fin n => (unitVec (e j) : Seq ι) :=
    orthonormal_unitVec.comp (fun j : Fin n => e j) fun i j hij => Fin.ext (e.injective hij)
  rw [firstSpan, finrank_span_eq_card h1.linearIndependent, Fintype.card_fin]

private theorem eq_zero_of_mem_firstSpan (e : ℕ ≃ ι) (n : ℕ) (x : Seq ι) (hx : x ∈ firstSpan e n) (k : ℕ) (hk : n ≤ k) :
    x (e k) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    simp only
    rw [unitVec_apply, if_neg]
    intro h
    have := e.injective h
    omega
  | zero => rfl
  | add y z _ _ hy hz => rw [lp.coeFn_add, Pi.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [lp.coeFn_smul, Pi.smul_apply, hy, smul_zero]

/-- The singular numbers of a diagonal operator with decreasing entries. -/
theorem snum_diagonal {ι : Type*} [DecidableEq ι] (e : ℕ ≃ ι) (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i)
    (hd : Antitone fun n => d (e n))
    (D : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) (hD : ∀ x i, D x i = (d i : ℂ) * x i) (n : ℕ) :
    snum D n = d (e n) := by
  refine le_antisymm ?_ ?_
  · have h := snum_le_of_forall_orthogonal D (firstSpan e n) (hd0 (e n)) fun x hx => ?_
    · rwa [finrank_firstSpan] at h
    · refine norm_diag_le d hd0 D hD _ (hd0 _) x fun i => ?_
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases lt_or_ge k n with hk | hk
      · left
        rw [← inner_unitVec]
        exact (Submodule.mem_orthogonal _ x).1 hx _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      · exact Or.inr (hd hk)
  · refine le_snum_of_subspace D n (firstSpan e (n + 1)) ?_ fun x hx => ?_
    · rw [finrank_firstSpan]
      exact Nat.lt_succ_self n
    · refine le_norm_diag d hd0 D hD _ (hd0 _) x fun i => ?_
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases le_or_gt k n with hk | hk
      · exact Or.inr (hd hk)
      · exact Or.inl (eq_zero_of_mem_firstSpan e (n + 1) x hx k hk)

end

/-! ### A positive matrix between two diagonal matrices -/

private theorem pow_le_norm_det (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : (P - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef) : c ^ n ≤ ‖P.det‖ := by
  have hherm : P.IsHermitian := by
    have h1 : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have h2 := hP.isHermitian.add h1
    rwa [sub_add_cancel] at h2
  have heig : ∀ i, c ≤ hherm.eigenvalues i := by
    intro i
    have h1 := hP.dotProduct_mulVec_nonneg (⇑(hherm.eigenvectorBasis i))
    have h3 : star ⇑(hherm.eigenvectorBasis i) ⬝ᵥ ⇑(hherm.eigenvectorBasis i) = (1 : ℂ) := by
      have h4 : ⟪hherm.eigenvectorBasis i, hherm.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hherm.eigenvectorBasis.norm_eq_one]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h4
      exact h4
    rw [Matrix.sub_mulVec, hherm.mulVec_eigenvectorBasis, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, h3] at h1
    have h5 : (0 : ℂ) ≤ ((hherm.eigenvalues i - c : ℝ) : ℂ) := by
      refine h1.trans_eq ?_
      simp
    have h6 := Complex.zero_le_real.1 h5
    linarith
  rw [hherm.det_eq_prod_eigenvalues, norm_prod]
  calc c ^ n = ∏ _i : Fin n, c := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc) fun i _ => by
        have h1 := heig i
        change c ≤ ‖((hherm.eigenvalues i : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (hc.trans h1)]
        exact h1

/-- Lower bound: a positive matrix `P ≥ c` between two diagonal matrices. -/
theorem prod_le_prod_snum_of_posDef {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (M : E →L[ℂ] F) (n : ℕ) (u : Fin n → F) (v : Fin n → E) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (qa qb : Fin n → ℝ) (hqa : ∀ i, 0 ≤ qa i) (hqb : ∀ i, 0 ≤ qb i) (c : ℝ) (hc : 0 ≤ c)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : (P - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)
    (hM : ∀ i j, ⟪u i, M (v j)⟫_ℂ = (qb i : ℂ) * P i j * (qa j : ℂ)) :
    c ^ n * ((∏ j, qa j) * ∏ j, qb j) ≤ ∏ j ∈ Finset.range n, snum M j := by
  have h1 : frameMatrix M u v =
      Matrix.diagonal (fun i => (qb i : ℂ)) * P * Matrix.diagonal (fun j => (qa j : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hM i j
  have h2 : ‖(frameMatrix M u v).det‖ = (∏ j, qb j) * ‖P.det‖ * ∏ j, qa j := by
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_real]
    rw [Finset.prod_congr rfl fun i _ => Real.norm_of_nonneg (hqb i), Finset.prod_congr rfl fun i _ => Real.norm_of_nonneg (hqa i)]
  refine le_trans ?_ (norm_det_frameMatrix_le M hu hv)
  rw [h2]
  have h3 := pow_le_norm_det n c hc P hP
  have h4 : 0 ≤ ∏ j, qa j := Finset.prod_nonneg fun j _ => hqa j
  have h5 : 0 ≤ ∏ j, qb j := Finset.prod_nonneg fun j _ => hqb j
  calc _ ≤ ‖P.det‖ * ((∏ j, qa j) * ∏ j, qb j) := mul_le_mul_of_nonneg_right h3 (mul_nonneg h4 h5)
    _ = _ := by ring

/-! ### Horn's inequality -/

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem prod_snum_nonneg (T : E →L[ℂ] F) (n : ℕ) : 0 ≤ ∏ j ∈ Finset.range n, snum T j :=
  Finset.prod_nonneg fun j _ => snum_nonneg T j

private theorem prod_snum_le_pow (T : E →L[ℂ] F) (n : ℕ) : ∏ j ∈ Finset.range n, snum T j ≤ ‖T‖ ^ n := by
  calc _ ≤ ∏ _j ∈ Finset.range n, ‖T‖ := Finset.prod_le_prod₀ (fun j _ => snum_nonneg T j) fun j _ => snum_le_norm T j
    _ = ‖T‖ ^ n := by rw [Finset.prod_const, Finset.card_range]

private theorem prod_snum_comp_le_of_le (S : F →L[ℂ] G) (T : E →L[ℂ] F) (n : ℕ) (A B : ℝ)
    (hS : ∏ j ∈ Finset.range n, snum S j ≤ A) (hT : ∏ j ∈ Finset.range n, snum T j ≤ B) :
    ∏ j ∈ Finset.range n, snum (S ∘L T) j ≤ A * B :=
  (prod_snum_comp_le S T n).trans
    (mul_le_mul hS hT (prod_snum_nonneg T n) ((prod_snum_nonneg S n).trans hS))

end

/-- Upper bound: Horn's inequality for `B_b D_b P D_a B_a`. -/
theorem prod_snum_le_of_diagonal {ι E F : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : ℕ ≃ ι) (qa qb : ι → ℝ) (hqa0 : ∀ i, 0 ≤ qa i) (hqb0 : ∀ i, 0 ≤ qb i)
    (hqa : Antitone fun n => qa (e n)) (hqb : Antitone fun n => qb (e n))
    (Da Db P : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)
    (hDa : ∀ x i, Da x i = (qa i : ℂ) * x i) (hDb : ∀ x i, Db x i = (qb i : ℂ) * x i)
    (Ba : E →L[ℂ] lp (fun _ : ι => ℂ) 2) (Bb : lp (fun _ : ι => ℂ) 2 →L[ℂ] F) (n : ℕ) :
    ∏ j ∈ Finset.range n, snum (Bb ∘L Db ∘L P ∘L Da ∘L Ba) j ≤
      (‖Bb‖ * ‖P‖ * ‖Ba‖) ^ n * ((∏ j ∈ Finset.range n, qb (e j)) * ∏ j ∈ Finset.range n, qa (e j)) := by
  have h1 : ∏ j ∈ Finset.range n, snum Da j ≤ ∏ j ∈ Finset.range n, qa (e j) :=
    (Finset.prod_congr rfl fun j _ => snum_diagonal e qa hqa0 hqa Da hDa j).le
  have h2 : ∏ j ∈ Finset.range n, snum Db j ≤ ∏ j ∈ Finset.range n, qb (e j) :=
    (Finset.prod_congr rfl fun j _ => snum_diagonal e qb hqb0 hqb Db hDb j).le
  have h3 := prod_snum_comp_le_of_le Da Ba n _ _ h1 (prod_snum_le_pow Ba n)
  have h4 := prod_snum_comp_le_of_le P (Da ∘L Ba) n _ _ (prod_snum_le_pow P n) h3
  have h5 := prod_snum_comp_le_of_le Db (P ∘L Da ∘L Ba) n _ _ h2 h4
  have h6 := prod_snum_comp_le_of_le Bb (Db ∘L P ∘L Da ∘L Ba) n _ _ (prod_snum_le_pow Bb n) h5
  refine h6.trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

end MaxwellCapacity
