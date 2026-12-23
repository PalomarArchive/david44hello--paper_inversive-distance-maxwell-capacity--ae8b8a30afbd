/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.CubeRank
public import MaxwellCapacity.Contact.FamilyRules
public import MaxwellCapacity.Kernels.KernelBasics

/-! The scalar Green function and the electric dyadic Green operator as families of operators between sets. -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace MaxwellCapacity

open KernelBasics

theorem isKernelFamily_scalar (k : ℝ) :
    IsKernelFamily (scalarKernel k) (fun P Q => scalarOp (green k) (volume.restrict P) (volume.restrict Q)) := by
  refine ⟨?_, ?_, ?_⟩
  · change StronglyMeasurable
      (fun z : Space3 => green k z • ContinuousLinearMap.id ℂ ℂ)
    exact (green_measurable k).stronglyMeasurable.smul
      (stronglyMeasurable_const :
        StronglyMeasurable
          (fun _ : Space3 => ContinuousLinearMap.id ℂ ℂ))
  · intro ρ R hρ
    obtain ⟨C, hC⟩ := green_shell_bound k ρ R hρ
    refine ⟨C, ?_⟩
    intro z hz hR
    simpa [scalarKernel, norm_smul] using hC z hz hR
  · intro P Q hPQ f
    have hex := exists_scalar_integralOperator
      (green k) (green_measurable k).stronglyMeasurable
      (green_shell_bound k) P Q hPQ
    have h := scalarOp_hasScalarKernel hex f
    simpa only [scalarKernel, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using h

theorem isKernelFamily_maxwell (k : ℝ) :
    IsKernelFamily (dyadicKernel k) (fun P Q => maxwellOp k (volume.restrict P) (volume.restrict Q)) := by
  refine ⟨dyadicKernel_stronglyMeasurable k, dyadicKernel_shell_bound k, ?_⟩
  intro P Q hPQ f
  have hex :
      ∃ T : Lp Vec3 2 (volume.restrict P) →L[ℂ]
          Lp Vec3 2 (volume.restrict Q),
        HasMatrixKernel (μ := volume.restrict P) (ν := volume.restrict Q)
          (dyadic k) T := by
    obtain ⟨T, hT⟩ := exists_clm_integralOperator
      (dyadicKernel k) (dyadicKernel_stronglyMeasurable k)
      (dyadicKernel_shell_bound k) P Q hPQ
    refine ⟨T, ?_⟩
    intro g
    simpa only [dyadicKernel_apply] using hT g
  have h := matrixOp_hasMatrixKernel hex f
  simpa only [maxwellOp, dyadicKernel_apply] using h

private theorem restrict_compl_eq_zero_of_subset
    (μ : Measure Space3) {A B : Set Space3}
    (hB : MeasurableSet B) (hAB : A ⊆ B) :
    (μ.restrict A) Bᶜ = 0 := by
  rw [Measure.restrict_apply hB.compl]
  have hinter : Bᶜ ∩ A = ∅ := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxA⟩
      exact (hx (hAB hxA)).elim
    · exact Set.empty_subset _
  rw [hinter, measure_empty]

/-- An antitone sequence has at most `N` entries strictly above a threshold
which bounds its entry at index `N`. -/
private theorem countAbove_le_nat_of_cutoff
    (s : ℕ → ℝ) (hs : Antitone s) (t : ℝ) (N : ℕ)
    (hN : s N ≤ Real.exp (-t)) :
    countAbove s t ≤ (N : ℝ≥0∞) := by
  have hsub : {n : ℕ | Real.exp (-t) < s n} ⊆
      (Finset.range N : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hnN
    have hNn : N ≤ n := Nat.le_of_not_gt hnN
    exact (not_lt_of_ge ((hs hNn).trans hN)) hn
  have hcard : {n : ℕ | Real.exp (-t) < s n}.encard ≤ (N : ℕ∞) := by
    calc
      {n : ℕ | Real.exp (-t) < s n}.encard ≤
          (Finset.range N : Set ℕ).encard :=
        Set.encard_le_encard hsub
      _ = (N : ℕ∞) := by
        rw [Set.Finite.encard_eq_coe_toFinset_card
          (Finset.finite_toSet (Finset.range N))]
        simp
  unfold countAbove
  exact_mod_cast hcard

/-- Pure counting and real arithmetic, separated from the kernel estimates.
The factor `12` also accommodates the twelve scalar pieces of the dyadic kernel. -/
private theorem geometric_count_bound
    (s : ℕ → ℝ) (hs : Antitone s)
    (m : ℕ) (hm : m ≤ 12) (C : ℝ) (hC : 0 < C)
    (hdecay : ∀ J : ℕ, s (m * (J + 1) ^ 2) ≤ C / 2 ^ J) :
    ∀ᶠ t : ℝ in atTop,
      countAbove s t ≤ (40 : ℝ≥0) * ENNReal.ofReal (t ^ 2) := by
  have hlogtwo : (2 / 3 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have htwo : ∀ n : ℕ,
      Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ]
  filter_upwards [eventually_ge_atTop
    (max (24 : ℝ) (9 * |Real.log C|))] with t ht
  have ht24 : 24 ≤ t :=
    (le_max_left (24 : ℝ) (9 * |Real.log C|)).trans ht
  have htC : 9 * |Real.log C| ≤ t :=
    (le_max_right (24 : ℝ) (9 * |Real.log C|)).trans ht
  have ht0 : 0 ≤ t := by linarith
  let J : ℕ := ⌈(5 / 3 : ℝ) * t⌉₊
  have hJlower : (5 / 3 : ℝ) * t ≤ (J : ℝ) := by
    dsimp [J]
    exact Nat.le_ceil _
  have hJupper : (J : ℝ) < (5 / 3 : ℝ) * t + 1 := by
    dsimp [J]
    exact Nat.ceil_lt_add_one (by positivity)
  have hJnonneg : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hlogC : Real.log C ≤ t / 9 := by
    have habs := le_abs_self (Real.log C)
    linarith
  have hexponent : t + Real.log C ≤ (J : ℝ) * Real.log 2 := by
    have hmul : (J : ℝ) * (2 / 3 : ℝ) ≤ (J : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlogtwo hJnonneg
    linarith
  have hpow : Real.exp (t + Real.log C) ≤ (2 : ℝ) ^ J := by
    calc
      Real.exp (t + Real.log C) ≤
          Real.exp ((J : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr hexponent
      _ = (2 : ℝ) ^ J := htwo J
  have hdecayt : C / (2 : ℝ) ^ J ≤ Real.exp (-t) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ J)).2
    calc
      C = Real.exp (-t) * Real.exp (t + Real.log C) := by
        rw [← Real.exp_add,
          show -t + (t + Real.log C) = Real.log C by ring,
          Real.exp_log hC]
      _ ≤ Real.exp (-t) * (2 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have hcut : s (m * (J + 1) ^ 2) ≤ Real.exp (-t) :=
    (hdecay J).trans hdecayt
  have hcount : countAbove s t ≤ ((m * (J + 1) ^ 2 : ℕ) : ℝ≥0∞) :=
    countAbove_le_nat_of_cutoff s hs t (m * (J + 1) ^ 2) hcut
  have hJt : (J : ℝ) + 1 ≤ (7 / 4 : ℝ) * t := by
    linarith
  have hmreal : (m : ℝ) ≤ 12 := by
    exact_mod_cast hm
  have hsq : ((J : ℝ) + 1) ^ 2 ≤ ((7 / 4 : ℝ) * t) ^ 2 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hJt)
      (show 0 ≤ (7 / 4 : ℝ) * t + ((J : ℝ) + 1) by positivity)
    nlinarith
  have hN : ((m * (J + 1) ^ 2 : ℕ) : ℝ) ≤ 40 * t ^ 2 := by
    push_cast
    calc
      (m : ℝ) * ((J : ℝ) + 1) ^ 2 ≤
          12 * ((J : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hmreal (sq_nonneg _)
      _ ≤ 12 * ((7 / 4 : ℝ) * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 40 * t ^ 2 := by
        nlinarith [sq_nonneg t]
  calc
    countAbove s t ≤ ((m * (J + 1) ^ 2 : ℕ) : ℝ≥0∞) := hcount
    _ = ENNReal.ofReal ((m * (J + 1) ^ 2 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (40 * t ^ 2) :=
      ENNReal.ofReal_le_ofReal hN
    _ = (40 : ℝ≥0) * ENNReal.ofReal (t ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 40)]
      norm_num

/-- Distant sources: at most `40 t²` singular numbers above `e^{-t}`, whatever the size of the ball is. -/
theorem small_scalar (k : ℝ) (P Q : Set Space3) (x₀ : Space3) (r : ℝ) (hr : 0 < r) (hPQ : Apart P Q)
    (hQ : Q ⊆ Metric.closedBall x₀ r) (hP : ∀ y ∈ P, 16 * r ≤ dist y x₀) :
    ∀ᶠ t : ℝ in atTop, countAbove (snum (scalarOp (green k) (volume.restrict P) (volume.restrict Q))) t ≤
      (40 : ℝ≥0) * ENNReal.ofReal (t ^ 2) := by
  classical
  let S : Lp ℂ 2 (volume.restrict P) →L[ℂ] Lp ℂ 2 (volume.restrict Q) :=
    scalarOp (green k) (volume.restrict P) (volume.restrict Q)
  let c : ℂ := 4 * (Real.pi : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hS : HasScalarKernel
      (μ := volume.restrict P) (ν := volume.restrict Q) (green k) S := by
    intro f
    simpa only [scalarKernel, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using
      (isKernelFamily_scalar k).apply P Q hPQ f
  have hT : HasScalarKernel
      (μ := volume.restrict P) (ν := volume.restrict Q)
      (outgoing k) (c • S) := by
    have hmul : (fun z => c * green k z) = outgoing k := by
      funext z
      change c * (outgoing k z / c) = outgoing k z
      field_simp [hc] <;> ring
    rw [← hmul]
    exact hasScalarKernel_smul c hS
  obtain ⟨R, hRP⟩ := hPQ.bounded_left.subset_closedBall x₀
  letI : IsFiniteMeasure (volume.restrict P) :=
    finiteMeasure_restrict_of_subset_closedBall hRP
  letI : IsFiniteMeasure (volume.restrict Q) :=
    finiteMeasure_restrict_of_subset_closedBall hQ
  have hν : (volume.restrict Q) (Metric.closedBall x₀ r)ᶜ = 0 :=
    restrict_compl_eq_zero_of_subset volume
      (isCompact_closedBall x₀ r).isClosed.measurableSet hQ
  have hR : (volume.restrict P) (Metric.closedBall x₀ R)ᶜ = 0 :=
    restrict_compl_eq_zero_of_subset volume
      (isCompact_closedBall x₀ R).isClosed.measurableSet hRP
  have hμ : (volume.restrict P) (Metric.ball x₀ (16 * r)) = 0 := by
    have hball : MeasurableSet (Metric.ball x₀ (16 * r)) := by
      change MeasurableSet {y : Space3 | dist y x₀ < 16 * r}
      exact measurableSet_lt (by fun_prop) measurable_const
    rw [Measure.restrict_apply hball]
    have hinter : Metric.ball x₀ (16 * r) ∩ P = ∅ := by
      apply Set.Subset.antisymm
      · rintro y ⟨hy, hyP⟩
        exact ((not_lt_of_ge (hP y hyP)) (Metric.mem_ball.mp hy)).elim
      · exact Set.empty_subset _
    rw [hinter, measure_empty]
  obtain ⟨C, hC, hbound⟩ :=
    snum_cube_scalar k (volume.restrict P) (volume.restrict Q)
      x₀ r R hr hν hμ hR (c • S) hT
  have hdecay : ∀ J : ℕ,
      snum S ((J + 1) ^ 2) ≤ (C / ‖c‖) / 2 ^ J := by
    intro J
    have hJ := hbound J
    rw [snum_smul] at hJ
    calc
      snum S ((J + 1) ^ 2) ≤ (C / 2 ^ J) / ‖c‖ := by
        apply (le_div_iff₀ hcn).2
        simpa only [mul_comm] using hJ
      _ = (C / ‖c‖) / 2 ^ J := by ring
  exact geometric_count_bound (snum S) (snum_antitone S) 1 (by norm_num)
    (C / ‖c‖) (div_pos hC hcn) (by
      simpa only [one_mul] using hdecay)

/-! ### The dyadic operator as a sum of twelve scalar operators -/

/-- Singular numbers of a finite sum. -/
private theorem snum_finset_sum_le
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset ι) (T : ι → E →L[ℂ] F) (n : ℕ) :
    snum (∑ a ∈ s, T a) (s.card * n) ≤ ∑ a ∈ s, snum (T a) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [snum_zero_eq_norm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha,
        show (s.card + 1) * n = n + s.card * n by ring]
      have h := snum_add_le (T a) (∑ b ∈ s, T b) n (s.card * n)
      linarith

private theorem four_pi_ne_zero : (4 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

private theorem outgoing_eq_smul_green (k : ℝ) :
    outgoing k = (4 * (Real.pi : ℂ)) • green k := by
  funext z
  change outgoing k z =
    (4 * (Real.pi : ℂ)) * (outgoing k z / (4 * (Real.pi : ℂ)))
  rw [mul_div_cancel₀ _ four_pi_ne_zero]

/-- The two definitions of the second derivatives differ by the factor `4π`
and by the order of the two indices. -/
private theorem outgoingHess_eq (k : ℝ) (i j : Fin 3) (z : Space3) :
    outgoingHess k i j z =
      (4 * (Real.pi : ℂ)) * hessian (green k) z j i := by
  have h1 : fderiv ℝ (outgoing k) =
      (4 * (Real.pi : ℂ)) • fderiv ℝ (green k) := by
    rw [outgoing_eq_smul_green, fderiv_const_smul_field]
  have h2 : (fun z' => fderiv ℝ (outgoing k) z' (EuclideanSpace.single i 1)) =
      (4 * (Real.pi : ℂ)) •
        (fun z' => fderiv ℝ (green k) z' (EuclideanSpace.single i 1)) := by
    rw [h1]
    rfl
  unfold outgoingHess
  rw [h2, fderiv_const_smul_field]
  rfl

/-- The twelve pieces: three diagonal terms and nine second derivatives. -/
private abbrev Piece : Type := Fin 3 ⊕ (Fin 3 × Fin 3)

private def pieceRow : Piece → Fin 3
  | .inl i => i
  | .inr p => p.1

private def pieceCol : Piece → Fin 3
  | .inl i => i
  | .inr p => p.2

private noncomputable def pieceKernel (k : ℝ) : Piece → Space3 → ℂ
  | .inl _ => outgoing k
  | .inr p => outgoingHess k p.2 p.1

private noncomputable def pieceScale (k : ℝ) : Piece → ℂ
  | .inl _ => (4 * (Real.pi : ℂ))⁻¹
  | .inr _ => ((k : ℂ) ^ 2)⁻¹ * (4 * (Real.pi : ℂ))⁻¹

private theorem pieceKernel_stronglyMeasurable (k : ℝ) (a : Piece) :
    StronglyMeasurable (pieceKernel k a) := by
  rcases a with i | p
  · have h : Measurable (outgoing k) := by
      unfold outgoing
      fun_prop
    exact h.stronglyMeasurable
  · exact (measurable_fderiv_apply_const ℝ
      (fun z' => fderiv ℝ (outgoing k) z' (EuclideanSpace.single p.2 1))
      (EuclideanSpace.single p.1 1)).stronglyMeasurable

private theorem pieceKernel_continuousOn (k : ℝ) (a : Piece) :
    ContinuousOn (pieceKernel k a) {z : Space3 | z ≠ 0} := by
  rcases a with i | p
  · change ContinuousOn (outgoing k) {z : Space3 | z ≠ 0}
    rw [outgoing_eq_smul_green]
    exact (green_continuousOn k).const_smul (4 * (Real.pi : ℂ))
  · have h : pieceKernel k (.inr p) =
        fun z => (4 * (Real.pi : ℂ)) * hessian (green k) z p.1 p.2 := by
      funext z
      exact outgoingHess_eq k p.2 p.1 z
    rw [h]
    exact continuousOn_const.mul
      ((continuous_id.matrix_elem p.1 p.2).comp_continuousOn
        (green_hessian_continuousOn k))

private theorem pieceKernel_shell_bound (k : ℝ) (a : Piece)
    (ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ z : Space3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖pieceKernel k a z‖ ≤ C :=
  continuousOn_shell_bound (pieceKernel k a)
    (pieceKernel_continuousOn k a) ρ R hρ

private theorem piece_diag (k : ℝ) (i : Fin 3) (z : Space3) :
    pieceScale k (.inl i) * pieceKernel k (.inl i) z = green k z := by
  change (4 * (Real.pi : ℂ))⁻¹ * outgoing k z =
    outgoing k z / (4 * (Real.pi : ℂ))
  rw [div_eq_mul_inv, mul_comm]

private theorem piece_hess (k : ℝ) (i j : Fin 3) (z : Space3) :
    pieceScale k (.inr (i, j)) * pieceKernel k (.inr (i, j)) z =
      ((k : ℂ) ^ 2)⁻¹ * hessian (green k) z i j := by
  change ((k : ℂ) ^ 2)⁻¹ * (4 * (Real.pi : ℂ))⁻¹ * outgoingHess k j i z = _
  rw [outgoingHess_eq, mul_assoc, inv_mul_cancel_left₀ four_pi_ne_zero]

/-- The dyadic kernel applied to a vector, written with the twelve pieces. -/
private theorem dyadic_mulVec_eq_sum (k : ℝ) (z : Space3) (v : Vec3) :
    (WithLp.toLp 2 ((dyadic k z).mulVec v) : Vec3) =
      ∑ a : Piece, ((pieceScale k a * pieceKernel k a z) * v (pieceCol a)) •
        (EuclideanSpace.single (pieceRow a) (1 : ℂ) : Vec3) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, piece_diag,
    piece_hess, pieceCol, pieceRow]
  ext l
  fin_cases l <;>
    simp [dyadic, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply] <;> ring

/-- The embedding of scalar functions in the `i`-th component. -/
private noncomputable def embedComp (ν : Measure Space3) (i : Fin 3) :
    Lp ℂ 2 ν →L[ℂ] Lp Vec3 2 ν :=
  (ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single i (1 : ℂ) : Vec3)).compLpL 2 ν

/-- The `j`-th component of a vector field. -/
private noncomputable def takeComp (μ : Measure Space3) (j : Fin 3) :
    Lp Vec3 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj j : Vec3 →L[ℂ] ℂ).compLpL 2 μ

private theorem embedComp_coeFn (ν : Measure Space3) (i : Fin 3)
    (g : Lp ℂ 2 ν) :
    embedComp ν i g =ᵐ[ν]
      fun x => g x • (EuclideanSpace.single i (1 : ℂ) : Vec3) :=
  ContinuousLinearMap.coeFn_compLpL _ g

private theorem takeComp_coeFn (μ : Measure Space3) (j : Fin 3)
    (f : Lp Vec3 2 μ) :
    takeComp μ j f =ᵐ[μ] fun y => f y j :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-- The sum of the twelve embedded scalar operators has the dyadic kernel. -/
private theorem sum_pieces_hasMatrixKernel (k : ℝ) {μ ν : Measure Space3}
    (S : Piece → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hS : ∀ a, HasScalarKernel (μ := μ) (ν := ν)
      (fun z => pieceScale k a * pieceKernel k a z) (S a))
    (hint : ∀ (a : Piece) (g : Lp ℂ 2 μ), ∀ᵐ x ∂ν,
      Integrable
        (fun y => (pieceScale k a * pieceKernel k a (x - y)) * g y) μ) :
    HasMatrixKernel (μ := μ) (ν := ν) (dyadic k)
      (∑ a : Piece,
        embedComp ν (pieceRow a) ∘L S a ∘L takeComp μ (pieceCol a)) := by
  intro f
  have happ : (∑ a : Piece,
      embedComp ν (pieceRow a) ∘L S a ∘L takeComp μ (pieceCol a)) f =
      ∑ a : Piece,
        embedComp ν (pieceRow a) (S a (takeComp μ (pieceCol a) f)) := by
    rw [ContinuousLinearMap.sum_apply]
    rfl
  have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset Piece)
    (fun a => embedComp ν (pieceRow a) (S a (takeComp μ (pieceCol a) f)))
  have hembed := ae_all_iff.2 fun a : Piece =>
    embedComp_coeFn ν (pieceRow a) (S a (takeComp μ (pieceCol a) f))
  have hker := ae_all_iff.2 fun a : Piece =>
    hS a (takeComp μ (pieceCol a) f)
  have htake := ae_all_iff.2 fun a : Piece =>
    takeComp_coeFn μ (pieceCol a) f
  have hinta := ae_all_iff.2 fun a : Piece =>
    hint a (takeComp μ (pieceCol a) f)
  rw [happ]
  filter_upwards [hsum, hembed, hker, hinta] with x hx hex hkx hix
  rw [hx]
  calc
    ∑ a : Piece,
        embedComp ν (pieceRow a) (S a (takeComp μ (pieceCol a) f)) x =
        ∑ a : Piece, (∫ y, (pieceScale k a * pieceKernel k a (x - y)) *
          takeComp μ (pieceCol a) f y ∂μ) •
            (EuclideanSpace.single (pieceRow a) (1 : ℂ) : Vec3) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hex a, hkx a]
    _ = ∑ a : Piece, ∫ y, ((pieceScale k a * pieceKernel k a (x - y)) *
          takeComp μ (pieceCol a) f y) •
            (EuclideanSpace.single (pieceRow a) (1 : ℂ) : Vec3) ∂μ :=
      Finset.sum_congr rfl fun a _ => (integral_smul_const _ _).symm
    _ = ∫ y, ∑ a : Piece, ((pieceScale k a * pieceKernel k a (x - y)) *
          takeComp μ (pieceCol a) f y) •
            (EuclideanSpace.single (pieceRow a) (1 : ℂ) : Vec3) ∂μ :=
      (integral_finsetSum _ fun a _ => (hix a).smul_const _).symm
    _ = ∫ y, WithLp.toLp 2 ((dyadic k (x - y)).mulVec (f y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [htake] with y hy
      simp only [hy]
      exact (dyadic_mulVec_eq_sum k (x - y) (f y)).symm

private theorem restrict_ball_eq_zero_of_far
    {P : Set Space3} {x₀ : Space3} {s : ℝ}
    (hP : ∀ y ∈ P, s ≤ dist y x₀) :
    (volume.restrict P) (Metric.ball x₀ s) = 0 := by
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  have hinter : Metric.ball x₀ s ∩ P = ∅ := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy, hyP⟩
      exact ((not_lt_of_ge (hP y hyP)) (Metric.mem_ball.mp hy)).elim
    · exact Set.empty_subset _
  rw [hinter, measure_empty]

/-- Each piece is a bounded operator with geometric decay at the squares. -/
private theorem piece_exists_decay
    (k : ℝ) (P Q : Set Space3) (x₀ : Space3) (r : ℝ)
    (hr : 0 < r) (hPQ : Apart P Q)
    (hQ : Q ⊆ Metric.closedBall x₀ r)
    (hP : ∀ y ∈ P, 16 * r ≤ dist y x₀) (a : Piece) :
    ∃ T : Lp ℂ 2 (volume.restrict P) →L[ℂ] Lp ℂ 2 (volume.restrict Q),
      HasScalarKernel (μ := volume.restrict P) (ν := volume.restrict Q)
        (pieceKernel k a) T ∧
      ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, snum T ((J + 1) ^ 2) ≤ C / 2 ^ J := by
  obtain ⟨T, hT⟩ := exists_scalar_integralOperator (pieceKernel k a)
    (pieceKernel_stronglyMeasurable k a) (pieceKernel_shell_bound k a) P Q hPQ
  refine ⟨T, hT, ?_⟩
  obtain ⟨R, hRP⟩ := hPQ.bounded_left.subset_closedBall x₀
  letI : IsFiniteMeasure (volume.restrict P) :=
    finiteMeasure_restrict_of_subset_closedBall hRP
  letI : IsFiniteMeasure (volume.restrict Q) :=
    finiteMeasure_restrict_of_subset_closedBall hQ
  have hν : (volume.restrict Q) (Metric.closedBall x₀ r)ᶜ = 0 :=
    restrict_compl_eq_zero_of_subset volume
      Metric.isClosed_closedBall.measurableSet hQ
  have hR : (volume.restrict P) (Metric.closedBall x₀ R)ᶜ = 0 :=
    restrict_compl_eq_zero_of_subset volume
      Metric.isClosed_closedBall.measurableSet hRP
  have hμ : (volume.restrict P) (Metric.ball x₀ (16 * r)) = 0 :=
    restrict_ball_eq_zero_of_far hP
  rcases a with i | p
  · exact snum_cube_scalar k (volume.restrict P) (volume.restrict Q)
      x₀ r R hr hν hμ hR T hT
  · exact snum_cube_hess k p.2 p.1 (volume.restrict P) (volume.restrict Q)
      x₀ r R hr hν hμ hR T hT

/-- The spectral estimate for the dyadic operator. The twelve
pieces are the three scalar diagonal terms and nine Hessian terms. -/
private theorem maxwell_geometric_snum_bound
    (k : ℝ) (P Q : Set Space3) (x₀ : Space3) (r : ℝ)
    (hr : 0 < r) (hPQ : Apart P Q)
    (hQ : Q ⊆ Metric.closedBall x₀ r)
    (hP : ∀ y ∈ P, 16 * r ≤ dist y x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      snum (maxwellOp k (volume.restrict P) (volume.restrict Q))
        (12 * (J + 1) ^ 2) ≤ C / 2 ^ J := by
  classical
  letI : IsFiniteMeasure (volume.restrict P) :=
    finiteMeasure_restrict_of_bounded hPQ.bounded_left
  choose T hT C hC hdecay using
    piece_exists_decay k P Q x₀ r hr hPQ hQ hP
  let S : Piece →
      Lp ℂ 2 (volume.restrict P) →L[ℂ] Lp ℂ 2 (volume.restrict Q) :=
    fun a => pieceScale k a • T a
  have hS : ∀ a, HasScalarKernel
      (μ := volume.restrict P) (ν := volume.restrict Q)
      (fun z => pieceScale k a * pieceKernel k a z) (S a) :=
    fun a => hasScalarKernel_smul (pieceScale k a) (hT a)
  have hint : ∀ (a : Piece) (g : Lp ℂ 2 (volume.restrict P)),
      ∀ᵐ x ∂(volume.restrict Q), Integrable
        (fun y => (pieceScale k a * pieceKernel k a (x - y)) * g y)
        (volume.restrict P) := by
    intro a g
    obtain ⟨B, _, hB⟩ := kernel_bound_on_apart (pieceKernel k a)
      (pieceKernel_shell_bound k a) P Q hPQ
    have hbound : ∀ᵐ x ∂(volume.restrict Q), ∀ᵐ y ∂(volume.restrict P),
        ‖pieceKernel k a (x - y)‖ ≤ B := by
      filter_upwards [ae_restrict_mem hPQ.measurable_right] with x hx
      filter_upwards [ae_restrict_mem hPQ.measurable_left] with y hy
      exact hB x hx y hy
    have hg : Integrable (fun y : Space3 => g y) (volume.restrict P) :=
      memLp_one_iff_integrable.mp
        ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    filter_upwards [scalar_kernel_integrable_ae (pieceKernel k a)
      (pieceKernel_stronglyMeasurable k a) B hbound
      (fun y => g y) (Lp.stronglyMeasurable g) hg] with x hx
    simpa only [mul_assoc] using hx.const_mul (pieceScale k a)
  let D : Piece →
      Lp Vec3 2 (volume.restrict P) →L[ℂ] Lp Vec3 2 (volume.restrict Q) :=
    fun a => embedComp (volume.restrict Q) (pieceRow a) ∘L S a ∘L
      takeComp (volume.restrict P) (pieceCol a)
  have hM : HasMatrixKernel (μ := volume.restrict P) (ν := volume.restrict Q)
      (dyadic k) (∑ a, D a) :=
    sum_pieces_hasMatrixKernel k S hS hint
  have heq : maxwellOp k (volume.restrict P) (volume.restrict Q) =
      ∑ a, D a := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have h := (isKernelFamily_maxwell k).apply P Q hPQ f
    simp only [dyadicKernel_apply] at h
    exact h.trans (hM f).symm
  let c : Piece → ℝ := fun a =>
    ‖embedComp (volume.restrict Q) (pieceRow a)‖ *
      (‖pieceScale k a‖ * C a) *
        ‖takeComp (volume.restrict P) (pieceCol a)‖
  have hc : ∀ a, 0 ≤ c a := fun a =>
    mul_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (hC a).le)) (norm_nonneg _)
  have hD : ∀ (a : Piece) (J : ℕ), snum (D a) ((J + 1) ^ 2) ≤ c a / 2 ^ J := by
    intro a J
    have hSa : snum (S a) ((J + 1) ^ 2) ≤ ‖pieceScale k a‖ * (C a / 2 ^ J) := by
      change snum (pieceScale k a • T a) ((J + 1) ^ 2) ≤ _
      rw [snum_smul]
      exact mul_le_mul_of_nonneg_left (hdecay a J) (norm_nonneg _)
    calc
      snum (D a) ((J + 1) ^ 2) ≤
          ‖embedComp (volume.restrict Q) (pieceRow a)‖ *
            snum (S a) ((J + 1) ^ 2) *
              ‖takeComp (volume.restrict P) (pieceCol a)‖ :=
        snum_comp_comp_le _ _ _ _
      _ ≤ ‖embedComp (volume.restrict Q) (pieceRow a)‖ *
            (‖pieceScale k a‖ * (C a / 2 ^ J)) *
              ‖takeComp (volume.restrict P) (pieceCol a)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSa (norm_nonneg _)) (norm_nonneg _)
      _ = c a / 2 ^ J := by
        dsimp only [c]
        ring
  have hsum0 : 0 ≤ ∑ a, c a := Finset.sum_nonneg fun a _ => hc a
  refine ⟨(∑ a, c a) + 1, by linarith, ?_⟩
  intro J
  have hcard : (Finset.univ : Finset Piece).card = 12 := by
    simp [Piece]
  have h := snum_finset_sum_le (Finset.univ : Finset Piece) D ((J + 1) ^ 2)
  rw [hcard, ← heq] at h
  calc
    snum (maxwellOp k (volume.restrict P) (volume.restrict Q))
        (12 * (J + 1) ^ 2) ≤ ∑ a, snum (D a) ((J + 1) ^ 2) := h
    _ ≤ ∑ a, c a / 2 ^ J := Finset.sum_le_sum fun a _ => hD a J
    _ = (∑ a, c a) / 2 ^ J := (Finset.sum_div _ _ _).symm
    _ ≤ ((∑ a, c a) + 1) / 2 ^ J :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem small_maxwell (k : ℝ) (P Q : Set Space3) (x₀ : Space3) (r : ℝ) (hr : 0 < r) (hPQ : Apart P Q)
    (hQ : Q ⊆ Metric.closedBall x₀ r) (hP : ∀ y ∈ P, 16 * r ≤ dist y x₀) :
    ∀ᶠ t : ℝ in atTop, countAbove (snum (maxwellOp k (volume.restrict P) (volume.restrict Q))) t ≤
      (40 : ℝ≥0) * ENNReal.ofReal (t ^ 2) := by
  obtain ⟨C, hC, hdecay⟩ :=
    maxwell_geometric_snum_bound k P Q x₀ r hr hPQ hQ hP
  exact geometric_count_bound
    (snum (maxwellOp k (volume.restrict P) (volume.restrict Q)))
    (snum_antitone (maxwellOp k (volume.restrict P) (volume.restrict Q)))
    12 (by norm_num) C hC hdecay

theorem isCountFamily_scalar (k : ℝ) :
    IsCountFamily 40 (fun P Q => countAbove (snum (scalarOp (green k) (volume.restrict P) (volume.restrict Q)))) :=
  isCountFamily_of_kernel _ _ (isKernelFamily_scalar k) 40 (small_scalar k)

theorem isCountFamily_maxwell (k : ℝ) :
    IsCountFamily 40 (fun P Q => countAbove (snum (maxwellOp k (volume.restrict P) (volume.restrict Q)))) :=
  isCountFamily_of_kernel _ _ (isKernelFamily_maxwell k) 40 (small_maxwell k)

end MaxwellCapacity
