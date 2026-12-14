/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import MaxwellCapacity.Proofs.RelaysCore
import MaxwellCapacity.Proofs.RelaysNetwork
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.Matrix

/-! # One passive reciprocal relay for two families of transmission tests

This is the simultaneous determinant lower bound underlying Theorem 4.
The frames may change with the dimension. The relay stays fixed.
The conclusion concerns compressed transfer matrices, leaving the Maxwell
singular-value asymptotics and the channel capacity interpretation separate.
-/

@[expose] public section
noncomputable section
namespace PassiveRelay
open Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reciprocity is symmetry for the transpose defined by the conjugation K. -/
def Reciprocal (K : H →L⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  ∀ x, K (T.adjoint (K x)) = T x

/-- Transmission between input vectors u and test vectors v. -/
def compression {n : ℕ} (u v : Fin n → H) (T : H →L[ℂ] H) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟪v i, T (u j)⟫_ℂ

end PassiveRelay
end
end

noncomputable section
namespace PassiveRelay
open Filter MeasureTheory MaxwellCapacity
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Torus := ℕ → Circle

local instance : MeasurableSpace Torus := borel Torus
local instance : BorelSpace Torus := ⟨rfl⟩

private def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
private lemma unit_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private def δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 3
private lemma δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
private lemma δle (n : ℕ) : δ n ≤ 1 := by
  unfold δ
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by simp : (1 : ℝ) ≤ n + (1 : ℝ))) |>.trans (by norm_num)

private def risk (n : ℕ) : ℝ := n * (4 * Real.pi * δ n)

private lemma risk_sum : Summable risk := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left (4 * Real.pi))
  · intro n
    unfold risk δ
    positivity
  · intro n
    unfold risk δ
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp
    linarith [Real.pi_pos]

private lemma spectrum_product {n : ℕ} (M : Mat n) :
    ∃ x : Fin n → ℂ, ∀ z : ℂ, M.charpoly.eval z = ∏ j, (z - x j) := by
  have aux (s : Multiset ℂ) (d : ℕ) (h : s.toList.length = d) :
      ∃ x : Fin d → ℂ, s = Finset.univ.val.map x := by
    subst d
    refine ⟨s.toList.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  obtain ⟨x, hx⟩ := aux M.charpoly.roots n (by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  have hf := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  rw [hx, Multiset.map_map] at hf
  have hp : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i)) := hf
  exact ⟨x, fun z => by simp only [hp, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]⟩

/-- A determinant pencil with nonsingular linear term is a scalar multiple
of a characteristic polynomial. A singular term makes the lower bound zero. -/
private lemma pencil {n : ℕ} (A B : Mat n) :
    ∃ x : Fin n → ℂ, ∀ z : ℂ,
      ‖B.det‖ * ‖∏ i, (z - x i)‖ ≤ ‖(A + z • B).det‖ := by
  by_cases h : B.det = 0
  · exact ⟨fun _ => 0, fun z => by simp [h]⟩
  obtain ⟨x,hx⟩ := spectrum_product (-(B⁻¹ * A))
  refine ⟨x, fun z => le_of_eq ?_⟩
  rw [← hx, Matrix.eval_charpoly, ← norm_mul, ← Matrix.det_mul,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, sub_neg_eq_add, mul_add,
      mul_smul_comm, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      one_mul, add_comm]

private lemma reverse_pencil {n : ℕ} (A B : Mat n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B.conjTranspose + z • A.conjTranspose).det‖ = ‖(A + z • B).det‖ := by
  have h : z * star z = 1 := by
    change z * conj z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hm : B.conjTranspose + z • A.conjTranspose = z • (A + z • B).conjTranspose := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, smul_add, smul_smul, h,
        one_smul, add_comm]
  rw [hm, Matrix.det_smul, norm_mul, norm_pow, hz, one_pow, one_mul,
    Matrix.det_conjTranspose, norm_star]

private lemma risk_finite : (∑' n, ENNReal.ofReal (risk n)) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg _ risk_sum]
  · exact ENNReal.ofReal_ne_top
  · intro n
    unfold risk δ
    positivity

/-- A bad compression must lie close to one of n roots. -/
private lemma arc_bound {n : ℕ} (A B : Mat n) :
    volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖(A + phase t • B).det‖ < δ n ^ n * ‖B.det‖} ≤ ENNReal.ofReal (risk n) := by
  obtain ⟨x,hx⟩ := pencil A B
  refine (measure_mono ?_).trans ((thm_5_6_poly_anticoncentration_arc_proved).2.1
    0 1 n x (δ n) zero_le_one (by linarith [Real.pi_gt_three]) (δpos n))
  rintro t ⟨ht, hb⟩
  refine ⟨ht, ?_⟩
  by_contra! h
  apply hb.not_ge
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (hx (phase t))

private lemma arc_success (A B : ∀ n, Mat n) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (1/16)),
      ∀ᶠ n in atTop, δ n ^ n * ‖(B n).det‖ ≤ ‖(A n + phase t • B n).det‖ := by
  let bad (n : ℕ) := {t : ℝ | ‖(A n + phase t • B n).det‖ < δ n ^ n * ‖(B n).det‖}
  have hb (n : ℕ) : (volume.restrict (Set.Icc (0 : ℝ) (1/16))) (bad n) ≤
      ENNReal.ofReal (risk n) := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine (measure_mono ?_).trans (arc_bound (A n) (B n))
    exact fun _ h => ⟨⟨h.2.1, h.2.2.trans (by norm_num)⟩, h.1⟩
  have ha := ae_eventually_notMem (s := bad)
    ((ENNReal.tsum_le_tsum hb).trans_lt (lt_top_iff_ne_top.mpr risk_finite)).ne
  exact ha.mono fun _ ht => ht.mono fun _ hn => le_of_not_gt hn

/-- One phase near 1 protects a leading coefficient and, in a second
family, a constant coefficient. The latter uses an adjoint pencil. -/
private lemma common_phase (A B C D : ∀ n, Mat n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z - 1‖ ≤ 1/8 ∧ ∀ᶠ n in atTop,
      δ n ^ n * ‖(B n).det‖ ≤ ‖(A n + z • B n).det‖ ∧
      δ n ^ n * ‖(C n).det‖ ≤ ‖(C n + z • D n).det‖ := by
  have hn : NeZero (volume.restrict (Set.Icc (0 : ℝ) (1/16))) := by
    constructor
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨t,ht,ha,hb⟩ := ((ae_restrict_mem measurableSet_Icc).and
    ((arc_success A B).and (arc_success (fun n => (D n).conjTranspose)
      (fun n => (C n).conjTranspose)))).exists
  refine ⟨phase t, unit_phase t, ?_, ?_⟩
  · have he : ‖Complex.I * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
    exact (Complex.norm_exp_sub_one_le (he.trans_le (ht.2.trans (by norm_num)))).trans
      (by rw [he]; linarith [ht.2])
  · filter_upwards [ha,hb] with n h₁ h₂
    rw [Matrix.det_conjTranspose, norm_star, reverse_pencil _ _ (unit_phase _)] at h₂
    exact ⟨h₁,h₂⟩

private def turn (n : ℕ) (t : ℝ) : Torus := Pi.mulSingle n (Circle.exp t)

/-- Rotate a single coordinate of the infinite torus. Invariance on one
side of Fubini converts uniform arc estimates into a Haar measure bound. -/
private lemma average_turn (n : ℕ) (E : Set Torus) (hE : MeasurableSet E)
    (h : ∀ x : Torus, volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ turn n t * x ∈ E} ≤
      ENNReal.ofReal (risk n)) :
    Measure.haar E ≤ ENNReal.ofReal (risk n) * (Measure.haar : Measure Torus) Set.univ := by
  let μ : Measure Torus := Measure.haar
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  let S := {p : ℝ × Torus | turn n p.1 * p.2 ∈ E}
  have hturn : Continuous (turn n) :=
    (continuous_mulSingle (A := fun _ : ℕ => Circle) n).comp Circle.exp.continuous
  have hm : MeasurableSet S :=
    hE.preimage ((hturn.comp continuous_fst).mul continuous_snd).measurable
  have hv : ν Set.univ = 1 := by
    simp [ν, Measure.restrict_apply' measurableSet_Icc, Real.volume_Icc]
  calc
    μ E = (ν.prod μ) S := by
      rw [Measure.prod_apply hm]
      have he (t : ℝ) : μ (Prod.mk t ⁻¹' S) = μ E := measure_preimage_mul μ (turn n t) E
      simp only [he, lintegral_const, hv, mul_one]
    _ ≤ ENNReal.ofReal (risk n) * μ Set.univ := by
      rw [Measure.prod_apply_symm hm, ← lintegral_const]
      apply lintegral_mono
      intro x
      dsimp only [ν]
      rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
      exact h x

private lemma choose_sequence (M : ∀ n, Torus → Mat n) (B : ∀ n, Mat n)
    (hm : ∀ n, Continuous (M n))
    (h : ∀ n (x : Torus), ∃ A : Mat n, ∀ t : ℝ,
      M n (turn n t * x) = A + phase t • ((x n : ℂ) • B n)) :
    ∃ x : Torus, ∀ᶠ n in atTop, δ n ^ n * ‖(B n).det‖ ≤ ‖(M n x).det‖ := by
  let μ : Measure Torus := Measure.haar
  let bad (n : ℕ) := {x : Torus | ‖(M n x).det‖ < δ n ^ n * ‖(B n).det‖}
  have hb (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (risk n) * μ Set.univ := by
    apply average_turn n _ (isOpen_lt (hm n).matrix_det.norm continuous_const).measurableSet
    intro x
    obtain ⟨A,hA⟩ := h n x
    refine (measure_mono ?_).trans (arc_bound A ((x n : ℂ) • B n))
    rintro t ⟨ht, ht'⟩
    refine ⟨ht, ?_⟩
    rw [Matrix.det_smul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, ← hA]
    exact ht'
  have ht : (∑' n, μ (bad n)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top risk_finite (measure_ne_top _ _))
  obtain ⟨x,hx⟩ := (ae_eventually_notMem ht).exists
  exact ⟨x,hx.mono fun _ hn => le_of_not_gt hn⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_K (K : Conjugation H) (x : H) : ‖K.toFun x‖ = ‖x‖ := by
  have hi : (⟪K.toFun x, K.toFun x⟫_ℂ).re = (⟪x, x⟫_ℂ).re := by
    rw [K.inner_conj, Complex.conj_re]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have he : ‖K.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by simpa [← Complex.ofReal_pow] using hi
  nlinarith [norm_nonneg (K.toFun x), norm_nonneg x]

private lemma recip_sum {ι : Type*} (K : Conjugation H) (s : Finset ι)
    (W : ι → H →L[ℂ] H) (hW : ∀ i, IsReciprocal K (W i)) :
    IsReciprocal K (∑ i ∈ s, W i) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_sum,
    sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hW i) x

private lemma recip_scale (K : Conjugation H) {T : H →L[ℂ] H}
    (ht : IsReciprocal K T) (z : ℂ) : IsReciprocal K (z • T) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_smulₛₗ,
    smul_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact congrArg (z • ·) (DFunLike.congr_fun ht x)

private lemma recip_add (K : Conjugation H) {T U : H →L[ℂ] H}
    (ht : IsReciprocal K T) (hu : IsReciprocal K U) : IsReciprocal K (T + U) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_add, add_apply]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun ht x) (DFunLike.congr_fun hu x)

private lemma recip_tsum (K : Conjugation H) (W : ℕ → H →L[ℂ] H)
    (hW : ∀ n, IsReciprocal K (W n)) (hs : Summable W) :
    IsReciprocal K (∑' n, W n) := by
  unfold IsReciprocal
  ext x
  have hl : Continuous (fun T : H →L[ℂ] H => K.toFun (T.adjoint (K.toFun x))) :=
    K.toFun.continuous.comp (ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const)
  have hr : Continuous (fun T : H →L[ℂ] H => T x) := continuous_id.clm_apply continuous_const
  apply isClosed_eq hl hr |>.mem_of_tendsto hs.hasSum
  exact Eventually.of_forall fun s => DFunLike.congr_fun (recip_sum K s W hW) x

private def beam (K : Conjugation H) (w : H) : H →L[ℂ] H :=
  (innerSL ℂ (K.toFun w)).smulRight w

omit [CompleteSpace H] in
private lemma beam_apply (K : Conjugation H) (w x : H) :
    beam K w x = ⟪K.toFun w, x⟫_ℂ • w := rfl

private lemma beam_recip (K : Conjugation H) (w : H) : IsReciprocal K (beam K w) := by
  unfold IsReciprocal
  ext x
  apply ext_inner_left ℂ
  intro y
  have h (a b : H) : ⟪a, K.toFun b⟫_ℂ = conj ⟪K.toFun a, b⟫_ℂ := by
    simpa only [K.involutive] using K.inner_conj (K.toFun a) b
  simp only [transposeOp, ContinuousLinearMap.comp_apply]
  rw [h, ContinuousLinearMap.adjoint_inner_right, beam_apply, beam_apply,
    inner_smul_left, inner_smul_right, K.inner_conj, h]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [inner_conj_symm, mul_comm]

omit [CompleteSpace H] in
private lemma beam_bound (K : Conjugation H) {w : H} (hw : ‖w‖ ≤ 2) :
    ‖beam K w‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [beam_apply, norm_smul]
  calc
    _ ≤ (‖K.toFun w‖ * ‖x‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ (2 * ‖x‖) * 2 := by rw [norm_K]; gcongr
    _ = _ := by ring

private def beams {n : ℕ} (K : Conjugation H) (u v : Fin n → H) (z : ℂ) :=
  ∑ i, beam K (v i + z • K.toFun (u i))

omit [CompleteSpace H] in
private lemma beams_bound {n : ℕ} (K : Conjugation H) {u v : Fin n → H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖beams K u v z‖ ≤ 4 * n := by
  unfold beams
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply beam_bound
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_K, hz, hu.norm_eq_one, hv.norm_eq_one]
      norm_num
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

omit [CompleteSpace H] in
private lemma beams_matrix {n : ℕ} (K : Conjugation H) {u v : Fin n → H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (z : ℂ) :
    compression u v (beams K u v z) =
      (1 + z • (Matrix.of fun i j => ⟪v i, K.toFun (u j)⟫_ℂ)) *
      ((Matrix.of fun i j => ⟪K.toFun (v i), u j⟫_ℂ) + z • (1 : Mat n)) := by
  ext i j
  simp only [compression, Matrix.of_apply, beams, sum_apply, beam_apply, inner_sum,
    Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right, map_add, map_smulₛₗ, K.involutive, inner_add_left,
    inner_smul_left, inner_add_right, inner_smul_right, orthonormal_iff_ite.mp hu,
    orthonormal_iff_ite.mp hv, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- A rank-one construction for arbitrary, possibly unrelated, pairs of frames.
A common phase controls the two factors of their compression. -/
private lemma frame_operators (K : Conjugation H) (u v : ∀ n, Fin n → H)
    (hu : ∀ n, Orthonormal ℂ (u n)) (hv : ∀ n, Orthonormal ℂ (v n)) :
    ∃ W : ℕ → H →L[ℂ] H, (∀ n, IsReciprocal K (W n)) ∧ (∀ n, ‖W n‖ ≤ 4 * n) ∧
      ∀ᶠ n in atTop, (δ n ^ 2) ^ n ≤ ‖(compression (u n) (v n) (W n)).det‖ := by
  let A (n : ℕ) : Mat n := Matrix.of fun i j => ⟪K.toFun (v n i), u n j⟫_ℂ
  let D (n : ℕ) : Mat n := Matrix.of fun i j => ⟪v n i, K.toFun (u n j)⟫_ℂ
  obtain ⟨z, hz, _, hg⟩ := common_phase A (fun _ => 1) (fun _ => 1) D
  refine ⟨fun n => beams K (u n) (v n) z, fun n => recip_sum _ _ _ (fun _ => beam_recip _ _),
    fun n => beams_bound K (hu n) (hv n) hz, ?_⟩
  filter_upwards [hg] with n hn
  simp only [Matrix.det_one, norm_one, mul_one] at hn
  rw [beams_matrix K (hu n) (hv n), Matrix.det_mul, norm_mul, sq, mul_pow]
  exact mul_le_mul hn.2 hn.1 (pow_nonneg (δpos n).le n) (norm_nonneg _)

omit [CompleteSpace H] in
private lemma comp_smul {n : ℕ} (u v : Fin n → H) (z : ℂ) (T : H →L[ℂ] H) :
    compression u v (z • T) = z • compression u v T := by
  ext i j
  simp [compression, inner_smul_right]

omit [CompleteSpace H] in
private lemma comp_add {n : ℕ} (u v : Fin n → H) (T U : H →L[ℂ] H) :
    compression u v (T + U) = compression u v T + compression u v U := by
  ext i j
  simp [compression, inner_add_right]

/-- Sum a norm-summable family with freely varying unit phases. -/
private def synth (W : ℕ → H →L[ℂ] H) (x : Torus) : H →L[ℂ] H :=
  ∑' n, (x n : ℂ) • W n

private lemma eval_series (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖))
    (x : Torus) : Summable (fun n => (x n : ℂ) • W n) :=
  Summable.of_norm_bounded hs fun _ => by simp [norm_smul]

omit [CompleteSpace H] in
private lemma synth_norm (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖)) (x : Torus) :
    ‖synth W x‖ ≤ ∑' n, ‖W n‖ := by
  have h : Summable (fun n => ‖(x n : ℂ) • W n‖) := by simpa [norm_smul] using hs
  simpa only [norm_smul, Circle.norm_coe, one_mul, synth] using norm_tsum_le_tsum_norm h

private lemma synth_continuous (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖)) :
    Continuous (synth W) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact continuous_tsum (fun n => (hc.comp (continuous_apply n)).smul continuous_const)
    hs fun n x => by simp [norm_smul]

private lemma isolate_term (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖))
    (x : Torus) (n : ℕ) :
    ∃ U : H →L[ℂ] H, ∀ t, synth W (turn n t * x) = U + phase t • ((x n : ℂ) • W n) := by
  refine ⟨∑' j, if j = n then 0 else (x j : ℂ) • W j, fun t => ?_⟩
  unfold synth
  rw [(eval_series W hs _).tsum_eq_add_tsum_ite n, add_comm]
  congr 1
  · apply tsum_congr
    intro j
    by_cases hj : j = n
    · simp [hj]
    simp [turn, hj]
  · rw [Pi.mul_apply, turn, Pi.mulSingle_eq_same, Circle.coe_mul, Circle.coe_exp,
      phase, mul_comm (t : ℂ), mul_smul]

private lemma series_choice (K : Conjugation H) (u v : ∀ n, Fin n → H)
    (T : H →L[ℂ] H) (W : ℕ → H →L[ℂ] H) (hw : ∀ n, IsReciprocal K (W n))
    (hs : Summable (fun n => ‖W n‖)) :
    ∃ E : H →L[ℂ] H, IsReciprocal K E ∧ ‖E‖ ≤ (∑' n, ‖W n‖) ∧
      ∀ᶠ n in atTop, δ n ^ n * ‖(compression (u n) (v n) (W n)).det‖ ≤
        ‖(compression (u n) (v n) (T + E)).det‖ := by
  let M (n : ℕ) (x : Torus) := compression (u n) (v n) (T + synth W x)
  let B (n : ℕ) := compression (u n) (v n) (W n)
  have hc (n : ℕ) : Continuous (M n) := by
    apply continuous_matrix
    intro i j
    exact continuous_const.inner ((continuous_const.add
      (synth_continuous W hs)).clm_apply continuous_const)
  have hh (n : ℕ) (x : Torus) : ∃ A : Mat n, ∀ t : ℝ,
      M n (turn n t * x) = A + phase t • ((x n : ℂ) • B n) := by
    obtain ⟨U, hu⟩ := isolate_term W hs x n
    refine ⟨compression (u n) (v n) (T + U), fun t => ?_⟩
    unfold M B
    rw [hu, ← add_assoc, comp_add, comp_smul, comp_smul]
  obtain ⟨x,hx⟩ := choose_sequence M B hc hh
  exact ⟨synth W x, recip_tsum K _ (fun i => recip_scale K (hw i) _) (eval_series W hs x),
    synth_norm W hs x, hx⟩

private lemma budget {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      Summable (fun n : ℕ => c * δ n * (4 * n)) ∧
      (∑' n : ℕ, c * δ n * (4 * n)) ≤ α / 4 := by
  let f (n : ℕ) := δ n * (4 * n)
  have hf : Summable f := by
    apply (risk_sum.mul_left (Real.pi)⁻¹).congr
    intro n
    unfold risk f
    have := Real.pi_pos
    field_simp
  have hf0 : 0 ≤ ∑' n, f n := tsum_nonneg fun n => mul_nonneg (δpos n).le (by positivity)
  let c := min 1 (α / 4 / (1 + ∑' n, f n))
  have hc : 0 < c := by unfold c; positivity
  have hs : Summable (fun n : ℕ => c * δ n * (4 * n)) := by
    simpa only [f, mul_assoc] using hf.mul_left c
  refine ⟨c,hc,min_le_left _ _,hs,?_⟩
  simp_rw [mul_assoc c, tsum_mul_left]
  change c * (∑' n, f n) ≤ α / 4
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le).trans
    ((le_div_iff₀ (by positivity : 0 < 1 + ∑' n, f n)).mp (min_le_right _ _))

private def center (α : ℝ) : H →L[ℂ] H := (Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H

private lemma center_recip (K : Conjugation H) (α : ℝ) : IsReciprocal K (center α) := by
  apply recip_scale
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, K.involutive]

private lemma perturbation (K : Conjugation H) (u v : ∀ n, Fin n → H)
    (hu : ∀ n, Orthonormal ℂ (u n)) (hv : ∀ n, Orthonormal ℂ (v n))
    {α : ℝ} (hα : 0 < α) :
    ∃ (E : H →L[ℂ] H) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ IsReciprocal K E ∧ ‖E‖ ≤ α / 4 ∧
      ∀ᶠ n in atTop, (c * δ n ^ 4) ^ n ≤
        ‖(compression (u n) (v n) (center α + E)).det‖ := by
  obtain ⟨W,hW,hn,hdet⟩ := frame_operators K u v hu hv
  obtain ⟨c,hc,hc',hs,hb⟩ := budget hα
  let V (n : ℕ) := ((c * δ n : ℝ) : ℂ) • W n
  have hpt (n : ℕ) : ‖V n‖ ≤ c * δ n * (4 * n) := by
    have hd := δpos n
    unfold V
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hn n) (by positivity)
  have hvn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs
  obtain ⟨E,hE,hEn,he⟩ := series_choice K u v (center α) V
    (fun n => recip_scale _ (hW n) _) hvn
  refine ⟨E,c,hc,hc',hE,hEn.trans ((hvn.tsum_le_tsum hpt hs).trans hb),?_⟩
  filter_upwards [he,hdet] with n he' hd
  have hp := δpos n
  refine le_trans ?_ he'
  unfold V
  rw [comp_smul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ = δ n ^ n * ((c * δ n) ^ n * (δ n ^ 2) ^ n) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
      (by positivity)

private lemma small_rotation (K : Conjugation H) {α : ℝ} (hα : 0 < α)
    {E : H →L[ℂ] H} (hE : IsReciprocal K E) (hn : ‖E‖ ≤ α/4)
    {z : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z-1‖ ≤ 1/8) :
    IsReciprocal K (z • (center α + E) - center α) ∧
    ‖z • (center α + E) - center α‖ ≤ α / 2 := by
  have he : z • (center α : H →L[ℂ] H) - center α = (z-1) • center α := by
    rw [sub_smul, one_smul]
  rw [smul_add, add_sub_right_comm, he]
  refine ⟨recip_add K (recip_scale _ (center_recip K α) _) (recip_scale K hE z), ?_⟩
  have hc : ‖(center α : H →L[ℂ] H)‖ ≤ α := by
    rw [center, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hα]
    exact mul_le_of_le_one_right hα.le ContinuousLinearMap.norm_id_le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hz, one_mul]
  linarith [mul_le_mul hz' hc (norm_nonneg _) (by norm_num)]

private lemma realize (K : Conjugation H) (S : H →L[ℂ] H)
    (hs : IsReciprocal K S) (hrad : ∀ x, 0 ≤ imQuad S x)
    {b : ℝ} (hb : 0 < b) :
    ∃ α : ℝ, 0 < α ∧ ∀ T : H →L[ℂ] H,
      IsReciprocal K (T - center α) → ‖T - center α‖ ≤ α / 2 →
      ∃ (χ : H →L[ℂ] H) (η : ℝ), 0 < η ∧ ‖T‖ ≤ b ∧ IsReciprocal K T ∧
        IsReciprocal K χ ∧ (∀ x, η * ‖x‖ ^ 2 ≤ imQuad χ x) ∧
        (∀ e j, j = χ (e + S j) ↔ j = T e) := by
  let B := ‖S‖ + 1 / b
  have hB : 0 < B := by unfold B; positivity
  have hS : ‖S‖ ≤ B := le_add_of_nonneg_right (by positivity)
  let α := 1 / (10 * B)
  have hα : 0 < α := by unfold α; positivity
  have hsmall : 3 / 2 * α ≤ b := by
    have h : 1 ≤ b * B := by
      unfold B
      rw [mul_add, mul_one_div, div_self hb.ne']
      exact le_add_of_nonneg_left (by positivity)
    rw [show α = 1 / (10 * B) from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨α,hα,fun T ht hn => ?_⟩
  have h := (thm_5_2_passive_reciprocal_ball_proved K hs hrad hB hS).1 (T - center α) ht hn
  simp only [center, α, add_sub_cancel] at h
  obtain ⟨hrec,hbound,_,_,χ,hχ,_,heq,hpos⟩ := h
  exact ⟨χ, (11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2, by positivity, hbound.trans hsmall,
    hrec,hχ,hpos,heq⟩

private lemma det_scale {n : ℕ} (M : Mat n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(z • M).det‖ = ‖M.det‖ := by rw [Matrix.det_smul, norm_mul, norm_pow, hz, one_pow, one_mul]

private lemma comparisons {n : ℕ} (M N X Y D F : Mat n)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hm : (c * δ n ^ 4) ^ n ≤ ‖M.det‖)
    (ha : δ n ^ n * ‖(Y * M * X).det‖ ≤ ‖(D + z • (Y * M * X)).det‖)
    (hf : δ n ^ n * ‖F.det‖ ≤ ‖(F + z • N).det‖) :
    let R := Y * (z • M) * X
    let a := (c / ((n : ℝ) + 1) ^ 15) ^ n
    a * (‖Y.det‖ * ‖X.det‖) ≤ ‖R.det‖ ∧
    a * (‖Y.det‖ * ‖X.det‖) ≤ ‖(D + R).det‖ ∧
    a * ‖F.det‖ ≤ ‖(F + z • N).det‖ := by
  have hd := δpos n
  have hd' := δle n
  have he : c / ((n : ℝ) + 1) ^ 15 = δ n * (c * δ n ^ 4) := by
    unfold δ
    rw [show 15 = 3 * 5 by decide, pow_mul, one_div, div_eq_mul_inv, ← inv_pow]
    ring
  have h1 : δ n ^ n ≤ 1 := pow_le_one₀ hd.le hd'
  have h2 : c * δ n ^ 4 ≤ 1 := by
    exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hd.le hd')).trans hc'
  have h3 : (c * δ n ^ 4) ^ n * (‖Y.det‖ * ‖X.det‖) ≤ ‖(Y * M * X).det‖ := by
    rw [Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, mul_comm ‖Y.det‖ ‖M.det‖,
        mul_assoc ‖M.det‖]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, det_scale _ hz, he, mul_pow, mul_assoc]
  refine ⟨(mul_le_of_le_one_left (by positivity) h1).trans h3,
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ha, ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) h2)) (norm_nonneg _)).trans hf

end PassiveRelay
end

@[expose] public section
noncomputable section
namespace PassiveRelay
open Filter
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Given a conjugation K and a reciprocal self-interaction S with
nonnegative imaginary quadratic form, one fixed strictly passive reciprocal
susceptibility realizes a reciprocal response T below any prescribed positive
norm ceiling. For all sufficiently large dimensions the scattered determinant
and its sum-channel counterpart retain the leg product, while a second
sum-channel determinant retains its direct term, all up to a common factor
(c/(n+1)^15)^n. Only the first pair of frames must be orthonormal. -/
theorem simultaneous_transmission (K : H →L⋆[ℂ] H)
    (hK : ∀ x, K (K x) = x)
    (hinner : ∀ x y, ⟪K x, K y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (S : H →L[ℂ] H) (hs : Reciprocal K S)
    (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im)
    (b : ℝ) (hb : 0 < b)
    (u v p q : ∀ n : ℕ, Fin n → H)
    (hu : ∀ n, Orthonormal ℂ (u n)) (hv : ∀ n, Orthonormal ℂ (v n))
    (X Y D F : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) :
    ∃ (T χ : H →L[ℂ] H) (η c : ℝ),
      0 < η ∧ 0 < c ∧ ‖T‖ ≤ b ∧ Reciprocal K T ∧ Reciprocal K χ ∧
      (∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) ∧
      (∀ e j, j = χ (e + S j) ↔ j = T e) ∧
      ∀ᶠ n in atTop,
        let R := Y n * compression (u n) (v n) T * X n
        let a := (c / ((n : ℝ) + 1) ^ 15) ^ n
        a * (‖(Y n).det‖ * ‖(X n).det‖) ≤ ‖R.det‖ ∧
        a * (‖(Y n).det‖ * ‖(X n).det‖) ≤ ‖(D n + R).det‖ ∧
        a * ‖(F n).det‖ ≤ ‖(F n + compression (p n) (q n) T).det‖ := by
  let κ : MaxwellCapacity.Conjugation H := ⟨K, hK, hinner⟩
  have hs' : MaxwellCapacity.IsReciprocal κ S := ContinuousLinearMap.ext hs
  obtain ⟨α,hα,build⟩ := realize κ S hs' hrad hb
  obtain ⟨E,c,hc,hc',hE,hn,he⟩ := perturbation κ u v hu hv hα
  let T₀ := center α + E
  let M (n : ℕ) := compression (u n) (v n) T₀
  let N (n : ℕ) := compression (p n) (q n) T₀
  obtain ⟨z,hz,hz',hphase⟩ := common_phase D (fun n => Y n * M n * X n) F N
  obtain ⟨hr,hb'⟩ := small_rotation κ hα hE hn hz hz'
  obtain ⟨χ,η,hη,ht,ht',hχ,hpass,heq⟩ := build (z • T₀) hr hb'
  refine ⟨z • T₀,χ,η,c,hη,hc,ht,fun x => DFunLike.congr_fun ht' x,
    fun x => DFunLike.congr_fun hχ x, hpass, heq, ?_⟩
  filter_upwards [he,hphase] with n hm hg
  simp only [comp_smul]
  exact comparisons (M n) (N n) (X n) (Y n) (D n) (F n) hc hc' hz hm hg.1 hg.2

end PassiveRelay
