/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public import MaxwellCapacity.Relays.PassiveBall
public import MaxwellCapacity.Relays.ArcEstimate
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Matrix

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

@[expose] public section
noncomputable section
namespace PassiveRelay
open Filter MeasureTheory RelayCore
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Torus := ℕ → Circle

local instance : MeasurableSpace Torus := borel Torus
local instance : BorelSpace Torus := ⟨rfl⟩

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
lemma unit_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

def δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 3
lemma δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
lemma δle (n : ℕ) : δ n ≤ 1 := by
  unfold δ
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by simp : (1 : ℝ) ≤ n + (1 : ℝ))) |>.trans (by norm_num)

def risk (n : ℕ) : ℝ := n * (4 * Real.pi * δ n)

lemma risk_sum : Summable risk := by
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

lemma spectrum_product {n : ℕ} (M : Mat n) :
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
lemma pencil {n : ℕ} (A B : Mat n) :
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

lemma reverse_pencil {n : ℕ} (A B : Mat n) {z : ℂ} (hz : ‖z‖ = 1) :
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

lemma risk_finite : (∑' n, ENNReal.ofReal (risk n)) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg _ risk_sum]
  · exact ENNReal.ofReal_ne_top
  · intro n
    unfold risk δ
    positivity

def turn (n : ℕ) (t : ℝ) : Torus := Pi.mulSingle n (Circle.exp t)

/-- Rotate a single coordinate of the infinite torus. Invariance on one
side of Fubini converts uniform arc estimates into a Haar measure bound. -/
lemma average_turn (n : ℕ) (E : Set Torus) (hE : MeasurableSet E)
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma norm_K (K : Conjugation H) (x : H) : ‖K.toFun x‖ = ‖x‖ := by
  have hi : (⟪K.toFun x, K.toFun x⟫_ℂ).re = (⟪x, x⟫_ℂ).re := by
    rw [K.inner_conj, Complex.conj_re]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have he : ‖K.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by simpa [← Complex.ofReal_pow] using hi
  nlinarith [norm_nonneg (K.toFun x), norm_nonneg x]

lemma recip_sum {ι : Type*} (K : Conjugation H) (s : Finset ι)
    (W : ι → H →L[ℂ] H) (hW : ∀ i, IsReciprocal K (W i)) :
    IsReciprocal K (∑ i ∈ s, W i) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_sum,
    sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hW i) x

lemma recip_scale (K : Conjugation H) {T : H →L[ℂ] H}
    (ht : IsReciprocal K T) (z : ℂ) : IsReciprocal K (z • T) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_smulₛₗ,
    smul_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact congrArg (z • ·) (DFunLike.congr_fun ht x)

lemma recip_add (K : Conjugation H) {T U : H →L[ℂ] H}
    (ht : IsReciprocal K T) (hu : IsReciprocal K U) : IsReciprocal K (T + U) := by
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, map_add, add_apply]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun ht x) (DFunLike.congr_fun hu x)

lemma recip_tsum (K : Conjugation H) (W : ℕ → H →L[ℂ] H)
    (hW : ∀ n, IsReciprocal K (W n)) (hs : Summable W) :
    IsReciprocal K (∑' n, W n) := by
  unfold IsReciprocal
  ext x
  have hl : Continuous (fun T : H →L[ℂ] H => K.toFun (T.adjoint (K.toFun x))) :=
    K.toFun.continuous.comp (ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const)
  have hr : Continuous (fun T : H →L[ℂ] H => T x) := continuous_id.clm_apply continuous_const
  apply isClosed_eq hl hr |>.mem_of_tendsto hs.hasSum
  exact Eventually.of_forall fun s => DFunLike.congr_fun (recip_sum K s W hW) x

def beam (K : Conjugation H) (w : H) : H →L[ℂ] H :=
  (innerSL ℂ (K.toFun w)).smulRight w

omit [CompleteSpace H] in
lemma beam_apply (K : Conjugation H) (w x : H) :
    beam K w x = ⟪K.toFun w, x⟫_ℂ • w := rfl

lemma beam_recip (K : Conjugation H) (w : H) : IsReciprocal K (beam K w) := by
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
lemma beam_bound (K : Conjugation H) {w : H} (hw : ‖w‖ ≤ 2) :
    ‖beam K w‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [beam_apply, norm_smul]
  calc
    _ ≤ (‖K.toFun w‖ * ‖x‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ (2 * ‖x‖) * 2 := by rw [norm_K]; gcongr
    _ = _ := by ring

def beams {n : ℕ} (K : Conjugation H) (u v : Fin n → H) (z : ℂ) :=
  ∑ i, beam K (v i + z • K.toFun (u i))

omit [CompleteSpace H] in
lemma beams_bound {n : ℕ} (K : Conjugation H) {u v : Fin n → H}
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
lemma beams_matrix {n : ℕ} (K : Conjugation H) {u v : Fin n → H}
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

omit [CompleteSpace H] in
lemma comp_smul {n : ℕ} (u v : Fin n → H) (z : ℂ) (T : H →L[ℂ] H) :
    compression u v (z • T) = z • compression u v T := by
  ext i j
  simp [compression, inner_smul_right]

omit [CompleteSpace H] in
lemma comp_add {n : ℕ} (u v : Fin n → H) (T U : H →L[ℂ] H) :
    compression u v (T + U) = compression u v T + compression u v U := by
  ext i j
  simp [compression, inner_add_right]

/-- Sum a norm-summable family with freely varying unit phases. -/
def synth (W : ℕ → H →L[ℂ] H) (x : Torus) : H →L[ℂ] H :=
  ∑' n, (x n : ℂ) • W n

lemma eval_series (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖))
    (x : Torus) : Summable (fun n => (x n : ℂ) • W n) :=
  Summable.of_norm_bounded hs fun _ => by simp [norm_smul]

omit [CompleteSpace H] in
lemma synth_norm (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖)) (x : Torus) :
    ‖synth W x‖ ≤ ∑' n, ‖W n‖ := by
  have h : Summable (fun n => ‖(x n : ℂ) • W n‖) := by simpa [norm_smul] using hs
  simpa only [norm_smul, Circle.norm_coe, one_mul, synth] using norm_tsum_le_tsum_norm h

lemma synth_continuous (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖)) :
    Continuous (synth W) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact continuous_tsum (fun n => (hc.comp (continuous_apply n)).smul continuous_const)
    hs fun n x => by simp [norm_smul]

lemma isolate_term (W : ℕ → H →L[ℂ] H) (hs : Summable (fun n => ‖W n‖))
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

lemma budget {α : ℝ} (hα : 0 < α) :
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

def center (α : ℝ) : H →L[ℂ] H := (Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H

lemma center_recip (K : Conjugation H) (α : ℝ) : IsReciprocal K (center α) := by
  apply recip_scale
  unfold IsReciprocal
  ext x
  simp only [transposeOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, K.involutive]

lemma small_rotation (K : Conjugation H) {α : ℝ} (hα : 0 < α)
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

lemma realize (K : Conjugation H) (S : H →L[ℂ] H)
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
  have h := (passive_reciprocal_ball K hs hrad hB hS).1 (T - center α) ht hn
  simp only [center, α, add_sub_cancel] at h
  obtain ⟨hrec,hbound,_,_,χ,hχ,_,heq,hpos⟩ := h
  exact ⟨χ, (11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2, by positivity, hbound.trans hsmall,
    hrec,hχ,hpos,heq⟩

lemma det_scale {n : ℕ} (M : Mat n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(z • M).det‖ = ‖M.det‖ := by rw [Matrix.det_smul, norm_mul, norm_pow, hz, one_pow, one_mul]

end PassiveRelay
end
end
