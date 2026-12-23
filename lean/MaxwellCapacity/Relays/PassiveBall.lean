/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Relays.CoreDefs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace RelayCore

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Auxiliary Hilbert-Space Conjugation & Coercive Invertibility Lemmas -/

private lemma transposeOp_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) :
    transposeOp K (1 : H →L[ℂ] H) = 1 := by
  ext x
  change K.toFun ((ContinuousLinearMap.id ℂ H).adjoint (K.toFun x)) = x
  rw [ContinuousLinearMap.adjoint_id]
  exact K.involutive x

private lemma transposeOp_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A + B) = transposeOp K A + transposeOp K B := by
  ext x
  simp [transposeOp, map_add]

private lemma transposeOp_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (c : ℂ) (A : H →L[ℂ] H) :
    transposeOp K (c • A) = c • transposeOp K A := by
  ext x
  change K.toFun ((c • A).adjoint (K.toFun x)) = c • K.toFun (A.adjoint (K.toFun x))
  rw [map_smulₛₗ, smul_apply, map_smulₛₗ]
  simp

private lemma transposeOp_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A * B) = transposeOp K B * transposeOp K A := by
  ext x
  change K.toFun ((A * B).adjoint (K.toFun x)) =
    K.toFun (B.adjoint (K.toFun (K.toFun (A.adjoint (K.toFun x)))))
  rw [K.involutive]
  have hadj : (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp A B
  rw [hadj]
  rfl

/-- Unconditional Lax–Milgram invertibility on any complex Hilbert space via Neumann series
on `1 - t • A`: if `Re ⟨v, A v⟩ ≥ c ‖v‖²` (`c > 0`), then `A` is a unit with `‖A⁻¹‖ ≤ 1 / c`. -/
private lemma unit_of_re_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : H, c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re) :
    ∃ u : (H →L[ℂ] H)ˣ, (u : H →L[ℂ] H) = A ∧ ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / c := by
  by_cases hH : Nontrivial H
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    have hc_le_norm : c ≤ ‖A‖ := by
      have h1 : c * ‖v₀‖ ^ 2 ≤ ‖A‖ * ‖v₀‖ ^ 2 := by
        calc
          c * ‖v₀‖ ^ 2 ≤ (⟪v₀, A v₀⟫_ℂ).re := hcoerc v₀
          _ ≤ ‖⟪v₀, A v₀⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖v₀‖ * ‖A v₀‖ := norm_inner_le_norm v₀ (A v₀)
          _ ≤ ‖v₀‖ * (‖A‖ * ‖v₀‖) := by gcongr; exact A.le_opNorm v₀
          _ = ‖A‖ * ‖v₀‖ ^ 2 := by ring
      have hsq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos hv₀_pos
      nlinarith
    let M : ℝ := ‖A‖ + 1
    have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg A]
    have hc_lt_M : c < M := by dsimp [M]; linarith
    let t : ℝ := c / M ^ 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hq_nonneg : 0 ≤ 1 - c ^ 2 / M ^ 2 := by
      have : c ^ 2 / M ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hq_lt_one : 1 - c ^ 2 / M ^ 2 < 1 := by
      have : 0 < c ^ 2 / M ^ 2 := by positivity
      linarith
    let B : H →L[ℂ] H := 1 - ((t : ℂ) • A)
    have hB_norm : ‖B‖ ≤ Real.sqrt (1 - c ^ 2 / M ^ 2) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro v
      have hsq : ‖B v‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖v‖ ^ 2 := by
        have hBv : B v = v - (t : ℂ) • A v := by simp [B]
        rw [hBv, norm_sub_sq (𝕜 := ℂ)]
        have hinner : RCLike.re ⟪v, (t : ℂ) • A v⟫_ℂ = t * (⟪v, A v⟫_ℂ).re := by
          rw [inner_smul_right]
          simp
        have hnorm_tA : ‖(t : ℂ) • A v‖ ≤ t * M * ‖v‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
          calc
            t * ‖A v‖ ≤ t * (‖A‖ * ‖v‖) := by gcongr; exact A.le_opNorm v
            _ ≤ t * (M * ‖v‖) := by gcongr; dsimp [M]; linarith
            _ = t * M * ‖v‖ := by ring
        have hsq_tA : ‖(t : ℂ) • A v‖ ^ 2 ≤ (t * M) ^ 2 * ‖v‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hnorm_tA 2
          linarith [show (t * M * ‖v‖) ^ 2 = (t * M) ^ 2 * ‖v‖ ^ 2 by ring]
        rw [hinner]
        have hco : c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := hcoerc v
        have hcoeff : 1 - 2 * t * c + (t * M) ^ 2 = 1 - c ^ 2 / M ^ 2 := by
          dsimp [t]; field_simp [ne_of_gt hM]; ring
        have hstep1 : ‖v‖ ^ 2 - 2 * (t * (⟪v, A v⟫_ℂ).re) + ‖(t : ℂ) • A v‖ ^ 2 ≤
            (1 - 2 * t * c + (t * M) ^ 2) * ‖v‖ ^ 2 := by
          have h2 : 2 * t * (c * ‖v‖ ^ 2) ≤ 2 * (t * (⟪v, A v⟫_ℂ).re) := by nlinarith
          linarith
        rwa [hcoeff] at hstep1
      rw [← Real.sqrt_sq (norm_nonneg (B v)), ← Real.sqrt_sq (norm_nonneg v),
        ← Real.sqrt_mul hq_nonneg]
      exact Real.sqrt_le_sqrt hsq
    have hB_lt_one : ‖B‖ < 1 := lt_of_le_of_lt hB_norm (by
      rw [Real.sqrt_lt' (by norm_num)]; linarith)
    let u₁ : (H →L[ℂ] H)ˣ := Units.oneSub B hB_lt_one
    have hu₁_val : (u₁ : H →L[ℂ] H) = (t : ℂ) • A := by
      dsimp [u₁, B]
      rw [Units.val_oneSub]
      abel
    let u : (H →L[ℂ] H)ˣ :=
      { val := A
        inv := (t : ℂ) • ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
        val_inv := by
          have hmul : ((t : ℂ) • A) * ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
            rw [← hu₁_val]; exact u₁.mul_inv
          rw [mul_smul_comm, ← smul_mul_assoc, hmul]
        inv_val := by
          have hmul : ((u₁⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * ((t : ℂ) • A) = 1 := by
            rw [← hu₁_val]; exact u₁.inv_mul
          rw [smul_mul_assoc, ← mul_smul_comm, hmul] }
    refine ⟨u, rfl, ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    let v : H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w
    have hAv : A v = w := by
      have h := congrArg (fun f : H →L[ℂ] H => f w) u.val_inv
      simpa [u, v] using h
    have h1 : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
      calc
        c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := hcoerc v
        _ = (⟪v, w⟫_ℂ).re := by rw [hAv]
        _ ≤ ‖⟪v, w⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    by_cases hv0 : ‖v‖ = 0
    · rw [show ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w‖ = ‖v‖ from rfl, hv0]; positivity
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have h2 : c * ‖v‖ ≤ ‖w‖ := by nlinarith
      rw [show ‖((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w‖ = ‖v‖ from rfl, one_div,
        inv_mul_eq_div, le_div_iff₀ hc]
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hH
    let u : (H →L[ℂ] H)ˣ :=
      { val := A
        inv := A
        val_inv := Subsingleton.elim _ _
        inv_val := Subsingleton.elim _ _ }
    refine ⟨u, rfl, ?_⟩
    have h0 : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity

/-! ### Every operator near `i α` is the response of a strictly passive reciprocal material -/

theorem passive_reciprocal_ball
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) {S : H →L[ℂ] H} {B : ℝ}
    (hS_recip : IsReciprocal K S) (hS_poynting : ∀ v : H, 0 ≤ imQuad S v)
    (hB : 0 < B) (hS_norm : ‖S‖ ≤ B) :
    let α : ℝ := 1 / (10 * B)
    (∀ E : H →L[ℂ] H, IsReciprocal K E → ‖E‖ ≤ α / 2 →
      let T : H →L[ℂ] H := ((Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H) + E
      IsReciprocal K T ∧
      ‖T‖ ≤ (3 / 2 : ℝ) * α ∧
      IsUnit T ∧
      IsUnit (1 + T * S) ∧
      ∃ χ : H →L[ℂ] H,
        IsReciprocal K χ ∧
        (1 + T * S) * χ = T ∧
        (∀ E_inc J : H, J = χ (E_inc + S J) ↔ J = T E_inc) ∧
        (∀ v : H, ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤ imQuad χ v)) ∧
    ((425 : ℝ) / 100000 < (11 / 40 : ℝ) * (1 / (10 * selfOpBound 1 2)) / (23 / 20 : ℝ) ^ 2) := by
  intro α
  let _ := hS_poynting
  have hα : 0 < α := by dsimp [α]; positivity
  have hαB : α * B = 1 / 10 := by dsimp [α]; field_simp [ne_of_gt hB]
  constructor
  · intro E hE_recip hE_norm T
    have hT_recip : IsReciprocal K T := by
      dsimp [IsReciprocal, T]
      rw [transposeOp_add, transposeOp_smul]
      change (Complex.I * (α : ℂ)) • transposeOp K (1 : H →L[ℂ] H) + transposeOp K E =
        (Complex.I * (α : ℂ)) • (1 : H →L[ℂ] H) + E
      rw [transposeOp_one, hE_recip]
    have hT_norm : ‖T‖ ≤ (3 / 2 : ℝ) * α := by
      dsimp [T]
      have h1 : ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H‖ ≤ α := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hα)]
        calc
          α * ‖ContinuousLinearMap.id ℂ H‖ ≤ α * 1 := by
            gcongr; exact ContinuousLinearMap.norm_id_le
          _ = α := mul_one α
      calc
        ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H + E‖
            ≤ ‖(Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H‖ + ‖E‖ := norm_add_le _ _
        _ ≤ α + α / 2 := add_le_add h1 hE_norm
        _ = (3 / 2 : ℝ) * α := by ring
    have hT_im : ∀ v : H, (α / 2) * ‖v‖ ^ 2 ≤ imQuad T v := by
      intro v
      dsimp [imQuad, T]
      rw [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, Complex.add_im]
      have h1 : (Complex.I * (α : ℂ) * ⟪v, v⟫_ℂ).im = α * ‖v‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
        simp [Complex.mul_im, Complex.mul_re, sq]
      have h2 : |(⟪v, E v⟫_ℂ).im| ≤ (α / 2) * ‖v‖ ^ 2 := by
        calc
          |(⟪v, E v⟫_ℂ).im| ≤ ‖⟪v, E v⟫_ℂ‖ := Complex.abs_im_le_norm _
          _ ≤ ‖v‖ * ‖E v‖ := norm_inner_le_norm v (E v)
          _ ≤ ‖v‖ * (‖E‖ * ‖v‖) := by gcongr; exact E.le_opNorm v
          _ ≤ ‖v‖ * ((α / 2) * ‖v‖) := by gcongr
          _ = (α / 2) * ‖v‖ ^ 2 := by ring
      have h3 : -((α / 2) * ‖v‖ ^ 2) ≤ (⟪v, E v⟫_ℂ).im := neg_le_of_abs_le h2
      linarith
    -- Invertibility of T via unit_of_re_coercive on (-I) • T
    have hcoercT : ∀ v : H, (α / 2) * ‖v‖ ^ 2 ≤ (⟪v, ((-Complex.I) • T) v⟫_ℂ).re := by
      intro v
      rw [smul_apply, inner_smul_right]
      have hre : (-Complex.I * ⟪v, T v⟫_ℂ).re = (⟪v, T v⟫_ℂ).im := by
        simp [Complex.mul_re]
      rw [hre]
      exact hT_im v
    obtain ⟨uIT, huIT_val, _⟩ := unit_of_re_coercive (by linarith : 0 < α / 2) hcoercT
    let uT : (H →L[ℂ] H)ˣ :=
      { val := T
        inv := (-Complex.I) • ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
        val_inv := by
          have h : (uIT : H →L[ℂ] H) * ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := uIT.mul_inv
          rw [huIT_val] at h
          rw [mul_smul_comm, ← smul_mul_assoc, h]
        inv_val := by
          have h : ((uIT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uIT : H →L[ℂ] H) = 1 := uIT.inv_mul
          rw [huIT_val] at h
          rw [smul_mul_assoc, ← mul_smul_comm, h] }
    have hT_unit : IsUnit T := ⟨uT, rfl⟩
    -- Invertibility of 1 + T * S and 1 + S * T via Units.oneSub
    have hTS_norm : ‖-(T * S)‖ < 1 := by
      rw [norm_neg]
      calc
        ‖T * S‖ ≤ ‖T‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le T S
        _ ≤ ((3 / 2 : ℝ) * α) * B := mul_le_mul hT_norm hS_norm (norm_nonneg S) (by positivity)
        _ = (3 / 2 : ℝ) * (α * B) := by ring
        _ = 3 / 20 := by rw [hαB]; norm_num
        _ < 1 := by norm_num
    have hST_norm : ‖-(S * T)‖ < 1 := by
      rw [norm_neg]
      calc
        ‖S * T‖ ≤ ‖S‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le S T
        _ ≤ B * ((3 / 2 : ℝ) * α) := mul_le_mul hS_norm hT_norm (norm_nonneg T) (by positivity)
        _ = (3 / 2 : ℝ) * (α * B) := by ring
        _ = 3 / 20 := by rw [hαB]; norm_num
        _ < 1 := by norm_num
    let uTS : (H →L[ℂ] H)ˣ := Units.oneSub (-(T * S)) hTS_norm
    let uST : (H →L[ℂ] H)ˣ := Units.oneSub (-(S * T)) hST_norm
    have huTS_val : (uTS : H →L[ℂ] H) = 1 + T * S := by
      dsimp [uTS]; rw [Units.val_oneSub, sub_neg_eq_add]
    have huST_val : (uST : H →L[ℂ] H) = 1 + S * T := by
      dsimp [uST]; rw [Units.val_oneSub, sub_neg_eq_add]
    have hTS_unit : IsUnit (1 + T * S) := ⟨uTS, huTS_val⟩
    let χ : H →L[ℂ] H := ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * T
    have hmul_left : (1 + T * S) * χ = T := by
      dsimp [χ]; rw [← huTS_val, ← mul_assoc, uTS.mul_inv, one_mul]
    have hmul_right : χ * (1 + S * T) = T := by
      dsimp [χ]
      have hcomm : T * (1 + S * T) = (1 + T * S) * T := by noncomm_ring
      rw [mul_assoc, hcomm, ← mul_assoc, ← huTS_val, uTS.inv_mul, one_mul]
    have hχ_recip : IsReciprocal K χ := by
      dsimp [IsReciprocal]
      have htr : transposeOp K χ * (1 + S * T) = T := by
        have h1 := congrArg (transposeOp K) hmul_left
        rw [IsReciprocal] at hS_recip hT_recip
        rw [transposeOp_mul K (1 + T * S) χ, transposeOp_add, transposeOp_one,
          transposeOp_mul K T S, hS_recip, hT_recip] at h1
        exact h1
      have heq : transposeOp K χ * (uST : H →L[ℂ] H) = χ * (uST : H →L[ℂ] H) := by
        rw [huST_val, htr, hmul_right]
      have h2 := congrArg (fun f => f * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) heq
      simpa [mul_assoc, uST.mul_inv] using h2
    have hLS : ∀ E_inc J : H, J = χ (E_inc + S J) ↔ J = T E_inc := by
      intro E_inc J
      constructor
      · intro hJ
        have h1 := congrArg (fun x => (1 + T * S) x) hJ
        have h2 : (1 + T * S) (χ (E_inc + S J)) = T (E_inc + S J) := by
          change ((1 + T * S) * χ) (E_inc + S J) = T (E_inc + S J)
          rw [hmul_left]
        rw [h2] at h1
        simp only [add_apply, one_apply_eq_self, mul_apply_eq_comp, map_add] at h1
        exact add_right_cancel h1
      · intro hJ
        have h1 : (1 + T * S) J = (1 + T * S) (χ (E_inc + S J)) := by
          have h2 : (1 + T * S) (χ (E_inc + S J)) = T (E_inc + S J) := by
            change ((1 + T * S) * χ) (E_inc + S J) = T (E_inc + S J)
            rw [hmul_left]
          rw [h2]
          simp only [add_apply, one_apply_eq_self, mul_apply_eq_comp, map_add]
          rw [hJ]
        have hcancel : ∀ x : H, ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((1 + T * S) x) = x := by
          intro x
          rw [← huTS_val]
          change (((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (uTS : H →L[ℂ] H)) x = x
          rw [uTS.inv_mul]; rfl
        have h3 := congrArg (fun x => ((uTS⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) h1
        rwa [hcancel, hcancel] at h3
    have hχ_diss : ∀ v : H, ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤ imQuad χ v := by
      intro v
      let w : H := ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) v
      have hv_eq : v = w + S (T w) := by
        have h1 : (uST : H →L[ℂ] H) w = v := by
          change ((uST : H →L[ℂ] H) * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) v = v
          rw [uST.mul_inv]; rfl
        rw [huST_val] at h1
        simpa [add_apply, one_apply_eq_self,
          mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h1.symm
      have hχv : χ v = T w := by
        have h1 : χ ((1 + S * T) w) = T w := by
          change (χ * (1 + S * T)) w = T w
          rw [hmul_right]
        have h2 : (1 + S * T) w = v := by
          rw [← huST_val]
          change ((uST : H →L[ℂ] H) * ((uST⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) v = v
          rw [uST.mul_inv]; rfl
        rw [h2] at h1
        exact h1
      have hv_norm : ‖v‖ ≤ (23 / 20 : ℝ) * ‖w‖ := by
        rw [hv_eq]
        have hST_w : ‖S (T w)‖ ≤ (3 / 20 : ℝ) * ‖w‖ := by
          calc
            ‖S (T w)‖ ≤ ‖S‖ * ‖T w‖ := S.le_opNorm (T w)
            _ ≤ B * (‖T‖ * ‖w‖) := by gcongr; exact T.le_opNorm w
            _ ≤ B * (((3 / 2 : ℝ) * α) * ‖w‖) := by gcongr
            _ = (3 / 2 : ℝ) * (α * B) * ‖w‖ := by ring
            _ = (3 / 20 : ℝ) * ‖w‖ := by rw [hαB]; ring
        calc
          ‖w + S (T w)‖ ≤ ‖w‖ + ‖S (T w)‖ := norm_add_le _ _
          _ ≤ ‖w‖ + (3 / 20 : ℝ) * ‖w‖ := by linarith
          _ = (23 / 20 : ℝ) * ‖w‖ := by ring
      have hw_sq : ‖v‖ ^ 2 / (23 / 20 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]
        have := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        linarith [show ((23 / 20 : ℝ) * ‖w‖) ^ 2 = (23 / 20 : ℝ) ^ 2 * ‖w‖ ^ 2 by ring]
      have him_split : imQuad χ v = imQuad T w - imQuad S (T w) := by
        dsimp [imQuad]
        rw [hχv, hv_eq, inner_add_left, Complex.add_im]
        have hconj : (⟪S (T w), T w⟫_ℂ).im = -(⟪T w, S (T w)⟫_ℂ).im := by
          have h := inner_conj_symm (𝕜 := ℂ) (T w) (S (T w))
          rw [← h, Complex.conj_im]
          ring
        linarith
      have hS_bound : imQuad S (T w) ≤ (9 / 40 : ℝ) * α * ‖w‖ ^ 2 := by
        dsimp [imQuad]
        calc
          (⟪T w, S (T w)⟫_ℂ).im ≤ ‖⟪T w, S (T w)⟫_ℂ‖ := Complex.im_le_norm _
          _ ≤ ‖T w‖ * ‖S (T w)‖ := norm_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖w‖) * (‖S‖ * (‖T‖ * ‖w‖)) := by
              gcongr
              · exact T.le_opNorm w
              · exact (S.le_opNorm (T w)).trans (by gcongr; exact T.le_opNorm w)
          _ ≤ (((3 / 2 : ℝ) * α) * ‖w‖) * (B * (((3 / 2 : ℝ) * α) * ‖w‖)) := by gcongr
          _ = (9 / 4 : ℝ) * (α * B) * α * ‖w‖ ^ 2 := by ring
          _ = (9 / 40 : ℝ) * α * ‖w‖ ^ 2 := by rw [hαB]; ring
      have hT_lo := hT_im w
      have hcomb : (11 / 40 : ℝ) * α * ‖w‖ ^ 2 ≤ imQuad χ v := by linarith
      calc
        ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2
            = (11 / 40 : ℝ) * α * (‖v‖ ^ 2 / (23 / 20 : ℝ) ^ 2) := by ring
        _ ≤ (11 / 40 : ℝ) * α * ‖w‖ ^ 2 := by gcongr
        _ ≤ imQuad χ v := hcomb
    exact ⟨hT_recip, hT_norm, hT_unit, hTS_unit, χ, hχ_recip, hmul_left, hLS, hχ_diss⟩
  · -- Numeric check at B = selfOpBound 1 2 = 44/9
    norm_num [selfOpBound]

end RelayCore
