/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.GaussMix
public import MaxwellCapacity.Capacity.InfoCore
public import MaxwellCapacity.Defs
public import MaxwellCapacity.SingularNumbers.SNumHorn
public import MaxwellCapacity.SingularNumbers.SNumRules

/-! An upper bound for the information of a real Gaussian channel whose signals lie near finitely many centers. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MaxwellCapacity

/-- The information-radius inequality for the real Gaussian channel. -/
private theorem realChannel_information_radius
    {X : Type*} [MeasurableSpace X] {r : ℕ}
    (π : Measure X) [IsProbabilityMeasure π]
    (a : X → Fin r → ℝ) (ha : Measurable a)
    (σ : ℝ) (hσ : 0 < σ)
    (Q : Measure (Fin r → ℝ)) [IsProbabilityMeasure Q] :
    mutualInfo (realChannelLaw π a σ) ≤
      ∫⁻ x, klDiv ((realNoise r σ).map (fun z => a x + z)) Q ∂π := by
  have : IsProbabilityMeasure (realNoise r σ) := by
    unfold realNoise
    infer_instance
  exact info_le_lintegral (ν := realNoise r σ) (π := π) ha Q

/-- Increasing a nonnegative singular value increases its logarithmic contribution. -/
private theorem gaussian_log_le
    {σ β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    Real.log (1 + β ^ 2 / σ ^ 2) ≤
      Real.log (1 + γ ^ 2 / σ ^ 2) := by
  have hsq : β ^ 2 ≤ γ ^ 2 := by
    nlinarith
  apply Real.log_le_log (by positivity)
  exact add_le_add (le_refl (1 : ℝ))
    (div_le_div_of_nonneg_right hsq (sq_nonneg σ))

/-- The diagonal displacement is bounded by the two separate energies. -/
private theorem gaussian_scalar_displacement_le
    (σ β u v : ℝ) (hσ : 0 < σ) :
    (β * u + v) ^ 2 / (σ ^ 2 + β ^ 2) ≤
      2 * u ^ 2 + 2 * v ^ 2 / σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hden : 0 < σ ^ 2 + β ^ 2 :=
    add_pos_of_pos_of_nonneg hσ2 (sq_nonneg β)
  have hadd :
      (β * u + v) ^ 2 ≤ 2 * (β * u) ^ 2 + 2 * v ^ 2 := by
    nlinarith [sq_nonneg (β * u - v)]
  have hu :
      (β * u) ^ 2 / (σ ^ 2 + β ^ 2) ≤ u ^ 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (sq_nonneg σ) (sq_nonneg u)]
  have hv :
      v ^ 2 / (σ ^ 2 + β ^ 2) ≤ v ^ 2 / σ ^ 2 := by
    exact div_le_div_of_nonneg_left (sq_nonneg v) hσ2
      (le_add_of_nonneg_right (sq_nonneg β))
  calc
    (β * u + v) ^ 2 / (σ ^ 2 + β ^ 2) ≤
        (2 * (β * u) ^ 2 + 2 * v ^ 2) / (σ ^ 2 + β ^ 2) :=
      div_le_div_of_nonneg_right hadd hden.le
    _ = 2 * ((β * u) ^ 2 / (σ ^ 2 + β ^ 2)) +
        2 * (v ^ 2 / (σ ^ 2 + β ^ 2)) := by
      ring
    _ ≤ 2 * u ^ 2 + 2 * (v ^ 2 / σ ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hu (by norm_num))
        (mul_le_mul_of_nonneg_left hv (by norm_num))
    _ = 2 * u ^ 2 + 2 * v ^ 2 / σ ^ 2 := by
      ring

/-- The scalar Gaussian expression loses its nonpositive trace correction. -/
private theorem gaussian_scalar_information_le
    (σ β γ u v : ℝ) (hσ : 0 < σ)
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    (Real.log (1 + β ^ 2 / σ ^ 2) +
        (σ ^ 2 + (β * u + v) ^ 2) / (σ ^ 2 + β ^ 2) - 1) / 2 ≤
      Real.log (1 + γ ^ 2 / σ ^ 2) / 2 +
        u ^ 2 + v ^ 2 / σ ^ 2 := by
  have hden : 0 < σ ^ 2 + β ^ 2 := by positivity
  have htrace : σ ^ 2 / (σ ^ 2 + β ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg β]
  have hlog := gaussian_log_le (σ := σ) hβ hβγ
  have hdisp :
      (β * u + v) ^ 2 / (σ ^ 2 + β ^ 2) ≤
        2 * u ^ 2 + 2 * (v ^ 2 / σ ^ 2) := by
    calc
      _ ≤ 2 * u ^ 2 + 2 * v ^ 2 / σ ^ 2 :=
        gaussian_scalar_displacement_le σ β u v hσ
      _ = _ := by ring
  rw [add_div]
  linarith

/-- Summing the scalar estimates handles the determinant, trace, and energy terms. -/
private theorem gaussian_diagonal_information_sum_le
    {r : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (β γ u v : ℕ → ℝ)
    (hβ : ∀ j ∈ Finset.range r, 0 ≤ β j)
    (hβγ : ∀ j ∈ Finset.range r, β j ≤ γ j) :
    (∑ j ∈ Finset.range r,
      (Real.log (1 + β j ^ 2 / σ ^ 2) +
        (σ ^ 2 + (β j * u j + v j) ^ 2) /
          (σ ^ 2 + β j ^ 2) - 1) / 2) ≤
      (∑ j ∈ Finset.range r, Real.log (1 + γ j ^ 2 / σ ^ 2)) / 2 +
        (∑ j ∈ Finset.range r, u j ^ 2) +
        (∑ j ∈ Finset.range r, v j ^ 2) / σ ^ 2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range r,
        (Real.log (1 + γ j ^ 2 / σ ^ 2) / 2 +
          u j ^ 2 + v j ^ 2 / σ ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact gaussian_scalar_information_le
        σ (β j) (γ j) (u j) (v j) hσ (hβ j hj) (hβγ j hj)
    _ = ∑ j ∈ Finset.range r,
        ((1 / 2 : ℝ) * Real.log (1 + γ j ^ 2 / σ ^ 2) +
          u j ^ 2 + (1 / σ ^ 2) * v j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- A function on `Fin r`, continued by zero. -/
private noncomputable def natExt {r : ℕ} (f : Fin r → ℝ) (j : ℕ) : ℝ := if h : j < r then f ⟨j, h⟩ else 0

private theorem natExt_fin {r : ℕ} (f : Fin r → ℝ) (i : Fin r) : natExt f (i : ℕ) = f i := by
  unfold natExt
  rw [dite_eq_left i.isLt]

section SingularBasis

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℕ}

/-- An orthonormal basis of the finite dimensional space that diagonalizes `B B*`. -/
private theorem singular_basis (B : H →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    ∃ (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (lam : Fin r → ℝ), Antitone lam ∧
      ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i := by
  have hT : ((B ∘L ContinuousLinearMap.adjoint B : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric := by
    intro x y
    change ⟪B (ContinuousLinearMap.adjoint B x), y⟫_ℝ = ⟪x, B (ContinuousLinearMap.adjoint B y)⟫_ℝ
    exact (ContinuousLinearMap.adjoint_inner_right B (ContinuousLinearMap.adjoint B x) y).symm.trans
      (ContinuousLinearMap.adjoint_inner_left B (ContinuousLinearMap.adjoint B y) x)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.eigenvalues_antitone hn, fun i => hT.apply_eigenvectorBasis hn i⟩

variable (B : H →L[ℝ] EuclideanSpace ℝ (Fin r)) (e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (lam : Fin r → ℝ)

private theorem basis_norm_sq (c : Fin r → ℝ) : ‖∑ i, c i • e i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

private theorem image_apply (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (c : Fin r → ℝ) :
    B (ContinuousLinearMap.adjoint B (∑ i, c i • e i)) = ∑ i, (c i * lam i) • e i := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hB, smul_smul]

private theorem adjoint_norm_sq (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (c : Fin r → ℝ) :
    ‖ContinuousLinearMap.adjoint B (∑ i, c i • e i)‖ ^ 2 = ∑ i, c i ^ 2 * lam i := by
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, image_apply B e lam hB, e.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq, mul_assoc]

private theorem adjoint_basis_norm_sq (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (i : Fin r) :
    ‖ContinuousLinearMap.adjoint B (e i)‖ ^ 2 = lam i := by
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hB, real_inner_smul_right, real_inner_self_eq_norm_sq,
    e.norm_eq_one, one_pow, mul_one]

private theorem lam_nonneg (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (i : Fin r) : 0 ≤ lam i := by
  rw [← adjoint_basis_norm_sq B e lam hB i]
  positivity

/-- The square roots of the eigenvalues are at most the singular numbers. -/
private theorem sqrt_lam_le_snum (hanti : Antitone lam) (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (j : Fin r) :
    √(lam j) ≤ snum B j := by
  have h0 := lam_nonneg B e lam hB
  rcases (h0 j).eq_or_lt with hj | hj
  · rw [← hj, Real.sqrt_zero]
    exact snum_nonneg B j
  obtain ⟨E, hE⟩ : ∃ E : (Fin (j.1 + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ), ∀ t k, E t k = if h : k.1 < j.1 + 1 then t ⟨k.1, h⟩ else 0 := by
    refine ⟨{ toFun := fun t k => if h : k.1 < j.1 + 1 then t ⟨k.1, h⟩ else 0, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ },
      fun t k => rfl⟩
    · funext k
      change (if h : k.1 < j.1 + 1 then (x + y) ⟨k.1, h⟩ else 0) =
        (if h : k.1 < j.1 + 1 then x ⟨k.1, h⟩ else 0) + (if h : k.1 < j.1 + 1 then y ⟨k.1, h⟩ else 0)
      split_ifs with h
      · rfl
      · exact (add_zero _).symm
    · funext k
      change (if h : k.1 < j.1 + 1 then (c • x) ⟨k.1, h⟩ else 0) = c • (if h : k.1 < j.1 + 1 then x ⟨k.1, h⟩ else 0)
      split_ifs with h
      · rfl
      · exact (smul_zero _).symm
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r), ∀ c, Y c = ∑ i, c i • e i :=
    ⟨e.toBasis.equivFun.symm.toLinearMap, fun c => by
      change e.toBasis.equivFun.symm c = _
      rw [Module.Basis.equivFun_symm_apply]
      simp⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (j.1 + 1) → ℝ) →ₗ[ℝ] H, ∀ t, Φ t = ContinuousLinearMap.adjoint B (∑ i, E t i • e i) :=
    ⟨(ContinuousLinearMap.adjoint B).toLinearMap ∘ₗ Y ∘ₗ E, fun t => by
      change ContinuousLinearMap.adjoint B (Y (E t)) = _
      rw [hY]⟩
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have h1 := adjoint_norm_sq B e lam hB (E t)
    rw [← hΦ, ht, norm_zero, zero_pow two_ne_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg (E t i)) (h0 i)).1 h1.symm
    funext i
    have hi : i.1 < r := lt_of_lt_of_le i.2 j.2
    have h3 := h2 ⟨i.1, hi⟩ (Finset.mem_univ _)
    have h4 : 0 < lam ⟨i.1, hi⟩ := hj.trans_le (hanti (Fin.mk_le_of_le_val (Nat.lt_succ_iff.1 i.2)))
    rw [hE, dite_eq_left i.2] at h3
    have h5 := (mul_eq_zero.1 h3).resolve_right h4.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 h5
  refine le_snum_of_subspace B j (LinearMap.range Φ) ?_ ?_
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    exact Nat.lt_succ_self _
  · rintro x ⟨t, rfl⟩
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, Real.sq_sqrt (h0 j), hΦ, adjoint_norm_sq B e lam hB,
      image_apply B e lam hB, basis_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.1 < j.1 + 1
    · have h1 : lam j ≤ lam i := hanti (Fin.le_def.2 (Nat.lt_succ_iff.1 hi))
      have h2 : 0 ≤ E t i ^ 2 * lam i := mul_nonneg (sq_nonneg _) (h0 i)
      nlinarith
    · rw [hE, dite_eq_right hi]
      simp

/-- The normalized coordinates of `ξ` along the images of the basis. -/
private noncomputable def rowCoord (ξ : H) (i : Fin r) : ℝ := if lam i = 0 then 0 else ⟪ContinuousLinearMap.adjoint B (e i), ξ⟫_ℝ / √(lam i)

private theorem rowCoord_mul (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (ξ : H) (i : Fin r) :
    √(lam i) * rowCoord B e lam ξ i = ⟪e i, B ξ⟫_ℝ := by
  unfold rowCoord
  rw [← ContinuousLinearMap.adjoint_inner_left]
  split_ifs with h
  · have h1 := adjoint_basis_norm_sq B e lam hB i
    rw [h, sq_eq_zero_iff, norm_eq_zero] at h1
    rw [h1, inner_zero_left, mul_zero]
  · have h1 : √(lam i) ≠ 0 := (Real.sqrt_pos.2 ((lam_nonneg B e lam hB i).lt_of_ne' h)).ne'
    field_simp

/-- Bessel's inequality for the normalized coordinates. -/
private theorem rowCoord_sq_sum (hB : ∀ i, B (ContinuousLinearMap.adjoint B (e i)) = lam i • e i) (ξ : H) :
    ∑ i, rowCoord B e lam ξ i ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have h0 := lam_nonneg B e lam hB
  obtain ⟨c, hc⟩ : ∃ c : Fin r → ℝ, c = fun i => rowCoord B e lam ξ i / √(lam i) := ⟨_, rfl⟩
  have hterm : ∀ i, c i ^ 2 * lam i = rowCoord B e lam ξ i ^ 2 := by
    intro i
    rw [hc]
    by_cases h : lam i = 0
    · simp [rowCoord, h]
    · have h1 : √(lam i) ≠ 0 := (Real.sqrt_pos.2 ((h0 i).lt_of_ne' h)).ne'
      have h2 := Real.sq_sqrt (h0 i)
      simp only [div_pow, h2]
      field_simp
  have hterm2 : ∀ i, c i * ⟪e i, B ξ⟫_ℝ = rowCoord B e lam ξ i ^ 2 := by
    intro i
    rw [← rowCoord_mul B e lam hB, hc]
    by_cases h : lam i = 0
    · simp [rowCoord, h]
    · have h1 : √(lam i) ≠ 0 := (Real.sqrt_pos.2 ((h0 i).lt_of_ne' h)).ne'
      field_simp
  have hp : ‖ContinuousLinearMap.adjoint B (∑ i, c i • e i)‖ ^ 2 = ∑ i, rowCoord B e lam ξ i ^ 2 := by
    rw [adjoint_norm_sq B e lam hB]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hq : ⟪ContinuousLinearMap.adjoint B (∑ i, c i • e i), ξ⟫_ℝ = ∑ i, rowCoord B e lam ξ i ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, hterm2]
  have h1 := real_inner_le_norm (ContinuousLinearMap.adjoint B (∑ i, c i • e i)) ξ
  rw [hq] at h1
  nlinarith [sq_nonneg (‖ContinuousLinearMap.adjoint B (∑ i, c i • e i)‖ - ‖ξ‖)]

end SingularBasis

/-- The remaining Gaussian construction, before the scalar estimates are applied.
The coordinates `u` come from the normalized nonzero rows of `B`, and `v`
from the orthogonal coordinates of the residual. -/
private theorem exists_gaussian_centers_diagonal_reference
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℕ}
    (σ : ℝ) (hσ : 0 < σ)
    (B : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (S : Finset (EuclideanSpace ℝ (Fin r))) (hS : S.Nonempty)
    (hr : r ≠ 0) :
    ∃ β : ℕ → ℝ,
      (∀ j ∈ Finset.range r, 0 ≤ β j ∧ β j ≤ snum B j) ∧
      ∃ Q : Measure (Fin r → ℝ), IsProbabilityMeasure Q ∧
        ∀ (m : Fin r → ℝ) (s : EuclideanSpace ℝ (Fin r))
          (_ : s ∈ S) (ξ : H),
          ∃ u v : ℕ → ℝ,
            (∑ j ∈ Finset.range r, u j ^ 2) ≤ ‖ξ‖ ^ 2 ∧
            (∑ j ∈ Finset.range r, v j ^ 2) ≤
              ‖WithLp.toLp 2 m - s - B ξ‖ ^ 2 ∧
            klDiv ((realNoise r σ).map (fun z => m + z)) Q ≤
              ENNReal.ofReal (Real.log S.card +
                ∑ j ∈ Finset.range r,
                  (Real.log (1 + β j ^ 2 / σ ^ 2) +
                    (σ ^ 2 + (β j * u j + v j) ^ 2) /
                      (σ ^ 2 + β j ^ 2) - 1) / 2) := by
  classical
  obtain ⟨e, lam, hanti, hB⟩ := singular_basis B
  have h0 := lam_nonneg B e lam hB
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hv : ∀ j, 0 < σ ^ 2 + lam j := fun j => add_pos_of_pos_of_nonneg hσ2 (h0 j)
  have hn : S.card ≠ 0 := (Finset.card_pos.2 hS).ne'
  refine ⟨natExt fun j => √(lam j), fun j hj => ?_, ∑ i : Fin S.card, ((S.card : ℝ≥0∞)⁻¹) •
    GaussMix.diagLaw e (GaussMix.coords e (WithLp.ofLp ((S.equivFin.symm i : S) : EuclideanSpace ℝ (Fin r)))) (fun j => σ ^ 2 + lam j),
    GaussMix.mixture_prob _ hn, fun m s hs ξ => ?_⟩
  · have hj' : j < r := Finset.mem_range.1 hj
    rw [show natExt (fun j => √(lam j)) j = √(lam ⟨j, hj'⟩) from natExt_fin _ ⟨j, hj'⟩]
    exact ⟨Real.sqrt_nonneg _, sqrt_lam_le_snum B e lam hanti hB ⟨j, hj'⟩⟩
  refine ⟨natExt (rowCoord B e lam ξ), natExt fun j => inner ℝ (e j) (WithLp.toLp 2 m - s - B ξ), ?_, ?_, ?_⟩
  · rw [Finset.sum_range]
    simp only [natExt_fin]
    exact rowCoord_sq_sum B e lam hB ξ
  · rw [Finset.sum_range]
    simp only [natExt_fin]
    have h1 := e.sum_sq_norm_inner_right (WithLp.toLp 2 m - s - B ξ)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.le
  · haveI : IsProbabilityMeasure (realNoise r σ) := by
      unfold realNoise
      infer_instance
    haveI : IsProbabilityMeasure ((realNoise r σ).map fun z => m + z) :=
      isProbabilityMeasure_map' (measurable_const_add m)
    refine (GaussMix.klDiv_mixture _ _ (S.equivFin ⟨s, hs⟩)).trans (le_of_eq ?_)
    rw [Equiv.symm_apply_apply, GaussMix.klDiv_diagLaw e hσ m _ _ hv, ← ENNReal.ofReal_add (Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => GaussMix.scalar_nonneg hσ (hv j)), Finset.sum_range]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [natExt_fin]
    have h1 : GaussMix.coords e m j - GaussMix.coords e (WithLp.ofLp s) j =
        √(lam j) * rowCoord B e lam ξ j + inner ℝ (e j) (WithLp.toLp 2 m - s - B ξ) := by
      rw [rowCoord_mul B e lam hB, GaussMix.coords_apply, GaussMix.coords_apply, WithLp.toLp_ofLp, inner_sub_right, inner_sub_right]
      ring
    rw [h1, Real.sq_sqrt (h0 j)]
    congr 4
    field_simp

/-- A single reference probability measure controls every shifted noise law.
The estimate separates the displacement along `B` from its residual. -/
private theorem exists_gaussian_centers_reference
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℕ}
    (σ : ℝ) (hσ : 0 < σ)
    (B : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (S : Finset (EuclideanSpace ℝ (Fin r))) (hS : S.Nonempty) :
    ∃ Q : Measure (Fin r → ℝ), IsProbabilityMeasure Q ∧
      ∀ (m : Fin r → ℝ) (s : EuclideanSpace ℝ (Fin r))
        (_ : s ∈ S) (ξ : H),
        klDiv ((realNoise r σ).map (fun z => m + z)) Q ≤
          ENNReal.ofReal (Real.log S.card +
            (∑ j ∈ Finset.range r, Real.log (1 + snum B j ^ 2 / σ ^ 2)) / 2 +
            ‖ξ‖ ^ 2 +
            ‖WithLp.toLp 2 m - s - B ξ‖ ^ 2 / σ ^ 2) := by
  classical
  by_cases hr : r = 0
  · subst r
    letI : IsProbabilityMeasure (realNoise 0 σ) := by
      unfold realNoise
      infer_instance
    refine ⟨realNoise 0 σ, by infer_instance, ?_⟩
    intro m s hs ξ
    have hmap : (fun z : Fin 0 → ℝ => m + z) = id := by
      funext z i
      exact Fin.elim0 i
    rw [hmap, Measure.map_id]
    have hself : klDiv (realNoise 0 σ) (realNoise 0 σ) = 0 := by
      simp
    rw [hself]
    exact bot_le
  · obtain ⟨β, hβ, Q, hQ, hbound⟩ :=
      exists_gaussian_centers_diagonal_reference σ hσ B S hS hr
    refine ⟨Q, hQ, ?_⟩
    intro m s hs ξ
    obtain ⟨u, v, hu, hv, hkl⟩ := hbound m s hs ξ
    refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiag :=
      gaussian_diagonal_information_sum_le (r := r) σ hσ β (snum B) u v
        (fun j hj => (hβ j hj).1)
        (fun j hj => (hβ j hj).2)
    have hv' :
        (∑ j ∈ Finset.range r, v j ^ 2) / σ ^ 2 ≤
          ‖WithLp.toLp 2 m - s - B ξ‖ ^ 2 / σ ^ 2 :=
      div_le_div_of_nonneg_right hv (sq_nonneg σ)
    linarith

/-- The two energy hypotheses contribute at most `2 * E`. -/
private theorem gaussian_centers_energy_le
    {u v E σ : ℝ} (hσ : 0 < σ)
    (hu : u ≤ E) (hv : v ≤ σ ^ 2 * E) :
    u + v / σ ^ 2 ≤ 2 * E := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hv' : v / σ ^ 2 ≤ E := by
    apply (div_le_iff₀ hσ2).2
    simpa only [mul_comm] using hv
  linarith

theorem mutualInfo_le_of_centers {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℕ} (π : Measure X) [IsProbabilityMeasure π] (a : X → Fin r → ℝ) (ha : Measurable a)
    (σ : ℝ) (hσ : 0 < σ) (B : H →L[ℝ] EuclideanSpace ℝ (Fin r)) (S : Finset (EuclideanSpace ℝ (Fin r))) (hS : S.Nonempty)
    (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ᵐ x ∂π, ∃ s ∈ S, ∃ ξ : H, ‖ξ‖ ^ 2 ≤ E ∧ ‖WithLp.toLp 2 (a x) - s - B ξ‖ ^ 2 ≤ σ ^ 2 * E) :
    mutualInfo (realChannelLaw π a σ) ≤ ENNReal.ofReal (Real.log S.card +
      (∑ j ∈ Finset.range r, Real.log (1 + snum B j ^ 2 / σ ^ 2)) / 2 + 2 * E) := by
  classical
  obtain ⟨Q, hQ, hQbound⟩ :=
    exists_gaussian_centers_reference σ hσ B S hS
  letI : IsProbabilityMeasure Q := hQ
  calc
    mutualInfo (realChannelLaw π a σ) ≤
        ∫⁻ x, klDiv ((realNoise r σ).map (fun z => a x + z)) Q ∂π :=
      realChannel_information_radius π a ha σ hσ Q
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal (Real.log S.card +
        (∑ j ∈ Finset.range r, Real.log (1 + snum B j ^ 2 / σ ^ 2)) / 2 +
        2 * E) ∂π := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      rcases hx with ⟨s, hs, ξ, hξ, hη⟩
      refine (hQbound (a x) s hs ξ).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have henergy := gaussian_centers_energy_le hσ hξ hη
      linarith
    _ = ENNReal.ofReal (Real.log S.card +
        (∑ j ∈ Finset.range r, Real.log (1 + snum B j ^ 2 / σ ^ 2)) / 2 +
        2 * E) := by
      simp

end MaxwellCapacity
