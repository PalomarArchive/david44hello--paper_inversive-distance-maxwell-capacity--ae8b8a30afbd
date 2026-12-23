/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactCompare
public import MaxwellCapacity.Contact.GapLimit
public import MaxwellCapacity.Contact.NearContactPairs
public import MaxwellCapacity.SingularNumbers.UltraCount

/-! The two iterated limits of the counting function near contact, for every family of counting functions with the values of
two balls. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

private theorem quad_round (r : ℝ) (y : Plane) :
    quad (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y = 2 * r * ‖y‖ ^ 2 := by
  rw [quad, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num
  ring

/-- The value for two balls with the gap `κ g`, times `g`. -/
private theorem tendsto_ball_value (p : ℕ) (ρ κ : ℝ) (hρ : 0 < ρ) (hκ : 0 < κ) :
    Tendsto (fun g : ℝ => ENNReal.ofReal (g * (p / inversiveDist ρ ρ (2 * ρ + κ * g) ^ 2))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (p * ρ / (4 * κ)))) := by
  have h1 : Tendsto (fun g : ℝ => κ * g) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun g : ℝ => κ * g := by fun_prop
      have h3 := h2.tendsto 0
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with g hg
      exact mul_pos hκ hg
  have h2 := ((tendsto_gap_div_sq ρ ρ hρ hρ).comp h1).const_mul ((p : ℝ) / κ)
  have h3 : (p : ℝ) / κ * (ρ * ρ / (2 * (ρ + ρ))) = p * ρ / (4 * κ) := by
    field_simp
    ring
  rw [h3] at h2
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h2).congr fun g => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [two_mul]
  field_simp

section
variable {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞}

private theorem upper_step (hc : IsCountFamily C₀ c) (A B : Set Space3) (g : ℝ) (hg : 0 < g) (w ε : ℝ)
    (h : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop →
      ENNReal.ofReal g * ultraCount c 𝒰 A B ≤ ENNReal.ofReal (g * w) + ENNReal.ofReal ε) :
    ENNReal.ofReal g * limsup (fun t : ℝ => c A B t / ENNReal.ofReal (t ^ 2)) atTop ≤ ENNReal.ofReal (g * w) + ENNReal.ofReal ε := by
  have hg0 : ENNReal.ofReal g ≠ 0 := (ENNReal.ofReal_pos.2 hg).ne'
  have h1 : limsup (fun t : ℝ => c A B t / ENNReal.ofReal (t ^ 2)) atTop ≤
      (ENNReal.ofReal (g * w) + ENNReal.ofReal ε) / ENNReal.ofReal g := by
    refine limsup_le_of_ultraCount hc A B _ fun 𝒰 h𝒰 => ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h 𝒰 h𝒰
  refine (mul_le_mul_right h1 _).trans_eq ?_
  exact ENNReal.mul_div_cancel hg0 ENNReal.ofReal_ne_top

private theorem lower_step (hc : IsCountFamily C₀ c) (A B : Set Space3) (g : ℝ) (hg : 0 < g) (X : ℝ≥0∞) (ε : ℝ)
    (h : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop → X ≤ ENNReal.ofReal g * ultraCount c 𝒰 A B + ENNReal.ofReal ε) :
    X ≤ ENNReal.ofReal g * liminf (fun t : ℝ => c A B t / ENNReal.ofReal (t ^ 2)) atTop + ENNReal.ofReal ε := by
  have hg0 : ENNReal.ofReal g ≠ 0 := (ENNReal.ofReal_pos.2 hg).ne'
  have h1 : (X - ENNReal.ofReal ε) / ENNReal.ofReal g ≤ liminf (fun t : ℝ => c A B t / ENNReal.ofReal (t ^ 2)) atTop := by
    refine le_liminf_of_ultraCount hc A B _ fun 𝒰 h𝒰 => ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [tsub_le_iff_right, mul_comm]
    exact h 𝒰 h𝒰
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal g)
  rw [ENNReal.mul_div_cancel hg0 ENNReal.ofReal_ne_top, tsub_le_iff_right] at h2
  exact h2

end

theorem contact_limits {C₀ : ℝ≥0} {c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞} (hc : IsCountFamily C₀ c) (p : ℕ)
    (hball : ∀ ρ g : ℝ, 0 < ρ → 0 < g → Tendsto (fun t : ℝ =>
      c (Metric.closedBall ((-ρ) • EuclideanSpace.single 2 1) ρ) (raised (Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ) g) t /
        ENNReal.ofReal (t ^ 2)) atTop (𝓝 (ENNReal.ofReal (p / inversiveDist ρ ρ (2 * ρ + g) ^ 2))))
    {A B : Set Space3} {f q : Plane → ℝ} (h : IsContactPair A B f q) (hH : (contactHessian f q).PosDef) :
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √(contactHessian f q).det)))) ∧
    Tendsto (fun g => ENNReal.ofReal g * liminf (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √(contactHessian f q).det)))) := by
  obtain ⟨S, hS⟩ : ∃ S, S = √(contactHessian f q).det := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact Real.sqrt_pos.2 hH.det_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 / S := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    positivity
  have hρS : 2 * ρ⁻¹ = S := by
    rw [hρ]
    field_simp
  obtain ⟨F, Q, hFQ, hpair⟩ := h.nearContact hH
  obtain ⟨L, L', hL1, hL1', hL2, hL2'⟩ := exists_round_map (contactHessian f q) hH
  rw [← hS] at hL2 hL2' ⊢
  have hballs := nearContact_balls ρ hρ0
  have hy : (p : ℝ) / (2 * S) = p * ρ / 4 := by
    rw [hρ]
    field_simp
    ring
  rw [hy]
  have hvalue : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop → ∀ g : ℝ, 0 < g →
      ultraCount c 𝒰 (Metric.closedBall ((-ρ) • EuclideanSpace.single 2 1) ρ)
        (raised (Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ) g) = ENNReal.ofReal (p / inversiveDist ρ ρ (2 * ρ + g) ^ 2) :=
    fun 𝒰 h𝒰 g hg => ultraCount_eq_of_tendsto c _ _ _ ENNReal.ofReal_ne_top (hball ρ g hρ0 hg) 𝒰 h𝒰
  -- the upper bound
  have hupper : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal g * limsup (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop ≤
        ENNReal.ofReal (g * (p / inversiveDist ρ ρ (2 * ρ + θ * g) ^ 2)) + ENNReal.ofReal (1 - θ) := by
    intro θ hθ hθ1
    obtain ⟨g₀, hg₀, hcomp⟩ := contact_compare hpair hballs θ hθ hθ1 L hL1
      (fun x => by rw [quad_round, hρS, hFQ, ← hL2 x, mul_comm]) C₀ (1 - θ) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
    refine upper_step hc A (raised B g) g hg.1 _ _ fun 𝒰 h𝒰 => ?_
    have h1 := hcomp g hg.1 hg.2 _ (isCounting_ultraCount hc 𝒰 h𝒰)
    rwa [hvalue 𝒰 h𝒰 (θ * g) (mul_pos hθ hg.1), ← ENNReal.ofReal_mul hg.1.le] at h1
  -- the lower bound
  have hlower : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (θ⁻¹ * g * (p / inversiveDist ρ ρ (2 * ρ + θ⁻¹ * g) ^ 2)) ≤ ENNReal.ofReal θ⁻¹ *
        (ENNReal.ofReal g * liminf (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop) + ENNReal.ofReal (1 - θ) := by
    intro θ hθ hθ1
    obtain ⟨g₀, hg₀, hcomp⟩ := contact_compare hballs hpair θ hθ hθ1 L' hL1'
      (fun x => by rw [quad_round, hρS, hFQ, hL2' x, mul_comm]) C₀ (1 - θ) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT (mul_pos hθ hg₀)] with g hg
    have hg1 : 0 < θ⁻¹ * g := mul_pos (inv_pos.2 hθ) hg.1
    have hg2 : θ⁻¹ * g < g₀ := by
      rw [inv_mul_lt_iff₀ hθ]
      exact hg.2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hθ).le]
    refine lower_step hc A (raised B g) (θ⁻¹ * g) hg1 _ _ fun 𝒰 h𝒰 => ?_
    have h1 := hcomp (θ⁻¹ * g) hg1 hg2 _ (isCounting_ultraCount hc 𝒰 h𝒰)
    rwa [hvalue 𝒰 h𝒰 (θ⁻¹ * g) hg1, ← ENNReal.ofReal_mul hg1.le, mul_inv_cancel_left₀ hθ.ne'] at h1
  -- eventually below every larger number
  have habove : ∀ b, ENNReal.ofReal (p * ρ / 4) < b → ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal g * limsup (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop < b := by
    intro b hb
    have h1 : Tendsto (fun θ : ℝ => ENNReal.ofReal (p * ρ / (4 * θ)) + ENNReal.ofReal (1 - θ)) (𝓝[<] 1) (𝓝 (ENNReal.ofReal (p * ρ / 4))) := by
      have h2 : ContinuousAt (fun θ : ℝ => (p : ℝ) * ρ / (4 * θ)) 1 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have h3 : ContinuousAt (fun θ : ℝ => 1 - θ) 1 := by fun_prop
      have h4 := ((ENNReal.continuous_ofReal.tendsto _).comp h2.tendsto).add ((ENNReal.continuous_ofReal.tendsto _).comp h3.tendsto)
      simp only [mul_one, sub_self, ENNReal.ofReal_zero, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨θ, hθb, hθ⟩ := ((h1.eventually (gt_mem_nhds hb)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    have h5 := (tendsto_ball_value p ρ θ hρ0 hθ.1).add_const (ENNReal.ofReal (1 - θ))
    filter_upwards [hupper θ hθ.1 hθ.2, h5.eventually (gt_mem_nhds hθb)] with g h6 h7
    exact lt_of_le_of_lt h6 h7
  have hbelow : ∀ b, b < ENNReal.ofReal (p * ρ / 4) → ∀ᶠ g in 𝓝[>] (0 : ℝ),
      b < ENNReal.ofReal g * liminf (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop := by
    intro b hb
    have hbtop : b ≠ ⊤ := (hb.trans_le le_top).ne
    have h1 : Tendsto (fun θ : ℝ => ENNReal.ofReal θ⁻¹ * b + ENNReal.ofReal (1 - θ)) (𝓝[<] 1) (𝓝 b) := by
      have h2 : ContinuousAt (fun θ : ℝ => θ⁻¹) 1 := continuousAt_inv₀ one_ne_zero
      have h3 : ContinuousAt (fun θ : ℝ => 1 - θ) 1 := by fun_prop
      have h4 := (ENNReal.Tendsto.mul_const (b := b) ((ENNReal.continuous_ofReal.tendsto _).comp h2.tendsto) (Or.inr hbtop)).add
        ((ENNReal.continuous_ofReal.tendsto _).comp h3.tendsto)
      simp only [inv_one, sub_self, ENNReal.ofReal_zero, add_zero, ENNReal.ofReal_one, one_mul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨θ, hθb, hθ⟩ := ((h1.eventually (gt_mem_nhds hb)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    have h5 : Tendsto (fun g : ℝ => ENNReal.ofReal (θ⁻¹ * g * (p / inversiveDist ρ ρ (2 * ρ + θ⁻¹ * g) ^ 2))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (p * ρ / 4))) := by
      have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal θ⁻¹) (tendsto_ball_value p ρ θ⁻¹ hρ0 (inv_pos.2 hθ.1))
        (Or.inr ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_mul (inv_pos.2 hθ.1).le] at h6
      have h7 : θ⁻¹ * ((p : ℝ) * ρ / (4 * θ⁻¹)) = p * ρ / 4 := by
        have := hθ.1.ne'
        field_simp
      rw [h7] at h6
      refine h6.congr fun g => ?_
      rw [← ENNReal.ofReal_mul (inv_pos.2 hθ.1).le, mul_assoc]
    filter_upwards [hlower θ hθ.1 hθ.2, h5.eventually (lt_mem_nhds hθb)] with g h6 h7
    by_contra hcon
    refine absurd (h7.trans_le h6) (not_lt.2 ?_)
    gcongr
    exact not_lt.1 hcon
  have hle : ∀ g : ℝ, ENNReal.ofReal g * liminf (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop ≤
      ENNReal.ofReal g * limsup (fun t : ℝ => c A (raised B g) t / ENNReal.ofReal (t ^ 2)) atTop := fun g =>
    mul_le_mul_right liminf_le_limsup _
  refine ⟨tendsto_order.2 ⟨fun b hb => ?_, habove⟩, tendsto_order.2 ⟨hbelow, fun b hb => ?_⟩⟩
  · filter_upwards [hbelow b hb] with g hg
    exact hg.trans_le (hle g)
  · filter_upwards [habove b hb] with g hg
    exact (hle g).trans_lt hg

end MaxwellCapacity
