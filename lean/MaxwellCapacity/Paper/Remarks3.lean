/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.FlatFaces
public import MaxwellCapacity.Contact.GapLimit
public import MaxwellCapacity.Paper.Theorem3

/-! The remark after Theorem 3: two balls, the best orientation, flat faces. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- From the exact count for every gap to the coefficient at contact. -/
private theorem tendsto_two_balls (p : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℝ → ℝ → ℝ≥0∞)
    (h : ∀ g > 0, Tendsto (fun t : ℝ => N g t / ENNReal.ofReal (t ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ) / inversiveDist a b (a + b + g) ^ 2)))) :
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ => N g t / ENNReal.ofReal (t ^ 2)) atTop) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (p * (a * b / (2 * (a + b)))))) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_gap_div_sq a b ha hb).const_mul (p : ℝ))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : 0 < g := hg
  rw [(h g hg).limsup_eq, ← ENNReal.ofReal_mul hg0.le]
  simp only [Function.comp_apply]
  congr 1
  ring

/-- **Remark after Theorem 3, two balls** of radii `a, b > 0` at a gap `g > 0` that closes, for `k > 0`: `g` times the upper
limit of `N(t)/t²` tends to `a b / (a + b)`, that is `p a b / (2 (a + b))` with `p = 2`. For the scalar kernel `p = 1`. -/
theorem remark_two_balls (k : ℝ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : ℝ → Space3)
    (hd : ∀ g > 0, dist (ca g) (cb g) = a + b + g) :
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ =>
      countAbove (snum (maxwellOp k (ballVol (ca g) a) (ballVol (cb g) b))) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * (a * b) / (2 * (a + b))))) ∧
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ =>
      countAbove (snum (scalarOp (green k) (ballVol (ca g) a) (ballVol (cb g) b))) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a * b / (2 * (a + b))))) := by
  have hsep : ∀ g > 0, a + b < dist (ca g) (cb g) := fun g hg => by
    rw [hd g hg]
    linarith
  constructor
  · have h1 := tendsto_two_balls 2 a b ha hb (fun g t => countAbove (snum (maxwellOp k (ballVol (ca g) a) (ballVol (cb g) b))) t)
      fun g hg => by
        have h2 := (hasSlope_ball_maxwell k a b hk ha hb (ca g) (cb g) (hsep g hg)).2.2.1
        rwa [hd g hg] at h2
    have h3 : ((2 : ℕ) : ℝ) * (a * b / (2 * (a + b))) = 2 * (a * b) / (2 * (a + b)) := by
      push_cast
      ring
    rwa [h3] at h1
  · have h1 := tendsto_two_balls 1 a b ha hb (fun g t => countAbove (snum (scalarOp (green k) (ballVol (ca g) a) (ballVol (cb g) b))) t)
      fun g hg => by
        have h2 := (hasSlope_green k a b hk ha hb (ca g) (cb g) (hsep g hg)).2.2.1
        rwa [hd g hg] at h2
    rwa [Nat.cast_one, one_mul] at h1

/-- **Remark after Theorem 3, orientation.** Let `a₁ > a₂ ≥ 0`, `b₁ > b₂ ≥ 0` and `a₂ + b₂ > 0`. The coefficient
`(det H)^(-1/2)` is largest exactly when the axes of larger curvature are aligned, that is for `sin θ = 0`. -/
theorem remark_orientation (a₁ a₂ b₁ b₂ : ℝ) (ha : a₂ < a₁) (hb : b₂ < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (h : 0 < a₂ + b₂) (θ : ℝ) :
    0 < (rotatedSum a₁ a₂ b₁ b₂ θ).det ∧
      1 / √(rotatedSum a₁ a₂ b₁ b₂ θ).det ≤ 1 / √(rotatedSum a₁ a₂ b₁ b₂ 0).det ∧
      (1 / √(rotatedSum a₁ a₂ b₁ b₂ θ).det = 1 / √(rotatedSum a₁ a₂ b₁ b₂ 0).det ↔ Real.sin θ = 0) := by
  have hdet : ∀ φ : ℝ, (rotatedSum a₁ a₂ b₁ b₂ φ).det = (a₁ + b₁) * (a₂ + b₂) + (a₁ - a₂) * (b₁ - b₂) * Real.sin φ ^ 2 := by
    intro φ
    have h1 := Real.cos_sq' φ
    rw [rotatedSum, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val']
    norm_num
    linear_combination (a₁ * b₂ + a₂ * b₁ + b₁ * b₂ * (Real.cos φ ^ 2 + Real.sin φ ^ 2 + 1)) * h1
  have hbase : 0 < (a₁ + b₁) * (a₂ + b₂) := mul_pos (by linarith) h
  have hgap : 0 < (a₁ - a₂) * (b₁ - b₂) := mul_pos (by linarith) (by linarith)
  have hs : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hle : (a₁ + b₁) * (a₂ + b₂) ≤ (a₁ + b₁) * (a₂ + b₂) + (a₁ - a₂) * (b₁ - b₂) * Real.sin θ ^ 2 := by
    have := mul_nonneg hgap.le hs
    linarith
  rw [hdet θ, hdet 0, Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  refine ⟨hbase.trans_le hle, one_div_le_one_div_of_le (Real.sqrt_pos.2 hbase) (Real.sqrt_le_sqrt hle), ?_⟩
  constructor
  · intro heq
    have h1 : √((a₁ + b₁) * (a₂ + b₂) + (a₁ - a₂) * (b₁ - b₂) * Real.sin θ ^ 2) = √((a₁ + b₁) * (a₂ + b₂)) := by
      have h2 := congrArg (fun r : ℝ => 1 / r) heq
      simpa only [one_div_one_div] using h2
    have h2 := (Real.sqrt_inj (hbase.trans_le hle).le hbase.le).1 h1
    have h3 : (a₁ - a₂) * (b₁ - b₂) * Real.sin θ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hgap.ne'
    · exact pow_eq_zero_iff two_ne_zero |>.1 h4
  · intro h0
    rw [h0]
    simp

private theorem flatBody_eq (l u v : ℝ) : flatBody l u v = slab (square 0 l) u v := by
  ext x
  simp [flatBody, slab, square, horiz, and_assoc]

/-- **Remark after Theorem 3, flat parallel faces.** For `k > 0` and two flat bodies of thickness `D > 0` with
square faces of area `l²`, `l > 0`, the upper limit of `N(t)/t²` is at most `10⁶ l² / g²` for all sufficiently small
gaps `g > 0`. -/
theorem remark_flat_faces (k : ℝ) (hk : 0 < k) (l D : ℝ) (hl : 0 < l) (hD : 0 < D) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), limsup (fun t : ℝ => countAbove (snum (maxwellOp k (volume.restrict (flatBody l (-D) 0))
      (volume.restrict (flatBody l g (g + D))))) t / ENNReal.ofReal (t ^ 2)) atTop ≤ ENNReal.ofReal (1000000 * l ^ 2 / g ^ 2) := by
  have h1 : Tendsto (fun g : ℝ => 1440 * (2 * g ^ 2 + D * g)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun g : ℝ => 1440 * (2 * g ^ 2 + D * g) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h3
  filter_upwards [h1.eventually_le_const (show 0 < 444160 * l ^ 2 by positivity), self_mem_nhdsWithin] with g hsmall hg
  rw [flatBody_eq, flatBody_eq]
  exact limsup_le_of_ultraCount (isCountFamily_maxwell k) _ _ _ fun 𝒰 h𝒰 =>
    (isCounting_ultraCount (isCountFamily_maxwell k) 𝒰 h𝒰).flat_le l D hl hD g hg hsmall

/-- **Remark after Theorem 3, flat parallel faces, the other side.** For the same two bodies, with `k, l, D > 0`,
`g · N(t)/t²` tends to infinity as the gap closes, where the lower limit in `t` comes first. At gap zero these faces
meet in a square and not in one point, so the case of a singular sum of the second derivatives with contact in one
point is not treated. -/
theorem remark_flat_faces_unbounded (k : ℝ) (hk : 0 < k) (l D : ℝ) (hl : 0 < l) (hD : 0 < D) :
    Tendsto (fun g => ENNReal.ofReal g * liminf (fun t : ℝ => countAbove (snum (maxwellOp k (volume.restrict (flatBody l (-D) 0))
      (volume.restrict (flatBody l g (g + D))))) t / ENNReal.ofReal (t ^ 2)) atTop) (𝓝[>] 0) (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt (max (8 * ((x : ℝ) + 1) / l) (l / (2 * D)))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (le_max_of_le_right (by positivity)) hm
  have hm1 : 8 * ((x : ℝ) + 1) < m * l := (div_lt_iff₀ hl).1 ((le_max_left _ _).trans_lt hm)
  have hm2 : l < m * (2 * D) := (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt hm)
  obtain ⟨r, hr⟩ : ∃ r, r = l / (4 * m) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hmr : 4 * m * r = l := by
    rw [hr]
    field_simp
  have hrD : 2 * r ≤ D := by
    have h1 : m * (2 * r) ≤ m * D := by linarith
    exact le_of_mul_le_mul_left h1 hm0
  have hlim : Tendsto (fun g : ℝ => (m : ℝ) ^ 2 * 2 * (g / inversiveDist r r (r + r + g) ^ 2) - (m : ℝ) ^ 2 * 233280 * g) (𝓝[>] 0)
      (𝓝 (m * l / 8)) := by
    have h2 : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h3 := ((tendsto_gap_div_sq r r hr0 hr0).const_mul ((m : ℝ) ^ 2 * 2)).sub (h2.const_mul ((m : ℝ) ^ 2 * 233280))
    have h4 : (m : ℝ) ^ 2 * 2 * (r * r / (2 * (r + r))) - (m : ℝ) ^ 2 * 233280 * 0 = m * l / 8 := by
      rw [← hmr]
      field_simp
      ring
    rwa [h4] at h3
  filter_upwards [hlim.eventually_const_lt (show (x : ℝ) < m * l / 8 by linarith), self_mem_nhdsWithin] with g hxg hg
  have hg0 : 0 < g := hg
  have hle : ENNReal.ofReal ((m : ℝ) ^ 2 * (((2 : ℕ) : ℝ) / inversiveDist r r (r + r + g) ^ 2)) - ENNReal.ofReal ((m : ℝ) ^ 2 * 233280) ≤
      liminf (fun t : ℝ => countAbove (snum (maxwellOp k (volume.restrict (flatBody l (-D) 0))
        (volume.restrict (flatBody l g (g + D))))) t / ENNReal.ofReal (t ^ 2)) atTop := by
    rw [flatBody_eq, flatBody_eq]
    refine le_liminf_of_ultraCount (isCountFamily_maxwell k) _ _ _ fun 𝒰 h𝒰 => tsub_le_iff_right.2 ?_
    refine (isCounting_ultraCount (isCountFamily_maxwell k) 𝒰 h𝒰).le_flat l D g r hg0 hr0 m hmr hrD _ fun ca cb hd => ?_
    refine ultraCount_eq_of_tendsto _ _ _ _ ENNReal.ofReal_ne_top ?_ 𝒰 h𝒰
    have h5 := (hasSlope_ball_maxwell k r r hk hr0 hr0 ca cb (by rw [hd]; linarith)).2.2.1
    rw [hd] at h5
    exact h5
  calc (x : ℝ≥0∞) = ENNReal.ofReal x := ENNReal.ofReal_coe_nnreal.symm
    _ < ENNReal.ofReal ((m : ℝ) ^ 2 * 2 * (g / inversiveDist r r (r + r + g) ^ 2) - (m : ℝ) ^ 2 * 233280 * g) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg x.2).2 hxg
    _ = ENNReal.ofReal g * ENNReal.ofReal ((m : ℝ) ^ 2 * (((2 : ℕ) : ℝ) / inversiveDist r r (r + r + g) ^ 2) - (m : ℝ) ^ 2 * 233280) := by
        rw [← ENNReal.ofReal_mul hg0.le]
        congr 1
        push_cast
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_sub _ (by positivity)]
        exact mul_le_mul_right hle _

end MaxwellCapacity
