/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactLimits
public import MaxwellCapacity.Contact.KernelFamilies
public import MaxwellCapacity.Paper.Theorem2

/-! Theorem 3 in the form of the statement. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MaxwellCapacity

/-- If the counting function has a positive lower density, then no singular number vanishes. -/
theorem snum_pos_of_liminf {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (K : E →L[ℂ] F)
    (h : liminf (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop ≠ 0) (n : ℕ) : 0 < snum K n := by
  by_contra hn
  have h0 : snum K n = 0 := le_antisymm (not_lt.mp hn) (snum_nonneg K n)
  apply h
  have hbound : ∀ t : ℝ, countAbove (snum K) t ≤ n := by
    intro t
    have hsub : {j : ℕ | Real.exp (-t) < snum K j} ⊆ (Finset.range n : Set ℕ) := by
      intro j hj
      by_contra hjn
      have h1 : n ≤ j := by simpa using hjn
      have h2 := snum_antitone K h1
      have h3 : Real.exp (-t) < snum K j := hj
      linarith [Real.exp_pos (-t)]
    have := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this
    unfold countAbove
    exact_mod_cast this
  have htop : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ 2)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop (by norm_num))
  have h1 : Tendsto (fun t : ℝ => (n : ℝ≥0∞) / ENNReal.ofReal (t ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := (n : ℝ≥0∞)) htop (Or.inr (by simp))
    simpa using this
  have h2 : Tendsto (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun t =>
      ENNReal.div_le_div_right (hbound t) _
  exact h2.liminf_eq

/-- The capacity follows the counting function near contact. -/
theorem hasContactLimits_of_count {E : Type*} {F : ℝ → Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [∀ g, NormedAddCommGroup (F g)] [∀ g, InnerProductSpace ℂ (F g)] [∀ g, CompleteSpace (F g)] (K : ∀ g, E →L[ℂ] F g)
    (p : ℕ) (hp : 0 < p) (Δ : ℝ) (hΔ : 0 < Δ)
    (h1 : Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √Δ)))))
    (h2 : Tendsto (fun g => ENNReal.ofReal g * liminf (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √Δ))))) : HasContactLimits K p Δ := by
  have hval : ENNReal.ofReal (p / (2 * √Δ)) / 12 = ENNReal.ofReal (p / (24 * √Δ)) := by
    rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; field_simp; norm_num
  have h1' := ENNReal.Tendsto.div_const h1 (b := 12) (Or.inr (by norm_num))
  have h2' := ENNReal.Tendsto.div_const h2 (b := 12) (Or.inr (by norm_num))
  rw [hval] at h1' h2'
  have hpos : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ n, 0 < snum (K g) n := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal (p / (2 * √Δ)) := by
      rw [ENNReal.ofReal_pos]
      have : (0 : ℝ) < p := by exact_mod_cast hp
      positivity
    filter_upwards [h2.eventually (lt_mem_nhds h0)] with g hg
    refine snum_pos_of_liminf (K g) fun h => ?_
    rw [h, mul_zero] at hg
    exact lt_irrefl _ hg
  have hup : ∀ g, ENNReal.ofReal g * limsup (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal g * limsup (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop / 12 := by
    intro g
    rw [mul_div_assoc]
    exact mul_le_mul_right (limsup_capacity_le (K g)) _
  have hlow : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal g * liminf (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop / 12 ≤
        ENNReal.ofReal g * liminf (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by
    filter_upwards [hpos] with g hg
    rw [mul_div_assoc]
    exact mul_le_mul_right (le_liminf_capacity (K g) hg) _
  have hmid : ∀ g, ENNReal.ofReal g * liminf (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal g * limsup (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop :=
    fun g => mul_le_mul_right liminf_le_limsup _
  refine ⟨h1, h2, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2' h1' (hlow.mono fun g hg => hg.trans (hmid g))
      (Eventually.of_forall hup)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2' h1' hlow (Eventually.of_forall fun g => (hmid g).trans (hup g))

/-- A ball that touches the plane from above, moved up by `g`. -/
theorem raised_closedBall (ρ g : ℝ) : raised (Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ) g =
    Metric.closedBall ((ρ + g) • EuclideanSpace.single 2 1) ρ := by
  ext x
  simp only [raised, Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 2
    rw [add_smul]; abel
  · intro hx
    refine ⟨x - g • EuclideanSpace.single 2 1, ?_, by abel⟩
    convert hx using 2
    rw [add_smul]; abel

/-- The distance of the centers of two equal balls at gap `g`. -/
theorem dist_ball_centers (ρ g : ℝ) (hρ : 0 < ρ) (hg : 0 < g) :
    dist ((-ρ) • EuclideanSpace.single 2 1 : Space3) ((ρ + g) • EuclideanSpace.single 2 1) = 2 * ρ + g := by
  have h1 : ‖(EuclideanSpace.single 2 1 : Space3)‖ = 1 := by simp
  rw [dist_eq_norm, ← sub_smul, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

/-- With a gap `g > 0` the two bodies are at positive distance. -/
theorem IsContactPair.apart {A B : Set Space3} {f q : EuclideanSpace ℝ (Fin 2) → ℝ} (hAB : IsContactPair A B f q)
    (hH : (contactHessian f q).PosDef) (g : ℝ) (hg : 0 < g) : Apart A (raised B g) := by
  obtain ⟨F, Q, -, h⟩ := hAB.nearContact hH
  exact h.apart g hg

/-- For bounded sets at positive distance the kernel operators exist. -/
theorem Apart.hasKernels (k : ℝ) (P Q : Set Space3) (h : Apart P Q) :
    HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict P) (volume.restrict Q)) ∧
      HasScalarKernel (green k) (scalarOp (green k) (volume.restrict P) (volume.restrict Q)) := by
  constructor
  · intro f
    exact (isKernelFamily_maxwell k).apply P Q h f
  · intro f
    refine ((isKernelFamily_scalar k).apply P Q h f).trans (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [scalarKernel]

/-- For `k > 0` and bounded measurable sets at positive distance `maxwellOp` is the integral operator with the kernel
`dyadic k`, so the fallback in its definition is never used below. The same holds for the scalar kernel. -/
theorem hasKernels_of_apart (k : ℝ) (hk : 0 < k) (A B : Set Space3) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA' : Bornology.IsBounded A) (hB' : Bornology.IsBounded B) (hAB : ∃ ρ > 0, ∀ x ∈ A, ∀ y ∈ B, ρ ≤ dist x y) :
    HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict A) (volume.restrict B)) ∧
      HasScalarKernel (green k) (scalarOp (green k) (volume.restrict A) (volume.restrict B)) :=
  Apart.hasKernels k A B ⟨hA, hB, hA', hB', hAB⟩

/-- **Theorem 3.** Near contact only the determinant of the sum `H` of the second derivatives counts. Let `k > 0`, let `A`
and `B` be two bodies as in `IsContactPair`, and let `H` be positive definite. If `B` is moved away by a gap `g > 0` that
closes, then `g` times the upper and the lower limit of `N(t)/t²` tend to `p / (2 √(det H))`, and `g` times those of
`C(P)/(ln P)³` tend to `p / (24 √(det H))`, with `p = 2` for Maxwell and `p = 1` for the scalar Green function. -/
theorem theorem3 (k : ℝ) (hk : 0 < k) (A B : Set Space3) (f q : EuclideanSpace ℝ (Fin 2) → ℝ) (hAB : IsContactPair A B f q)
    (hH : (contactHessian f q).PosDef) :
    (∀ g > 0, HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict A) (volume.restrict (raised B g))) ∧
      HasScalarKernel (green k) (scalarOp (green k) (volume.restrict A) (volume.restrict (raised B g)))) ∧
    HasContactLimits (fun g => maxwellOp k (volume.restrict A) (volume.restrict (raised B g))) 2 (contactHessian f q).det ∧
    HasContactLimits (fun g => scalarOp (green k) (volume.restrict A) (volume.restrict (raised B g))) 1
      (contactHessian f q).det := by
  have hΔ := hH.det_pos
  refine ⟨fun g hg => Apart.hasKernels k A _ (hAB.apart hH g hg), ?_, ?_⟩
  · have h := contact_limits (isCountFamily_maxwell k) 2 (fun ρ g hρ hg => ?_) hAB hH
    · exact hasContactLimits_of_count _ 2 two_pos _ hΔ h.1 h.2
    · have hd := dist_ball_centers ρ g hρ hg
      have h1 := (hasSlope_ball_maxwell k ρ ρ hk hρ hρ ((-ρ) • EuclideanSpace.single 2 1) ((ρ + g) • EuclideanSpace.single 2 1)
        (by rw [hd]; linarith)).2.2.1
      rw [hd] at h1
      rw [raised_closedBall]
      exact h1
  · have h := contact_limits (isCountFamily_scalar k) 1 (fun ρ g hρ hg => ?_) hAB hH
    · exact hasContactLimits_of_count _ 1 one_pos _ hΔ h.1 h.2
    · have hd := dist_ball_centers ρ g hρ hg
      have h1 := (hasSlope_green k ρ ρ hk hρ hρ ((-ρ) • EuclideanSpace.single 2 1) ((ρ + g) • EuclideanSpace.single 2 1)
        (by rw [hd]; linarith)).2.2.1
      rw [hd] at h1
      rw [raised_closedBall]
      exact h1

end MaxwellCapacity
