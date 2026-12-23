/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.Cover

/-! Receivers away from the contact point count little. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

/-- A coordinate is bounded by the Euclidean norm. -/
private theorem exterior_abs_coord_le_norm (x : Space3) (i : Fin 3) :
    |x i| ≤ ‖x‖ := by
  have hi : ‖x i‖ ≤ ‖x‖ := by
    first
    | exact PiLp.norm_apply_le x i
    | exact PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) x i
    | exact?
  simpa only [Real.norm_eq_abs] using hi

theorem NearContact.apart {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ} (h : NearContact A B f q F Q)
    (g : ℝ) (hg : 0 < g) : Apart A (raised B g) := by
  let v : Space3 := g • EuclideanSpace.single 2 1
  refine
    { measurable_left := h.measurable_left
      measurable_right := ?_
      bounded_left := h.bounded_left
      bounded_right := ?_
      dist_pos := ?_ }
  · change MeasurableSet ((Homeomorph.addRight v) '' B)
    first
    | exact
        (Homeomorph.addRight v).measurableEmbedding.measurableSet_image.mpr
          h.measurable_right
    | exact
        ((Homeomorph.addRight v).measurableEmbedding.measurableSet_image B).mpr
          h.measurable_right
  · change Bornology.IsBounded ((fun x : Space3 => x + v) '' B)
    have hc : IsCompact (closure B) := by
      first
      | exact h.bounded_right.isCompact_closure
      | exact isCompact_closure_iff_isBounded.mpr h.bounded_right
      | exact?
    have ht : IsCompact ((fun x : Space3 => x + v) '' closure B) :=
      hc.image (continuous_id.add continuous_const)
    apply ht.isBounded.subset
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, subset_closure hz, rfl⟩
  · refine ⟨g, hg, ?_⟩
    intro x hx y hy
    change y ∈ (fun z : Space3 => z + v) '' B at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hx0 : x 2 ≤ 0 := h.below x hx
    have hz0 : 0 ≤ z 2 := h.above z hz
    have hcoord :
        (x - (z + v)) 2 = x 2 - (z 2 + g) := by
      simp [v]
    rw [dist_eq_norm]
    calc
      g ≤ -((x - (z + v)) 2) := by
        rw [hcoord]
        linarith
      _ ≤ |(x - (z + v)) 2| := neg_le_abs _
      _ ≤ ‖x - (z + v)‖ := exterior_abs_coord_le_norm _ _

private theorem exterior_quad_add
    (F Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    quad (F + Q) x = quad F x + quad Q x := by
  simp [quad, add_mul, Finset.sum_add_distrib]

/-- The sum of the two graph functions has a positive quadratic lower bound
in a neighborhood of the contact point. -/
private theorem exterior_local_quadratic_lower
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ a > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r →
      a * ‖x‖ ^ 2 ≤ f x + q x := by
  rcases h.posDef with ⟨c, hc, hpos⟩
  obtain ⟨rf, hrf, hf⟩ :=
    h.expand_left (c / 8) (by positivity)
  obtain ⟨rq, hrq, hq⟩ :=
    h.expand_right (c / 8) (by positivity)
  refine ⟨c / 4, by positivity, min rf rq, lt_min hrf hrq, ?_⟩
  intro x hx
  have hxf : ‖x‖ < rf :=
    lt_of_lt_of_le hx (min_le_left rf rq)
  have hxq : ‖x‖ < rq :=
    lt_of_lt_of_le hx (min_le_right rf rq)
  have hf_lower := (abs_le.mp (hf x hxf)).1
  have hq_lower := (abs_le.mp (hq x hxq)).1
  have hsum := hpos x
  rw [exterior_quad_add] at hsum
  nlinarith only [hf_lower, hq_lower, hsum]

private theorem exterior_horiz_norm_sq (x : Space3) :
    ‖horiz x‖ ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, horiz, Fin.sum_univ_succ, add_assoc]

private theorem exterior_norm_horiz_le (x : Space3) :
    ‖horiz x‖ ≤ ‖x‖ := by
  have hs := exterior_horiz_norm_sq x
  have hh := norm_nonneg (horiz x)
  have hx := norm_nonneg x
  nlinarith [sq_nonneg (x 2)]

private theorem exterior_horiz_sub (x y : Space3) :
    horiz (x - y) = horiz x - horiz y := by
  ext i
  fin_cases i <;> simp [horiz]

private theorem exterior_height_le_dist (x y : Space3) :
    x 2 - y 2 ≤ dist x y := by
  calc
    x 2 - y 2 = (x - y) 2 := by simp
    _ ≤ |(x - y) 2| := le_abs_self _
    _ ≤ ‖x - y‖ := exterior_abs_coord_le_norm _ _
    _ = dist x y := (dist_eq_norm x y).symm

private theorem exterior_norm_vertical (g : ℝ) :
    ‖g • (EuclideanSpace.single 2 1 : Space3)‖ = |g| := by
  simp [norm_smul]

private theorem exterior_lower_mem
    {B : Set Space3} {g : ℝ} {x : Space3}
    (hx : x ∈ raised B g) :
    x - g • EuclideanSpace.single 2 1 ∈ B := by
  rcases hx with ⟨z, hz, rfl⟩
  simpa only [add_sub_cancel_right] using hz

private theorem exterior_raised_height
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    {g : ℝ} {x : Space3} (hx : x ∈ raised B g) :
    g ≤ x 2 := by
  rcases hx with ⟨z, hz, rfl⟩
  have habove : 0 ≤ z 2 := h.above z hz
  have heq :
      (z + g • (EuclideanSpace.single 2 1 : Space3)) 2 = z 2 + g := by
    simp
  rw [heq]
  linarith

/-- The local distance estimate, including sources outside the graph neighborhood. -/
private theorem exterior_near_dist_ge
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ c > 0, ∃ s > 0, ∀ g, 0 < g → g < s →
      ∀ x ∈ raised B g, ∀ y ∈ A, ‖x‖ < s →
        c * (x 2 + ‖horiz x‖ ^ 2) ≤ dist x y := by
  obtain ⟨a, ha, ra, hra, hquad⟩ :=
    exterior_local_quadratic_lower h
  obtain ⟨rg, hrg, hgraphA, hgraphB⟩ := h.graphs
  obtain ⟨rl, hrl, hlip⟩ := h.lipschitz_left
  let r : ℝ := min rg (min ra (min rl 1))
  have hr : 0 < r :=
    lt_min hrg (lt_min hra (lt_min hrl zero_lt_one))
  have hrrg : r ≤ rg := min_le_left _ _
  have hrra : r ≤ ra :=
    (min_le_right rg (min ra (min rl 1))).trans
      (min_le_left ra (min rl 1))
  have hrrl : r ≤ rl :=
    (min_le_right rg (min ra (min rl 1))).trans
      ((min_le_right ra (min rl 1)).trans (min_le_left rl 1))
  have hr1 : r ≤ 1 :=
    (min_le_right rg (min ra (min rl 1))).trans
      ((min_le_right ra (min rl 1)).trans (min_le_right rl 1))
  let d : ℝ := min 1 (a / 2)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hda : d ≤ a / 2 := min_le_right _ _
  refine ⟨d / 2, by positivity, r / 4, by positivity, ?_⟩
  intro g hg hgr x hx y hy hxn
  have hxheight : g ≤ x 2 := exterior_raised_height h hx
  have hxnonneg : 0 ≤ x 2 := le_trans (le_of_lt hg) hxheight
  have hcoord : x 2 - y 2 ≤ dist x y :=
    exterior_height_le_dist x y
  have hybelow : y 2 ≤ 0 := h.below y hy
  have hdistheight : x 2 ≤ dist x y := by
    linarith only [hcoord, hybelow]
  have hxr : ‖x‖ < r := by
    linarith only [hxn, hr]
  by_cases hyn : ‖y‖ < r
  · let z : Space3 := x - g • EuclideanSpace.single 2 1
    have hz : z ∈ B := exterior_lower_mem hx
    have hzn : ‖z‖ < r := by
      have hn : ‖z‖ ≤ ‖x‖ + g := by
        calc
          ‖z‖ ≤ ‖x‖ + ‖g • (EuclideanSpace.single 2 1 : Space3)‖ :=
            norm_sub_le _ _
          _ = ‖x‖ + g := by
            rw [exterior_norm_vertical, abs_of_pos hg]
      linarith only [hn, hxn, hgr, hr]
    have hzH : horiz z = horiz x := by
      ext i
      fin_cases i <;> simp [z, horiz]
    have hzheight : z 2 = x 2 - g := by
      simp [z]
    have hqx : q (horiz x) ≤ x 2 - g := by
      have hqz := (hgraphB z (lt_of_lt_of_le hzn hrrg)).mp hz
      simpa only [hzH, hzheight] using hqz
    have hfy : y 2 ≤ -f (horiz y) :=
      (hgraphA y (lt_of_lt_of_le hyn hrrg)).mp hy
    have hxHn : ‖horiz x‖ < r :=
      lt_of_le_of_lt (exterior_norm_horiz_le x) hxr
    have hyHn : ‖horiz y‖ < r :=
      lt_of_le_of_lt (exterior_norm_horiz_le y) hyn
    have hqbound :=
      hquad (horiz x) (lt_of_lt_of_le hxHn hrra)
    have hfbound :=
      hlip (horiz x) (horiz y)
        (lt_of_lt_of_le hxHn hrrl)
        (lt_of_lt_of_le hyHn hrrl)
    have hhdist : ‖horiz x - horiz y‖ ≤ dist x y := by
      rw [← exterior_horiz_sub x y, dist_eq_norm]
      exact exterior_norm_horiz_le _
    have hfdiff : f (horiz x) - f (horiz y) ≤ dist x y :=
      (le_abs_self _).trans (hfbound.trans hhdist)
    have h2dist : a * ‖horiz x‖ ^ 2 ≤ 2 * dist x y := by
      linarith only [hqbound, hqx, hfy, hfdiff, hcoord, hg]
    have hdheight : d * x 2 ≤ dist x y := by
      calc
        d * x 2 ≤ 1 * x 2 :=
          mul_le_mul_of_nonneg_right hd1 hxnonneg
        _ ≤ dist x y := by
          simpa only [one_mul] using hdistheight
    have hdquad : d * ‖horiz x‖ ^ 2 ≤ dist x y := by
      have hh :=
        mul_le_mul_of_nonneg_right hda (sq_nonneg ‖horiz x‖)
      nlinarith only [hh, h2dist]
    nlinarith only [hdheight, hdquad]
  · have hyr : r ≤ ‖y‖ := le_of_not_gt hyn
    have htriangle : ‖y‖ ≤ dist x y + ‖x‖ := by
      simpa only [dist_zero_right, dist_comm y x] using
        (dist_triangle y x (0 : Space3))
    have hxH : ‖horiz x‖ ≤ ‖x‖ := exterior_norm_horiz_le x
    have hHnonneg : 0 ≤ ‖horiz x‖ := norm_nonneg _
    have hH1 : ‖horiz x‖ ≤ 1 := by
      linarith only [hxH, hxn, hr1]
    have hHsq : ‖horiz x‖ ^ 2 ≤ ‖horiz x‖ := by
      nlinarith only [
        mul_nonneg hHnonneg (sub_nonneg.mpr hH1)]
    have hxcoord : x 2 ≤ ‖x‖ :=
      (le_abs_self _).trans (exterior_abs_coord_le_norm x 2)
    have hm : x 2 + ‖horiz x‖ ^ 2 ≤ r / 2 := by
      linarith only [hxcoord, hHsq, hxH, hxn]
    have hm0 : 0 ≤ x 2 + ‖horiz x‖ ^ 2 :=
      add_nonneg hxnonneg (sq_nonneg _)
    have hc1 : d / 2 ≤ 1 := by
      linarith only [hd1]
    calc
      d / 2 * (x 2 + ‖horiz x‖ ^ 2) ≤
          1 * (x 2 + ‖horiz x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hc1 hm0
      _ = x 2 + ‖horiz x‖ ^ 2 := one_mul _
      _ ≤ r / 2 := hm
      _ ≤ dist x y := by
        linarith only [hyr, htriangle, hxn, hr]

/-- Disjoint compact sets have a uniform positive separation.
The formulation also includes the case of an empty set. -/
private theorem exterior_compact_separation
    {K L : Set Space3}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : Disjoint K L) :
    ∃ d > 0, ∀ y ∈ K, ∀ z ∈ L, d ≤ dist y z := by
  obtain ⟨d, hd, hthick⟩ := hKL.exists_thickenings hK hL.isClosed
  refine ⟨d, hd, ?_⟩
  intro y hy z hz
  by_contra hdist
  have hyK : y ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff]
    exact ⟨y, hy, by simpa only [dist_self] using hd⟩
  have hyL : y ∈ Metric.thickening d L := by
    rw [Metric.mem_thickening_iff]
    exact ⟨z, hz, lt_of_not_ge hdist⟩
  exact (Set.disjoint_left.mp hthick) hyK hyL

/-- Away from the origin, compact separation survives a small vertical translation. -/
private theorem exterior_far_dist_ge
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) (r : ℝ) (hr : 0 < r) :
    ∃ c > 0, ∃ g₁ > 0, ∀ g, 0 < g → g < g₁ →
      ∀ x ∈ raised B g, ∀ y ∈ A, r ≤ ‖x‖ → c ≤ dist x y := by
  let L : Set Space3 := closure B ∩ {z | r / 2 ≤ ‖z‖}
  have hK : IsCompact (closure A) := h.bounded_left.isCompact_closure
  have hL : IsCompact L := by
    change IsCompact (closure B ∩ {z : Space3 | r / 2 ≤ ‖z‖})
    exact h.bounded_right.isCompact_closure.inter_right
      (isClosed_le continuous_const continuous_norm)
  have hdisj : Disjoint (closure A) L := by
    refine Set.disjoint_left.mpr ?_
    intro z hzA hzL
    change z ∈ closure B ∩ {z : Space3 | r / 2 ≤ ‖z‖} at hzL
    have hz0 : z = 0 := by
      have hzcontact : z ∈ ({0} : Set Space3) :=
        h.contact ⟨hzA, hzL.1⟩
      simpa only [Set.mem_singleton_iff] using hzcontact
    have hzr : r / 2 ≤ ‖z‖ := hzL.2
    rw [hz0, norm_zero] at hzr
    linarith
  obtain ⟨d, hd, hsep⟩ := exterior_compact_separation hK hL hdisj
  refine ⟨d / 2, by positivity, min (d / 2) (r / 2),
    lt_min (by positivity) (by positivity), ?_⟩
  intro g hg hgg x hx y hy hxr
  have hgd : g < d / 2 :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hgr : g < r / 2 :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  rcases hx with ⟨z, hz, rfl⟩
  let v : Space3 := g • EuclideanSpace.single 2 1
  have hv : ‖v‖ = g := by
    dsimp [v]
    rw [exterior_norm_vertical, abs_of_pos hg]
  change r ≤ ‖z + v‖ at hxr
  change d / 2 ≤ dist (z + v) y
  have hzn : r / 2 ≤ ‖z‖ := by
    have ht : ‖z + v‖ ≤ ‖z‖ + g := by
      simpa only [hv] using (norm_add_le z v)
    linarith only [ht, hxr, hgr]
  have hzL : z ∈ L := ⟨subset_closure hz, hzn⟩
  have hdzy : d ≤ dist y z :=
    hsep y (subset_closure hy) z hzL
  have hshift : dist (z + v) z = g := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hv
  have ht : dist y z ≤ dist (z + v) y + g := by
    calc
      dist y z ≤ dist y (z + v) + dist (z + v) z :=
        dist_triangle y (z + v) z
      _ = dist (z + v) y + g := by
        rw [dist_comm y (z + v), hshift]
  linarith only [hdzy, ht, hgd]

/-- The distance from a receiver to the source body. -/
theorem NearContact.exists_dist_ge {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ c > 0, ∃ r₁ > 0, ∃ g₁ > 0, ∀ g, 0 < g → g < g₁ → ∀ x ∈ raised B g, ∀ y ∈ A,
      (‖x‖ < r₁ → c * (x 2 + ‖horiz x‖ ^ 2) ≤ dist x y) ∧ (r₁ ≤ ‖x‖ → c ≤ dist x y) := by
  obtain ⟨cn, hcn, r, hr, hnear⟩ := exterior_near_dist_ge h
  obtain ⟨cf, hcf, gf, hgf, hfar⟩ := exterior_far_dist_ge h r hr
  refine ⟨min cn cf, lt_min hcn hcf, r, hr,
    min r gf, lt_min hr hgf, ?_⟩
  intro g hg hgg x hx y hy
  have hgr : g < r :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hggf : g < gf :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  have hxnonneg : 0 ≤ x 2 :=
    le_trans (le_of_lt hg) (exterior_raised_height h hx)
  have hm : 0 ≤ x 2 + ‖horiz x‖ ^ 2 :=
    add_nonneg hxnonneg (sq_nonneg _)
  constructor
  · intro hxn
    exact
      (mul_le_mul_of_nonneg_right (min_le_left cn cf) hm).trans
        (hnear g hg hgr x hx y hy hxn)
  · intro hxr
    exact (min_le_right cn cf).trans
      (hfar g hg hggf x hx y hy hxr)

/-- Restricting the receivers preserves positive separation. -/
private theorem exterior_apart_subset_right
    {P Q S : Set Space3} (hPQ : Apart P Q)
    (hS : MeasurableSet S) (hSQ : S ⊆ Q) :
    Apart P S := by
  refine
    { measurable_left := hPQ.measurable_left
      measurable_right := hS
      bounded_left := hPQ.bounded_left
      bounded_right := hPQ.bounded_right.subset hSQ
      dist_pos := ?_ }
  rcases hPQ.dist_pos with ⟨d, hd, hdist⟩
  exact ⟨d, hd, fun x hx y hy => hdist x hx y (hSQ hy)⟩

private theorem exterior_apart_union_right
    {P Q S : Set Space3} (hPQ : Apart P Q) (hPS : Apart P S) :
    Apart P (Q ∪ S) := by
  refine
    { measurable_left := hPQ.measurable_left
      measurable_right := hPQ.measurable_right.union hPS.measurable_right
      bounded_left := hPQ.bounded_left
      bounded_right := hPQ.bounded_right.union hPS.bounded_right
      dist_pos := ?_ }
  rcases hPQ.dist_pos with ⟨d, hd, hdistQ⟩
  rcases hPS.dist_pos with ⟨e, he, hdistS⟩
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro x hx y hy
  rcases hy with hy | hy
  · exact (min_le_left d e).trans (hdistQ x hx y hy)
  · exact (min_le_right d e).trans (hdistS x hx y hy)

/-- The counting rule extends to finite unions of receivers. -/
private theorem exterior_finset_union_count
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    (P : Set Space3) (S : ℕ → Set Space3)
    (hS : ∀ j, Apart P (S j)) (I : Finset ℕ) :
    Apart P (⋃ j ∈ I, S j) ∧
      n P (⋃ j ∈ I, S j) ≤ ∑ j ∈ I, n P (S j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      have hPempty : Apart P (∅ : Set Space3) :=
        exterior_apart_subset_right (hS 0) MeasurableSet.empty
          (Set.empty_subset _)
      have hb : n P (∅ : Set Space3) ≤ 0 :=
        le_of_eq (hn.empty_right P hPempty.measurable_left hPempty.bounded_left)
      simpa using (And.intro hPempty hb)
  | @insert i I hi ih =>
      simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
      refine ⟨exterior_apart_union_right (hS i) ih.1, ?_⟩
      exact
        (hn.union_right P (S i) (⋃ j ∈ I, S j) (hS i) ih.1).trans
          (add_le_add le_rfl ih.2)

private theorem exterior_continuous_norm_horiz :
    Continuous (fun x : Space3 => ‖horiz x‖) := by
  have hh : LipschitzWith 1 (horiz : Space3 → Plane) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm,
      ← exterior_horiz_sub] using exterior_norm_horiz_le (x - y)
  exact continuous_norm.comp hh.continuous

private theorem exterior_continuous_height :
    Continuous (fun x : Space3 => x 2) := by
  have hh : LipschitzWith 1 (fun x : Space3 => x 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm] using exterior_abs_coord_le_norm (x - y) 2
  exact hh.continuous

/-- A bounded receiver set at a fixed positive distance has a constant bound. -/
private theorem exterior_cube_count
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    (P S : Set Space3) (hPS : Apart P S)
    (M c : ℝ) (hM : 0 ≤ M) (hc : 0 < c)
    (hbox : ∀ x ∈ S, ‖x‖ ≤ M)
    (hfar : ∀ x ∈ S, ∀ y ∈ P, c ≤ dist x y) :
    n P S ≤ ENNReal.ofReal ((2 * M / (c / 17) + 1) ^ 3) * C₀ := by
  classical
  let a : Space3 := WithLp.toLp 2 (fun _ : Fin 3 => -M)
  let L : Fin 3 → ℝ := fun _ => 2 * M
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    dsimp [L]
    positivity
  have hcoords : ∀ x ∈ S, ∀ i, a i ≤ x i ∧ x i ≤ a i + L i := by
    intro x hx i
    have hi : |x i| ≤ M :=
      (exterior_abs_coord_le_norm x i).trans (hbox x hx)
    rcases abs_le.mp hi with ⟨hil, hiu⟩
    change -M ≤ x i ∧ x i ≤ -M + 2 * M
    constructor
    · exact hil
    · linarith only [hiu]
  have hsep : ∀ x ∈ S, ∀ y ∈ P, 17 * (c / 17) ≤ dist x y := by
    intro x hx y hy
    have hh := hfar x hx y hy
    linarith only [hh]
  have hb := hn.le_of_box P S hPS a L hL hcoords
    (c / 17) (by positivity) hsep
  simpa only [L, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using hb

/-- One parabolic shell fits in a box of horizontal size `2 √w`
and vertical size `w`. -/
private theorem exterior_shell_count
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    (P S : Set Space3) (hPS : Apart P S)
    (c w : ℝ) (hc : 0 < c) (hw : 0 < w)
    (hbox : ∀ x ∈ S, 0 ≤ x 2 ∧ x 2 + ‖horiz x‖ ^ 2 ≤ w)
    (hfar : ∀ x ∈ S, ∀ y ∈ P, c * w / 2 ≤ dist x y) :
    n P S ≤
      ENNReal.ofReal
        ((2 * √w / (c * w / 34) + 1) ^ 2 *
          (w / (c * w / 34) + 1)) * C₀ := by
  classical
  let a : Space3 :=
    WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then 0 else -√w)
  let L : Fin 3 → ℝ := fun i => if i = 2 then w else 2 * √w
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    dsimp [L]
    split_ifs <;> positivity
  have hcoords : ∀ x ∈ S, ∀ i, a i ≤ x i ∧ x i ≤ a i + L i := by
    intro x hx i
    rcases hbox x hx with ⟨hx0, hxm⟩
    have hHsq : ‖horiz x‖ ^ 2 ≤ w := by
      linarith only [hx0, hxm]
    have hHs : ‖horiz x‖ ≤ √w := by
      nlinarith only [hHsq, Real.sq_sqrt (le_of_lt hw),
        Real.sqrt_nonneg w, norm_nonneg (horiz x)]
    have h0 : |x 0| ≤ ‖horiz x‖ := by
      have hi : ‖(horiz x) (0 : Fin 2)‖ ≤ ‖horiz x‖ := by
        first
        | exact PiLp.norm_apply_le (horiz x) (0 : Fin 2)
        | exact PiLp.norm_apply_le (p := (2 : ℝ≥0∞))
            (horiz x) (0 : Fin 2)
      simpa [horiz, Real.norm_eq_abs] using hi
    have h1 : |x 1| ≤ ‖horiz x‖ := by
      have hi : ‖(horiz x) (1 : Fin 2)‖ ≤ ‖horiz x‖ := by
        first
        | exact PiLp.norm_apply_le (horiz x) (1 : Fin 2)
        | exact PiLp.norm_apply_le (p := (2 : ℝ≥0∞))
            (horiz x) (1 : Fin 2)
      simpa [horiz, Real.norm_eq_abs] using hi
    fin_cases i
    · change -√w ≤ x 0 ∧ x 0 ≤ -√w + 2 * √w
      rcases abs_le.mp (h0.trans hHs) with ⟨hl, hu⟩
      constructor
      · exact hl
      · linarith only [hu]
    · change -√w ≤ x 1 ∧ x 1 ≤ -√w + 2 * √w
      rcases abs_le.mp (h1.trans hHs) with ⟨hl, hu⟩
      constructor
      · exact hl
      · linarith only [hu]
    · change 0 ≤ x 2 ∧ x 2 ≤ 0 + w
      constructor
      · exact hx0
      · nlinarith only [hxm, sq_nonneg ‖horiz x‖]
  have hsep :
      ∀ x ∈ S, ∀ y ∈ P, 17 * (c * w / 34) ≤ dist x y := by
    intro x hx y hy
    have hh := hfar x hx y hy
    linarith only [hh]
  have hb := hn.le_of_box P S hPS a L hL hcoords
    (c * w / 34) (by positivity) hsep
  simpa [L, Fin.prod_univ_succ, pow_two, mul_assoc] using hb

/-- The box coefficient for a shell is bounded by a constant divided by its width. -/
private theorem exterior_shell_coefficient_le
    (c w H : ℝ) (hc : 0 < c) (hw : 0 < w)
    (hwidth : √w ≤ H) :
    (2 * √w / (c * w / 34) + 1) ^ 2 *
        (w / (c * w / 34) + 1) ≤
      ((68 / c + H) ^ 2 * (34 / c + 1)) / w := by
  have hid (s : ℝ) (hs : 0 < s) :
      (2 * s / (c * s ^ 2 / 34) + 1) ^ 2 *
          (s ^ 2 / (c * s ^ 2 / 34) + 1) =
        ((68 / c + s) ^ 2 * (34 / c + 1)) / s ^ 2 := by
    field_simp [ne_of_gt hc, ne_of_gt hs] <;> ring
  have heq := hid (√w) (Real.sqrt_pos.2 hw)
  rw [Real.sq_sqrt (le_of_lt hw)] at heq
  rw [heq]
  have hbase : (68 / c + √w) ^ 2 ≤ (68 / c + H) ^ 2 := by
    have hle : 68 / c + √w ≤ 68 / c + H := by
      linarith only [hwidth]
    have hzero : 0 ≤ 68 / c + √w := by positivity
    have hp :=
      mul_nonneg (sub_nonneg.mpr hle) hzero
    have hs :=
      sq_nonneg ((68 / c + H) - (68 / c + √w))
    nlinarith only [hp, hs]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbase (by positivity))
    (le_of_lt hw)

private theorem exterior_shell_count_uniform
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    (P S : Set Space3) (hPS : Apart P S)
    (c w H : ℝ) (hc : 0 < c) (hw : 0 < w)
    (hwidth : √w ≤ H)
    (hbox : ∀ x ∈ S, 0 ≤ x 2 ∧ x 2 + ‖horiz x‖ ^ 2 ≤ w)
    (hfar : ∀ x ∈ S, ∀ y ∈ P, c * w / 2 ≤ dist x y) :
    n P S ≤
      ENNReal.ofReal (((68 / c + H) ^ 2 * (34 / c + 1)) / w) * C₀ := by
  refine (exterior_shell_count hn P S hPS c w hc hw hbox hfar).trans ?_
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal
      (exterior_shell_coefficient_le c w H hc hw hwidth))
    (by positivity)

/-- Sum shell bounds over a bounded positive range of a continuous level function.
The shells have upper endpoints `2^(j+1) * τ`. -/
private theorem exterior_dyadic_shell_sum
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    (P T : Set Space3) (hPT : Apart P T)
    (m : Space3 → ℝ) (hm : Continuous m)
    (τ U K : ℝ) (hτ : 0 < τ) (hU : 0 < U) (hK : 0 ≤ K)
    (hbounds : ∀ x ∈ T, τ ≤ m x ∧ m x < U)
    (hcount : ∀ w : ℝ, 0 < w → w ≤ 2 * U →
      n P (T ∩ {x | w / 2 ≤ m x ∧ m x < w}) ≤
        ENNReal.ofReal (K / w) * C₀) :
    n P T ≤ ENNReal.ofReal (K / τ) * C₀ := by
  classical
  let w : ℕ → ℝ := fun j => (2 : ℝ) ^ (j + 1) * τ
  let S : ℕ → Set Space3 := fun j =>
    T ∩ {x | w j / 2 ≤ m x ∧ m x < w j}
  have hw : ∀ j, 0 < w j := by
    intro j
    dsimp [w]
    positivity
  have hterm_nonneg : ∀ j, 0 ≤ K / w j := by
    intro j
    exact div_nonneg hK (le_of_lt (hw j))
  have hS : ∀ j, Apart P (S j) := by
    intro j
    apply exterior_apart_subset_right hPT
    · exact hPT.measurable_right.inter
        ((isClosed_le continuous_const hm).measurableSet.inter
          (isOpen_lt hm continuous_const).measurableSet)
    · exact fun _ hx => hx.1
  have hScount : ∀ j, n P (S j) ≤ ENNReal.ofReal (K / w j) * C₀ := by
    intro j
    by_cases hwU : w j ≤ 2 * U
    · exact hcount (w j) (hw j) hwU
    · have hSE : S j = ∅ := by
        apply Set.Subset.antisymm
        · intro x hx
          have hlo : w j / 2 ≤ m x := hx.2.1
          have hhi : m x < U := (hbounds x hx.1).2
          have hwide : 2 * U < w j := lt_of_not_ge hwU
          have hfalse : False := by
            linarith only [hlo, hhi, hwide]
          exact hfalse.elim
        · exact Set.empty_subset _
      rw [hSE, hn.empty_right P hPT.measurable_left hPT.bounded_left]
      exact bot_le
  have hcover_aux : ∀ J : ℕ, ∀ x ∈ T,
      m x < (2 : ℝ) ^ J * τ →
        x ∈ ⋃ j ∈ Finset.range J, S j := by
    intro J
    induction J with
    | zero =>
        intro x hx hxm
        have hlo : τ ≤ m x := (hbounds x hx).1
        simp only [pow_zero, one_mul] at hxm
        exact False.elim (not_lt_of_ge hlo hxm)
    | succ J ih =>
        intro x hx hxm
        simp only [Set.mem_iUnion, Finset.mem_range]
        by_cases hprev : m x < (2 : ℝ) ^ J * τ
        · have hh := ih x hx hprev
          simp only [Set.mem_iUnion, Finset.mem_range] at hh
          rcases hh with ⟨j, hj, hxj⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        · refine ⟨J, Nat.lt_succ_self J, ?_⟩
          refine ⟨hx, ?_, ?_⟩
          · have hlo : (2 : ℝ) ^ J * τ ≤ m x :=
              le_of_not_gt hprev
            change (2 : ℝ) ^ (J + 1) * τ / 2 ≤ m x
            rw [pow_succ]
            nlinarith only [hlo]
          · exact hxm
  have hpow : ∀ J : ℕ, (J : ℝ) + 1 ≤ (2 : ℝ) ^ J := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
        simp only [Nat.cast_succ, pow_succ]
        have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith only [ih, hJ0]
  obtain ⟨J, hJ⟩ := exists_nat_gt (U / τ)
  have hJU : U < (2 : ℝ) ^ J * τ := by
    have hJpow : (J : ℝ) ≤ (2 : ℝ) ^ J := by
      have hp := hpow J
      linarith only [hp]
    exact ((div_lt_iff₀ hτ).mp hJ).trans_le
      (mul_le_mul_of_nonneg_right hJpow (le_of_lt hτ))
  have hcover : T = ⋃ j ∈ Finset.range J, S j := by
    apply Set.Subset.antisymm
    · intro x hx
      exact hcover_aux J x hx ((hbounds x hx).2.trans hJU)
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hj, hx⟩
      exact hx.1
  have hsum_eq : ∀ J : ℕ,
      (∑ j ∈ Finset.range J, K / w j) =
        K / τ - K / ((2 : ℝ) ^ J * τ) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
        rw [Finset.sum_range_succ, ih]
        have hp : (2 : ℝ) ^ J ≠ 0 :=
          ne_of_gt (pow_pos (by norm_num) J)
        simp only [w, pow_succ]
        field_simp [ne_of_gt hτ, hp] <;> ring
  have hsum_le : (∑ j ∈ Finset.range J, K / w j) ≤ K / τ := by
    rw [hsum_eq J]
    apply sub_le_self
    exact div_nonneg hK
      (le_of_lt (mul_pos (pow_pos (by norm_num) J) hτ))
  calc
    n P T = n P (⋃ j ∈ Finset.range J, S j) :=
      congrArg (n P) hcover
    _ ≤ ∑ j ∈ Finset.range J, n P (S j) :=
      (exterior_finset_union_count hn P S hS (Finset.range J)).2
    _ ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (K / w j) * C₀ := by
      exact Finset.sum_le_sum (fun j _ => hScount j)
    _ = ENNReal.ofReal (∑ j ∈ Finset.range J, K / w j) * C₀ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nonneg j),
        Finset.sum_mul]
    _ ≤ ENNReal.ofReal (K / τ) * C₀ :=
      mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hsum_le) (by positivity)

/-- The remaining covering argument: sum the bounds for parabolic shells.
This statement isolates the near-receiver estimate from the contact geometry. -/
private theorem exterior_parabolic_cover
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (P T : Set Space3), Apart P T →
      ∀ τ : ℝ, 0 < τ →
      (∀ x ∈ T, 0 ≤ x 2 ∧ τ ≤ ‖horiz x‖ ^ 2 ∧ ‖x‖ < r) →
      (∀ x ∈ T, ∀ y ∈ P,
        c * (x 2 + ‖horiz x‖ ^ 2) ≤ dist x y) →
      ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞),
        IsCounting C₀ n →
        n P T ≤ ENNReal.ofReal (K / τ) * C₀ := by
  let U : ℝ := r + r ^ 2
  let H : ℝ := 2 * (r + 1)
  let K : ℝ := (68 / c + H) ^ 2 * (34 / c + 1)
  have hU : 0 < U := by
    dsimp [U]
    positivity
  have hH : 0 < H := by
    dsimp [H]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  intro P T hPT τ hτ hgeom hdist C₀ n hn
  let m : Space3 → ℝ := fun x => x 2 + ‖horiz x‖ ^ 2
  have hm : Continuous m :=
    exterior_continuous_height.add (exterior_continuous_norm_horiz.pow 2)
  refine exterior_dyadic_shell_sum hn P T hPT m hm
    τ U K hτ hU (le_of_lt hK) ?_ ?_
  · intro x hx
    rcases hgeom x hx with ⟨hx0, hτx, hxn⟩
    constructor
    · dsimp [m]
      linarith only [hx0, hτx]
    · have hxcoord : x 2 < r :=
        lt_of_le_of_lt
          ((le_abs_self _).trans (exterior_abs_coord_le_norm x 2)) hxn
      have hhl : ‖horiz x‖ < r :=
        lt_of_le_of_lt (exterior_norm_horiz_le x) hxn
      have hhsq : ‖horiz x‖ ^ 2 < r ^ 2 := by
        have hp : 0 < (r - ‖horiz x‖) * (r + ‖horiz x‖) :=
          mul_pos (sub_pos.mpr hhl) (by positivity)
        nlinarith only [hp]
      dsimp [m, U]
      linarith only [hxcoord, hhsq]
  · intro w hw hwU
    let S : Set Space3 := T ∩ {x | w / 2 ≤ m x ∧ m x < w}
    have hS : MeasurableSet S := by
      exact hPT.measurable_right.inter
        ((isClosed_le continuous_const hm).measurableSet.inter
          (isOpen_lt hm continuous_const).measurableSet)
    have hPS : Apart P S :=
      exterior_apart_subset_right hPT hS (fun _ hx => hx.1)
    have hwidth : √w ≤ H := by
      have hHsq : w ≤ H ^ 2 := by
        change w ≤ 2 * (r + r ^ 2) at hwU
        dsimp [H]
        nlinarith only [hwU, hr, sq_nonneg r]
      by_contra hle
      have hlt : H < √w := lt_of_not_ge hle
      have hp : 0 < (√w - H) * (√w + H) :=
        mul_pos (sub_pos.mpr hlt)
          (add_pos (Real.sqrt_pos.2 hw) hH)
      nlinarith only [hp, Real.sq_sqrt (le_of_lt hw), hHsq]
    have hbox :
        ∀ x ∈ S, 0 ≤ x 2 ∧ x 2 + ‖horiz x‖ ^ 2 ≤ w := by
      intro x hx
      exact ⟨(hgeom x hx.1).1, le_of_lt hx.2.2⟩
    have hfar : ∀ x ∈ S, ∀ y ∈ P, c * w / 2 ≤ dist x y := by
      intro x hx y hy
      have hmul : c * (w / 2) ≤ c * (x 2 + ‖horiz x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hx.2.1 (le_of_lt hc)
      have hd := hdist x hx.1 y hy
      linarith only [hmul, hd]
    change n P S ≤ ENNReal.ofReal (K / w) * C₀
    exact exterior_shell_count_uniform hn P S hPS c w H hc hw
      hwidth hbox hfar

theorem NearContact.exterior_le {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ K > 0, ∃ g₁ > 0, ∀ g, 0 < g → g < g₁ → ∀ R : ℝ, 1 ≤ R → ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞),
      IsCounting C₀ n → n A (raised B g ∩ {x | R * √g ≤ ‖horiz x‖}) ≤ ENNReal.ofReal (K / (R ^ 2 * g) + K) * C₀ := by
  classical
  obtain ⟨c, hc, r, hr, g₀, hg₀, hdist⟩ := h.exists_dist_ge
  obtain ⟨Kn, hKn, hnear⟩ := exterior_parabolic_cover c r hc hr
  obtain ⟨M, hM, hMB⟩ := h.bounded_right.exists_pos_norm_le
  let Kf : ℝ := (2 * (M + 1) / (c / 17) + 1) ^ 3
  have hKf : 0 ≤ Kf := by
    dsimp [Kf]
    positivity
  let K : ℝ := max Kn Kf
  have hK : 0 < K := lt_of_lt_of_le hKn (le_max_left Kn Kf)
  refine ⟨K, hK, min g₀ 1, lt_min hg₀ zero_lt_one, ?_⟩
  intro g hg hgg R hR C₀ n hn
  have hgg₀ : g < g₀ :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hg1 : g < 1 :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let τ : ℝ := R ^ 2 * g
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  let E : Set Space3 := raised B g ∩ {x | R * √g ≤ ‖horiz x‖}
  let N : Set Space3 := E ∩ {x | ‖x‖ < r}
  let D : Set Space3 := E ∩ {x | r ≤ ‖x‖}
  have hraised : Apart A (raised B g) := h.apart g hg
  have hE : MeasurableSet E := by
    exact hraised.measurable_right.inter
      (isClosed_le continuous_const exterior_continuous_norm_horiz).measurableSet
  have hN : MeasurableSet N := by
    exact hE.inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hD : MeasurableSet D := by
    exact hE.inter (isClosed_le continuous_const continuous_norm).measurableSet
  have hAE : Apart A E :=
    exterior_apart_subset_right hraised hE (fun _ hx => hx.1)
  have hAN : Apart A N :=
    exterior_apart_subset_right hAE hN (fun _ hx => hx.1)
  have hAD : Apart A D :=
    exterior_apart_subset_right hAE hD (fun _ hx => hx.1)
  have hNgeom :
      ∀ x ∈ N, 0 ≤ x 2 ∧ τ ≤ ‖horiz x‖ ^ 2 ∧ ‖x‖ < r := by
    intro x hx
    have hxraised : x ∈ raised B g := hx.1.1
    have hxheight : 0 ≤ x 2 :=
      (le_of_lt hg).trans (exterior_raised_height h hxraised)
    have hthreshold : R * √g ≤ ‖horiz x‖ := hx.1.2
    have hthreshold0 : 0 ≤ R * √g :=
      mul_nonneg (le_of_lt hRpos) (Real.sqrt_nonneg g)
    have hmul :
        (R * √g) * (R * √g) ≤ ‖horiz x‖ * ‖horiz x‖ :=
      mul_le_mul hthreshold hthreshold hthreshold0 (norm_nonneg _)
    have hsq : (R * √g) ^ 2 = τ := by
      dsimp [τ]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hg)]
    refine ⟨hxheight, ?_, hx.2⟩
    calc
      τ = (R * √g) ^ 2 := hsq.symm
      _ ≤ ‖horiz x‖ ^ 2 := by
        simpa only [pow_two] using hmul
  have hNdist :
      ∀ x ∈ N, ∀ y ∈ A,
        c * (x 2 + ‖horiz x‖ ^ 2) ≤ dist x y := by
    intro x hx y hy
    exact (hdist g hg hgg₀ x hx.1.1 y hy).1 hx.2
  have hNb :
      n A N ≤ ENNReal.ofReal (Kn / τ) * C₀ :=
    hnear A N hAN τ hτ hNgeom hNdist C₀ n hn
  have hnorm : ∀ x ∈ raised B g, ‖x‖ ≤ M + 1 := by
    rintro x ⟨z, hz, rfl⟩
    calc
      ‖z + g • (EuclideanSpace.single 2 1 : Space3)‖ ≤
          ‖z‖ + ‖g • (EuclideanSpace.single 2 1 : Space3)‖ :=
        norm_add_le _ _
      _ = ‖z‖ + g := by
        rw [exterior_norm_vertical, abs_of_pos hg]
      _ ≤ M + 1 := by
        have hzM := hMB z hz
        linarith only [hzM, hg1]
  have hDnorm : ∀ x ∈ D, ‖x‖ ≤ M + 1 := by
    intro x hx
    exact hnorm x hx.1.1
  have hDdist : ∀ x ∈ D, ∀ y ∈ A, c ≤ dist x y := by
    intro x hx y hy
    exact (hdist g hg hgg₀ x hx.1.1 y hy).2 hx.2
  have hDb :
      n A D ≤ ENNReal.ofReal Kf * C₀ := by
    exact exterior_cube_count hn A D hAD
      (M + 1) c (by positivity) hc hDnorm hDdist
  have hsplit : E = N ∪ D := by
    ext x
    constructor
    · intro hx
      by_cases hxr : ‖x‖ < r
      · exact Or.inl ⟨hx, hxr⟩
      · exact Or.inr ⟨hx, le_of_not_gt hxr⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
  have hcoef : Kn / τ + Kf ≤ K / τ + K := by
    apply add_le_add
    · exact div_le_div_of_nonneg_right (le_max_left Kn Kf) (le_of_lt hτ)
    · exact le_max_right Kn Kf
  change n A E ≤ ENNReal.ofReal (K / τ + K) * C₀
  calc
    n A E = n A (N ∪ D) := by rw [hsplit]
    _ ≤ n A N + n A D := hn.union_right A N D hAN hAD
    _ ≤ ENNReal.ofReal (Kn / τ) * C₀ + ENNReal.ofReal Kf * C₀ :=
      add_le_add hNb hDb
    _ = ENNReal.ofReal (Kn / τ + Kf) * C₀ := by
      rw [ENNReal.ofReal_add (by positivity) hKf, add_mul]
    _ ≤ ENNReal.ofReal (K / τ + K) * C₀ :=
      mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hcoef) (by positivity)

end MaxwellCapacity
