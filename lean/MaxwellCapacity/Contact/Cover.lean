/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs

/-! Counting with covers by small balls: boxes, the rim of a square, deep columns. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

theorem measurableSet_square (a : Plane) (l : ℝ) : MeasurableSet (square a l) := by
  have h0 : Measurable (fun y : Plane => y 0) := by fun_prop
  have h1 : Measurable (fun y : Plane => y 1) := by fun_prop
  change MeasurableSet
    {y : Plane | a 0 ≤ y 0 ∧ y 0 < a 0 + l ∧ a 1 ≤ y 1 ∧ y 1 < a 1 + l}
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter
        (measurableSet_lt h1 measurable_const)))

theorem measurableSet_column {S : Set Plane} (hS : MeasurableSet S) : MeasurableSet (column S) := by
  have hh : Continuous (horiz : Space3 → Plane) := by
    unfold horiz
    fun_prop
  change MeasurableSet (horiz ⁻¹' S)
  exact hS.preimage hh.measurable

theorem measurableSet_slab {S : Set Plane} (hS : MeasurableSet S) (u v : ℝ) : MeasurableSet (slab S u v) := by
  have h2 : Measurable (fun x : Space3 => x 2) := by fun_prop
  change MeasurableSet
    (column S ∩ ({x : Space3 | u ≤ x 2} ∩ {x : Space3 | x 2 ≤ v}))
  exact (measurableSet_column hS).inter
    ((measurableSet_le measurable_const h2).inter
      (measurableSet_le h2 measurable_const))

private theorem coordinate_dist_cover (x y : Space3) (i : Fin 3) :
    |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x - y) i)

private theorem bounded_box_cover (a b : Fin 3 → ℝ) :
    Bornology.IsBounded {x : Space3 | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  have hc : IsCompact ((WithLp.toLp 2) '' Set.Icc a b) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  refine hc.isBounded.subset ?_
  intro x hx
  refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (hx i).1
  · intro i
    exact (hx i).2
  · rfl

private theorem bounded_slab_cover (a : Plane) (l u v : ℝ) :
    Bornology.IsBounded (slab (square a l) u v) := by
  apply (bounded_box_cover
    (![a 0, a 1, u] : Fin 3 → ℝ)
    (![a 0 + l, a 1 + l, v] : Fin 3 → ℝ)).subset
  intro x hx
  have hxS :
      a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧ a 1 ≤ x 1 ∧ x 1 < a 1 + l :=
    hx.1
  intro i
  fin_cases i
  · exact ⟨hxS.1, hxS.2.1.le⟩
  · exact ⟨hxS.2.2.1, hxS.2.2.2.le⟩
  · exact ⟨hx.2.1, hx.2.2⟩

/-- A flat tile is a pair of sets at positive distance. -/
theorem apart_slab (a : Plane) (l D R s : ℝ) (hs : 0 < s) : Apart (slab (square a l) (-D) 0) (slab (square a l) s R) := by
  refine
    { measurable_left := measurableSet_slab (measurableSet_square a l) (-D) 0
      measurable_right := measurableSet_slab (measurableSet_square a l) s R
      bounded_left := bounded_slab_cover a l (-D) 0
      bounded_right := bounded_slab_cover a l s R
      dist_pos := ⟨s, hs, ?_⟩ }
  intro x hx y hy
  have hx2 : x 2 ≤ 0 := hx.2.2
  have hy2 : s ≤ y 2 := hy.2.1
  calc
    s ≤ y 2 - x 2 := by linarith
    _ ≤ |y 2 - x 2| := le_abs_self _
    _ = |x 2 - y 2| := abs_sub_comm _ _
    _ ≤ dist x y := coordinate_dist_cover x y 2

private theorem apart_subset_cover {P Q P' Q' : Set Space3}
    (h : Apart P Q) (hP' : MeasurableSet P') (hQ' : MeasurableSet Q')
    (hPP' : P' ⊆ P) (hQQ' : Q' ⊆ Q) : Apart P' Q' := by
  refine
    { measurable_left := hP'
      measurable_right := hQ'
      bounded_left := h.bounded_left.subset hPP'
      bounded_right := h.bounded_right.subset hQQ'
      dist_pos := ?_ }
  rcases h.dist_pos with ⟨ρ, hρ, hdist⟩
  exact ⟨ρ, hρ, fun x hx y hy => hdist x (hPP' hx) y (hQQ' hy)⟩

/-- A finite measurable cover inside an apart receiver set satisfies a union bound. -/
private theorem counting_finset_union_cover {ι : Type*}
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n) (P Q : Set Space3) (hPQ : Apart P Q)
    (F : ι → Set Space3) (hF : ∀ i, MeasurableSet (F i))
    (hsub : ∀ i, F i ⊆ Q) (t : Finset ι) :
    n P (⋃ i ∈ t, F i) ≤ ∑ i ∈ t, n P (F i) := by
  classical
  have haux : ∀ t : Finset ι,
      MeasurableSet (⋃ i ∈ t, F i) ∧
        n P (⋃ i ∈ t, F i) ≤ ∑ i ∈ t, n P (F i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        constructor
        · simp
        · simp [hn.empty_right P hPQ.measurable_left hPQ.bounded_left]
    | @insert i t hi ih =>
        have hset :
            (⋃ j ∈ insert i t, F j) = F i ∪ (⋃ j ∈ t, F j) := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
          aesop
        have htail : (⋃ j ∈ t, F j) ⊆ Q := by
          intro x hx
          rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
          rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
          exact hsub j hx
        have hiApart : Apart P (F i) :=
          apart_subset_cover hPQ hPQ.measurable_left (hF i)
            (fun _ hx => hx) (hsub i)
        have htApart : Apart P (⋃ j ∈ t, F j) :=
          apart_subset_cover hPQ hPQ.measurable_left ih.1
            (fun _ hx => hx) htail
        constructor
        · rw [hset]
          exact (hF i).union ih.1
        · rw [hset, Finset.sum_insert hi]
          apply (hn.union_right P (F i) (⋃ j ∈ t, F j) hiApart htApart).trans
          simpa only [add_comm] using
            (add_le_add_left ih.2 (n P (F i)))
  exact (haux t).2

/-- A cube of side `r`, centered at `y`, lies in the ball of radius `r`. -/
private theorem cube_dist_cover (x y : Space3) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i : Fin 3, |x i - y i| ≤ r / 2) :
    dist x y ≤ r := by
  have hsq (i : Fin 3) : (x i - y i) ^ 2 ≤ (r / 2) ^ 2 := by
    rcases abs_le.mp (h i) with ⟨hl, hu⟩
    have hp : 0 ≤ (r / 2 - (x i - y i)) * (r / 2 + (x i - y i)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hr, ?_⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg r]

theorem IsCounting.le_of_box {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (P Q : Set Space3)
    (hPQ : Apart P Q) (a : Space3) (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) (hQ : ∀ x ∈ Q, ∀ i, a i ≤ x i ∧ x i ≤ a i + L i)
    (r : ℝ) (hr : 0 < r) (hfar : ∀ x ∈ Q, ∀ y ∈ P, 17 * r ≤ dist x y) :
    n P Q ≤ ENNReal.ofReal (∏ i, (L i / r + 1)) * C₀ := by
  classical
  let m : Fin 3 → ℕ := fun i => ⌊L i / r⌋₊ + 1
  let I := ∀ i : Fin 3, Fin (m i)
  let F : I → Set Space3 := fun k =>
    Q ∩ {x | ∀ i : Fin 3,
      a i + ((k i : ℕ) : ℝ) * r ≤ x i ∧
        x i < a i + (((k i : ℕ) : ℝ) + 1) * r}
  let c : I → Space3 := fun k =>
    WithLp.toLp 2 fun i => a i + (((k i : ℕ) : ℝ) + 1 / 2) * r
  have hF (k : I) : MeasurableSet (F k) := by
    dsimp only [F]
    refine hPQ.measurable_right.inter ?_
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    have hi : Measurable (fun x : Space3 => x i) := by fun_prop
    exact (measurableSet_le measurable_const hi).inter
      (measurableSet_lt hi measurable_const)
  have hsub (k : I) : F k ⊆ Q := by
    intro x hx
    exact hx.1
  have hcover : Q = ⋃ k ∈ (Finset.univ : Finset I), F k := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx0 (i : Fin 3) : 0 ≤ (x i - a i) / r :=
        div_nonneg (sub_nonneg.mpr (hQ x hx i).1) hr.le
      have hxL (i : Fin 3) : (x i - a i) / r ≤ L i / r := by
        apply div_le_div_of_nonneg_right _ hr.le
        linarith [(hQ x hx i).2]
      let k : I := fun i =>
        ⟨⌊(x i - a i) / r⌋₊,
          Nat.lt_succ_of_le (Nat.floor_mono (hxL i))⟩
      have hxk : x ∈ F k := by
        refine ⟨hx, ?_⟩
        intro i
        have hlo := (le_div_iff₀ hr).mp (Nat.floor_le (hx0 i))
        have hhi := (div_lt_iff₀ hr).mp
          (Nat.lt_floor_add_one ((x i - a i) / r))
        change
          a i + (⌊(x i - a i) / r⌋₊ : ℝ) * r ≤ x i ∧
            x i < a i + ((⌊(x i - a i) / r⌋₊ : ℝ) + 1) * r
        constructor <;> linarith
      exact Set.mem_iUnion.mpr
        ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_univ k, hxk⟩⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
      exact hsub k hx
  have hsmall (k : I) : n P (F k) ≤ C₀ := by
    by_cases hempty : F k = ∅
    · rw [hempty, hn.empty_right P hPQ.measurable_left hPQ.bounded_left]
      positivity
    rcases Set.nonempty_iff_ne_empty.mpr hempty with ⟨q, hq⟩
    have hball : F k ⊆ Metric.closedBall (c k) r := by
      intro x hx
      change dist x (c k) ≤ r
      apply cube_dist_cover x (c k) r hr.le
      intro i
      have hi := hx.2 i
      change
        |x i - (a i + (((k i : ℕ) : ℝ) + 1 / 2) * r)| ≤ r / 2
      apply abs_le.mpr
      constructor <;> linarith [hi.1, hi.2]
    have hap : Apart P (F k) :=
      apart_subset_cover hPQ hPQ.measurable_left (hF k)
        (fun _ hx => hx) (hsub k)
    apply hn.small P (F k) (c k) r hr hap hball
    intro y hy
    have hf := hfar q hq.1 y hy
    have hqc : dist q (c k) ≤ r := hball hq
    have htri : dist q y ≤ dist q (c k) + dist y (c k) := by
      simpa only [dist_comm (c k) y] using dist_triangle q (c k) y
    linarith
  have hm (i : Fin 3) : (m i : ℝ) ≤ L i / r + 1 := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (hL i) hr.le)]
  have hcard : (Fintype.card I : ℝ) ≤ ∏ i, (L i / r + 1) := by
    calc
      (Fintype.card I : ℝ) = ∏ i : Fin 3, (m i : ℝ) := by
        simp [I, Fintype.card_pi]
      _ ≤ ∏ i, (L i / r + 1) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Nat.cast_nonneg (m i)
        · intro i hi
          exact hm i
  have hcardENN :
      (Fintype.card I : ℝ≥0∞) ≤ ENNReal.ofReal (∏ i, (L i / r + 1)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  calc
    n P Q = n P (⋃ k ∈ (Finset.univ : Finset I), F k) :=
      congrArg (n P) hcover
    _ ≤ ∑ k : I, n P (F k) :=
      counting_finset_union_cover hn P Q hPQ F hF hsub Finset.univ
    _ ≤ ∑ _k : I, (C₀ : ℝ≥0∞) :=
      Finset.sum_le_sum (fun k _ => hsmall k)
    _ = (Fintype.card I : ℝ≥0∞) * C₀ := by
      simp [nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (∏ i, (L i / r + 1)) * C₀ := by
      gcongr <;> exact hcardENN

private def rim_edge_cover (a : Plane) (l : ℝ) (x : Space3) : Fin 4 → ℝ :=
  ![x 0 - a 0, a 0 + l - x 0, x 1 - a 1, a 1 + l - x 1]

private def rim_depth_cover (a : Plane) (l : ℝ) (x : Space3) : ℝ :=
  min (min (x 0 - a 0) (a 0 + l - x 0))
    (min (x 1 - a 1) (a 1 + l - x 1))

private def rim_radius_cover (a : Plane) (l : ℝ) (x : Space3) : ℝ :=
  max (x 2) (rim_depth_cover a l x)

private theorem continuous_rim_edge_cover (a : Plane) (l : ℝ) (k : Fin 4) :
    Continuous (fun x : Space3 => rim_edge_cover a l x k) := by
  fin_cases k <;> dsimp [rim_edge_cover] <;> fun_prop

private theorem continuous_rim_radius_cover (a : Plane) (l : ℝ) :
    Continuous (rim_radius_cover a l) := by
  unfold rim_radius_cover rim_depth_cover
  fun_prop

private theorem rim_depth_le_edge_cover (a : Plane) (l : ℝ)
    (x : Space3) (k : Fin 4) :
    rim_depth_cover a l x ≤ rim_edge_cover a l x k := by
  fin_cases k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem exists_rim_edge_cover (a : Plane) (l : ℝ)
    (x : Space3) (w : ℝ) (h : rim_depth_cover a l x ≤ w) :
    ∃ k : Fin 4, rim_edge_cover a l x k ≤ w := by
  change min (min (x 0 - a 0) (a 0 + l - x 0))
    (min (x 1 - a 1) (a 1 + l - x 1)) ≤ w at h
  rcases min_le_iff.mp h with h | h
  · rcases min_le_iff.mp h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rcases min_le_iff.mp h with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private theorem rim_radius_le_dist_cover (a : Plane) (l : ℝ)
    (x y : Space3) (hy : y 2 ≤ 0 ∧ horiz y ∉ square a l) :
    rim_radius_cover a l x ≤ dist x y := by
  change max (x 2) (rim_depth_cover a l x) ≤ dist x y
  apply max_le
  · calc
      x 2 ≤ x 2 - y 2 := by linarith [hy.1]
      _ ≤ |x 2 - y 2| := le_abs_self _
      _ ≤ dist x y := coordinate_dist_cover x y 2
  · by_contra h
    have hlt : dist x y < rim_depth_cover a l x := lt_of_not_ge h
    have hd0 := rim_depth_le_edge_cover a l x 0
    have hd1 := rim_depth_le_edge_cover a l x 1
    have hd2 := rim_depth_le_edge_cover a l x 2
    have hd3 := rim_depth_le_edge_cover a l x 3
    change rim_depth_cover a l x ≤ x 0 - a 0 at hd0
    change rim_depth_cover a l x ≤ a 0 + l - x 0 at hd1
    change rim_depth_cover a l x ≤ x 1 - a 1 at hd2
    change rim_depth_cover a l x ≤ a 1 + l - x 1 at hd3
    rcases abs_le.mp (coordinate_dist_cover x y 0) with ⟨h0lo, h0hi⟩
    rcases abs_le.mp (coordinate_dist_cover x y 1) with ⟨h1lo, h1hi⟩
    apply hy.2
    change a 0 ≤ y 0 ∧ y 0 < a 0 + l ∧ a 1 ≤ y 1 ∧ y 1 < a 1 + l
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The remaining estimate is a purely scalar finite geometric sum. -/
private theorem rim_dyadic_sum_cover (l g : ℝ) (hl : 0 < l) (hg : 0 < g)
    (J : ℕ) :
    (∑ k : Fin (J + 1) × Fin 4,
      ENNReal.ofReal
        (1225 * (34 * l / ((2 : ℝ) ^ ((k.1 : ℕ) + 1) * g) + 1))) ≤
      ENNReal.ofReal (200000 * (l / g + J + 1)) := by
  have hidentity : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, l / ((2 : ℝ) ^ (j + 1) * g)) +
        l / ((2 : ℝ) ^ N * g) = l / g := by
    intro N
    induction N with
    | zero =>
        simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hsplit :
            l / ((2 : ℝ) ^ (N + 1) * g) +
              l / ((2 : ℝ) ^ (N + 1) * g) =
                l / ((2 : ℝ) ^ N * g) := by
          have hp : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
          simp only [pow_succ]
          field_simp [hp, ne_of_gt hg] <;> ring
        linarith
  have hgeom :
      (∑ j : Fin (J + 1),
        l / ((2 : ℝ) ^ ((j : ℕ) + 1) * g)) ≤ l / g := by
    have hid := hidentity (J + 1)
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => l / ((2 : ℝ) ^ (j + 1) * g))] at hid
    have hrem : 0 ≤ l / ((2 : ℝ) ^ (J + 1) * g) := by positivity
    linarith
  have hreal_eq :
      (∑ k : Fin (J + 1) × Fin 4,
        1225 * (34 * l / ((2 : ℝ) ^ ((k.1 : ℕ) + 1) * g) + 1)) =
        166600 * (∑ j : Fin (J + 1),
          l / ((2 : ℝ) ^ ((j : ℕ) + 1) * g)) +
          4900 * ((J : ℝ) + 1) := by
    calc
      _ = ∑ j : Fin (J + 1),
          (166600 * (l / ((2 : ℝ) ^ ((j : ℕ) + 1) * g)) + 4900) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring
  have hreal :
      (∑ k : Fin (J + 1) × Fin 4,
        1225 * (34 * l / ((2 : ℝ) ^ ((k.1 : ℕ) + 1) * g) + 1)) ≤
        200000 * (l / g + J + 1) := by
    rw [hreal_eq]
    have hlg : 0 ≤ l / g := div_nonneg hl.le hg.le
    have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    nlinarith [hgeom]
  have hnonneg (k : Fin (J + 1) × Fin 4) :
      0 ≤ 1225 * (34 * l / ((2 : ℝ) ^ ((k.1 : ℕ) + 1) * g) + 1) := by
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg
    (s := Finset.univ) (fun k _ => hnonneg k)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Receivers over a square, sources below the plane and not under the square. -/
theorem IsCounting.le_rim {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (P Q : Set Space3)
    (hPQ : Apart P Q) (a : Plane) (l g : ℝ) (hl : 0 < l) (hg : 0 < g) (J : ℕ) (hJ : l ≤ 2 ^ J * g)
    (hQ : Q ⊆ slab (square a l) g (2 ^ J * g)) (hP : ∀ y ∈ P, y 2 ≤ 0 ∧ horiz y ∉ square a l) :
    n P Q ≤ ENNReal.ofReal (200000 * (l / g + J + 1)) * C₀ := by
  classical
  let I := Fin (J + 1) × Fin 4
  let w : Fin (J + 1) → ℝ := fun j => (2 : ℝ) ^ ((j : ℕ) + 1) * g
  have hw (j : Fin (J + 1)) : 0 < w j := by
    dsimp only [w]
    positivity
  let F : I → Set Space3 := fun k =>
    Q ∩ {x | w k.1 / 2 ≤ rim_radius_cover a l x ∧
      rim_radius_cover a l x ≤ w k.1 ∧ rim_edge_cover a l x k.2 ≤ w k.1}
  have hρ : Measurable (rim_radius_cover a l) :=
    (continuous_rim_radius_cover a l).measurable
  have hF (k : I) : MeasurableSet (F k) := by
    dsimp only [F]
    exact hPQ.measurable_right.inter
      ((measurableSet_le measurable_const hρ).inter
        ((measurableSet_le hρ measurable_const).inter
          (measurableSet_le
            (continuous_rim_edge_cover a l k.2).measurable measurable_const)))
  have hsub (k : I) : F k ⊆ Q := by
    intro x hx
    exact hx.1
  have hcover : Q = ⋃ k ∈ (Finset.univ : Finset I), F k := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxSlab := hQ hx
      have hxS :
          a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧ a 1 ≤ x 1 ∧ x 1 < a 1 + l :=
        hxSlab.1
      have hρlo : g ≤ rim_radius_cover a l x :=
        hxSlab.2.1.trans (le_max_left _ _)
      have hd0 := rim_depth_le_edge_cover a l x 0
      change rim_depth_cover a l x ≤ x 0 - a 0 at hd0
      have hdL : rim_depth_cover a l x ≤ l := by
        linarith [hxS.2.1]
      have hρhi : rim_radius_cover a l x ≤ (2 : ℝ) ^ J * g := by
        exact max_le hxSlab.2.2 (hdL.trans hJ)
      have hratio : 1 ≤ rim_radius_cover a l x / g := by
        apply (le_div_iff₀ hg).mpr
        simpa only [one_mul] using hρlo
      have hratiohi : rim_radius_cover a l x / g ≤ (2 : ℝ) ^ J :=
        (div_le_iff₀ hg).mpr hρhi
      rcases exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2) with
        ⟨j, hjlo, hjhi⟩
      have hjJ : j ≤ J := by
        by_contra h
        have hstep : J + 1 ≤ j := by omega
        have hp : (2 : ℝ) ^ (J + 1) ≤ 2 ^ j :=
          pow_le_pow_right₀ (by norm_num) hstep
        have hp0 : 0 < (2 : ℝ) ^ J := by positivity
        rw [pow_succ] at hp
        nlinarith [hjlo, hratiohi]
      let jj : Fin (J + 1) := ⟨j, by omega⟩
      have hupper : rim_radius_cover a l x ≤ w jj := by
        exact ((div_lt_iff₀ hg).mp hjhi).le
      have hlower : w jj / 2 ≤ rim_radius_cover a l x := by
        calc
          w jj / 2 = (2 : ℝ) ^ j * g := by
            dsimp only [w, jj]
            rw [pow_succ]
            ring
          _ ≤ rim_radius_cover a l x := (le_div_iff₀ hg).mp hjlo
      have hd : rim_depth_cover a l x ≤ w jj :=
        (le_max_right (x 2) (rim_depth_cover a l x)).trans hupper
      rcases exists_rim_edge_cover a l x (w jj) hd with ⟨e, he⟩
      exact Set.mem_iUnion.mpr
        ⟨(jj, e), Set.mem_iUnion.mpr
          ⟨Finset.mem_univ _, ⟨hx, hlower, hupper, he⟩⟩⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
      exact hsub k hx
  let b : I → Space3 := fun k =>
    ![WithLp.toLp 2 ![a 0, a 1, 0],
      WithLp.toLp 2 ![a 0 + l - w k.1, a 1, 0],
      WithLp.toLp 2 ![a 0, a 1, 0],
      WithLp.toLp 2 ![a 0, a 1 + l - w k.1, 0]] k.2
  let L : I → Fin 3 → ℝ := fun k =>
    ![![w k.1, l, w k.1], ![w k.1, l, w k.1],
      ![l, w k.1, w k.1], ![l, w k.1, w k.1]] k.2
  have hL (k : I) (i : Fin 3) : 0 ≤ L k i := by
    rcases k with ⟨j, e⟩
    fin_cases e <;> fin_cases i
    all_goals first | exact (hw j).le | exact hl.le
  have hbox (k : I) :
      ∀ x ∈ F k, ∀ i : Fin 3,
        b k i ≤ x i ∧ x i ≤ b k i + L k i := by
    intro x hx i
    have hxSlab := hQ hx.1
    have hxS :
        a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧ a 1 ≤ x 1 ∧ x 1 < a 1 + l :=
      hxSlab.1
    have hzlo : 0 ≤ x 2 := hg.le.trans hxSlab.2.1
    have hzhi : x 2 ≤ w k.1 :=
      (le_max_left (x 2) (rim_depth_cover a l x)).trans hx.2.2.1
    have hedge := hx.2.2.2
    rcases k with ⟨j, e⟩
    fin_cases e
    · change x 0 - a 0 ≤ w j at hedge
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 ≤ a 0 + w j
        exact ⟨hxS.1, by linarith⟩
      · change a 1 ≤ x 1 ∧ x 1 ≤ a 1 + l
        exact ⟨hxS.2.2.1, hxS.2.2.2.le⟩
      · change 0 ≤ x 2 ∧ x 2 ≤ 0 + w j
        exact ⟨hzlo, by simpa using hzhi⟩
    · change a 0 + l - x 0 ≤ w j at hedge
      fin_cases i
      · change a 0 + l - w j ≤ x 0 ∧
          x 0 ≤ a 0 + l - w j + w j
        exact ⟨by linarith, by linarith [hxS.2.1]⟩
      · change a 1 ≤ x 1 ∧ x 1 ≤ a 1 + l
        exact ⟨hxS.2.2.1, hxS.2.2.2.le⟩
      · change 0 ≤ x 2 ∧ x 2 ≤ 0 + w j
        exact ⟨hzlo, by simpa using hzhi⟩
    · change x 1 - a 1 ≤ w j at hedge
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 ≤ a 0 + l
        exact ⟨hxS.1, hxS.2.1.le⟩
      · change a 1 ≤ x 1 ∧ x 1 ≤ a 1 + w j
        exact ⟨hxS.2.2.1, by linarith⟩
      · change 0 ≤ x 2 ∧ x 2 ≤ 0 + w j
        exact ⟨hzlo, by simpa using hzhi⟩
    · change a 1 + l - x 1 ≤ w j at hedge
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 ≤ a 0 + l
        exact ⟨hxS.1, hxS.2.1.le⟩
      · change a 1 + l - w j ≤ x 1 ∧
          x 1 ≤ a 1 + l - w j + w j
        exact ⟨by linarith, by linarith [hxS.2.2.2]⟩
      · change 0 ≤ x 2 ∧ x 2 ≤ 0 + w j
        exact ⟨hzlo, by simpa using hzhi⟩
  have hprod (k : I) :
      (∏ i : Fin 3, (L k i / (w k.1 / 34) + 1)) =
        1225 * (34 * l / w k.1 + 1) := by
    have hw0 : w k.1 ≠ 0 := ne_of_gt (hw k.1)
    have hrw : w k.1 / (w k.1 / 34) = 34 := by
      field_simp [hw0] <;> ring
    have hrl : l / (w k.1 / 34) = 34 * l / w k.1 := by
      field_simp [hw0] <;> ring
    rcases k with ⟨j, e⟩
    fin_cases e <;>
      norm_num [L, Fin.prod_univ_three, hrw, hrl] <;> ring
  have hbound (k : I) :
      n P (F k) ≤
        ENNReal.ofReal (1225 * (34 * l / w k.1 + 1)) * C₀ := by
    have hap : Apart P (F k) :=
      apart_subset_cover hPQ hPQ.measurable_left (hF k)
        (fun _ hx => hx) (hsub k)
    have hr : 0 < w k.1 / 34 := div_pos (hw k.1) (by norm_num)
    have hfar : ∀ x ∈ F k, ∀ y ∈ P,
        17 * (w k.1 / 34) ≤ dist x y := by
      intro x hx y hy
      calc
        17 * (w k.1 / 34) = w k.1 / 2 := by ring
        _ ≤ rim_radius_cover a l x := hx.2.1
        _ ≤ dist x y := rim_radius_le_dist_cover a l x y (hP y hy)
    have hh := hn.le_of_box P (F k) hap (b k) (L k) (hL k)
      (hbox k) (w k.1 / 34) hr hfar
    simpa only [hprod k] using hh
  have hsum :
      (∑ k : I, ENNReal.ofReal (1225 * (34 * l / w k.1 + 1))) ≤
        ENNReal.ofReal (200000 * (l / g + J + 1)) := by
    simpa only [w] using rim_dyadic_sum_cover l g hl hg J
  calc
    n P Q = n P (⋃ k ∈ (Finset.univ : Finset I), F k) :=
      congrArg (n P) hcover
    _ ≤ ∑ k : I, n P (F k) :=
      counting_finset_union_cover hn P Q hPQ F hF hsub Finset.univ
    _ ≤ ∑ k : I,
        ENNReal.ofReal (1225 * (34 * l / w k.1 + 1)) * C₀ :=
      Finset.sum_le_sum (fun k _ => hbound k)
    _ = (∑ k : I, ENNReal.ofReal (1225 * (34 * l / w k.1 + 1))) * C₀ := by
      rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal (200000 * (l / g + J + 1)) * C₀ := by
      gcongr <;> exact hsum

private theorem slab_translate_cover (a : Plane) (l u v : ℝ) :
    (fun x : Space3 => x + WithLp.toLp 2 ![a 0, a 1, 0]) ''
      slab (square 0 l) u v = slab (square a l) u v := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyS :
        0 ≤ y 0 ∧ y 0 < 0 + l ∧ 0 ≤ y 1 ∧ y 1 < 0 + l :=
      hy.1
    change
      (a 0 ≤ y 0 + a 0 ∧ y 0 + a 0 < a 0 + l ∧
        a 1 ≤ y 1 + a 1 ∧ y 1 + a 1 < a 1 + l) ∧
        u ≤ y 2 + 0 ∧ y 2 + 0 ≤ v
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · linarith [hyS.1]
    · linarith [hyS.2.1]
    · linarith [hyS.2.2.1]
    · linarith [hyS.2.2.2]
    · linarith [hy.2.1]
    · linarith [hy.2.2]
  · intro hx
    have hxS :
        a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧ a 1 ≤ x 1 ∧ x 1 < a 1 + l :=
      hx.1
    refine ⟨x - WithLp.toLp 2 ![a 0, a 1, 0], ?_, sub_add_cancel _ _⟩
    change
      (0 ≤ x 0 - a 0 ∧ x 0 - a 0 < 0 + l ∧
        0 ≤ x 1 - a 1 ∧ x 1 - a 1 < 0 + l) ∧
        u ≤ x 2 - 0 ∧ x 2 - 0 ≤ v
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · linarith [hxS.1]
    · linarith [hxS.2.1]
    · linarith [hxS.2.2.1]
    · linarith [hxS.2.2.2]
    · linarith [hx.2.1]
    · linarith [hx.2.2]

private theorem slab_unit_box_cover (a : Plane) (l u v R : ℝ)
    (hl : l ≤ 1) (hv : v ≤ u + R) :
    ∀ x ∈ slab (square a l) u v, ∀ i : Fin 3,
      (WithLp.toLp 2 ![a 0, a 1, u] : Space3) i ≤ x i ∧
        x i ≤ (WithLp.toLp 2 ![a 0, a 1, u] : Space3) i +
          (![1, 1, R] : Fin 3 → ℝ) i := by
  intro x hx i
  have hxS :
      a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧ a 1 ≤ x 1 ∧ x 1 < a 1 + l :=
    hx.1
  fin_cases i
  · change a 0 ≤ x 0 ∧ x 0 ≤ a 0 + 1
    exact ⟨hxS.1, by linarith [hxS.2.1]⟩
  · change a 1 ≤ x 1 ∧ x 1 ≤ a 1 + 1
    exact ⟨hxS.2.2.1, by linarith [hxS.2.2.2]⟩
  · change u ≤ x 2 ∧ x 2 ≤ u + R
    exact ⟨hx.2.1, hx.2.2.trans hv⟩

/-- Only the part of a column near the gap counts. -/
theorem IsCounting.le_tile_add (D R : ℝ) (hD : 0 < D) (hR : D ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞), IsCounting C₀ n → ∀ (a : Plane) (l s : ℝ), 0 < l →
      l ≤ 1 → 0 < s → s ≤ D →
      n (slab (square a l) (-R) 0) (slab (square a l) s R) ≤ tile n l D s + ENNReal.ofReal K * C₀ := by
  let r : ℝ := D / 17
  have hr : 0 < r := div_pos hD (by norm_num)
  have h17 : 17 * r = D := by
    dsimp only [r]
    ring
  let L : Fin 3 → ℝ := ![1, 1, R]
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    fin_cases i
    · norm_num [L]
    · norm_num [L]
    · change 0 ≤ R
      exact hD.le.trans hR
  let B : ℝ := ∏ i : Fin 3, (L i / r + 1)
  have hB : 0 < B := by
    dsimp only [B]
    apply Finset.prod_pos
    intro i hi
    have hnonneg : 0 ≤ L i / r := div_nonneg (hL i) hr.le
    linarith
  refine ⟨B + B, add_pos hB hB, ?_⟩
  intro C₀ n hn a l s hl hl1 hs hsD
  let S : Set Plane := square a l
  let P : Set Space3 := slab S (-R) 0
  let P₀ : Set Space3 := slab S (-D) 0
  let P₁ : Set Space3 := slab S (-R) (-D)
  let Q : Set Space3 := slab S s R
  let Q₀ : Set Space3 := slab S s D
  let Q₁ : Set Space3 := slab S D R
  change n P Q ≤ tile n l D s + ENNReal.ofReal (B + B) * C₀
  have hPsplit : P = P₁ ∪ P₀ := by
    ext x
    change
      (horiz x ∈ S ∧ -R ≤ x 2 ∧ x 2 ≤ 0) ↔
        (horiz x ∈ S ∧ -R ≤ x 2 ∧ x 2 ≤ -D) ∨
          (horiz x ∈ S ∧ -D ≤ x 2 ∧ x 2 ≤ 0)
    constructor
    · intro hx
      by_cases h : x 2 ≤ -D
      · exact Or.inl ⟨hx.1, hx.2.1, h⟩
      · exact Or.inr ⟨hx.1, (not_le.mp h).le, hx.2.2⟩
    · rintro (hx | hx)
      · refine ⟨hx.1, hx.2.1, ?_⟩
        linarith [hx.2.2]
      · exact ⟨hx.1, (neg_le_neg hR).trans hx.2.1, hx.2.2⟩
  have hQsplit : Q = Q₀ ∪ Q₁ := by
    ext x
    change
      (horiz x ∈ S ∧ s ≤ x 2 ∧ x 2 ≤ R) ↔
        (horiz x ∈ S ∧ s ≤ x 2 ∧ x 2 ≤ D) ∨
          (horiz x ∈ S ∧ D ≤ x 2 ∧ x 2 ≤ R)
    constructor
    · intro hx
      by_cases h : x 2 ≤ D
      · exact Or.inl ⟨hx.1, hx.2.1, h⟩
      · exact Or.inr ⟨hx.1, (not_le.mp h).le, hx.2.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.1, hx.2.2.trans hR⟩
      · exact ⟨hx.1, hsD.trans hx.2.1, hx.2.2⟩
  have hPQ₀ : Apart P Q₀ := apart_slab a l R D s hs
  have hPQ₁ : Apart P Q₁ := apart_slab a l R R D hD
  have hP₀Q₀ : Apart P₀ Q₀ := apart_slab a l D D s hs
  have hP₁Q₀ : Apart P₁ Q₀ := by
    refine apart_subset_cover hPQ₀
      (measurableSet_slab (measurableSet_square a l) (-R) (-D))
      hPQ₀.measurable_right ?_ (fun _ hx => hx)
    intro x hx
    rw [hPsplit]
    exact Or.inl hx
  have hb₁ : n P₁ Q₀ ≤ ENNReal.ofReal B * C₀ := by
    refine hn.le_of_box P₁ Q₀ hP₁Q₀
      (WithLp.toLp 2 ![a 0, a 1, s]) L hL ?_ r hr ?_
    · exact slab_unit_box_cover a l s D R hl1 (by linarith)
    · intro x hx y hy
      have hx2 : s ≤ x 2 := hx.2.1
      have hy2 : y 2 ≤ -D := hy.2.2
      calc
        17 * r = D := h17
        _ ≤ x 2 - y 2 := by linarith
        _ ≤ |x 2 - y 2| := le_abs_self _
        _ ≤ dist x y := coordinate_dist_cover x y 2
  have hb₂ : n P Q₁ ≤ ENNReal.ofReal B * C₀ := by
    refine hn.le_of_box P Q₁ hPQ₁
      (WithLp.toLp 2 ![a 0, a 1, D]) L hL ?_ r hr ?_
    · exact slab_unit_box_cover a l D R R hl1 (by linarith)
    · intro x hx y hy
      have hx2 : D ≤ x 2 := hx.2.1
      have hy2 : y 2 ≤ 0 := hy.2.2
      calc
        17 * r = D := h17
        _ ≤ x 2 - y 2 := by linarith
        _ ≤ |x 2 - y 2| := le_abs_self _
        _ ≤ dist x y := coordinate_dist_cover x y 2
  have hnear : n P₀ Q₀ = tile n l D s := by
    change
      n (slab (square a l) (-D) 0) (slab (square a l) s D) =
        n (slab (square (0 : Plane) l) (-D) 0)
          (slab (square (0 : Plane) l) s D)
    have ht := hn.translate
      (WithLp.toLp 2 ![a 0, a 1, 0])
      (slab (square (0 : Plane) l) (-D) 0)
      (slab (square (0 : Plane) l) s D)
      (apart_slab (0 : Plane) l D D s hs)
    simpa only [slab_translate_cover] using ht
  calc
    n P Q ≤ n P Q₀ + n P Q₁ := by
      rw [hQsplit]
      exact hn.union_right P Q₀ Q₁ hPQ₀ hPQ₁
    _ ≤ (n P₁ Q₀ + n P₀ Q₀) + n P Q₁ := by
      have hu : n P Q₀ ≤ n P₁ Q₀ + n P₀ Q₀ := by
        rw [hPsplit]
        exact hn.union_left P₁ P₀ Q₀ hP₁Q₀ hP₀Q₀
      exact add_le_add hu le_rfl
    _ ≤ (ENNReal.ofReal B * C₀ + tile n l D s) + ENNReal.ofReal B * C₀ :=
      add_le_add (add_le_add hb₁ (le_of_eq hnear)) hb₂
    _ = tile n l D s + ENNReal.ofReal (B + B) * C₀ := by
      rw [ENNReal.ofReal_add hB.le hB.le, add_mul]
      ac_rfl

/-- The tile is a decreasing function of the gap. -/
theorem IsCounting.tile_antitoneOn {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (l D : ℝ) :
    AntitoneOn (tile n l D) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  unfold tile
  refine hn.mono _ _ _ _
    (measurableSet_slab (measurableSet_square (0 : Plane) l) (-D) 0)
    (measurableSet_slab (measurableSet_square (0 : Plane) l) s₂ D)
    (apart_slab (0 : Plane) l D D s₁ hs₁)
    (fun _ hx => hx) ?_
  intro x hx
  exact ⟨hx.1, hle.trans hx.2.1, hx.2.2⟩

end MaxwellCapacity
