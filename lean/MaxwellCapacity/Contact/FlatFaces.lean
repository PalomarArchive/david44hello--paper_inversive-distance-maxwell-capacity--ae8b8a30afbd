/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.Cover

/-! Counting between two flat parallel faces: a bound from above by layers of doubling height, and a bound from below by pairs of
small balls that face each other. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

private theorem abs_coord_sub_le (x y : Space3) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i)

private theorem Apart.of_subset {P Q P' Q' : Set Space3} (h : Apart P Q) (hP : MeasurableSet P') (hQ : MeasurableSet Q')
    (h1 : P' ⊆ P) (h2 : Q' ⊆ Q) : Apart P' Q' := by
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  exact ⟨hP, hQ, h.bounded_left.subset h1, h.bounded_right.subset h2, ρ, hρ, fun x hx y hy => hd x (h1 hx) y (h2 hy)⟩

/-! ## From above -/

/-- One layer: receivers between the heights `s` and `2 s`. -/
private theorem layer_le {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (l D s : ℝ) (hl : 0 < l)
    (hs : 0 < s) : n (slab (square 0 l) (-D) 0) (slab (square 0 l) s (2 * s)) ≤
      ENNReal.ofReal (18 * (578 * (l / s) ^ 2 + 2)) * C₀ := by
  have h1 := hn.le_of_box _ _ (apart_slab 0 l D (2 * s) s hs) (EuclideanSpace.single 2 s) ![l, l, s]
    (by intro i; fin_cases i <;> simp [hl.le, hs.le])
    (by
      intro x hx i
      have hx1 : (0 : Plane) 0 ≤ x 0 ∧ x 0 < (0 : Plane) 0 + l ∧ (0 : Plane) 1 ≤ x 1 ∧ x 1 < (0 : Plane) 1 + l := hx.1
      have hx2 : s ≤ x 2 ∧ x 2 ≤ 2 * s := hx.2
      simp only [PiLp.zero_apply, zero_add] at hx1
      fin_cases i
      · simpa using ⟨hx1.1, hx1.2.1.le⟩
      · simpa using ⟨hx1.2.2.1, hx1.2.2.2.le⟩
      · simpa using ⟨hx2.1, by linarith [hx2.2]⟩)
    (s / 17) (by positivity)
    (by
      intro x hx y hy
      have hx2 : s ≤ x 2 := hx.2.1
      have hy2 : y 2 ≤ 0 := hy.2.2
      have h2 := (le_abs_self _).trans (abs_coord_sub_le x y 2)
      linarith)
  refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h3 : l / (s / 17) = 17 * (l / s) := by field_simp
  have h4 : s / (s / 17) = 17 := by field_simp
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val, h3, h4]
  nlinarith [sq_nonneg (17 * (l / s) - 1)]

/-- Receivers up to the height `2 ^ m g`. -/
private theorem layers_le {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (l D g : ℝ) (hl : 0 < l)
    (hg : 0 < g) (m : ℕ) : n (slab (square 0 l) (-D) 0) (slab (square 0 l) g (2 ^ (m + 1) * g)) ≤
      ENNReal.ofReal (18 * (772 * (l / g) ^ 2 * (1 - (1 / 4) ^ (m + 1)) + 2 * (m + 1))) * C₀ := by
  induction m with
  | zero =>
      have h1 := layer_le hn l D g hl hg
      rw [zero_add, pow_one]
      refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have := sq_nonneg (l / g)
      norm_num
      linarith
  | succ m ih =>
      have hs : 0 < 2 ^ (m + 1) * g := by positivity
      have hS : MeasurableSet (square (0 : Plane) l) := measurableSet_square 0 l
      have hgs : g ≤ 2 ^ (m + 1) * g := le_mul_of_one_le_left hg.le (one_le_pow₀ one_le_two)
      have h1 := layer_le hn l D _ hl hs
      have hsub : slab (square 0 l) g (2 ^ (m + 1 + 1) * g) ⊆
          slab (square 0 l) g (2 ^ (m + 1) * g) ∪ slab (square 0 l) (2 ^ (m + 1) * g) (2 * (2 ^ (m + 1) * g)) := by
        intro x hx
        have h2 : 2 ^ (m + 1 + 1) * g = 2 * (2 ^ (m + 1) * g) := by ring
        rcases le_total (x 2) (2 ^ (m + 1) * g) with h3 | h3
        · exact Or.inl ⟨hx.1, hx.2.1, h3⟩
        · exact Or.inr ⟨hx.1, h3, h2 ▸ hx.2.2⟩
      have hA1 := apart_slab 0 l D (2 ^ (m + 1) * g) g hg
      have hA2 := apart_slab 0 l D (2 * (2 ^ (m + 1) * g)) (2 ^ (m + 1) * g) hs
      have hA : Apart (slab (square 0 l) (-D) 0) (slab (square 0 l) g (2 ^ (m + 1) * g) ∪
          slab (square 0 l) (2 ^ (m + 1) * g) (2 * (2 ^ (m + 1) * g))) := by
        refine (apart_slab 0 l D (2 * (2 ^ (m + 1) * g)) g hg).of_subset hA1.measurable_left
          (hA1.measurable_right.union hA2.measurable_right) subset_rfl ?_
        rintro x (hx | hx)
        · exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
        · exact ⟨hx.1, hgs.trans hx.2.1, hx.2.2⟩
      refine (hn.mono _ _ _ _ hA1.measurable_left (measurableSet_slab hS _ _) hA subset_rfl hsub).trans ?_
      refine (hn.union_right _ _ _ hA1 hA2).trans ((add_le_add ih h1).trans ?_)
      have hp : (0 : ℝ) < (1 / 4) ^ (m + 1) := by positivity
      have hp1 : ((1 : ℝ) / 4) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hq := sq_nonneg (l / g)
      rw [← add_mul, ← ENNReal.ofReal_add (by
        have : 0 ≤ 772 * (l / g) ^ 2 * (1 - (1 / 4) ^ (m + 1)) := mul_nonneg (by positivity) (by linarith)
        positivity) (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h5 : (l / (2 ^ (m + 1) * g)) ^ 2 = (l / g) ^ 2 * (1 / 4) ^ (m + 1) := by
        rw [one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1), pow_mul]
        field_simp
      have h6 : ((1 : ℝ) / 4) ^ (m + 1 + 1) = (1 / 4) ^ (m + 1) / 4 := by ring
      rw [h5, h6]
      push_cast
      nlinarith [mul_nonneg hq hp.le]

/-- **Flat faces from above:** at most `10⁶ l² / g²` for every small gap. -/
theorem IsCounting.flat_le {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting 40 n) (l D : ℝ) (hl : 0 < l) (hD : 0 < D)
    (g : ℝ) (hg : 0 < g) (hsmall : 1440 * (2 * g ^ 2 + D * g) ≤ 444160 * l ^ 2) :
    n (slab (square 0 l) (-D) 0) (slab (square 0 l) g (g + D)) ≤ ENNReal.ofReal (1000000 * l ^ 2 / g ^ 2) := by
  have hDg : 0 < D / g := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = ⌈1 + D / g⌉₊ := by
    have : 0 < ⌈1 + D / g⌉₊ := Nat.ceil_pos.2 (by linarith)
    exact ⟨⌈1 + D / g⌉₊ - 1, by omega⟩
  have hm1 : 1 + D / g ≤ (m : ℝ) + 1 := by
    have := Nat.le_ceil (1 + D / g)
    rw [← hm] at this
    exact_mod_cast this
  have hm2 : (m : ℝ) + 1 ≤ 2 + D / g := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1 + D / g by linarith)).le
    rw [← hm] at this
    push_cast at this
    linarith
  have hm3 : (m : ℝ) + 1 ≤ 2 ^ (m + 1) := by
    have := (Nat.lt_two_pow_self (n := m + 1)).le
    exact_mod_cast this
  have htop : g + D ≤ 2 ^ (m + 1) * g := by
    have h1 : g + D = (1 + D / g) * g := by field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hm1.trans hm3) hg.le
  have hA := apart_slab 0 l D (2 ^ (m + 1) * g) g hg
  refine (hn.mono _ _ _ _ hA.measurable_left (measurableSet_slab (measurableSet_square 0 l) _ _) hA subset_rfl
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans htop⟩).trans ((layers_le hn l D g hl hg m).trans ?_)
  rw [show ((40 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 40 by simp, ← ENNReal.ofReal_mul' (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : (0 : ℝ) < (1 / 4) ^ (m + 1) := by positivity
  have hq := sq_nonneg (l / g)
  have h1 : 1440 * ((m : ℝ) + 1) ≤ 444160 * (l / g) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hm2 (by norm_num)).trans ?_
    have h2 : 1440 * (2 + D / g) = 1440 * (2 * g ^ 2 + D * g) / g ^ 2 := by field_simp
    rw [h2, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsmall (by positivity)
  have h3 : 1000000 * l ^ 2 / g ^ 2 = 1000000 * (l / g) ^ 2 := by ring
  rw [h3]
  nlinarith [mul_nonneg hq hp.le]

/-! ## From below -/

private theorem mem_ball_coord {c x : Space3} {r : ℝ} (h : x ∈ Metric.closedBall c r) (i : Fin 3) :
    c i - r ≤ x i ∧ x i ≤ c i + r := by
  have h1 := abs_le.1 ((abs_coord_sub_le x c i).trans (Metric.mem_closedBall.1 h))
  constructor <;> linarith [h1.1, h1.2]

/-- The center number `i` of the grid at height `u`. -/
private noncomputable def gridCenter (r u : ℝ) {m : ℕ} (i : Fin m × Fin m) : Space3 :=
  !₂[(4 * ((i.1 : ℕ) : ℝ) + 2) * r, (4 * ((i.2 : ℕ) : ℝ) + 2) * r, u]

/-- Balls with different numbers have the horizontal distance `2 r`, at any heights. -/
private theorem grid_apart (r u v : ℝ) (hr : 0 < r) {m : ℕ} (i j : Fin m × Fin m) (hij : i ≠ j) (x y : Space3)
    (hx : x ∈ Metric.closedBall (gridCenter r u i) r) (hy : y ∈ Metric.closedBall (gridCenter r v j) r) : 2 * r ≤ dist x y := by
  have hnat : ∀ p q : ℕ, p ≠ q → 4 * r ≤ |(4 * (p : ℝ) + 2) * r - (4 * (q : ℝ) + 2) * r| := by
    intro p q hpq
    have h1 : (1 : ℝ) ≤ |(p : ℝ) - q| := by
      have h2 : (1 : ℤ) ≤ |(p : ℤ) - q| := Int.one_le_abs (by omega)
      exact_mod_cast h2
    have h3 : (4 * (p : ℝ) + 2) * r - (4 * (q : ℝ) + 2) * r = 4 * r * ((p : ℝ) - q) := by ring
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 4 * r)]
    nlinarith
  have hcase : ∀ k : Fin 3, 4 * r ≤ |gridCenter r u i k - gridCenter r v j k| → 2 * r ≤ dist x y := by
    intro k hk
    have h1 := mem_ball_coord hx k
    have h2 := mem_ball_coord hy k
    refine le_trans ?_ (abs_coord_sub_le x y k)
    rcases le_abs.1 hk with h3 | h3
    · exact le_abs.2 (Or.inl (by linarith [h1.1, h2.2]))
    · exact le_abs.2 (Or.inr (by linarith [h1.2, h2.1]))
  by_cases h1 : i.1 = j.1
  · have h2 : i.2 ≠ j.2 := fun h => hij (Prod.ext h1 h)
    refine hcase 1 ?_
    simpa [gridCenter] using hnat i.2 j.2 (fun h => h2 (Fin.ext h))
  · refine hcase 0 ?_
    simpa [gridCenter] using hnat i.1 j.1 (fun h => h1 (Fin.ext h))

private theorem grid_ball_subset (l r u : ℝ) (hr : 0 < r) (m : ℕ) (hm : 4 * m * r = l) (i : Fin m × Fin m) :
    Metric.closedBall (gridCenter r u i) r ⊆ slab (square 0 l) (u - r) (u + r) := by
  intro x hx
  have hnat : ∀ p : Fin m, 0 ≤ (4 * ((p : ℕ) : ℝ) + 2) * r - r ∧ (4 * ((p : ℕ) : ℝ) + 2) * r + r < l := by
    intro p
    have h1 : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.2
    have h2 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have h0 : (4 * ((i.1 : ℕ) : ℝ) + 2) * r - r ≤ x 0 ∧ x 0 ≤ (4 * ((i.1 : ℕ) : ℝ) + 2) * r + r := mem_ball_coord hx 0
  have h1 : (4 * ((i.2 : ℕ) : ℝ) + 2) * r - r ≤ x 1 ∧ x 1 ≤ (4 * ((i.2 : ℕ) : ℝ) + 2) * r + r := mem_ball_coord hx 1
  have h2 : u - r ≤ x 2 ∧ x 2 ≤ u + r := mem_ball_coord hx 2
  refine ⟨?_, h2⟩
  change (0 : ℝ) ≤ x 0 ∧ x 0 < 0 + l ∧ (0 : ℝ) ≤ x 1 ∧ x 1 < 0 + l
  rw [zero_add]
  exact ⟨(hnat i.1).1.trans h0.1, h0.2.trans_lt (hnat i.1).2, (hnat i.2).1.trans h1.1, h1.2.trans_lt (hnat i.2).2⟩

/-- **Flat faces from below:** `m²` pairs of balls of radius `r` that face each other at the gap `g` count, up to a constant for
each pair. -/
theorem IsCounting.le_flat {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting 40 n) (l D g r : ℝ) (hg : 0 < g) (hr : 0 < r)
    (m : ℕ) (hm : 4 * m * r = l) (hrD : 2 * r ≤ D) (w : ℝ) (hw : ∀ ca cb : Space3, dist ca cb = r + r + g →
      n (Metric.closedBall ca r) (Metric.closedBall cb r) = ENNReal.ofReal w) :
    ENNReal.ofReal ((m : ℝ) ^ 2 * w) ≤
      n (slab (square 0 l) (-D) 0) (slab (square 0 l) g (g + D)) + ENNReal.ofReal ((m : ℝ) ^ 2 * 233280) := by
  classical
  let P : Fin m × Fin m → Set Space3 := fun i => Metric.closedBall (gridCenter r (-r) i) r
  let Q : Fin m × Fin m → Set Space3 := fun i => Metric.closedBall (gridCenter r (g + r) i) r
  have hPm : ∀ i, MeasurableSet (P i) := fun i => Metric.isClosed_closedBall.measurableSet
  have hQm : ∀ i, MeasurableSet (Q i) := fun i => Metric.isClosed_closedBall.measurableSet
  have hA := apart_slab 0 l D (g + D) g hg
  have hPs : ∀ i, P i ⊆ slab (square 0 l) (-D) 0 := fun i x hx => by
    have h1 := grid_ball_subset l r (-r) hr m hm i hx
    exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  have hQs : ∀ i, Q i ⊆ slab (square 0 l) g (g + D) := fun i x hx => by
    have h1 := grid_ball_subset l r (g + r) hr m hm i hx
    exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  have hdisj : ∀ u : ℝ, ∀ i j : Fin m × Fin m, i ≠ j →
      Disjoint (Metric.closedBall (gridCenter r u i) r) (Metric.closedBall (gridCenter r u j) r) := by
    intro u i j hij
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h1 := grid_apart r u u hr i j hij x x hx hy
    rw [dist_self] at h1
    linarith
  have hU : Apart (⋃ i, P i) (⋃ i, Q i) := hA.of_subset (MeasurableSet.iUnion hPm) (MeasurableSet.iUnion hQm)
    (Set.iUnion_subset hPs) (Set.iUnion_subset hQs)
  have h1 := hn.blocks _ P Q hPm hQm (hdisj _) (hdisj _) hU
  have hdiag : ∀ i, n (P i) (Q i) = ENNReal.ofReal w := by
    intro i
    refine hw _ _ ?_
    have h2 : gridCenter r (-r) i - gridCenter r (g + r) i = EuclideanSpace.single 2 (-(r + r + g)) := by
      ext k
      fin_cases k <;> simp [gridCenter]
      ring
    rw [dist_eq_norm, h2, PiLp.norm_single, norm_neg, Real.norm_of_nonneg (by linarith)]
  have hcross : ∀ i, n (⋃ j, ⋃ (_ : j ≠ i), P j) (Q i) ≤ ENNReal.ofReal 233280 := by
    intro i
    have hsub : (⋃ j, ⋃ (_ : j ≠ i), P j) ⊆ ⋃ j, P j := Set.iUnion_mono fun j => Set.iUnion_subset fun _ => subset_rfl
    have hA' : Apart (⋃ j, ⋃ (_ : j ≠ i), P j) (Q i) := hU.of_subset
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hPm j) (hQm i) hsub (Set.subset_iUnion Q i)
    have h3 := hn.le_of_box _ _ hA' (WithLp.toLp 2 fun k => gridCenter r (g + r) i k - r) (fun _ => 2 * r) (fun _ => by positivity)
      (fun x hx k => by
        have h4 := mem_ball_coord hx k
        exact ⟨h4.1, by simpa using (by linarith [h4.2] : x k ≤ gridCenter r (g + r) i k - r + 2 * r)⟩)
      (2 * r / 17) (by positivity)
      (fun x hx y hy => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
        obtain ⟨hji, hyj⟩ := Set.mem_iUnion.1 hj
        have h4 := grid_apart r (g + r) (-r) hr i j (Ne.symm hji) x y hx hyj
        linarith)
    refine h3.trans (le_of_eq ?_)
    have h5 : 2 * r / (2 * r / 17) = 17 := by field_simp
    rw [show ((40 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 40 by simp, ← ENNReal.ofReal_mul' (by norm_num)]
    congr 1
    simp only [h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcard : ∀ v : ℝ, ∑ _i : Fin m × Fin m, ENNReal.ofReal v = ENNReal.ofReal ((m : ℝ) ^ 2 * v) := by
    intro v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, sq]
  rw [← hcard, ← hcard]
  calc ∑ _i : Fin m × Fin m, ENNReal.ofReal w = ∑ i, n (P i) (Q i) := Finset.sum_congr rfl fun i _ => (hdiag i).symm
    _ ≤ _ := h1
    _ ≤ _ := add_le_add (hn.mono _ _ _ _ hU.measurable_left hU.measurable_right hA (Set.iUnion_subset hPs) (Set.iUnion_subset hQs))
        (Finset.sum_le_sum fun i _ => hcross i)

end MaxwellCapacity
