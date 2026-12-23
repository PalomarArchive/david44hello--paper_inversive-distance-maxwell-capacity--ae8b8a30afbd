/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.Cover

/-! A pair of facing columns lies between two flat tiles. -/

@[expose] public noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

private theorem column_horiz_add (x y : Space3) :
    horiz (x + y) = horiz x + horiz y := by
  ext i
  fin_cases i <;> simp [horiz, PiLp.add_apply]

private theorem mem_square_add_iff (a z b : Plane) (l : ℝ) :
    z + b ∈ square (a + b) l ↔ z ∈ square a l := by
  simp only [square, Set.mem_setOf_eq, PiLp.add_apply]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem image_square_add (a b : Plane) (l : ℝ) :
    (fun z : Plane => z + b) '' square a l = square (a + b) l := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_square_add_iff a y b l).2 hy
  · intro hz
    refine ⟨z - b, ?_, sub_add_cancel z b⟩
    apply (mem_square_add_iff a (z - b) b l).1
    simpa only [sub_add_cancel] using hz

private theorem image_slab_add (S : Set Plane) (u w : ℝ) (v : Space3) :
    (fun x : Space3 => x + v) '' slab S u w =
      slab ((fun z : Plane => z + horiz v) '' S) (u + v 2) (w + v 2) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨hyS, hyu, hyw⟩
    change
      horiz (y + v) ∈ (fun z : Plane => z + horiz v) '' S ∧
        u + v 2 ≤ (y + v) 2 ∧ (y + v) 2 ≤ w + v 2
    rw [column_horiz_add]
    refine ⟨⟨horiz y, hyS, rfl⟩, ?_, ?_⟩
    · change u + v 2 ≤ y 2 + v 2
      linarith
    · change y 2 + v 2 ≤ w + v 2
      linarith
  · intro hx
    change
      horiz x ∈ (fun z : Plane => z + horiz v) '' S ∧
        u + v 2 ≤ x 2 ∧ x 2 ≤ w + v 2 at hx
    rcases hx with ⟨⟨z, hz, hzx⟩, hlo, hhi⟩
    refine ⟨x - v, ?_, sub_add_cancel x v⟩
    have hh : horiz (x - v) + horiz v = z + horiz v := by
      calc
        horiz (x - v) + horiz v = horiz ((x - v) + v) :=
          (column_horiz_add (x - v) v).symm
        _ = horiz x := by rw [sub_add_cancel]
        _ = z + horiz v := hzx.symm
    have hmem : horiz (x - v) ∈ S := by
      rw [add_right_cancel hh]
      exact hz
    have hc : (x - v) 2 + v 2 = x 2 := by
      have heq := congrArg (fun y : Space3 => y 2) (sub_add_cancel x v)
      simpa only [PiLp.add_apply] using heq
    change horiz (x - v) ∈ S ∧ u ≤ (x - v) 2 ∧ (x - v) 2 ≤ w
    exact ⟨hmem, by linarith, by linarith⟩

private theorem image_slab_square_add
    (a : Plane) (l u w : ℝ) (v : Space3) :
    (fun x : Space3 => x + v) '' slab (square a l) u w =
      slab (square (a + horiz v) l) (u + v 2) (w + v 2) := by
  rw [image_slab_add, image_square_add]

private theorem measurableSet_image_add {S : Set Space3}
    (hS : MeasurableSet S) (v : Space3) :
    MeasurableSet ((fun x : Space3 => x + v) '' S) := by
  have hpre :
      (fun x : Space3 => x + v) '' S =
        (fun x : Space3 => x - v) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + v - v ∈ S
      simpa using hy
    · intro hx
      exact ⟨x - v, hx, sub_add_cancel x v⟩
  rw [hpre]
  exact hS.preimage (continuous_id.sub continuous_const).measurable

private theorem bounded_image_add {S : Set Space3}
    (hS : Bornology.IsBounded S) (v : Space3) :
    Bornology.IsBounded ((fun x : Space3 => x + v) '' S) := by
  obtain ⟨M, hM⟩ := hS.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨M + ‖v‖, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  calc
    ‖y + v‖ ≤ ‖y‖ + ‖v‖ := norm_add_le y v
    _ ≤ M + ‖v‖ := by linarith [hM y hy]

private theorem column_coord_abs_le_norm {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hs : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg (x i)) (norm_nonneg x)).mp
  simpa only [sq_abs] using hs

private theorem column_plane_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [Fin.sum_univ_succ] using EuclideanSpace.real_norm_sq_eq x

private theorem column_space_norm_sq (x : Space3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  simpa [Fin.sum_univ_succ, add_assoc] using EuclideanSpace.real_norm_sq_eq x

private theorem column_plane_norm_le_abs (x : Plane) :
    ‖x‖ ≤ |x 0| + |x 1| := by
  apply (sq_le_sq₀ (norm_nonneg x)
    (add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)))).mp
  nlinarith [column_plane_norm_sq x, sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

private theorem column_space_norm_le_horiz_add (x : Space3) :
    ‖x‖ ≤ ‖horiz x‖ + |x 2| := by
  have hh := column_plane_norm_sq (horiz x)
  change ‖horiz x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 at hh
  apply (sq_le_sq₀ (norm_nonneg x)
    (add_nonneg (norm_nonneg (horiz x)) (abs_nonneg (x 2)))).mp
  nlinarith [column_space_norm_sq x, sq_abs (x 2),
    mul_nonneg (norm_nonneg (horiz x)) (abs_nonneg (x 2))]

private theorem column_square_norm_sub_le
    (a : Plane) (l : ℝ) {x y : Plane}
    (hx : x ∈ square a l) (hy : y ∈ square a l) :
    ‖x - y‖ ≤ 2 * l := by
  change a 0 ≤ x 0 ∧ x 0 < a 0 + l ∧
    a 1 ≤ x 1 ∧ x 1 < a 1 + l at hx
  change a 0 ≤ y 0 ∧ y 0 < a 0 + l ∧
    a 1 ≤ y 1 ∧ y 1 < a 1 + l at hy
  rcases hx with ⟨hx₀, hx₁, hx₂, hx₃⟩
  rcases hy with ⟨hy₀, hy₁, hy₂, hy₃⟩
  have h₀ : |(x - y) 0| ≤ l := by
    change |x 0 - y 0| ≤ l
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ : |(x - y) 1| ≤ l := by
    change |x 1 - y 1| ≤ l
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    ‖x - y‖ ≤ |(x - y) 0| + |(x - y) 1| :=
      column_plane_norm_le_abs (x - y)
    _ ≤ 2 * l := by linarith

private def column_quad_coeff (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, |F i j|

private theorem column_quad_coeff_nonneg
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ column_quad_coeff F := by
  unfold column_quad_coeff
  exact Finset.sum_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (F i j)))

private theorem column_quad_abs_le
    (F : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    |quad F x| ≤ column_quad_coeff F * ‖x‖ ^ 2 := by
  unfold quad column_quad_coeff
  calc
    |∑ i, ∑ j, F i j * x i * x j| ≤
        ∑ i, |∑ j, F i j * x i * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |F i j| * ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        |∑ j, F i j * x i * x j| ≤
            ∑ j, |F i j * x i * x j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |F i j| * ‖x‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_mul]
          calc
            |F i j| * |x i| * |x j| ≤
                |F i j| * ‖x‖ * |x j| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (column_coord_abs_le_norm x i) (abs_nonneg (F i j)))
                (abs_nonneg (x j))
            _ ≤ |F i j| * ‖x‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_left
                (column_coord_abs_le_norm x j)
                (mul_nonneg (abs_nonneg (F i j)) (norm_nonneg x))
            _ = |F i j| * ‖x‖ ^ 2 := by ring
    _ = (∑ i, ∑ j, |F i j|) * ‖x‖ ^ 2 := by
      simp only [Finset.sum_mul]

private theorem column_quad_add
    (F Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    quad (F + Q) x = quad F x + quad Q x := by
  change (∑ i, ∑ j, (F i j + Q i j) * x i * x j) =
    (∑ i, ∑ j, F i j * x i * x j) +
      (∑ i, ∑ j, Q i j * x i * x j)
  simp only [add_mul, Finset.sum_add_distrib]

private theorem column_quad_sub_abs_le
    (F : Matrix (Fin 2) (Fin 2) ℝ) (x y : Plane) :
    |quad F y - quad F x| ≤
      column_quad_coeff F * ‖y - x‖ * (‖x‖ + ‖y‖) := by
  have hentry (i j : Fin 2) :
      |F i j * y i * y j - F i j * x i * x j| ≤
        |F i j| * ‖y - x‖ * (‖x‖ + ‖y‖) := by
    have hprod :
        |(y i - x i) * y j + x i * (y j - x j)| ≤
          ‖y - x‖ * ‖y‖ + ‖x‖ * ‖y - x‖ := by
      calc
        |(y i - x i) * y j + x i * (y j - x j)| ≤
            |(y i - x i) * y j| + |x i * (y j - x j)| :=
          abs_add_le _ _
        _ = |(y - x) i| * |y j| + |x i| * |(y - x) j| := by
          rw [abs_mul, abs_mul]
          rfl
        _ ≤ ‖y - x‖ * ‖y‖ + ‖x‖ * ‖y - x‖ :=
          add_le_add
            (mul_le_mul
              (column_coord_abs_le_norm (y - x) i)
              (column_coord_abs_le_norm y j)
              (abs_nonneg (y j)) (norm_nonneg (y - x)))
            (mul_le_mul
              (column_coord_abs_le_norm x i)
              (column_coord_abs_le_norm (y - x) j)
              (abs_nonneg ((y - x) j)) (norm_nonneg x))
    calc
      |F i j * y i * y j - F i j * x i * x j| =
          |F i j| * |(y i - x i) * y j + x i * (y j - x j)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ |F i j| * (‖y - x‖ * ‖y‖ + ‖x‖ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg (F i j))
      _ = |F i j| * ‖y - x‖ * (‖x‖ + ‖y‖) := by ring
  unfold quad
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, ((∑ j, F i j * y i * y j) -
        (∑ j, F i j * x i * x j))| ≤
        ∑ i, |(∑ j, F i j * y i * y j) -
          (∑ j, F i j * x i * x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |F i j| * ‖y - x‖ * (‖x‖ + ‖y‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j hj => hentry i j))
    _ = column_quad_coeff F * ‖y - x‖ * (‖x‖ + ‖y‖) := by
      unfold column_quad_coeff
      simp only [Finset.sum_mul]

private theorem column_sqrt_lt {g b : ℝ}
    (hg : 0 ≤ g) (hb : 0 < b) (hgb : g < b ^ 2) :
    √g < b := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg g) hb.le).mp
  simpa only [Real.sq_sqrt hg] using hgb

private theorem contact_apart_raised
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) {g : ℝ} (hg : 0 < g) :
    Apart A (raised B g) := by
  let v : Space3 := g • EuclideanSpace.single 2 1
  have hv : v 2 = g := by
    simp [v, PiLp.smul_apply]
  refine
    { measurable_left := h.measurable_left
      measurable_right := measurableSet_image_add h.measurable_right v
      bounded_left := h.bounded_left
      bounded_right := bounded_image_add h.bounded_right v
      dist_pos := ?_ }
  refine ⟨g, hg, ?_⟩
  intro x hx y hy
  change y ∈ (fun z : Space3 => z + v) '' B at hy
  rcases hy with ⟨z, hz, rfl⟩
  have hxy : g ≤ (z + v : Space3) 2 - x 2 := by
    change g ≤ z 2 + v 2 - x 2
    rw [hv]
    linarith [h.below x hx, h.above z hz]
  have hc :=
    column_coord_abs_le_norm (x - (z + v)) (2 : Fin 3)
  change
    |x 2 - (z + v : Space3) 2| ≤ ‖x - (z + v)‖ at hc
  rw [dist_eq_norm]
  linarith [neg_le_abs (x 2 - (z + v : Space3) 2)]

private theorem column_apart_of_apart
    {P T : Set Space3} (hPT : Apart P T)
    {S : Set Plane} (hS : MeasurableSet S) :
    Apart (P ∩ column S) (T ∩ column S) := by
  refine
    { measurable_left := hPT.measurable_left.inter (measurableSet_column hS)
      measurable_right := hPT.measurable_right.inter (measurableSet_column hS)
      bounded_left := hPT.bounded_left.subset Set.inter_subset_left
      bounded_right := hPT.bounded_right.subset Set.inter_subset_left
      dist_pos := ?_ }
  obtain ⟨ρ, hρ, hd⟩ := hPT.dist_pos
  exact ⟨ρ, hρ, fun x hx y hy => hd x hx.1 y hy.1⟩

private theorem contact_quad_nonneg
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) (x : Plane) :
    0 ≤ quad (F + Q) x := by
  obtain ⟨c, hc, hquad⟩ := h.posDef
  exact le_trans
    (mul_nonneg (le_of_lt hc) (sq_nonneg ‖x‖))
    (hquad x)

/-- Geometric data sufficient to compare a pair of sets with two flat tiles.
The upper comparison translates the bodies; the lower comparison translates
the canonical tile. -/
private def ColumnTileSandwich
    (P T : Set Space3) (a : Plane) (l D H s t : ℝ) : Prop :=
  Apart P T ∧
    (∃ v : Space3,
      (fun x : Space3 => x + v) '' P ⊆ slab (square a l) (-H) 0 ∧
      (fun x : Space3 => x + v) '' T ⊆ slab (square a l) s H) ∧
    (∃ v : Space3,
      (fun x : Space3 => x + v) '' (slab (square 0 l) (-D) 0) ⊆ P ∧
      (fun x : Space3 => x + v) '' (slab (square 0 l) t D) ⊆ T)

/-- The inclusions in a sandwich, separated from positive distance. -/
private def ColumnTileSlabInclusions
    (P T : Set Space3) (a : Plane) (l D H s t : ℝ) : Prop :=
  (∃ v : Space3,
    (fun x : Space3 => x + v) '' P ⊆ slab (square a l) (-H) 0 ∧
    (fun x : Space3 => x + v) '' T ⊆ slab (square a l) s H) ∧
  (∃ v : Space3,
    (fun x : Space3 => x + v) '' (slab (square 0 l) (-D) 0) ⊆ P ∧
    (fun x : Space3 => x + v) '' (slab (square 0 l) t D) ⊆ T)

private theorem count_of_column_tile_sandwich
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n)
    {P T : Set Space3} {a : Plane} {l D H s t K : ℝ}
    (hS : ColumnTileSandwich P T a l D H s t)
    (hs : 0 < s) (ht : 0 < t)
    (hflat :
      n (slab (square a l) (-H) 0) (slab (square a l) s H) ≤
        tile n l D s + ENNReal.ofReal K * C₀) :
    n P T ≤ tile n l D s + ENNReal.ofReal K * C₀ ∧
      tile n l D t ≤ n P T := by
  rcases hS with ⟨hPT, ⟨v, hvP, hvT⟩, ⟨w, hwP, hwT⟩⟩
  constructor
  · calc
      n P T =
          n ((fun x : Space3 => x + v) '' P)
            ((fun x : Space3 => x + v) '' T) :=
        (hn.translate v P T hPT).symm
      _ ≤ n (slab (square a l) (-H) 0) (slab (square a l) s H) :=
        hn.mono _ _ _ _
          (measurableSet_image_add hPT.measurable_left v)
          (measurableSet_image_add hPT.measurable_right v)
          (apart_slab a l H H s hs) hvP hvT
      _ ≤ tile n l D s + ENNReal.ofReal K * C₀ := hflat
  · calc
      tile n l D t =
          n ((fun x : Space3 => x + w) '' (slab (square 0 l) (-D) 0))
            ((fun x : Space3 => x + w) '' (slab (square 0 l) t D)) :=
        (hn.translate w
          (slab (square 0 l) (-D) 0)
          (slab (square 0 l) t D)
          (apart_slab (0 : Plane) l D D t ht)).symm
      _ ≤ n P T :=
        hn.mono _ _ _ _
          (measurableSet_image_add
            (measurableSet_slab (measurableSet_square 0 l) (-D) 0) w)
          (measurableSet_image_add
            (measurableSet_slab (measurableSet_square 0 l) t D) w)
          hPT hwP hwT

private def gridCorner
    (N : ℕ) (l : ℝ) (k : Fin (2 * N) × Fin (2 * N)) : Plane :=
  !₂[((k.1 : ℕ) - (N : ℝ)) * l, ((k.2 : ℕ) - (N : ℝ)) * l]

private theorem column_grid_coord_bounds
    (N : ℕ) (l : ℝ) (hl : 0 ≤ l)
    (k : Fin (2 * N) × Fin (2 * N)) {x : Plane}
    (hx : x ∈ gridSquare N l k) :
    -((N : ℝ) * l) ≤ x 0 ∧ x 0 ≤ (N : ℝ) * l ∧
      -((N : ℝ) * l) ≤ x 1 ∧ x 1 ≤ (N : ℝ) * l := by
  change
    (((k.1 : ℕ) : ℝ) - (N : ℝ)) * l ≤ x 0 ∧
      x 0 < (((k.1 : ℕ) : ℝ) - (N : ℝ)) * l + l ∧
      (((k.2 : ℕ) : ℝ) - (N : ℝ)) * l ≤ x 1 ∧
      x 1 < (((k.2 : ℕ) : ℝ) - (N : ℝ)) * l + l at hx
  rcases hx with ⟨hx₀, hx₁, hx₂, hx₃⟩
  have hk₀ : ((k.1 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt k.1.isLt)
  have hk₁ : ((k.2 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt k.2.isLt)
  have hlow₀ : 0 ≤ ((k.1 : ℕ) : ℝ) * l :=
    mul_nonneg (Nat.cast_nonneg _) hl
  have hlow₁ : 0 ≤ ((k.2 : ℕ) : ℝ) * l :=
    mul_nonneg (Nat.cast_nonneg _) hl
  have hhigh₀ := mul_le_mul_of_nonneg_right hk₀ hl
  have hhigh₁ := mul_le_mul_of_nonneg_right hk₁ hl
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem column_grid_norm_le
    (N : ℕ) (l : ℝ) (hl : 0 ≤ l)
    (k : Fin (2 * N) × Fin (2 * N)) {x : Plane}
    (hx : x ∈ gridSquare N l k) :
    ‖x‖ ≤ 2 * (N : ℝ) * l := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ :=
    column_grid_coord_bounds N l hl k hx
  have ha₀ : |x 0| ≤ (N : ℝ) * l := abs_le.mpr ⟨hx₀, hx₁⟩
  have ha₁ : |x 1| ≤ (N : ℝ) * l := abs_le.mpr ⟨hx₂, hx₃⟩
  calc
    ‖x‖ ≤ |x 0| + |x 1| := column_plane_norm_le_abs x
    _ ≤ 2 * (N : ℝ) * l := by linarith

private theorem column_grid_norm_le_scale
    (N : ℕ) (lam g R : ℝ) (hlam : 0 ≤ lam)
    (hNR : (N : ℝ) * lam ≤ R)
    (k : Fin (2 * N) × Fin (2 * N)) {x : Plane}
    (hx : x ∈ gridSquare N (lam * √g) k) :
    ‖x‖ ≤ 2 * R * √g := by
  calc
    ‖x‖ ≤ 2 * (N : ℝ) * (lam * √g) :=
      column_grid_norm_le N (lam * √g)
        (mul_nonneg hlam (Real.sqrt_nonneg g)) k hx
    _ = 2 * ((N : ℝ) * lam) * √g := by ring
    _ ≤ 2 * R * √g :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNR (by norm_num))
        (Real.sqrt_nonneg g)

/-- A quadratic expansion gives the required uniform oscillation estimate
on every sufficiently small grid square. -/
private theorem column_graph_oscillation
    (f : Plane → ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hexpand : ∀ ε > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r →
      |f x - quad F x / 2| ≤ ε * ‖x‖ ^ 2)
    (η R : ℝ) (hη : 0 < η) (hR : 1 ≤ R) :
    ∃ lam₀ > 0, ∀ lam, 0 < lam → lam < lam₀ →
      ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
      ∀ N : ℕ, (N : ℝ) * lam ≤ R →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        ∀ y ∈ gridSquare N (lam * √g) k,
          |f y - quad F x / 2| ≤ (η / 4) * g := by
  let C : ℝ := column_quad_coeff F
  have hC : 0 ≤ C := column_quad_coeff_nonneg F
  have hRpos : 0 < R := by linarith
  let ε : ℝ := η / (64 * R ^ 2)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨r, hr, hex⟩ := hexpand ε hε
  have hden : 0 < 32 * (C + 1) * R := by positivity
  refine ⟨η / (32 * (C + 1) * R), div_pos hη hden, ?_⟩
  intro lam hlam hlam_lt
  have hb : 0 < r / (2 * R) := by positivity
  refine ⟨(r / (2 * R)) ^ 2, sq_pos_of_pos hb, ?_⟩
  intro g hg hgg N hNR k x hx y hy
  have hroot : √g < r / (2 * R) :=
    column_sqrt_lt hg.le hb hgg
  have hrad : 2 * R * √g < r := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hroot
    nlinarith
  have hnx : ‖x‖ ≤ 2 * R * √g :=
    column_grid_norm_le_scale N lam g R hlam.le hNR k hx
  have hny : ‖y‖ ≤ 2 * R * √g :=
    column_grid_norm_le_scale N lam g R hlam.le hNR k hy
  have hnysq : ‖y‖ ^ 2 ≤ 4 * R ^ 2 * g := by
    calc
      ‖y‖ ^ 2 ≤ (2 * R * √g) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg y) (by positivity)).2 hny
      _ = 4 * R ^ 2 * g := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hg.le]
        ring
  have hdist : ‖y - x‖ ≤ 2 * (lam * √g) :=
    column_square_norm_sub_le
      (gridCorner N (lam * √g) k) (lam * √g) hy hx
  have hquad : |quad F y - quad F x| ≤ 8 * C * R * lam * g := by
    calc
      |quad F y - quad F x| ≤ C * ‖y - x‖ * (‖x‖ + ‖y‖) :=
        column_quad_sub_abs_le F x y
      _ ≤ C * (2 * (lam * √g)) * (‖x‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdist hC)
          (add_nonneg (norm_nonneg x) (norm_nonneg y))
      _ ≤ C * (2 * (lam * √g)) *
          (2 * R * √g + 2 * R * √g) :=
        mul_le_mul_of_nonneg_left (add_le_add hnx hny) (by positivity)
      _ = 8 * C * R * lam * (√g) ^ 2 := by ring
      _ = 8 * C * R * lam * g := by rw [Real.sq_sqrt hg.le]
  have hhalf :
      |quad F y / 2 - quad F x / 2| ≤
        (8 * C * R * lam * g) / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmain :
      |f y - quad F x / 2| ≤
        (4 * ε * R ^ 2 + 4 * C * R * lam) * g := by
    calc
      |f y - quad F x / 2| =
          |(f y - quad F y / 2) + (quad F y / 2 - quad F x / 2)| := by
        congr 1
        ring
      _ ≤ |f y - quad F y / 2| + |quad F y / 2 - quad F x / 2| :=
        abs_add_le _ _
      _ ≤ ε * (4 * R ^ 2 * g) + (8 * C * R * lam * g) / 2 :=
        add_le_add
          ((hex y (hny.trans_lt hrad)).trans
            (mul_le_mul_of_nonneg_left hnysq hε.le))
          hhalf
      _ = (4 * ε * R ^ 2 + 4 * C * R * lam) * g := by ring
  have heps : ε * (64 * R ^ 2) = η := by
    dsimp [ε]
    field_simp [ne_of_gt hRpos]
  have hlamC : 32 * (C + 1) * R * lam < η := by
    have hh := (lt_div_iff₀ hden).mp hlam_lt
    nlinarith
  have hRlam : 0 ≤ R * lam := mul_nonneg hRpos.le hlam.le
  have hcoeff : 4 * ε * R ^ 2 + 4 * C * R * lam ≤ η / 4 := by
    nlinarith
  exact hmain.trans (mul_le_mul_of_nonneg_right hcoeff hg.le)

/-- The side length and the lower comparison gap are uniformly small.
This does not require the contact or graph hypotheses. -/
private theorem column_tile_scale_small
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (η R D lam : ℝ)
    (hη : 0 < η) (hR : 1 ≤ R) (hD : 0 < D) (hlam : 0 < lam) :
    ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
      ∀ N : ℕ, (N : ℝ) * lam ≤ R →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        lam * √g ≤ 1 ∧ (1 - η) * g + quad F x / 2 ≤ D := by
  have hc : 0 ≤ column_quad_coeff F := column_quad_coeff_nonneg F
  let C : ℝ := 1 + 2 * column_quad_coeff F * R ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hlam2 : 0 < lam ^ 2 + 1 := by positivity
  refine ⟨min (1 / (lam ^ 2 + 1)) (D / C),
    lt_min (one_div_pos.mpr hlam2) (div_pos hD hC), ?_⟩
  intro g hg hgg N hNR k x hx
  have hglam : g < 1 / (lam ^ 2 + 1) :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hgC : g < D / C :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  have hglam_mul : (lam ^ 2 + 1) * g < 1 := by
    have hh := (lt_div_iff₀ hlam2).mp hglam
    nlinarith
  have hgC_mul : C * g < D := by
    have hh := (lt_div_iff₀ hC).mp hgC
    nlinarith
  have hl_one : lam * √g ≤ 1 := by
    apply (sq_le_sq₀
      (mul_nonneg hlam.le (Real.sqrt_nonneg g))
      (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [mul_pow, Real.sq_sqrt hg.le]
    nlinarith
  have hR0 : 0 ≤ R := by linarith
  have hnorm : ‖x‖ ≤ 2 * R * √g :=
    column_grid_norm_le_scale N lam g R hlam.le hNR k hx
  have hnormsq : ‖x‖ ^ 2 ≤ 4 * R ^ 2 * g := by
    calc
      ‖x‖ ^ 2 ≤ (2 * R * √g) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg x)
          (mul_nonneg
            (mul_nonneg (by norm_num) hR0) (Real.sqrt_nonneg g))).2 hnorm
      _ = 4 * R ^ 2 * g := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hg.le]
        ring
  have hquad : quad F x ≤ column_quad_coeff F * (4 * R ^ 2 * g) :=
    (le_abs_self (quad F x)).trans
      ((column_quad_abs_le F x).trans
        (mul_le_mul_of_nonneg_left hnormsq hc))
  have hηg : 0 ≤ η * g := mul_nonneg hη.le hg.le
  have hgap : (1 - η) * g + quad F x / 2 ≤ C * g := by
    dsimp [C]
    nlinarith
  exact ⟨hl_one, hgap.trans hgC_mul.le⟩

private def columnLift (a : Plane) (t : ℝ) : Space3 :=
  !₂[a 0, a 1, t]

private theorem columnLift_horiz (a : Plane) (t : ℝ) :
    horiz (columnLift a t) = a := by
  ext i
  fin_cases i <;> rfl

private theorem columnLift_height (a : Plane) (t : ℝ) :
    (columnLift a t) 2 = t := by
  rfl

private theorem column_horiz_raise (x : Space3) (t : ℝ) :
    horiz (x + t • EuclideanSpace.single 2 1) = horiz x := by
  ext i
  fin_cases i <;> simp [horiz, PiLp.add_apply, PiLp.smul_apply]

private theorem column_height_raise (x : Space3) (t : ℝ) :
    (x + t • EuclideanSpace.single 2 1 : Space3) 2 = x 2 + t := by
  simp [PiLp.add_apply, PiLp.smul_apply]

/-- Fixed-scale geometric step. All analytic estimates and all choices of
small parameters are supplied explicitly. -/
private theorem column_tile_slabs_of_oscillation
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hA : ∀ x ∈ A, ‖x‖ ≤ M)
    (hB : ∀ x ∈ B, ‖x‖ ≤ M)
    (hleft : ∀ x : Space3, ‖x‖ < r →
      (x ∈ A ↔ x 2 ≤ -f (horiz x)))
    (hright : ∀ x : Space3, ‖x‖ < r →
      (x ∈ B ↔ q (horiz x) ≤ x 2))
    (D : ℝ) (hD : 0 < D) (hDD₁ : D ≤ min (r / 8) (1 / 2))
    (η g : ℝ) (hη : 0 < η) (hη1 : η < 1) (hg : 0 < g)
    (a : Plane) (l φ ψ : ℝ) (hl : 0 < l)
    (hgD : g ≤ D / 4)
    (hδD : (η / 4) * g ≤ D / 4)
    (hφ : |φ| ≤ D / 4) (hψ : |ψ| ≤ D / 4)
    (hfoot : ∀ y ∈ square a l, ‖y‖ ≤ r / 4)
    (hosc_left : ∀ y ∈ square a l, |f y - φ| ≤ (η / 4) * g)
    (hosc_right : ∀ y ∈ square a l, |q y - ψ| ≤ (η / 4) * g) :
    ColumnTileSlabInclusions
      (A ∩ column (square a l))
      (raised B g ∩ column (square a l))
      a l D (2 * M + 2)
      ((1 - η) * g + φ + ψ)
      ((1 + η) * g + φ + ψ) := by
  let δ : ℝ := (η / 4) * g
  change δ ≤ D / 4 at hδD
  change (∀ y ∈ square a l, |f y - φ| ≤ δ) at hosc_left
  change (∀ y ∈ square a l, |q y - ψ| ≤ δ) at hosc_right
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hδeq : η * g = 4 * δ := by
    dsimp [δ]
    ring
  have hDr : D ≤ r / 8 :=
    hDD₁.trans (min_le_left _ _)
  have hDhalf : D ≤ (1 / 2 : ℝ) :=
    hDD₁.trans (min_le_right _ _)
  have hφbounds : -(D / 4) ≤ φ ∧ φ ≤ D / 4 := abs_le.mp hφ
  have hψbounds : -(D / 4) ≤ ψ ∧ ψ ≤ D / 4 := abs_le.mp hψ
  have ha : a ∈ square a l := by
    change a 0 ≤ a 0 ∧ a 0 < a 0 + l ∧
      a 1 ≤ a 1 ∧ a 1 < a 1 + l
    exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  have hφ₂ : 0 ≤ φ + δ := by
    have ho := (abs_le.mp (hosc_left a ha)).2
    linarith [h.nonneg_left a]
  have hψ₂ : 0 ≤ ψ + δ := by
    have ho := (abs_le.mp (hosc_right a ha)).2
    linarith [h.nonneg_right a]
  have hφ₂D : φ + δ ≤ D := by
    linarith only [hφbounds.2, hδD, hD]
  have hleft_height :
      ∀ p ∈ A, horiz p ∈ square a l → p 2 ≤ -(φ - δ) := by
    intro p hp hpS
    by_cases hpr : ‖p‖ < r
    · have hgraph := (hleft p hpr).mp hp
      have ho := (abs_le.mp (hosc_left (horiz p) hpS)).1
      linarith only [hgraph, ho]
    · have hfar : r ≤ ‖p‖ := le_of_not_gt hpr
      have hn := column_space_norm_le_horiz_add p
      rw [abs_of_nonpos (h.below p hp)] at hn
      linarith only [hfar, hn, hfoot (horiz p) hpS,
        hDr, hφbounds.2, hδ, hr]
  have hright_height :
      ∀ p ∈ B, horiz p ∈ square a l → ψ - δ ≤ p 2 := by
    intro p hp hpS
    by_cases hpr : ‖p‖ < r
    · have hgraph := (hright p hpr).mp hp
      have ho := (abs_le.mp (hosc_right (horiz p) hpS)).1
      linarith only [hgraph, ho]
    · have hfar : r ≤ ‖p‖ := le_of_not_gt hpr
      have hn := column_space_norm_le_horiz_add p
      rw [abs_of_nonneg (h.above p hp)] at hn
      linarith only [hfar, hn, hfoot (horiz p) hpS,
        hDr, hψbounds.2, hδ, hr]
  have hraised_height :
      ∀ p ∈ raised B g, horiz p ∈ square a l →
        g + ψ - δ ≤ p 2 ∧ p 2 ≤ M + g := by
    intro p hp hpS
    change p ∈ (fun z : Space3 =>
      z + g • EuclideanSpace.single 2 1) '' B at hp
    rcases hp with ⟨z, hz, rfl⟩
    have hzS : horiz z ∈ square a l := by
      simpa only [column_horiz_raise] using hpS
    have hzlo := hright_height z hz hzS
    have hzhi : z 2 ≤ M :=
      (le_abs_self (z 2)).trans
        ((column_coord_abs_le_norm z 2).trans (hB z hz))
    simp only [column_height_raise]
    exact ⟨by linarith only [hzlo], by linarith only [hzhi]⟩
  have hlocalA :
      slab (square a l) (-2 * D) (-(φ + δ)) ⊆
        A ∩ column (square a l) := by
    intro p hp
    rcases hp with ⟨hpS, hplo, hphi⟩
    have hpnonpos : p 2 ≤ 0 := by
      linarith only [hphi, hφ₂]
    have hn := column_space_norm_le_horiz_add p
    rw [abs_of_nonpos hpnonpos] at hn
    have hpnorm : ‖p‖ < r := by
      linarith only [hn, hfoot (horiz p) hpS, hplo, hDr, hr]
    have hf := (abs_le.mp (hosc_left (horiz p) hpS)).2
    have hpA : p ∈ A :=
      (hleft p hpnorm).mpr (by linarith only [hf, hphi])
    exact ⟨hpA, hpS⟩
  have hlocalB :
      slab (square a l) (g + ψ + δ) (2 * D) ⊆
        raised B g ∩ column (square a l) := by
    intro p hp
    rcases hp with ⟨hpS, hplo, hphi⟩
    let z : Space3 := p - g • EuclideanSpace.single 2 1
    have hrestore :
        z + g • EuclideanSpace.single 2 1 = p :=
      sub_add_cancel p _
    have hzh : horiz z = horiz p := by
      have hh := column_horiz_raise z g
      rw [hrestore] at hh
      exact hh.symm
    have hz2 : z 2 = p 2 - g := by
      have hh := congrArg (fun x : Space3 => x 2) hrestore
      rw [column_height_raise] at hh
      linarith only [hh]
    have hznonneg : 0 ≤ z 2 := by
      linarith only [hz2, hplo, hψ₂]
    have hn := column_space_norm_le_horiz_add z
    rw [hzh, abs_of_nonneg hznonneg] at hn
    have hznorm : ‖z‖ < r := by
      linarith only [hn, hfoot (horiz p) hpS, hz2, hphi, hDr, hr, hg]
    have hq : q (horiz z) ≤ z 2 := by
      rw [hzh, hz2]
      have ho := (abs_le.mp (hosc_right (horiz p) hpS)).2
      linarith only [ho, hplo]
    have hzB : z ∈ B := (hright z hznorm).mpr hq
    refine ⟨?_, hpS⟩
    exact ⟨z, hzB, hrestore⟩
  constructor
  · refine ⟨columnLift 0 (φ - δ), ?_, ?_⟩
    · rintro p ⟨z, hz, rfl⟩
      rcases hz with ⟨hzA, hzS⟩
      have hzS' : horiz z ∈ square a l := hzS
      have hzcoord : |z 2| ≤ M :=
        (column_coord_abs_le_norm z 2).trans (hA z hzA)
      have hzlo : -M ≤ z 2 := (abs_le.mp hzcoord).1
      refine ⟨?_, ?_, ?_⟩
      · rw [column_horiz_add, columnLift_horiz, add_zero]
        exact hzS'
      · change -(2 * M + 2) ≤ z 2 + (φ - δ)
        linarith only [hzlo, hφbounds.1, hδD, hDhalf, hM]
      · change z 2 + (φ - δ) ≤ 0
        linarith only [hleft_height z hzA hzS']
    · rintro p ⟨z, hz, rfl⟩
      rcases hz with ⟨hzB, hzS⟩
      have hzS' : horiz z ∈ square a l := hzS
      have hheights := hraised_height z hzB hzS'
      refine ⟨?_, ?_, ?_⟩
      · rw [column_horiz_add, columnLift_horiz, add_zero]
        exact hzS'
      · change (1 - η) * g + φ + ψ ≤ z 2 + (φ - δ)
        nlinarith only [hheights.1, hδeq, hδ]
      · change z 2 + (φ - δ) ≤ 2 * M + 2
        linarith only [hheights.2, hgD, hφbounds.2, hδ, hDhalf, hM]
  · refine ⟨columnLift a (-(φ + δ)), ?_, ?_⟩
    · simp only [image_slab_square_add, columnLift_horiz,
        columnLift_height, zero_add]
      intro p hp
      apply hlocalA
      rcases hp with ⟨hpS, hplo, hphi⟩
      exact ⟨hpS, by linarith only [hplo, hφ₂D], hphi⟩
    · simp only [image_slab_square_add, columnLift_horiz,
        columnLift_height, zero_add]
      intro p hp
      apply hlocalB
      rcases hp with ⟨hpS, hplo, hphi⟩
      exact ⟨hpS, by nlinarith only [hplo, hδeq, hδ],
        by linarith only [hphi, hφ₂, hD]⟩

/-- Remaining local input: oscillation estimates and the translated slab
inclusions. Side-length and gap smallness are proved separately. -/
private theorem column_tile_slab_inclusions
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hA : ∀ x ∈ A, ‖x‖ ≤ M)
    (hB : ∀ x ∈ B, ‖x‖ ≤ M)
    (hleft : ∀ x : Space3, ‖x‖ < r →
      (x ∈ A ↔ x 2 ≤ -f (horiz x)))
    (hright : ∀ x : Space3, ‖x‖ < r →
      (x ∈ B ↔ q (horiz x) ≤ x 2))
    (D : ℝ) (hD : 0 < D) (hDD₁ : D ≤ min (r / 8) (1 / 2))
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ lam₀ > 0, ∀ lam, 0 < lam → lam < lam₀ →
      ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
      ∀ N : ℕ, N * lam ≤ R →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        ColumnTileSlabInclusions
          (A ∩ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k))
          (gridCorner N (lam * √g) k)
          (lam * √g) D (2 * M + 2)
          ((1 - η) * g + quad (F + Q) x / 2)
          ((1 + η) * g + quad (F + Q) x / 2) := by
  obtain ⟨lamF, hlamF, hsmallF⟩ :=
    column_graph_oscillation f F h.expand_left η R hη hR
  obtain ⟨lamQ, hlamQ, hsmallQ⟩ :=
    column_graph_oscillation q Q h.expand_right η R hη hR
  refine ⟨min lamF lamQ, lt_min hlamF hlamQ, ?_⟩
  intro lam hlam hlam_lt
  obtain ⟨gF, hgF, hosF⟩ :=
    hsmallF lam hlam (lt_of_lt_of_le hlam_lt (min_le_left _ _))
  obtain ⟨gQ, hgQ, hosQ⟩ :=
    hsmallQ lam hlam (lt_of_lt_of_le hlam_lt (min_le_right _ _))
  have hRpos : 0 < R := by linarith
  let C : ℝ := column_quad_coeff F + column_quad_coeff Q
  have hC : 0 ≤ C :=
    add_nonneg (column_quad_coeff_nonneg F) (column_quad_coeff_nonneg Q)
  have hb : 0 < r / (8 * R) := by positivity
  have hden : 0 < 8 * (C + 1) * R ^ 2 := by positivity
  let gsmall : ℝ :=
    min ((r / (8 * R)) ^ 2)
      (min (D / (8 * (C + 1) * R ^ 2)) (D / 4))
  have hgsmall : 0 < gsmall := by
    dsimp [gsmall]
    exact lt_min (sq_pos_of_pos hb)
      (lt_min (div_pos hD hden) (by positivity))
  refine ⟨min gF (min gQ gsmall), lt_min hgF (lt_min hgQ hgsmall), ?_⟩
  intro g hg hgg N hNR k x hx
  have hggF : g < gF := lt_of_lt_of_le hgg (min_le_left _ _)
  have hggQ : g < gQ :=
    lt_of_lt_of_le hgg ((min_le_right _ _).trans (min_le_left _ _))
  have hggsmall : g < gsmall :=
    lt_of_lt_of_le hgg ((min_le_right _ _).trans (min_le_right _ _))
  have hgb : g < (r / (8 * R)) ^ 2 :=
    lt_of_lt_of_le hggsmall (min_le_left _ _)
  have hgc : g < D / (8 * (C + 1) * R ^ 2) :=
    lt_of_lt_of_le hggsmall
      ((min_le_right _ _).trans (min_le_left _ _))
  have hgd : g < D / 4 :=
    lt_of_lt_of_le hggsmall
      ((min_le_right _ _).trans (min_le_right _ _))
  have hroot : √g < r / (8 * R) :=
    column_sqrt_lt hg.le hb hgb
  have hfoot :
      ∀ y ∈ gridSquare N (lam * √g) k, ‖y‖ ≤ r / 4 := by
    intro y hy
    have hn := column_grid_norm_le_scale N lam g R hlam.le hNR k hy
    have hh := (lt_div_iff₀ (by positivity : 0 < 8 * R)).mp hroot
    nlinarith
  have hnorm : ‖x‖ ≤ 2 * R * √g :=
    column_grid_norm_le_scale N lam g R hlam.le hNR k hx
  have hnormsq : ‖x‖ ^ 2 ≤ 4 * R ^ 2 * g := by
    calc
      ‖x‖ ^ 2 ≤ (2 * R * √g) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg x) (by positivity)).2 hnorm
      _ = 4 * R ^ 2 * g := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hg.le]
        ring
  have hgc_mul : 8 * (C + 1) * R ^ 2 * g < D := by
    have hh := (lt_div_iff₀ hden).mp hgc
    nlinarith
  have hbound (G : Matrix (Fin 2) (Fin 2) ℝ)
      (hcG : column_quad_coeff G ≤ C + 1) :
      |quad G x / 2| ≤ D / 4 := by
    have hq : |quad G x| ≤ column_quad_coeff G * (4 * R ^ 2 * g) :=
      (column_quad_abs_le G x).trans
        (mul_le_mul_of_nonneg_left hnormsq (column_quad_coeff_nonneg G))
    have hcg := mul_le_mul_of_nonneg_right hcG
      (mul_nonneg (sq_nonneg R) hg.le)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hφ : |quad F x / 2| ≤ D / 4 := by
    apply hbound F
    dsimp [C]
    linarith [column_quad_coeff_nonneg Q]
  have hψ : |quad Q x / 2| ≤ D / 4 := by
    apply hbound Q
    dsimp [C]
    linarith [column_quad_coeff_nonneg F]
  have hδD : (η / 4) * g ≤ D / 4 := by
    have hh := mul_le_mul_of_nonneg_right hη1.le hg.le
    nlinarith
  have hoscF :
      ∀ y ∈ gridSquare N (lam * √g) k,
        |f y - quad F x / 2| ≤ (η / 4) * g :=
    hosF g hg hggF N hNR k x hx
  have hoscQ :
      ∀ y ∈ gridSquare N (lam * √g) k,
        |q y - quad Q x / 2| ≤ (η / 4) * g :=
    hosQ g hg hggQ N hNR k x hx
  have hinc :=
    column_tile_slabs_of_oscillation h r M hr hM hA hB hleft hright
      D hD hDD₁ η g hη hη1 hg
      (gridCorner N (lam * √g) k) (lam * √g)
      (quad F x / 2) (quad Q x / 2)
      (mul_pos hlam (Real.sqrt_pos.2 hg))
      hgd.le hδD hφ hψ hfoot hoscF hoscQ
  have hadd : quad (F + Q) x / 2 = quad F x / 2 + quad Q x / 2 := by
    rw [column_quad_add]
    ring
  simpa only [hadd, add_assoc, gridSquare, gridCorner] using hinc

/-- Remaining local input. The graph radius and a common norm bound have
already been chosen, and positive distance is handled separately. -/
private theorem column_tile_local_inclusions
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hA : ∀ x ∈ A, ‖x‖ ≤ M)
    (hB : ∀ x ∈ B, ‖x‖ ≤ M)
    (hleft : ∀ x : Space3, ‖x‖ < r →
      (x ∈ A ↔ x 2 ≤ -f (horiz x)))
    (hright : ∀ x : Space3, ‖x‖ < r →
      (x ∈ B ↔ q (horiz x) ≤ x 2))
    (D : ℝ) (hD : 0 < D) (hDD₁ : D ≤ min (r / 8) (1 / 2))
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ lam₀ > 0, ∀ lam, 0 < lam → lam < lam₀ →
      ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
      ∀ N : ℕ, N * lam ≤ R →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        lam * √g ≤ 1 ∧
        (1 - η) * g + quad (F + Q) x / 2 ≤ D ∧
        ColumnTileSlabInclusions
          (A ∩ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k))
          (gridCorner N (lam * √g) k)
          (lam * √g) D (2 * M + 2)
          ((1 - η) * g + quad (F + Q) x / 2)
          ((1 + η) * g + quad (F + Q) x / 2) := by
  obtain ⟨lam₀, hlam₀, hsmall⟩ :=
    column_tile_slab_inclusions h r M hr hM hA hB hleft hright
      D hD hDD₁ η hη hη1 R hR
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam_lt
  obtain ⟨gA, hgA, hga⟩ := hsmall lam hlam hlam_lt
  obtain ⟨gB, hgB, hgb⟩ :=
    column_tile_scale_small (F + Q) η R D lam hη hR hD hlam
  refine ⟨min gA gB, lt_min hgA hgB, ?_⟩
  intro g hg hgg N hNR k x hx
  have hggA : g < gA := lt_of_lt_of_le hgg (min_le_left _ _)
  have hggB : g < gB := lt_of_lt_of_le hgg (min_le_right _ _)
  obtain ⟨hl_one, hsD⟩ := hgb g hg hggB N hNR k x hx
  exact ⟨hl_one, hsD, hga g hg hggA N hNR k x hx⟩

/-- Remaining analytic/geometric input: uniform oscillation estimates and
the resulting translated slab inclusions. No counting function occurs here. -/
private theorem column_tile_geometry
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ D₁ > 0, ∃ H : ℝ, D₁ ≤ H ∧
      ∀ D, 0 < D → D ≤ D₁ →
      ∀ η, 0 < η → η < 1 →
      ∀ R : ℝ, 1 ≤ R →
      ∃ lam₀ > 0, ∀ lam, 0 < lam → lam < lam₀ →
      ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
      ∀ N : ℕ, N * lam ≤ R →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        lam * √g ≤ 1 ∧
        (1 - η) * g + quad (F + Q) x / 2 ≤ D ∧
        ColumnTileSandwich
          (A ∩ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k))
          (gridCorner N (lam * √g) k)
          (lam * √g) D H
          ((1 - η) * g + quad (F + Q) x / 2)
          ((1 + η) * g + quad (F + Q) x / 2) := by
  obtain ⟨r, hr, hleft, hright⟩ := h.graphs
  obtain ⟨MA, hMA⟩ := h.bounded_left.exists_norm_le
  obtain ⟨MB, hMB⟩ := h.bounded_right.exists_norm_le
  let M : ℝ := max 1 (max MA MB)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : ∀ x ∈ A, ‖x‖ ≤ M := by
    intro x hx
    exact (hMA x hx).trans
      ((le_max_left MA MB).trans (le_max_right 1 (max MA MB)))
  have hB : ∀ x ∈ B, ‖x‖ ≤ M := by
    intro x hx
    exact (hMB x hx).trans
      ((le_max_right MA MB).trans (le_max_right 1 (max MA MB)))
  have hD₁ : 0 < min (r / 8) (1 / 2 : ℝ) :=
    lt_min (by positivity) (by norm_num)
  refine ⟨min (r / 8) (1 / 2), hD₁, 2 * M + 2, ?_, ?_⟩
  · exact (min_le_right _ _).trans (by linarith)
  · intro D hD hDD₁ η hη hη1 R hR
    obtain ⟨lam₀, hlam₀, hsmall⟩ :=
      column_tile_local_inclusions h r M hr hM hA hB hleft hright
        D hD hDD₁ η hη hη1 R hR
    refine ⟨lam₀, hlam₀, ?_⟩
    intro lam hlam hlam_lt
    obtain ⟨g₂, hg₂, hgsmall⟩ := hsmall lam hlam hlam_lt
    refine ⟨g₂, hg₂, ?_⟩
    intro g hg hgg₂ N hNR k x hx
    obtain ⟨hl_one, hsD, hinc⟩ := hgsmall g hg hgg₂ N hNR k x hx
    have hcol :
        Apart
          (A ∩ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k)) := by
      apply column_apart_of_apart (contact_apart_raised h hg)
      exact measurableSet_square _ _
    exact ⟨hl_one, hsD, hcol, hinc.1, hinc.2⟩

theorem NearContact.column_bounds {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ D₁ > 0, ∀ D, 0 < D → D ≤ D₁ → ∃ K > 0, ∀ η, 0 < η → η < 1 → ∀ R : ℝ, 1 ≤ R → ∃ lam₀ > 0, ∀ lam, 0 < lam →
      lam < lam₀ → ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ → ∀ N : ℕ, N * lam ≤ R →
      ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞), IsCounting C₀ n →
      ∀ k, ∀ x ∈ gridSquare N (lam * √g) k,
        n (A ∩ column (gridSquare N (lam * √g) k)) (raised B g ∩ column (gridSquare N (lam * √g) k)) ≤
          tile n (lam * √g) D ((1 - η) * g + quad (F + Q) x / 2) + ENNReal.ofReal K * C₀ ∧
        tile n (lam * √g) D ((1 + η) * g + quad (F + Q) x / 2) ≤
          n (A ∩ column (gridSquare N (lam * √g) k)) (raised B g ∩ column (gridSquare N (lam * √g) k)) := by
  obtain ⟨D₁, hD₁, H, hD₁H, hgeom⟩ := column_tile_geometry h
  refine ⟨D₁, hD₁, ?_⟩
  intro D hD hDD₁
  obtain ⟨K, hK, hflat⟩ :=
    IsCounting.le_tile_add D H hD (hDD₁.trans hD₁H)
  refine ⟨K, hK, ?_⟩
  intro η hη hη1 R hR
  obtain ⟨lam₀, hlam₀, hsmall⟩ := hgeom D hD hDD₁ η hη hη1 R hR
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam_lt
  obtain ⟨g₂, hg₂, hgsmall⟩ := hsmall lam hlam hlam_lt
  refine ⟨g₂, hg₂, ?_⟩
  intro g hg hgg₂ N hNR C₀ n hn k x hx
  obtain ⟨hl_one, hsD, hsand⟩ := hgsmall g hg hgg₂ N hNR k x hx
  have hquad : 0 ≤ quad (F + Q) x := contact_quad_nonneg h x
  have hs : 0 < (1 - η) * g + quad (F + Q) x / 2 := by
    have hp : 0 < (1 - η) * g := mul_pos (sub_pos.mpr hη1) hg
    linarith
  have ht : 0 < (1 + η) * g + quad (F + Q) x / 2 := by
    have hp : 0 < (1 + η) * g := mul_pos (by linarith) hg
    linarith
  have hl : 0 < lam * √g := mul_pos hlam (Real.sqrt_pos.2 hg)
  have htile :=
    hflat C₀ n hn (gridCorner N (lam * √g) k) (lam * √g)
      ((1 - η) * g + quad (F + Q) x / 2) hl hl_one hs hsD
  exact count_of_column_tile_sandwich hn hsand hs ht htile

end MaxwellCapacity
