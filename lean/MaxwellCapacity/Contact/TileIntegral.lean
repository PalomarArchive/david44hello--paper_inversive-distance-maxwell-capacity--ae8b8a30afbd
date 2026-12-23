/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs

/-! Sums over the squares of a grid as integrals, and a linear change of variables. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

/-- The large square around the origin. -/
def bigSquare (R : ℝ) : Set Plane := square !₂[-R, -R] (2 * R)

private theorem square_eq_preimage (a : Plane) (l : ℝ) :
    square a l = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.univ.pi fun i => Set.Ico (a i) (a i + l) := by
  ext y
  simp only [square, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Ico]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

private theorem measurableSet_square_aux (a : Plane) (l : ℝ) : MeasurableSet (square a l) := by
  rw [square_eq_preimage]
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

private theorem volume_square_aux (a : Plane) (l : ℝ) (hl : 0 ≤ l) : volume (square a l) = ENNReal.ofReal (l ^ 2) := by
  rw [square_eq_preimage, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul hl, sq]

private theorem mem_gridSquare (N : ℕ) (l : ℝ) (k : Fin (2 * N) × Fin (2 * N)) (y : Plane) :
    y ∈ gridSquare N l k ↔ ((k.1 : ℕ) - (N : ℝ)) * l ≤ y 0 ∧ y 0 < ((k.1 : ℕ) - (N : ℝ)) * l + l ∧
      ((k.2 : ℕ) - (N : ℝ)) * l ≤ y 1 ∧ y 1 < ((k.2 : ℕ) - (N : ℝ)) * l + l := Iff.rfl

private theorem mem_bigSquare (R : ℝ) (y : Plane) :
    y ∈ bigSquare R ↔ -R ≤ y 0 ∧ y 0 < -R + 2 * R ∧ -R ≤ y 1 ∧ y 1 < -R + 2 * R := Iff.rfl

/-- Two cells of a line that share a point are equal. -/
private theorem cell_eq (N : ℕ) (l t : ℝ) (hl : 0 < l) (i j : ℕ) (h1 : ((i : ℝ) - N) * l ≤ t) (h2 : t < ((i : ℝ) - N) * l + l)
    (h3 : ((j : ℝ) - N) * l ≤ t) (h4 : t < ((j : ℝ) - N) * l + l) : i = j := by
  have h5 : (i : ℝ) < j + 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hl.le
    linarith
  have h6 : (j : ℝ) < i + 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hl.le
    linarith
  have h7 : i < j + 1 := by exact_mod_cast h5
  have h8 : j < i + 1 := by exact_mod_cast h6
  omega

private theorem exists_cell (N : ℕ) (l t : ℝ) (hl : 0 < l) (h1 : -(N * l) ≤ t) (h2 : t < -(N * l) + 2 * (N * l)) :
    ∃ i : Fin (2 * N), (((i : ℕ) : ℝ) - N) * l ≤ t ∧ t < (((i : ℕ) : ℝ) - N) * l + l := by
  have h3 : 0 ≤ t / l + N := by
    have : -(N : ℝ) ≤ t / l := by
      rw [le_div_iff₀ hl]
      linarith
    linarith
  have h4 : t / l + N < ((2 * N : ℕ) : ℝ) := by
    have : t / l < N := by
      rw [div_lt_iff₀ hl]
      linarith
    push_cast
    linarith
  refine ⟨⟨⌊t / l + N⌋₊, (Nat.floor_lt h3).2 h4⟩, ?_, ?_⟩
  · have h5 := Nat.floor_le h3
    have h6 := mul_le_mul_of_nonneg_right h5 hl.le
    have h7 : (t / l + N) * l = t + N * l := by field_simp
    simp only
    linarith
  · have h5 := Nat.lt_floor_add_one (t / l + N)
    have h6 := mul_lt_mul_of_pos_right h5 hl
    have h7 : (t / l + N) * l = t + N * l := by field_simp
    simp only
    linarith

private theorem iUnion_gridSquare (N : ℕ) (l : ℝ) (hl : 0 < l) : ⋃ k, gridSquare N l k = bigSquare (N * l) := by
  ext y
  rw [Set.mem_iUnion, mem_bigSquare]
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_gridSquare] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    have lower : ∀ i : Fin (2 * N), -(N * l) ≤ (((i : ℕ) : ℝ) - N) * l := by
      intro i
      have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) * l := by positivity
      linarith
    have upper : ∀ i : Fin (2 * N), (((i : ℕ) : ℝ) - N) * l + l ≤ -(N * l) + 2 * (N * l) := by
      intro i
      have h : (((i : ℕ) : ℝ) + 1) ≤ 2 * N := by exact_mod_cast i.2
      have := mul_le_mul_of_nonneg_right h hl.le
      linarith
    exact ⟨(lower _).trans h1, h2.trans_le (upper _), (lower _).trans h3, h4.trans_le (upper _)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi1, hi2⟩ := exists_cell N l (y 0) hl h1 h2
    obtain ⟨j, hj1, hj2⟩ := exists_cell N l (y 1) hl h3 h4
    exact ⟨(i, j), (mem_gridSquare N l (i, j) y).2 ⟨hi1, hi2, hj1, hj2⟩⟩

private theorem disjoint_gridSquare (N : ℕ) (l : ℝ) (hl : 0 < l) : Pairwise (Function.onFun Disjoint (gridSquare N l)) := by
  intro k k' hk
  refine Set.disjoint_left.2 fun y h h' => hk ?_
  rw [mem_gridSquare] at h h'
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · exact cell_eq N l (y 0) hl _ _ h.1 h.2.1 h'.1 h'.2.1
  · exact cell_eq N l (y 1) hl _ _ h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2

private theorem lintegral_bigSquare (N : ℕ) (l : ℝ) (hl : 0 < l) (φ : Plane → ℝ≥0∞) :
    ∫⁻ x in bigSquare (N * l), φ x = ∑ k, ∫⁻ x in gridSquare N l k, φ x := by
  have hm : ∀ k, MeasurableSet (gridSquare N l k) := fun k => measurableSet_square_aux _ _
  rw [← iUnion_gridSquare N l hl, lintegral_iUnion hm (disjoint_gridSquare N l hl), tsum_fintype]

/-- Upper sums. -/
theorem sum_mul_le_lintegral (N : ℕ) (l : ℝ) (hl : 0 < l) (w : Fin (2 * N) × Fin (2 * N) → ℝ≥0∞) (φ : Plane → ℝ≥0∞)
    (hφ : Measurable φ) (h : ∀ k, ∀ x ∈ gridSquare N l k, w k ≤ φ x) :
    ENNReal.ofReal (l ^ 2) * ∑ k, w k ≤ ∫⁻ x in bigSquare (N * l), φ x := by
  rw [lintegral_bigSquare N l hl, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ENNReal.ofReal (l ^ 2) * w k = ∫⁻ _ in gridSquare N l k, w k := by
        rw [setLIntegral_const, gridSquare, volume_square_aux _ _ hl.le, mul_comm]
    _ ≤ _ := setLIntegral_mono hφ (h k)

/-- Lower sums. -/
theorem lintegral_le_sum_mul (N : ℕ) (l : ℝ) (hl : 0 < l) (w : Fin (2 * N) × Fin (2 * N) → ℝ≥0∞) (φ : Plane → ℝ≥0∞)
    (hφ : Measurable φ) (h : ∀ k, ∀ x ∈ gridSquare N l k, φ x ≤ w k) :
    ∫⁻ x in bigSquare (N * l), φ x ≤ ENNReal.ofReal (l ^ 2) * ∑ k, w k := by
  rw [lintegral_bigSquare N l hl, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ ∫⁻ _ in gridSquare N l k, w k := setLIntegral_mono measurable_const (h k)
    _ = ENNReal.ofReal (l ^ 2) * w k := by
        rw [setLIntegral_const, gridSquare, volume_square_aux _ _ hl.le, mul_comm]

theorem volume_bigSquare (R : ℝ) (hR : 0 ≤ R) : volume (bigSquare R) = ENNReal.ofReal ((2 * R) ^ 2) :=
  volume_square_aux _ _ (by linarith)

private theorem norm_le_of_mem_bigSquare (R : ℝ) (hR : 0 ≤ R) (x : Plane) (hx : x ∈ bigSquare R) : ‖x‖ ≤ 2 * R := by
  rw [mem_bigSquare] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h5 : x 0 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h6 : x 1 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith [sq_nonneg R]

private theorem mem_bigSquare_of_norm_lt (R : ℝ) (x : Plane) (hx : ‖x‖ < R) : x ∈ bigSquare R := by
  rw [mem_bigSquare]
  have h0 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x 0))
  have h1 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x 1))
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

private theorem measurePreserving_of_det (L : Plane →L[ℝ] Plane) (hdet : |L.det| = 1) :
    MeasurePreserving L volume volume := by
  refine ⟨L.continuous.measurable, ?_⟩
  have hdet' : |LinearMap.det (L : Plane →ₗ[ℝ] Plane)| = 1 := hdet
  have hne : LinearMap.det (L : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet'
    exact zero_ne_one hdet'
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane) hne
  rw [abs_inv, hdet', inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- Two quadratic gaps with the same determinant have the same integrals. -/
theorem lintegral_gap_le (T : ℝ → ℝ≥0∞) (hT : AntitoneOn T (Set.Ioi 0)) (H H' : Matrix (Fin 2) (Fin 2) ℝ)
    (hH' : ∀ x : Plane, 0 ≤ quad H' x) (L : Plane →L[ℝ] Plane) (hdet : |L.det| = 1) (hL : ∀ x, quad H' (L x) ≤ quad H x)
    (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (R R' : ℝ) (hR : 0 ≤ R) (hR' : 2 * ‖L‖ * R < R') :
    ∫⁻ x in bigSquare R, T (v + quad H x / 2) ≤ ∫⁻ x in bigSquare R', T (u + quad H' x / 2) := by
  have hne : L.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  have hemb : MeasurableEmbedding L :=
    (L.toContinuousLinearEquivOfDetNeZero hne).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  calc ∫⁻ x in bigSquare R, T (v + quad H x / 2)
      ≤ ∫⁻ x in bigSquare R, (bigSquare R').indicator (fun y => T (u + quad H' y / 2)) (L x) := by
        refine setLIntegral_mono' (measurableSet_square_aux _ _) fun x hx => ?_
        have h1 : ‖L x‖ < R' := by
          calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
            _ ≤ ‖L‖ * (2 * R) := mul_le_mul_of_nonneg_left (norm_le_of_mem_bigSquare R hR x hx) (norm_nonneg _)
            _ = 2 * ‖L‖ * R := by ring
            _ < R' := hR'
        rw [Set.indicator_of_mem (mem_bigSquare_of_norm_lt R' (L x) h1)]
        have h2 := hH' (L x)
        have h3 := hL x
        exact hT (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith)
    _ ≤ ∫⁻ x, (bigSquare R').indicator (fun y => T (u + quad H' y / 2)) (L x) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, (bigSquare R').indicator (fun y => T (u + quad H' y / 2)) y :=
        (measurePreserving_of_det L hdet).lintegral_comp_emb hemb _
    _ = ∫⁻ x in bigSquare R', T (u + quad H' x / 2) := lintegral_indicator (measurableSet_square_aux _ _) _

end MaxwellCapacity
