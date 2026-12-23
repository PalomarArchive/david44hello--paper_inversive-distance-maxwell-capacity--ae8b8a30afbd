/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.Exterior

/-! Up to a small error only the pairs of facing columns count. -/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

private theorem apart_subsets {P Q P' Q' : Set Space3}
    (h : Apart P Q) (hP' : MeasurableSet P') (hQ' : MeasurableSet Q')
    (hP : P' ⊆ P) (hQ : Q' ⊆ Q) : Apart P' Q' := by
  refine
    { measurable_left := hP'
      measurable_right := hQ'
      bounded_left := h.bounded_left.subset hP
      bounded_right := h.bounded_right.subset hQ
      dist_pos := ?_ }
  rcases h.dist_pos with ⟨ρ, hρ, hdist⟩
  exact ⟨ρ, hρ, fun x hx y hy => hdist x (hP hx) y (hQ hy)⟩

private theorem measurable_grid_column (N : ℕ) (l : ℝ)
    (k : Fin (2 * N) × Fin (2 * N)) :
    MeasurableSet (column (gridSquare N l k)) := by
  unfold gridSquare
  exact measurableSet_column (measurableSet_square _ _)

private theorem grid_interval_index_eq {i j N : ℕ} {l x : ℝ}
    (hl : 0 < l)
    (hi : ((i : ℝ) - (N : ℝ)) * l ≤ x ∧
      x < ((i : ℝ) - (N : ℝ)) * l + l)
    (hj : ((j : ℝ) - (N : ℝ)) * l ≤ x ∧
      x < ((j : ℝ) - (N : ℝ)) * l + l) :
    i = j := by
  have hnotlt : ¬ i < j := by
    intro hij
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hij)
    have hmul := mul_le_mul_of_nonneg_right hij' hl.le
    nlinarith [hi.2, hj.1]
  have hnotgt : ¬ j < i := by
    intro hji
    have hji' : (j : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hji)
    have hmul := mul_le_mul_of_nonneg_right hji' hl.le
    nlinarith [hj.2, hi.1]
  omega

private theorem gridSquare_disjoint {N : ℕ} {l : ℝ} (hl : 0 < l)
    (i j : Fin (2 * N) × Fin (2 * N)) (hij : i ≠ j) :
    Disjoint (gridSquare N l i) (gridSquare N l j) := by
  refine Set.disjoint_left.mpr ?_
  intro y hi hj
  change
    (((i.1 : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 0 ∧
      y 0 < (((i.1 : ℕ) : ℝ) - (N : ℝ)) * l + l ∧
      (((i.2 : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 1 ∧
      y 1 < (((i.2 : ℕ) : ℝ) - (N : ℝ)) * l + l at hi
  change
    (((j.1 : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 0 ∧
      y 0 < (((j.1 : ℕ) : ℝ) - (N : ℝ)) * l + l ∧
      (((j.2 : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 1 ∧
      y 1 < (((j.2 : ℕ) : ℝ) - (N : ℝ)) * l + l at hj
  have h₀ : (i.1 : ℕ) = (j.1 : ℕ) :=
    grid_interval_index_eq hl ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
  have h₁ : (i.2 : ℕ) = (j.2 : ℕ) :=
    grid_interval_index_eq hl ⟨hi.2.2.1, hi.2.2.2⟩
      ⟨hj.2.2.1, hj.2.2.2⟩
  exact hij (Prod.ext (Fin.ext h₀) (Fin.ext h₁))

private theorem grid_column_disjoint {N : ℕ} {l : ℝ} (hl : 0 < l)
    (i j : Fin (2 * N) × Fin (2 * N)) (hij : i ≠ j) :
    Disjoint (column (gridSquare N l i)) (column (gridSquare N l j)) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  exact Set.disjoint_left.mp (gridSquare_disjoint hl i j hij) hx hy

private theorem grid_interval_cover {N : ℕ} {l x : ℝ}
    (hl : 0 < l)
    (hx : -(N : ℝ) * l ≤ x ∧ x < (N : ℝ) * l) :
    ∃ i : Fin (2 * N),
      (((i : ℕ) : ℝ) - (N : ℝ)) * l ≤ x ∧
        x < (((i : ℕ) : ℝ) - (N : ℝ)) * l + l := by
  have hlow : -(N : ℝ) ≤ x / l := (le_div_iff₀ hl).2 hx.1
  have hhigh : x / l < (N : ℝ) := (div_lt_iff₀ hl).2 hx.2
  have ht : 0 ≤ x / l + (N : ℝ) := by
    linarith
  have htupper :
      x / l + (N : ℝ) < ((2 * N : ℕ) : ℝ) := by
    push_cast
    linarith
  let i : Fin (2 * N) :=
    ⟨⌊x / l + (N : ℝ)⌋₊, (Nat.floor_lt ht).2 htupper⟩
  refine ⟨i, ?_, ?_⟩
  · change
      (((⌊x / l + (N : ℝ)⌋₊ : ℕ) : ℝ) - (N : ℝ)) * l ≤ x
    have hf := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hl.le
    nlinarith [div_mul_cancel₀ x hl.ne']
  · change
      x < (((⌊x / l + (N : ℝ)⌋₊ : ℕ) : ℝ) - (N : ℝ)) * l + l
    have hf := mul_lt_mul_of_pos_right
      (Nat.lt_floor_add_one (x / l + (N : ℝ))) hl
    nlinarith [div_mul_cancel₀ x hl.ne']

private theorem grid_covers_box {N : ℕ} {l : ℝ}
    (hl : 0 < l) (y : Plane)
    (h₀ : -(N : ℝ) * l ≤ y 0 ∧ y 0 < (N : ℝ) * l)
    (h₁ : -(N : ℝ) * l ≤ y 1 ∧ y 1 < (N : ℝ) * l) :
    y ∈ ⋃ k : Fin (2 * N) × Fin (2 * N), gridSquare N l k := by
  obtain ⟨i, hi⟩ := grid_interval_cover hl h₀
  obtain ⟨j, hj⟩ := grid_interval_cover hl h₁
  refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
  change
    (((i : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 0 ∧
      y 0 < (((i : ℕ) : ℝ) - (N : ℝ)) * l + l ∧
      (((j : ℕ) : ℝ) - (N : ℝ)) * l ≤ y 1 ∧
      y 1 < (((j : ℕ) : ℝ) - (N : ℝ)) * l + l
  exact ⟨hi.1, hi.2, hj.1, hj.2⟩

private theorem outside_grid_norm {N : ℕ} {l : ℝ}
    (hl : 0 < l) (x : Space3)
    (hx : x ∉ ⋃ k : Fin (2 * N) × Fin (2 * N),
      column (gridSquare N l k)) :
    (N : ℝ) * l ≤ ‖horiz x‖ := by
  by_contra hnot
  have hlt : ‖horiz x‖ < (N : ℝ) * l := lt_of_not_ge hnot
  have h₀ : |(horiz x) 0| ≤ ‖horiz x‖ := by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (horiz x) (0 : Fin 2))
  have h₁ : |(horiz x) 1| ≤ ‖horiz x‖ := by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (horiz x) (1 : Fin 2))
  have hy :
      horiz x ∈ ⋃ k : Fin (2 * N) × Fin (2 * N), gridSquare N l k :=
    grid_covers_box hl (horiz x)
      ⟨by linarith [(abs_le.mp h₀).1],
        by linarith [(abs_le.mp h₀).2]⟩
      ⟨by linarith [(abs_le.mp h₁).1],
        by linarith [(abs_le.mp h₁).2]⟩
  rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
  exact hx (Set.mem_iUnion.mpr ⟨k, hk⟩)

private theorem grid_exterior_comparison
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n) (N : ℕ) (lam g : ℝ)
    (hlam : 0 < lam) (hg : 0 < g) :
    n A (raised B g \ ⋃ k : Fin (2 * N) × Fin (2 * N),
      column (gridSquare N (lam * √g) k)) ≤
      n A (raised B g ∩
        {x | (N : ℝ) * lam * √g ≤ ‖horiz x‖}) := by
  classical
  have hApart := h.apart g hg
  have hCm :
      MeasurableSet (⋃ k : Fin (2 * N) × Fin (2 * N),
        column (gridSquare N (lam * √g) k)) :=
    MeasurableSet.iUnion fun k => measurable_grid_column N (lam * √g) k
  have hnorm : Continuous (fun x : Space3 => ‖horiz x‖) := by
    unfold horiz
    fun_prop
  have hrad :
      MeasurableSet {x : Space3 |
        (N : ℝ) * lam * √g ≤ ‖horiz x‖} :=
    (isClosed_le continuous_const hnorm).measurableSet
  have htarget :
      Apart A (raised B g ∩
        {x | (N : ℝ) * lam * √g ≤ ‖horiz x‖}) :=
    apart_subsets hApart hApart.measurable_left
      (hApart.measurable_right.inter hrad)
      (fun _ hx => hx) (fun _ hx => hx.1)
  refine hn.mono _ _ _ _ hApart.measurable_left
    (hApart.measurable_right.diff hCm) htarget (fun _ hx => hx) ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  change (N : ℝ) * lam * √g ≤ ‖horiz x‖
  calc
    (N : ℝ) * lam * √g = (N : ℝ) * (lam * √g) := mul_assoc _ _ _
    _ ≤ ‖horiz x‖ :=
      outside_grid_norm (mul_pos hlam (Real.sqrt_pos.2 hg)) x hx.2

private theorem counting_iUnion_le {ι : Type} [Fintype ι]
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n) {P Q : Set Space3} (hPQ : Apart P Q)
    (T : ι → Set Space3) (hT : ∀ i, MeasurableSet (T i))
    (hsub : ∀ i, T i ⊆ Q) :
    n P (⋃ i, T i) ≤ ∑ i, n P (T i) := by
  classical
  have hfinite : ∀ s : Finset ι,
      n P (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, n P (T i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using
          (le_of_eq (hn.empty_right P hPQ.measurable_left hPQ.bounded_left))
    | @insert a s ha ih =>
        have hUmeas : MeasurableSet (⋃ i ∈ s, T i) :=
          MeasurableSet.iUnion fun i =>
            MeasurableSet.iUnion fun _ => hT i
        have hUsub : (⋃ i ∈ s, T i) ⊆ Q :=
          Set.iUnion_subset fun i =>
            Set.iUnion_subset fun _ => hsub i
        have haApart : Apart P (T a) :=
          apart_subsets hPQ hPQ.measurable_left (hT a)
            (fun _ hx => hx) (hsub a)
        have hUApart : Apart P (⋃ i ∈ s, T i) :=
          apart_subsets hPQ hPQ.measurable_left hUmeas
            (fun _ hx => hx) hUsub
        have hset :
            (⋃ i ∈ insert a s, T i) = T a ∪ ⋃ i ∈ s, T i := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
          aesop
        rw [hset, Finset.sum_insert ha]
        exact
          (hn.union_right P (T a) (⋃ i ∈ s, T i) haApart hUApart).trans
            (add_le_add (le_refl _) ih)
  simpa using hfinite Finset.univ

/-- The counting axioms reduce a finite disjoint-column decomposition to
the rim terms and the receivers outside all columns. -/
private theorem counting_columns_bounds {ι : Type} [Fintype ι]
    {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞}
    (hn : IsCounting C₀ n) {P Q : Set Space3} (hPQ : Apart P Q)
    (C : ι → Set Space3) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    n P Q ≤
        (∑ i, n (P ∩ C i) (Q ∩ C i)) +
          (∑ i, n (P \ C i) (Q ∩ C i)) +
          n P (Q \ ⋃ i, C i) ∧
      (∑ i, n (P ∩ C i) (Q ∩ C i)) ≤
        n P Q + ∑ i, n (P \ C i) (Q ∩ C i) := by
  classical
  let P₀ : ι → Set Space3 := fun i => P ∩ C i
  let Q₀ : ι → Set Space3 := fun i => Q ∩ C i
  let U : Set Space3 := ⋃ i, C i
  have hPm : ∀ i, MeasurableSet (P₀ i) :=
    fun i => hPQ.measurable_left.inter (hC i)
  have hQm : ∀ i, MeasurableSet (Q₀ i) :=
    fun i => hPQ.measurable_right.inter (hC i)
  have hPum : MeasurableSet (⋃ i, P₀ i) := MeasurableSet.iUnion hPm
  have hQum : MeasurableSet (⋃ i, Q₀ i) := MeasurableSet.iUnion hQm
  have hPsub : (⋃ i, P₀ i) ⊆ P :=
    Set.iUnion_subset fun _ => fun _ hx => hx.1
  have hQsub : (⋃ i, Q₀ i) ⊆ Q :=
    Set.iUnion_subset fun _ => fun _ hx => hx.1
  have hPd : ∀ i j, i ≠ j → Disjoint (P₀ i) (P₀ j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact Set.disjoint_left.mp (hdisj i j hij) hx.2 hy.2
  have hQd : ∀ i j, i ≠ j → Disjoint (Q₀ i) (Q₀ j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact Set.disjoint_left.mp (hdisj i j hij) hx.2 hy.2
  have hApartUnion : Apart (⋃ i, P₀ i) (⋃ i, Q₀ i) :=
    apart_subsets hPQ hPum hQum hPsub hQsub
  have hblocks :=
    hn.blocks ι P₀ Q₀ hPm hQm hPd hQd hApartUnion
  have hmono : n (⋃ i, P₀ i) (⋃ i, Q₀ i) ≤ n P Q :=
    hn.mono _ _ _ _ hPum hQum hPQ hPsub hQsub
  have hcross : ∀ i,
      n (⋃ j, ⋃ (_ : j ≠ i), P₀ j) (Q₀ i) ≤
        n (P \ C i) (Q₀ i) := by
    intro i
    have hM : MeasurableSet (⋃ j, ⋃ (_ : j ≠ i), P₀ j) :=
      MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun _ => hPm j
    have hsub :
        (⋃ j, ⋃ (_ : j ≠ i), P₀ j) ⊆ P \ C i := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hji, hx⟩
      refine ⟨hx.1, ?_⟩
      intro hxi
      exact Set.disjoint_left.mp (hdisj j i hji) hx.2 hxi
    have hApart : Apart (P \ C i) (Q₀ i) :=
      apart_subsets hPQ (hPQ.measurable_left.diff (hC i)) (hQm i)
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    exact hn.mono _ _ _ _ hM (hQm i) hApart hsub (fun _ hx => hx)
  have hlower :
      (∑ i, n (P₀ i) (Q₀ i)) ≤
        n P Q + ∑ i, n (P \ C i) (Q₀ i) := by
    exact hblocks.trans
      (add_le_add hmono (Finset.sum_le_sum fun i _ => hcross i))
  have hsource : ∀ i,
      n P (Q₀ i) ≤ n (P₀ i) (Q₀ i) + n (P \ C i) (Q₀ i) := by
    intro i
    have hApart₁ : Apart (P₀ i) (Q₀ i) :=
      apart_subsets hPQ (hPm i) (hQm i)
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    have hApart₂ : Apart (P \ C i) (Q₀ i) :=
      apart_subsets hPQ (hPQ.measurable_left.diff (hC i)) (hQm i)
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    have hsplit : P₀ i ∪ (P \ C i) = P := by
      ext x
      change ((x ∈ P ∧ x ∈ C i) ∨ (x ∈ P ∧ x ∉ C i)) ↔ x ∈ P
      tauto
    have hs := hn.union_left (P₀ i) (P \ C i) (Q₀ i) hApart₁ hApart₂
    rw [hsplit] at hs
    exact hs
  have hsum :
      (∑ i, n P (Q₀ i)) ≤
        (∑ i, n (P₀ i) (Q₀ i)) +
          ∑ i, n (P \ C i) (Q₀ i) := by
    calc
      (∑ i, n P (Q₀ i)) ≤
          ∑ i, (n (P₀ i) (Q₀ i) + n (P \ C i) (Q₀ i)) :=
        Finset.sum_le_sum fun i _ => hsource i
      _ = _ := by rw [Finset.sum_add_distrib]
  have hUm : MeasurableSet U := MeasurableSet.iUnion hC
  have hOutApart : Apart P (Q \ U) :=
    apart_subsets hPQ hPQ.measurable_left (hPQ.measurable_right.diff hUm)
      (fun _ hx => hx) (fun _ hx => hx.1)
  have hReceiverApart : Apart P (⋃ i, Q₀ i) :=
    apart_subsets hPQ hPQ.measurable_left hQum
      (fun _ hx => hx) hQsub
  have hdecomp : Q = (⋃ i, Q₀ i) ∪ (Q \ U) := by
    ext x
    constructor
    · intro hx
      by_cases hxu : x ∈ U
      · rcases Set.mem_iUnion.mp hxu with ⟨i, hi⟩
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, ⟨hx, hi⟩⟩)
      · exact Or.inr ⟨hx, hxu⟩
    · intro hx
      rcases hx with hx | hx
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact hi.1
      · exact hx.1
  have hupper :
      n P Q ≤
        (∑ i, n (P₀ i) (Q₀ i)) +
          (∑ i, n (P \ C i) (Q₀ i)) +
          n P (Q \ U) := by
    calc
      n P Q = n P ((⋃ i, Q₀ i) ∪ (Q \ U)) :=
        congrArg (n P) hdecomp
      _ ≤ n P (⋃ i, Q₀ i) + n P (Q \ U) :=
        hn.union_right P (⋃ i, Q₀ i) (Q \ U) hReceiverApart hOutApart
      _ ≤ (∑ i, n P (Q₀ i)) + n P (Q \ U) :=
        add_le_add
          (counting_iUnion_le hn hPQ Q₀ hQm (fun _ => fun _ hx => hx.1))
          (le_refl _)
      _ ≤
          ((∑ i, n (P₀ i) (Q₀ i)) +
            ∑ i, n (P \ C i) (Q₀ i)) + n P (Q \ U) :=
        add_le_add hsum (le_refl _)
  exact ⟨hupper, hlower⟩

/-- A scalar choice of the height cutoff for the rim estimate. -/
private theorem rim_scale_parameters
    (T M lam : ℝ) (hT : 0 ≤ T) (hM : 1 ≤ M) (hlam : 0 < lam)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g₂ > 0, ∀ g : ℝ, 0 < g → g < g₂ →
      g < 1 ∧ ∃ J : ℕ,
        lam * √g ≤ (2 : ℝ) ^ J * g ∧
        M ≤ (2 : ℝ) ^ J * g ∧
        T * (lam * √g / g + (J : ℝ) + 1) ≤ δ / g := by
  let H : ℝ := M + lam
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith
  have hH0 : 0 ≤ H := by linarith
  have hMH : M ≤ H := by
    dsimp [H]
    linarith
  have hlamH : lam ≤ H := by
    dsimp [H]
    linarith
  let D : ℝ := lam + 2 * H + 3
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hden : 0 < T * D + 1 := by
    nlinarith [mul_nonneg hT hD.le]
  let a : ℝ := δ / (T * D + 1)
  have ha : 0 < a := div_pos hδ hden
  refine ⟨min 1 (a ^ 2), by positivity, ?_⟩
  intro g hg hgg
  have hg1 : g < 1 :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hga : g < a ^ 2 :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  let s : ℝ := √g
  have hs : 0 < s := Real.sqrt_pos.2 hg
  have hsq : s ^ 2 = g := Real.sq_sqrt hg.le
  have hs1 : s ≤ 1 := by
    nlinarith [sq_nonneg (s - 1)]
  have hsa : s < a := by
    by_contra hnot
    have has : a ≤ s := le_of_not_gt hnot
    have hm := mul_self_le_mul_self ha.le has
    nlinarith only [hm, hsq, hga]
  have hgs : g ≤ s := by
    have hm := mul_nonneg hs.le (sub_nonneg.mpr hs1)
    nlinarith only [hm, hsq]
  let k : ℕ := ⌈H / s⌉₊
  have hklo : H / s ≤ (k : ℝ) := Nat.le_ceil (H / s)
  have hkup : (k : ℝ) < H / s + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hH0 hs.le)
  have hkH : H ≤ (k : ℝ) * s :=
    (div_le_iff₀ hs).1 hklo
  have hks : (k : ℝ) * s ≤ H + s := by
    have hm := mul_lt_mul_of_pos_right hkup hs
    have hc := div_mul_cancel₀ H hs.ne'
    nlinarith only [hm, hc]
  have hkHg : (k : ℝ) * g ≤ H * s + g := by
    calc
      (k : ℝ) * g = ((k : ℝ) * s) * s := by
        rw [← hsq]
        ring
      _ ≤ (H + s) * s :=
        mul_le_mul_of_nonneg_right hks hs.le
      _ = H * s + g := by
        nlinarith only [hsq]
  have hsqH : H ^ 2 ≤ (k : ℝ) ^ 2 * g := by
    have hm := mul_self_le_mul_self hH0 hkH
    calc
      H ^ 2 ≤ ((k : ℝ) * s) ^ 2 := by
        nlinarith only [hm]
      _ = (k : ℝ) ^ 2 * g := by
        rw [mul_pow, hsq]
  let J : ℕ := 2 * k
  have hpow : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ J := by
    have hp : 2 * (k : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * k) := by
      exact_mod_cast (Nat.two_mul_sq_add_one_le_two_pow_two_mul k)
    dsimp [J]
    nlinarith [sq_nonneg (k : ℝ)]
  have hHsq : H ≤ H ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hH hH0
    nlinarith only [hm]
  have hcut : H ≤ (2 : ℝ) ^ J * g :=
    hHsq.trans
      (hsqH.trans (mul_le_mul_of_nonneg_right hpow hg.le))
  have hside : lam * √g ≤ H := by
    change lam * s ≤ H
    calc
      lam * s ≤ lam * 1 :=
        mul_le_mul_of_nonneg_left hs1 hlam.le
      _ = lam := mul_one _
      _ ≤ H := hlamH
  refine ⟨hg1, J, hside.trans hcut, hMH.trans hcut, ?_⟩
  have hJg : (J : ℝ) * g ≤ 2 * H * s + 2 * g := by
    dsimp [J]
    push_cast
    nlinarith only [hkHg]
  have hinner :
      lam * s + (J : ℝ) * g + g ≤ D * s := by
    dsimp [D]
    nlinarith only [hJg, hgs]
  have htotal :
      T * (lam * s + (J : ℝ) * g + g) ≤ T * D * s := by
    calc
      T * (lam * s + (J : ℝ) * g + g) ≤ T * (D * s) :=
        mul_le_mul_of_nonneg_left hinner hT
      _ = T * D * s := (mul_assoc _ _ _).symm
  have haeq : a * (T * D + 1) = δ := by
    dsimp [a]
    exact div_mul_cancel₀ δ hden.ne'
  have hsmall : T * D * s ≤ δ := by
    have hta : T * D * s ≤ T * D * a :=
      mul_le_mul_of_nonneg_left hsa.le (mul_nonneg hT hD.le)
    have hat : T * D * a ≤ δ := by
      nlinarith only [haeq, ha.le]
    exact hta.trans hat
  apply (le_div_iff₀ hg).2
  calc
    T * (lam * √g / g + (J : ℝ) + 1) * g =
        T * (lam * s + (J : ℝ) * g + g) := by
      rw [mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ hg.ne', one_mul]
    _ ≤ T * D * s := htotal
    _ ≤ δ := hsmall

/-- For a fixed finite grid, the sum of the rim terms is negligible
compared with `1 / g`, uniformly over the counting functions. -/
private theorem grid_rim_estimate
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q)
    (N : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∀ δ > 0, ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
      ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞),
        IsCounting C₀ n →
        (∑ k : Fin (2 * N) × Fin (2 * N),
          n (A \ column (gridSquare N (lam * √g) k))
            (raised B g ∩ column (gridSquare N (lam * √g) k))) ≤
          ENNReal.ofReal (δ / g) * C₀ := by
  classical
  intro δ hδ
  obtain ⟨R, hR, hRb⟩ := h.bounded_right.exists_pos_norm_le
  let M : ℝ := R + 1
  let T : ℝ :=
    (Fintype.card (Fin (2 * N) × Fin (2 * N)) : ℝ) * 200000
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  obtain ⟨g₂, hg₂, hparams⟩ :=
    rim_scale_parameters T M lam hT hM hlam δ hδ
  refine ⟨g₂, hg₂, ?_⟩
  intro g hg hgg C₀ n hn
  obtain ⟨hg1, J, hJl, hJM, hcoef⟩ := hparams g hg hgg
  have hheight : ∀ x ∈ raised B g, g ≤ x 2 ∧ x 2 ≤ M := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hc :
        (y + g • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
          y 2 + g := by
      simp
    rw [hc]
    have hycoord : |y 2| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le y (2 : Fin 3))
    have hyupper : y 2 ≤ R :=
      (abs_le.mp hycoord).2.trans (hRb y hy)
    constructor
    · linarith [h.above y hy]
    · change y 2 + g ≤ R + 1
      linarith
  have hApart := h.apart g hg
  have hl : 0 < lam * √g := mul_pos hlam (Real.sqrt_pos.2 hg)
  have hEach (k : Fin (2 * N) × Fin (2 * N)) :
      n (A \ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k)) ≤
        ENNReal.ofReal (200000 * (lam * √g / g + (J : ℝ) + 1)) * C₀ := by
    have hCm := measurable_grid_column N (lam * √g) k
    have hAk :
        Apart (A \ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k)) :=
      apart_subsets hApart
        (h.measurable_left.diff hCm)
        (hApart.measurable_right.inter hCm)
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    refine hn.le_rim _ _ hAk
      !₂[((k.1 : ℕ) - (N : ℝ)) * (lam * √g),
        ((k.2 : ℕ) - (N : ℝ)) * (lam * √g)]
      (lam * √g) g hl hg J hJl ?_ ?_
    · intro x hx
      exact ⟨hx.2, (hheight x hx.1).1, (hheight x hx.1).2.trans hJM⟩
    · intro y hy
      exact ⟨h.below y hy.1, hy.2⟩
  let b : ℝ := lam * √g / g + (J : ℝ) + 1
  calc
    (∑ k : Fin (2 * N) × Fin (2 * N),
        n (A \ column (gridSquare N (lam * √g) k))
          (raised B g ∩ column (gridSquare N (lam * √g) k))) ≤
        ∑ _k : Fin (2 * N) × Fin (2 * N),
          ENNReal.ofReal (200000 * b) * C₀ :=
      Finset.sum_le_sum fun k _ => hEach k
    _ =
        (Fintype.card (Fin (2 * N) × Fin (2 * N)) : ℝ≥0∞) *
          (ENNReal.ofReal (200000 * b) * C₀) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (T * b) * C₀ := by
      dsimp [T]
      rw [mul_assoc
        (Fintype.card (Fin (2 * N) × Fin (2 * N)) : ℝ) 200000 b]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal (δ / g) * C₀ :=
      mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hcoef) zero_le

/-- The remaining quantitative estimate: the rim sum is negligible, and
adding the uncovered receivers costs only the exterior bound. -/
private theorem grid_remainder_estimates
    {A B : Set Space3} {f q : Plane → ℝ}
    {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ K > 0, ∀ (N : ℕ) (lam : ℝ), 0 < lam → 1 ≤ N * lam →
      ∀ δ > 0, ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
        ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞),
          IsCounting C₀ n →
          let C : (Fin (2 * N) × Fin (2 * N)) → Set Space3 :=
            fun k => column (gridSquare N (lam * √g) k)
          let E := ∑ k, n (A \ C k) (raised B g ∩ C k)
          E + n A (raised B g \ ⋃ k, C k) ≤
              ENNReal.ofReal ((K / (N * lam) ^ 2 + δ) / g) * C₀ ∧
            E ≤ ENNReal.ofReal (δ / g) * C₀ := by
  classical
  obtain ⟨K, hK, g₁, hg₁, hext⟩ := h.exterior_le
  refine ⟨K, hK, ?_⟩
  intro N lam hlam hN δ hδ
  obtain ⟨gr, hgr, hrim⟩ :=
    grid_rim_estimate h N lam hlam (δ / 2) (half_pos hδ)
  refine ⟨min gr (min g₁ (δ / (2 * K))), ?_, ?_⟩
  · exact lt_min hgr (lt_min hg₁ (by positivity))
  intro g hg hgg C₀ n hn
  have hgrest : g < min g₁ (δ / (2 * K)) :=
    lt_of_lt_of_le hgg (min_le_right _ _)
  have hggr : g < gr :=
    lt_of_lt_of_le hgg (min_le_left _ _)
  have hgg₁ : g < g₁ :=
    lt_of_lt_of_le hgrest (min_le_left _ _)
  have hgsmall : g < δ / (2 * K) :=
    lt_of_lt_of_le hgrest (min_le_right _ _)
  let C : (Fin (2 * N) × Fin (2 * N)) → Set Space3 :=
    fun k => column (gridSquare N (lam * √g) k)
  let E : ℝ≥0∞ := ∑ k, n (A \ C k) (raised B g ∩ C k)
  change E + n A (raised B g \ ⋃ k, C k) ≤
      ENNReal.ofReal ((K / (N * lam) ^ 2 + δ) / g) * C₀ ∧
    E ≤ ENNReal.ofReal (δ / g) * C₀
  have hEr : E ≤ ENNReal.ofReal ((δ / 2) / g) * C₀ :=
    hrim g hg hggr C₀ n hn
  have hExt :
      n A (raised B g \ ⋃ k, C k) ≤
        ENNReal.ofReal (K / ((N * lam) ^ 2 * g) + K) * C₀ :=
    (grid_exterior_comparison h hn N lam g hlam hg).trans
      (hext g hg hgg₁ (N * lam) hN C₀ n hn)
  have hKg : K * g ≤ δ / 2 := by
    have hmul :
        g * (2 * K) < δ :=
      (lt_div_iff₀ (by positivity : 0 < 2 * K)).1 hgsmall
    nlinarith
  have hKterm : K ≤ (δ / 2) / g :=
    (le_div_iff₀ hg).2 hKg
  have hcoeff :
      (δ / 2) / g + (K / ((N * lam) ^ 2 * g) + K) ≤
        (K / (N * lam) ^ 2 + δ) / g := by
    calc
      (δ / 2) / g + (K / ((N * lam) ^ 2 * g) + K) ≤
          (δ / 2) / g +
            (K / ((N * lam) ^ 2 * g) + (δ / 2) / g) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) hKterm)
      _ = (K / (N * lam) ^ 2 + δ) / g := by
        rw [← div_div]
        ring
  constructor
  · calc
      E + n A (raised B g \ ⋃ k, C k) ≤
          ENNReal.ofReal ((δ / 2) / g) * C₀ +
            ENNReal.ofReal (K / ((N * lam) ^ 2 * g) + K) * C₀ :=
        add_le_add hEr hExt
      _ =
          (ENNReal.ofReal ((δ / 2) / g) +
            ENNReal.ofReal (K / ((N * lam) ^ 2 * g) + K)) * C₀ :=
        (add_mul _ _ _).symm
      _ =
          ENNReal.ofReal
            ((δ / 2) / g + (K / ((N * lam) ^ 2 * g) + K)) * C₀ := by
        rw [ENNReal.ofReal_add
          (show 0 ≤ (δ / 2) / g by positivity)
          (show 0 ≤ K / ((N * lam) ^ 2 * g) + K by positivity)]
      _ ≤ ENNReal.ofReal ((K / (N * lam) ^ 2 + δ) / g) * C₀ :=
        mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal hcoeff) zero_le
  · have hδg : (δ / 2) / g ≤ δ / g :=
      div_le_div_of_nonneg_right (by linarith) hg.le
    exact hEr.trans
      (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hδg) zero_le)

theorem NearContact.grid_split {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) :
    ∃ K > 0, ∀ (N : ℕ) (lam : ℝ), 0 < lam → 1 ≤ N * lam → ∀ δ > 0, ∃ g₂ > 0, ∀ g, 0 < g → g < g₂ →
      ∀ (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞), IsCounting C₀ n →
        let S := ∑ k, n (A ∩ column (gridSquare N (lam * √g) k)) (raised B g ∩ column (gridSquare N (lam * √g) k))
        n A (raised B g) ≤ S + ENNReal.ofReal ((K / (N * lam) ^ 2 + δ) / g) * C₀ ∧
        S ≤ n A (raised B g) + ENNReal.ofReal (δ / g) * C₀ := by
  classical
  obtain ⟨K, hK, hrem⟩ := grid_remainder_estimates h
  refine ⟨K, hK, ?_⟩
  intro N lam hlam hN δ hδ
  obtain ⟨g₂, hg₂, hest⟩ := hrem N lam hlam hN δ hδ
  refine ⟨g₂, hg₂, ?_⟩
  intro g hg hgg C₀ n hn
  let C : (Fin (2 * N) × Fin (2 * N)) → Set Space3 :=
    fun k => column (gridSquare N (lam * √g) k)
  have hl : 0 < lam * √g := mul_pos hlam (Real.sqrt_pos.2 hg)
  have hbounds :=
    counting_columns_bounds hn (h.apart g hg) C
      (fun k => measurable_grid_column N (lam * √g) k)
      (fun i j hij => grid_column_disjoint hl i j hij)
  have herrors := hest g hg hgg C₀ n hn
  constructor
  · calc
      n A (raised B g) ≤
          (∑ k, n (A ∩ C k) (raised B g ∩ C k)) +
            (∑ k, n (A \ C k) (raised B g ∩ C k)) +
            n A (raised B g \ ⋃ k, C k) :=
        hbounds.1
      _ =
          (∑ k, n (A ∩ C k) (raised B g ∩ C k)) +
            ((∑ k, n (A \ C k) (raised B g ∩ C k)) +
              n A (raised B g \ ⋃ k, C k)) :=
        add_assoc _ _ _
      _ ≤
          (∑ k, n (A ∩ C k) (raised B g ∩ C k)) +
            ENNReal.ofReal ((K / (N * lam) ^ 2 + δ) / g) * C₀ :=
        add_le_add (le_refl _) herrors.1
  · exact hbounds.2.trans (add_le_add (le_refl _) herrors.2)

end MaxwellCapacity
