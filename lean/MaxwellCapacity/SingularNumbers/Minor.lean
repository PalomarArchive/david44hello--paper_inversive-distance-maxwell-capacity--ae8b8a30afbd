/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! A large minor of a rectangular matrix (Cauchy-Binet). -/

@[expose] public section

namespace MaxwellCapacity

private lemma card_orderEmb_le_pow (r n : ℕ) :
    Fintype.card (Fin r ↪o Fin n) ≤ 2 ^ n := by
  classical
  have hinj :
      Function.Injective (fun T : Fin r ↪o Fin n => Set.range T) := by
    intro T U h
    simpa only [OrderEmbedding.range_inj] using h
  calc
    Fintype.card (Fin r ↪o Fin n) ≤ Fintype.card (Set (Fin n)) :=
      Fintype.card_le_of_injective _ hinj
    _ = 2 ^ n := by simp

/-- Expand the determinant of a rectangular product, before grouping maps
according to their ranges. -/
private lemma det_mul_eq_sum_maps (r n : ℕ)
    (A : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    (A * B).det =
      ∑ p : Fin r → Fin n,
        (∏ i, B (p i) i) * (A.submatrix id p).det := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro σ hσ
  ring

/-- A repeated column makes the corresponding determinant vanish.

This proof uses the supplied square-matrix cancellation lemma, with a map
collapsing two equal columns. -/
private lemma det_submatrix_eq_zero_of_not_injective
    (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ)
    (p : Fin r → Fin n) (hp : ¬ Function.Injective p) :
    (A.submatrix id p).det = 0 := by
  classical
  obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
    rw [Function.Injective] at hp
    push_neg at hp
    exact hp
  let q : Fin r → Fin r := fun k => if k = j then i else k
  have hq : ¬ Function.Bijective q := by
    intro h
    apply hij
    apply h.1
    simp [q, hij]
  have hpq (k : Fin r) : p (q k) = p k := by
    by_cases hk : k = j
    · subst k
      simpa [q] using hpij
    · simp only [q, if_neg hk]
  have hz :=
    Matrix.det_mul_aux
      (M := A.submatrix id p)
      (N := fun _ _ => (1 : ℝ))
      (p := q) hq
  simpa only [Matrix.det_apply', Matrix.submatrix_apply, id_eq, hpq, mul_one]
    using hz

/-- Enumerate the image of an injective map in increasing order. -/
private lemma exists_orderEmb_factor (r n : ℕ)
    (p : Fin r → Fin n) (hp : Function.Injective p) :
    ∃ (T : Fin r ↪o Fin n) (q : Fin r → Fin r),
      Function.Injective q ∧ (fun i => T (q i)) = p := by
  classical
  let s : Finset (Fin n) := Finset.univ.image p
  have hs : s.card = r := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hp]
    simp
  let p' : Fin r → s := fun i =>
    ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let e : Fin r ≃o s := s.orderIsoOfFin hs
  let T : Fin r ↪o Fin n := s.orderEmbOfFin hs
  let q : Fin r → Fin r := fun i => e.symm (p' i)
  have hfac (i : Fin r) : T (q i) = p i := by
    change ((e (e.symm (p' i)) : s) : Fin n) = p i
    exact congrArg Subtype.val (e.apply_symm_apply (p' i))
  refine ⟨T, q, ?_, funext hfac⟩
  intro i j hij
  apply hp
  calc
    p i = T (q i) := (hfac i).symm
    _ = T (q j) := congrArg T hij
    _ = p j := hfac j

/-- Only injective maps contribute. Each such map factors uniquely through
the increasing enumeration of its range. The inner sum may include all
self-maps because its noninjective terms also vanish. -/
private lemma sum_maps_eq_sum_orderEmb (r n : ℕ)
    (f : (Fin r → Fin n) → ℝ)
    (hf : ∀ p, ¬ Function.Injective p → f p = 0) :
    (∑ p : Fin r → Fin n, f p) =
      ∑ T : Fin r ↪o Fin n,
        ∑ q : Fin r → Fin r, f (fun i => T (q i)) := by
  classical
  let s : Finset (Fin r → Fin n) :=
    Finset.univ.filter (fun p => Function.Injective p)
  let t : Finset ((Fin r ↪o Fin n) × (Fin r → Fin r)) :=
    Finset.univ.filter (fun x => Function.Injective x.2)
  let g : ((Fin r ↪o Fin n) × (Fin r → Fin r)) → (Fin r → Fin n) :=
    fun x i => x.1 (x.2 i)

  have hzero (x : (Fin r ↪o Fin n) × (Fin r → Fin r))
      (hx : ¬ Function.Injective x.2) : f (g x) = 0 := by
    apply hf
    intro h
    apply hx
    intro i j hij
    apply h
    change x.1 (x.2 i) = x.1 (x.2 j)
    exact congrArg x.1 hij

  have hrange (x : (Fin r ↪o Fin n) × (Fin r → Fin r))
      (hx : Function.Injective x.2) :
      Set.range (g x) = Set.range x.1 := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x.2 i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (Finite.surjective_of_injective hx) i
      exact ⟨j, congrArg x.1 hj⟩

  have hgmem : ∀ x ∈ t, g x ∈ s := by
    intro x hx
    have hq : Function.Injective x.2 := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, x.1.injective.comp hq⟩

  have hginj : ∀ x ∈ t, ∀ y ∈ t, g x = g y → x = y := by
    intro x hx y hy hxy
    have hxq : Function.Injective x.2 := (Finset.mem_filter.mp hx).2
    have hyq : Function.Injective y.2 := (Finset.mem_filter.mp hy).2
    have hr : Set.range x.1 = Set.range y.1 := by
      calc
        Set.range x.1 = Set.range (g x) := (hrange x hxq).symm
        _ = Set.range (g y) :=
          congrArg (fun p : Fin r → Fin n => Set.range p) hxy
        _ = Set.range y.1 := hrange y hyq
    have hT : x.1 = y.1 := by
      simpa only [OrderEmbedding.range_inj] using hr
    refine Prod.ext hT ?_
    funext i
    apply x.1.injective
    have hi := congrFun hxy i
    change x.1 (x.2 i) = y.1 (y.2 i) at hi
    rw [← hT] at hi
    exact hi

  have hgsurj : ∀ p ∈ s, ∃ x ∈ t, g x = p := by
    intro p hp
    obtain ⟨T, q, hq, hfac⟩ :=
      exists_orderEmb_factor r n p (Finset.mem_filter.mp hp).2
    refine ⟨(T, q), ?_, hfac⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩

  have hsum :
      (∑ x ∈ t, f (g x)) = ∑ p ∈ s, f p := by
    refine Finset.sum_bij (fun x _ => g x) ?_ ?_ ?_ ?_
    · exact hgmem
    · exact hginj
    · intro p hp
      obtain ⟨x, hx, hxp⟩ := hgsurj p hp
      exact ⟨x, hx, hxp⟩
    · intro x hx
      rfl

  have hs : (∑ p ∈ s, f p) = ∑ p : Fin r → Fin n, f p := by
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hinj : Function.Injective p
    · rw [if_pos hinj]
    · rw [if_neg hinj, hf p hinj]

  have ht :
      (∑ x ∈ t, f (g x)) =
        ∑ x : (Fin r ↪o Fin n) × (Fin r → Fin r), f (g x) := by
    dsimp only [t]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hinj : Function.Injective x.2
    · rw [if_pos hinj]
    · rw [if_neg hinj, hzero x hinj]

  calc
    (∑ p : Fin r → Fin n, f p) = ∑ p ∈ s, f p := hs.symm
    _ = ∑ x ∈ t, f (g x) := hsum.symm
    _ = ∑ x : (Fin r ↪o Fin n) × (Fin r → Fin r), f (g x) := ht
    _ = ∑ T : Fin r ↪o Fin n,
          ∑ q : Fin r → Fin r, f (fun i => T (q i)) := by
      simp only [Fintype.sum_prod_type, g]

theorem det_mul_transpose_eq_sum (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ) :
    (A * A.transpose).det = ∑ T : Fin r ↪o Fin n, (A.submatrix id T).det ^ 2 := by
  classical
  calc
    (A * A.transpose).det =
        ∑ p : Fin r → Fin n,
          (∏ i, A i (p i)) * (A.submatrix id p).det := by
      simpa only [Matrix.transpose_apply] using
        det_mul_eq_sum_maps r n A A.transpose
    _ = ∑ T : Fin r ↪o Fin n,
          ∑ q : Fin r → Fin r,
            (∏ i, A i (T (q i))) *
              (A.submatrix id (fun i => T (q i))).det := by
      exact sum_maps_eq_sum_orderEmb r n
        (fun p => (∏ i, A i (p i)) * (A.submatrix id p).det)
        (by
          intro p hp
          rw [det_submatrix_eq_zero_of_not_injective r n A p hp, mul_zero])
    _ = ∑ T : Fin r ↪o Fin n, (A.submatrix id T).det ^ 2 := by
      apply Finset.sum_congr rfl
      intro T hT
      have h := det_mul_eq_sum_maps r r
        (A.submatrix id T) (A.submatrix id T).transpose
      rw [Matrix.det_mul, Matrix.det_transpose] at h
      have hsub (q : Fin r → Fin r) :
          (A.submatrix id T).submatrix id q =
            A.submatrix id (fun i => T (q i)) := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq]
      simp_rw [hsub] at h
      simpa only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, pow_two]
        using h.symm

theorem exists_large_minor (r n : ℕ) (hrn : r ≤ n) (A : Matrix (Fin r) (Fin n) ℝ) :
    ∃ T : Fin r ↪o Fin n, (A * A.transpose).det ≤ 2 ^ n * (A.submatrix id T).det ^ 2 := by
  letI : Nonempty (Fin r ↪o Fin n) := ⟨Fin.castLEOrderEmb hrn⟩
  obtain ⟨T, _, hT⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset (Fin r ↪o Fin n))
      (fun S => (A.submatrix id S).det ^ 2)
      Finset.univ_nonempty
  have hsum :
      (∑ S : Fin r ↪o Fin n, (A.submatrix id S).det ^ 2) ≤
        (Fintype.card (Fin r ↪o Fin n) : ℝ) * (A.submatrix id T).det ^ 2 := by
    calc
      (∑ S : Fin r ↪o Fin n, (A.submatrix id S).det ^ 2) ≤
          ∑ _S : Fin r ↪o Fin n, (A.submatrix id T).det ^ 2 := by
            exact Finset.sum_le_sum (fun S hS => hT S hS)
      _ = (Fintype.card (Fin r ↪o Fin n) : ℝ) *
          (A.submatrix id T).det ^ 2 := by
            simp [nsmul_eq_mul]
  have hcard :
      (Fintype.card (Fin r ↪o Fin n) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast card_orderEmb_le_pow r n
  refine ⟨T, ?_⟩
  rw [det_mul_transpose_eq_sum]
  exact hsum.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))

end MaxwellCapacity
