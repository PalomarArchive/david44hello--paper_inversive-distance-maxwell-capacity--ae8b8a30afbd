/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs
public import MaxwellCapacity.SingularNumbers.SNumBridge
public import MaxwellCapacity.Waves.Transport

/-! The counting functions of integral operators between sets obey the rules. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MaxwellCapacity

private theorem family_encard_toENNReal_mono {A B : Set ℕ} (h : A ⊆ B) :
    (A.encard : ℝ≥0∞) ≤ (B.encard : ℝ≥0∞) := by
  have hc := Set.encard_le_encard h
  exact_mod_cast hc

/-- An antitone sequence has at most `m` counted indices precisely when index `m`
does not exceed the threshold. -/
private theorem countAbove_le_nat_iff {s : ℕ → ℝ} (hs : Antitone s)
    (t : ℝ) (m : ℕ) :
    countAbove s t ≤ (m : ℝ≥0∞) ↔ s m ≤ Real.exp (-t) := by
  constructor
  · intro h
    by_contra hnot
    have hlt : Real.exp (-t) < s m := lt_of_not_ge hnot
    have hsub :
        (↑(Finset.range (m + 1)) : Set ℕ) ⊆
          {n : ℕ | Real.exp (-t) < s n} := by
      intro n hn
      have hn' : n < m + 1 := Finset.mem_range.mp hn
      exact lt_of_lt_of_le hlt (hs (by omega))
    have hcard :
        ((m + 1 : ℕ) : ℝ≥0∞) ≤ countAbove s t := by
      have hc := family_encard_toENNReal_mono hsub
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hc
      simpa [countAbove] using hc
    have hbad : m + 1 ≤ m := by
      exact_mod_cast hcard.trans h
    omega
  · intro h
    have hsub :
        {n : ℕ | Real.exp (-t) < s n} ⊆
          (↑(Finset.range m) : Set ℕ) := by
      intro n hn
      apply Finset.mem_range.mpr
      by_contra hnm
      have hmn : m ≤ n := by omega
      exact (not_lt_of_ge ((hs hmn).trans h)) hn
    have hc := family_encard_toENNReal_mono hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hc
    simpa [countAbove] using hc

/-- If infinitely many indices of an antitone sequence are counted, every
index is above the threshold. -/
private theorem countAbove_lt_of_eq_top {s : ℕ → ℝ} (hs : Antitone s)
    {t : ℝ} (h : countAbove s t = ⊤) (m : ℕ) :
    Real.exp (-t) < s m := by
  by_contra hn
  have hle : countAbove s t ≤ (m : ℝ≥0∞) :=
    (countAbove_le_nat_iff hs t m).2 (le_of_not_gt hn)
  simpa [h] using hle

private theorem family_nat_le_countAbove {s : ℕ → ℝ} (t : ℝ) (m : ℕ)
    (h : ∀ n, n < m → Real.exp (-t) < s n) :
    (m : ℝ≥0∞) ≤ countAbove s t := by
  have hsub :
      (↑(Finset.range m) : Set ℕ) ⊆
        {n : ℕ | Real.exp (-t) < s n} := by
    intro n hn
    exact h n (Finset.mem_range.mp hn)
  have hc := family_encard_toENNReal_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hc
  simpa [countAbove] using hc

private theorem family_countAbove_top_or_nat (s : ℕ → ℝ) (t : ℝ) :
    countAbove s t = ⊤ ∨ ∃ m : ℕ, countAbove s t = (m : ℝ≥0∞) := by
  unfold countAbove
  cases Set.encard {n : ℕ | Real.exp (-t) < s n} using ENat.recTopCoe with
  | top => exact Or.inl (by simp)
  | coe m => exact Or.inr ⟨m, by simp⟩

private theorem family_countAbove_monotone (s : ℕ → ℝ) :
    Monotone (countAbove s) := by
  intro t u htu
  unfold countAbove
  apply family_encard_toENNReal_mono
  intro n hn
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg htu)) hn

private theorem family_countAbove_mono {s r : ℕ → ℝ}
    (h : ∀ n, s n ≤ r n) (t : ℝ) :
    countAbove s t ≤ countAbove r t := by
  unfold countAbove
  apply family_encard_toENNReal_mono
  intro n hn
  exact lt_of_lt_of_le hn (h n)

private theorem family_snum_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (n : ℕ) :
    snum (0 : E →L[ℂ] F) n = 0 := by
  apply le_antisymm
  · simpa only [norm_zero] using snum_le_norm (0 : E →L[ℂ] F) n
  · exact snum_nonneg _ n

private theorem family_countAbove_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (t : ℝ) :
    countAbove (snum (0 : E →L[ℂ] F)) t = 0 := by
  simp [countAbove, family_snum_zero,
    not_lt_of_ge (Real.exp_pos (-t)).le]

private theorem family_countAbove_add_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S T : E →L[ℂ] F) (t : ℝ) :
    countAbove (snum (S + T)) t ≤
      countAbove (snum S) (t + Real.log 2) +
        countAbove (snum T) (t + Real.log 2) := by
  rcases family_countAbove_top_or_nat (snum S) (t + Real.log 2) with
    hS | ⟨m, hm⟩
  · simp [hS]
  rcases family_countAbove_top_or_nat (snum T) (t + Real.log 2) with
    hT | ⟨n, hn⟩
  · simp [hT]
  have hSm : snum S m ≤ Real.exp (-(t + Real.log 2)) :=
    (countAbove_le_nat_iff (snum_antitone S) (t + Real.log 2) m).1 hm.le
  have hTn : snum T n ≤ Real.exp (-(t + Real.log 2)) :=
    (countAbove_le_nat_iff (snum_antitone T) (t + Real.log 2) n).1 hn.le
  have hexp :
      Real.exp (-(t + Real.log 2)) = Real.exp (-t) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  calc
    countAbove (snum (S + T)) t ≤ ((m + n : ℕ) : ℝ≥0∞) := by
      apply (countAbove_le_nat_iff (snum_antitone (S + T)) t (m + n)).2
      calc
        snum (S + T) (m + n) ≤ snum S m + snum T n :=
          snum_add_le S T m n
        _ ≤ Real.exp (-(t + Real.log 2)) +
              Real.exp (-(t + Real.log 2)) :=
          add_le_add hSm hTn
        _ = Real.exp (-t) := by
          simp only [hexp]
          ring
    _ = countAbove (snum S) (t + Real.log 2) +
          countAbove (snum T) (t + Real.log 2) := by
      simp only [hm, hn, Nat.cast_add]

private theorem family_countAbove_finset_sum_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} (T : ι → E →L[ℂ] F) (I : Finset ι) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ t,
      countAbove (snum (∑ i ∈ I, T i)) t ≤
        ∑ i ∈ I, countAbove (snum (T i)) (t + s) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, ?_⟩
      intro t
      simp [family_countAbove_zero]
  | @insert i I hi ih =>
      obtain ⟨s, hs, hbound⟩ := ih
      refine ⟨s + Real.log 2,
        add_nonneg hs (Real.log_nonneg (by norm_num)), ?_⟩
      intro t
      simp only [Finset.sum_insert hi]
      calc
        countAbove (snum (T i + ∑ j ∈ I, T j)) t ≤
            countAbove (snum (T i)) (t + Real.log 2) +
              countAbove (snum (∑ j ∈ I, T j)) (t + Real.log 2) :=
          family_countAbove_add_le (T i) (∑ j ∈ I, T j) t
        _ ≤ countAbove (snum (T i)) (t + (s + Real.log 2)) +
              ∑ j ∈ I, countAbove (snum (T j)) ((t + Real.log 2) + s) := by
          apply add_le_add
          · exact family_countAbove_monotone (snum (T i)) (by linarith)
          · exact hbound (t + Real.log 2)
        _ = countAbove (snum (T i)) (t + (s + Real.log 2)) +
              ∑ j ∈ I, countAbove (snum (T j)) (t + (s + Real.log 2)) := by
          have hshift : (t + Real.log 2) + s = t + (s + Real.log 2) := by
            ring
          simp only [hshift]

/-- The ideal inequality with contractive outer factors. -/
private theorem family_snum_compression_le
    {X Y Z W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (T : X →L[ℂ] Y) (R : Z →L[ℂ] W)
    (A : Z →L[ℂ] X) (B : Y →L[ℂ] W)
    (hR : R = B ∘L T ∘L A)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (n : ℕ) :
    snum R n ≤ snum T n := by
  calc
    snum R n = snum (B ∘L T ∘L A) n := by rw [hR]
    _ ≤ ‖B‖ * snum T n * ‖A‖ := snum_comp_comp_le B T A n
    _ ≤ ‖B‖ * snum T n * 1 :=
      mul_le_mul_of_nonneg_left hA
        (mul_nonneg (norm_nonneg B) (snum_nonneg T n))
    _ ≤ snum T n := by
      simpa only [mul_one, one_mul] using
        mul_le_mul_of_nonneg_right hB (snum_nonneg T n)

/-- Contractive precomposition does not increase singular numbers. -/
private theorem family_snum_precomp_le
    {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (T : X →L[ℂ] Y) (A : Z →L[ℂ] X)
    (hA : ‖A‖ ≤ 1) (n : ℕ) :
    snum (T ∘L A) n ≤ snum T n := by
  have hid : ‖ContinuousLinearMap.id ℂ Y‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp only [ContinuousLinearMap.id_apply, one_mul, le_refl]
  apply family_snum_compression_le T (T ∘L A) A
    (ContinuousLinearMap.id ℂ Y) ?_ hA hid n
  ext z
  rfl

/-- Counting a sum after isometric embeddings of its two target spaces. -/
private theorem family_countAbove_isometric_sum_le
    {X Y Z H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Y →ₗᵢ[ℂ] H) (B : Z →ₗᵢ[ℂ] H)
    (T : X →L[ℂ] Y) (R : X →L[ℂ] Z) (S : X →L[ℂ] H)
    (hS : S = (A.toContinuousLinearMap ∘L T) +
      (B.toContinuousLinearMap ∘L R))
    (t : ℝ) :
    countAbove (snum S) t ≤
      countAbove (snum T) (t + Real.log 2) +
        countAbove (snum R) (t + Real.log 2) := by
  have hAT : snum (A.toContinuousLinearMap ∘L T) = snum T := by
    funext n
    exact snum_isometry_comp A T n
  have hBR : snum (B.toContinuousLinearMap ∘L R) = snum R := by
    funext n
    exact snum_isometry_comp B R n
  calc
    countAbove (snum S) t =
        countAbove (snum ((A.toContinuousLinearMap ∘L T) +
          (B.toContinuousLinearMap ∘L R))) t := by rw [hS]
    _ ≤ countAbove (snum (A.toContinuousLinearMap ∘L T))
          (t + Real.log 2) +
        countAbove (snum (B.toContinuousLinearMap ∘L R))
          (t + Real.log 2) :=
      family_countAbove_add_le
        (A.toContinuousLinearMap ∘L T)
        (B.toContinuousLinearMap ∘L R) t
    _ = countAbove (snum T) (t + Real.log 2) +
          countAbove (snum R) (t + Real.log 2) := by
      rw [hAT, hBR]

/-- Counting a sum after contractive restrictions of its source. -/
private theorem family_countAbove_restricted_sum_le
    {X Y Z H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : X →L[ℂ] Y) (B : X →L[ℂ] Z)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (T : Y →L[ℂ] H) (R : Z →L[ℂ] H) (S : X →L[ℂ] H)
    (hS : S = (T ∘L A) + (R ∘L B)) (t : ℝ) :
    countAbove (snum S) t ≤
      countAbove (snum T) (t + Real.log 2) +
        countAbove (snum R) (t + Real.log 2) := by
  calc
    countAbove (snum S) t =
        countAbove (snum ((T ∘L A) + (R ∘L B))) t := by rw [hS]
    _ ≤ countAbove (snum (T ∘L A)) (t + Real.log 2) +
          countAbove (snum (R ∘L B)) (t + Real.log 2) :=
      family_countAbove_add_le (T ∘L A) (R ∘L B) t
    _ ≤ countAbove (snum T) (t + Real.log 2) +
          countAbove (snum R) (t + Real.log 2) :=
      add_le_add
        (family_countAbove_mono (family_snum_precomp_le T A hA)
          (t + Real.log 2))
        (family_countAbove_mono (family_snum_precomp_le R B hB)
          (t + Real.log 2))

private theorem family_uniform_gap {ι : Type*} [Fintype ι]
    (a : ℝ) (b : ι → ℝ) (hb : ∀ i, a < b i) :
    ∃ r : ℝ, a < r ∧ ∀ i, r < b i := by
  classical
  have haux (I : Finset ι) :
      ∃ r : ℝ, a < r ∧ ∀ i ∈ I, r < b i := by
    induction I using Finset.induction_on with
    | empty =>
        refine ⟨a + 1, by linarith, ?_⟩
        intro i hi
        simp at hi
    | @insert i I hi ih =>
        obtain ⟨r, har, hr⟩ := ih
        obtain ⟨q, haq, hqi⟩ := exists_between (hb i)
        refine ⟨min r q, ?_, ?_⟩
        · exact lt_min_iff.mpr ⟨har, haq⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with hji | hj
          · subst j
            exact lt_of_le_of_lt (min_le_right r q) hqi
          · exact lt_of_le_of_lt (min_le_left r q) (hr j hj)
  obtain ⟨r, har, hr⟩ := haux Finset.univ
  exact ⟨r, har, fun i => hr i (Finset.mem_univ i)⟩

private theorem family_orthogonal_norm_sum_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]
    {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)]
    (A : ∀ i, G i →ₗᵢ[ℂ] H)
    (hA : ∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0)
    (x : ∀ i, G i) :
    ‖∑ i, A i (x i)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  have horth : OrthogonalFamily ℂ G A := by
    intro i j hij v w
    exact hA i j hij v w
  simpa using horth.norm_sum x (Finset.univ : Finset ι)

/-- Orthogonal coercive subspaces combine with additive dimension. -/
private theorem family_orthogonal_coercive_subspace
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} [Fintype ι]
    {E' F' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, InnerProductSpace ℂ (E' i)]
    [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)]
    [∀ i, InnerProductSpace ℂ (F' i)]
    [∀ i, CompleteSpace (F' i)]
    (U : ∀ i, E' i →ₗᵢ[ℂ] E)
    (V : ∀ i, F' i →ₗᵢ[ℂ] F)
    (hU : ∀ i j, i ≠ j → ∀ x y, ⟪U i x, U j y⟫_ℂ = 0)
    (hV : ∀ i j, i ≠ j → ∀ x y, ⟪V i x, V j y⟫_ℂ = 0)
    (T : ∀ i, E' i →L[ℂ] F' i)
    (S : E →L[ℂ] F)
    (hS : ∀ i x, S (U i x) = V i (T i x))
    (W : ∀ i, Submodule ℂ (E' i))
    [∀ i, FiniteDimensional ℂ (W i)]
    (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ i, ∀ x ∈ W i, r * ‖x‖ ≤ ‖T i x‖) :
    ∃ Z : Submodule ℂ E,
      FiniteDimensional ℂ Z ∧
        Module.finrank ℂ Z = ∑ i, Module.finrank ℂ (W i) ∧
          ∀ x ∈ Z, r * ‖x‖ ≤ ‖S x‖ := by
  classical
  let L : (∀ i, W i) →ₗ[ℂ] E :=
    { toFun := fun x => ∑ i, U i (x i : E' i)
      map_add' := by
        intro x y
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.smul_sum] }
  have hLnorm (x : ∀ i, W i) :
      ‖L x‖ ^ 2 = ∑ i, ‖(x i : E' i)‖ ^ 2 := by
    exact family_orthogonal_norm_sum_sq U hU (fun i => (x i : E' i))
  have hLinj : Function.Injective L := by
    intro x y hxy
    have hz : L (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hsum : ∑ i, ‖((x - y) i : E' i)‖ ^ 2 = 0 := by
      rw [← hLnorm (x - y), hz]
      simp
    funext i
    apply Subtype.ext
    have hi : ‖((x - y) i : E' i)‖ ^ 2 ≤ 0 := by
      calc
        ‖((x - y) i : E' i)‖ ^ 2 ≤
            ∑ j, ‖((x - y) j : E' j)‖ ^ 2 :=
          Finset.single_le_sum
            (fun j _ => sq_nonneg ‖((x - y) j : E' j)‖)
            (Finset.mem_univ i)
        _ = 0 := hsum
    have hn0 : ‖(x i : E' i) - (y i : E' i)‖ = 0 := by
      change ‖(x i : E' i) - (y i : E' i)‖ ^ 2 ≤ 0 at hi
      nlinarith [norm_nonneg ((x i : E' i) - (y i : E' i))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  refine ⟨L.range, inferInstance, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_pi_fintype]
  · rintro z ⟨x, rfl⟩
    have hSsum :
        S (L x) = ∑ i, V i (T i (x i : E' i)) := by
      change S (∑ i, U i (x i : E' i)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hS i (x i : E' i)
    have hSnorm :
        ‖S (L x)‖ ^ 2 = ∑ i, ‖T i (x i : E' i)‖ ^ 2 := by
      rw [hSsum]
      exact family_orthogonal_norm_sum_sq V hV
        (fun i => T i (x i : E' i))
    have hsquares :
        ∑ i, (r * ‖(x i : E' i)‖) ^ 2 ≤
          ∑ i, ‖T i (x i : E' i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hci := hc i (x i : E' i) (x i).property
      have hmul := mul_le_mul hci hci
        (mul_nonneg hr (norm_nonneg (x i : E' i)))
        (norm_nonneg (T i (x i : E' i)))
      simpa only [pow_two] using hmul
    have hmul :
        (r * ‖L x‖) ^ 2 = ∑ i, (r * ‖(x i : E' i)‖) ^ 2 := by
      simp only [mul_pow]
      rw [hLnorm x, Finset.mul_sum]
    have hsq : (r * ‖L x‖) ^ 2 ≤ ‖S (L x)‖ ^ 2 := by
      rw [hmul, hSnorm]
      exact hsquares
    exact (sq_le_sq₀ (mul_nonneg hr (norm_nonneg (L x)))
      (norm_nonneg (S (L x)))).mp hsq

private theorem family_block_snum_strict
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} [Fintype ι]
    {E' F' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, InnerProductSpace ℂ (E' i)]
    [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)]
    [∀ i, InnerProductSpace ℂ (F' i)]
    [∀ i, CompleteSpace (F' i)]
    (U : ∀ i, E' i →ₗᵢ[ℂ] E)
    (V : ∀ i, F' i →ₗᵢ[ℂ] F)
    (hU : ∀ i j, i ≠ j → ∀ x y, ⟪U i x, U j y⟫_ℂ = 0)
    (hV : ∀ i j, i ≠ j → ∀ x y, ⟪V i x, V j y⟫_ℂ = 0)
    (T : ∀ i, E' i →L[ℂ] F' i)
    (S : E →L[ℂ] F)
    (hS : ∀ i x, S (U i x) = V i (T i x))
    (m : ι → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hm : ∀ i, ∀ n, n < m i → a < snum (T i) n)
    (hpos : 0 < ∑ i, m i) :
    a < snum S ((∑ i, m i) - 1) := by
  classical
  let b : ι → ℝ :=
    fun i => if m i = 0 then a + 1 else snum (T i) (m i - 1)
  have hb : ∀ i, a < b i := by
    intro i
    dsimp only [b]
    split_ifs with hi
    · linarith
    · exact hm i (m i - 1) (by omega)
  obtain ⟨r, har, hrb⟩ := family_uniform_gap a b hb
  have hr : 0 ≤ r := ha.trans har.le
  have hspaces : ∀ i, ∃ W : Submodule ℂ (E' i),
      FiniteDimensional ℂ W ∧ Module.finrank ℂ W = m i ∧
        ∀ x ∈ W, r * ‖x‖ ≤ ‖T i x‖ := by
    intro i
    by_cases hi : m i = 0
    · refine ⟨⊥, inferInstance, ?_, ?_⟩
      · simp [hi]
      · intro x hx
        have hx0 : x = 0 := by simpa using hx
        simp [hx0]
    · have hri : r < snum (T i) (m i - 1) := by
        simpa [b, hi] using hrb i
      obtain ⟨W, hfd, hdim, hcoercive⟩ :=
        exists_subspace_of_lt_snum (T i) (m i - 1) r hr hri
      refine ⟨W, hfd, ?_, hcoercive⟩
      omega
  choose W hfd hdim hcoercive using hspaces
  letI : ∀ i, FiniteDimensional ℂ (W i) := hfd
  obtain ⟨Z, hfdZ, hdimZ, hcoerciveZ⟩ :=
    family_orthogonal_coercive_subspace U V hU hV T S hS W r hr hcoercive
  letI : FiniteDimensional ℂ Z := hfdZ
  have hdimZ' : Module.finrank ℂ Z = ∑ i, m i := by
    calc
      Module.finrank ℂ Z = ∑ i, Module.finrank ℂ (W i) := hdimZ
      _ = ∑ i, m i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hdim i
  have hindex : (∑ i, m i) - 1 < Module.finrank ℂ Z := by
    rw [hdimZ']
    omega
  exact lt_of_lt_of_le har
    (le_snum_of_subspace S ((∑ i, m i) - 1) Z hindex hcoerciveZ)

/-- Orthogonal blocks: the counting functions add. -/
theorem sum_countAbove_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ι : Type*} [Fintype ι]
    {E' F' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)] [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℂ (F' i)] [∀ i, CompleteSpace (F' i)]
    (U : ∀ i, E' i →ₗᵢ[ℂ] E) (V : ∀ i, F' i →ₗᵢ[ℂ] F) (hU : ∀ i j, i ≠ j → ∀ x y, ⟪U i x, U j y⟫_ℂ = 0)
    (hV : ∀ i j, i ≠ j → ∀ x y, ⟪V i x, V j y⟫_ℂ = 0) (T : ∀ i, E' i →L[ℂ] F' i) (S : E →L[ℂ] F)
    (hS : ∀ i x, S (U i x) = V i (T i x)) (t : ℝ) :
    ∑ i, countAbove (snum (T i)) t ≤ countAbove (snum S) t := by
  classical
  have hchoice (m : ι → ℕ)
      (hm : ∀ i, ∀ n, n < m i → Real.exp (-t) < snum (T i) n) :
      ((∑ i, m i : ℕ) : ℝ≥0∞) ≤ countAbove (snum S) t := by
    by_cases hz : ∑ i, m i = 0
    · simp [hz]
    · have hpos : 0 < ∑ i, m i := Nat.pos_of_ne_zero hz
      have hstrict :
          Real.exp (-t) < snum S ((∑ i, m i) - 1) :=
        family_block_snum_strict U V hU hV T S hS m
          (Real.exp (-t)) (Real.exp_pos (-t)).le hm hpos
      apply family_nat_le_countAbove
      intro n hn
      exact lt_of_lt_of_le hstrict
        (snum_antitone S (by omega))
  by_cases htop : ∃ i, countAbove (snum (T i)) t = ⊤
  · obtain ⟨i, hi⟩ := htop
    have hStop : countAbove (snum S) t = ⊤ := by
      rcases family_countAbove_top_or_nat (snum S) t with hS_top | ⟨k, hk⟩
      · exact hS_top
      · let m : ι → ℕ := fun j => if j = i then k + 1 else 0
        have hm :
            ∀ j, ∀ n, n < m j → Real.exp (-t) < snum (T j) n := by
          intro j n hn
          by_cases hji : j = i
          · subst j
            exact countAbove_lt_of_eq_top (snum_antitone (T i)) hi n
          · have hn0 : n < 0 := by simpa [m, hji] using hn
            omega
        have hsum : ∑ j, m j = k + 1 := by
          simp [m]
        have hlarge := hchoice m hm
        rw [hsum, hk] at hlarge
        have hbad : k + 1 ≤ k := by
          exact_mod_cast hlarge
        omega
    simp [hStop]
  · have hnats : ∀ i, ∃ m : ℕ,
        countAbove (snum (T i)) t = (m : ℝ≥0∞) := by
      intro i
      rcases family_countAbove_top_or_nat (snum (T i)) t with hi | hi
      · exact False.elim (htop ⟨i, hi⟩)
      · exact hi
    choose m hm using hnats
    have hthreshold :
        ∀ i, ∀ n, n < m i → Real.exp (-t) < snum (T i) n := by
      intro i n hn
      by_contra hnot
      have hc : countAbove (snum (T i)) t ≤ (n : ℝ≥0∞) :=
        (countAbove_le_nat_iff (snum_antitone (T i)) t n).2
          (le_of_not_gt hnot)
      rw [hm i] at hc
      have hmn : m i ≤ n := by
        exact_mod_cast hc
      omega
    calc
      ∑ i, countAbove (snum (T i)) t = ∑ i, (m i : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hm i
      _ = ((∑ i, m i : ℕ) : ℝ≥0∞) := by simp
      _ ≤ countAbove (snum S) t := hchoice m hthreshold

private theorem family_kernel_empty_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (P : Set Space3) (t : ℝ) :
    countAbove (snum (K P ∅)) t = 0 := by
  have hzero : K P ∅ = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    simp
    exact Filter.eventually_bot
  rw [hzero, family_countAbove_zero]

private theorem family_apart_mono
    {P P' Q Q' : Set Space3}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (h : Apart P' Q') (hPP' : P ⊆ P') (hQQ' : Q ⊆ Q') :
    Apart P Q := by
  refine
    { measurable_left := hP
      measurable_right := hQ
      bounded_left := h.bounded_left.subset hPP'
      bounded_right := h.bounded_right.subset hQQ'
      dist_pos := ?_ }
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  exact ⟨ρ, hρ, fun x hx y hy => hd x (hPP' hx) y (hQQ' hy)⟩

/-- Extension by zero, first as an element of the larger `Lp` space. -/
private noncomputable def family_extendLp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure Space3) (P : Set Space3) (hP : MeasurableSet P)
    (f : Lp E 2 (μ.restrict P)) : Lp E 2 μ := by
  classical
  exact
    ((memLp_indicator_iff_restrict hP.nullMeasurableSet).2
      (Lp.memLp f)).toLp (P.indicator f)

private theorem family_extendLp_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure Space3) (P : Set Space3) (hP : MeasurableSet P)
    (f : Lp E 2 (μ.restrict P)) :
    family_extendLp μ P hP f =ᵐ[μ] P.indicator f := by
  classical
  exact MemLp.coeFn_toLp _

/-- Extension by zero is a linear isometry. -/
private noncomputable def family_extendLI {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure Space3) (P : Set Space3) (hP : MeasurableSet P) :
    Lp E 2 (μ.restrict P) →ₗᵢ[ℂ] Lp E 2 μ where
  toFun := family_extendLp μ P hP
  map_add' := by
    classical
    intro f g
    change family_extendLp μ P hP (f + g) =
      family_extendLp μ P hP f + family_extendLp μ P hP g
    apply Lp.ext
    filter_upwards
      [family_extendLp_ae μ P hP (f + g),
        family_extendLp_ae μ P hP f,
        family_extendLp_ae μ P hP g,
        Lp.coeFn_add (family_extendLp μ P hP f) (family_extendLp μ P hP g),
        (ae_restrict_iff' hP).1 (Lp.coeFn_add f g)]
      with x hfg hf hg hout hin
    rw [hfg, hout, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ P
    · simpa only [Set.indicator_of_mem hx, Pi.add_apply] using hin hx
    · simp [hx]
  map_smul' := by
    classical
    intro c f
    change family_extendLp μ P hP (c • f) =
      c • family_extendLp μ P hP f
    apply Lp.ext
    filter_upwards
      [family_extendLp_ae μ P hP (c • f),
        family_extendLp_ae μ P hP f,
        Lp.coeFn_smul c (family_extendLp μ P hP f),
        (ae_restrict_iff' hP).1 (Lp.coeFn_smul c f)]
      with x hcf hf hout hin
    rw [hcf, hout, Pi.smul_apply, hf]
    by_cases hx : x ∈ P
    · simpa only [Set.indicator_of_mem hx, Pi.smul_apply] using hin hx
    · simp [hx]
  norm_map' := by
    intro f
    change ‖family_extendLp μ P hP f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (family_extendLp_ae μ P hP f),
      eLpNorm_indicator_eq_eLpNorm_restrict hP.nullMeasurableSet]

/-- The equality argument keeps transport between restricted measures local. -/
private noncomputable def family_subsetExtend {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hP : MeasurableSet P)
    (hμ : μ.restrict P = ν) :
    Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 μ := by
  subst ν
  exact family_extendLI μ P hP

private theorem family_subsetExtend_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hP : MeasurableSet P)
    (hμ : μ.restrict P = ν) (f : Lp E 2 ν) :
    family_subsetExtend μ ν P hP hμ f =ᵐ[μ] P.indicator f := by
  subst ν
  exact family_extendLp_ae μ P hP f

private noncomputable def family_subsetRestrict {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hμ : μ.restrict P = ν) :
    Lp E 2 μ →L[ℂ] Lp E 2 ν := by
  subst ν
  exact LpToLpRestrictCLM Space3 E ℂ μ 2 P

private theorem family_restrictLp_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure Space3) (P : Set Space3) (f : Lp E 2 μ) :
    LpToLpRestrictCLM Space3 E ℂ μ 2 P f =ᵐ[μ.restrict P] f := by
  exact LpToLpRestrictCLM_coeFn
    (X := Space3) (F := E) (𝕜 := ℂ) (μ := μ) (p := 2) P f

private theorem family_subsetRestrict_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hμ : μ.restrict P = ν)
    (f : Lp E 2 μ) :
    family_subsetRestrict μ ν P hμ f =ᵐ[ν] f := by
  subst ν
  exact family_restrictLp_ae μ P f

private theorem family_subsetRestrict_norm_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hμ : μ.restrict P = ν) :
    ‖family_subsetRestrict (E := E) μ ν P hμ‖ ≤ 1 := by
  subst ν
  change ‖LpToLpRestrictCLM Space3 E ℂ μ 2 P‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simp only [one_mul]
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
  rw [eLpNorm_congr_ae (family_restrictLp_ae μ P f)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem family_isometry_norm_le_one {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A : X →ₗᵢ[ℂ] Y) :
    ‖A.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖A f‖ ≤ 1 * ‖f‖
  simp only [A.norm_map, one_mul, le_refl]

/- Subsequent arguments use the proved interfaces rather than reducing
the implementations of transport between `Lp` spaces. -/
attribute [local irreducible] family_extendLp family_extendLI
  family_subsetExtend family_subsetRestrict

/-- Existential packaging keeps transported implementations out of subsequent
kernel conversion checks. -/
private theorem family_exists_subsetExtend {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hP : MeasurableSet P)
    (hμ : μ.restrict P = ν) :
    ∃ A : Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 μ,
      ∀ f, A f =ᵐ[μ] P.indicator f := by
  exact ⟨family_subsetExtend μ ν P hP hμ,
    family_subsetExtend_ae μ ν P hP hμ⟩

private theorem family_exists_subsetRestrict {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ ν : Measure Space3) (P : Set Space3) (hμ : μ.restrict P = ν) :
    ∃ R : Lp E 2 μ →L[ℂ] Lp E 2 ν,
      ‖R‖ ≤ 1 ∧ ∀ f, R f =ᵐ[ν] f := by
  exact ⟨family_subsetRestrict μ ν P hμ,
    family_subsetRestrict_norm_le_one μ ν P hμ,
    family_subsetRestrict_ae μ ν P hμ⟩

set_option maxHeartbeats 1000000 in
private theorem family_kernel_compression_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P P' Q Q' : Set Space3)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hbig : Apart P' Q') (hPP' : P ⊆ P') (hQQ' : Q ⊆ Q')
    (A : Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict P'))
    (B : Lp E 2 (volume.restrict Q') →L[ℂ] Lp E 2 (volume.restrict Q))
    (hAae : ∀ f, A f =ᵐ[volume.restrict P'] P.indicator f)
    (hBae : ∀ g, B g =ᵐ[volume.restrict Q] g) :
    K P Q = B ∘L K P' Q' ∘L A := by
  classical
  have hμP : (volume.restrict P').restrict P = volume.restrict P := by
    rw [Measure.restrict_restrict hP, Set.inter_eq_self_of_subset_left hPP']
  have hμQ : (volume.restrict Q').restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQ, Set.inter_eq_self_of_subset_left hQQ']
  have hsmall : Apart P Q := family_apart_mono hP hQ hbig hPP' hQQ'
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hfull0 :
      K P' Q' (A f) =ᵐ[(volume.restrict Q').restrict Q]
        fun x => ∫ y, κ (x - y) (A f y) ∂(volume.restrict P') :=
    ae_restrict_of_ae (hK.apply P' Q' hbig (A f))
  have hfull :
      K P' Q' (A f) =ᵐ[volume.restrict Q]
        fun x => ∫ y, κ (x - y) (A f y) ∂(volume.restrict P') := by
    simpa only [hμQ] using hfull0
  have hsource (x : Space3) :
      (∫ y, κ (x - y) (A f y) ∂(volume.restrict P')) =
        ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := by
    calc
      (∫ y, κ (x - y) (A f y) ∂(volume.restrict P')) =
          ∫ y, κ (x - y) (P.indicator f y) ∂(volume.restrict P') := by
        apply integral_congr_ae
        filter_upwards [hAae f] with y hy
        rw [hy]
      _ = ∫ y, P.indicator (fun y => κ (x - y) (f y)) y
            ∂(volume.restrict P') := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          by_cases hy : y ∈ P <;> simp [hy]
      _ = ∫ y, κ (x - y) (f y)
            ∂((volume.restrict P').restrict P) :=
        integral_indicator hP
      _ = ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := by
        rw [hμP]
  filter_upwards
    [hK.apply P Q hsmall f, hfull, hBae (K P' Q' (A f))]
    with x hx hy hz
  change K P Q f x = B (K P' Q' (A f)) x
  calc
    K P Q f x = ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := hx
    _ = ∫ y, κ (x - y) (A f y) ∂(volume.restrict P') :=
      (hsource x).symm
    _ = K P' Q' (A f) x := hy.symm
    _ = B (K P' Q' (A f)) x := hz.symm

set_option maxHeartbeats 1000000 in
private theorem family_kernel_snum_mono {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P P' Q Q' : Set Space3)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hbig : Apart P' Q') (hPP' : P ⊆ P') (hQQ' : Q ⊆ Q')
    (n : ℕ) :
    snum (K P Q) n ≤ snum (K P' Q') n := by
  classical
  have hμP : (volume.restrict P').restrict P = volume.restrict P := by
    rw [Measure.restrict_restrict hP, Set.inter_eq_self_of_subset_left hPP']
  have hμQ : (volume.restrict Q').restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQ, Set.inter_eq_self_of_subset_left hQQ']
  obtain ⟨A, hAae⟩ :=
    family_exists_subsetExtend (E := E)
      (volume.restrict P') (volume.restrict P) P hP hμP
  obtain ⟨B, hBnorm, hBae⟩ :=
    family_exists_subsetRestrict (E := E)
      (volume.restrict Q') (volume.restrict Q) Q hμQ
  have hcomp :
      K P Q = B ∘L K P' Q' ∘L A.toContinuousLinearMap :=
    family_kernel_compression_eq κ K hK P P' Q Q' hP hQ hbig hPP' hQQ'
      A.toContinuousLinearMap B (fun f => hAae f) hBae
  have hAnorm : ‖A.toContinuousLinearMap‖ ≤ 1 :=
    family_isometry_norm_le_one A
  exact family_snum_compression_le
    (K P' Q') (K P Q) A.toContinuousLinearMap B hcomp hAnorm hBnorm n

private theorem family_apart_union_right
    {P Q Q' : Set Space3} (h : Apart P Q) (h' : Apart P Q') :
    Apart P (Q ∪ Q') := by
  refine
    { measurable_left := h.measurable_left
      measurable_right := h.measurable_right.union h'.measurable_right
      bounded_left := h.bounded_left
      bounded_right := h.bounded_right.union h'.bounded_right
      dist_pos := ?_ }
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  obtain ⟨σ, hσ, hd'⟩ := h'.dist_pos
  refine ⟨min ρ σ, lt_min_iff.mpr ⟨hρ, hσ⟩, ?_⟩
  intro x hx y hy
  rcases hy with hy | hy
  · exact (min_le_left ρ σ).trans (hd x hx y hy)
  · exact (min_le_right ρ σ).trans (hd' x hx y hy)

private theorem family_apart_union_left
    {P P' Q : Set Space3} (h : Apart P Q) (h' : Apart P' Q) :
    Apart (P ∪ P') Q := by
  refine
    { measurable_left := h.measurable_left.union h'.measurable_left
      measurable_right := h.measurable_right
      bounded_left := h.bounded_left.union h'.bounded_left
      bounded_right := h.bounded_right
      dist_pos := ?_ }
  obtain ⟨ρ, hρ, hd⟩ := h.dist_pos
  obtain ⟨σ, hσ, hd'⟩ := h'.dist_pos
  refine ⟨min ρ σ, lt_min_iff.mpr ⟨hρ, hσ⟩, ?_⟩
  intro x hx y hy
  rcases hx with hx | hx
  · exact (min_le_left ρ σ).trans (hd x hx y hy)
  · exact (min_le_right ρ σ).trans (hd' x hx y hy)

set_option maxHeartbeats 1000000 in
private theorem family_kernel_receiver_glue {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P Q Q' : Set Space3) (hPQ : Apart P Q) (hPQ' : Apart P Q')
    (A : Lp E 2 (volume.restrict Q) →L[ℂ]
      Lp E 2 (volume.restrict (Q ∪ Q')))
    (B : Lp E 2 (volume.restrict (Q' \ Q)) →L[ℂ]
      Lp E 2 (volume.restrict (Q ∪ Q')))
    (hAae : ∀ g, A g =ᵐ[volume.restrict (Q ∪ Q')] Q.indicator g)
    (hBae : ∀ g, B g =ᵐ[volume.restrict (Q ∪ Q')] (Q' \ Q).indicator g) :
    K P (Q ∪ Q') = (A ∘L K P Q) + (B ∘L K P (Q' \ Q)) := by
  classical
  have hQ : MeasurableSet Q := hPQ.measurable_right
  have hR : MeasurableSet (Q' \ Q) := hPQ'.measurable_right.diff hQ
  have hUnion : MeasurableSet (Q ∪ Q') := hQ.union hPQ'.measurable_right
  have hQsub : Q ⊆ Q ∪ Q' := Set.subset_union_left
  have hRsub : Q' \ Q ⊆ Q ∪ Q' := by
    intro x hx
    exact Or.inr hx.1
  have hμQ :
      (volume.restrict (Q ∪ Q')).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQ, Set.inter_eq_self_of_subset_left hQsub]
  have hμR :
      (volume.restrict (Q ∪ Q')).restrict (Q' \ Q) =
        volume.restrict (Q' \ Q) := by
    rw [Measure.restrict_restrict hR, Set.inter_eq_self_of_subset_left hRsub]
  have hbig : Apart P (Q ∪ Q') := family_apart_union_right hPQ hPQ'
  have hPR : Apart P (Q' \ Q) :=
    family_apart_mono hPQ'.measurable_left hR hPQ'
      (fun _ hx => hx) Set.diff_subset
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hfieldQ :
      ∀ᵐ x ∂(volume.restrict (Q ∪ Q')),
        x ∈ Q →
          K P Q f x =
            ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := by
    apply (ae_restrict_iff' hQ).1
    rw [hμQ]
    exact hK.apply P Q hPQ f
  have hfieldR :
      ∀ᵐ x ∂(volume.restrict (Q ∪ Q')),
        x ∈ Q' \ Q →
          K P (Q' \ Q) f x =
            ∫ y, κ (x - y) (f y) ∂(volume.restrict P) := by
    apply (ae_restrict_iff' hR).1
    rw [hμR]
    exact hK.apply P (Q' \ Q) hPR f
  have hmem :
      ∀ᵐ x ∂(volume.restrict (Q ∪ Q')), x ∈ Q ∪ Q' :=
    (ae_restrict_iff' hUnion).2
      (Filter.Eventually.of_forall fun x hx => hx)
  filter_upwards
    [hK.apply P (Q ∪ Q') hbig f,
      hfieldQ, hfieldR,
      hAae (K P Q f), hBae (K P (Q' \ Q) f),
      Lp.coeFn_add (A (K P Q f)) (B (K P (Q' \ Q) f)),
      hmem]
    with x hfull hq hr ha hb hadd hx
  change K P (Q ∪ Q') f x =
    (A (K P Q f) + B (K P (Q' \ Q) f)) x
  rw [hadd, Pi.add_apply, ha, hb]
  by_cases hxQ : x ∈ Q
  · have hxR : x ∉ Q' \ Q := fun hz => hz.2 hxQ
    simpa [hxQ, hxR] using hfull.trans (hq hxQ).symm
  · have hxR : x ∈ Q' \ Q := ⟨hx.resolve_left hxQ, hxQ⟩
    simpa [hxQ, hxR] using hfull.trans (hr hxR).symm

set_option maxHeartbeats 1000000 in
private theorem family_kernel_union_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P Q Q' : Set Space3) (hPQ : Apart P Q) (hPQ' : Apart P Q') :
    ∃ s : ℝ, ∀ t,
      countAbove (snum (K P (Q ∪ Q'))) t ≤
        countAbove (snum (K P Q)) (t + s) +
          countAbove (snum (K P Q')) (t + s) := by
  classical
  have hQ : MeasurableSet Q := hPQ.measurable_right
  have hR : MeasurableSet (Q' \ Q) := hPQ'.measurable_right.diff hQ
  have hQsub : Q ⊆ Q ∪ Q' := Set.subset_union_left
  have hRsub : Q' \ Q ⊆ Q ∪ Q' := by
    intro x hx
    exact Or.inr hx.1
  have hμQ :
      (volume.restrict (Q ∪ Q')).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQ, Set.inter_eq_self_of_subset_left hQsub]
  have hμR :
      (volume.restrict (Q ∪ Q')).restrict (Q' \ Q) =
        volume.restrict (Q' \ Q) := by
    rw [Measure.restrict_restrict hR, Set.inter_eq_self_of_subset_left hRsub]
  obtain ⟨A, hAae⟩ :=
    family_exists_subsetExtend (E := E)
      (volume.restrict (Q ∪ Q')) (volume.restrict Q) Q hQ hμQ
  obtain ⟨B, hBae⟩ :=
    family_exists_subsetExtend (E := E)
      (volume.restrict (Q ∪ Q')) (volume.restrict (Q' \ Q))
      (Q' \ Q) hR hμR
  have hcomp :
      K P (Q ∪ Q') =
        (A.toContinuousLinearMap ∘L K P Q) +
          (B.toContinuousLinearMap ∘L K P (Q' \ Q)) :=
    family_kernel_receiver_glue κ K hK P Q Q' hPQ hPQ'
      A.toContinuousLinearMap B.toContinuousLinearMap
      (fun g => hAae g) (fun g => hBae g)
  refine ⟨Real.log 2, ?_⟩
  intro t
  calc
    countAbove (snum (K P (Q ∪ Q'))) t ≤
        countAbove (snum (K P Q)) (t + Real.log 2) +
          countAbove (snum (K P (Q' \ Q))) (t + Real.log 2) :=
      family_countAbove_isometric_sum_le A B
        (K P Q) (K P (Q' \ Q)) (K P (Q ∪ Q')) hcomp t
    _ ≤ countAbove (snum (K P Q)) (t + Real.log 2) +
          countAbove (snum (K P Q')) (t + Real.log 2) := by
      apply add_le_add le_rfl
      exact family_countAbove_mono
        (family_kernel_snum_mono κ K hK P P (Q' \ Q) Q'
          hPQ'.measurable_left hR hPQ' (fun _ hx => hx) Set.diff_subset)
        (t + Real.log 2)

/- A partition identity on the source avoids splitting Bochner integrals. -/
set_option maxHeartbeats 1000000 in
private theorem family_kernel_source_glue {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P P' Q : Set Space3) (hPQ : Apart P Q) (hP'Q : Apart P' Q)
    (A : Lp E 2 (volume.restrict P) →L[ℂ]
      Lp E 2 (volume.restrict (P ∪ P')))
    (B : Lp E 2 (volume.restrict (P' \ P)) →L[ℂ]
      Lp E 2 (volume.restrict (P ∪ P')))
    (R : Lp E 2 (volume.restrict (P ∪ P')) →L[ℂ]
      Lp E 2 (volume.restrict P))
    (R' : Lp E 2 (volume.restrict (P ∪ P')) →L[ℂ]
      Lp E 2 (volume.restrict (P' \ P)))
    (hAae : ∀ f, A f =ᵐ[volume.restrict (P ∪ P')] P.indicator f)
    (hBae : ∀ f, B f =ᵐ[volume.restrict (P ∪ P')] (P' \ P).indicator f)
    (hRae : ∀ f, R f =ᵐ[volume.restrict P] f)
    (hR'ae : ∀ f, R' f =ᵐ[volume.restrict (P' \ P)] f) :
    K (P ∪ P') Q = (K P Q ∘L R) + (K (P' \ P) Q ∘L R') := by
  classical
  have hP : MeasurableSet P := hPQ.measurable_left
  have hD : MeasurableSet (P' \ P) := hP'Q.measurable_left.diff hP
  have hQ : MeasurableSet Q := hPQ.measurable_right
  have hU : MeasurableSet (P ∪ P') := hP.union hP'Q.measurable_left
  have hPsub : P ⊆ P ∪ P' := Set.subset_union_left
  have hDsub : P' \ P ⊆ P ∪ P' := by
    intro x hx
    exact Or.inr hx.1
  have hμP :
      (volume.restrict (P ∪ P')).restrict P = volume.restrict P := by
    rw [Measure.restrict_restrict hP, Set.inter_eq_self_of_subset_left hPsub]
  have hμD :
      (volume.restrict (P ∪ P')).restrict (P' \ P) =
        volume.restrict (P' \ P) := by
    rw [Measure.restrict_restrict hD, Set.inter_eq_self_of_subset_left hDsub]
  have hbig : Apart (P ∪ P') Q := family_apart_union_left hPQ hP'Q
  have hPA : K P Q = K (P ∪ P') Q ∘L A := by
    have h := family_kernel_compression_eq κ K hK P (P ∪ P') Q Q
      hP hQ hbig hPsub (fun _ hx => hx)
      A (ContinuousLinearMap.id ℂ (Lp E 2 (volume.restrict Q)))
      hAae (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    simpa only [ContinuousLinearMap.id_comp] using h
  have hDB : K (P' \ P) Q = K (P ∪ P') Q ∘L B := by
    have h := family_kernel_compression_eq κ K hK (P' \ P) (P ∪ P') Q Q
      hD hQ hbig hDsub (fun _ hx => hx)
      B (ContinuousLinearMap.id ℂ (Lp E 2 (volume.restrict Q)))
      hBae (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    simpa only [ContinuousLinearMap.id_comp] using h
  have hpartition (f : Lp E 2 (volume.restrict (P ∪ P'))) :
      f = A (R f) + B (R' f) := by
    apply Lp.ext
    have hr :
        ∀ᵐ x ∂(volume.restrict (P ∪ P')), x ∈ P → R f x = f x := by
      apply (ae_restrict_iff' hP).1
      rw [hμP]
      exact hRae f
    have hr' :
        ∀ᵐ x ∂(volume.restrict (P ∪ P')),
          x ∈ P' \ P → R' f x = f x := by
      apply (ae_restrict_iff' hD).1
      rw [hμD]
      exact hR'ae f
    have hmem :
        ∀ᵐ x ∂(volume.restrict (P ∪ P')), x ∈ P ∪ P' :=
      (ae_restrict_iff' hU).2
        (Filter.Eventually.of_forall fun x hx => hx)
    filter_upwards
      [hAae (R f), hBae (R' f), hr, hr',
        Lp.coeFn_add (A (R f)) (B (R' f)), hmem]
      with x ha hb hxR hxR' hadd hx
    rw [hadd, Pi.add_apply, ha, hb]
    by_cases hxP : x ∈ P
    · have hxD : x ∉ P' \ P := fun hz => hz.2 hxP
      simp only [Set.indicator_of_mem hxP, Set.indicator_of_notMem hxD,
        add_zero]
      exact (hxR hxP).symm
    · have hxD : x ∈ P' \ P := ⟨hx.resolve_left hxP, hxP⟩
      simp only [Set.indicator_of_notMem hxP, Set.indicator_of_mem hxD,
        zero_add]
      exact (hxR' hxD).symm
  apply ContinuousLinearMap.ext
  intro f
  change K (P ∪ P') Q f = K P Q (R f) + K (P' \ P) Q (R' f)
  calc
    K (P ∪ P') Q f =
        K (P ∪ P') Q (A (R f) + B (R' f)) :=
      congrArg (fun g => K (P ∪ P') Q g) (hpartition f)
    _ = K (P ∪ P') Q (A (R f)) + K (P ∪ P') Q (B (R' f)) :=
      map_add (K (P ∪ P') Q) _ _
    _ = K P Q (R f) + K (P' \ P) Q (R' f) := by
      simp only [hPA, hDB, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 1000000 in
private theorem family_kernel_union_left {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (P P' Q : Set Space3) (hPQ : Apart P Q) (hP'Q : Apart P' Q) :
    ∃ s : ℝ, ∀ t,
      countAbove (snum (K (P ∪ P') Q)) t ≤
        countAbove (snum (K P Q)) (t + s) +
          countAbove (snum (K P' Q)) (t + s) := by
  classical
  have hP : MeasurableSet P := hPQ.measurable_left
  have hD : MeasurableSet (P' \ P) := hP'Q.measurable_left.diff hP
  have hPsub : P ⊆ P ∪ P' := Set.subset_union_left
  have hDsub : P' \ P ⊆ P ∪ P' := by
    intro x hx
    exact Or.inr hx.1
  have hμP :
      (volume.restrict (P ∪ P')).restrict P = volume.restrict P := by
    rw [Measure.restrict_restrict hP, Set.inter_eq_self_of_subset_left hPsub]
  have hμD :
      (volume.restrict (P ∪ P')).restrict (P' \ P) =
        volume.restrict (P' \ P) := by
    rw [Measure.restrict_restrict hD, Set.inter_eq_self_of_subset_left hDsub]
  obtain ⟨A, hAae⟩ :=
    family_exists_subsetExtend (E := E)
      (volume.restrict (P ∪ P')) (volume.restrict P) P hP hμP
  obtain ⟨B, hBae⟩ :=
    family_exists_subsetExtend (E := E)
      (volume.restrict (P ∪ P')) (volume.restrict (P' \ P))
      (P' \ P) hD hμD
  obtain ⟨R, hRnorm, hRae⟩ :=
    family_exists_subsetRestrict (E := E)
      (volume.restrict (P ∪ P')) (volume.restrict P) P hμP
  obtain ⟨R', hR'norm, hR'ae⟩ :=
    family_exists_subsetRestrict (E := E)
      (volume.restrict (P ∪ P')) (volume.restrict (P' \ P))
      (P' \ P) hμD
  have hcomp :
      K (P ∪ P') Q = (K P Q ∘L R) + (K (P' \ P) Q ∘L R') :=
    family_kernel_source_glue κ K hK P P' Q hPQ hP'Q
      A.toContinuousLinearMap B.toContinuousLinearMap R R'
      (fun f => hAae f) (fun f => hBae f) hRae hR'ae
  refine ⟨Real.log 2, ?_⟩
  intro t
  calc
    countAbove (snum (K (P ∪ P') Q)) t ≤
        countAbove (snum (K P Q)) (t + Real.log 2) +
          countAbove (snum (K (P' \ P) Q)) (t + Real.log 2) :=
      family_countAbove_restricted_sum_le R R' hRnorm hR'norm
        (K P Q) (K (P' \ P) Q) (K (P ∪ P') Q) hcomp t
    _ ≤ countAbove (snum (K P Q)) (t + Real.log 2) +
          countAbove (snum (K P' Q)) (t + Real.log 2) := by
      apply add_le_add le_rfl
      exact family_countAbove_mono
        (family_kernel_snum_mono κ K hK (P' \ P) P' Q Q
          hD hP'Q.measurable_right hP'Q Set.diff_subset (fun _ hx => hx))
        (t + Real.log 2)

/-- Negation leaves the entire sequence of singular numbers unchanged. -/
private theorem family_snum_neg {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) :
    snum (-T) = snum T := by
  funext n
  simpa using snum_smul (-1 : ℂ) T n

/-- One common shift controls a finite signed perturbation, including the
distinguished unperturbed summand. -/
private theorem family_countAbove_sub_sum_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : Type*} [Fintype ι]
    (B : E →L[ℂ] F) (C : ι → E →L[ℂ] F) :
    ∃ s : ℝ, ∀ t,
      countAbove (snum (B - ∑ i, C i)) t ≤
        countAbove (snum B) (t + s) +
          ∑ i, countAbove (snum (C i)) (t + s) := by
  classical
  obtain ⟨s, hs, hsum⟩ :=
    family_countAbove_finset_sum_le (fun i => -C i) (Finset.univ : Finset ι)
  refine ⟨s + Real.log 2, ?_⟩
  intro t
  have hrewrite : B - ∑ i, C i = B + ∑ i, -C i := by
    simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
  have hshift : (t + Real.log 2) + s = t + (s + Real.log 2) := by
    ring
  calc
    countAbove (snum (B - ∑ i, C i)) t =
        countAbove (snum (B + ∑ i, -C i)) t := by
      rw [hrewrite]
    _ ≤ countAbove (snum B) (t + Real.log 2) +
          countAbove (snum (∑ i, -C i)) (t + Real.log 2) :=
      family_countAbove_add_le B (∑ i, -C i) t
    _ ≤ countAbove (snum B) (t + (s + Real.log 2)) +
          ∑ i, countAbove (snum (-C i)) ((t + Real.log 2) + s) := by
      apply add_le_add
      · exact family_countAbove_monotone (snum B) (by linarith)
      · exact hsum (t + Real.log 2)
    _ = countAbove (snum B) (t + (s + Real.log 2)) +
          ∑ i, countAbove (snum (C i)) (t + (s + Real.log 2)) := by
      simp only [family_snum_neg, hshift]

/-- The spectral and shift arguments for the block rule, separated from the
construction of the `Lp` block maps. -/
private theorem family_countAbove_block_perturbation_le
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} [Fintype ι]
    {E' F' X : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, InnerProductSpace ℂ (E' i)]
    [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)]
    [∀ i, InnerProductSpace ℂ (F' i)]
    [∀ i, CompleteSpace (F' i)]
    [∀ i, NormedAddCommGroup (X i)]
    [∀ i, InnerProductSpace ℂ (X i)]
    (U : ∀ i, E' i →ₗᵢ[ℂ] E)
    (V : ∀ i, F' i →ₗᵢ[ℂ] F)
    (hU : ∀ i j, i ≠ j → ∀ x y, ⟪U i x, U j y⟫_ℂ = 0)
    (hV : ∀ i j, i ≠ j → ∀ x y, ⟪V i x, V j y⟫_ℂ = 0)
    (T : ∀ i, E' i →L[ℂ] F' i)
    (B : E →L[ℂ] F)
    (D : ∀ i, X i →L[ℂ] F' i)
    (R : ∀ i, E →L[ℂ] X i)
    (hR : ∀ i, ‖R i‖ ≤ 1)
    (hblock : ∀ i x,
      (B - ∑ j, (V j).toContinuousLinearMap ∘L D j ∘L R j) (U i x) =
        V i (T i x)) :
    ∃ s : ℝ, ∀ t,
      ∑ i, countAbove (snum (T i)) t ≤
        countAbove (snum B) (t + s) +
          ∑ i, countAbove (snum (D i)) (t + s) := by
  classical
  let C : ι → E →L[ℂ] F :=
    fun i => (V i).toContinuousLinearMap ∘L D i ∘L R i
  let S : E →L[ℂ] F := B - ∑ i, C i
  have hS : ∀ i x, S (U i x) = V i (T i x) := by
    intro i x
    exact hblock i x
  have hC : ∀ i n, snum (C i) n ≤ snum (D i) n := by
    intro i n
    exact family_snum_compression_le
      (D i) (C i) (R i) (V i).toContinuousLinearMap
      rfl (hR i) (family_isometry_norm_le_one (V i)) n
  obtain ⟨s, hbound⟩ := family_countAbove_sub_sum_le B C
  refine ⟨s, ?_⟩
  intro t
  calc
    ∑ i, countAbove (snum (T i)) t ≤ countAbove (snum S) t :=
      sum_countAbove_le U V hU hV T S hS t
    _ ≤ countAbove (snum B) (t + s) +
          ∑ i, countAbove (snum (C i)) (t + s) :=
      hbound t
    _ ≤ countAbove (snum B) (t + s) +
          ∑ i, countAbove (snum (D i)) (t + s) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i hi
      exact family_countAbove_mono (hC i) (t + s)

/-- Isometric equivalence on both sides preserves the counting function.
This argument needs no completeness assumptions. -/
private theorem family_countAbove_isometric_equiv
    {X Y Z W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : X ≃ₗᵢ[ℂ] Z) (B : Y ≃ₗᵢ[ℂ] W)
    (T : X →L[ℂ] Y) (R : Z →L[ℂ] W)
    (hR : R = B.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      A.symm.toLinearIsometry.toContinuousLinearMap)
    (t : ℝ) :
    countAbove (snum R) t = countAbove (snum T) t := by
  have hback :
      T = B.symm.toLinearIsometry.toContinuousLinearMap ∘L R ∘L
        A.toLinearIsometry.toContinuousLinearMap := by
    rw [hR]
    ext x
    change T x = B.symm (B (T (A.symm (A x))))
    simp
  apply le_antisymm
  · apply family_countAbove_mono
    intro n
    exact family_snum_compression_le T R
      A.symm.toLinearIsometry.toContinuousLinearMap
      B.toLinearIsometry.toContinuousLinearMap hR
      (family_isometry_norm_le_one A.symm.toLinearIsometry)
      (family_isometry_norm_le_one B.toLinearIsometry) n
  · apply family_countAbove_mono
    intro n
    exact family_snum_compression_le R T
      A.toLinearIsometry.toContinuousLinearMap
      B.symm.toLinearIsometry.toContinuousLinearMap hback
      (family_isometry_norm_le_one A.toLinearIsometry)
      (family_isometry_norm_le_one B.symm.toLinearIsometry) n

/- Remaining analytic block construction. `U` and `V` are extensions by zero,
and `R i` restricts to all source blocks except `i`. The conclusion contains
only norm, orthogonality, and operator identities, not counting estimates. -/
set_option maxHeartbeats 1000000 in
private theorem family_kernel_block_model {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    {ι : Type*} [Fintype ι]
    (P Q : ι → Set Space3)
    (hP : ∀ i, MeasurableSet (P i))
    (hQ : ∀ i, MeasurableSet (Q i))
    (hdP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hdQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hbig : Apart (⋃ i, P i) (⋃ i, Q i)) :
    ∃ U : ∀ i, Lp E 2 (volume.restrict (P i)) →ₗᵢ[ℂ]
        Lp E 2 (volume.restrict (⋃ j, P j)),
    ∃ V : ∀ i, Lp E 2 (volume.restrict (Q i)) →ₗᵢ[ℂ]
        Lp E 2 (volume.restrict (⋃ j, Q j)),
    ∃ R : ∀ i, Lp E 2 (volume.restrict (⋃ j, P j)) →L[ℂ]
        Lp E 2 (volume.restrict (⋃ j, ⋃ (_ : j ≠ i), P j)),
      (∀ i, ‖R i‖ ≤ 1) ∧
      (∀ i j, i ≠ j → ∀ x y, ⟪U i x, U j y⟫_ℂ = 0) ∧
      (∀ i j, i ≠ j → ∀ x y, ⟪V i x, V j y⟫_ℂ = 0) ∧
      (∀ i f,
        (K (⋃ j, P j) (⋃ j, Q j) -
          ∑ j, (V j).toContinuousLinearMap ∘L
            K (⋃ k, ⋃ (_ : k ≠ j), P k) (Q j) ∘L R j) (U i f) =
          V i (K (P i) (Q i) f)) := by
  classical
  have hPm : MeasurableSet (⋃ j, P j) := hbig.measurable_left
  have hsubP : ∀ i, P i ⊆ ⋃ j, P j := Set.subset_iUnion P
  have hsubQ : ∀ i, Q i ⊆ ⋃ j, Q j := Set.subset_iUnion Q
  have hfarP : ∀ i, (⋃ j, ⋃ (_ : j ≠ i), P j) ⊆ ⋃ j, P j := fun i =>
    Set.iUnion_subset fun j => Set.iUnion_subset fun _ => hsubP j
  have hfarm : ∀ i, MeasurableSet (⋃ j, ⋃ (_ : j ≠ i), P j) := fun i =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hP j
  have hrP : ∀ S : Set Space3, MeasurableSet S → S ⊆ (⋃ j, P j) → (volume.restrict (⋃ j, P j)).restrict S = volume.restrict S :=
    fun S hS hsub => by rw [Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left hsub]
  have hrQ : ∀ i, (volume.restrict (⋃ j, Q j)).restrict (Q i) = volume.restrict (Q i) := fun i => by
    rw [Measure.restrict_restrict (hQ i), Set.inter_eq_self_of_subset_left (hsubQ i)]
  choose U hU using fun i => family_exists_subsetExtend (E := E) (volume.restrict (⋃ j, P j)) (volume.restrict (P i)) (P i) (hP i)
    (hrP _ (hP i) (hsubP i))
  choose V hV using fun i => family_exists_subsetExtend (E := E) (volume.restrict (⋃ j, Q j)) (volume.restrict (Q i)) (Q i) (hQ i) (hrQ i)
  choose R hR1 hR using fun i => family_exists_subsetRestrict (E := E) (volume.restrict (⋃ j, P j))
    (volume.restrict (⋃ j, ⋃ (_ : j ≠ i), P j)) _ (hrP _ (hfarm i) (hfarP i))
  choose B _ hB using fun i => family_exists_subsetRestrict (E := E) (volume.restrict (⋃ j, Q j)) (volume.restrict (Q i)) _ (hrQ i)
  have horth : ∀ {S : ι → Set Space3} {T : Set Space3} (X : ∀ i, Lp E 2 (volume.restrict (S i)) →ₗᵢ[ℂ] Lp E 2 (volume.restrict T)),
      (∀ i f, X i f =ᵐ[volume.restrict T] (S i).indicator f) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      ∀ i j, i ≠ j → ∀ x y, ⟪X i x, X j y⟫_ℂ = 0 := by
    intro S T X hX hS i j hij x y
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hX i x, hX j y] with s h1 h2
    change ⟪X i x s, X j y s⟫_ℂ = 0
    rw [h1, h2]
    by_cases hs : s ∈ S i
    · rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hS i j hij) hs), inner_zero_right]
    · rw [Set.indicator_of_notMem hs, inner_zero_left]
  refine ⟨U, V, R, hR1, horth U hU hdP, horth V hV hdQ, fun i f => ?_⟩
  -- the pieces of the output on the receivers
  have hpiece : ∀ j, K (P i) (Q j) f =ᵐ[volume.restrict (Q j)] K (⋃ j, P j) (⋃ j, Q j) (U i f) := fun j => by
    have h1 := family_kernel_compression_eq κ K hK (P i) (⋃ j, P j) (Q j) (⋃ j, Q j) (hP i) (hQ j) hbig (hsubP i) (hsubQ j)
      (U i).toContinuousLinearMap (B j) (hU i) (hB j)
    rw [h1]
    exact hB j _
  have hglue : K (⋃ j, P j) (⋃ j, Q j) (U i f) = ∑ j, V j (K (P i) (Q j) f) := by
    refine Lp.ext ?_
    have h1 : ∀ᵐ s ∂volume.restrict (⋃ j, Q j), ∀ j, V j (K (P i) (Q j) f) s = (Q j).indicator (K (P i) (Q j) f) s :=
      ae_all_iff.2 fun j => hV j _
    have h2 : ∀ᵐ s ∂volume.restrict (⋃ j, Q j), ∀ j, s ∈ Q j → K (P i) (Q j) f s = K (⋃ j, P j) (⋃ j, Q j) (U i f) s :=
      ae_all_iff.2 fun j => ae_restrict_of_ae ((ae_restrict_iff' (hQ j)).1 (hpiece j))
    filter_upwards [h1, h2, Lp.coeFn_finsetSum Finset.univ (fun j => V j (K (P i) (Q j) f)), ae_restrict_mem hbig.measurable_right]
      with s hs1 hs2 hs3 hs
    rw [hs3, Finset.sum_apply]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
    rw [Finset.sum_eq_single j]
    · rw [hs1 j, Set.indicator_of_mem hj, hs2 j hj]
    · intro l _ hl
      rw [hs1 l, Set.indicator_of_notMem (Set.disjoint_left.1 (hdQ j l hl.symm) hj)]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hRU : ∀ j, R j (U i f) =ᵐ[volume.restrict (⋃ l, ⋃ (_ : l ≠ j), P l)] (P i).indicator f := fun j =>
    (hR j (U i f)).trans (ae_restrict_of_ae_restrict_of_subset (hfarP j) (hU i f))
  have hother : ∀ j, j ≠ i → K (⋃ l, ⋃ (_ : l ≠ j), P l) (Q j) (R j (U i f)) = K (P i) (Q j) f := fun j hij => by
    have hsub : P i ⊆ ⋃ l, ⋃ (_ : l ≠ j), P l := fun s hs => Set.mem_iUnion₂.2 ⟨i, hij.symm, hs⟩
    have h1 := family_kernel_compression_eq κ K hK (P i) (⋃ l, ⋃ (_ : l ≠ j), P l) (Q j) (Q j) (hP i) (hQ j)
      (family_apart_mono (hfarm j) (hQ j) hbig (hfarP j) (hsubQ j)) hsub subset_rfl
      (R j ∘L (U i).toContinuousLinearMap) (ContinuousLinearMap.id ℂ _)
      (fun g => (hR j (U i g)).trans (ae_restrict_of_ae_restrict_of_subset (hfarP j) (hU i g))) (fun g => EventuallyEq.rfl)
    rw [h1]
    rfl
  have hself : R i (U i f) = 0 := by
    refine Lp.ext ?_
    filter_upwards [hRU i, ae_restrict_mem (hfarm i), Lp.coeFn_zero E 2 (volume.restrict (⋃ l, ⋃ (_ : l ≠ i), P l))] with s h1 h2 h3
    rw [h1, h3]
    obtain ⟨l, hl, hsl⟩ := Set.mem_iUnion₂.1 h2
    exact Set.indicator_of_notMem (Set.disjoint_left.1 (hdP l i hl) hsl) _
  have hsum : (∑ j, (V j).toContinuousLinearMap ∘L K (⋃ k, ⋃ (_ : k ≠ j), P k) (Q j) ∘L R j) (U i f) =
      ∑ j ∈ Finset.univ.erase i, V j (K (P i) (Q j) f) := by
    rw [ContinuousLinearMap.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : ((V i).toContinuousLinearMap ∘L K (⋃ k, ⋃ (_ : k ≠ i), P k) (Q i) ∘L R i) (U i f) = 0 := by
      change V i (K (⋃ k, ⋃ (_ : k ≠ i), P k) (Q i) (R i (U i f))) = 0
      rw [hself, map_zero, map_zero]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact congrArg (V j) (hother j (Finset.ne_of_mem_erase hj))
  change K (⋃ j, P j) (⋃ j, Q j) (U i f) - (∑ j, (V j).toContinuousLinearMap ∘L K (⋃ k, ⋃ (_ : k ≠ j), P k) (Q j) ∘L R j) (U i f) = _
  rw [hsum, hglue, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]

/- Remaining analytic translation construction. Translation preserves volume
and conjugates the integral operators because their kernel depends on `x-y`. -/
set_option maxHeartbeats 1000000 in
private theorem family_kernel_translate_equiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3,
      Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q))
    (hK : IsKernelFamily κ K)
    (v : Space3) (P Q : Set Space3) (hPQ : Apart P Q) :
    ∃ A : Lp E 2 (volume.restrict P) ≃ₗᵢ[ℂ]
        Lp E 2 (volume.restrict ((fun x => x + v) '' P)),
    ∃ B : Lp E 2 (volume.restrict Q) ≃ₗᵢ[ℂ]
        Lp E 2 (volume.restrict ((fun x => x + v) '' Q)),
      K ((fun x => x + v) '' P) ((fun x => x + v) '' Q) =
        B.toLinearIsometry.toContinuousLinearMap ∘L K P Q ∘L
          A.symm.toLinearIsometry.toContinuousLinearMap := by
  let e : Space3 ≃ᵐ Space3 := MeasurableEquiv.addRight (-v)
  have he : ∀ x, e x = x + -v := fun x => rfl
  have himg : ∀ S : Set Space3, (fun x => x + v) '' S = e ⁻¹' S := fun S => Set.image_add_right
  have hmp : ∀ S : Set Space3, MeasurableSet S →
      MeasurePreserving e (volume.restrict ((fun x => x + v) '' S)) (volume.restrict S) := fun S hS => by
    rw [himg]
    exact (measurePreserving_add_right (volume : Measure Space3) (-v)).restrict_preimage hS
  have hPQ' : Apart ((fun x => x + v) '' P) ((fun x => x + v) '' Q) := by
    obtain ⟨ρ, hρ, hd⟩ := hPQ.dist_pos
    have hbdd : ∀ S : Set Space3, Bornology.IsBounded S → Bornology.IsBounded ((fun x => x + v) '' S) := fun S hS =>
      (IsometryEquiv.addRight v).isometry.lipschitz.isBounded_image hS
    refine ⟨?_, ?_, hbdd P hPQ.bounded_left, hbdd Q hPQ.bounded_right, ρ, hρ, ?_⟩
    · rw [himg]
      exact e.measurable hPQ.measurable_left
    · rw [himg]
      exact e.measurable hPQ.measurable_right
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change ρ ≤ dist (x + v) (y + v)
      rw [dist_add_right]
      exact hd x hx y hy
  have hP := hmp P hPQ.measurable_left
  have hQ := hmp Q hPQ.measurable_right
  refine ⟨Transport.moveLp e hP, Transport.moveLp e hQ, ?_⟩
  have hkey : ∀ f, K ((fun x => x + v) '' P) ((fun x => x + v) '' Q) (Transport.moveLp e hP f) = Transport.moveLp e hQ (K P Q f) := by
    intro f
    refine Lp.ext ?_
    have h1 := hQ.quasiMeasurePreserving.ae (hK.apply P Q hPQ f)
    filter_upwards [hK.apply _ _ hPQ' (Transport.moveLp e hP f), Transport.moveLp_coe e hQ (K P Q f), h1] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3, ← hP.integral_comp' (fun w => κ (e y - w) (f w))]
    refine integral_congr_ae ?_
    filter_upwards [Transport.moveLp_coe e hP f] with u hu
    change κ (y - u) (Transport.moveLp e hP f u) = κ (e y - e u) (f (e u))
    rw [hu, he y, he u, add_sub_add_right_eq_sub]
  refine ContinuousLinearMap.ext fun g => ?_
  have h2 := hkey ((Transport.moveLp e hP).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  exact h2

/-- All rules except the bound for distant sources, which is a hypothesis here. -/
theorem isCountFamily_of_kernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3, Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q)) (hK : IsKernelFamily κ K) (C₀ : ℝ≥0)
    (hsmall : ∀ (P Q : Set Space3) (x₀ : Space3) (r : ℝ), 0 < r → Apart P Q → Q ⊆ Metric.closedBall x₀ r →
      (∀ y ∈ P, 16 * r ≤ dist y x₀) → ∀ᶠ t : ℝ in atTop, countAbove (snum (K P Q)) t ≤ C₀ * ENNReal.ofReal (t ^ 2)) :
    IsCountFamily C₀ (fun P Q => countAbove (snum (K P Q))) := by
  refine
    { monotone := fun P Q => family_countAbove_monotone (snum (K P Q))
      empty_right := fun P t _ _ => family_kernel_empty_right K P t
      mono := ?_
      union_left := ?_
      union_right := ?_
      blocks := ?_
      small := hsmall
      translate := ?_ }
  · intro P P' Q Q' t hP hQ hbig hPP' hQQ'
    exact family_countAbove_mono
      (family_kernel_snum_mono κ K hK P P' Q Q' hP hQ hbig hPP' hQQ') t
  · intro P P' Q hPQ hP'Q
    exact family_kernel_union_left κ K hK P P' Q hPQ hP'Q
  · intro P Q Q' hPQ hPQ'
    exact family_kernel_union_right κ K hK P Q Q' hPQ hPQ'
  · intro ι _ P Q hP hQ hdP hdQ hbig
    classical
    obtain ⟨U, V, R, hR, hU, hV, hblock⟩ :=
      family_kernel_block_model κ K hK P Q hP hQ hdP hdQ hbig
    exact family_countAbove_block_perturbation_le U V hU hV
      (fun i => K (P i) (Q i))
      (K (⋃ i, P i) (⋃ i, Q i))
      (fun i => K (⋃ j, ⋃ (_ : j ≠ i), P j) (Q i))
      R hR hblock
  · intro v P Q t hPQ
    obtain ⟨A, B, hcomp⟩ :=
      family_kernel_translate_equiv κ K hK v P Q hPQ
    exact family_countAbove_isometric_equiv A B (K P Q)
      (K ((fun x => x + v) '' P) ((fun x => x + v) '' Q)) hcomp t

end MaxwellCapacity
