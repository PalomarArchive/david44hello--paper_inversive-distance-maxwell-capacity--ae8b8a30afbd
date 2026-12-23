/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumBridge
public import MaxwellCapacity.Waves.ModeShift

/-! The lower bound for the products of the singular numbers of an operator in wave form. -/

@[expose] public section

open MeasureTheory Set Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

/-- Multiplication by a fixed nonnegative constant preserves negligibility. -/
private theorem join_isNegligible_mul (c : ℝ) (hc : 0 ≤ c)
    {v : ℕ → ℝ} (hv : IsNegligible v) :
    IsNegligible (fun n => c * v n) := by
  intro Λ
  have hlarge : ∀ᶠ n : ℕ in atTop, c ≤ Real.exp (√(n : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (c ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsq : c ^ 2 ≤ (n : ℝ) := by
      exact le_trans hN.le (by exact_mod_cast hn)
    have hroot : c ≤ √(n : ℝ) := by
      calc
        c = √(c ^ 2) := (Real.sqrt_sq hc).symm
        _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hsq
    have hexp := Real.add_one_le_exp (√(n : ℝ))
    linarith
  filter_upwards [hv (Λ + 1), hlarge] with n hn hcn
  calc
    c * v n ≤ c * Real.exp (-((Λ + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_left hn hc
    _ ≤ Real.exp (√(n : ℝ)) * Real.exp (-((Λ + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_right hcn (Real.exp_nonneg _)
    _ = Real.exp (-(Λ * √(n : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Pointwise domination by a negligible sequence implies negligibility. -/
private theorem join_isNegligible_mono
    {v w : ℕ → ℝ} (hw : IsNegligible w) (h : ∀ n, v n ≤ w n) :
    IsNegligible v := by
  intro Λ
  filter_upwards [hw Λ] with n hn
  exact (h n).trans hn

/-- The sum of two negligible sequences is negligible. -/
private theorem join_isNegligible_add
    {v w : ℕ → ℝ} (hv : IsNegligible v) (hw : IsNegligible w) :
    IsNegligible (fun n => v n + w n) := by
  have hmax : IsNegligible (fun n => max (v n) (w n)) := by
    intro Λ
    filter_upwards [hv Λ, hw Λ] with n hn hn'
    exact max_le hn hn'
  apply join_isNegligible_mono
    (join_isNegligible_mul 2 (by norm_num) hmax)
  intro n
  have hvn := le_max_left (v n) (w n)
  have hwn := le_max_right (v n) (w n)
  linarith

/-- A reindexing with an eventual linear lower bound preserves negligibility. -/
private theorem join_isNegligible_reindex
    (f : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hf : Tendsto f atTop atTop)
    (hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c * (f n : ℝ))
    {v : ℕ → ℝ} (hv : IsNegligible v) :
    IsNegligible (fun n => v (f n)) := by
  intro Λ
  filter_upwards
    [hf.eventually (hv (max Λ 0 * √c)), hbound] with n hn hbn
  have hroot : √(n : ℝ) ≤ √c * √(f n : ℝ) := by
    calc
      √(n : ℝ) ≤ √(c * (f n : ℝ)) := Real.sqrt_le_sqrt hbn
      _ = √c * √(f n : ℝ) := by rw [Real.sqrt_mul hc]
  have hexponent :
      Λ * √(n : ℝ) ≤ (max Λ 0 * √c) * √(f n : ℝ) := by
    calc
      Λ * √(n : ℝ) ≤ max Λ 0 * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left Λ 0) (Real.sqrt_nonneg _)
      _ ≤ max Λ 0 * (√c * √(f n : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (le_max_right Λ 0)
      _ = (max Λ 0 * √c) * √(f n : ℝ) := by ring
  exact hn.trans (Real.exp_le_exp.mpr (neg_le_neg hexponent))

/-- Division of the index by a positive integer, followed by a fixed shift,
preserves negligibility. -/
private theorem join_isNegligible_div_sub
    (q : ℕ) (hq : 0 < q) (r : ℕ)
    {v : ℕ → ℝ} (hv : IsNegligible v) :
    IsNegligible (fun n => v (n / q - r)) := by
  have hf : Tendsto (fun n : ℕ => n / q - r) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop ((N + r) * q)] with n hn
    have hdiv : N + r ≤ n / q :=
      (Nat.le_div_iff_mul_le hq).2 hn
    omega
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ≤ (2 * (q : ℝ)) * ((n / q - r : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop ((2 * (r + 1)) * q)] with n hn
    have hdiv : 2 * (r + 1) ≤ n / q :=
      (Nat.le_div_iff_mul_le hq).2 hn
    have hmod := Nat.mod_lt n hq
    have hdecomp := Nat.mod_add_div n q
    have hlt : n < q * (n / q + 1) := by
      nlinarith
    have hidx : n / q + 1 ≤ 2 * (n / q - r) := by
      omega
    have hnat : n ≤ (2 * q) * (n / q - r) := by
      calc
        n ≤ q * (n / q + 1) := hlt.le
        _ ≤ q * (2 * (n / q - r)) := Nat.mul_le_mul_left q hidx
        _ = (2 * q) * (n / q - r) := by ring
    exact_mod_cast hnat
  exact join_isNegligible_reindex
    (fun n => n / q - r) (2 * (q : ℝ)) (by positivity) hf hbound hv

/-- Negligible singular numbers remain negligible under bounded two-sided composition. -/
private theorem join_isNegligible_snum_comp
    {U V W Q : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (S : W →L[ℂ] Q) (T : V →L[ℂ] W) (A : U →L[ℂ] V)
    (hT : IsNegligible (snum T)) :
    IsNegligible (snum (S ∘L T ∘L A)) := by
  have hmul :
      IsNegligible (fun n => (‖S‖ * ‖A‖) * snum T n) :=
    join_isNegligible_mul (‖S‖ * ‖A‖)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hT
  intro Λ
  filter_upwards [hmul Λ] with n hn
  calc
    snum (S ∘L T ∘L A) n ≤ ‖S‖ * snum T n * ‖A‖ :=
      snum_comp_comp_le S T A n
    _ = (‖S‖ * ‖A‖) * snum T n := by ring
    _ ≤ Real.exp (-(Λ * √(n : ℝ))) := hn

/-- The singular numbers of the zero operator are negligible. -/
private theorem join_isNegligible_snum_zero
    {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    IsNegligible (snum (0 : U →L[ℂ] V)) := by
  intro Λ
  apply Filter.Eventually.of_forall
  intro n
  have hz : snum (0 : U →L[ℂ] V) n = 0 := by
    simpa only [zero_smul, norm_zero, zero_mul] using
      (snum_smul (0 : ℂ) (0 : U →L[ℂ] V) n)
  rw [hz]
  exact Real.exp_nonneg _

/-- The sum of two operators with negligible singular numbers has negligible
singular numbers. -/
private theorem join_isNegligible_snum_add
    {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (S T : U →L[ℂ] V)
    (hS : IsNegligible (snum S)) (hT : IsNegligible (snum T)) :
    IsNegligible (snum (S + T)) := by
  have hS' : IsNegligible (fun n => snum S (n / 2)) := by
    simpa only [Nat.sub_zero] using
      (join_isNegligible_div_sub 2 (by norm_num) 0 hS)
  have hT' : IsNegligible (fun n => snum T (n / 2)) := by
    simpa only [Nat.sub_zero] using
      (join_isNegligible_div_sub 2 (by norm_num) 0 hT)
  apply join_isNegligible_mono (join_isNegligible_add hS' hT')
  intro n
  calc
    snum (S + T) n ≤ snum (S + T) (n / 2 + n / 2) :=
      snum_antitone (S + T) (by omega)
    _ ≤ snum S (n / 2) + snum T (n / 2) :=
      snum_add_le S T (n / 2) (n / 2)

/-- A finite sum of operators with negligible singular numbers has negligible
singular numbers. -/
private theorem join_isNegligible_snum_sum
    {ι U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s : Finset ι) (T : ι → U →L[ℂ] V)
    (hT : ∀ i ∈ s, IsNegligible (snum (T i))) :
    IsNegligible (snum (∑ i ∈ s, T i)) := by
  classical
  revert hT
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa only [Finset.sum_empty] using
      (join_isNegligible_snum_zero (U := U) (V := V))
  · intro i s hi ih hT
    have hi' : IsNegligible (snum (T i)) :=
      hT i (Finset.mem_insert_self i s)
    have hs' : IsNegligible (snum (∑ j ∈ s, T j)) :=
      ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using
      (join_isNegligible_snum_add (T i) (∑ j ∈ s, T j) hi' hs')

/-- A finite-rank perturbation preserves negligible singular numbers. -/
private theorem join_isNegligible_snum_add_rank
    {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T R : U →L[ℂ] V) (r : ℕ)
    (hR : LinearMap.rank (R : U →ₗ[ℂ] V) ≤ (r : Cardinal))
    (hT : IsNegligible (snum T)) :
    IsNegligible (snum (T + R)) := by
  have hshift : IsNegligible (fun n => snum T (n - r)) := by
    simpa only [Nat.div_one] using
      (join_isNegligible_div_sub 1 (by norm_num) r hT)
  intro Λ
  filter_upwards [hshift Λ, eventually_ge_atTop r] with n hn hnr
  calc
    snum (T + R) n = snum (T + R) (n - r + r) := by
      rw [Nat.sub_add_cancel hnr]
    _ ≤ snum T (n - r) := snum_add_rank_le T R (n - r) r hR
    _ ≤ Real.exp (-(Λ * √(n : ℝ))) := hn

/-- A dimension-multiplying transfer of coercive subspaces gives the repeated
singular-number lower bound. -/
private theorem join_copies_lower_of_geometry
    {Z Q : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (p : ℕ) (hp : 0 < p)
    (T : Z →L[ℂ] Z) (D : Q →L[ℂ] Q) (a : ℝ) (ha : 0 < a)
    (hgeometry :
      ∀ (V : Submodule ℂ Z), FiniteDimensional ℂ V →
        ∀ τ : ℝ, 0 ≤ τ →
          (∀ x ∈ V, τ * ‖x‖ ≤ ‖T x‖) →
          ∃ W : Submodule ℂ Q, FiniteDimensional ℂ W ∧
            Module.finrank ℂ W = p * Module.finrank ℂ V ∧
            ∀ x ∈ W, (a * τ) * ‖x‖ ≤ ‖D x‖) :
    ∀ j, a * snum T (j / p) ≤ snum D j := by
  intro j
  by_contra hnot
  have hbad : snum D j < a * snum T (j / p) :=
    lt_of_not_ge hnot
  have hdiv : snum D j / a < snum T (j / p) := by
    apply (div_lt_iff₀ ha).2
    simpa only [mul_comm] using hbad
  obtain ⟨τ, hτlo, hτhi⟩ := exists_between hdiv
  have hτ : 0 ≤ τ :=
    (div_nonneg (snum_nonneg D j) ha.le).trans hτlo.le
  obtain ⟨V, hV, hVdim, hVT⟩ :=
    exists_subspace_of_lt_snum T (j / p) τ hτ hτhi
  obtain ⟨W, hW, hWdim, hWD⟩ :=
    hgeometry V hV τ hτ hVT
  letI : FiniteDimensional ℂ W := hW
  have hj : j < Module.finrank ℂ W := by
    rw [hWdim, hVdim]
    have hmod := Nat.mod_lt j hp
    have hdecomp := Nat.mod_add_div j p
    nlinarith
  have hcoercive : a * τ ≤ snum D j :=
    le_snum_of_subspace D j W hj hWD
  have hτlo' : snum D j < τ * a :=
    (div_lt_iff₀ ha).1 hτlo
  nlinarith

private theorem join_sum_finiteDimensional {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (s : Finset ι) (f : ι → E →L[ℂ] F) (h : ∀ i ∈ s, FiniteDimensional ℂ (LinearMap.range (f i : E →ₗ[ℂ] F))) :
    FiniteDimensional ℂ (LinearMap.range ((∑ i ∈ s, f i : E →L[ℂ] F) : E →ₗ[ℂ] F)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : LinearMap.range ((∑ i ∈ (∅ : Finset ι), f i : E →L[ℂ] F) : E →ₗ[ℂ] F) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext x
      simp
    rw [h1]
    infer_instance
  | insert i s hi ih =>
    haveI := h i (Finset.mem_insert_self i s)
    haveI := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h1 : LinearMap.range ((∑ i ∈ insert i s, f i : E →L[ℂ] F) : E →ₗ[ℂ] F) ≤
        LinearMap.range (f i : E →ₗ[ℂ] F) ⊔ LinearMap.range ((∑ i ∈ s, f i : E →L[ℂ] F) : E →ₗ[ℂ] F) := by
      rintro y ⟨x, rfl⟩
      rw [Finset.sum_insert hi]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    exact Submodule.finiteDimensional_of_le h1

private theorem join_comp_finiteDimensional {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : G →L[ℂ] H) (R : F →L[ℂ] G) (B : E →L[ℂ] F) (h : FiniteDimensional ℂ (LinearMap.range (R : F →ₗ[ℂ] G))) :
    FiniteDimensional ℂ (LinearMap.range ((A ∘L R ∘L B : E →L[ℂ] H) : E →ₗ[ℂ] H)) := by
  have h1 : LinearMap.range ((A ∘L R ∘L B : E →L[ℂ] H) : E →ₗ[ℂ] H) ≤ (LinearMap.range (R : F →ₗ[ℂ] G)).map (A : G →ₗ[ℂ] H) := by
    rintro y ⟨x, rfl⟩
    exact ⟨R (B x), ⟨B x, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le h1

/-- The geometric and finite-rank parts of the block construction. -/
private theorem join_copies_block_geometry
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (p : ℕ) (hp : 0 < p) (K : X →L[ℂ] Y)
    (B : Fin p → Z →L[ℂ] X) (B' : Fin p → Z →L[ℂ] Y) (T : Z →L[ℂ] Z)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (R N : Fin p → Fin p → Z →L[ℂ] Z)
    (hR : ∀ s s', FiniteDimensional ℂ (LinearMap.range (R s s' : Z →ₗ[ℂ] Z)))
    (h : ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
      (if s = s' then σ s • T else 0) + R s s' + N s s') :
    ∃ (A : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] X)
      (A' : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Y)
      (D R₀ : PiLp 2 (fun _ : Fin p => Z) →L[ℂ]
        PiLp 2 (fun _ : Fin p => Z))
      (I : Fin p → Z →L[ℂ] PiLp 2 (fun _ : Fin p => Z))
      (P : Fin p → PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Z)
      (a : ℝ) (r : ℕ),
      0 < a ∧
        LinearMap.rank
          (R₀ : PiLp 2 (fun _ : Fin p => Z) →ₗ[ℂ]
            PiLp 2 (fun _ : Fin p => Z)) ≤ (r : Cardinal) ∧
        D = (ContinuousLinearMap.adjoint A' ∘L K ∘L A) +
          ((∑ s : Fin p, ∑ s' : Fin p, I s ∘L N s s' ∘L P s') + R₀) ∧
        ∀ (V : Submodule ℂ Z), FiniteDimensional ℂ V →
          ∀ τ : ℝ, 0 ≤ τ →
            (∀ x ∈ V, τ * ‖x‖ ≤ ‖T x‖) →
            ∃ W : Submodule ℂ (PiLp 2 (fun _ : Fin p => Z)),
              FiniteDimensional ℂ W ∧
              Module.finrank ℂ W = p * Module.finrank ℂ V ∧
              ∀ x ∈ W, (a * τ) * ‖x‖ ≤ ‖D x‖ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Fin p → PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Z, ∀ s x, P s x = x s :=
    ⟨fun s => PiLp.proj 2 (fun _ : Fin p => Z) s, fun s x => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin p → Z →L[ℂ] PiLp 2 (fun _ : Fin p => Z), ∀ s, J s = ContinuousLinearMap.adjoint (P s) := ⟨_, fun s => rfl⟩
  have hJa : ∀ s z t, J s z t = if t = s then z else 0 := by
    intro s z t
    have h1 : J s z = WithLp.toLp 2 (Pi.single s z) := by
      refine ext_inner_left ℂ fun y => ?_
      rw [hJ, ContinuousLinearMap.adjoint_inner_right, hP, PiLp.inner_apply, Finset.sum_eq_single s]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    rw [h1]
    by_cases ht : t = s
    · subst ht
      simp
    · simp [ht, Pi.single_eq_of_ne ht]
  obtain ⟨A, hA⟩ : ∃ A : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] X, A = ∑ s, B s ∘L P s := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Y, A' = ∑ s, B' s ∘L P s := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] PiLp 2 (fun _ : Fin p => Z), D = ∑ s, J s ∘L (σ s • T) ∘L P s := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] PiLp 2 (fun _ : Fin p => Z),
      R₀ = ∑ s, ∑ s', (-(J s)) ∘L R s s' ∘L P s' := ⟨_, rfl⟩
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ∀ s, a ≤ ‖σ s‖ := by
    haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ (fun s => ‖σ s‖) Finset.univ_nonempty
    exact ⟨‖σ s₀‖, norm_pos_iff.2 (hσ s₀), fun s => hs₀ s (Finset.mem_univ s)⟩
  have hfin : FiniteDimensional ℂ (LinearMap.range (R₀ : PiLp 2 (fun _ : Fin p => Z) →ₗ[ℂ] PiLp 2 (fun _ : Fin p => Z))) := by
    rw [hR₀]
    exact join_sum_finiteDimensional _ _ fun s _ => join_sum_finiteDimensional _ _ fun s' _ => join_comp_finiteDimensional _ _ _ (hR s s')
  have hDa : ∀ x s, D x s = σ s • T (x s) := by
    intro x s
    have h1 : D x = ∑ t, J t (σ t • T (x t)) := by
      rw [hD, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      change J t (σ t • T (P t x)) = _
      rw [hP]
    rw [h1, ← hP s, map_sum]
    simp only [hP, hJa]
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp
  refine ⟨A, A', D, R₀, fun s => -(J s), P, a, Module.finrank ℂ (LinearMap.range
    (R₀ : PiLp 2 (fun _ : Fin p => Z) →ₗ[ℂ] PiLp 2 (fun _ : Fin p => Z))), ha0, ?_, ?_, ?_⟩
  · change Module.rank ℂ (LinearMap.range _) ≤ _
    rw [Module.finrank_eq_rank]
  · refine ContinuousLinearMap.ext fun x => ?_
    have h1 : (ContinuousLinearMap.adjoint A' ∘L K ∘L A) x = ∑ s, ∑ s', J s ((ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s') (x s')) := by
      change ContinuousLinearMap.adjoint A' (K (A x)) = _
      have h2 : A x = ∑ s', B s' (x s') := by
        rw [hA, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun s' _ => by rw [ContinuousLinearMap.comp_apply, hP]
      have h3 : ∀ y, ContinuousLinearMap.adjoint A' y = ∑ s, J s (ContinuousLinearMap.adjoint (B' s) y) := by
        intro y
        refine ext_inner_left ℂ fun w => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, hA', ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hJ, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
      rw [h3, h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, map_sum, map_sum]
      rfl
    have h4 : D x = ∑ s, ∑ s', J s ((if s = s' then σ s • T else 0) (x s')) := by
      rw [hD, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [Ne.symm hs']) (by simp)]
      simp only [if_true]
      change J s ((σ s • T) (P s x)) = _
      rw [hP]
    have h5 : (∑ s, ∑ s', (-(J s)) ∘L N s s' ∘L P s') x = ∑ s, ∑ s', -(J s (N s s' (x s'))) := by
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s' _ => ?_
      change -(J s (N s s' (P s' x))) = _
      rw [hP]
    have h6 : R₀ x = ∑ s, ∑ s', -(J s (R s s' (x s'))) := by
      rw [hR₀, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s' _ => ?_
      change -(J s (R s s' (P s' x))) = _
      rw [hP]
    change D x = (ContinuousLinearMap.adjoint A' ∘L K ∘L A) x + ((∑ s, ∑ s', (-(J s)) ∘L N s s' ∘L P s') x + R₀ x)
    rw [h1, h4, h5, h6, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [h s s', ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add, map_add]
    abel
  · intro V hV τ hτ hVT
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin p → V) →ₗ[ℂ] PiLp 2 (fun _ : Fin p => Z), ∀ v s, Φ v s = (v s : Z) :=
      ⟨{ toFun := fun v => WithLp.toLp 2 fun s => (v s : Z), map_add' := fun x y => rfl, map_smul' := fun c x => rfl }, fun v s => rfl⟩
    have hinj : Function.Injective Φ := by
      intro v w hvw
      funext s
      refine Subtype.ext ?_
      rw [← hΦ, ← hΦ, hvw]
    refine ⟨LinearMap.range Φ, inferInstance, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rintro x ⟨v, rfl⟩
      rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_pow, hDa, norm_smul]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := hVT (Φ v s) (by rw [hΦ]; exact (v s).2)
      calc a * τ * ‖Φ v s‖ = a * (τ * ‖Φ v s‖) := by ring
        _ ≤ ‖σ s‖ * ‖T (Φ v s)‖ := mul_le_mul (ha s) h1 (by positivity) (norm_nonneg _)

/-- Algebraic block assembly and the diagonal coercive-subspace estimate. -/
private theorem join_copies_block_model
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (p : ℕ) (hp : 0 < p) (K : X →L[ℂ] Y)
    (B : Fin p → Z →L[ℂ] X) (B' : Fin p → Z →L[ℂ] Y) (T : Z →L[ℂ] Z)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (R N : Fin p → Fin p → Z →L[ℂ] Z)
    (hR : ∀ s s', FiniteDimensional ℂ (LinearMap.range (R s s' : Z →ₗ[ℂ] Z)))
    (h : ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
      (if s = s' then σ s • T else 0) + R s s' + N s s') :
    ∃ (A : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] X)
      (A' : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Y)
      (D R₀ : PiLp 2 (fun _ : Fin p => Z) →L[ℂ]
        PiLp 2 (fun _ : Fin p => Z))
      (I : Fin p → Z →L[ℂ] PiLp 2 (fun _ : Fin p => Z))
      (P : Fin p → PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Z)
      (a : ℝ) (r : ℕ),
      0 < a ∧
        LinearMap.rank
          (R₀ : PiLp 2 (fun _ : Fin p => Z) →ₗ[ℂ]
            PiLp 2 (fun _ : Fin p => Z)) ≤ (r : Cardinal) ∧
        D = (ContinuousLinearMap.adjoint A' ∘L K ∘L A) +
          ((∑ s : Fin p, ∑ s' : Fin p, I s ∘L N s s' ∘L P s') + R₀) ∧
        ∀ j, a * snum T (j / p) ≤ snum D j := by
  obtain ⟨A, A', D, R₀, I, P, a, r, ha, hR₀, hD, hgeometry⟩ :=
    join_copies_block_geometry p hp K B B' T σ hσ R N hR h
  refine ⟨A, A', D, R₀, I, P, a, r, ha, hR₀, hD, ?_⟩
  exact join_copies_lower_of_geometry p hp T D a ha hgeometry

/-- The block-operator construction needed for `snum_copies_le`. -/
private theorem join_copies_model
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (p : ℕ) (hp : 0 < p) (K : X →L[ℂ] Y)
    (B : Fin p → Z →L[ℂ] X) (B' : Fin p → Z →L[ℂ] Y) (T : Z →L[ℂ] Z)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (R N : Fin p → Fin p → Z →L[ℂ] Z)
    (hR : ∀ s s', FiniteDimensional ℂ (LinearMap.range (R s s' : Z →ₗ[ℂ] Z)))
    (hN : ∀ s s', IsNegligible (snum (N s s')))
    (h : ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
      (if s = s' then σ s • T else 0) + R s s' + N s s') :
    ∃ (A : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] X)
      (A' : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] Y)
      (D E : PiLp 2 (fun _ : Fin p => Z) →L[ℂ] PiLp 2 (fun _ : Fin p => Z))
      (a : ℝ),
      0 < a ∧ IsNegligible (snum E) ∧
        D = (ContinuousLinearMap.adjoint A' ∘L K ∘L A) + E ∧
        ∀ j, a * snum T (j / p) ≤ snum D j := by
  obtain ⟨A, A', D, R₀, I, P, a, r, ha, hR₀, hD, hlow⟩ :=
    join_copies_block_model p hp K B B' T σ hσ R N hR h
  have hsum :
      IsNegligible
        (snum (∑ s : Fin p, ∑ s' : Fin p, I s ∘L N s s' ∘L P s')) := by
    apply join_isNegligible_snum_sum Finset.univ
    intro s _
    apply join_isNegligible_snum_sum Finset.univ
    intro s' _
    exact join_isNegligible_snum_comp (I s) (N s s') (P s') (hN s s')
  refine ⟨A, A', D,
    (∑ s : Fin p, ∑ s' : Fin p, I s ∘L N s s' ∘L P s') + R₀,
    a, ha, ?_, hD, hlow⟩
  exact join_isNegligible_snum_add_rank
    (∑ s : Fin p, ∑ s' : Fin p, I s ∘L N s s' ∘L P s')
    R₀ r hR₀ hsum

/-- Copies of one operator: the compression of `K` to `p` families of modes, `K_{ss'} = B'_s* K B_{s'}`, is up to finite rank and
negligible operators diagonal with entries `σ_s T`. Then every singular number of `T` is repeated `p` times in `K`. -/
theorem snum_copies_le {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace Z] (p : ℕ) (hp : 0 < p) (K : X →L[ℂ] Y) (B : Fin p → Z →L[ℂ] X) (B' : Fin p → Z →L[ℂ] Y) (T : Z →L[ℂ] Z)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0) (R N : Fin p → Fin p → Z →L[ℂ] Z)
    (hR : ∀ s s', FiniteDimensional ℂ (LinearMap.range (R s s' : Z →ₗ[ℂ] Z))) (hN : ∀ s s', IsNegligible (snum (N s s')))
    (h : ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' = (if s = s' then σ s • T else 0) + R s s' + N s s') :
    ∃ (C : ℝ) (v : ℕ → ℝ), 0 < C ∧ IsNegligible v ∧ ∀ m n, snum T ((m + n) / p) ≤ C * snum K n + v m := by
  obtain ⟨A, A', D, E, a, ha, hE, hD, hlow⟩ :=
    join_copies_model p hp K B B' T σ hσ R N hR hN h
  let L : ℝ := ‖ContinuousLinearMap.adjoint A'‖ * ‖A‖
  let v : ℕ → ℝ := fun m => a⁻¹ * snum E m
  have hL : 0 ≤ L := by
    change 0 ≤ ‖ContinuousLinearMap.adjoint A'‖ * ‖A‖
    exact mul_nonneg
      (norm_nonneg (ContinuousLinearMap.adjoint A')) (norm_nonneg A)
  have hv : IsNegligible v := by
    change IsNegligible (fun m => a⁻¹ * snum E m)
    exact join_isNegligible_mul a⁻¹ (inv_nonneg.mpr ha.le) hE
  refine ⟨(L + 1) / a, v, div_pos (by linarith) ha, hv, ?_⟩
  intro m n
  have hbound :
      a * snum T ((m + n) / p) ≤ L * snum K n + snum E m := by
    calc
      a * snum T ((m + n) / p) ≤ snum D (m + n) :=
        hlow (m + n)
      _ = snum ((ContinuousLinearMap.adjoint A' ∘L K ∘L A) + E) (n + m) := by
        rw [hD, Nat.add_comm m n]
      _ ≤ snum (ContinuousLinearMap.adjoint A' ∘L K ∘L A) n + snum E m :=
        snum_add_le _ _ n m
      _ ≤ (‖ContinuousLinearMap.adjoint A'‖ * snum K n * ‖A‖) + snum E m :=
        add_le_add
          (snum_comp_comp_le (ContinuousLinearMap.adjoint A') K A n)
          (le_refl (snum E m))
      _ = L * snum K n + snum E m := by
        dsimp [L]
        ring
  have hdiv :
      snum T ((m + n) / p) ≤ (L * snum K n + snum E m) / a := by
    apply (le_div_iff₀ ha).2
    calc
      snum T ((m + n) / p) * a = a * snum T ((m + n) / p) := mul_comm _ _
      _ ≤ L * snum K n + snum E m := hbound
  have hcoef : L / a ≤ (L + 1) / a :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  calc
    snum T ((m + n) / p) ≤ (L * snum K n + snum E m) / a := hdiv
    _ = (L / a) * snum K n + v m := by
      dsimp [v]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ((L + 1) / a) * snum K n + v m :=
      add_le_add
        (mul_le_mul_of_nonneg_right hcoef (snum_nonneg K n))
        (le_refl (v m))

/-- The quotient is constant inside each complete block of length `p`. -/
private theorem join_div_mul_add
    (p : ℕ) (hp : 0 < p) (q r : ℕ) (hr : r < p) :
    (q * p + r) / p = q := by
  have hlo : q ≤ (q * p + r) / p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : ¬ q + 1 ≤ (q * p + r) / p := by
    intro h
    have hh := (Nat.le_div_iff_mul_le hp).1 h
    nlinarith
  omega

/-- Products over complete blocks repeat each factor exactly `p` times. -/
private theorem join_prod_copies_blocks
    (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ) (q : ℕ) :
    (∏ j ∈ Finset.range (q * p), g (j / p)) =
      (∏ i ∈ Finset.range q, g i) ^ p := by
  induction q with
  | zero =>
      simp
  | succ q ih =>
      have hblock :
          (∏ j ∈ Finset.range p, g ((q * p + j) / p)) = g q ^ p := by
        calc
          (∏ j ∈ Finset.range p, g ((q * p + j) / p)) =
              ∏ _j ∈ Finset.range p, g q := by
                apply Finset.prod_congr rfl
                intro j hj
                rw [join_div_mul_add p hp q j (Finset.mem_range.mp hj)]
          _ = g q ^ p := by simp
      calc
        (∏ j ∈ Finset.range (q.succ * p), g (j / p)) =
            (∏ j ∈ Finset.range (q * p), g (j / p)) *
              (∏ j ∈ Finset.range p, g ((q * p + j) / p)) := by
                rw [Nat.succ_mul, Finset.prod_range_add]
        _ = (∏ i ∈ Finset.range q, g i) ^ p * g q ^ p := by
              rw [ih, hblock]
        _ = (∏ i ∈ Finset.range q.succ, g i) ^ p := by
              rw [Finset.prod_range_succ, mul_pow]

/-- A partial block is expressed using two adjacent prefix products. -/
private theorem join_prod_copies_prefix
    (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ)
    (q r : ℕ) (hr : r < p) :
    (∏ j ∈ Finset.range (q * p + r), g (j / p)) =
      (∏ i ∈ Finset.range q, g i) ^ (p - r) *
        (∏ i ∈ Finset.range (q + 1), g i) ^ r := by
  have hblock :
      (∏ j ∈ Finset.range r, g ((q * p + j) / p)) = g q ^ r := by
    calc
      (∏ j ∈ Finset.range r, g ((q * p + j) / p)) =
          ∏ _j ∈ Finset.range r, g q := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [join_div_mul_add p hp q j
              ((Finset.mem_range.mp hj).trans hr)]
      _ = g q ^ r := by simp
  calc
    (∏ j ∈ Finset.range (q * p + r), g (j / p)) =
        (∏ i ∈ Finset.range q, g i) ^ p * g q ^ r := by
          rw [Finset.prod_range_add,
            join_prod_copies_blocks p hp g q, hblock]
    _ = (∏ i ∈ Finset.range q, g i) ^ (p - r) *
        (∏ i ∈ Finset.range (q + 1), g i) ^ r := by
          rw [Finset.prod_range_succ, mul_pow, ← mul_assoc,
            ← pow_add, Nat.sub_add_cancel hr.le]

/-- Comparison of all prefix products survives repetition of each term. -/
private theorem join_prod_copies_mono
    (p : ℕ) (hp : 0 < p) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ n, (∏ i ∈ Finset.range n, f i) ≤
      ∏ i ∈ Finset.range n, g i)
    (n : ℕ) :
    (∏ j ∈ Finset.range n, f (j / p)) ≤
      ∏ j ∈ Finset.range n, g (j / p) := by
  let q := n / p
  let r := n % p
  have hr : r < p := Nat.mod_lt n hp
  have hn : q * p + r = n := by
    dsimp [q, r]
    have hdecomp := Nat.mod_add_div n p
    nlinarith
  have hfEq := join_prod_copies_prefix p hp f q r hr
  have hgEq := join_prod_copies_prefix p hp g q r hr
  rw [hn] at hfEq hgEq
  rw [hfEq, hgEq]
  have hfq : 0 ≤ ∏ i ∈ Finset.range q, f i :=
    Finset.prod_nonneg (fun i _ => hf i)
  have hfq' : 0 ≤ ∏ i ∈ Finset.range (q + 1), f i :=
    Finset.prod_nonneg (fun i _ => hf i)
  have hgq : 0 ≤ ∏ i ∈ Finset.range q, g i :=
    Finset.prod_nonneg (fun i _ => hg i)
  exact mul_le_mul
    (pow_le_pow_left₀ hfq (h q) (p - r))
    (pow_le_pow_left₀ hfq' (h (q + 1)) r)
    (pow_nonneg hfq' r)
    (pow_nonneg hgq (p - r))

/-- A product lower bound with a constant per term survives repetition. -/
private theorem join_prod_lower_copies
    (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (a A : ℝ) (hA : 0 ≤ A)
    (hprod : ∀ n,
      A ^ n * ∏ i ∈ Finset.range n,
        Real.exp (-(a * (Nat.sqrt i : ℝ))) ≤
          ∏ i ∈ Finset.range n, g i)
    (n : ℕ) :
    A ^ n * ∏ j ∈ Finset.range n,
      Real.exp (-(a * (Nat.sqrt (j / p) : ℝ))) ≤
        ∏ j ∈ Finset.range n, g (j / p) := by
  let f : ℕ → ℝ := fun i => A * Real.exp (-(a * (Nat.sqrt i : ℝ)))
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    exact mul_nonneg hA (Real.exp_nonneg _)
  have hprefix :
      ∀ q, (∏ i ∈ Finset.range q, f i) ≤
        ∏ i ∈ Finset.range q, g i := by
    intro q
    simpa only [f, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range] using hprod q
  have hrepeat := join_prod_copies_mono p hp f g hf hg hprefix n
  simpa only [f, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range] using hrepeat

/-- The index split used when passing from a high operator to a moment operator. -/
private theorem join_lower_split_index
    (p : ℕ) (hp : 0 < p) (m n : ℕ) :
    (m / 2 + n) / p + (m / 2) / p ≤ (m + n) / p := by
  apply (Nat.le_div_iff_mul_le hp).2
  have h₁ := Nat.div_mul_le_self (m / 2 + n) p
  have h₂ := Nat.div_mul_le_self (m / 2) p
  have hhalf : m / 2 + m / 2 ≤ m := by omega
  nlinarith

/-- A bounded two-sided change and a negligible remainder preserve the comparison. -/
private theorem join_lower_transfer
    {U V Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (p : ℕ) (hp : 0 < p) (K : U →L[ℂ] V)
    (H M M₀ A B A₀ B₀ : Z →L[ℂ] Z)
    (hM : M = (B ∘L H ∘L A) + (B₀ ∘L M₀ ∘L A₀))
    (hM₀ : IsNegligible (snum M₀))
    (C₁ : ℝ) (v₁ : ℕ → ℝ) (hC₁ : 0 < C₁)
    (hv₁ : IsNegligible v₁)
    (hcomp : ∀ m n,
      snum H ((m + n) / p) ≤ C₁ * snum K n + v₁ m) :
    ∃ (C : ℝ) (v : ℕ → ℝ),
      0 < C ∧ IsNegligible v ∧
        ∀ m n, snum M ((m + n) / p) ≤ C * snum K n + v m := by
  let L : ℝ := ‖B‖ * ‖A‖
  let L₀ : ℝ := ‖B₀‖ * ‖A₀‖
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL₀ : 0 ≤ L₀ := by
    dsimp [L₀]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hvhalf : IsNegligible (fun m => v₁ (m / 2)) := by
    simpa only [Nat.sub_zero] using
      (join_isNegligible_div_sub 2 (by norm_num) 0 hv₁)
  have hvlow' : IsNegligible (fun m => snum M₀ (m / p)) := by
    simpa only [Nat.sub_zero] using
      (join_isNegligible_div_sub p hp 0 hM₀)
  have hvlow : IsNegligible (fun m => snum M₀ ((m / 2) / p)) := by
    simpa only [Nat.sub_zero] using
      (join_isNegligible_div_sub 2 (by norm_num) 0 hvlow')
  let v : ℕ → ℝ :=
    fun m => L * v₁ (m / 2) + L₀ * snum M₀ ((m / 2) / p)
  have hv : IsNegligible v := by
    exact join_isNegligible_add
      (join_isNegligible_mul L hL hvhalf)
      (join_isNegligible_mul L₀ hL₀ hvlow)
  refine ⟨L * C₁ + 1, v, ?_, hv, ?_⟩
  · have hnonneg : 0 ≤ L * C₁ := mul_nonneg hL hC₁.le
    linarith
  · intro m n
    have hbound :
        snum M ((m + n) / p) ≤
          L * snum H ((m / 2 + n) / p) +
            L₀ * snum M₀ ((m / 2) / p) := by
      calc
        snum M ((m + n) / p) ≤
            snum M ((m / 2 + n) / p + (m / 2) / p) :=
          snum_antitone M (join_lower_split_index p hp m n)
        _ = snum ((B ∘L H ∘L A) + (B₀ ∘L M₀ ∘L A₀))
            ((m / 2 + n) / p + (m / 2) / p) := by
          rw [hM]
        _ ≤ snum (B ∘L H ∘L A) ((m / 2 + n) / p) +
            snum (B₀ ∘L M₀ ∘L A₀) ((m / 2) / p) :=
          snum_add_le _ _ _ _
        _ ≤ (‖B‖ * snum H ((m / 2 + n) / p) * ‖A‖) +
            (‖B₀‖ * snum M₀ ((m / 2) / p) * ‖A₀‖) :=
          add_le_add
            (snum_comp_comp_le B H A ((m / 2 + n) / p))
            (snum_comp_comp_le B₀ M₀ A₀ ((m / 2) / p))
        _ = L * snum H ((m / 2 + n) / p) +
            L₀ * snum M₀ ((m / 2) / p) := by
          dsimp [L, L₀]
          ring
    calc
      snum M ((m + n) / p) ≤
          L * snum H ((m / 2 + n) / p) +
            L₀ * snum M₀ ((m / 2) / p) := hbound
      _ ≤ L * (C₁ * snum K n + v₁ (m / 2)) +
          L₀ * snum M₀ ((m / 2) / p) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hcomp (m / 2) n) hL)
          (le_refl _)
      _ = (L * C₁) * snum K n + v m := by
        dsimp [v]
        ring
      _ ≤ (L * C₁ + 1) * snum K n + v m :=
        add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) (snum_nonneg K n))
          (le_refl _)

/-- The main wave weight has quadratic growth. -/
private theorem join_lower_weight_bound
    (k t : ℝ) (e : ℕ) (he : e ≤ 1) :
    |(t ^ 2 + k ^ 2) ^ e| ≤ (1 + k ^ 2) * (1 + t ^ 2) := by
  have heCases : e = 0 ∨ e = 1 := by omega
  have hprod : 0 ≤ k ^ 2 * t ^ 2 :=
    mul_nonneg (sq_nonneg k) (sq_nonneg t)
  rcases heCases with he0 | he1
  · simp only [he0, pow_zero, abs_one]
    nlinarith [sq_nonneg k, sq_nonneg t]
  · rw [he1, pow_one, abs_of_nonneg (add_nonneg (sq_nonneg t) (sq_nonneg k))]
    nlinarith

/-- A sufficiently large cutoff satisfies the strict high-wave condition. -/
private theorem join_lower_choose_cutoff
    (k s d : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      (1 + k ^ 2 / T₀ ^ 2) * s ^ 2 < d ^ 2 := by
  have hgap : 0 < d ^ 2 - s ^ 2 := by
    have hsum : 0 < d + s := by linarith
    nlinarith [mul_pos (sub_pos.mpr hsd) hsum]
  obtain ⟨T₀, hT₀⟩ :=
    exists_gt (max (1 : ℝ) (k ^ 2 * s ^ 2 / (d ^ 2 - s ^ 2)))
  have hT₁ : 1 < T₀ :=
    lt_of_le_of_lt (le_max_left _ _) hT₀
  have hTpos : 0 < T₀ := by linarith
  have hTsq : T₀ ≤ T₀ ^ 2 := by nlinarith
  have hratio : k ^ 2 * s ^ 2 / (d ^ 2 - s ^ 2) < T₀ :=
    lt_of_le_of_lt (le_max_right _ _) hT₀
  have hprod : k ^ 2 * s ^ 2 < T₀ ^ 2 * (d ^ 2 - s ^ 2) :=
    (div_lt_iff₀ hgap).1 (hratio.trans_le hTsq)
  have hid :
      (1 + k ^ 2 / T₀ ^ 2) * s ^ 2 =
        (T₀ ^ 2 * s ^ 2 + k ^ 2 * s ^ 2) / T₀ ^ 2 := by
    field_simp [hTpos.ne']
    <;> ring
  refine ⟨T₀, hT₁.le, ?_⟩
  rw [hid]
  apply (div_lt_iff₀ (sq_pos_of_pos hTpos)).2
  nlinarith

/-- Choose the inner and outer radii, preserving the inversive distance up to `ε`. -/
private theorem join_lower_choose_radii
    (k a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r r' r₂ r₂' r₃ r₃' T₀ : ℝ,
      0 < r ∧ 0 < r' ∧
      r < r₂ ∧ r₂ < a ∧ r' < r₂' ∧ r₂' < b ∧
      a < r₃ ∧ b < r₃' ∧ r₃ + r₃' < d ∧
      1 ≤ T₀ ∧
      (1 + k ^ 2 / T₀ ^ 2) * (r₃ + r₃') ^ 2 < d ^ 2 ∧
      inversiveDist r r' d ≤ inversiveDist a b d + ε := by
  have hcont :
      ContinuousAt (fun t : ℝ => inversiveDist (a - t) (b - t) d) 0 := by
    have hnum : 0 < d ^ 2 - a ^ 2 - b ^ 2 := by
      have hprod : 0 < (d - (a + b)) * (d + (a + b)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos ha hb]
    have hquot : 0 < (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) :=
      div_pos hnum (by positivity)
    unfold inversiveDist Real.arcosh
    fun_prop (disch := (simp only [sub_zero]; positivity))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hmin : 0 < min a (min b δ) :=
    lt_min_iff.mpr ⟨ha, lt_min_iff.mpr ⟨hb, hδ⟩⟩
  obtain ⟨η, hη, hηmin⟩ := exists_between hmin
  have hηa : η < a :=
    hηmin.trans_le (min_le_left _ _)
  have hηb : η < b :=
    hηmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ : η < δ :=
    hηmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist :
      dist (inversiveDist (a - η) (b - η) d)
        (inversiveDist (a - 0) (b - 0) d) < ε := by
    apply hclose
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hη] using hηδ
  have habs :
      |inversiveDist (a - η) (b - η) d - inversiveDist a b d| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hdist
  let ζ : ℝ := (d - a - b) / 4
  have hζ : 0 < ζ := by
    dsimp [ζ]
    linarith
  have houter : (a + ζ) + (b + ζ) < d := by
    dsimp [ζ]
    linarith
  obtain ⟨T₀, hT₀, hcut⟩ :=
    join_lower_choose_cutoff k ((a + ζ) + (b + ζ)) d
      (by linarith) houter
  refine ⟨a - η, b - η, a - η / 2, b - η / 2,
    a + ζ, b + ζ, T₀,
    by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, houter, hT₀, hcut, ?_⟩
  have hu := (abs_lt.mp habs).2
  linarith

/-- Changing the radii extracts row and column powers from each moment entry. -/
private theorem join_momentEntry_radius_change
    (a b a' b' d : ℝ) (s : ℤ → ℝ → ℝ)
    (m : ℤ) (i' i : ℕ) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    momentEntry a b d s m i' i =
      ((b / b') ^ (i' + m.natAbs) * (a / a') ^ (i + m.natAbs)) *
        momentEntry a' b' d s m i' i := by
  have hscale (x y t : ℝ) (hy : y ≠ 0) (n : ℕ) :
      (x * t) ^ n = (x / y) ^ n * (y * t) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp [hy]
    <;> ring
  unfold momentEntry
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [hscale a a' t ha' (i + m.natAbs),
      hscale b b' t hb' (i' + m.natAbs)]
    ring

/-- A uniform bound for the coefficients of the radius-changing diagonal. -/
private theorem join_lower_radius_coeff_bound
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (l : ℕ) :
    |√(2 * (l : ℝ) + 1) * q ^ l| ≤ 2 / (1 - q) := by
  have hden : 0 < 1 - q := by linarith
  have hpowOne : ∀ n : ℕ, q ^ n ≤ 1 := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ]
        calc
          q ^ n * q ≤ 1 * q :=
            mul_le_mul_of_nonneg_right ih hq0
          _ ≤ 1 := by simpa using hq1.le
  have hpowAnti : ∀ i j : ℕ, i ≤ j → q ^ j ≤ q ^ i := by
    intro i j hij
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add]
    calc
      q ^ i * q ^ v ≤ q ^ i * 1 :=
        mul_le_mul_of_nonneg_left (hpowOne v) (pow_nonneg hq0 i)
      _ = q ^ i := mul_one _
  have hsumLower :
      ((l : ℝ) + 1) * q ^ l ≤ ∑ j ∈ Finset.range (l + 1), q ^ j := by
    calc
      ((l : ℝ) + 1) * q ^ l =
          ∑ _j ∈ Finset.range (l + 1), q ^ l := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.range (l + 1), q ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpowAnti j l (by
          have hj' := Finset.mem_range.mp hj
          omega)
  have hsumId :
      ∀ n : ℕ,
        (1 - q) * (∑ j ∈ Finset.range n, q ^ j) = 1 - q ^ n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hsumUpper :
      (∑ j ∈ Finset.range (l + 1), q ^ j) ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ hden).2
    have hid := hsumId (l + 1)
    have hnonneg := pow_nonneg hq0 (l + 1)
    nlinarith
  have hlinear : ((l : ℝ) + 1) * q ^ l ≤ 1 / (1 - q) :=
    hsumLower.trans hsumUpper
  have hsqrt : √(2 * (l : ℝ) + 1) ≤ 2 * ((l : ℝ) + 1) := by
    calc
      √(2 * (l : ℝ) + 1) ≤ √((2 * ((l : ℝ) + 1)) ^ 2) :=
        Real.sqrt_le_sqrt (by
          have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
          nlinarith [sq_nonneg (l : ℝ)])
      _ = 2 * ((l : ℝ) + 1) := Real.sqrt_sq (by positivity)
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 l))]
  calc
    √(2 * (l : ℝ) + 1) * q ^ l ≤
        (2 * ((l : ℝ) + 1)) * q ^ l :=
      mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hq0 l)
    _ = 2 * (((l : ℝ) + 1) * q ^ l) := by ring
    _ ≤ 2 * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left hlinear (by norm_num)
    _ = 2 / (1 - q) := by ring

/-- The bounded diagonal compensating `Δ` while decreasing the radius. -/
private theorem join_lower_radius_diagonal
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ E : HarmSeq →L[ℂ] HarmSeq,
      ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
        E x (m, i) =
          ((√(2 * deg m i + 1) * (r / R) ^ deg m i : ℝ) : ℂ) *
            x (m, i) := by
  have hR : 0 < R := hr.trans hrR
  have hq0 : 0 ≤ r / R := (div_pos hr hR).le
  have hq1 : r / R < 1 :=
    (div_lt_iff₀ hR).2 (by simpa using hrR)
  let δ : ℤ × ℕ → ℝ :=
    fun u => √(2 * deg u.1 u.2 + 1) * (r / R) ^ deg u.1 u.2
  have hδ : ∀ u, |δ u| ≤ 2 / (1 - r / R) := by
    intro u
    exact join_lower_radius_coeff_bound (r / R) hq0 hq1 (deg u.1 u.2)
  obtain ⟨E, _, hE⟩ := exists_diagonal δ (2 / (1 - r / R)) hδ
  refine ⟨E, ?_⟩
  intro x m i
  exact hE x (m, i)

/-- Composing the compensating diagonal with `Δ`, in either order, leaves
only the radius ratio to the degree. -/
private theorem join_lower_normalized_radius_diagonal
    (q : ℝ) (E Δ : HarmSeq →L[ℂ] HarmSeq)
    (hE : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      E x (m, i) =
        ((√(2 * deg m i + 1) * q ^ deg m i : ℝ) : ℂ) * x (m, i))
    (hΔ : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      Δ x (m, i) =
        ((1 / √(2 * deg m i + 1) : ℝ) : ℂ) * x (m, i)) :
    (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      (E ∘L Δ) x (m, i) = ((q ^ deg m i : ℝ) : ℂ) * x (m, i)) ∧
    (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      (Δ ∘L E) x (m, i) = ((q ^ deg m i : ℝ) : ℂ) * x (m, i)) := by
  constructor
  · intro x m i
    have hroot : √(2 * deg m i + 1) ≠ (0 : ℝ) := by
      positivity
    have hcancel :
        (√(2 * deg m i + 1) * q ^ deg m i) *
          (1 / √(2 * deg m i + 1)) = q ^ deg m i := by
      field_simp [hroot]
      <;> ring
    change E (Δ x) (m, i) = _
    rw [hE, hΔ, ← mul_assoc, ← Complex.ofReal_mul, hcancel]
  · intro x m i
    have hroot : √(2 * deg m i + 1) ≠ (0 : ℝ) := by
      positivity
    have hcancel :
        (1 / √(2 * deg m i + 1)) *
          (√(2 * deg m i + 1) * q ^ deg m i) = q ^ deg m i := by
      field_simp [hroot]
      <;> ring
    change Δ (E x) (m, i) = _
    rw [hΔ, hE, ← mul_assoc, ← Complex.ofReal_mul, hcancel]

/-- The high-wave integral representation also exists for any smaller pair
of positive radii, using the same cutoff. -/
private theorem join_lower_highOp_integral
    (k T₀ R R' r r' d Cw : ℝ)
    (hr : 0 < r) (hr' : 0 < r')
    (hrR : r ≤ R) (hrR' : r' ≤ R')
    (hd : R + R' < d) (hT : 0 < T₀)
    (hcut : (1 + k ^ 2 / T₀ ^ 2) * (R + R') ^ 2 < d ^ 2)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwC : ∀ t, T₀ ≤ t → |w t| ≤ Cw * (1 + t ^ 2)) :
    ∃ H : HarmSeq →L[ℂ] HarmSeq,
      ∀ c c' : HarmSeq,
        Integrable (fun q : ℝ × ℝ =>
          ((Real.exp (-(q.1 * d)) * w q.1 : ℝ) : ℂ) *
            (conj (modeSum k r' c' q.1 q.2) *
              modeSum k r c q.1 q.2)) (ampHigh T₀) ∧
        ⟪c', H c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ q,
            ((Real.exp (-(q.1 * d)) * w q.1 : ℝ) : ℂ) *
              (conj (modeSum k r' c' q.1 q.2) *
                modeSum k r c q.1 q.2) ∂ampHigh T₀ := by
  have hsum : r + r' ≤ R + R' := add_le_add hrR hrR'
  have hsquare : (r + r') ^ 2 ≤ (R + R') ^ 2 :=
    pow_le_pow_left₀ (by linarith : 0 ≤ r + r') hsum 2
  have hcoef : 0 ≤ 1 + k ^ 2 / T₀ ^ 2 := by positivity
  have hcut' :
      (1 + k ^ 2 / T₀ ^ 2) * (r + r') ^ 2 < d ^ 2 :=
    (mul_le_mul_of_nonneg_left hsquare hcoef).trans_lt hcut
  obtain ⟨H, M, M₀, Δ, hM, hM₀, hΔ, hH, hint⟩ :=
    exists_highOp k T₀ r r' d Cw hr hr' (hsum.trans_lt hd)
      hT hcut' w hw hwC
  exact ⟨H, hint⟩

private theorem join_adjoint_finiteDimensional (T : HarmSeq →L[ℂ] HarmSeq)
    (h : FiniteDimensional ℂ (LinearMap.range (T : HarmSeq →ₗ[ℂ] HarmSeq))) :
    FiniteDimensional ℂ (LinearMap.range (ContinuousLinearMap.adjoint T : HarmSeq →ₗ[ℂ] HarmSeq)) := by
  have h1 : LinearMap.range (ContinuousLinearMap.adjoint T : HarmSeq →ₗ[ℂ] HarmSeq) ≤
      (LinearMap.range (T : HarmSeq →ₗ[ℂ] HarmSeq)).map (ContinuousLinearMap.adjoint T : HarmSeq →ₗ[ℂ] HarmSeq) := by
    rintro y ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := (LinearMap.range (T : HarmSeq →ₗ[ℂ] HarmSeq)).exists_add_mem_mem_orthogonal x
    refine ⟨a, ha, ?_⟩
    have h2 : ContinuousLinearMap.adjoint T b = 0 := by
      refine ext_inner_right ℂ fun z => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact (Submodule.mem_orthogonal' _ _).1 hb _ ⟨z, rfl⟩
    change ContinuousLinearMap.adjoint T a = ContinuousLinearMap.adjoint T x
    rw [hab, map_add, h2, add_zero]
  exact Submodule.finiteDimensional_of_le h1

private theorem join_inner_harmUnit (m : ℤ) (i : ℕ) (x : HarmSeq) : ⟪harmUnit m i, x⟫_ℂ = x (m, i) := by
  simpa [harmUnit] using (lp.inner_single_left (𝕜 := ℂ) (m, i) (1 : ℂ) x)

/-- A diagonal operator with real entries acts on the unit sequences. -/
private theorem join_diagonal_unit (q : ℝ) (T : HarmSeq →L[ℂ] HarmSeq)
    (hT : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ), T x (m, i) = ((q ^ deg m i : ℝ) : ℂ) * x (m, i)) (m : ℤ) (i : ℕ) :
    T (harmUnit m i) = ((q ^ deg m i : ℝ) : ℂ) • harmUnit m i := by
  refine lp.ext ?_
  funext ⟨m', i'⟩
  rw [hT, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  unfold harmUnit
  rw [lp.single_apply]
  by_cases h : (m', i') = (m, i)
  · have h1 : m' = m := (Prod.mk.inj h).1
    have h2 : i' = i := (Prod.mk.inj h).2
    subst h1
    subst h2
    rfl
  · simp [Pi.single_eq_of_ne h]

/-- The integral of a sum of four integrable functions. -/
private theorem join_integral_four (μ : Measure (ℝ × ℝ)) (f₀ f₁ f₂ f₃ : ℝ × ℝ → ℂ) (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ q, (f₀ q + f₁ q + f₂ q + f₃ q) ∂μ = ∫ q, f₀ q ∂μ + ∫ q, f₁ q ∂μ + ∫ q, f₂ q ∂μ + ∫ q, f₃ q ∂μ := by
  have a1 : Integrable (fun q => f₀ q + f₁ q) μ := h₀.add h₁
  have a2 : Integrable (fun q => f₀ q + f₁ q + f₂ q) μ := a1.add h₂
  rw [integral_add a2 h₃, integral_add a1 h₂, integral_add h₀ h₁]

/-- One polarization: the integral of the product of two sums of two amplitudes. -/
private theorem join_four_terms (k d T₀ : ℝ) (hT : 0 < T₀) (e : ℕ) (r₂ r₂' r₃ r₃' : ℝ) (H H₁ H₂ H₃ : HarmSeq →L[ℂ] HarmSeq)
    (hint : ∀ c c' : HarmSeq, Integrable (fun q : ℝ × ℝ => ((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
        (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2)) (ampHigh T₀) ∧
      ⟪c', H c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
        (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2) ∂ampHigh T₀)
    (hint₁ : ∀ c c' : HarmSeq, Integrable (fun q : ℝ × ℝ => ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) *
        (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₃ c q.1 q.2)) (ampHigh T₀) ∧
      ⟪c', H₁ c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) *
        (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₃ c q.1 q.2) ∂ampHigh T₀)
    (hint₂ : ∀ c c' : HarmSeq, Integrable (fun q : ℝ × ℝ => ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) *
        (conj (modeSum k r₃' c' q.1 q.2) * modeSum k r₂ c q.1 q.2)) (ampHigh T₀) ∧
      ⟪c', H₂ c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) *
        (conj (modeSum k r₃' c' q.1 q.2) * modeSum k r₂ c q.1 q.2) ∂ampHigh T₀)
    (hint₃ : ∀ c c' : HarmSeq, Integrable (fun q : ℝ × ℝ => ((Real.exp (-(q.1 * d)) * (1 / (q.1 ^ 2 + k ^ 2) ^ e) : ℝ) : ℂ) *
        (conj (modeSum k r₃' c' q.1 q.2) * modeSum k r₃ c q.1 q.2)) (ampHigh T₀) ∧
      ⟪c', H₃ c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * (1 / (q.1 ^ 2 + k ^ 2) ^ e) : ℝ) : ℂ) *
        (conj (modeSum k r₃' c' q.1 q.2) * modeSum k r₃ c q.1 q.2) ∂ampHigh T₀)
    (a a' : ℝ) (c c' f f' : HarmSeq) (P Q : ℝ → ℝ → ℂ)
    (hP : ∀ t α, 0 < t → P t α = (a : ℂ) * (((t ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * modeSum k r₂ c t α + modeSum k r₃ f t α)
    (hQ : ∀ t α, 0 < t → Q t α = (a' : ℂ) * (((t ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * modeSum k r₂' c' t α + modeSum k r₃' f' t α) :
    ∫ q, ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * (conj (Q q.1 q.2) * P q.1 q.2) ∂ampHigh T₀ =
      ((2 * Real.pi : ℝ) : ℂ) * ((a : ℂ) * a' * ⟪c', H c⟫_ℂ + (a' : ℂ) * ⟪c', H₁ f⟫_ℂ + (a : ℂ) * ⟪f', H₂ c⟫_ℂ + ⟪f', H₃ f⟫_ℂ) := by
  obtain ⟨i0, e0⟩ := hint c c'
  obtain ⟨i1, e1⟩ := hint₁ f c'
  obtain ⟨i2, e2⟩ := hint₂ c f'
  obtain ⟨i3, e3⟩ := hint₃ f f'
  have hae : ∀ᵐ q ∂(ampHigh T₀), T₀ < q.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hcongr : ∫ q, ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * (conj (Q q.1 q.2) * P q.1 q.2) ∂ampHigh T₀ =
      ∫ q, ((a : ℂ) * a' * (((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
          (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2)) +
        (a' : ℂ) * (((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) * (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₃ f q.1 q.2)) +
        (a : ℂ) * (((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) * (conj (modeSum k r₃' f' q.1 q.2) * modeSum k r₂ c q.1 q.2)) +
        ((Real.exp (-(q.1 * d)) * (1 / (q.1 ^ 2 + k ^ 2) ^ e) : ℝ) : ℂ) *
          (conj (modeSum k r₃' f' q.1 q.2) * modeSum k r₃ f q.1 q.2)) ∂ampHigh T₀ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    have hq0 : 0 < q.1 := hT.trans hq
    rw [hP _ _ hq0, hQ _ _ hq0]
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (q.1 ^ 2 + k ^ 2) ^ e := ⟨_, rfl⟩
    have hL0 : (L : ℂ) ≠ 0 := by
      have : 0 < L := by rw [hL]; positivity
      exact_mod_cast this.ne'
    rw [← hL]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
    ring
  have j0 := i0.const_mul ((a : ℂ) * a')
  have j1 := i1.const_mul (a' : ℂ)
  have j2 := i2.const_mul (a : ℂ)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
  refine hcongr.trans ((join_integral_four _ _ _ _ _ j0 j1 j2 i3).trans ?_)
  beta_reduce
  rw [integral_const_mul, integral_const_mul, integral_const_mul, e0, e1, e2, e3]
  linear_combination (-(a : ℂ) * a' * ∫ q, ((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
          (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2) ∂ampHigh T₀) * hpi -
    ((a' : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) * (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₃ f q.1 q.2) ∂ampHigh T₀) * hpi -
    ((a : ℂ) * ∫ q, ((Real.exp (-(q.1 * d)) * 1 : ℝ) : ℂ) * (conj (modeSum k r₃' f' q.1 q.2) * modeSum k r₂ c q.1 q.2) ∂ampHigh T₀) * hpi -
    (∫ q, ((Real.exp (-(q.1 * d)) * (1 / (q.1 ^ 2 + k ^ 2) ^ e) : ℝ) : ℂ) *
          (conj (modeSum k r₃' f' q.1 q.2) * modeSum k r₃ f q.1 q.2) ∂ampHigh T₀) * hpi

/-- Fixed-radii analytic identities: finite-rank integral expansion and
the diagonal change to inner radii. -/
private theorem join_lower_analytic_from_data
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (k d r r' r₂ r₂' r₃ r₃' T₀ : ℝ) (e p : ℕ)
    (hr : 0 < r) (hr' : 0 < r')
    (hrr₂ : r < r₂) (hrr₂' : r' < r₂')
    (hr₂r₃ : r₂ < r₃) (hr₂r₃' : r₂' < r₃')
    (hd : r₃ + r₃' < d) (hT₀ : 1 ≤ T₀)
    (hcut : (1 + k ^ 2 / T₀ ^ 2) * (r₃ + r₃') ^ 2 < d ^ 2)
    (he : e ≤ 1) (σ : Fin p → ℂ)
    (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (K K' : X →L[ℂ] Y)
    (hKform : ∀ x y, ⟪y, (K - K') x⟫_ℂ =
      ∑ s, σ s * ∫ q,
        ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
          (conj (ψ s y q.1 q.2) * φ s x q.1 q.2) ∂ampHigh T₀)
    (B : Fin p → HarmSeq →L[ℂ] X)
    (B' : Fin p → HarmSeq →L[ℂ] Y)
    (F F' : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq)
    (hF : ∀ s s',
      FiniteDimensional ℂ (LinearMap.range (F s s' : HarmSeq →ₗ[ℂ] HarmSeq)))
    (hF' : ∀ s s',
      FiniteDimensional ℂ (LinearMap.range (F' s s' : HarmSeq →ₗ[ℂ] HarmSeq)))
    (hφfull : ∀ s s' c t α, 0 < t →
      φ s (B s' c) t α =
        (if s = s' then
          (((t ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * modeSum k r₂ c t α
        else 0) + modeSum k r₃ (F s s' c) t α)
    (hψfull : ∀ s s' c t α, 0 < t →
      ψ s (B' s' c) t α =
        (if s = s' then
          (((t ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * modeSum k r₂' c t α
        else 0) + modeSum k r₃' (F' s s' c) t α)
    (H Mhigh M₀ Δ : HarmSeq →L[ℂ] HarmSeq)
    (hMhigh : IsMomentOp r₂ r₂' d
      (cutWeight k T₀ (fun t => (t ^ 2 + k ^ 2) ^ e)) Mhigh)
    (hM₀ : IsNegligible (snum M₀))
    (hΔ : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      Δ x (m, i) =
        ((1 / √(2 * deg m i + 1) : ℝ) : ℂ) * x (m, i))
    (hH : H = Δ ∘L (Mhigh - M₀) ∘L Δ)
    (hint : ∀ c c' : HarmSeq,
      Integrable (fun q : ℝ × ℝ =>
        ((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
          (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2))
        (ampHigh T₀) ∧
      ⟪c', H c⟫_ℂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ q,
          ((Real.exp (-(q.1 * d)) * (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
            (conj (modeSum k r₂' c' q.1 q.2) * modeSum k r₂ c q.1 q.2)
          ∂ampHigh T₀) :
    ∃ (M E E' : HarmSeq →L[ℂ] HarmSeq)
      (R : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq),
      IsMomentOp r r' d
        (cutWeight k T₀ (fun t => (t ^ 2 + k ^ 2) ^ e)) M ∧
      M = (E' ∘L H ∘L E) +
        ((E' ∘L Δ) ∘L M₀ ∘L (Δ ∘L E)) ∧
      (∀ s s',
        FiniteDimensional ℂ
          (LinearMap.range (R s s' : HarmSeq →ₗ[ℂ] HarmSeq))) ∧
      ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
        (if s = s' then (((2 * Real.pi : ℝ) : ℂ) * σ s) • H else 0) +
          R s s' + (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s') := by
  obtain ⟨E, hE⟩ := join_lower_radius_diagonal r r₂ hr hrr₂
  obtain ⟨E', hE'⟩ := join_lower_radius_diagonal r' r₂' hr' hrr₂'
  obtain ⟨hEΔ, hΔE⟩ :=
    join_lower_normalized_radius_diagonal (r / r₂) E Δ hE hΔ
  obtain ⟨hE'Δ, hΔE'⟩ :=
    join_lower_normalized_radius_diagonal (r' / r₂') E' Δ hE' hΔ
  let M : HarmSeq →L[ℂ] HarmSeq :=
    (E' ∘L Δ) ∘L Mhigh ∘L (Δ ∘L E)
  have hfactor :
      M = (E' ∘L H ∘L E) +
        ((E' ∘L Δ) ∘L M₀ ∘L (Δ ∘L E)) := by
    rw [hH]
    apply ContinuousLinearMap.ext
    intro x
    simp only [M, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      map_sub, sub_add_cancel]
  have hr₂ : 0 < r₂ := hr.trans hrr₂
  have hr₂' : 0 < r₂' := hr'.trans hrr₂'
  have hr₃ : 0 < r₃ := hr₂.trans hr₂r₃
  have hr₃' : 0 < r₃' := hr₂'.trans hr₂r₃'
  have hTpos : 0 < T₀ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hT₀
  have hwOne : ∀ t : ℝ, T₀ ≤ t →
      |(1 : ℝ)| ≤ (1 : ℝ) * (1 + t ^ 2) := by
    intro t _
    simp only [abs_one, one_mul]
    nlinarith [sq_nonneg t]
  have hwInv : Measurable (fun t : ℝ => 1 / (t ^ 2 + k ^ 2) ^ e) := by
    fun_prop
  have hwInvC : ∀ t : ℝ, T₀ ≤ t →
      |1 / (t ^ 2 + k ^ 2) ^ e| ≤ (1 : ℝ) * (1 + t ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := hT₀.trans ht
    have hbase : 1 ≤ t ^ 2 + k ^ 2 := by
      nlinarith [sq_nonneg k]
    have hpower : 1 ≤ (t ^ 2 + k ^ 2) ^ e := by
      have heCases : e = 0 ∨ e = 1 := by omega
      rcases heCases with he0 | he1
      · simp [he0]
      · simpa only [he1, pow_one] using hbase
    have hpowerPos : 0 < (t ^ 2 + k ^ 2) ^ e := by linarith
    rw [abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hpowerPos),
      one_mul]
    exact ((div_le_one hpowerPos).2 hpower).trans (by
      nlinarith [sq_nonneg t])
  obtain ⟨H₁, hint₁⟩ :=
    join_lower_highOp_integral k T₀ r₃ r₃' r₃ r₂' d 1
      hr₃ hr₂' le_rfl hr₂r₃'.le hd hTpos hcut
      (fun _ => 1) measurable_const hwOne
  obtain ⟨H₂, hint₂⟩ :=
    join_lower_highOp_integral k T₀ r₃ r₃' r₂ r₃' d 1
      hr₂ hr₃' hr₂r₃.le le_rfl hd hTpos hcut
      (fun _ => 1) measurable_const hwOne
  obtain ⟨H₃, hint₃⟩ :=
    join_lower_highOp_integral k T₀ r₃ r₃' r₃ r₃' d 1
      hr₃ hr₃' le_rfl le_rfl hd hTpos hcut
      (fun t => 1 / (t ^ 2 + k ^ 2) ^ e) hwInv hwInvC
  suffices hremaining :
      ∃ R : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq,
        IsMomentOp r r' d
          (cutWeight k T₀ (fun t => (t ^ 2 + k ^ 2) ^ e)) M ∧
        (∀ s s',
          FiniteDimensional ℂ
            (LinearMap.range (R s s' : HarmSeq →ₗ[ℂ] HarmSeq))) ∧
        ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
          (if s = s' then (((2 * Real.pi : ℝ) : ℂ) * σ s) • H else 0) +
            R s s' + (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s') by
    obtain ⟨R, hM, hR, hblock⟩ := hremaining
    exact ⟨M, E, E', R, hM, hfactor, hR, hblock⟩
  clear hfactor
  obtain ⟨R, hRdef⟩ : ∃ R : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq, R = fun s s' => ∑ u, (((2 * Real.pi : ℝ) : ℂ) * σ u) •
      (((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) • (H₁ ∘L F u s' ∘L ContinuousLinearMap.id ℂ HarmSeq) +
        ((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ HarmSeq ∘L ContinuousLinearMap.adjoint (F' u s) ∘L H₂) +
        ContinuousLinearMap.adjoint (F' u s) ∘L (H₃ ∘L F u s')) := ⟨_, rfl⟩
  refine ⟨R, ?_, fun s s' => ?_, fun s s' => ?_⟩
  · intro m m' i i'
    have h1 : M (harmUnit m i) = (((r / r₂) ^ deg m i : ℝ) : ℂ) • (E' ∘L Δ) (Mhigh (harmUnit m i)) := by
      change (E' ∘L Δ) (Mhigh ((Δ ∘L E) (harmUnit m i))) = _
      rw [join_diagonal_unit _ _ hΔE, map_smul, map_smul]
    rw [h1, inner_smul_right, join_inner_harmUnit, hE'Δ, ← join_inner_harmUnit m' i' (Mhigh (harmUnit m i)), hMhigh]
    by_cases hm : m' = m
    · subst hm
      simp only [if_true]
      rw [join_momentEntry_radius_change r r' r₂ r₂' d _ m' i' i hr₂.ne' hr₂'.ne']
      unfold deg
      push_cast
      ring
    · simp only [hm, if_false, mul_zero]
  · rw [hRdef]
    refine join_sum_finiteDimensional _ _ fun u _ => ?_
    have g1 := join_comp_finiteDimensional H₁ (F u s') (ContinuousLinearMap.id ℂ HarmSeq) (hF u s')
    have g2 := join_comp_finiteDimensional (ContinuousLinearMap.id ℂ HarmSeq) (ContinuousLinearMap.adjoint (F' u s)) H₂
      (join_adjoint_finiteDimensional _ (hF' u s))
    have g3 := join_comp_finiteDimensional (ContinuousLinearMap.id ℂ HarmSeq) (ContinuousLinearMap.adjoint (F' u s)) (H₃ ∘L F u s')
      (join_adjoint_finiteDimensional _ (hF' u s))
    refine Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range ((H₁ ∘L F u s' ∘L ContinuousLinearMap.id ℂ HarmSeq :
        HarmSeq →L[ℂ] HarmSeq) : HarmSeq →ₗ[ℂ] HarmSeq) ⊔ LinearMap.range ((ContinuousLinearMap.id ℂ HarmSeq ∘L
        ContinuousLinearMap.adjoint (F' u s) ∘L H₂ : HarmSeq →L[ℂ] HarmSeq) : HarmSeq →ₗ[ℂ] HarmSeq)) ⊔
        LinearMap.range ((ContinuousLinearMap.id ℂ HarmSeq ∘L ContinuousLinearMap.adjoint (F' u s) ∘L (H₃ ∘L F u s') :
          HarmSeq →L[ℂ] HarmSeq) : HarmSeq →ₗ[ℂ] HarmSeq)) ?_
    rintro y ⟨x, rfl⟩
    refine Submodule.smul_mem _ _ (Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨x, rfl⟩)
      (Submodule.smul_mem _ _ ⟨x, rfl⟩)) ⟨x, rfl⟩)
  · have hkey : ∀ c c' : HarmSeq, ⟪c', (ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s') c⟫_ℂ -
        ⟪c', (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s') c⟫_ℂ =
        ⟪c', (if s = s' then (((2 * Real.pi : ℝ) : ℂ) * σ s) • H else 0) c⟫_ℂ + ⟪c', R s s' c⟫_ℂ := by
      intro c c'
      have h1 : ⟪c', (ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s') c⟫_ℂ -
          ⟪c', (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s') c⟫_ℂ = ⟪B' s c', (K - K') (B s' c)⟫_ℂ := by
        change ⟪c', ContinuousLinearMap.adjoint (B' s) (K (B s' c))⟫_ℂ - ⟪c', ContinuousLinearMap.adjoint (B' s) (K' (B s' c))⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.sub_apply, inner_sub_right]
      have h2 : ∀ u, ∫ q, ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) *
          (conj (ψ u (B' s c') q.1 q.2) * φ u (B s' c) q.1 q.2) ∂ampHigh T₀ = ((2 * Real.pi : ℝ) : ℂ) *
          (((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) * ((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪c', H c⟫_ℂ +
            ((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪c', H₁ (F u s' c)⟫_ℂ +
            ((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪F' u s c', H₂ c⟫_ℂ + ⟪F' u s c', H₃ (F u s' c)⟫_ℂ) := by
        intro u
        refine join_four_terms k d T₀ hTpos e r₂ r₂' r₃ r₃' H H₁ H₂ H₃ hint hint₁ hint₂ hint₃ _ _ c c' (F u s' c) (F' u s c')
          (φ u (B s' c)) (ψ u (B' s c')) (fun t α ht => ?_) (fun t α ht => ?_)
        · rw [hφfull u s' c t α ht]
          split_ifs <;> simp
        · rw [hψfull u s c' t α ht]
          split_ifs <;> simp
      have h3 : ⟪c', (if s = s' then (((2 * Real.pi : ℝ) : ℂ) * σ s) • H else 0) c⟫_ℂ = ∑ u, σ u * (((2 * Real.pi : ℝ) : ℂ) *
          (((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) * ((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪c', H c⟫_ℂ)) := by
        rw [Finset.sum_eq_single s (fun u _ hu => by simp [hu]) (by simp)]
        by_cases h : s = s'
        · subst h
          simp only [if_true, ContinuousLinearMap.smul_apply, inner_smul_right]
          push_cast
          ring
        · simp [h]
      have h4 : ⟪c', R s s' c⟫_ℂ = ∑ u, σ u * (((2 * Real.pi : ℝ) : ℂ) *
          (((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪c', H₁ (F u s' c)⟫_ℂ +
            ((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) * ⟪F' u s c', H₂ c⟫_ℂ + ⟪F' u s c', H₃ (F u s' c)⟫_ℂ)) := by
        rw [hRdef]
        change ⟪c', (∑ u, (_ : HarmSeq →L[ℂ] HarmSeq)) c⟫_ℂ = _
        rw [ContinuousLinearMap.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        change ⟪c', (((2 * Real.pi : ℝ) : ℂ) * σ u) • (((if u = s then (1 : ℝ) else 0 : ℝ) : ℂ) • H₁ (F u s' c) +
          ((if u = s' then (1 : ℝ) else 0 : ℝ) : ℂ) • ContinuousLinearMap.adjoint (F' u s) (H₂ c) +
          ContinuousLinearMap.adjoint (F' u s) (H₃ (F u s' c)))⟫_ℂ = _
        rw [inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
        ring
      rw [h1, hKform, h3, h4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [h2]
      ring
    refine ContinuousLinearMap.ext fun c => ext_inner_left ℂ fun c' => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, ← hkey]
    ring

/-- The main weight, aperture block identity, and bounded change of radii. -/
private theorem join_lower_analytic_model
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (k a b d : ℝ) (e p : ℕ) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ)
    (he : e ≤ 1) (K : X →L[ℂ] Y)
    (hK : HasWaveForm k d e p σ φ ψ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r r' T₀ : ℝ)
      (H M M₀ E E' Δ : HarmSeq →L[ℂ] HarmSeq)
      (B : Fin p → HarmSeq →L[ℂ] X)
      (B' : Fin p → HarmSeq →L[ℂ] Y)
      (R : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq)
      (K' : X →L[ℂ] Y),
      0 < r ∧ 0 < r' ∧ r + r' < d ∧ 1 ≤ T₀ ∧
      IsMomentOp r r' d
        (cutWeight k T₀ (fun t => (t ^ 2 + k ^ 2) ^ e)) M ∧
      inversiveDist r r' d ≤ inversiveDist a b d + ε ∧
      IsNegligible (snum M₀) ∧ IsNegligible (snum K') ∧
      M = (E' ∘L H ∘L E) +
        ((E' ∘L Δ) ∘L M₀ ∘L (Δ ∘L E)) ∧
      (∀ s s',
        FiniteDimensional ℂ
          (LinearMap.range (R s s' : HarmSeq →ₗ[ℂ] HarmSeq))) ∧
      ∀ s s', ContinuousLinearMap.adjoint (B' s) ∘L K ∘L B s' =
        (if s = s' then (((2 * Real.pi : ℝ) : ℂ) * σ s) • H else 0) +
          R s s' + (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s') := by
  obtain ⟨r, r', r₂, r₂', r₃, r₃', T₀,
      hr, hr', hrr₂, hr₂a, hrr₂', hr₂'b,
      har₃, hbr₃', houter, hT₀, hcut, hdist⟩ :=
    join_lower_choose_radii k a b d ha hb hd ε hε
  have hr₂ : 0 < r₂ := hr.trans hrr₂
  have hr₂' : 0 < r₂' := hr'.trans hrr₂'
  have hTpos : 0 < T₀ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hT₀
  obtain ⟨B, F, hF, hφfull⟩ :=
    hφ.full r₂ r₃ hr₂ hr₂a har₃
  obtain ⟨B', F', hF', hψfull⟩ :=
    hψ.full r₂' r₃' hr₂' hr₂'b hbr₃'
  obtain ⟨K', hKsmall, hKform⟩ := hK T₀ hTpos
  have hcut₂ :
      (1 + k ^ 2 / T₀ ^ 2) * (r₂ + r₂') ^ 2 < d ^ 2 := by
    have hsum : r₂ + r₂' ≤ r₃ + r₃' := by linarith
    have hsquare : (r₂ + r₂') ^ 2 ≤ (r₃ + r₃') ^ 2 :=
      pow_le_pow_left₀ (by linarith : 0 ≤ r₂ + r₂') hsum 2
    have hcoef : 0 ≤ 1 + k ^ 2 / T₀ ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hsquare hcoef).trans_lt hcut
  have hw : Measurable (fun t : ℝ => (t ^ 2 + k ^ 2) ^ e) := by
    fun_prop
  have hwC : ∀ t : ℝ, T₀ ≤ t →
      |(t ^ 2 + k ^ 2) ^ e| ≤ (1 + k ^ 2) * (1 + t ^ 2) := by
    intro t _
    exact join_lower_weight_bound k t e he
  obtain ⟨H, Mhigh, M₀, Δ, hMhigh, hM₀, hΔ, hH, hint⟩ :=
    exists_highOp k T₀ r₂ r₂' d (1 + k ^ 2)
      hr₂ hr₂' (by linarith) hTpos hcut₂
      (fun t => (t ^ 2 + k ^ 2) ^ e) hw hwC
  obtain ⟨M, E, E', R, hM, hfactor, hR, hblock⟩ :=
    join_lower_analytic_from_data k d r r' r₂ r₂' r₃ r₃' T₀ e p
      hr hr' hrr₂ hrr₂' (by linarith) (by linarith)
      houter hT₀ hcut he σ φ ψ K K' hKform
      B B' F F' hF hF' hφfull hψfull
      H Mhigh M₀ Δ hMhigh hM₀ hΔ hH hint
  exact ⟨r, r', T₀, H, M, M₀, E, E', Δ, B, B', R, K',
    hr, hr', by linarith, hT₀, hM, hdist, hM₀, hKsmall,
    hfactor, hR, hblock⟩

/-- The moment model together with the quadratic growth data required by
`master_lower`. The chosen growth constant is `1 + k²`. -/
private theorem join_lower_moment_model_with_growth
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (k a b d : ℝ) (e p : ℕ) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d)
    (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ)
    (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ)
    (he : e ≤ 1) (K : X →L[ℂ] Y)
    (hK : HasWaveForm k d e p σ φ ψ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r r' T₀ : ℝ) (w : ℝ → ℝ)
      (M : HarmSeq →L[ℂ] HarmSeq) (v : ℕ → ℝ) (C Cw : ℝ),
      0 < r ∧ 0 < r' ∧ r + r' < d ∧ 0 < T₀ ∧
      Measurable w ∧ (∀ t, T₀ ≤ t → 1 ≤ w t) ∧
      (∀ t, T₀ ≤ t → w t ≤ Cw * (1 + t ^ 2)) ∧
      IsMomentOp r r' d (cutWeight k T₀ w) M ∧
      inversiveDist r r' d ≤ inversiveDist a b d + ε ∧
      IsNegligible v ∧ 0 < C ∧
      ∀ m n, snum M ((m + n) / p) ≤ C * snum K n + v m := by
  obtain ⟨r, r', T₀, H, M, M₀, E, E', Δ, B, B', R, K',
      hr, hr', hrd, hT₀, hM, hdist, hM₀, hKsmall,
      hfactor, hR, hblock⟩ :=
    join_lower_analytic_model k a b d e p hp ha hb hd
      σ hσ φ ψ hφ hψ he K hK ε hε
  have hscale : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    have hreal : (2 * Real.pi : ℝ) ≠ 0 :=
      (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    exact_mod_cast hreal
  have hN : ∀ s s',
      IsNegligible
        (snum (ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s')) := by
    intro s s'
    exact join_isNegligible_snum_comp
      (ContinuousLinearMap.adjoint (B' s)) K' (B s') hKsmall
  obtain ⟨C₁, v₁, hC₁, hv₁, hcopies⟩ :=
    snum_copies_le p hp K B B' H
      (fun s => ((2 * Real.pi : ℝ) : ℂ) * σ s)
      (fun s => mul_ne_zero hscale (hσ s))
      R (fun s s' => ContinuousLinearMap.adjoint (B' s) ∘L K' ∘L B s')
      hR hN hblock
  obtain ⟨C, v, hC, hv, hcompare⟩ :=
    join_lower_transfer p hp K H M M₀ E E'
      (Δ ∘L E) (E' ∘L Δ) hfactor hM₀ C₁ v₁ hC₁ hv₁ hcopies
  refine ⟨r, r', T₀, (fun t => (t ^ 2 + k ^ 2) ^ e),
    M, v, C, 1 + k ^ 2, hr, hr', hrd,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hT₀,
    ?_, ?_, ?_, hM, hdist, hv, hC, hcompare⟩
  · fun_prop
  · intro t ht
    have ht1 : 1 ≤ t := hT₀.trans ht
    have hbase : 1 ≤ t ^ 2 + k ^ 2 := by
      nlinarith [sq_nonneg (t - 1), sq_nonneg k]
    have heCases : e = 0 ∨ e = 1 := by omega
    rcases heCases with he0 | he1
    · simp [he0]
    · simpa only [he1, pow_one] using hbase
  · intro t _
    exact (le_abs_self ((t ^ 2 + k ^ 2) ^ e)).trans
      (join_lower_weight_bound k t e he)

theorem lower_join {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (k a b d : ℝ) (e p : ℕ) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0) (φ : Fin p → X → ℝ → ℝ → ℂ)
    (ψ : Fin p → Y → ℝ → ℝ → ℂ) (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ) (he : e ≤ 1) (K : X →L[ℂ] Y)
    (hK : HasWaveForm k d e p σ φ ψ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u v : ℕ → ℝ) (A C : ℝ), Antitone u ∧ (∀ n, 0 ≤ u n) ∧ IsNegligible v ∧ 0 < A ∧ 0 < C ∧
      (∀ m n, u (m + n) ≤ C * snum K n + v m) ∧
      ∀ n, A ^ n * ∏ j ∈ Finset.range n, Real.exp (-((inversiveDist a b d + ε) * (Nat.sqrt (j / p) : ℝ))) ≤
        ∏ j ∈ Finset.range n, u j := by
  obtain ⟨r, r', T₀, w, M, v, C, Cw, hr, hr', hrd, hT,
      hw, hw1, hwC, hM, hdist, hv, hC, hcomp⟩ :=
    join_lower_moment_model_with_growth k a b d e p hp ha hb hd
      σ hσ φ ψ hφ hψ he K hK ε hε
  have hmaster :=
    master_lower k T₀ r r' d 1 hr hr' hrd hT
      (by norm_num) (by norm_num) w hw hw1 M hM
  have hmaster' :
      ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
        A ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-(inversiveDist r r' d * (Nat.sqrt j : ℝ))) ≤
            ∏ j ∈ Finset.range n, snum M j := by
    first
    | exact hmaster Cw hwC
    | exact hmaster
  obtain ⟨A, hA, hprod⟩ := hmaster'
  let u : ℕ → ℝ := fun j => snum M (j / p)
  refine ⟨u, v, A, C, ?_, ?_, hv, hA, hC, ?_, ?_⟩
  · intro i j hij
    exact snum_antitone M (Nat.div_le_div_right hij)
  · intro n
    exact snum_nonneg M (n / p)
  · intro m n
    exact hcomp m n
  · intro n
    have hExp :
        (∏ j ∈ Finset.range n,
          Real.exp (-((inversiveDist a b d + ε) *
            (Nat.sqrt (j / p) : ℝ)))) ≤
        ∏ j ∈ Finset.range n,
          Real.exp (-(inversiveDist r r' d *
            (Nat.sqrt (j / p) : ℝ))) := by
      induction n with
      | zero =>
          simp
      | succ n ih =>
          simp only [Finset.prod_range_succ]
          refine mul_le_mul ih ?_ (Real.exp_nonneg _) ?_
          · apply Real.exp_le_exp.mpr
            exact neg_le_neg
              (mul_le_mul_of_nonneg_right hdist (by positivity))
          · exact Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
    calc
      A ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-((inversiveDist a b d + ε) *
            (Nat.sqrt (j / p) : ℝ))) ≤
          A ^ n * ∏ j ∈ Finset.range n,
            Real.exp (-(inversiveDist r r' d *
              (Nat.sqrt (j / p) : ℝ))) :=
        mul_le_mul_of_nonneg_left hExp (pow_nonneg hA.le n)
      _ ≤ ∏ j ∈ Finset.range n, snum M (j / p) :=
        join_prod_lower_copies p hp (snum M) (snum_nonneg M)
          (inversiveDist r r' d) A hA.le hprod n
      _ = ∏ j ∈ Finset.range n, u j := rfl

end MaxwellCapacity
