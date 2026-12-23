/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumDefs

/-! Rules for the singular numbers `snum`. -/

@[expose] public section

open scoped InnerProductSpace

namespace MaxwellCapacity

universe uK uE uF uG

/-- A finite bound on rank survives postcomposition, including across universes. -/
private theorem snum_rank_comp_le_nat
    {K : Type uK} {X : Type uE} {Y : Type uF} {Z : Type uG}
    [DivisionRing K]
    [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (g : X →ₗ[K] Y) (f : Y →ₗ[K] Z) {n : ℕ}
    (hg : LinearMap.rank g ≤ (n : Cardinal)) :
    LinearMap.rank (f.comp g) ≤ (n : Cardinal) := by
  have h :
      Cardinal.lift.{uF} (LinearMap.rank (f.comp g)) ≤
        Cardinal.lift.{uF} (n : Cardinal.{uG}) := by
    calc
      Cardinal.lift.{uF} (LinearMap.rank (f.comp g)) ≤
          Cardinal.lift.{uG} (LinearMap.rank g) :=
        LinearMap.lift_rank_comp_le_right g f
      _ ≤ Cardinal.lift.{uG} (n : Cardinal.{uF}) :=
        Cardinal.lift_le.mpr hg
      _ = Cardinal.lift.{uF} (n : Cardinal.{uG}) := by simp
  exact Cardinal.lift_le.mp h

section
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem snum_set_nonempty (T : E →L[𝕜] F) (n : ℕ) :
    {c : ℝ | ∃ R : E →L[𝕜] F,
      LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal) ∧
        c = ‖T - R‖}.Nonempty := by
  refine ⟨‖T - (0 : E →L[𝕜] F)‖, (0 : E →L[𝕜] F), ?_, rfl⟩
  simp

private theorem snum_set_bddBelow (T : E →L[𝕜] F) (n : ℕ) :
    BddBelow {c : ℝ | ∃ R : E →L[𝕜] F,
      LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal) ∧
        c = ‖T - R‖} := by
  refine ⟨0, ?_⟩
  rintro c ⟨R, hR, rfl⟩
  exact norm_nonneg _

private theorem snum_rank_zero_map (R : E →L[𝕜] F)
    (hR : LinearMap.rank (R : E →ₗ[𝕜] F) = 0) : R = 0 := by
  have hrange :
      ∀ y : LinearMap.range (R : E →ₗ[𝕜] F), y = 0 :=
    rank_zero_iff_forall_zero.mp hR
  ext x
  have hx := hrange ⟨R x, ⟨x, rfl⟩⟩
  exact congrArg (fun y : LinearMap.range (R : E →ₗ[𝕜] F) => (y : F)) hx

theorem snum_nonneg (T : E →L[𝕜] F) (n : ℕ) : 0 ≤ snum T n := by
  unfold snum
  apply Real.sInf_nonneg
  rintro c ⟨R, hR, rfl⟩
  exact norm_nonneg _

theorem snum_le_of_rank (T R : E →L[𝕜] F) (n : ℕ)
    (hR : LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal)) : snum T n ≤ ‖T - R‖ := by
  unfold snum
  exact csInf_le (snum_set_bddBelow T n) ⟨R, hR, rfl⟩

theorem exists_rank_lt (T : E →L[𝕜] F) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : E →L[𝕜] F, LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal) ∧ ‖T - R‖ < snum T n + ε := by
  have hlt : snum T n < snum T n + ε := by
    linarith
  obtain ⟨c, hc, hc_lt⟩ :=
    exists_lt_of_csInf_lt (snum_set_nonempty T n) hlt
  rcases hc with ⟨R, hR, rfl⟩
  exact ⟨R, hR, hc_lt⟩

theorem snum_zero_eq_norm (T : E →L[𝕜] F) : snum T 0 = ‖T‖ := by
  apply le_antisymm
  · simpa using snum_le_of_rank T (0 : E →L[𝕜] F) 0 (by simp)
  · unfold snum
    refine le_csInf (snum_set_nonempty T 0) ?_
    rintro c ⟨R, hR, rfl⟩
    have hRank : LinearMap.rank (R : E →ₗ[𝕜] F) = 0 :=
      le_antisymm (by simpa using hR) (by simp)
    have hRzero : R = 0 := snum_rank_zero_map R hRank
    simp [hRzero]

theorem snum_antitone (T : E →L[𝕜] F) : Antitone (snum T) := by
  intro m n hmn
  unfold snum
  refine le_csInf (snum_set_nonempty T m) ?_
  rintro c ⟨R, hR, rfl⟩
  have hmn' : (m : Cardinal) ≤ (n : Cardinal) := by
    exact_mod_cast hmn
  exact snum_le_of_rank T R n (hR.trans hmn')

theorem snum_le_norm (T : E →L[𝕜] F) (n : ℕ) : snum T n ≤ ‖T‖ := by
  simpa using snum_le_of_rank T (0 : E →L[𝕜] F) n (by simp)

theorem snum_add_le (S T : E →L[𝕜] F) (m n : ℕ) : snum (S + T) (m + n) ≤ snum S m + snum T n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, hR, hR_lt⟩ := exists_rank_lt S m (half_pos hε)
  obtain ⟨Q, hQ, hQ_lt⟩ := exists_rank_lt T n (half_pos hε)
  have hRQ :
      LinearMap.rank ((R + Q : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤
        ((m + n : ℕ) : Cardinal) := by
    calc
      _ ≤ LinearMap.rank (R : E →ₗ[𝕜] F) +
          LinearMap.rank (Q : E →ₗ[𝕜] F) :=
        LinearMap.rank_add_le _ _
      _ ≤ (m : Cardinal) + (n : Cardinal) := add_le_add hR hQ
      _ = ((m + n : ℕ) : Cardinal) := by simp
  calc
    snum (S + T) (m + n) ≤ ‖(S + T) - (R + Q)‖ :=
      snum_le_of_rank (S + T) (R + Q) (m + n) hRQ
    _ = ‖(S - R) + (T - Q)‖ := by
      congr 1
      abel
    _ ≤ ‖S - R‖ + ‖T - Q‖ := norm_add_le _ _
    _ ≤ snum S m + snum T n + ε := by
      linarith

theorem snum_add_rank_le (T R : E →L[𝕜] F) (n r : ℕ)
    (hR : LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (r : Cardinal)) : snum (T + R) (n + r) ≤ snum T n := by
  have hRzero : snum R r ≤ 0 := by
    simpa using snum_le_of_rank R R r hR
  calc
    snum (T + R) (n + r) ≤ snum T n + snum R r :=
      snum_add_le T R n r
    _ ≤ snum T n := by linarith

theorem snum_comp_le_mul (S : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    snum (S ∘L T) (m + n) ≤ snum S m * snum T n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hden : 0 < snum S m + snum T n + 1 := by
    linarith [snum_nonneg S m, snum_nonneg T n]
  let δ : ℝ := min 1 (ε / (snum S m + snum T n + 1))
  have hδ : 0 < δ := by
    exact lt_min zero_lt_one (div_pos hε hden)
  have hδ_one : δ ≤ 1 := min_le_left _ _
  have hδden : δ * (snum S m + snum T n + 1) ≤ ε := by
    exact (le_div_iff₀ hden).mp (min_le_right 1 _)
  have hδsq : δ * δ ≤ δ := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ_one)]
  obtain ⟨R, hR, hR_lt⟩ := exists_rank_lt S m hδ
  obtain ⟨Q, hQ, hQ_lt⟩ := exists_rank_lt T n hδ
  have hRQ :
      LinearMap.rank
          ((R ∘L (T - Q) + S ∘L Q : E →L[𝕜] G) : E →ₗ[𝕜] G) ≤
        ((m + n : ℕ) : Cardinal) := by
    calc
      _ ≤ LinearMap.rank
            ((R ∘L (T - Q) : E →L[𝕜] G) : E →ₗ[𝕜] G) +
          LinearMap.rank
            ((S ∘L Q : E →L[𝕜] G) : E →ₗ[𝕜] G) :=
        LinearMap.rank_add_le _ _
      _ ≤ (m : Cardinal) + (n : Cardinal) :=
        add_le_add
          ((LinearMap.rank_comp_le_left
            ((T - Q : E →L[𝕜] F) : E →ₗ[𝕜] F)
            (R : F →ₗ[𝕜] G)).trans hR)
          (snum_rank_comp_le_nat
            (Q : E →ₗ[𝕜] F)
            (S : F →ₗ[𝕜] G) (n := n) hQ)
      _ = ((m + n : ℕ) : Cardinal) := by simp
  have hid :
      (S ∘L T) - (R ∘L (T - Q) + S ∘L Q) =
        (S - R) ∘L (T - Q) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  calc
    snum (S ∘L T) (m + n) ≤
        ‖(S ∘L T) - (R ∘L (T - Q) + S ∘L Q)‖ :=
      snum_le_of_rank (S ∘L T) (R ∘L (T - Q) + S ∘L Q) (m + n) hRQ
    _ = ‖(S - R) ∘L (T - Q)‖ := by rw [hid]
    _ ≤ ‖S - R‖ * ‖T - Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (snum S m + δ) * (snum T n + δ) :=
      mul_le_mul hR_lt.le hQ_lt.le (norm_nonneg _) (by
        linarith [snum_nonneg S m])
    _ ≤ snum S m * snum T n + ε := by
      nlinarith only [hδden, hδsq]

theorem snum_comp_comp_le (B : F →L[𝕜] G) (T : E →L[𝕜] F) (A : H →L[𝕜] E) (n : ℕ) :
    snum (B ∘L T ∘L A) n ≤ ‖B‖ * snum T n * ‖A‖ := by
  have hassoc : B ∘L T ∘L A = B ∘L (T ∘L A) := by
    ext x
    rfl
  have hleft :
      snum (B ∘L (T ∘L A)) n ≤ ‖B‖ * snum (T ∘L A) n := by
    simpa only [Nat.zero_add, snum_zero_eq_norm] using
      (snum_comp_le_mul B (T ∘L A) 0 n)
  have hright : snum (T ∘L A) n ≤ snum T n * ‖A‖ := by
    simpa only [Nat.add_zero, snum_zero_eq_norm] using
      (snum_comp_le_mul T A n 0)
  calc
    snum (B ∘L T ∘L A) n = snum (B ∘L (T ∘L A)) n :=
      congrArg (fun C : H →L[𝕜] G => snum C n) hassoc
    _ ≤ ‖B‖ * snum (T ∘L A) n := hleft
    _ ≤ ‖B‖ * (snum T n * ‖A‖) :=
      mul_le_mul_of_nonneg_left hright (norm_nonneg B)
    _ = ‖B‖ * snum T n * ‖A‖ := (mul_assoc _ _ _).symm

private theorem snum_smul_le (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    snum (c • T) n ≤ ‖c‖ * snum T n := by
  have hcomp :
      (c • ContinuousLinearMap.id 𝕜 F) ∘L T = c • T := by
    ext x
    rfl
  have hnorm : ‖c • ContinuousLinearMap.id 𝕜 F‖ ≤ ‖c‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) ?_
    intro x
    change ‖c • x‖ ≤ ‖c‖ * ‖x‖
    exact le_of_eq (norm_smul c x)
  calc
    snum (c • T) n ≤
        ‖c • ContinuousLinearMap.id 𝕜 F‖ * snum T n := by
      simpa only [hcomp, Nat.zero_add, snum_zero_eq_norm] using
        (snum_comp_le_mul (c • ContinuousLinearMap.id 𝕜 F) T 0 n)
    _ ≤ ‖c‖ * snum T n :=
      mul_le_mul_of_nonneg_right hnorm (snum_nonneg T n)

theorem snum_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) : snum (c • T) n = ‖c‖ * snum T n := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, norm_zero, zero_mul]
    exact le_antisymm
      (by simpa using snum_le_norm (0 : E →L[𝕜] F) n)
      (snum_nonneg (0 : E →L[𝕜] F) n)
  · apply le_antisymm (snum_smul_le c T n)
    have h := snum_smul_le c⁻¹ (c • T) n
    have hcancel : c⁻¹ • (c • T) = T := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hcancel] at h
    calc
      ‖c‖ * snum T n ≤ ‖c‖ * (‖c⁻¹‖ * snum (c • T) n) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg c)
      _ = snum (c • T) n := by
        rw [← mul_assoc, ← norm_mul, mul_inv_cancel₀ hc, norm_one, one_mul]

/-- A lower bound on a subspace of dimension `n + 1`. -/
theorem le_snum_of_subspace (T : E →L[𝕜] F) (n : ℕ) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    (hV : n < Module.finrank 𝕜 V) {c : ℝ} (hc : ∀ x ∈ V, c * ‖x‖ ≤ ‖T x‖) : c ≤ snum T n := by
  unfold snum
  refine le_csInf (snum_set_nonempty T n) ?_
  rintro d ⟨R, hR, rfl⟩
  let L : V →ₗ[𝕜] F := (R : E →ₗ[𝕜] F).comp V.subtype
  have hL : LinearMap.rank L ≤ (n : Cardinal) := by
    exact (LinearMap.rank_comp_le_left V.subtype
      (R : E →ₗ[𝕜] F)).trans hR
  have hrank : Module.finrank 𝕜 (LinearMap.range L) ≤ n := by
    change Module.rank 𝕜 (LinearMap.range L) ≤ (n : Cardinal) at hL
    rw [← Module.finrank_eq_rank] at hL
    exact_mod_cast hL
  have hdim := L.finrank_range_add_finrank_ker
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hk
    have hz : Module.finrank 𝕜 (LinearMap.ker L) = 0 := by
      simp [hk]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxR : R (x : E) = 0 := by
    change L x = 0 at hx
    exact hx
  have hxE : (x : E) ≠ 0 := by
    intro hxzero
    apply hx0
    exact Subtype.ext hxzero
  have hxnorm : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hxE
  have hbound : ‖T (x : E)‖ ≤ ‖T - R‖ * ‖(x : E)‖ := by
    calc
      ‖T (x : E)‖ = ‖(T - R) (x : E)‖ := by
        simp only [ContinuousLinearMap.sub_apply, hxR, sub_zero]
      _ ≤ ‖T - R‖ * ‖(x : E)‖ := (T - R).le_opNorm (x : E)
  have hmul : c * ‖(x : E)‖ ≤ ‖T - R‖ * ‖(x : E)‖ :=
    (hc (x : E) x.property).trans hbound
  nlinarith

private theorem snum_isometry_norm_le_one (U : E →ₗᵢ[𝕜] F) :
    ‖U.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  change ‖U x‖ ≤ 1 * ‖x‖
  rw [U.norm_map, one_mul]

private theorem snum_adjoint_isometry_id [CompleteSpace E] [CompleteSpace F]
    (U : E →ₗᵢ[𝕜] F) :
    ContinuousLinearMap.adjoint U.toContinuousLinearMap ∘L
        U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E := by
  ext x
  apply ext_inner_left 𝕜
  intro y
  change ⟪y, ContinuousLinearMap.adjoint U.toContinuousLinearMap (U x)⟫_𝕜 =
    ⟪y, x⟫_𝕜
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map y x

/-- An isometry behind `T` changes nothing. -/
theorem snum_isometry_comp [CompleteSpace F] [CompleteSpace G] (U : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    snum (U.toContinuousLinearMap ∘L T) n = snum T n := by
  have hnorm : ‖U.toContinuousLinearMap‖ ≤ 1 :=
    snum_isometry_norm_le_one U
  have hnormAdj : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hnorm
  have hid := snum_adjoint_isometry_id U
  have hfactor :
      ContinuousLinearMap.adjoint U.toContinuousLinearMap ∘L
          (U.toContinuousLinearMap ∘L T) = T := by
    ext x
    exact congrArg (fun C : F →L[𝕜] F => C (T x)) hid
  apply le_antisymm
  · calc
      snum (U.toContinuousLinearMap ∘L T) n ≤
          ‖U.toContinuousLinearMap‖ * snum T n := by
        simpa only [Nat.zero_add, snum_zero_eq_norm] using
          (snum_comp_le_mul U.toContinuousLinearMap T 0 n)
      _ ≤ 1 * snum T n :=
        mul_le_mul_of_nonneg_right hnorm (snum_nonneg T n)
      _ = snum T n := one_mul _
  · calc
      snum T n =
          snum (ContinuousLinearMap.adjoint U.toContinuousLinearMap ∘L
            (U.toContinuousLinearMap ∘L T)) n := by rw [hfactor]
      _ ≤ ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ *
          snum (U.toContinuousLinearMap ∘L T) n := by
        simpa only [Nat.zero_add, snum_zero_eq_norm] using
          (snum_comp_le_mul
            (ContinuousLinearMap.adjoint U.toContinuousLinearMap)
            (U.toContinuousLinearMap ∘L T) 0 n)
      _ ≤ 1 * snum (U.toContinuousLinearMap ∘L T) n :=
        mul_le_mul_of_nonneg_right hnormAdj
          (snum_nonneg (U.toContinuousLinearMap ∘L T) n)
      _ = snum (U.toContinuousLinearMap ∘L T) n := one_mul _

/-- A coisometry before `T` changes nothing. -/
theorem snum_comp_adjoint_isometry [CompleteSpace E] [CompleteSpace G] (U : E →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    snum (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n = snum T n := by
  have hnorm : ‖U.toContinuousLinearMap‖ ≤ 1 :=
    snum_isometry_norm_le_one U
  have hnormAdj : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hnorm
  have hid := snum_adjoint_isometry_id U
  have hfactor :
      (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) ∘L
          U.toContinuousLinearMap = T := by
    ext x
    have hx := congrArg (fun C : E →L[𝕜] E => C x) hid
    exact congrArg T hx
  apply le_antisymm
  · calc
      snum (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n ≤
          snum T n * ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ := by
        simpa only [Nat.add_zero, snum_zero_eq_norm] using
          (snum_comp_le_mul T
            (ContinuousLinearMap.adjoint U.toContinuousLinearMap) n 0)
      _ ≤ snum T n * 1 :=
        mul_le_mul_of_nonneg_left hnormAdj (snum_nonneg T n)
      _ = snum T n := mul_one _
  · calc
      snum T n =
          snum ((T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) ∘L
            U.toContinuousLinearMap) n := by rw [hfactor]
      _ ≤ snum (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n *
          ‖U.toContinuousLinearMap‖ := by
        simpa only [Nat.add_zero, snum_zero_eq_norm] using
          (snum_comp_le_mul
            (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap)
            U.toContinuousLinearMap n 0)
      _ ≤ snum (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n * 1 :=
        mul_le_mul_of_nonneg_left hnorm
          (snum_nonneg (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n)
      _ = snum (T ∘L ContinuousLinearMap.adjoint U.toContinuousLinearMap) n :=
        mul_one _

/-- The numbers of a diagonal operator in an orthonormal family: upper bound. -/
theorem snum_le_of_forall_orthogonal [CompleteSpace E] (T : E →L[𝕜] F) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    {c : ℝ} (h0 : 0 ≤ c) (hc : ∀ x ∈ Vᗮ, ‖T x‖ ≤ c * ‖x‖) : snum T (Module.finrank 𝕜 V) ≤ c := by
  have hP :
      LinearMap.rank (V.starProjection : E →ₗ[𝕜] E) ≤
        (Module.finrank 𝕜 V : Cardinal) := by
    change Module.rank 𝕜
      (LinearMap.range (V.starProjection : E →ₗ[𝕜] E)) ≤ _
    rw [Submodule.range_starProjection, ← Module.finrank_eq_rank]
  have hR :
      LinearMap.rank ((T ∘L V.starProjection : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤
        (Module.finrank 𝕜 V : Cardinal) :=
    snum_rank_comp_le_nat
      (V.starProjection : E →ₗ[𝕜] E)
      (T : E →ₗ[𝕜] F) (n := Module.finrank 𝕜 V) hP
  refine (snum_le_of_rank T (T ∘L V.starProjection)
    (Module.finrank 𝕜 V) hR).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ h0 ?_
  intro x
  have hx : x - V.starProjection x ∈ Vᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := V) x
  have hnorm : ‖x - V.starProjection x‖ ≤ ‖x‖ := by
    calc
      ‖x - V.starProjection x‖ = ‖Vᗮ.starProjection x‖ := by
        rw [Submodule.starProjection_orthogonal_val]
      _ ≤ ‖x‖ := Vᗮ.norm_starProjection_apply_le x
  calc
    ‖(T - T ∘L V.starProjection) x‖ =
        ‖T (x - V.starProjection x)‖ := by
      simp only [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, map_sub]
    _ ≤ c * ‖x - V.starProjection x‖ := hc _ hx
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hnorm h0

end

end MaxwellCapacity
