/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! A finite set of centers for bounded combinations of finitely many vectors, and representation of bounded functionals. -/

@[expose] public section

open scoped InnerProductSpace

namespace MaxwellCapacity

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {α : Type*} [Fintype α]

/-- In the mean the squared distance to `v - u` is at most `C + ‖u‖²`, so one atom does as well. -/
private theorem exists_good_atom (b : α → V) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (v : V)
    (hv : ∑ a, p a • b a = v) (C : ℝ) (hC : ∑ a, p a * ‖b a‖ ^ 2 ≤ C) (u : V) : ∃ a, ‖b a - v + u‖ ^ 2 ≤ ‖u‖ ^ 2 + C := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∑ a, p a * ‖b a - v + u‖ ^ 2 ≤ ‖u‖ ^ 2 + C := by
    have h2 : ∀ a, p a * ‖b a - v + u‖ ^ 2 = p a * ‖b a‖ ^ 2 + 2 * ⟪p a • b a, u - v⟫_ℝ + p a * ‖u - v‖ ^ 2 := by
      intro a
      rw [show b a - v + u = b a + (u - v) by abel, norm_add_sq_real, inner_smul_left]
      simp only [conj_trivial]
      ring
    simp only [h2, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← sum_inner, hv, ← Finset.sum_mul, hp1, one_mul, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm]
    nlinarith [sq_nonneg ‖v‖]
  have h3 : ∑ a, p a * (‖b a - v + u‖ ^ 2 - (‖u‖ ^ 2 + C)) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    linarith
  have h4 : ∀ a ∈ Finset.univ, 0 ≤ p a * (‖b a - v + u‖ ^ 2 - (‖u‖ ^ 2 + C)) := fun a _ =>
    mul_nonneg (hp a) (by linarith [hcon a])
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 (le_antisymm h3 (Finset.sum_nonneg h4))
  have h6 : ∀ a, p a = 0 := fun a => by
    rcases mul_eq_zero.1 (h5 a (Finset.mem_univ a)) with h | h
    · exact h
    · linarith [hcon a]
  simp [h6] at hp1

private theorem exists_good_tuple (b : α → V) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (v : V)
    (hv : ∑ a, p a • b a = v) (C : ℝ) (hC : ∑ a, p a * ‖b a‖ ^ 2 ≤ C) (N : ℕ) :
    ∃ g : Fin N → α, ‖∑ j, (b (g j) - v)‖ ^ 2 ≤ N * C := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ N ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨a, ha⟩ := exists_good_atom b p hp hp1 v hv C hC (∑ j, (b (g j) - v))
    refine ⟨Fin.cons a g, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    linarith

private theorem exists_good_mean (b : α → V) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (v : V)
    (hv : ∑ a, p a • b a = v) (C : ℝ) (hC : ∑ a, p a * ‖b a‖ ^ 2 ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : Fin N → α, ‖v - (N : ℝ)⁻¹ • ∑ j, b (g j)‖ ^ 2 ≤ C / N := by
  obtain ⟨g, hg⟩ := exists_good_tuple b p hp hp1 v hv C hC N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨g, ?_⟩
  have h1 : v - (N : ℝ)⁻¹ • ∑ j, b (g j) = -((N : ℝ)⁻¹ • ∑ j, (b (g j) - v)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
    abel
  rw [h1, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ ^ 2 * ‖∑ j, (b (g j) - v)‖ ^ 2 ≤ (N : ℝ)⁻¹ ^ 2 * (N * C) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = C / N := by field_simp

end

/-- The atoms: `0` and the vectors `± T a_k`. -/
private def atom {V : Type*} [AddCommGroup V] [Module ℝ V] {M : ℕ} (a : Fin M → V) (T : ℝ) : Option (Fin M × Bool) → V
  | none => 0
  | some (k, true) => T • a k
  | some (k, false) => (-T) • a k

/-- Their weights. -/
private noncomputable def atomWeight {M : ℕ} (α : Fin M → ℝ) (T : ℝ) : Option (Fin M × Bool) → ℝ
  | none => 1 - ∑ k, |α k| / T
  | some (k, true) => (|α k| + α k) / 2 / T
  | some (k, false) => (|α k| - α k) / 2 / T

/-- Maurey's empirical method. -/
theorem exists_maurey_net {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (M N : ℕ) (hN : 1 ≤ N)
    (a : Fin M → V) (R T : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T) (ha : ∀ k, ‖a k‖ ^ 2 ≤ R) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ 2 ^ (N + 2 * M) ∧
      ∀ α : Fin M → ℝ, ∑ k, |α k| ≤ T → ∃ s ∈ S, ‖∑ k, α k • a k - s‖ ^ 2 ≤ T ^ 2 * R / N := by
  classical
  let mean : Sym (Option (Fin M × Bool)) N → V := fun s => (N : ℝ)⁻¹ • ((s : Multiset _).map (atom a T)).sum
  refine ⟨Finset.univ.image mean, ?_, ?_, fun α hα => ?_⟩
  · haveI : Nonempty (Sym (Option (Fin M × Bool)) N) := ⟨Sym.replicate N none⟩
    exact Finset.univ_nonempty.image mean
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Sym.card_sym_eq_choose]
    have h1 : Fintype.card (Option (Fin M × Bool)) + N - 1 = N + 2 * M := by
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    rw [h1]
    exact Nat.choose_le_two_pow _ _
  · have hcancel : ∀ k, α k / T * T = α k := by
      intro k
      rcases hT.eq_or_lt with h | h
      · have h1 : |α k| ≤ 0 := by
          rw [h]
          exact (Finset.single_le_sum (f := fun k => |α k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)).trans hα
        rw [abs_nonpos_iff.1 h1]
        simp
      · field_simp
    have hsum : ∑ k, |α k| / T ≤ 1 := by
      rw [← Finset.sum_div]
      exact div_le_one_of_le₀ hα hT
    have hw0 : ∀ x, 0 ≤ atomWeight α T x := by
      rintro (_ | ⟨k, _ | _⟩)
      · exact sub_nonneg.2 hsum
      · exact div_nonneg (by linarith [le_abs_self (α k)]) hT
      · exact div_nonneg (by linarith [neg_abs_le (α k)]) hT
    have hw1 : ∑ x, atomWeight α T x = 1 := by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, atomWeight]
      have h1 : ∀ k, (|α k| + α k) / 2 / T + (|α k| - α k) / 2 / T = |α k| / T := fun k => by ring
      simp only [h1]
      ring
    have hv : ∑ x, atomWeight α T x • atom a T x = ∑ k, α k • a k := by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, atomWeight, atom, smul_zero, zero_add, smul_smul, ← add_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      linear_combination hcancel k
    have hC : ∑ x, atomWeight α T x * ‖atom a T x‖ ^ 2 ≤ T ^ 2 * R := by
      have h2 : ∀ x, ‖atom a T x‖ ^ 2 ≤ T ^ 2 * R := by
        rintro (_ | ⟨k, _ | _⟩)
        · rw [atom, norm_zero, zero_pow two_ne_zero]
          positivity
        · simp only [atom, norm_smul, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_left (ha k) (sq_nonneg T)
        · simp only [atom, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_left (ha k) (sq_nonneg T)
      calc _ ≤ ∑ x, atomWeight α T x * (T ^ 2 * R) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (hw0 x)
        _ = T ^ 2 * R := by rw [← Finset.sum_mul, hw1, one_mul]
    obtain ⟨g, hg⟩ := exists_good_mean (atom a T) (atomWeight α T) hw0 hw1 _ hv (T ^ 2 * R) hC N hN
    refine ⟨mean ⟨Finset.univ.val.map g, by simp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have h3 : mean ⟨Finset.univ.val.map g, by simp⟩ = (N : ℝ)⁻¹ • ∑ j, atom a T (g j) := by
      change (N : ℝ)⁻¹ • ((Finset.univ.val.map g).map (atom a T)).sum = _
      rw [Multiset.map_map]
      rfl
    rw [h3]
    exact hg

/-- A functional that is bounded by the maximum over a finite set of points is a signed combination of point values. -/
theorem exists_point_weights {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*} [Fintype ι] [Nonempty ι]
    (ev : ι → W →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (p : W) (B : ℝ), (∀ i, |ev i p| ≤ B) → |f p| ≤ K * B) :
    ∃ α : ι → ℝ, ∑ i, |α i| ≤ K ∧ ∀ p, f p = ∑ i, α i * ev i p := by
  classical
  let E : W →ₗ[ℝ] (ι → ℝ) := LinearMap.pi ev
  have hbound : ∀ p, |f p| ≤ K * ‖E p‖ := fun p => h p _ fun i => by
    have := norm_le_pi_norm (E p) i
    rwa [Real.norm_eq_abs] at this
  have hker : LinearMap.ker E ≤ LinearMap.ker f := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have := hbound p
    rw [hp, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let F : LinearMap.range E →ₗ[ℝ] ℝ := (Submodule.liftQ (LinearMap.ker E) f hker) ∘ₗ E.quotKerEquivRange.symm.toLinearMap
  have hF : ∀ p, F ⟨E p, LinearMap.mem_range_self E p⟩ = f p := by
    intro p
    change Submodule.liftQ (LinearMap.ker E) f hker (E.quotKerEquivRange.symm ⟨E p, LinearMap.mem_range_self E p⟩) = f p
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hFb : ∀ u, ‖F u‖ ≤ K * ‖u‖ := by
    rintro ⟨_, p, rfl⟩
    rw [hF p, Real.norm_eq_abs]
    exact hbound p
  obtain ⟨g, hg1, hg2⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range E) (F.mkContinuous K hFb)
  have hgK : ‖g‖ ≤ K := by
    rw [hg2]
    exact F.mkContinuous_norm_le hK hFb
  have hgsum : ∀ u : ι → ℝ, g u = ∑ i, u i * g (Pi.single i 1) := by
    intro u
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  refine ⟨fun i => g (Pi.single i 1), ?_, fun p => ?_⟩
  · have h1 : ∑ i, |g (Pi.single i 1)| = g fun i => SignType.sign (g (Pi.single i 1)) := by
      rw [hgsum]
      exact Finset.sum_congr rfl fun i _ => (sign_mul_self _).symm
    rw [h1]
    refine (le_abs_self _).trans ((g.le_opNorm _).trans ?_)
    have h2 : ‖fun i => ((SignType.sign (g (Pi.single i 1)) : SignType) : ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rcases SignType.sign (g (Pi.single i 1)) with _ | _ | _ <;> simp
    calc _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ K := by rwa [mul_one]
  · have h1 := hg1 ⟨E p, LinearMap.mem_range_self E p⟩
    rw [LinearMap.mkContinuous_apply, hF p] at h1
    rw [← h1, hgsum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end MaxwellCapacity
