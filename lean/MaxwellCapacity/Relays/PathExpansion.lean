/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.LogVolume

/-! The response of a network of dissipative relays as a finite sum over simple chains. -/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MaxwellCapacity

variable {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]

/-! ## Dissipative operators -/

/-- An operator with a definite imaginary part is invertible (Lax and Milgram). -/
private theorem isUnit_of_im (A : C →L[ℂ] C) (c : ℝ) (hc : 0 < c) (h : ∀ x, c * ‖x‖ ^ 2 ≤ |(⟪x, A x⟫_ℂ).im|) :
    IsUnit A ∧ ∀ y, ‖Ring.inverse A y‖ ≤ c⁻¹ * ‖y‖ := by
  have hb : ∀ x, c * ‖x‖ ≤ ‖A x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖A x‖ := (h x).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
    have h2 : ‖x‖ * (c * ‖x‖) ≤ ‖x‖ * ‖A x‖ := by
      refine le_trans (le_of_eq ?_) h1
      ring
    exact le_of_mul_le_mul_left h2 hx0
  have hb' : ∀ x, ‖x‖ ≤ (⟨c⁻¹, (inv_pos.2 hc).le⟩ : NNReal) * ‖A x‖ := by
    intro x
    change ‖x‖ ≤ c⁻¹ * ‖A x‖
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hb x
  have hanti := A.antilipschitz_of_bound hb'
  have hclosed : IsClosed (LinearMap.range (A : C →ₗ[ℂ] C) : Set C) := by
    have := hanti.isClosed_range A.uniformContinuous
    rwa [LinearMap.coe_range]
  have hrange : LinearMap.range (A : C →ₗ[ℂ] C) = ⊤ := by
    haveI : CompleteSpace (LinearMap.range (A : C →ₗ[ℂ] C)) := hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro y hy
    have h1 : ⟪A y, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hy _ ⟨y, rfl⟩
    have h2 : ⟪y, A y⟫_ℂ = 0 := inner_eq_zero_symm.1 h1
    have h3 := h y
    rw [h2, Complex.zero_im, abs_zero] at h3
    have h4 : ‖y‖ ^ 2 ≤ 0 := by
      by_contra hcon
      have := mul_pos hc (not_le.1 hcon)
      linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  have hU : IsUnit A := ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hanti.injective, LinearMap.range_eq_top.1 hrange⟩
  refine ⟨hU, fun y => ?_⟩
  have h1 : A (Ring.inverse A y) = y := by
    have := congrArg (fun B : C →L[ℂ] C => B y) (Ring.mul_inverse_cancel A hU)
    exact this
  have h2 := hb (Ring.inverse A y)
  rw [h1] at h2
  rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]

private theorem inverse_apply (A : C →L[ℂ] C) (hA : IsUnit A) (x : C) : Ring.inverse A (A x) = x :=
  congrArg (fun B : C →L[ℂ] C => B x) (Ring.inverse_mul_cancel A hA)

private theorem apply_inverse (A : C →L[ℂ] C) (hA : IsUnit A) (x : C) : A (Ring.inverse A x) = x :=
  congrArg (fun B : C →L[ℂ] C => B x) (Ring.mul_inverse_cancel A hA)

private theorem im_inner_comm (x y : C) : (⟪y, x⟫_ℂ).im = -(⟪x, y⟫_ℂ).im := by
  rw [← inner_conj_symm, Complex.conj_im]

/-- A dissipative operator is invertible, and so is `χ⁻¹ - S` for a coupling `S` with nonnegative radiated power. -/
theorem isUnit_scattering (χ S : C →L[ℂ] C) (M₀ η : ℝ) (hη : 0 < η) (hχ : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) (hM : ‖χ‖ ≤ M₀)
    (hS : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) :
    IsUnit χ ∧ IsUnit (Ring.inverse χ - S) ∧ ‖Ring.inverse (Ring.inverse χ - S)‖ ≤ M₀ ^ 2 / η ∧
      ∀ e j, j = χ (e + S j) ↔ j = Ring.inverse (Ring.inverse χ - S) e := by
  have hU : IsUnit χ := (isUnit_of_im χ η hη fun x => (hχ x).trans (le_abs_self _)).1
  have hM0 : 0 ≤ M₀ := (norm_nonneg χ).trans hM
  have hQ : IsUnit (Ring.inverse χ - S) ∧ ‖Ring.inverse (Ring.inverse χ - S)‖ ≤ M₀ ^ 2 / η := by
    rcases hM0.eq_or_lt with h0 | h0
    · have h1 : χ = 0 := norm_le_zero_iff.1 (hM.trans h0.symm.le)
      have h2 : ∀ x : C, x = 0 := by
        intro x
        have h3 := hχ x
        rw [h1, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_im] at h3
        have h4 : ‖x‖ ^ 2 ≤ 0 := by
          by_contra hcon
          have := mul_pos hη (not_le.1 hcon)
          linarith
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
      haveI : Subsingleton C := ⟨fun x y => (h2 x).trans (h2 y).symm⟩
      refine ⟨isUnit_of_subsingleton _, ?_⟩
      rw [Subsingleton.elim (Ring.inverse (Ring.inverse χ - S)) 0, norm_zero]
      positivity
    · have h1 := isUnit_of_im (Ring.inverse χ - S) (η / M₀ ^ 2) (by positivity) fun x => by
        obtain ⟨y, hy⟩ : ∃ y, y = Ring.inverse χ x := ⟨_, rfl⟩
        have hx : x = χ y := by rw [hy, apply_inverse χ hU]
        have h2 : (⟪x, (Ring.inverse χ - S) x⟫_ℂ).im = -(⟪y, χ y⟫_ℂ).im - (⟪x, S x⟫_ℂ).im := by
          rw [ContinuousLinearMap.sub_apply, ← hy, inner_sub_right, Complex.sub_im, im_inner_comm y x, ← hx]
        have h3 : ‖x‖ ≤ M₀ * ‖y‖ := by
          rw [hx]
          exact χ.le_of_opNorm_le hM y
        have h4 : ‖x‖ ^ 2 ≤ M₀ ^ 2 * ‖y‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h5 : η / M₀ ^ 2 * ‖x‖ ^ 2 ≤ η * ‖y‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        rw [h2]
        exact le_trans (by linarith [hχ y, hS x]) (neg_le_abs _)
      refine ⟨h1.1, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
      have h2 := h1.2 y
      rwa [inv_div] at h2
  refine ⟨hU, hQ.1, hQ.2, fun e j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : Ring.inverse χ j = e + S j := by
      conv_lhs => rw [h]
      exact inverse_apply χ hU _
    have h2 : (Ring.inverse χ - S) j = e := by
      rw [ContinuousLinearMap.sub_apply, h1, add_sub_cancel_right]
    rw [← h2, inverse_apply _ hQ.1]
  · have h1 : (Ring.inverse χ - S) j = e := by rw [h, apply_inverse _ hQ.1]
    have h2 : Ring.inverse χ j = e + S j := by
      rw [← h1, ContinuousLinearMap.sub_apply, sub_add_cancel]
    rw [← h2, apply_inverse χ hU]

/-- The response of the part of the network that an orthogonal projection `p` selects. -/
private theorem exists_response (p χ G : C →L[ℂ] C) (hp : ∀ x, p (p x) = p x) (hpa : ∀ x y, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ)
    (hpχ : ∀ x, p (χ x) = χ (p x)) (η : ℝ) (hη : 0 < η) (hχ : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) (hG : ∀ x, 0 ≤ (⟪x, G x⟫_ℂ).im) :
    ∃ W : C →L[ℂ] C, (∀ e, W e = p (χ (e + G (W e)))) ∧ (∀ e j, j = p (χ (e + G j)) → j = W e) ∧ W = p ∘L W ∘L p := by
  obtain ⟨χ', hχ'⟩ : ∃ χ' : C →L[ℂ] C, χ' = p ∘L χ + Complex.I • (ContinuousLinearMap.id ℂ C - p) := ⟨_, rfl⟩
  have happ : ∀ x, χ' x = p (χ x) + Complex.I • (x - p x) := fun x => by rw [hχ']; rfl
  have hproj : ∀ y, χ' (p y) = p (χ y) := fun y => by
    rw [happ, hp, sub_self, smul_zero, add_zero, ← hpχ, hp]
  have hnorm : ∀ x, ⟪x, p x⟫_ℂ = ((‖p x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    have h1 : ⟪p x, p x⟫_ℂ = ⟪x, p x⟫_ℂ := by rw [hpa, hp]
    rw [← h1, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hle : ∀ x, ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have h1 : ‖p x‖ ^ 2 ≤ ‖x‖ * ‖p x‖ := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) x (p x)
      rwa [hnorm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h2
    nlinarith [norm_nonneg x, norm_nonneg (p x), sq_nonneg (‖x‖ - ‖p x‖)]
  have hdiss : ∀ x, min η 1 * ‖x‖ ^ 2 ≤ (⟪x, χ' x⟫_ℂ).im := fun x => by
    have h1 : ⟪x, p (χ x)⟫_ℂ = ⟪p x, χ (p x)⟫_ℂ := by rw [← hpχ, hpa, hp]
    have h2 : (⟪x, χ' x⟫_ℂ).im = (⟪p x, χ (p x)⟫_ℂ).im + (‖x‖ ^ 2 - ‖p x‖ ^ 2) := by
      rw [happ, inner_add_right, inner_smul_right, inner_sub_right, hnorm, h1, inner_self_eq_norm_sq_to_K, Complex.add_im, Complex.I_mul_im,
        Complex.sub_re, Complex.ofReal_re]
      congr 2
      rw [← Complex.ofReal_re (‖x‖ ^ 2)]
      push_cast
      rfl
    rw [h2]
    have h3 := hχ (p x)
    have h4 : min η 1 * ‖p x‖ ^ 2 ≤ η * ‖p x‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h5 : min η 1 * (‖x‖ ^ 2 - ‖p x‖ ^ 2) ≤ 1 * (‖x‖ ^ 2 - ‖p x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [hle x])
    linarith
  obtain ⟨_, _, _, hR⟩ := isUnit_scattering χ' (p ∘L G ∘L p) ‖χ'‖ (min η 1) (lt_min hη one_pos) hdiss le_rfl fun x => by
    have h1 : ⟪x, (p ∘L G ∘L p) x⟫_ℂ = ⟪p x, G (p x)⟫_ℂ := (hpa _ _).symm
    rw [h1]
    exact hG _
  obtain ⟨R, hRdef⟩ : ∃ R, R = Ring.inverse (Ring.inverse χ' - p ∘L G ∘L p) := ⟨_, rfl⟩
  rw [← hRdef] at hR
  have h1 : ∀ e, (R ∘L p) e = p (χ (e + G ((R ∘L p) e))) := fun e => by
    obtain ⟨j, hj⟩ : ∃ j, j = R (p e) := ⟨_, rfl⟩
    have h2 := (hR (p e) j).2 hj
    have h3 : j = p (χ (e + G (p j))) := by
      rw [← hproj, map_add]
      exact h2
    have h4 : p j = j := by
      conv_lhs => rw [h3]
      rw [hp, ← h3]
    rw [h4] at h3
    change R (p e) = p (χ (e + G (R (p e))))
    rw [← hj]
    exact h3
  refine ⟨R ∘L p, h1, fun e j hj => ?_, ?_⟩
  · have h4 : p j = j := by
      conv_lhs => rw [hj]
      rw [hp, ← hj]
    refine (hR (p e) j).1 ?_
    change j = χ' (p e + p (G (p j)))
    rw [h4, ← map_add, hproj]
    exact hj
  · ext e
    change R (p e) = p (R (p (p e)))
    rw [hp]
    have h2 := h1 e
    change R (p e) = _ at h2
    rw [h2, hp]

/-! ## Chains -/

/-- A chain operator starts on the left with the block of its last relay. -/
private theorem IsChainOp.block_comp {M : ℕ} {P : Fin M → C →L[ℂ] C} (hP : IsBlocks P) {S : C →L[ℂ] C} {l : List (Fin M)}
    {T : C →L[ℂ] C} (h : IsChainOp P S l T) : ∀ (l' : List (Fin M)) (b : Fin M), l = l' ++ [b] → P b ∘L T = T := by
  have hidem : ∀ c x, P c (P c x) = P c x := fun c x => congrArg (fun B : C →L[ℂ] C => B x) (hP.idem c)
  cases h with
  | single c D =>
      intro l' b hl
      have h1 : c = b := by
        have := (List.append_inj' (s₁ := []) (t₁ := [c]) (s₂ := l') (t₂ := [b]) hl rfl).2
        simpa using this
      subst h1
      ext x
      exact hidem _ _
  | snoc l c c' D T _ =>
      intro l' b hl
      have h1 : c' = b := by
        have h2 : (l ++ [c]) ++ [c'] = l' ++ [b] := by simpa using hl
        have := (List.append_inj' h2 rfl).2
        simpa using this
      subst h1
      ext x
      exact hidem _ _

private theorem nodup_snoc {α : Type*} (l : List α) (c : α) : (l ++ [c]).Nodup ↔ l.Nodup ∧ c ∉ l := by
  rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons, and_comm]

/-- The lists without repetition with entries in `s`. -/
private def chains {M : ℕ} (s : Finset (Fin M)) : Finset (List (Fin M)) :=
  (Finset.univ.map ⟨fun l : {l : List (Fin M) // l.Nodup} => l.1, Subtype.val_injective⟩).filter fun l => ∀ c ∈ l, c ∈ s

private theorem mem_chains {M : ℕ} (s : Finset (Fin M)) (l : List (Fin M)) : l ∈ chains s ↔ l.Nodup ∧ ∀ c ∈ l, c ∈ s := by
  simp [chains]

/-- A sum over chains, sorted by the last relay. -/
private theorem sum_chains {M : ℕ} (s : Finset (Fin M)) (T : List (Fin M) → C →L[ℂ] C) (h0 : T [] = 0) :
    ∑ l ∈ chains s, T l = ∑ c ∈ s, ∑ l ∈ chains (s.erase c), T (l ++ [c]) := by
  rw [← Finset.sum_erase (chains s) h0, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun a _ => a.2 ++ [a.1]) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨c, l⟩ ha
    simp only [Finset.mem_sigma, mem_chains, Finset.mem_erase] at ha ⊢
    refine ⟨by simp, (nodup_snoc l c).2 ⟨ha.2.1, fun hc => (ha.2.2 c hc).1 rfl⟩, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact (ha.2.2 d hd).2
    · rw [List.mem_singleton.1 hd]
      exact ha.1
  · rintro ⟨c, l⟩ _ ⟨c', l'⟩ _ h
    have h1 := List.append_inj' h rfl
    have h2 : c = c' := by simpa using h1.2
    subst h2
    have h3 : l = l' := h1.1
    rw [h3]
  · intro l hl
    simp only [Finset.mem_erase, mem_chains] at hl
    obtain ⟨hne, hnd, hs⟩ := hl
    have h1 := List.dropLast_append_getLast hne
    rw [← h1, nodup_snoc] at hnd
    refine ⟨⟨l.getLast hne, l.dropLast⟩, ?_, h1⟩
    simp only [Finset.mem_sigma, mem_chains, Finset.mem_erase]
    exact ⟨hs _ (List.getLast_mem hne), hnd.1, fun c hc => ⟨fun h => hnd.2 (h ▸ hc), hs c (List.mem_of_mem_dropLast hc)⟩⟩

section Expansion

variable {M : ℕ} {P : Fin M → C →L[ℂ] C}

private theorem block_apply (hP : IsBlocks P) (i j : Fin M) (x : C) : P i (P j x) = if i = j then P i x else 0 := by
  by_cases h : i = j
  · subst h
    simp only [if_true]
    exact congrArg (fun B : C →L[ℂ] C => B x) (hP.idem i)
  · simp only [h, if_false]
    exact congrArg (fun B : C →L[ℂ] C => B x) (hP.orthogonal i j h)

private theorem block_sum_apply (hP : IsBlocks P) (s : Finset (Fin M)) (i : Fin M) (x : C) :
    P i ((∑ j ∈ s, P j) x) = if i ∈ s then P i x else 0 := by
  rw [ContinuousLinearMap.sum_apply, map_sum]
  simp only [block_apply hP, Finset.sum_ite_eq]

private theorem sum_sum_apply (hP : IsBlocks P) (r s : Finset (Fin M)) (hrs : r ⊆ s) (x : C) :
    (∑ j ∈ r, P j) ((∑ j ∈ s, P j) x) = (∑ j ∈ r, P j) x := by
  have h : ∀ y, (∑ j ∈ r, P j) y = ∑ j ∈ r, P j y := fun y => ContinuousLinearMap.sum_apply _ _ _
  rw [h, h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [block_sum_apply hP]
  simp only [hrs hi, if_true]

private theorem inner_block (hP : IsBlocks P) (i : Fin M) (x y : C) : ⟪P i x, y⟫_ℂ = ⟪x, P i y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_left (P i) y x
  rwa [hP.selfAdjoint i] at h

private theorem inner_sum_block (hP : IsBlocks P) (s : Finset (Fin M)) (x y : C) :
    ⟪(∑ j ∈ s, P j) x, y⟫_ℂ = ⟪x, (∑ j ∈ s, P j) y⟫_ℂ := by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_block hP i x y

private theorem sum_block_comm (χ : C →L[ℂ] C) (hcomm : ∀ i, P i ∘L χ = χ ∘L P i) (s : Finset (Fin M)) (x : C) :
    (∑ j ∈ s, P j) (χ x) = χ ((∑ j ∈ s, P j) x) := by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun B : C →L[ℂ] C => B x) (hcomm i)

/-- The coupling that includes the detours through the other relays still radiates power. -/
private theorem im_detour_nonneg (p χ S W : C →L[ℂ] C) (hp : ∀ x, p (p x) = p x) (hpa : ∀ x y, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ)
    (hpχ : ∀ x, p (χ x) = χ (p x)) (η : ℝ) (hη : 0 < η) (hχ : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) (hS : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im)
    (hW : ∀ e, W e = p (χ (e + S (W e)))) (x : C) : 0 ≤ (⟪x, (S + S ∘L W ∘L S) x⟫_ℂ).im := by
  obtain ⟨y, hy⟩ : ∃ y, y = W (S x) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = S x + S y := ⟨_, rfl⟩
  have h1 : (S + S ∘L W ∘L S) x = E := by
    rw [hE, hy]
    rfl
  have h2 : y = p (χ E) := by
    have := hW (S x)
    rw [← hy, ← hE] at this
    exact this
  have h3 : ⟪E, y⟫_ℂ = ⟪p E, χ (p E)⟫_ℂ := by rw [h2, ← hpχ, hpa, hp]
  have h4 : 0 ≤ (⟪E, y⟫_ℂ).im := by
    rw [h3]
    exact le_trans (by positivity) (hχ (p E))
  have h5 : (⟪x, E⟫_ℂ).im = (⟪x + y, S (x + y)⟫_ℂ).im + (⟪E, y⟫_ℂ).im := by
    rw [map_add, ← hE, inner_add_left, Complex.add_im, im_inner_comm E y]
    ring
  rw [h1, h5]
  exact add_nonneg (hS _) h4

/-- The expansion for the relays in `s`, by induction on their number. -/
private theorem expansion (hP : IsBlocks P) (χ S : C →L[ℂ] C) (hcomm : ∀ i, P i ∘L χ = χ ∘L P i) (η : ℝ) (hη : 0 < η)
    (hχ : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) (hS : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (s : Finset (Fin M)) :
    ∀ W : C →L[ℂ] C, (∀ e, W e = (∑ i ∈ s, P i) (χ (e + S (W e)))) →
      ∃ T : List (Fin M) → C →L[ℂ] C, T [] = 0 ∧ (∀ l, l.Nodup → l ≠ [] → (∀ c ∈ l, c ∈ s) → IsChainOp P S l (T l)) ∧
        W = ∑ l ∈ chains s, T l := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro W hW
    have hstep : ∀ c, c ∈ s → ∃ (D : C →L[ℂ] C) (Tc : List (Fin M) → C →L[ℂ] C), D = P c ∘L D ∘L P c ∧ Tc [] = 0 ∧
        (∀ l, l.Nodup → l ≠ [] → (∀ d ∈ l, d ∈ s.erase c) → IsChainOp P S l (Tc l)) ∧
        P c ∘L W = D + ∑ l ∈ chains (s.erase c), D ∘L S ∘L Tc l := by
      intro c hc
      have hr1 := sum_sum_apply hP (s.erase c) (s.erase c) subset_rfl
      have hr2 := inner_sum_block hP (s.erase c)
      have hr3 := sum_block_comm χ hcomm (s.erase c)
      obtain ⟨Wr, hWr1, hWr2, _⟩ := exists_response (∑ i ∈ s.erase c, P i) χ S hr1 hr2 hr3 η hη hχ hS
      obtain ⟨Tc, hT0, hT1, hT2⟩ := ih (s.erase c) (Finset.erase_ssubset hc) Wr hWr1
      obtain ⟨D, _, hD2, hD3⟩ := exists_response (P c) χ (S + S ∘L Wr ∘L S) (fun x => by simpa using block_apply hP c c x)
        (inner_block hP c) (fun x => congrArg (fun B : C →L[ℂ] C => B x) (hcomm c)) η hη hχ
        (im_detour_nonneg _ χ S Wr hr1 hr2 hr3 η hη hχ hS hWr1)
      refine ⟨D, Tc, hD3, hT0, hT1, ?_⟩
      have h1 : P c ∘L W = D ∘L (ContinuousLinearMap.id ℂ C + S ∘L Wr) := by
        ext e
        obtain ⟨j, hj⟩ : ∃ j, j = W e := ⟨_, rfl⟩
        have hj1 : j = (∑ i ∈ s, P i) (χ (e + S j)) := by
          rw [hj]
          exact hW e
        have hjc : P c j = P c (χ (e + S j)) := by
          conv_lhs => rw [hj1]
          rw [block_sum_apply hP]
          simp only [hc, if_true]
        have hjr : (∑ i ∈ s.erase c, P i) j = (∑ i ∈ s.erase c, P i) (χ (e + S j)) := by
          conv_lhs => rw [hj1]
          rw [sum_sum_apply hP _ _ (Finset.erase_subset c s)]
        have hsplit : j = P c j + (∑ i ∈ s.erase c, P i) j := by
          have h2 : (∑ i ∈ s, P i) j = j := by
            conv_lhs => rw [hj1]
            rw [sum_sum_apply hP _ _ subset_rfl, ← hj1]
          have h3 := congrArg (fun B : C →L[ℂ] C => B j) (Finset.add_sum_erase s P hc)
          simp only [ContinuousLinearMap.add_apply] at h3
          rw [h3, h2]
        have h4 : (∑ i ∈ s.erase c, P i) j = Wr (e + S (P c j)) := by
          refine hWr2 _ _ ?_
          have h6 : e + S j = e + S (P c j) + S ((∑ i ∈ s.erase c, P i) j) := by
            conv_lhs => rw [hsplit]
            rw [map_add]
            abel
          rw [← h6]
          exact hjr
        have h5 : P c j = D (e + S (Wr e)) := by
          refine hD2 _ _ ?_
          have h6 : S j = S (P c j) + S (Wr (e + S (P c j))) := by
            conv_lhs => rw [hsplit]
            rw [map_add, h4]
          have h7 : e + S j = e + S (Wr e) + (S + S ∘L Wr ∘L S) (P c j) := by
            rw [h6]
            simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
            abel
          rw [← h7]
          exact hjc
        change P c (W e) = D (e + S (Wr e))
        rw [← hj]
        exact h5
      rw [h1, hT2]
      ext e
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply,
        map_add, map_sum]
    choose! D Tc hD hTc0 hTc hcW using hstep
    let T : List (Fin M) → C →L[ℂ] C := fun l =>
      if h : l = [] then 0 else if l.dropLast = [] then D (l.getLast h) else D (l.getLast h) ∘L S ∘L Tc (l.getLast h) l.dropLast
    have hT0 : T [] = 0 := by simp [T]
    have hTs : ∀ l c, T (l ++ [c]) = if l = [] then D c else D c ∘L S ∘L Tc c l := by
      intro l c
      simp [T]
    refine ⟨T, hT0, fun l hnd hne hs => ?_, ?_⟩
    · have h1 := List.dropLast_append_getLast hne
      obtain ⟨l', c, rfl⟩ : ∃ l' c, l = l' ++ [c] := ⟨_, _, h1.symm⟩
      have hc : c ∈ s := hs c (by simp)
      have hnd' := (nodup_snoc l' c).1 hnd
      rw [hTs]
      by_cases hl' : l' = []
      · subst hl'
        simp only [if_true]
        rw [hD c hc]
        exact IsChainOp.single c (D c)
      · simp only [hl', if_false]
        have h2 := hTc c hc l' hnd'.1 hl' fun d hd => Finset.mem_erase.2 ⟨fun h => hnd'.2 (h ▸ hd), hs d (by simp [hd])⟩
        obtain ⟨l'', b, rfl⟩ : ∃ l'' b, l' = l'' ++ [b] := ⟨_, _, (List.dropLast_append_getLast hl').symm⟩
        have h3 := IsChainOp.snoc l'' b c (D c) (Tc c (l'' ++ [b])) h2
        rw [h2.block_comp hP l'' b rfl, ← hD c hc] at h3
        rwa [List.append_assoc]
    · have h1 : W = ∑ c ∈ s, P c ∘L W := by
        ext e
        rw [ContinuousLinearMap.sum_apply]
        have h2 : (∑ i ∈ s, P i) (W e) = W e := by
          conv_lhs => rw [hW e]
          rw [sum_sum_apply hP _ _ subset_rfl, ← hW e]
        conv_lhs => rw [← h2]
        rw [ContinuousLinearMap.sum_apply]
        rfl
      rw [sum_chains s T hT0]
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hcW c hc]
      have h2 : ∀ l ∈ chains (s.erase c), T (l ++ [c]) = (if l = [] then D c else 0) + D c ∘L S ∘L Tc c l := by
        intro l _
        rw [hTs]
        by_cases hl : l = []
        · subst hl
          simp only [if_true]
          rw [hTc0 c hc, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, add_zero]
        · simp only [hl, if_false, zero_add]
      have h3 : [] ∈ chains (s.erase c) := (mem_chains _ _).2 ⟨List.nodup_nil, by simp⟩
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' (chains (s.erase c)) [] fun _ => D c]
      simp only [h3, if_true]

end Expansion

theorem exists_path_expansion {M : ℕ} (P : Fin M → C →L[ℂ] C) (hP : IsBlocks P) (χ S : C →L[ℂ] C)
    (hcomm : ∀ i, P i ∘L χ = χ ∘L P i) (η : ℝ) (hη : 0 < η) (hχ : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im)
    (hS : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) :
    ∃ T : List (Fin M) → C →L[ℂ] C, T [] = 0 ∧ (∀ l, l.Nodup → l ≠ [] → IsChainOp P S l (T l)) ∧
      Ring.inverse (Ring.inverse χ - S) = ∑ l : {l : List (Fin M) // l.Nodup}, T l.1 := by
  obtain ⟨_, _, _, h1⟩ := isUnit_scattering χ S ‖χ‖ η hη hχ le_rfl hS
  obtain ⟨T, hT0, hT1, hT2⟩ := expansion hP χ S hcomm η hη hχ hS Finset.univ (Ring.inverse (Ring.inverse χ - S)) fun e => by
    rw [hP.sum_eq]
    exact (h1 e _).2 rfl
  refine ⟨T, hT0, fun l hl hne => hT1 l hl hne fun c _ => Finset.mem_univ c, ?_⟩
  rw [hT2, chains, Finset.filter_true_of_mem fun l _ c _ => Finset.mem_univ c, Finset.sum_map]
  rfl

/-! ## Products of singular numbers along a chain -/

private theorem relayLength_go_snoc {M : ℕ} (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (l : List (Fin M)) (c : Fin M) : ∀ a,
    relayLength.go h hB a (l ++ [c]) = relayLength.go h (fun _ => 0) a (l ++ [c]) + hB c := by
  induction l with
  | nil =>
      intro a
      simp [relayLength.go]
  | cons b l ih =>
      intro a
      simp only [List.cons_append, relayLength.go]
      rw [ih b]
      ring

private theorem relayLength_go_two {M : ℕ} (h : Fin M → Fin M → ℝ) (l : List (Fin M)) (c c' : Fin M) : ∀ a,
    relayLength.go h (fun _ => 0) a (l ++ [c, c']) = relayLength.go h (fun _ => 0) a (l ++ [c]) + h c c' := by
  induction l with
  | nil =>
      intro a
      simp [relayLength.go]
  | cons b l ih =>
      intro a
      simp only [List.cons_append, relayLength.go]
      rw [ih b]
      ring

private theorem relayLength_snoc {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (l : List (Fin M)) (c : Fin M) :
    relayLength hA h hB (l ++ [c]) = relayLength hA h (fun _ => 0) (l ++ [c]) + hB c := by
  cases l with
  | nil => simp [relayLength, relayLength.go]
  | cons a l =>
      simp only [List.cons_append, relayLength]
      rw [relayLength_go_snoc]
      ring

private theorem relayLength_two {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (l : List (Fin M)) (c c' : Fin M) :
    relayLength hA h (fun _ => 0) (l ++ [c, c']) = relayLength hA h (fun _ => 0) (l ++ [c]) + h c c' := by
  cases l with
  | nil => simp [relayLength, relayLength.go]
  | cons a l =>
      simp only [List.cons_append, relayLength]
      rw [relayLength_go_two]
      ring

/-- The products of the singular numbers of `T` are at most those of `c₀ u`, where `u` has the slope `H / √2`. -/
private def Bounded {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (H : ℝ) : Prop :=
  ∃ (u : ℕ → ℝ) (c : ℝ), 0 < c ∧ Antitone u ∧ (∀ n, 0 < u n) ∧
    (∀ n, ∏ j ∈ Finset.range n, snum T j ≤ ∏ j ∈ Finset.range n, (c * u j)) ∧
    Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (H / √2))

section Products

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem bounded_of_hasSlope {T : E →L[ℂ] F} {H : ℝ} (h : HasSlope T 2 H) : Bounded T H := by
  refine ⟨snum T, 1, one_pos, snum_antitone T, h.1, fun n => by simp, ?_⟩
  have h1 := h.2.1
  rwa [Nat.cast_ofNat] at h1

private theorem Bounded.comp_left {T : E →L[ℂ] F} {H : ℝ} (h : Bounded T H) (R : F →L[ℂ] G) : Bounded (R ∘L T) H := by
  obtain ⟨u, c, hc, hu, hu0, hprod, hlim⟩ := h
  refine ⟨u, (‖R‖ + 1) * c, by positivity, hu, hu0, fun n => ?_, hlim⟩
  refine (prod_snum_comp_le R T n).trans ?_
  have h1 : ∏ j ∈ Finset.range n, snum R j ≤ ∏ _j ∈ Finset.range n, (‖R‖ + 1) :=
    Finset.prod_le_prod₀ (fun j _ => snum_nonneg R j) fun j _ => (snum_le_norm R j).trans (by linarith)
  refine (mul_le_mul h1 (hprod n) (Finset.prod_nonneg fun j _ => snum_nonneg T j) (Finset.prod_nonneg fun j _ => by positivity)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
  ring

private theorem Bounded.comp_hasSlope {T : E →L[ℂ] F} {H : ℝ} (h : Bounded T H) {R : F →L[ℂ] G} {H' : ℝ} (hR : HasSlope R 2 H') :
    Bounded (R ∘L T) (H + H') := by
  obtain ⟨u, c, hc, hu, hu0, hprod, hlim⟩ := h
  refine ⟨fun n => snum R n * u n, c, hc, fun m n hmn => ?_, fun n => mul_pos (hR.1 n) (hu0 n), fun n => ?_, ?_⟩
  · exact mul_le_mul (snum_antitone R hmn) (hu hmn) (hu0 n).le (snum_nonneg R m)
  · refine (prod_snum_comp_le R T n).trans ?_
    refine (mul_le_mul_of_nonneg_left (hprod n) (Finset.prod_nonneg fun j _ => snum_nonneg R j)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    ring
  · have h1 := hR.2.1
    rw [Nat.cast_ofNat] at h1
    have h2 := hlim.add h1
    rw [← add_div] at h2
    refine h2.congr fun n => ?_
    rw [Real.log_mul (hR.1 n).ne' (hu0 n).ne', ← add_div]
    congr 1
    ring

end Products

/-- Along a chain the products of the singular numbers are at most those of the legs (Horn). -/
theorem IsChainOp.prod_snum_le {M : ℕ} (P : Fin M → C →L[ℂ] C) (hP : IsBlocks P) (S : C →L[ℂ] C) {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (X : A →L[ℂ] C) (Y : C →L[ℂ] B) (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ)
    (hX : ∀ i, HasSlope (P i ∘L X) 2 (hA i)) (hSS : ∀ i j, i ≠ j → HasSlope (P j ∘L S ∘L P i) 2 (h i j))
    (hY : ∀ i, HasSlope (Y ∘L P i) 2 (hB i)) (l : List (Fin M)) (hl : l.Nodup) (hne : l ≠ []) (T : C →L[ℂ] C) (hT : IsChainOp P S l T) :
    ∃ (u : ℕ → ℝ) (c : ℝ), 0 < c ∧ Antitone u ∧ (∀ n, 0 < u n) ∧
      (∀ n, ∏ j ∈ Finset.range n, snum (Y ∘L T ∘L X) j ≤ ∏ j ∈ Finset.range n, (c * u j)) ∧
      Tendsto (fun n : ℕ => -Real.log (u n) / √((n : ℝ) + 1)) atTop (𝓝 (relayLength hA h hB l / √2)) := by
  have hmain : Bounded (T ∘L X) (relayLength hA h (fun _ => 0) l) := by
    clear hne
    induction hT with
    | single c D =>
        have h1 := (bounded_of_hasSlope (hX c)).comp_left (P c ∘L D)
        simpa [relayLength, relayLength.go, ContinuousLinearMap.comp_assoc] using h1
    | snoc l c c' D T hT ih =>
        have h0 : l ++ [c, c'] = (l ++ [c]) ++ [c'] := by simp
        rw [h0, nodup_snoc] at hl
        have hcc : c ≠ c' := fun h => hl.2 (by simp [h])
        have h1 := ((ih hl.1).comp_hasSlope (hSS c c' hcc)).comp_left (P c' ∘L D)
        rw [← relayLength_two] at h1
        have h2 : ((P c' ∘L D ∘L P c') ∘L S ∘L (P c ∘L T)) ∘L X = (P c' ∘L D) ∘L (P c' ∘L S ∘L P c) ∘L (T ∘L X) := rfl
        rw [h2]
        exact h1
  obtain ⟨l', c, rfl⟩ : ∃ l' c, l = l' ++ [c] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have h1 := hmain.comp_hasSlope (hY c)
  rw [← relayLength_snoc] at h1
  have h2 : (Y ∘L P c) ∘L (T ∘L X) = Y ∘L T ∘L X := by
    have h3 : (Y ∘L P c) ∘L (T ∘L X) = Y ∘L (P c ∘L T) ∘L X := rfl
    rw [h3, hT.block_comp hP l' c rfl]
  rw [h2] at h1
  exact h1

end MaxwellCapacity
