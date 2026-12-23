/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Relays.OneRelay
public import MaxwellCapacity.Relays.PathExpansion

/-! One fixed family of weak passive reciprocal relays that is as good as the best chain. The relays are added one after the other.
Each new relay keeps every size that was reached before and adds the chains through itself. -/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MaxwellCapacity

universe u

section Dual

variable {C : Type u} [NormedAddCommGroup C] [InnerProductSpace ℂ C]

/-- `A'` is the transpose of `A` for the bilinear form `⟪κ x, y⟫`. -/
private def Dual (κ : C →L⋆[ℂ] C) (A A' : C →L[ℂ] C) : Prop := ∀ x y, ⟪κ (A x), y⟫_ℂ = ⟪κ x, A' y⟫_ℂ

private theorem Dual.add {κ : C →L⋆[ℂ] C} {A A' B B' : C →L[ℂ] C} (h : Dual κ A A') (h' : Dual κ B B') : Dual κ (A + B) (A' + B') := by
  intro x y
  simp only [ContinuousLinearMap.add_apply, map_add, inner_add_left, inner_add_right]
  rw [h, h']

private theorem Dual.comp {κ : C →L⋆[ℂ] C} {A A' B B' : C →L[ℂ] C} (h : Dual κ A A') (h' : Dual κ B B') : Dual κ (A ∘L B) (B' ∘L A') := by
  intro x y
  simp only [ContinuousLinearMap.comp_apply]
  rw [h, h']

private theorem reciprocal_iff [CompleteSpace C] {κ : C →L⋆[ℂ] C} (hκ : IsConjugation κ) (T : C →L[ℂ] C) :
    PassiveRelay.Reciprocal κ T ↔ Dual κ T T := by
  constructor
  · intro h x y
    rw [← h x, hκ.involutive, ContinuousLinearMap.adjoint_inner_left]
  · intro h x
    have h1 : κ (T x) = ContinuousLinearMap.adjoint T (κ x) := by
      refine ext_inner_right ℂ fun y => ?_
      rw [h, ContinuousLinearMap.adjoint_inner_left]
    have h2 : κ (ContinuousLinearMap.adjoint T (κ x)) = T x := by rw [← h1, hκ.involutive]
    exact h2

end Dual

/-! ## One relay in one block -/

/-- A direct path `D` and a pair of legs `X`, `Y` to the relay. -/
private structure Task (C : Type u) [NormedAddCommGroup C] [InnerProductSpace ℂ C] where
  E : Type u
  F : Type u
  [normE : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  [completeE : CompleteSpace E]
  [normF : NormedAddCommGroup F]
  [innerF : InnerProductSpace ℂ F]
  [completeF : CompleteSpace F]
  D : E →L[ℂ] F
  X : E →L[ℂ] C
  Y : C →L[ℂ] F

attribute [instance] Task.normE Task.innerE Task.completeE Task.normF Task.innerF Task.completeF

section Step

variable {C : Type u} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]

/-- The operator of a task with the relay response `T`. -/
private def Task.out (t : Task C) (T : C →L[ℂ] C) : t.E →L[ℂ] t.F := t.D + t.Y ∘L T ∘L t.X

/-- A space that carries an operator with infinitely many positive singular numbers has orthonormal families of every size. -/
theorem exists_orthonormal_of_snum_pos {A V : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (K : A →L[ℂ] V) (h : ∀ n, 0 < snum K n) (n : ℕ) : ∃ u : Fin n → V, Orthonormal ℂ u := by
  have h1 : (n : Cardinal) ≤ Module.rank ℂ V := by
    by_contra hcon
    have h2 : LinearMap.rank (K : A →ₗ[ℂ] V) ≤ (n : Cardinal) := (Submodule.rank_le _).trans (not_le.1 hcon).le
    have h3 := snum_le_of_rank K K n h2
    rw [sub_self, norm_zero] at h3
    exact absurd (h n) (not_lt.2 h3)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank h1
  exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal hv⟩

private theorem HasLogVolume.congr {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    {K : E →L[ℂ] F} {K' : E' →L[ℂ] F'} {H : ℝ} (hK : HasLogVolume K H) (h : ∀ n, snum K' n = snum K n) : HasLogVolume K' H := by
  have h1 : snum K' = snum K := funext h
  exact ⟨by rw [h1]; exact hK.1, by rw [h1]; exact hK.2⟩

/-- One weak passive reciprocal relay in the block that the projection `p` selects serves finitely many tasks. -/
private theorem exists_step (p : C →L[ℂ] C) (hp : ∀ x, p (p x) = p x) (hpa : ∀ x y, ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ) (κ : C →L⋆[ℂ] C)
    (hκ : IsConjugation κ) (hκp : ∀ x, κ (p x) = p (κ x)) {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] (K : A →L[ℂ] C)
    [CompleteSpace A] (hK : ∀ n, 0 < snum (p ∘L K) n) (S : C →L[ℂ] C) (hS : Dual κ S S) (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (τ : ℝ) (hτ : 0 < τ)
    (U : Set (Task C × ℝ × ℝ)) (hU : U.Finite) (hUX : ∀ t ∈ U, HasLogVolume (p ∘L t.1.X) t.2.1) (hUY : ∀ t ∈ U, HasLogVolume (t.1.Y ∘L p) t.2.2)
    (U' : Set (Task C × ℝ)) (hU' : U'.Finite) (hUD : ∀ t ∈ U', HasLogVolume t.1.D t.2) :
    ∃ T χ : C →L[ℂ] C, p ∘L χ = χ ∧ χ ∘L p = χ ∧ ‖χ‖ ≤ τ ∧ Dual κ T T ∧ Dual κ χ χ ∧
      (∃ η > 0, ∀ x, η * ‖p x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) ∧ (∀ v j, j = χ (v + S j) ↔ j = T v) ∧
      (∀ t ∈ U, HasLogVolume (t.1.out T) (t.2.1 + t.2.2)) ∧ ∀ t ∈ U', HasLogVolume (t.1.out T) t.2 := by
  -- the block as a Hilbert space
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ C, V = LinearMap.range (p : C →ₗ[ℂ] C) := ⟨_, rfl⟩
  have hVp : ∀ x, x ∈ V ↔ p x = x := by
    intro x
    rw [hV]
    constructor
    · rintro ⟨y, rfl⟩
      exact hp y
    · intro h
      exact ⟨x, h⟩
  have hclosed : IsClosed (V : Set C) := by
    have h1 : (V : Set C) = {x | p x = x} := Set.ext hVp
    rw [h1]
    exact isClosed_eq p.continuous continuous_id
  haveI : CompleteSpace V := hclosed.completeSpace_coe
  let ι : V →ₗᵢ[ℂ] C := V.subtypeₗᵢ
  let π : C →L[ℂ] V := p.codRestrict V fun x => (hVp _).2 (hp x)
  have hιπ : ∀ x, ((π x : V) : C) = p x := fun x => rfl
  have hpι : ∀ v : V, p (v : C) = v := fun v => (hVp _).1 v.2
  have hπι : ∀ v : V, π (v : C) = v := fun v => Subtype.ext (hpι v)
  have hadj : ContinuousLinearMap.adjoint ι.toContinuousLinearMap = π := by
    ext x : 1
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, (v : C)⟫_ℂ = ⟪p x, (v : C)⟫_ℂ
    rw [hpa, hpι]
  let κV : V →L⋆[ℂ] V := (κ.comp V.subtypeL).codRestrict V fun v => (hVp _).2 (by
    change p (κ (v : C)) = κ (v : C)
    rw [← hκp, hpι])
  have hκV : ∀ v : V, ((κV v : V) : C) = κ (v : C) := fun v => rfl
  have hconj : IsConjugation κV := ⟨fun v => Subtype.ext (hκ.involutive _), fun v w => hκ.inner_conj _ _⟩
  let SV : V →L[ℂ] V := π ∘L S ∘L V.subtypeL
  have hSV : PassiveRelay.Reciprocal κV SV := by
    rw [reciprocal_iff hconj]
    intro v w
    change ⟪κ (p (S (v : C))), (w : C)⟫_ℂ = ⟪κ (v : C), p (S (w : C))⟫_ℂ
    rw [hκp, hpa, hpι, hS, ← hpa, ← hκp, hpι]
  have hradV : ∀ v : V, 0 ≤ (⟪v, SV v⟫_ℂ).im := by
    intro v
    change 0 ≤ (⟪(v : C), p (S (v : C))⟫_ℂ).im
    rw [← hpa, hpι]
    exact hrad _
  have hleft : ∀ {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (X : E →L[ℂ] C) (n : ℕ),
      snum (π ∘L X) n = snum (p ∘L X) n := by
    intro E _ _ _ X n
    exact (snum_isometry_comp ι (π ∘L X) n).symm
  have hright : ∀ {F : Type _} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Y : C →L[ℂ] F) (n : ℕ),
      snum (Y ∘L V.subtypeL) n = snum (Y ∘L p) n := by
    intro F _ _ _ Y n
    have h1 := snum_comp_adjoint_isometry ι (Y ∘L V.subtypeL) n
    rw [hadj] at h1
    exact h1.symm
  have hinf : ∀ n : ℕ, ∃ u : Fin n → V, Orthonormal ℂ u := by
    refine exists_orthonormal_of_snum_pos (π ∘L K) fun n => ?_
    have h1 : snum (π ∘L K) n = snum (p ∘L K) n := (snum_isometry_comp ι (π ∘L K) n).symm
    rw [h1]
    exact hK n
  obtain ⟨e, f, _, hf⟩ := hU.fin_param
  obtain ⟨q, f', _, hf'⟩ := hU'.fin_param
  have hfU : ∀ i, f i ∈ U := fun i => hf ▸ Set.mem_range_self i
  have hfU' : ∀ i, f' i ∈ U' := fun i => hf' ▸ Set.mem_range_self i
  obtain ⟨T, χ, _, hχ, hTr, hχr, ⟨η, hη, hdiss⟩, hresp, hext, hpres⟩ := exists_one_relay hinf κV hconj SV hSV hradV τ hτ
    (fun i => (f i).1.D) (fun i => π ∘L (f i).1.X) (fun i => (f i).1.Y ∘L V.subtypeL) (fun i => (f i).2.1) (fun i => (f i).2.2)
    (fun i => (hUX _ (hfU i)).congr (hleft _)) (fun i => (hUY _ (hfU i)).congr (hright _))
    (fun i => (f' i).1.D) (fun i => π ∘L (f' i).1.X) (fun i => (f' i).1.Y ∘L V.subtypeL) (fun i => (f' i).2) (fun i => hUD _ (hfU' i))
  have hdual : ∀ R : V →L[ℂ] V, PassiveRelay.Reciprocal κV R → Dual κ (V.subtypeL ∘L R ∘L π) (V.subtypeL ∘L R ∘L π) := by
    intro R hR x y
    rw [reciprocal_iff hconj] at hR
    have h1 : ⟪κ ((R (π x) : V) : C), y⟫_ℂ = ⟪κV (R (π x)), π y⟫_ℂ := by
      change _ = ⟪κ ((R (π x) : V) : C), p y⟫_ℂ
      rw [← hpa, ← hκp, hpι]
    have h2 : ⟪κV (π x), R (π y)⟫_ℂ = ⟪κ x, ((R (π y) : V) : C)⟫_ℂ := by
      change ⟪κ (p x), ((R (π y) : V) : C)⟫_ℂ = _
      rw [hκp, hpa, hpι]
    change ⟪κ ((R (π x) : V) : C), y⟫_ℂ = ⟪κ x, ((R (π y) : V) : C)⟫_ℂ
    rw [h1, hR, h2]
  have hpnorm : ∀ x, ‖p x‖ ≤ ‖x‖ := by
    intro x
    have h1 : ⟪p x, p x⟫_ℂ = ⟪x, p x⟫_ℂ := by rw [hpa, hp]
    have h2 : ‖p x‖ * ‖p x‖ ≤ ‖x‖ * ‖p x‖ := by
      have h3 := norm_inner_le_norm (𝕜 := ℂ) x (p x)
      have h4 : ‖⟪p x, p x⟫_ℂ‖ = ‖p x‖ * ‖p x‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
        simp
      rwa [← h1, h4] at h3
    rcases (norm_nonneg (p x)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right h2 h0
  refine ⟨V.subtypeL ∘L T ∘L π, V.subtypeL ∘L χ ∘L π, ?_, ?_, ?_, hdual T hTr, hdual χ hχr, ⟨η, hη, fun x => ?_⟩, fun v j => ?_, ?_, ?_⟩
  · ext x
    exact hpι _
  · ext x
    change ((χ (π (p x)) : V) : C) = ((χ (π x) : V) : C)
    have h1 : π (p x) = π x := Subtype.ext (hp x)
    rw [h1]
  · refine ContinuousLinearMap.opNorm_le_bound _ hτ.le fun x => ?_
    change ‖χ (π x)‖ ≤ τ * ‖x‖
    exact (χ.le_of_opNorm_le hχ _).trans (mul_le_mul_of_nonneg_left (hpnorm x) hτ.le)
  · have h1 := hdiss (π x)
    change η * ‖p x‖ ^ 2 ≤ (⟪p x, ((χ (π x) : V) : C)⟫_ℂ).im at h1
    rw [hpa, hpι] at h1
    exact h1
  · constructor
    · intro hj
      have h1 : j = ((χ (π (v + S j)) : V) : C) := hj
      obtain ⟨w, hw⟩ : ∃ w : V, w = χ (π (v + S j)) := ⟨_, rfl⟩
      rw [← hw] at h1
      have h2 : w = χ (π v + SV w) := by
        have h4 : π (v + S j) = π v + SV w := by
          rw [map_add, h1]
          rfl
        rw [← h4]
        exact hw
      have h3 := (hresp (π v) w).1 h2
      rw [h1, h3]
      rfl
    · intro hj
      obtain ⟨w, hw⟩ : ∃ w : V, w = T (π v) := ⟨_, rfl⟩
      have h1 : j = (w : C) := by
        rw [hj, hw]
        rfl
      have h2 := (hresp (π v) w).2 hw
      have h3 : π (v + S j) = π v + SV w := by
        rw [map_add, h1]
        rfl
      change j = ((χ (π (v + S j)) : V) : C)
      rw [h3, ← h2, h1]
  · intro t ht
    rw [← hf] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hext i
  · intro t ht
    rw [← hf'] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hpres i

end Step

/-! ## Lengths of chains -/

private theorem go_append {M : ℕ} (h : Fin M → Fin M → ℝ) (e : Fin M → ℝ) (l₁ l₂ : List (Fin M)) (c : Fin M) : ∀ a,
    relayLength.go h e a (l₁ ++ c :: l₂) = relayLength.go h (fun x => h x c) a l₁ + relayLength.go h e c l₂ := by
  induction l₁ with
  | nil =>
      intro a
      simp [relayLength.go]
  | cons b l ih =>
      intro a
      simp only [List.cons_append, relayLength.go]
      rw [ih b]
      ring

/-- The length from the source through `l`, with the direct length `e₀` for the empty list. -/
private def startLen {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (e₀ : ℝ) (e : Fin M → ℝ) : List (Fin M) → ℝ
  | [] => e₀
  | c :: l => hA c + relayLength.go h e c l

private theorem startLen_append {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (e₀ : ℝ) (e : Fin M → ℝ) (l₁ l₂ : List (Fin M)) (c : Fin M) :
    startLen hA h e₀ e (l₁ ++ c :: l₂) = startLen hA h (hA c) (fun x => h x c) l₁ + relayLength.go h e c l₂ := by
  cases l₁ with
  | nil => simp [startLen]
  | cons a l =>
      simp only [List.cons_append, startLen]
      rw [go_append]
      ring

/-- The lists without repetition with entries in `s`. -/
private def Simple {M : ℕ} (s : Finset (Fin M)) (l : List (Fin M)) : Prop := l.Nodup ∧ ∀ c ∈ l, c ∈ s

private theorem finite_simple {M : ℕ} (s : Finset (Fin M)) : {l | Simple s l}.Finite := by
  have h1 : (Set.range fun l : {l : List (Fin M) // l.Nodup} => l.1).Finite := Set.finite_range _
  exact h1.subset fun l hl => ⟨⟨l, hl.1⟩, rfl⟩

private theorem simple_insert {M : ℕ} {s : Finset (Fin M)} {c : Fin M} {l : List (Fin M)} (hl : Simple (insert c s) l) :
    Simple s l ∨ ∃ l₁ l₂, l = l₁ ++ c :: l₂ ∧ Simple s l₁ ∧ Simple s l₂ := by
  by_cases hc : c ∈ l
  · right
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
    have h1 := List.nodup_middle.1 hl.1
    rw [List.nodup_cons] at h1
    have h2 := List.nodup_append.1 h1.2
    refine ⟨l₁, l₂, rfl, ⟨h2.1, fun d hd => ?_⟩, ⟨h2.2.1, fun d hd => ?_⟩⟩
    · have h3 := Finset.mem_insert.1 (hl.2 d (by simp [hd]))
      refine h3.resolve_left fun h => h1.1 ?_
      rw [← h]
      simp [hd]
    · have h3 := Finset.mem_insert.1 (hl.2 d (by simp [hd]))
      refine h3.resolve_left fun h => h1.1 ?_
      rw [← h]
      simp [hd]
  · left
    refine ⟨hl.1, fun d hd => (Finset.mem_insert.1 (hl.2 d hd)).resolve_left fun h => hc (h ▸ hd)⟩

/-! ## The relays one after the other -/

section Network

variable {C A B : Type u} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] {M : ℕ}

/-- The relays in `s` are chosen, `W` is their response. All chains through `s` have their sizes. -/
private structure Good (P : Fin M → C →L[ℂ] C) (κ : C →L⋆[ℂ] C) (S : C →L[ℂ] C) (G : A →L[ℂ] B) (X : A →L[ℂ] C) (Y : C →L[ℂ] B)
    (hG : ℝ) (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (τ : ℝ) (s : Finset (Fin M)) (χ : Fin M → C →L[ℂ] C)
    (W : C →L[ℂ] C) : Prop where
  relay : ∀ i ∈ s, P i ∘L χ i = χ i ∧ χ i ∘L P i = χ i ∧ ‖χ i‖ ≤ τ ∧ Dual κ (χ i) (χ i)
  dissipative : ∃ η > 0, ∀ i ∈ s, ∀ x, η * ‖P i x‖ ^ 2 ≤ (⟪x, χ i x⟫_ℂ).im
  response : ∀ e j, j = (∑ i ∈ s, χ i) (e + S j) ↔ j = W e
  dual : Dual κ W W
  blocks : ∀ i j, i ∉ s → j ∉ s → i ≠ j → ∀ l, Simple s l →
    HasLogVolume (P j ∘L (S + S ∘L W ∘L S) ∘L P i) (relayLength.go h (fun x => h x j) i l)
  source : ∀ i, i ∉ s → ∀ l, Simple s l → HasLogVolume (P i ∘L (X + S ∘L W ∘L X)) (startLen hA h (hA i) (fun x => h x i) l)
  receiver : ∀ i, i ∉ s → ∀ l, Simple s l → HasLogVolume ((Y + Y ∘L W ∘L S) ∘L P i) (relayLength.go h hB i l)
  total : ∀ l, Simple s l → HasLogVolume (G + Y ∘L W ∘L X) (startLen hA h hG hB l)
  relayed : ∀ l, Simple s l → l ≠ [] → HasLogVolume (Y ∘L W ∘L X) (startLen hA h hG hB l)

variable {P : Fin M → C →L[ℂ] C} {κ : C →L⋆[ℂ] C} {S : C →L[ℂ] C} {G : A →L[ℂ] B} {X : A →L[ℂ] C} {Y : C →L[ℂ] B}
  {hG : ℝ} {hA : Fin M → ℝ} {h : Fin M → Fin M → ℝ} {hB : Fin M → ℝ} {τ : ℝ}

/-- The coupling with the detours through the chosen relays radiates power. -/
private theorem Good.radiates {s : Finset (Fin M)} {χ : Fin M → C →L[ℂ] C} {W : C →L[ℂ] C} (hs : Good P κ S G X Y hG hA h hB τ s χ W)
    (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (x : C) : 0 ≤ (⟪x, (S + S ∘L W ∘L S) x⟫_ℂ).im := by
  have hflip : ∀ a b : C, (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := fun a b => by rw [← inner_conj_symm, Complex.conj_im]
  obtain ⟨y, hy⟩ : ∃ y, y = W (S x) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = S x + S y := ⟨_, rfl⟩
  have h1 : (S + S ∘L W ∘L S) x = E := by
    rw [hE, hy]
    rfl
  have h2 : y = (∑ i ∈ s, χ i) E := by
    have := (hs.response (S x) y).2 hy
    rwa [← hE] at this
  obtain ⟨η, hη, hd⟩ := hs.dissipative
  have h4 : 0 ≤ (⟪E, y⟫_ℂ).im := by
    rw [h2, ContinuousLinearMap.sum_apply, inner_sum, Complex.im_sum]
    exact Finset.sum_nonneg fun i hi => le_trans (by positivity) (hd i hi E)
  have h5 : (⟪x, E⟫_ℂ).im = (⟪x + y, S (x + y)⟫_ℂ).im + (⟪E, y⟫_ℂ).im := by
    rw [map_add, ← hE, inner_add_left, Complex.add_im, hflip E y]
    ring
  rw [h1, h5]
  exact add_nonneg (hrad _) h4

/-- The start: no relays. -/
private theorem good_empty (hvG : HasLogVolume G hG) (hvA : ∀ i, HasLogVolume (P i ∘L X) (hA i))
    (hvS : ∀ i j, i ≠ j → HasLogVolume (P j ∘L S ∘L P i) (h i j)) (hvB : ∀ i, HasLogVolume (Y ∘L P i) (hB i)) :
    Good P κ S G X Y hG hA h hB τ ∅ (fun _ => 0) 0 := by
  have hnil : ∀ l, Simple (∅ : Finset (Fin M)) l → l = [] := fun l hl =>
    List.eq_nil_iff_forall_not_mem.2 fun c hc => absurd (hl.2 c hc) (Finset.notMem_empty c)
  refine ⟨fun i hi => absurd hi (Finset.notMem_empty i), ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩, fun e j => by simp, ?_,
    fun i j _ _ hij l hl => ?_, fun i _ l hl => ?_, fun i _ l hl => ?_, fun l hl => ?_, fun l hl hne => absurd (hnil l hl) hne⟩
  · intro x y
    simp
  · rw [hnil l hl]
    simpa [relayLength.go] using hvS i j hij
  · rw [hnil l hl]
    simpa [startLen] using hvA i
  · rw [hnil l hl]
    simpa [relayLength.go] using hvB i
  · rw [hnil l hl]
    simpa [startLen] using hvG

/-- One more relay. -/
private theorem Good.step (hP : IsBlocks P) (hκ : IsConjugation κ) (hκP : ∀ i x, κ (P i x) = P i (κ x)) (hS : Dual κ S S)
    (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (hτ : 0 < τ) {s : Finset (Fin M)} {χ : Fin M → C →L[ℂ] C} {W : C →L[ℂ] C}
    (hs : Good P κ S G X Y hG hA h hB τ s χ W) (c : Fin M) (hc : c ∉ s) :
    ∃ χ' W', Good P κ S G X Y hG hA h hB τ (insert c s) χ' W' := by
  classical
  obtain ⟨S', hS'⟩ : ∃ S', S' = S + S ∘L W ∘L S := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = X + S ∘L W ∘L X := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y + Y ∘L W ∘L S := ⟨_, rfl⟩
  have hblocks := hs.blocks
  have hsource := hs.source
  have hreceiver := hs.receiver
  rw [← hS'] at hblocks
  rw [← hX'] at hsource
  rw [← hY'] at hreceiver
  have hS'd : Dual κ S' S' := by
    rw [hS']
    have h1 := (hS.comp (hs.dual.comp hS))
    have h2 := hS.add h1
    exact h2
  have hS'r : ∀ x, 0 ≤ (⟪x, S' x⟫_ℂ).im := fun x => by
    rw [hS']
    exact hs.radiates hrad x
  have hnil : Simple s [] := ⟨List.nodup_nil, by simp⟩
  -- the tasks
  let t1 : Fin M → Fin M → Task C := fun i j => ⟨C, C, P j ∘L S' ∘L P i, S' ∘L P i, P j ∘L S'⟩
  let t2 : Fin M → Task C := fun i => ⟨A, C, P i ∘L X', X', P i ∘L S'⟩
  let t3 : Fin M → Task C := fun i => ⟨C, B, Y' ∘L P i, S' ∘L P i, Y'⟩
  let t4 : Task C := ⟨A, B, G + Y ∘L W ∘L X, X', Y'⟩
  let t5 : Task C := ⟨A, B, Y ∘L W ∘L X, X', Y'⟩
  let L : Set (List (Fin M)) := {l | Simple s l}
  have hL : L.Finite := finite_simple s
  haveI : Finite L := hL
  let I1 := {a : (Fin M × Fin M) × L × L // a.1.1 ∉ insert c s ∧ a.1.2 ∉ insert c s ∧ a.1.1 ≠ a.1.2}
  let I2 := {a : Fin M × L × L // a.1 ∉ insert c s}
  let U : Set (Task C × ℝ × ℝ) :=
    (Set.range fun a : I1 => (t1 a.1.1.1 a.1.1.2, relayLength.go h (fun x => h x c) a.1.1.1 a.1.2.1, relayLength.go h (fun x => h x a.1.1.2) c a.1.2.2)) ∪
    (Set.range fun a : I2 => (t2 a.1.1, startLen hA h (hA c) (fun x => h x c) a.1.2.1, relayLength.go h (fun x => h x a.1.1) c a.1.2.2)) ∪
    (Set.range fun a : I2 => (t3 a.1.1, relayLength.go h (fun x => h x c) a.1.1 a.1.2.1, relayLength.go h hB c a.1.2.2)) ∪
    (Set.range fun a : L × L => (t4, startLen hA h (hA c) (fun x => h x c) a.1, relayLength.go h hB c a.2)) ∪
    (Set.range fun a : L × L => (t5, startLen hA h (hA c) (fun x => h x c) a.1, relayLength.go h hB c a.2))
  let U' : Set (Task C × ℝ) :=
    (Set.range fun a : I1 => (t1 a.1.1.1 a.1.1.2, relayLength.go h (fun x => h x a.1.1.2) a.1.1.1 a.1.2.1)) ∪
    (Set.range fun a : I2 => (t2 a.1.1, startLen hA h (hA a.1.1) (fun x => h x a.1.1) a.1.2.1)) ∪
    (Set.range fun a : I2 => (t3 a.1.1, relayLength.go h hB a.1.1 a.1.2.1)) ∪
    (Set.range fun a : L => (t4, startLen hA h hG hB a)) ∪
    (Set.range fun a : {l : L // l.1 ≠ []} => (t5, startLen hA h hG hB a.1))
  have hUf : U.Finite := (((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _))
  have hUf' : U'.Finite := (((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _))
  have hout : ∀ i, i ∉ insert c s → i ∉ s ∧ i ≠ c := fun i hi => ⟨fun h => hi (Finset.mem_insert_of_mem h), fun h => hi (h ▸ Finset.mem_insert_self c s)⟩
  have hUX : ∀ t ∈ U, HasLogVolume (P c ∘L t.1.X) t.2.1 := by
    rintro t ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hblocks _ c (hout _ a.2.1).1 hc (hout _ a.2.1).2 _ a.1.2.1.2
    · exact hsource c hc _ a.1.2.1.2
    · exact hblocks _ c (hout _ a.2).1 hc (hout _ a.2).2 _ a.1.2.1.2
    · exact hsource c hc _ a.1.2
    · exact hsource c hc _ a.1.2
  have hUY : ∀ t ∈ U, HasLogVolume (t.1.Y ∘L P c) t.2.2 := by
    rintro t ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hblocks c _ hc (hout _ a.2.2.1).1 (hout _ a.2.2.1).2.symm _ a.1.2.2.2
    · exact hblocks c _ hc (hout _ a.2).1 (hout _ a.2).2.symm _ a.1.2.2.2
    · exact hreceiver c hc _ a.1.2.2.2
    · exact hreceiver c hc _ a.2.2
    · exact hreceiver c hc _ a.2.2
  have hUD : ∀ t ∈ U', HasLogVolume t.1.D t.2 := by
    rintro t ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hblocks _ _ (hout _ a.2.1).1 (hout _ a.2.2.1).1 a.2.2.2 _ a.1.2.1.2
    · exact hsource _ (hout _ a.2).1 _ a.1.2.1.2
    · exact hreceiver _ (hout _ a.2).1 _ a.1.2.1.2
    · exact hs.total _ a.2
    · exact hs.relayed _ a.1.2 a.2
  have hidem : ∀ x, P c (P c x) = P c x := fun x => congrArg (fun R : C →L[ℂ] C => R x) (hP.idem c)
  have hsa : ∀ x y, ⟪P c x, y⟫_ℂ = ⟪x, P c y⟫_ℂ := fun x y => by
    have := ContinuousLinearMap.adjoint_inner_left (P c) y x
    rwa [hP.selfAdjoint c] at this
  obtain ⟨T, χc, hχ1, hχ2, hχ3, hTd, hχd, ⟨ηc, hηc, hdc⟩, hresp, hext, hpres⟩ := exists_step (P c) hidem hsa κ hκ (hκP c) X' (hsource c hc [] hnil).1
    S' hS'd hS'r τ hτ U hUf hUX hUY U' hUf' hUD
  obtain ⟨W', hW'⟩ : ∃ W', W' = W + (ContinuousLinearMap.id ℂ C + W ∘L S) ∘L T ∘L (ContinuousLinearMap.id ℂ C + S ∘L W) := ⟨_, rfl⟩
  have hWapp : ∀ e, W' e = W e + (T (e + S (W e)) + W (S (T (e + S (W e))))) := fun e => by
    rw [hW']
    rfl
  -- the new operators
  have hnS : S + S ∘L W' ∘L S = S' + S' ∘L T ∘L S' := by
    ext x
    rw [hS']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hWapp, map_add]
    abel
  have hnX : X + S ∘L W' ∘L X = X' + S' ∘L T ∘L X' := by
    ext x
    rw [hS', hX']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hWapp, map_add]
    abel
  have hnY : Y + Y ∘L W' ∘L S = Y' + Y' ∘L T ∘L S' := by
    ext x
    rw [hS', hY']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hWapp, map_add]
    abel
  have hnR : Y ∘L W' ∘L X = Y ∘L W ∘L X + Y' ∘L T ∘L X' := by
    ext x
    rw [hX', hY']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hWapp, map_add]
    abel
  have hnG : G + Y ∘L W' ∘L X = (G + Y ∘L W ∘L X) + Y' ∘L T ∘L X' := by
    rw [hnR]
    abel
  refine ⟨Function.update χ c χc, W', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Function.update_self]
      exact ⟨hχ1, hχ2, hχ3, hχd⟩
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hc)]
      exact hs.relay i hi
  · obtain ⟨η, hη, hd⟩ := hs.dissipative
    refine ⟨min η ηc, lt_min hη hηc, fun i hi x => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Function.update_self]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hdc x)
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hc)]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hd i hi x)
  · intro e j
    have hsum : ∑ i ∈ insert c s, Function.update χ c χc i = χc + ∑ i ∈ s, χ i := by
      rw [Finset.sum_insert hc, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hc)]
    rw [hsum, hWapp]
    have hS'app : ∀ x, S' x = S x + S (W (S x)) := fun x => by
      rw [hS']
      rfl
    constructor
    · intro hj
      obtain ⟨a, ha⟩ : ∃ a, a = χc (e + S j) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (∑ i ∈ s, χ i) (e + S j) := ⟨_, rfl⟩
      have hab : j = a + b := by
        rw [ha, hb]
        exact hj
      have h1 : b = W (e + S a) := by
        refine (hs.response _ _).1 ?_
        have h3 : e + S a + S b = e + S j := by
          rw [hab, map_add, add_assoc]
        rw [h3]
        exact hb
      have h2 : a = T (e + S (W e)) := by
        refine (hresp _ _).1 ?_
        have h3 : e + S j = e + S (W e) + S' a := by
          rw [hS'app, hab, h1]
          simp only [map_add]
          abel
        rw [← h3]
        exact ha
      rw [hab, h1, ← h2, map_add]
      abel
    · intro hj
      obtain ⟨a, ha⟩ : ∃ a, a = T (e + S (W e)) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = W (e + S a) := ⟨_, rfl⟩
      rw [← ha] at hj
      have hab : j = a + b := by
        rw [hj, hb, map_add]
        abel
      have h1 := (hs.response _ _).2 hb
      have h2 := (hresp _ _).2 ha
      have h3 : e + S (W e) + S' a = e + S j := by
        rw [hS'app, hab, hb]
        simp only [map_add]
        abel
      have h4 : e + S a + S b = e + S j := by
        rw [hab, map_add]
        abel
      rw [h3] at h2
      rw [h4] at h1
      rw [ContinuousLinearMap.add_apply, ← h1, ← h2]
      exact hab
  · intro x y
    have hW := hs.dual
    simp only [hWapp, map_add, inner_add_left, inner_add_right]
    have e3 : ⟪κ (T (S (W x))), y⟫_ℂ = ⟪κ x, W (S (T y))⟫_ℂ := (hTd.comp (hS.comp hW)) x y
    have e4 : ⟪κ (W (S (T x))), y⟫_ℂ = ⟪κ x, T (S (W y))⟫_ℂ := (hW.comp (hS.comp hTd)) x y
    have e5 : ⟪κ (W (S (T (S (W x))))), y⟫_ℂ = ⟪κ x, W (S (T (S (W y))))⟫_ℂ := (hW.comp (hS.comp (hTd.comp (hS.comp hW)))) x y
    rw [hW x y, hTd x y, e3, e4, e5]
    ring
  · intro i j hi hj hij l hl
    rw [hnS]
    have h1 : P j ∘L (S' + S' ∘L T ∘L S') ∘L P i = (t1 i j).out T := by
      ext x
      change P j (S' (P i x) + S' (T (S' (P i x)))) = P j (S' (P i x)) + P j (S' (T (S' (P i x))))
      rw [map_add]
    rw [h1]
    rcases simple_insert hl with hl | ⟨l₁, l₂, rfl, h2, h3⟩
    · exact hpres _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨((i, j), ⟨l, hl⟩, ⟨[], hnil⟩), hi, hj, hij⟩, rfl⟩))))
    · rw [go_append]
      exact hext _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨((i, j), ⟨l₁, h2⟩, ⟨l₂, h3⟩), hi, hj, hij⟩, rfl⟩))))
  · intro i hi l hl
    rw [hnX]
    have h1 : P i ∘L (X' + S' ∘L T ∘L X') = (t2 i).out T := by
      ext x
      change P i (X' x + S' (T (X' x))) = P i (X' x) + P i (S' (T (X' x)))
      rw [map_add]
    rw [h1]
    rcases simple_insert hl with hl | ⟨l₁, l₂, rfl, h2, h3⟩
    · exact hpres _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨(i, ⟨l, hl⟩, ⟨[], hnil⟩), hi⟩, rfl⟩))))
    · rw [startLen_append]
      exact hext _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨(i, ⟨l₁, h2⟩, ⟨l₂, h3⟩), hi⟩, rfl⟩))))
  · intro i hi l hl
    rw [hnY]
    have h1 : (Y' + Y' ∘L T ∘L S') ∘L P i = (t3 i).out T := rfl
    rw [h1]
    rcases simple_insert hl with hl | ⟨l₁, l₂, rfl, h2, h3⟩
    · exact hpres _ (Or.inl (Or.inl (Or.inr ⟨⟨(i, ⟨l, hl⟩, ⟨[], hnil⟩), hi⟩, rfl⟩)))
    · rw [go_append]
      exact hext _ (Or.inl (Or.inl (Or.inr ⟨⟨(i, ⟨l₁, h2⟩, ⟨l₂, h3⟩), hi⟩, rfl⟩)))
  · intro l hl
    rw [hnG]
    rcases simple_insert hl with hl | ⟨l₁, l₂, rfl, h2, h3⟩
    · exact hpres _ (Or.inl (Or.inr ⟨⟨l, hl⟩, rfl⟩))
    · rw [startLen_append]
      exact hext _ (Or.inl (Or.inr ⟨(⟨l₁, h2⟩, ⟨l₂, h3⟩), rfl⟩))
  · intro l hl hne
    rw [hnR]
    rcases simple_insert hl with hl | ⟨l₁, l₂, rfl, h2, h3⟩
    · exact hpres _ (Or.inr ⟨⟨⟨l, hl⟩, hne⟩, rfl⟩)
    · rw [startLen_append]
      exact hext _ (Or.inr ⟨(⟨l₁, h2⟩, ⟨l₂, h3⟩), rfl⟩)

end Network

theorem exists_relay_family {C A B : Type u} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {M : ℕ} (P : Fin M → C →L[ℂ] C) (hP : IsBlocks P) (κ : C →L⋆[ℂ] C) (hκ : IsConjugation κ) (hκP : ∀ i x, κ (P i x) = P i (κ x))
    (S : C →L[ℂ] C) (hS : PassiveRelay.Reciprocal κ S) (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (G : A →L[ℂ] B) (X : A →L[ℂ] C) (Y : C →L[ℂ] B)
    (hG : ℝ) (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) (hG0 : 0 < hG) (hA0 : ∀ i, 0 < hA i)
    (h0 : ∀ i j, i ≠ j → 0 < h i j) (hB0 : ∀ i, 0 < hB i) (hvG : HasLogVolume G hG) (hvA : ∀ i, HasLogVolume (P i ∘L X) (hA i))
    (hvS : ∀ i j, i ≠ j → HasLogVolume (P j ∘L S ∘L P i) (h i j)) (hvB : ∀ i, HasLogVolume (Y ∘L P i) (hB i)) (τ : ℝ) (hτ : 0 < τ) :
    ∃ χ : Fin M → C →L[ℂ] C, (∀ i, P i ∘L χ i = χ i ∧ χ i ∘L P i = χ i ∧ ‖χ i‖ ≤ τ ∧ PassiveRelay.Reciprocal κ (χ i)) ∧
      (∃ η > 0, ∀ i x, η * ‖P i x‖ ^ 2 ≤ (⟪x, χ i x⟫_ℂ).im) ∧
      let W := Ring.inverse (Ring.inverse (∑ i, χ i) - S)
      HasLogVolume (G + Y ∘L W ∘L X) hG ∧
      ∀ l : List (Fin M), l.Nodup → l ≠ [] →
        HasLogVolume (G + Y ∘L W ∘L X) (relayLength hA h hB l) ∧ HasLogVolume (Y ∘L W ∘L X) (relayLength hA h hB l) := by
  classical
  have hSd : Dual κ S S := (reciprocal_iff hκ S).1 hS
  have hall : ∀ s : Finset (Fin M), ∃ χ W, Good P κ S G X Y hG hA h hB τ s χ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, _, good_empty hvG hvA hvS hvB⟩
    | insert c s hc ih =>
        obtain ⟨χ, W, hs⟩ := ih
        exact hs.step hP hκ hκP hSd hrad hτ c hc
  obtain ⟨χ, W, hs⟩ := hall Finset.univ
  obtain ⟨η, hη, hd⟩ := hs.dissipative
  have hsimple : ∀ l : List (Fin M), l.Nodup → Simple Finset.univ l := fun l hl => ⟨hl, fun c _ => Finset.mem_univ c⟩
  have hdiss : ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, (∑ i, χ i) x⟫_ℂ).im := by
    intro x
    rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.im_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi => hd i hi x)
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ⟪x, x⟫_ℂ = ∑ i, ((‖P i x‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : x = ∑ i, P i x := by
        have := congrArg (fun R : C →L[ℂ] C => R x) hP.sum_eq
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply] at this
        exact this.symm
      conv_lhs => rw [h2, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h2]
      have h3 := ContinuousLinearMap.adjoint_inner_left (P i) (P i x) x
      have h4 : P i (P i x) = P i x := congrArg (fun R : C →L[ℂ] C => R x) (hP.idem i)
      rw [hP.selfAdjoint i, h4] at h3
      rw [← h3, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h5 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖P i x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← h1, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    exact Complex.ofReal_injective h5
  have hWeq : Ring.inverse (Ring.inverse (∑ i, χ i) - S) = W := by
    obtain ⟨_, _, _, h1⟩ := isUnit_scattering (∑ i, χ i) S ‖∑ i, χ i‖ η hη hdiss le_rfl hrad
    ext e
    exact (hs.response e _).1 ((h1 e _).2 rfl)
  have hlen : ∀ l : List (Fin M), l ≠ [] → startLen hA h hG hB l = relayLength hA h hB l := by
    intro l hl
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => rfl
  refine ⟨χ, fun i => ?_, ⟨η, hη, fun i x => hd i (Finset.mem_univ i) x⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs.relay i (Finset.mem_univ i)
    exact ⟨h1, h2, h3, (reciprocal_iff hκ _).2 h4⟩
  · intro W₀
    have hW₀ : W₀ = W := hWeq
    rw [hW₀]
    refine ⟨hs.total [] (hsimple [] List.nodup_nil), fun l hl hne => ?_⟩
    rw [← hlen l hne]
    exact ⟨hs.total l (hsimple l hl), hs.relayed l (hsimple l hl) hne⟩

end MaxwellCapacity
