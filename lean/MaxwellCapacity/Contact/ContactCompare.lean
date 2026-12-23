/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ColumnTile
public import MaxwellCapacity.Contact.GridSplit
public import MaxwellCapacity.Contact.TileIntegral

/-! Two pairs of bodies near contact with the same determinant of the second derivatives count the same. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

private theorem continuous_quad (M : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (quad M) := by
  unfold quad
  fun_prop

private theorem quad_nonneg_of_posDef {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ}
    (h : NearContact A B f q F Q) (x : Plane) : 0 ≤ quad (F + Q) x := by
  obtain ⟨c, hc, hx⟩ := h.posDef
  exact (by positivity : 0 ≤ c * ‖x‖ ^ 2).trans (hx x)

/-- A function that decreases for positive arguments is measurable along a positive gap. -/
private theorem measurable_gap (T : ℝ → ℝ≥0∞) (hT : AntitoneOn T (Set.Ioi 0)) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : ∀ x, 0 ≤ quad H x) (v : ℝ) (hv : 0 < v) : Measurable fun x : Plane => T (v + quad H x / 2) := by
  classical
  have h1 : Antitone fun s : ℝ => if 0 < s then T s else ⊤ := by
    intro s s' hs
    by_cases h0 : 0 < s
    · have h0' : 0 < s' := h0.trans_le hs
      simp only [h0, h0', if_true]
      exact hT h0 h0' hs
    · simp only [h0, if_false]
      exact le_top
  have h2 : Measurable fun x : Plane => v + quad H x / 2 := by
    have := (continuous_quad H).measurable
    fun_prop
  have h3 := h1.measurable.comp h2
  have h4 : (fun x : Plane => T (v + quad H x / 2)) = (fun s : ℝ => if 0 < s then T s else ⊤) ∘ fun x : Plane => v + quad H x / 2 := by
    funext x
    have h5 : 0 < v + quad H x / 2 := by linarith [hH x]
    simp only [Function.comp_apply, h5, if_true]
  rw [h4]
  exact h3

/-- The two sums over the columns, compared through the integrals of the same tile. -/
private theorem compare_sums {C₀ : ℝ≥0} {n : Set Space3 → Set Space3 → ℝ≥0∞} (hn : IsCounting C₀ n) (H H' : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : ∀ x, 0 ≤ quad H x) (hH' : ∀ x, 0 ≤ quad H' x) (L : Plane →L[ℝ] Plane) (hdet : |L.det| = 1)
    (hL : ∀ x, quad H' (L x) ≤ quad H x) (l D : ℝ) (hl : 0 < l) (N N' : ℕ) (hN : 2 * ‖L‖ * (N * l) < N' * l) (u v : ℝ) (hu : 0 < u)
    (huv : u ≤ v) (w : Fin (2 * N) × Fin (2 * N) → ℝ≥0∞) (w' : Fin (2 * N') × Fin (2 * N') → ℝ≥0∞) (X : ℝ≥0∞)
    (h1 : ∀ k, ∀ x ∈ gridSquare N l k, w k ≤ tile n l D (v + quad H x / 2) + X)
    (h2 : ∀ k, ∀ x ∈ gridSquare N' l k, tile n l D (u + quad H' x / 2) ≤ w' k) :
    ENNReal.ofReal (l ^ 2) * ∑ k, w k ≤ ENNReal.ofReal (l ^ 2) * ∑ k, w' k + X * ENNReal.ofReal ((2 * (N * l)) ^ 2) := by
  have hT := hn.tile_antitoneOn l D
  have hNl : 0 ≤ N * l := by positivity
  have hm1 := measurable_gap (tile n l D) hT H hH v (hu.trans_le huv)
  have hm2 := measurable_gap (tile n l D) hT H' hH' u hu
  refine (sum_mul_le_lintegral N l hl w _ (hm1.add_const X) h1).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, volume_bigSquare _ hNl]
  refine add_le_add ?_ le_rfl
  exact (lintegral_gap_le (tile n l D) hT H H' hH' L hdet hL u v hu huv _ _ hNl hN).trans (lintegral_le_sum_mul N' l hl w' _ hm2 h2)

/-- The four inequalities together. -/
private theorem combine (g lam ε x y z : ℝ) (hg : 0 < g) (hlam : 0 < lam) (hε : 0 < ε) (s s' a a' : ℝ≥0∞)
    (h1 : ENNReal.ofReal (lam ^ 2 * g) * s ≤ ENNReal.ofReal (lam ^ 2 * g) * s' + ENNReal.ofReal x) (hx : x ≤ lam ^ 2 * (ε / 4))
    (h2 : a ≤ s + ENNReal.ofReal y) (hy : g * y ≤ ε / 4) (h3 : s' ≤ a' + ENNReal.ofReal z) (hz : g * z ≤ ε / 4) :
    ENNReal.ofReal g * a ≤ ENNReal.ofReal g * a' + ENNReal.ofReal ε := by
  have hk : ∀ b : ℝ≥0∞, ENNReal.ofReal g * b = ENNReal.ofReal (1 / lam ^ 2) * (ENNReal.ofReal (lam ^ 2 * g) * b) := by
    intro b
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have h4 : ENNReal.ofReal g * s ≤ ENNReal.ofReal g * s' + ENNReal.ofReal (ε / 4) := by
    rw [hk s, hk s']
    refine (mul_le_mul_right h1 _).trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hx
  have h5 : ENNReal.ofReal g * a ≤ ENNReal.ofReal g * s + ENNReal.ofReal (ε / 4) := by
    refine (mul_le_mul_right h2 _).trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul hg.le]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hy)
  have h6 : ENNReal.ofReal g * s' ≤ ENNReal.ofReal g * a' + ENNReal.ofReal (ε / 4) := by
    refine (mul_le_mul_right h3 _).trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul hg.le]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hz)
  calc ENNReal.ofReal g * a ≤ ((ENNReal.ofReal g * a' + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 4) :=
        h5.trans (add_le_add (h4.trans (add_le_add h6 le_rfl)) le_rfl)
    _ = ENNReal.ofReal g * a' + ENNReal.ofReal (ε / 4 + ε / 4 + ε / 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-- The numbers of squares: `R ≤ N lam ≤ R + 1`. -/
private theorem exists_number (R lam : ℝ) (hR : 0 < R) (hlam : 0 < lam) (hlam1 : lam ≤ 1) : ∃ N : ℕ, R ≤ N * lam ∧ N * lam ≤ R + 1 := by
  refine ⟨⌈R / lam⌉₊, ?_, ?_⟩
  · exact (div_le_iff₀ hlam).1 (Nat.le_ceil _)
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ R / lam by positivity)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hlam.le
    have h3 : (R / lam + 1) * lam = R + lam := by field_simp
    linarith

set_option maxHeartbeats 1000000 in
-- many numbers are chosen one after the other
theorem contact_compare {A B : Set Space3} {f q : Plane → ℝ} {F Q : Matrix (Fin 2) (Fin 2) ℝ} (h : NearContact A B f q F Q)
    {A' B' : Set Space3} {f' q' : Plane → ℝ} {F' Q' : Matrix (Fin 2) (Fin 2) ℝ} (h' : NearContact A' B' f' q' F' Q')
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (L : Plane →L[ℝ] Plane) (hdet : |L.det| = 1)
    (hL : ∀ x, quad (F' + Q') (L x) ≤ quad (F + Q) x) (C₀ : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ → ∀ n : Set Space3 → Set Space3 → ℝ≥0∞, IsCounting C₀ n →
      ENNReal.ofReal g * n A (raised B g) ≤ ENNReal.ofReal g * n A' (raised B' (θ * g)) + ENNReal.ofReal ε := by
  obtain ⟨Ds, hDs, hcol⟩ := h.column_bounds
  obtain ⟨Ds', hDs', hcol'⟩ := h'.column_bounds
  obtain ⟨Kc, hKc, hcol⟩ := hcol (min Ds Ds') (lt_min hDs hDs') (min_le_left _ _)
  obtain ⟨Kc', hKc', hcol'⟩ := hcol' (min Ds Ds') (lt_min hDs hDs') (min_le_right _ _)
  obtain ⟨Ks, hKs, hsplit⟩ := h.grid_split
  obtain ⟨Ks', hKs', hsplit'⟩ := h'.grid_split
  -- the numbers
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - θ) / (1 + θ) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (by linarith) (by linarith)
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by linarith)]
    linarith
  have hηθ : (1 + η) * θ = 1 - η := by
    rw [hη]
    field_simp
    ring
  have hc : (0 : ℝ) ≤ C₀ := C₀.2
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + 8 * Ks * C₀ / ε := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    have : 0 ≤ 8 * Ks * C₀ / ε := by positivity
    linarith
  have hRK : Ks * C₀ ≤ ε / 8 * R ^ 2 := by
    have h1 : 8 * Ks * C₀ / ε ≤ R := by linarith
    have h2 : 8 * Ks * C₀ ≤ R * ε := (div_le_iff₀ hε).1 h1
    have h3 : R ≤ R ^ 2 := by nlinarith
    nlinarith
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = 2 * ‖L‖ * (R + 1) + 1 := ⟨_, rfl⟩
  have hRs1 : 1 ≤ Rs := by
    rw [hRs]
    have : 0 ≤ 2 * ‖L‖ * (R + 1) := by positivity
    linarith
  have hsθ : 0 < √θ := Real.sqrt_pos.2 hθ
  have hsθ1 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ1.le
  obtain ⟨lam₀, hlam₀, hcol⟩ := hcol η hη0 hη1 (R + 1) (by linarith)
  obtain ⟨lam₁, hlam₁, hcol'⟩ := hcol' η hη0 hη1 ((Rs + 1) / √θ) (by
    rw [le_div_iff₀ hsθ]
    linarith)
  obtain ⟨lam, hlam, hlam1, hlamA, hlamB⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ lam < lam₀ ∧ lam / √θ < lam₁ := by
    have h1 : 0 < min 1 (min lam₀ (lam₁ * √θ)) := lt_min one_pos (lt_min hlam₀ (by positivity))
    refine ⟨min 1 (min lam₀ (lam₁ * √θ)) / 2, by linarith, ?_, ?_, ?_⟩
    · linarith [min_le_left 1 (min lam₀ (lam₁ * √θ))]
    · linarith [(min_le_right 1 (min lam₀ (lam₁ * √θ))).trans (min_le_left _ _)]
    · rw [div_lt_iff₀ hsθ]
      linarith [(min_le_right 1 (min lam₀ (lam₁ * √θ))).trans (min_le_right _ _)]
  have hlam' : 0 < lam / √θ := by positivity
  obtain ⟨N, hN1, hN2⟩ := exists_number R lam (by linarith) hlam hlam1
  obtain ⟨N', hN'1, hN'2⟩ := exists_number Rs lam (by linarith) hlam hlam1
  have hNdiv : (N' : ℝ) * (lam / √θ) = N' * lam / √θ := by ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * θ / (16 * (C₀ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδC : δ * C₀ ≤ ε * θ / 16 := by
    have h1 : δ * (C₀ + 1) = ε * θ / 16 := by
      rw [hδ]
      field_simp
    linarith
  obtain ⟨g₁, hg₁, hsplit⟩ := hsplit N lam hlam (hR1.trans hN1) δ hδ0
  obtain ⟨g₂, hg₂, hsplit'⟩ := hsplit' N' (lam / √θ) hlam' (by
    rw [hNdiv, le_div_iff₀ hsθ]
    linarith) δ hδ0
  obtain ⟨g₃, hg₃, hcol⟩ := hcol lam hlam hlamA
  obtain ⟨g₄, hg₄, hcol'⟩ := hcol' (lam / √θ) hlam' hlamB
  obtain ⟨g₅, hg₅, hg₅'⟩ : ∃ g₅ : ℝ, 0 < g₅ ∧ ∀ g, 0 < g → g < g₅ → Kc * C₀ * (4 * (R + 1) ^ 2 * g) ≤ lam ^ 2 * (ε / 4) := by
    refine ⟨lam ^ 2 * (ε / 4) / (Kc * C₀ * (4 * (R + 1) ^ 2) + 1), by positivity, fun g hg hlt => ?_⟩
    have h1 := (lt_div_iff₀ (by positivity)).1 hlt
    nlinarith
  refine ⟨min (min g₁ g₂) (min g₃ (min g₄ g₅)), lt_min (lt_min hg₁ hg₂) (lt_min hg₃ (lt_min hg₄ hg₅)), fun g hg hlt n hn => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlt1, hlt2⟩, hlt3, hlt4, hlt5⟩ := hlt
  have hθg : 0 < θ * g := by positivity
  have hθg' : θ * g < g := by nlinarith
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hl' : lam / √θ * √(θ * g) = lam * √g := by
    rw [Real.sqrt_mul hθ.le]
    field_simp
  have hl2 : (lam * √g) ^ 2 = lam ^ 2 * g := by rw [mul_pow, Real.sq_sqrt hg.le]
  -- the six inequalities
  have h1 := (hsplit g hg hlt1 C₀ n hn).1
  have h2 := (hsplit' (θ * g) hθg (hθg'.trans hlt2) C₀ n hn).2
  have h3 := fun k x hx => (hcol g hg hlt3 N hN2 C₀ n hn k x hx).1
  have h4 := fun k x hx => (hcol' (θ * g) hθg (hθg'.trans hlt4) N' (by
    rw [hNdiv]
    exact div_le_div_of_nonneg_right hN'2 hsθ.le) C₀ n hn k x hx).2
  simp only [hl'] at h2 h4
  have h5 := compare_sums hn (F + Q) (F' + Q') (quad_nonneg_of_posDef h) (quad_nonneg_of_posDef h') L hdet hL (lam * √g) (min Ds Ds')
    (by positivity) N N' (by
      have h6 : 2 * ‖L‖ * (N * lam) ≤ 2 * ‖L‖ * (R + 1) := mul_le_mul_of_nonneg_left hN2 (by positivity)
      have h7 : 2 * ‖L‖ * (N * lam) < N' * lam := by linarith
      nlinarith) ((1 + η) * (θ * g)) ((1 - η) * g) (by positivity) (le_of_eq (by rw [← hηθ]; ring)) _ _ _ h3 h4
  have hC : (C₀ : ℝ≥0∞) = ENNReal.ofReal C₀ := ENNReal.ofReal_coe_nnreal.symm
  rw [hC, ← ENNReal.ofReal_mul' hc] at h1 h2
  rw [hC, ← ENNReal.ofReal_mul' hc, ← ENNReal.ofReal_mul' (sq_nonneg _), hl2] at h5
  refine combine g lam ε _ _ _ hg hlam hε _ _ _ _ h5 ?_ h1 ?_ h2 ?_
  · refine le_trans ?_ (hg₅' g hg hlt5)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : (2 * (N * (lam * √g))) ^ 2 = 4 * (N * lam) ^ 2 * g := by
      rw [show (2 * (N * (lam * √g))) ^ 2 = 4 * (N * lam) ^ 2 * √g ^ 2 by ring, Real.sq_sqrt hg.le]
    rw [h6]
    have h7 : (N * lam) ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    nlinarith
  · have h6 : g * ((Ks / (N * lam) ^ 2 + δ) / g * C₀) = Ks * C₀ / (N * lam) ^ 2 + δ * C₀ := by field_simp
    rw [h6]
    have h7 : R ^ 2 ≤ (N * lam) ^ 2 := pow_le_pow_left₀ (by linarith) hN1 2
    have h8 : Ks * C₀ / (N * lam) ^ 2 ≤ ε / 8 := by
      rw [div_le_iff₀ (by nlinarith)]
      exact hRK.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    nlinarith
  · have h6 : g * (δ / (θ * g) * C₀) = δ * C₀ / θ := by field_simp
    rw [h6, div_le_iff₀ hθ]
    nlinarith

end MaxwellCapacity
