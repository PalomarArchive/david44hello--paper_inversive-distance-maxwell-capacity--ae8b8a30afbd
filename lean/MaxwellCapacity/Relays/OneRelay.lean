/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.LogVolume

/-! One passive reciprocal relay that serves finitely many pairs of legs at the same time. -/

@[expose] public section

open Filter Topology Module InnerProductSpace
open scoped InnerProductSpace BigOperators

namespace MaxwellCapacity

/-- A positive singular-number product admits a pair of orthonormal frames
whose determinant is strictly larger than half the product. -/
private lemma relay_exists_half_frame
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) (n : ℕ)
    (hprod : 0 < ∏ j ∈ Finset.range n, snum K j) :
    ∃ (a : Fin n → E) (f : Fin n → F),
      Orthonormal ℂ a ∧ Orthonormal ℂ f ∧
      (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum K j) <
        ‖(frameMatrix K f a).det‖ := by
  classical
  let s : Set ℝ :=
    {r | ∃ (a : Fin n → E) (f : Fin n → F),
      Orthonormal ℂ a ∧ Orthonormal ℂ f ∧
      r = ‖(frameMatrix K f a).det‖}
  have hsSup : sSup s = ∏ j ∈ Finset.range n, snum K j := by
    change frameDet K n = _
    exact (prod_snum_eq_frameDet K n).symm
  have hs : s.Nonempty := by
    by_contra h
    have hs0 : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz : sSup s = 0 := by
      rw [hs0]
      exact Real.sSup_empty
    have hprod0 : (∏ j ∈ Finset.range n, snum K j) = 0 :=
      hsSup.symm.trans hz
    linarith
  have hhalf :
      (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum K j) < sSup s := by
    rw [hsSup]
    linarith
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hs hhalf
  rcases hr with ⟨a, f, ha, hf, hr⟩
  refine ⟨a, f, ha, hf, ?_⟩
  rw [hr] at hlt
  exact hlt

/-- A nonsingular frame matrix forces independence of the image vectors. -/
private lemma relay_linearIndependent_images
    {E C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (K : E →L[ℂ] C) {n : ℕ}
    (a : Fin n → E) (b : Fin n → C)
    (hdet : (frameMatrix K b a).det ≠ 0) :
    LinearIndependent ℂ (fun j => K (a j)) := by
  let L : C →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun w i => ⟪b i, w⟫_ℂ
      map_add' := by
        intro x y
        funext i
        simp only [inner_add_right, Pi.add_apply]
      map_smul' := by
        intro z x
        funext i
        simp only [inner_smul_right, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  apply LinearIndependent.of_comp L
  change LinearIndependent ℂ (frameMatrix K b a).col
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

/-- An independent finite family admits an orthonormal frame giving exact
inner-product expansions of all its vectors. -/
private lemma relay_exists_orthonormal_expansion
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    {n : ℕ} (w : Fin n → C) (hw : LinearIndependent ℂ w) :
    ∃ u : Fin n → C, Orthonormal ℂ u ∧
      ∀ j, w j = ∑ k : Fin n, ⟪u k, w j⟫_ℂ • u k := by
  classical
  let V : Submodule ℂ C := Submodule.span ℂ (Set.range w)
  let b : Module.Basis (Fin n) ℂ V := Module.Basis.span hw
  letI : FiniteDimensional ℂ V := Module.Finite.of_basis b
  have hdim : Module.finrank ℂ V = Fintype.card (Fin n) :=
    Module.finrank_eq_card_basis b
  let o : OrthonormalBasis (Fin n) ℂ V := by
    first
    | exact gramSchmidtOrthonormalBasis hdim (fun j => b j)
    | exact gramSchmidtOrthonormalBasis ℂ hdim (fun j => b j)
  have ho : Orthonormal ℂ (fun k => ((o k : V) : C)) := by
    constructor
    · intro k
      exact o.orthonormal.1 k
    · intro i j hij
      exact o.orthonormal.2 hij
  refine ⟨(fun k => ((o k : V) : C)), ho, ?_⟩
  intro j
  let x : V := ⟨w j, Submodule.subset_span (Set.mem_range_self j)⟩
  change V.subtype x =
    ∑ k : Fin n, ⟪o k, x⟫_ℂ • V.subtype (o k)
  simpa only [map_sum, map_smul] using
    (congrArg (fun y : V => V.subtype y) (o.sum_repr' x)).symm

/-- Taking the adjoint conjugate-transposes the frame matrix. -/
private lemma relay_frameMatrix_adjoint
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) {n : ℕ}
    (a : Fin n → E) (f : Fin n → F) :
    frameMatrix K.adjoint a f = (frameMatrix K f a).conjTranspose := by
  apply Matrix.ext
  intro i j
  change ⟪a i, K.adjoint (f j)⟫_ℂ = star ⟪f j, K (a i)⟫_ℂ
  calc
    ⟪a i, K.adjoint (f j)⟫_ℂ =
        star ⟪K.adjoint (f j), a i⟫_ℂ := by
      exact (inner_conj_symm _ _).symm
    _ = star ⟪f j, K (a i)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint frame matrices have the same determinant modulus. -/
private lemma relay_norm_det_frameMatrix_adjoint
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) {n : ℕ}
    (a : Fin n → E) (f : Fin n → F) :
    ‖(frameMatrix K.adjoint a f).det‖ =
      ‖(frameMatrix K f a).det‖ := by
  rw [relay_frameMatrix_adjoint]
  simp

/-- The change-of-frame matrix between two orthonormal families has
determinant of modulus at most one. -/
private lemma relay_frameMatrix_id_det_le_one
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [CompleteSpace C] {n : ℕ}
    (u v : Fin n → C)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖(frameMatrix (ContinuousLinearMap.id ℂ C) u v).det‖ ≤ 1 := by
  have hI : ‖ContinuousLinearMap.id ℂ C‖ ≤ (1 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  have hprod : ∀ m : ℕ,
      (∏ j ∈ Finset.range m,
        snum (ContinuousLinearMap.id ℂ C) j) ≤ (1 : ℝ) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m hm =>
        rw [Finset.prod_range_succ]
        calc
          (∏ j ∈ Finset.range m, snum (ContinuousLinearMap.id ℂ C) j) *
              snum (ContinuousLinearMap.id ℂ C) m ≤
              1 * snum (ContinuousLinearMap.id ℂ C) m :=
            mul_le_mul_of_nonneg_right hm
              (snum_nonneg (ContinuousLinearMap.id ℂ C) m)
          _ ≤ 1 := by
            simpa only [one_mul] using
              (snum_le_norm (ContinuousLinearMap.id ℂ C) m).trans hI
  exact (norm_det_frameMatrix_le
    (ContinuousLinearMap.id ℂ C) hu hv).trans (hprod n)

/-- Replacing a test frame by an orthonormal frame spanning the images
cannot decrease the determinant modulus. -/
private lemma relay_frameMatrix_det_le_of_expansion
    {E C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (K : E →L[ℂ] C) {n : ℕ}
    (a : Fin n → E) (b u : Fin n → C)
    (hb : Orthonormal ℂ b) (hu : Orthonormal ℂ u)
    (hexp : ∀ j, K (a j) =
      ∑ k : Fin n, ⟪u k, K (a j)⟫_ℂ • u k) :
    ‖(frameMatrix K b a).det‖ ≤ ‖(frameMatrix K u a).det‖ := by
  have hmatrix :
      frameMatrix K b a =
        frameMatrix (ContinuousLinearMap.id ℂ C) b u *
          frameMatrix K u a := by
    apply Matrix.ext
    intro i j
    change ⟪b i, K (a j)⟫_ℂ =
      ∑ k : Fin n, ⟪b i, u k⟫_ℂ * ⟪u k, K (a j)⟫_ℂ
    calc
      ⟪b i, K (a j)⟫_ℂ =
          ⟪b i, ∑ k : Fin n, ⟪u k, K (a j)⟫_ℂ • u k⟫_ℂ :=
        congrArg (fun w : C => ⟪b i, w⟫_ℂ) (hexp j)
      _ = ∑ k : Fin n, ⟪b i, u k⟫_ℂ * ⟪u k, K (a j)⟫_ℂ := by
        simp only [inner_sum, inner_smul_right]
        apply Finset.sum_congr rfl
        intro k hk
        exact mul_comm _ _
  calc
    ‖(frameMatrix K b a).det‖ =
        ‖(frameMatrix (ContinuousLinearMap.id ℂ C) b u).det‖ *
          ‖(frameMatrix K u a).det‖ := by
      rw [hmatrix, Matrix.det_mul, norm_mul]
    _ ≤ 1 * ‖(frameMatrix K u a).det‖ :=
      mul_le_mul_of_nonneg_right
        (relay_frameMatrix_id_det_le_one b u hb hu) (norm_nonneg _)
    _ = ‖(frameMatrix K u a).det‖ := one_mul _

/-- Expanding the input images gives the right matrix factor. -/
private lemma relay_frameMatrix_comp_right_of_expansion
    {E F C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (X : E →L[ℂ] C) (L : C →L[ℂ] F) {n : ℕ}
    (a : Fin n → E) (f : Fin n → F) (u : Fin n → C)
    (hexp : ∀ j, X (a j) =
      ∑ k : Fin n, ⟪u k, X (a j)⟫_ℂ • u k) :
    frameMatrix (L ∘L X) f a =
      frameMatrix L f u * frameMatrix X u a := by
  apply Matrix.ext
  intro i j
  change ⟪f i, L (X (a j))⟫_ℂ =
    ∑ k : Fin n, ⟪f i, L (u k)⟫_ℂ * ⟪u k, X (a j)⟫_ℂ
  calc
    ⟪f i, L (X (a j))⟫_ℂ =
        ⟪f i, L (∑ k : Fin n, ⟪u k, X (a j)⟫_ℂ • u k)⟫_ℂ :=
      congrArg (fun w : C => ⟪f i, L w⟫_ℂ) (hexp j)
    _ = ∑ k : Fin n, ⟪f i, L (u k)⟫_ℂ * ⟪u k, X (a j)⟫_ℂ := by
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      apply Finset.sum_congr rfl
      intro k hk
      exact mul_comm _ _

/-- Expanding the adjoint output images gives the left matrix factor. -/
private lemma relay_frameMatrix_comp_left_of_expansion
    {F C : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (Y : C →L[ℂ] F) (T : C →L[ℂ] C) {n : ℕ}
    (f : Fin n → F) (u v : Fin n → C)
    (hexp : ∀ i, Y.adjoint (f i) =
      ∑ k : Fin n, ⟪v k, Y.adjoint (f i)⟫_ℂ • v k) :
    frameMatrix (Y ∘L T) f u =
      frameMatrix Y f v * PassiveRelay.compression u v T := by
  apply Matrix.ext
  intro i j
  change ⟪f i, Y (T (u j))⟫_ℂ =
    ∑ k : Fin n, ⟪f i, Y (v k)⟫_ℂ * ⟪v k, T (u j)⟫_ℂ
  calc
    ⟪f i, Y (T (u j))⟫_ℂ =
        ⟪Y.adjoint (f i), T (u j)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪∑ k : Fin n, ⟪v k, Y.adjoint (f i)⟫_ℂ • v k,
        T (u j)⟫_ℂ :=
      congrArg (fun w : C => ⟪w, T (u j)⟫_ℂ) (hexp i)
    _ = ∑ k : Fin n, ⟪f i, Y (v k)⟫_ℂ * ⟪v k, T (u j)⟫_ℂ := by
      simp only [sum_inner, inner_smul_left, inner_conj_symm,
        ContinuousLinearMap.adjoint_inner_left]

/-- If the two relay-side image families have finite orthonormal expansions,
the scattered frame matrix factors through the relay compression exactly. -/
private lemma relay_frameMatrix_comp_of_expansions
    {E F C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (X : E →L[ℂ] C) (Y : C →L[ℂ] F) (T : C →L[ℂ] C) {n : ℕ}
    (a : Fin n → E) (f : Fin n → F) (u v : Fin n → C)
    (hexpX : ∀ j, X (a j) =
      ∑ k : Fin n, ⟪u k, X (a j)⟫_ℂ • u k)
    (hexpY : ∀ i, Y.adjoint (f i) =
      ∑ k : Fin n, ⟪v k, Y.adjoint (f i)⟫_ℂ • v k) :
    frameMatrix (Y ∘L T ∘L X) f a =
      frameMatrix Y f v * PassiveRelay.compression u v T *
        frameMatrix X u a := by
  calc
    frameMatrix (Y ∘L T ∘L X) f a =
        frameMatrix (Y ∘L T) f u * frameMatrix X u a :=
      relay_frameMatrix_comp_right_of_expansion X (Y ∘L T) a f u hexpX
    _ = frameMatrix Y f v * PassiveRelay.compression u v T *
        frameMatrix X u a := by
      rw [relay_frameMatrix_comp_left_of_expansion Y T f u v hexpY]

/-- Preservation tests use arbitrary relay vectors: the input vectors are
`X a`, and the output test vectors are `Y.adjoint f`. -/
private lemma relay_frameMatrix_add_compression
    {E F C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (D : E →L[ℂ] F) (X : E →L[ℂ] C) (Y : C →L[ℂ] F)
    (T : C →L[ℂ] C) {n : ℕ}
    (a : Fin n → E) (f : Fin n → F) :
    frameMatrix (D + Y ∘L T ∘L X) f a =
      frameMatrix D f a +
        PassiveRelay.compression
          (fun j => X (a j)) (fun i => Y.adjoint (f i)) T := by
  apply Matrix.ext
  intro i j
  change ⟪f i, D (a j) + Y (T (X (a j)))⟫_ℂ =
    ⟪f i, D (a j)⟫_ℂ +
      ⟪Y.adjoint (f i), T (X (a j))⟫_ℂ
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]

/-- Eventual positivity of the initial products forces positivity of every
singular number. -/
private lemma relay_snum_pos_of_eventually_prod_pos
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : E →L[ℂ] F)
    (hprod : ∀ᶠ n : ℕ in atTop,
      0 < ∏ j ∈ Finset.range n, snum K j) :
    ∀ j, 0 < snum K j := by
  classical
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hprod
  intro j
  by_contra hpos
  have hzero : snum K j = 0 :=
    le_antisymm (le_of_not_gt hpos) (snum_nonneg K j)
  have hj : j ∈ Finset.range (max n₀ (j + 1)) := by
    apply Finset.mem_range.mpr
    exact lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  have hpzero :
      (∏ k ∈ Finset.range (max n₀ (j + 1)), snum K k) = 0 :=
    Finset.prod_eq_zero hj hzero
  have hp := hn₀ (max n₀ (j + 1)) (le_max_left _ _)
  rw [hpzero] at hp
  exact (lt_irrefl (0 : ℝ)) hp

/-- Eventual bounds remain eventual along every positive-step arithmetic
progression. -/
private lemma relay_eventually_progression
    {P : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (hP : ∀ᶠ i : ℕ in atTop, P i) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, P (L * n + r) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hP
  apply Filter.eventually_atTop.mpr
  refine ⟨n₀, ?_⟩
  intro n hn
  apply hn₀
  have hmul : n ≤ L * n := by
    simpa only [one_mul] using
      (Nat.mul_le_mul_right n (show 1 ≤ L by omega))
  omega

/-- A polynomial determinant loss along an arithmetic progression does not
alter the leading log-volume coefficient. The comparison sequence need
not itself be a singular-number sequence. -/
private lemma relay_hasLogVolume_of_prod_lower
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) (s : ℕ → ℝ) (H : ℝ)
    (hspos : ∀ j, 0 < s j)
    (hsgrowth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      -(√2 / 3) * (H + ε) * (n : ℝ) * √(n : ℝ) ≤
        ∑ j ∈ Finset.range n, Real.log (s j))
    (L r : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hbound : ∀ᶠ n : ℕ in atTop,
      (c / (((L * n + r : ℕ) : ℝ) + 1) ^ 15) ^ n *
          d * (∏ j ∈ Finset.range n, s j) ≤
        ∏ j ∈ Finset.range n, snum K j) :
    HasLogVolume K H := by
  have hpos : ∀ j, 0 < snum K j := by
    apply relay_snum_pos_of_eventually_prod_pos K
    filter_upwards [hbound] with n hn
    have hden :
        0 < ((((L * n + r : ℕ) : ℝ) + 1) ^ 15) := by
      positivity
    have hprod : 0 < ∏ j ∈ Finset.range n, s j :=
      Finset.prod_pos fun j _ => hspos j
    have hlower :
        0 < (c / (((L * n + r : ℕ) : ℝ) + 1) ^ 15) ^ n *
          d * (∏ j ∈ Finset.range n, s j) :=
      mul_pos (mul_pos (pow_pos (div_pos hc hden) n) hd) hprod
    exact lt_of_lt_of_le hlower hn
  refine ⟨hpos, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = √2 / 3 * (ε / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = |Real.log c| + 15 * Real.log ((L : ℝ) + r + 1) + |Real.log d| := ⟨_, rfl⟩
  have h1 : Tendsto (fun n : ℕ => (Λ + 15 * Real.log (n : ℝ)) / √(n : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      simpa only [← Real.sqrt_eq_rpow] using this
    have h3 : Tendsto (fun x : ℝ => Λ / √x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h4 := (h3.add (h2.const_mul 15)).comp tendsto_natCast_atTop_atTop
    rw [mul_zero, add_zero] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  filter_upwards [hbound, hsgrowth (ε / 2) (by linarith), h1.eventually_le_const hδ0, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn4
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hm0 : (0 : ℝ) < ((L * n + r : ℕ) : ℝ) + 1 := by positivity
  have hprod : 0 < ∏ j ∈ Finset.range n, s j := Finset.prod_pos fun j _ => hspos j
  have hq : 0 < c / (((L * n + r : ℕ) : ℝ) + 1) ^ 15 := by positivity
  have h2 := Real.log_le_log (by positivity) hn1
  rw [Real.log_mul (by positivity) hprod.ne', Real.log_mul (by positivity) hd.ne', Real.log_pow, Real.log_div hc.ne' (by positivity),
    Real.log_pow, Real.log_prod fun j _ => (hspos j).ne', Real.log_prod fun j _ => (hpos j).ne'] at h2
  have h3 : Real.log (((L * n + r : ℕ) : ℝ) + 1) ≤ Real.log ((L : ℝ) + r + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log hm0 ?_
    push_cast
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  rw [div_le_iff₀ hsq] at hn3
  have h4 : (n : ℝ) * (Λ + 15 * Real.log n) ≤ n * (δ * √(n : ℝ)) := mul_le_mul_of_nonneg_left hn3 (by linarith)
  have h5 : -((n : ℝ) * (Λ + 15 * Real.log n)) ≤ n * (Real.log c - (15 : ℕ) * Real.log (((L * n + r : ℕ) : ℝ) + 1)) + Real.log d := by
    have h6 : -|Real.log d| * n ≤ Real.log d := by
      have h7 : |Real.log d| ≤ |Real.log d| * n := le_mul_of_one_le_right (abs_nonneg _) hn0
      linarith [neg_abs_le (Real.log d)]
    have h8 : (n : ℝ) * Real.log (((L * n + r : ℕ) : ℝ) + 1) ≤ n * (Real.log ((L : ℝ) + r + 1) + Real.log n) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h9 : (n : ℝ) * (-|Real.log c|) ≤ n * Real.log c := mul_le_mul_of_nonneg_left (neg_abs_le _) (by linarith)
    rw [hΛ]
    push_cast at h8 ⊢
    linarith
  have h10 : -(√2 / 3) * (H + ε) * (n : ℝ) * √(n : ℝ) = -(√2 / 3) * (H + ε / 2) * (n : ℝ) * √(n : ℝ) - n * (δ * √(n : ℝ)) := by
    rw [hδ]
    ring
  rw [h10]
  linarith

/-- The response identity controls the susceptibility whenever the response
and its feedback through `S` are sufficiently small. -/
private lemma relay_response_norm_le
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (S T χ : C →L[ℂ] C) (b : ℝ)
    (hb : 0 ≤ b) (hT : ‖T‖ ≤ b)
    (hbS : b * ‖S‖ ≤ (1 / 2 : ℝ))
    (hresponse : ∀ v j, j = χ (v + S j) ↔ j = T v) :
    ‖χ‖ ≤ 2 * b := by
  apply ContinuousLinearMap.opNorm_le_bound χ (by positivity)
  intro w
  have hw : χ w = T (w - S (χ w)) := by
    apply (hresponse (w - S (χ w)) (χ w)).mp
    simp
  have hestimate :
      ‖χ w‖ ≤ b * (‖w‖ + ‖S‖ * ‖χ w‖) := by
    calc
      ‖χ w‖ = ‖T (w - S (χ w))‖ :=
        congrArg (fun x : C => ‖x‖) hw
      _ ≤ ‖T‖ * ‖w - S (χ w)‖ := T.le_opNorm _
      _ ≤ b * ‖w - S (χ w)‖ :=
        mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ ≤ b * (‖w‖ + ‖S (χ w)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb
      _ ≤ b * (‖w‖ + ‖S‖ * ‖χ w‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_refl ‖w‖) (S.le_opNorm (χ w))) hb
  have hfeedback :
      (b * ‖S‖) * ‖χ w‖ ≤ (1 / 2 : ℝ) * ‖χ w‖ :=
    mul_le_mul_of_nonneg_right hbS (norm_nonneg _)
  nlinarith

/-- The finite-dimensional data for one task at one size. -/
private structure RelayVolumeTest
    (C : Type*) [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (n : ℕ) where
  u : Fin n → C
  v : Fin n → C
  p : Fin n → C
  z : Fin n → C
  A : Matrix (Fin n) (Fin n) ℂ
  B : Matrix (Fin n) (Fin n) ℂ
  M : Matrix (Fin n) (Fin n) ℂ
  P : Matrix (Fin n) (Fin n) ℂ
  hu : Orthonormal ℂ u
  hv : Orthonormal ℂ v

/-- The remaining geometric and asymptotic step: choose countably many
finite-dimensional tests encoding all the extension and preservation tasks.
Their eventual determinant bounds imply the required log-volume bounds. -/
private lemma relay_volume_tests
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (hC : ∀ n : ℕ, ∃ u : Fin n → C, Orthonormal ℂ u)
    {e q : ℕ} {E F : Fin e → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    [∀ i, CompleteSpace (F i)]
    {E' F' : Fin q → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)]
    [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℂ (F' i)]
    [∀ i, CompleteSpace (F' i)]
    (D : ∀ i, E i →L[ℂ] F i)
    (X : ∀ i, E i →L[ℂ] C) (Y : ∀ i, C →L[ℂ] F i)
    (hx hy : Fin e → ℝ)
    (hX : ∀ i, HasLogVolume (X i) (hx i))
    (hY : ∀ i, HasLogVolume (Y i) (hy i))
    (D' : ∀ i, E' i →L[ℂ] F' i)
    (X' : ∀ i, E' i →L[ℂ] C) (Y' : ∀ i, C →L[ℂ] F' i)
    (h' : Fin q → ℝ)
    (hD' : ∀ i, HasLogVolume (D' i) (h' i)) :
    ∃ (N : ℕ → ℕ)
      (u v p z : ∀ i : ℕ, Fin (N i) → C)
      (A B M P : ∀ i : ℕ, Matrix (Fin (N i)) (Fin (N i)) ℂ),
      (∀ i, N i ≤ i) ∧
      (∀ i, Orthonormal ℂ (u i)) ∧
      (∀ i, Orthonormal ℂ (v i)) ∧
      ∀ (T : C →L[ℂ] C) (c : ℝ), 0 < c →
        (∀ᶠ i in atTop,
          let R := B i * PassiveRelay.compression (u i) (v i) T * A i
          let a := (c / ((i : ℝ) + 1) ^ 15) ^ N i
          a * (‖(B i).det‖ * ‖(A i).det‖) ≤ ‖R.det‖ ∧
          a * (‖(B i).det‖ * ‖(A i).det‖) ≤ ‖(M i + R).det‖ ∧
          a * ‖(P i).det‖ ≤
            ‖(P i + PassiveRelay.compression (p i) (z i) T).det‖) →
        (∀ i, HasLogVolume (D i + Y i ∘L T ∘L X i) (hx i + hy i)) ∧
        ∀ i, HasLogVolume (D' i + Y' i ∘L T ∘L X' i) (h' i) := by
  classical
  by_cases hempty : e = 0 ∧ q = 0
  · rcases hempty with ⟨he, hq⟩
    subst e
    subst q
    let w : Fin 0 → C := fun j => Fin.elim0 j
    have hw : Orthonormal ℂ w := by
      constructor
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
    refine ⟨(fun _ : ℕ => 0),
      (fun _ => w), (fun _ => w), (fun _ => w), (fun _ => w),
      (fun _ => 0), (fun _ => 0), (fun _ => 0), (fun _ => 0),
      (fun i => Nat.zero_le i), (fun _ => hw), (fun _ => hw), ?_⟩
    intro T c hc htests
    constructor
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  have hframesX :
      ∀ (i : Fin e) (n : ℕ),
        ∃ (a : Fin n → E i) (b : Fin n → C),
          Orthonormal ℂ a ∧ Orthonormal ℂ b ∧
          (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (X i) j) <
            ‖(frameMatrix (X i) b a).det‖ := by
    intro i n
    apply relay_exists_half_frame (X i) n
    exact Finset.prod_pos fun j _ => (hX i).1 j
  choose a b ha hb hab using hframesX
  have hframesY :
      ∀ (i : Fin e) (n : ℕ),
        ∃ (d : Fin n → C) (f : Fin n → F i),
          Orthonormal ℂ d ∧ Orthonormal ℂ f ∧
          (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (Y i) j) <
            ‖(frameMatrix (Y i) f d).det‖ := by
    intro i n
    apply relay_exists_half_frame (Y i) n
    exact Finset.prod_pos fun j _ => (hY i).1 j
  choose d f hd hf hdf using hframesY
  have hframesD :
      ∀ (i : Fin q) (n : ℕ),
        ∃ (a' : Fin n → E' i) (f' : Fin n → F' i),
          Orthonormal ℂ a' ∧ Orthonormal ℂ f' ∧
          (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (D' i) j) <
            ‖(frameMatrix (D' i) f' a').det‖ := by
    intro i n
    apply relay_exists_half_frame (D' i) n
    exact Finset.prod_pos fun j _ => (hD' i).1 j
  choose a' f' ha' hf' haf using hframesD
  have hlinX :
      ∀ (i : Fin e) (n : ℕ),
        LinearIndependent ℂ (fun j : Fin n => X i (a i n j)) := by
    intro i n
    apply relay_linearIndependent_images (X i) (a i n) (b i n)
    apply norm_pos_iff.mp
    have hp : 0 < ∏ j ∈ Finset.range n, snum (X i) j :=
      Finset.prod_pos fun j _ => (hX i).1 j
    linarith [hab i n]
  have hlinY :
      ∀ (i : Fin e) (n : ℕ),
        LinearIndependent ℂ
          (fun j : Fin n => (Y i).adjoint (f i n j)) := by
    intro i n
    apply relay_linearIndependent_images ((Y i).adjoint) (f i n) (d i n)
    apply norm_pos_iff.mp
    rw [relay_norm_det_frameMatrix_adjoint]
    have hp : 0 < ∏ j ∈ Finset.range n, snum (Y i) j :=
      Finset.prod_pos fun j _ => (hY i).1 j
    linarith [hdf i n]
  have hreplaceX :
      ∀ (i : Fin e) (n : ℕ) (w : Fin n → C),
        Orthonormal ℂ w →
        (∀ j, X i (a i n j) =
          ∑ k : Fin n, ⟪w k, X i (a i n j)⟫_ℂ • w k) →
        (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (X i) j) <
          ‖(frameMatrix (X i) w (a i n)).det‖ := by
    intro i n w hw hexp
    exact lt_of_lt_of_le (hab i n)
      (relay_frameMatrix_det_le_of_expansion
        (X i) (a i n) (b i n) w (hb i n) hw hexp)
  have hreplaceY :
      ∀ (i : Fin e) (n : ℕ) (w : Fin n → C),
        Orthonormal ℂ w →
        (∀ j, (Y i).adjoint (f i n j) =
          ∑ k : Fin n, ⟪w k, (Y i).adjoint (f i n j)⟫_ℂ • w k) →
        (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (Y i) j) <
          ‖(frameMatrix (Y i) (f i n) w).det‖ := by
    intro i n w hw hexp
    calc
      (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (Y i) j) <
          ‖(frameMatrix (Y i) (f i n) (d i n)).det‖ :=
        hdf i n
      _ = ‖(frameMatrix ((Y i).adjoint) (d i n) (f i n)).det‖ :=
        (relay_norm_det_frameMatrix_adjoint (Y i) (d i n) (f i n)).symm
      _ ≤ ‖(frameMatrix ((Y i).adjoint) w (f i n)).det‖ :=
        relay_frameMatrix_det_le_of_expansion
          ((Y i).adjoint) (f i n) (d i n) w (hd i n) hw hexp
      _ = ‖(frameMatrix (Y i) (f i n) w).det‖ :=
        relay_norm_det_frameMatrix_adjoint (Y i) w (f i n)
  have hfactor :
      ∀ (i : Fin e) (n : ℕ) (u v : Fin n → C),
        (∀ j, X i (a i n j) =
          ∑ k : Fin n, ⟪u k, X i (a i n j)⟫_ℂ • u k) →
        (∀ j, (Y i).adjoint (f i n j) =
          ∑ k : Fin n, ⟪v k, (Y i).adjoint (f i n j)⟫_ℂ • v k) →
        ∀ T : C →L[ℂ] C,
          frameMatrix (D i + Y i ∘L T ∘L X i) (f i n) (a i n) =
            frameMatrix (D i) (f i n) (a i n) +
              frameMatrix (Y i) (f i n) v *
                PassiveRelay.compression u v T *
                  frameMatrix (X i) u (a i n) := by
    intro i n u v hXu hYv T
    calc
      frameMatrix (D i + Y i ∘L T ∘L X i) (f i n) (a i n) =
          frameMatrix (D i) (f i n) (a i n) +
            frameMatrix (Y i ∘L T ∘L X i) (f i n) (a i n) := by
        apply Matrix.ext
        intro k j
        change
          ⟪f i n k, D i (a i n j) + Y i (T (X i (a i n j)))⟫_ℂ =
            ⟪f i n k, D i (a i n j)⟫_ℂ +
              ⟪f i n k, Y i (T (X i (a i n j)))⟫_ℂ
        exact inner_add_right _ _ _
      _ = frameMatrix (D i) (f i n) (a i n) +
          frameMatrix (Y i) (f i n) v *
            PassiveRelay.compression u v T *
              frameMatrix (X i) u (a i n) := by
        rw [relay_frameMatrix_comp_of_expansions
          (X i) (Y i) T (a i n) (f i n) u v hXu hYv]
  have hpres :
      ∀ (i : Fin q) (n : ℕ) (T : C →L[ℂ] C),
        frameMatrix (D' i + Y' i ∘L T ∘L X' i) (f' i n) (a' i n) =
          frameMatrix (D' i) (f' i n) (a' i n) +
            PassiveRelay.compression
              (fun j => X' i (a' i n j))
              (fun k => (Y' i).adjoint (f' i n k)) T := by
    intro i n T
    exact relay_frameMatrix_add_compression
      (D' i) (X' i) (Y' i) T (a' i n) (f' i n)
  have hspanX :
      ∀ (i : Fin e) (n : ℕ),
        ∃ u : Fin n → C, Orthonormal ℂ u ∧
          ∀ j, X i (a i n j) =
            ∑ k : Fin n, ⟪u k, X i (a i n j)⟫_ℂ • u k := by
    intro i n
    exact relay_exists_orthonormal_expansion
      (fun j => X i (a i n j)) (hlinX i n)
  choose uX huX hexpX using hspanX
  have hspanY :
      ∀ (i : Fin e) (n : ℕ),
        ∃ v : Fin n → C, Orthonormal ℂ v ∧
          ∀ j, (Y i).adjoint (f i n j) =
            ∑ k : Fin n, ⟪v k, (Y i).adjoint (f i n j)⟫_ℂ • v k := by
    intro i n
    exact relay_exists_orthonormal_expansion
      (fun j => (Y i).adjoint (f i n j)) (hlinY i n)
  choose vY hvY hexpY using hspanY
  have hdetX :
      ∀ (i : Fin e) (n : ℕ),
        (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (X i) j) <
          ‖(frameMatrix (X i) (uX i n) (a i n)).det‖ := by
    intro i n
    exact hreplaceX i n (uX i n) (huX i n) (hexpX i n)
  have hdetY :
      ∀ (i : Fin e) (n : ℕ),
        (1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (Y i) j) <
          ‖(frameMatrix (Y i) (f i n) (vY i n)).det‖ := by
    intro i n
    exact hreplaceY i n (vY i n) (hvY i n) (hexpY i n)
  have hleg :
      ∀ (i : Fin e) (n : ℕ),
        (1 / 4 : ℝ) *
            (∏ j ∈ Finset.range n, snum (X i) j) *
            (∏ j ∈ Finset.range n, snum (Y i) j) ≤
          ‖(frameMatrix (Y i) (f i n) (vY i n)).det‖ *
            ‖(frameMatrix (X i) (uX i n) (a i n)).det‖ := by
    intro i n
    have hpX : 0 < ∏ j ∈ Finset.range n, snum (X i) j :=
      Finset.prod_pos fun j _ => (hX i).1 j
    calc
      (1 / 4 : ℝ) *
          (∏ j ∈ Finset.range n, snum (X i) j) *
          (∏ j ∈ Finset.range n, snum (Y i) j) =
          ((1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (Y i) j)) *
            ((1 / 2 : ℝ) * (∏ j ∈ Finset.range n, snum (X i) j)) := by
        ring
      _ ≤ ‖(frameMatrix (Y i) (f i n) (vY i n)).det‖ *
          ‖(frameMatrix (X i) (uX i n) (a i n)).det‖ :=
        mul_le_mul (hdetY i n).le (hdetX i n).le
          (by positivity) (norm_nonneg _)
  have hcount : 0 < e + q := by
    omega
  choose w hw using hC
  let task (r : Fin (e + q)) (n : ℕ) : RelayVolumeTest C n := by
    by_cases hr : r.val < e
    · let k : Fin e := ⟨r.val, hr⟩
      exact
        { u := uX k n
          v := vY k n
          p := fun _ => 0
          z := fun _ => 0
          A := frameMatrix (X k) (uX k n) (a k n)
          B := frameMatrix (Y k) (f k n) (vY k n)
          M := frameMatrix (D k) (f k n) (a k n)
          P := 0
          hu := huX k n
          hv := hvY k n }
    · have hk : r.val - e < q := by
        have hrange := r.isLt
        omega
      let k : Fin q := ⟨r.val - e, hk⟩
      exact
        { u := w n
          v := w n
          p := fun j => X' k (a' k n j)
          z := fun j => (Y' k).adjoint (f' k n j)
          A := 0
          B := 0
          M := 0
          P := frameMatrix (D' k) (f' k n) (a' k n)
          hu := hw n
          hv := hw n }
  let N : ℕ → ℕ := fun i => i / (e + q)
  let taskIndex : ℕ → Fin (e + q) :=
    fun i => ⟨i % (e + q), Nat.mod_lt i hcount⟩
  let test : ∀ i : ℕ, RelayVolumeTest C (N i) :=
    fun i => task (taskIndex i) (N i)
  refine ⟨N,
    (fun i => (test i).u),
    (fun i => (test i).v),
    (fun i => (test i).p),
    (fun i => (test i).z),
    (fun i => (test i).A),
    (fun i => (test i).B),
    (fun i => (test i).M),
    (fun i => (test i).P),
    (fun i => Nat.div_le_self i (e + q)),
    (fun i => (test i).hu),
    (fun i => (test i).hv), ?_⟩
  intro T c hc htests
  have hprogression (r : Fin (e + q)) :=
    relay_eventually_progression hcount htests r.val
  have hNprog (r : Fin (e + q)) (n : ℕ) :
      N ((e + q) * n + r.val) = n := by
    dsimp only [N]
    rw [Nat.mul_add_div hcount, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hIndexprog (r : Fin (e + q)) (n : ℕ) :
      taskIndex ((e + q) * n + r.val) = r := by
    apply Fin.ext
    change ((e + q) * n + r.val) % (e + q) = r.val
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul,
      Nat.zero_mod, zero_add, Nat.mod_eq_of_lt r.isLt]
  have htaskbounds (r : Fin (e + q)) :
      ∀ᶠ n : ℕ in atTop,
        let t := task r n
        let R := t.B * PassiveRelay.compression t.u t.v T * t.A
        let α := (c / (((((e + q) * n + r.val : ℕ) : ℝ) + 1) ^ 15)) ^ n
        α * (‖t.B.det‖ * ‖t.A.det‖) ≤ ‖R.det‖ ∧
        α * (‖t.B.det‖ * ‖t.A.det‖) ≤ ‖(t.M + R).det‖ ∧
        α * ‖t.P.det‖ ≤
          ‖(t.P + PassiveRelay.compression t.p t.z T).det‖ := by
    filter_upwards [hprogression r] with n hn
    dsimp only [test] at hn
    rw [hNprog r n, hIndexprog r n] at hn
    exact hn
  constructor
  · intro i
    let r : Fin (e + q) := ⟨i.val, by
      have hi := i.isLt
      omega⟩
    have hri : r.val < e := i.isLt
    have hsgrowth :
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
          -(√2 / 3) * (hx i + hy i + ε) * (n : ℝ) * √(n : ℝ) ≤
            ∑ j ∈ Finset.range n,
              Real.log (snum (X i) j * snum (Y i) j) := by
      intro ε hε
      filter_upwards
        [(hX i).2 (ε / 2) (by linarith),
          (hY i).2 (ε / 2) (by linarith)] with n hxn hyn
      have hlogs :
          (∑ j ∈ Finset.range n,
            Real.log (snum (X i) j * snum (Y i) j)) =
          (∑ j ∈ Finset.range n, Real.log (snum (X i) j)) +
            ∑ j ∈ Finset.range n, Real.log (snum (Y i) j) := by
        calc
          (∑ j ∈ Finset.range n,
              Real.log (snum (X i) j * snum (Y i) j)) =
              ∑ j ∈ Finset.range n,
                (Real.log (snum (X i) j) +
                  Real.log (snum (Y i) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact Real.log_mul
              (ne_of_gt ((hX i).1 j)) (ne_of_gt ((hY i).1 j))
          _ = _ := Finset.sum_add_distrib
      rw [hlogs]
      nlinarith
    apply relay_hasLogVolume_of_prod_lower
      (D i + Y i ∘L T ∘L X i)
      (fun j => snum (X i) j * snum (Y i) j)
      (hx i + hy i)
      (fun j => mul_pos ((hX i).1 j) ((hY i).1 j))
      hsgrowth (e + q) i.val c (1 / 4) hc (by norm_num)
    filter_upwards [htaskbounds r] with n hn
    let α : ℝ :=
      (c / (((((e + q) * n + i.val : ℕ) : ℝ) + 1) ^ 15)) ^ n
    have hα : 0 ≤ α := by
      dsimp only [α]
      positivity
    have hmatrix :
        α *
            (‖(frameMatrix (Y i) (f i n) (vY i n)).det‖ *
              ‖(frameMatrix (X i) (uX i n) (a i n)).det‖) ≤
          ‖(frameMatrix (D i + Y i ∘L T ∘L X i)
            (f i n) (a i n)).det‖ := by
      rw [hfactor i n (uX i n) (vY i n) (hexpX i n) (hexpY i n) T]
      simpa only [task, dif_pos hri, α] using hn.2.1
    change α * (1 / 4) *
      (∏ j ∈ Finset.range n, snum (X i) j * snum (Y i) j) ≤ _
    calc
      α * (1 / 4) *
          (∏ j ∈ Finset.range n, snum (X i) j * snum (Y i) j) =
          α * ((1 / 4) *
            (∏ j ∈ Finset.range n, snum (X i) j) *
            (∏ j ∈ Finset.range n, snum (Y i) j)) := by
        rw [Finset.prod_mul_distrib]
        ring
      _ ≤ α *
          (‖(frameMatrix (Y i) (f i n) (vY i n)).det‖ *
            ‖(frameMatrix (X i) (uX i n) (a i n)).det‖) :=
        mul_le_mul_of_nonneg_left (hleg i n) hα
      _ ≤ ‖(frameMatrix (D i + Y i ∘L T ∘L X i)
          (f i n) (a i n)).det‖ := hmatrix
      _ ≤ ∏ j ∈ Finset.range n,
          snum (D i + Y i ∘L T ∘L X i) j :=
        norm_det_frameMatrix_le
          (D i + Y i ∘L T ∘L X i) (hf i n) (ha i n)
  · intro i
    let r : Fin (e + q) := ⟨e + i.val, by
      have hi := i.isLt
      omega⟩
    have hri : ¬r.val < e := by
      dsimp only [r]
      omega
    have hsub : r.val - e = i.val := by
      dsimp only [r]
      omega
    apply relay_hasLogVolume_of_prod_lower
      (D' i + Y' i ∘L T ∘L X' i)
      (snum (D' i)) (h' i)
      (hD' i).1 (hD' i).2
      (e + q) (e + i.val) c (1 / 2) hc (by norm_num)
    filter_upwards [htaskbounds r] with n hn
    let α : ℝ :=
      (c / (((((e + q) * n + (e + i.val) : ℕ) : ℝ) + 1) ^ 15)) ^ n
    have hα : 0 ≤ α := by
      dsimp only [α]
      positivity
    have hmatrix :
        α * ‖(frameMatrix (D' i) (f' i n) (a' i n)).det‖ ≤
          ‖(frameMatrix (D' i + Y' i ∘L T ∘L X' i)
            (f' i n) (a' i n)).det‖ := by
      rw [hpres i n T]
      have hkq : r.val - e < q := by
        have hrange := r.isLt
        omega
      let k : Fin q := ⟨r.val - e, hkq⟩
      have hk : k = i := Fin.ext hsub
      have hp := hn.2.2
      simp only [task, dif_neg hri] at hp
      change
        α * ‖(frameMatrix (D' k) (f' k n) (a' k n)).det‖ ≤
          ‖(frameMatrix (D' k) (f' k n) (a' k n) +
            PassiveRelay.compression
              (fun j => X' k (a' k n j))
              (fun j => (Y' k).adjoint (f' k n j)) T).det‖ at hp
      rw [hk] at hp
      exact hp
    change α * (1 / 2) *
      (∏ j ∈ Finset.range n, snum (D' i) j) ≤ _
    calc
      α * (1 / 2) *
          (∏ j ∈ Finset.range n, snum (D' i) j) =
          α * ((1 / 2) *
            (∏ j ∈ Finset.range n, snum (D' i) j)) := by
        ring
      _ ≤ α * ‖(frameMatrix (D' i) (f' i n) (a' i n)).det‖ :=
        mul_le_mul_of_nonneg_left (haf i n).le hα
      _ ≤ ‖(frameMatrix (D' i + Y' i ∘L T ∘L X' i)
          (f' i n) (a' i n)).det‖ := hmatrix
      _ ≤ ∏ j ∈ Finset.range n,
          snum (D' i + Y' i ∘L T ∘L X' i) j :=
        norm_det_frameMatrix_le
          (D' i + Y' i ∘L T ∘L X' i) (hf' i n) (ha' i n)

theorem exists_one_relay {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (hC : ∀ n : ℕ, ∃ u : Fin n → C, Orthonormal ℂ u) (κ : C →L⋆[ℂ] C)
    (hκ : IsConjugation κ) (S : C →L[ℂ] C) (hS : PassiveRelay.Reciprocal κ S) (hrad : ∀ x, 0 ≤ (⟪x, S x⟫_ℂ).im) (τ : ℝ) (hτ : 0 < τ)
    {e q : ℕ} {E F : Fin e → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {E' F' : Fin q → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)] [∀ i, CompleteSpace (E' i)]
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℂ (F' i)] [∀ i, CompleteSpace (F' i)]
    (D : ∀ i, E i →L[ℂ] F i) (X : ∀ i, E i →L[ℂ] C) (Y : ∀ i, C →L[ℂ] F i) (hx hy : Fin e → ℝ)
    (hX : ∀ i, HasLogVolume (X i) (hx i)) (hY : ∀ i, HasLogVolume (Y i) (hy i))
    (D' : ∀ i, E' i →L[ℂ] F' i) (X' : ∀ i, E' i →L[ℂ] C) (Y' : ∀ i, C →L[ℂ] F' i) (h' : Fin q → ℝ)
    (hD' : ∀ i, HasLogVolume (D' i) (h' i)) :
    ∃ T χ : C →L[ℂ] C, ‖T‖ ≤ τ ∧ ‖χ‖ ≤ τ ∧ PassiveRelay.Reciprocal κ T ∧ PassiveRelay.Reciprocal κ χ ∧
      (∃ η > 0, ∀ x, η * ‖x‖ ^ 2 ≤ (⟪x, χ x⟫_ℂ).im) ∧ (∀ v j, j = χ (v + S j) ↔ j = T v) ∧
      (∀ i, HasLogVolume (D i + Y i ∘L T ∘L X i) (hx i + hy i)) ∧
      ∀ i, HasLogVolume (D' i + Y' i ∘L T ∘L X' i) (h' i) := by
  let b : ℝ := min (τ / 2) (1 / (2 * (‖S‖ + 1)))
  have hb : 0 < b := by
    dsimp [b]
    apply lt_min
    · positivity
    · positivity
  have hb_half : b ≤ τ / 2 := min_le_left _ _
  have hbτ : 2 * b ≤ τ := by
    linarith
  have hb_le_τ : b ≤ τ := by
    linarith
  have hb_cap : b ≤ 1 / (2 * (‖S‖ + 1)) := min_le_right _ _
  have hden : 0 < 2 * (‖S‖ + 1) := by
    positivity
  have hbudget : b * (2 * (‖S‖ + 1)) ≤ 1 :=
    (le_div_iff₀ hden).mp hb_cap
  have hbS : b * ‖S‖ ≤ (1 / 2 : ℝ) := by
    nlinarith [hb.le]
  obtain ⟨N, u, v, p, z, A, B, M, P, hN, hu, hv, hvolume⟩ :=
    relay_volume_tests hC D X Y hx hy hX hY D' X' Y' h' hD'
  obtain ⟨T, χ, η, c, hη, hc, hT, hrecT, hrecχ, hdiss, hresponse, htests⟩ :=
    PassiveRelay.simultaneous_transmission_dim
      κ hκ.involutive hκ.inner_conj S hS hrad b hb
      N hN u v p z hu hv A B M P
  have hχ : ‖χ‖ ≤ 2 * b :=
    relay_response_norm_le S T χ b hb.le hT hbS hresponse
  have hvolumes := hvolume T c hc htests
  exact ⟨T, χ, hT.trans hb_le_τ, hχ.trans hbτ, hrecT, hrecχ,
    ⟨η, hη, hdiss⟩, hresponse, hvolumes.1, hvolumes.2⟩

end MaxwellCapacity
