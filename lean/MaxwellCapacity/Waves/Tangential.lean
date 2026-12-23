/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs
public import MaxwellCapacity.Harmonics.HarmOrth
public import MaxwellCapacity.Harmonics.HarmTotal

/-! The tangential part of a divergence free wave on a sphere determines the wave inside, up to finitely many degrees of freedom. -/

@[expose] public section

open MeasureTheory Complex

namespace MaxwellCapacity

/-- The tangential fields are a closed subspace: a subsequence converges almost everywhere. -/
private theorem isClosed_tangential (c : Space3) (r : ℝ) :
    IsClosed (tangential c r : Set (Lp Vec3 2 (sphereArea c r))) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂sphereArea c r, ∀ n, ∑ i, ((x i - c i : ℝ) : ℂ) * f n x i = 0 :=
    ae_all_iff.2 fun n => hf n
  change ∀ᵐ x ∂sphereArea c r, ∑ i, ((x i - c i : ℝ) : ℂ) * g x i = 0
  filter_upwards [hns, hall] with x hx h0
  have hlim : Filter.Tendsto (fun n => ∑ i, ((x i - c i : ℝ) : ℂ) * f (ns n) x i) Filter.atTop
      (nhds (∑ i, ((x i - c i : ℝ) : ℂ) * g x i)) := by
    refine tendsto_finsetSum _ fun i _ => Filter.Tendsto.const_mul _ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto _).comp hx
  refine tendsto_nhds_unique hlim ?_
  simp only [h0]
  exact tendsto_const_nhds

/-- The spaces of tangential fields are closed, so the orthogonal projections in Theorem 2 exist. -/
instance hasOrthogonalProjection_tangential (c : Space3) (r : ℝ) : (tangential c r).HasOrthogonalProjection := by
  haveI : CompleteSpace (tangential c r) := (isClosed_tangential c r).completeSpace_coe
  infer_instance

/-- The polarized plane wave `p e^{w·x}` as a square-integrable field on a finite measure in a ball. -/
def IsWaveField {μ : Measure Space3} (p w : Fin 3 → ℂ) (F : Lp Vec3 2 μ) : Prop :=
  F =ᵐ[μ] fun x => WithLp.toLp 2 fun i => p i * planeWave w x

/-! ### Functional analysis -/

section Abstract

open scoped InnerProductSpace

/-- A bound that holds on a subspace of finite codimension gives a bounded recovery map up to a space of finite dimension. -/
private theorem exists_recovery_of_bound {S X Y W : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : S →ₗ[ℂ] X) (B : S →ₗ[ℂ] Y) (ell : S →ₗ[ℂ] W) (C : ℝ)
    (h : ∀ s, ell s = 0 → ‖B s‖ ≤ C * ‖A s‖) :
    ∃ (L : X →L[ℂ] Y) (Z : Submodule ℂ Y), FiniteDimensional ℂ Z ∧ ∀ s, B s - L (A s) ∈ Z := by
  let K : Submodule ℂ X := (LinearMap.range (A ∘ₗ (LinearMap.ker ell).subtype)).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : LinearMap.ker ell →ₗ[ℂ] K := (A ∘ₗ (LinearMap.ker ell).subtype).codRestrict K
    fun s => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ s)
  have he : DenseRange e := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hy : (y : X) ∈ closure (LinearMap.range (A ∘ₗ (LinearMap.ker ell).subtype) : Set X) := y.2
    refine closure_mono ?_ hy
    rintro _ ⟨s, rfl⟩
    exact ⟨e s, ⟨s, rfl⟩, rfl⟩
  let f : LinearMap.ker ell →ₗ[ℂ] Y := B ∘ₗ (LinearMap.ker ell).subtype
  have hf : ∀ s, ‖f s‖ ≤ C * ‖e s‖ := fun s => h s s.2
  let L : X →L[ℂ] Y := (f.extendOfNorm e) ∘L K.orthogonalProjectionOnto
  have hL : ∀ s ∈ LinearMap.ker ell, L (A s) = B s := by
    intro s hs
    have h1 : K.orthogonalProjectionOnto (A s) = e ⟨s, hs⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e ⟨s, hs⟩)
    change f.extendOfNorm e (K.orthogonalProjectionOnto (A s)) = B s
    rw [h1, LinearMap.extendOfNorm_eq he ⟨C, hf⟩]
    rfl
  let D : S →ₗ[ℂ] Y := B - (L : X →ₗ[ℂ] Y) ∘ₗ A
  have hD : LinearMap.ker ell ≤ LinearMap.ker D := by
    intro s hs
    simp only [D, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [sub_eq_zero]
    exact (hL s hs).symm
  refine ⟨L, LinearMap.range D, ?_, fun s => ⟨s, rfl⟩⟩
  haveI : FiniteDimensional ℂ (S ⧸ LinearMap.ker ell) :=
    Module.Finite.equiv ell.quotKerEquivRange.symm
  have hr : LinearMap.range D = LinearMap.range ((LinearMap.ker ell).liftQ D hD) :=
    (Submodule.range_liftQ _ _ _).symm
  rw [hr]
  infer_instance

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Pythagoras for a family that is orthogonal between different degrees. -/
private theorem norm_sq_sum_fiber (d : ι → ℕ) (g : ι → E) (hg : ∀ i j, d i ≠ d j → ⟪g i, g j⟫_ℂ = 0) (s : Finset ι) :
    ((‖∑ i ∈ s, g i‖ ^ 2 : ℝ) : ℂ) = ∑ l ∈ s.image d, ((‖∑ i ∈ s with d i = l, g i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∑ i ∈ s, g i = ∑ l ∈ s.image d, ∑ i ∈ s with d i = l, g i :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem d hi) g).symm
  have h2 : ∀ v : E, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
    intro v
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2, h1, sum_inner]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [h2, inner_sum]
  refine Finset.sum_eq_single_of_mem l hl fun l' _ hne => ?_
  rw [sum_inner]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine hg i j ?_
  rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
  exact hne.symm

/-- Comparison of two families whose Gram matrices are proportional in each degree. -/
private theorem norm_sum_le_of_gram (d : ι → ℕ) (e : ι → E) (f : ι → F) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ i j, d i ≠ d j → ⟪e i, e j⟫_ℂ = 0) (γ : ℕ → ℝ) (hγ : ∀ l, γ l ≤ C ^ 2)
    (h : ∀ i j, ⟪f i, f j⟫_ℂ = (γ (d i) : ℂ) * ⟪e i, e j⟫_ℂ) (s : Finset ι) (x : ι → ℂ) :
    ‖∑ i ∈ s, x i • f i‖ ≤ C * ‖∑ i ∈ s, x i • e i‖ := by
  have hE : ∀ i j, d i ≠ d j → ⟪x i • e i, x j • e j⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, he i j hij, mul_zero, mul_zero]
  have hF : ∀ i j, d i ≠ d j → ⟪x i • f i, x j • f j⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, h, he i j hij, mul_zero, mul_zero, mul_zero]
  have key : ∀ l, ‖∑ i ∈ s with d i = l, x i • f i‖ ^ 2 = γ l * ‖∑ i ∈ s with d i = l, x i • e i‖ ^ 2 := by
    intro l
    have hc : ((‖∑ i ∈ s with d i = l, x i • f i‖ ^ 2 : ℝ) : ℂ) =
        ((γ l * ‖∑ i ∈ s with d i = l, x i • e i‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : ⟪∑ i ∈ s with d i = l, x i • f i, ∑ i ∈ s with d i = l, x i • f i⟫_ℂ =
          (γ l : ℂ) * ⟪∑ i ∈ s with d i = l, x i • e i, ∑ i ∈ s with d i = l, x i • e i⟫_ℂ := by
        simp only [sum_inner, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        simp only [inner_smul_left, inner_smul_right, h, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
        ring
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
      push_cast
      exact h2
    exact_mod_cast hc
  have hsum : ‖∑ i ∈ s, x i • f i‖ ^ 2 ≤ C ^ 2 * ‖∑ i ∈ s, x i • e i‖ ^ 2 := by
    have h1 : ‖∑ i ∈ s, x i • f i‖ ^ 2 = ∑ l ∈ s.image d, ‖∑ i ∈ s with d i = l, x i • f i‖ ^ 2 := by
      exact_mod_cast norm_sq_sum_fiber d (fun i => x i • f i) hF s
    have h2 : ‖∑ i ∈ s, x i • e i‖ ^ 2 = ∑ l ∈ s.image d, ‖∑ i ∈ s with d i = l, x i • e i‖ ^ 2 := by
      exact_mod_cast norm_sq_sum_fiber d (fun i => x i • e i) hE s
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [key]
    exact mul_le_mul_of_nonneg_right (hγ l) (sq_nonneg _)
  rw [← mul_pow] at hsum
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 hsum

/-- Duality: a vector with the coefficients of `u` is bounded by `u`. -/
private theorem norm_le_of_dual (d : ι → ℕ) (e : ι → E) (f : ι → F) (C : ℝ) (hC : 0 ≤ C)
    [CompleteSpace E]
    (he : ∀ i j, d i ≠ d j → ⟪e i, e j⟫_ℂ = 0) (γ : ℕ → ℝ) (hγ : ∀ l, γ l ≤ C ^ 2)
    (h : ∀ i j, ⟪f i, f j⟫_ℂ = (γ (d i) : ℂ) * ⟪e i, e j⟫_ℂ)
    (htot : ∀ v : E, (∀ i, ⟪e i, v⟫_ℂ = 0) → v = 0) (v : E) (u : F) (hu : ∀ i, ⟪e i, v⟫_ℂ = ⟪f i, u⟫_ℂ) :
    ‖v‖ ≤ C * ‖u‖ := by
  let K : Submodule ℂ E := Submodule.span ℂ (Set.range e)
  have hK : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro w hw
    exact htot w fun i => (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbd : ∀ g ∈ K, ‖⟪g, v⟫_ℂ‖ ≤ C * ‖u‖ * ‖g‖ := by
    intro g hg
    obtain ⟨x, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg
    have h1 : ⟪x.sum fun i a => a • e i, v⟫_ℂ = ⟪∑ i ∈ x.support, x i • f i, u⟫_ℂ := by
      simp only [Finsupp.sum, sum_inner, inner_smul_left, hu]
    rw [h1]
    calc _ ≤ ‖∑ i ∈ x.support, x i • f i‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (C * ‖∑ i ∈ x.support, x i • e i‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_sum_le_of_gram d e f C hC he γ hγ h _ _) (norm_nonneg _)
      _ = _ := by simp only [Finsupp.sum]; ring
  have hall : ∀ g : E, ‖⟪g, v⟫_ℂ‖ ≤ C * ‖u‖ * ‖g‖ := by
    intro g
    have hg : g ∈ closure (K : Set E) := by
      have : g ∈ K.topologicalClosure := by rw [hK]; trivial
      exact this
    have hc : IsClosed {g : E | ‖⟪g, v⟫_ℂ‖ ≤ C * ‖u‖ * ‖g‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun g hg => hbd g hg) hc hg
  have hv := hall v
  rw [inner_self_eq_norm_sq_to_K] at hv
  have h3 : ‖v‖ ^ 2 ≤ C * ‖u‖ * ‖v‖ := by simpa using hv
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

end Abstract

/-! ### The radial series -/

section Radial

open scoped Nat

/-- The radial series of degree `l` in the variable `y = w·w`. -/
private noncomputable def Phi (l : ℕ) (y : ℂ) : ℂ :=
  ∑' n : ℕ, ((l + n).choose n : ℂ) * y ^ n / ((2 * l + 2 * n + 1)! : ℂ)

private theorem choose_factorial_le (l n : ℕ) :
    (l + n).choose n * (2 * l + 1)! * (4 * l + 6) ^ n ≤ (2 * l + 2 * n + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (l + n + 1) * (l + n).choose n = (l + n + 1).choose (n + 1) * (n + 1) :=
      Nat.add_one_mul_choose_eq _ _
    have h2 : (2 * l + 2 * (n + 1) + 1)! = (2 * l + 2 * n + 3) * ((2 * l + 2 * n + 2) * (2 * l + 2 * n + 1)!) := by
      rw [show 2 * l + 2 * (n + 1) + 1 = (2 * l + 2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have h3 : 4 * l + 6 ≤ 2 * (n + 1) * (2 * l + 2 * n + 3) := by nlinarith [Nat.zero_le (l * n), Nat.zero_le (n * n)]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos n)
    calc (n + 1) * ((l + (n + 1)).choose (n + 1) * (2 * l + 1)! * (4 * l + 6) ^ (n + 1))
        = ((l + n + 1).choose (n + 1) * (n + 1)) * ((2 * l + 1)! * (4 * l + 6) ^ (n + 1)) := by
          rw [← add_assoc]; ring
      _ = (l + n + 1) * (4 * l + 6) * ((l + n).choose n * (2 * l + 1)! * (4 * l + 6) ^ n) := by rw [← h1]; ring
      _ ≤ (l + n + 1) * (2 * (n + 1) * (2 * l + 2 * n + 3)) * (2 * l + 2 * n + 1)! := by gcongr
      _ = (n + 1) * (2 * l + 2 * (n + 1) + 1)! := by rw [h2]; ring

private theorem Phi_term_bound (l n : ℕ) (y : ℂ) :
    ‖((2 * l + 1)! : ℂ) * (((l + n).choose n : ℂ) * y ^ n / ((2 * l + 2 * n + 1)! : ℂ))‖ ≤ (‖y‖ / (4 * l + 6)) ^ n := by
  have h := choose_factorial_le l n
  have h' : ((l + n).choose n : ℝ) * ((2 * l + 1)! : ℝ) * (4 * (l : ℝ) + 6) ^ n ≤ ((2 * l + 2 * n + 1)! : ℝ) := by
    exact_mod_cast h
  have hf : (0 : ℝ) < ((2 * l + 2 * n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : (0 : ℝ) < (4 * (l : ℝ) + 6) ^ n := by positivity
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ hf hq]
  calc _ = (((l + n).choose n : ℝ) * ((2 * l + 1)! : ℝ) * (4 * (l : ℝ) + 6) ^ n) * ‖y‖ ^ n := by ring
    _ ≤ ((2 * l + 2 * n + 1)! : ℝ) * ‖y‖ ^ n := by gcongr
    _ = _ := by ring

private theorem Phi_near_one (l : ℕ) (y : ℂ) (hy : 2 * ‖y‖ ≤ l + 1) :
    ‖((2 * l + 1)! : ℂ) * Phi l y - 1‖ ≤ 1 / 7 := by
  have hq : ‖y‖ / (4 * l + 6) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hb : ∀ n : ℕ, ‖((2 * l + 1)! : ℂ) * (((l + n).choose n : ℂ) * y ^ n / ((2 * l + 2 * n + 1)! : ℂ))‖ ≤ (1 / 8 : ℝ) ^ n :=
    fun n => (Phi_term_bound l n y).trans (pow_le_pow_left₀ (by positivity) hq n)
  have hs : Summable fun n : ℕ => ((2 * l + 1)! : ℂ) * (((l + n).choose n : ℂ) * y ^ n / ((2 * l + 2 * n + 1)! : ℂ)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hb
  have h0 : ((2 * l + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Phi, ← tsum_mul_left, hs.tsum_eq_zero_add]
  have h1 : ((2 * l + 1)! : ℂ) * (((l + 0).choose 0 : ℂ) * y ^ 0 / ((2 * l + 2 * 0 + 1)! : ℂ)) = 1 := by
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, mul_zero]
    field_simp
  rw [h1, add_sub_cancel_left]
  have hg : HasSum (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) (1 / 7) := by
    have h2 := (hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 8 : ℝ)
    have h3 : (1 / 8 : ℝ) * (1 - 1 / 8)⁻¹ = 1 / 7 := by norm_num
    rw [h3] at h2
    have h4 : (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) = fun n : ℕ => (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ n := by
      funext n
      ring
    rw [h4]
    exact h2
  exact tsum_of_norm_bounded hg fun n => hb (n + 1)

private theorem Phi_ne_zero (l : ℕ) (y : ℂ) (hy : 2 * ‖y‖ ≤ l + 1) : Phi l y ≠ 0 := by
  intro h
  have h1 := Phi_near_one l y hy
  rw [h] at h1
  norm_num at h1

private theorem Phi_differentiableAt (l : ℕ) (y : ℂ) (hy : 2 * ‖y‖ ≤ l + 1) : DifferentiableAt ℂ (Phi l) y := by
  have hball : y ∈ Metric.ball (0 : ℂ) (l + 2) := by
    rw [mem_ball_zero_iff]
    linarith [norm_nonneg y, Nat.cast_nonneg (α := ℝ) l]
  have hF : (0 : ℝ) < ((2 * l + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : ((l : ℝ) + 2) / (4 * l + 6) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hd : DifferentiableOn ℂ (Phi l) (Metric.ball (0 : ℂ) (l + 2)) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n => ((2 * l + 1)! : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun n => by fun_prop) Metric.isOpen_ball ?_
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := Phi_term_bound l n w
    rw [norm_mul, Complex.norm_natCast] at h1
    rw [le_inv_mul_iff₀ hF]
    refine h1.trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ hq) n)
    gcongr
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hball)

end Radial

/-! ### Integrals over the unit sphere -/

section Sphere

open scoped Nat ComplexConjugate InnerProductSpace

private abbrev Sph : Type := Metric.sphere (0 : E3) 1

private abbrev LS : Type := Lp ℂ 2 sphereMeasure

/-- Null vectors with a degree. -/
private abbrev Idx : Type := ℕ × {z : Fin 3 → ℂ // ∑ i, z i ^ 2 = 0}

@[local fun_prop]
private theorem continuous_cdot (w : Fin 3 → ℂ) : Continuous (cdot w) := by
  unfold cdot
  fun_prop

@[local fun_prop]
private theorem continuous_planeWave (w : Fin 3 → ℂ) : Continuous (planeWave w) := by
  unfold planeWave
  fun_prop

private theorem conj_cdot (w : Fin 3 → ℂ) (x : E3) : conj (cdot w x) = cdot (fun i => conj (w i)) x := by
  simp [cdot]

private theorem null_conj {z : Fin 3 → ℂ} (hz : ∑ i, z i ^ 2 = 0) : ∑ i, (conj (z i)) ^ 2 = 0 := by
  have := congrArg conj hz
  simpa using this

private theorem sph_norm (θ : Sph) : ‖(θ : E3)‖ = 1 := by simpa using θ.2

private theorem sph_sq (θ : Sph) : ∑ i, (((θ : E3) i : ℝ) : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (θ : E3)
  rw [sph_norm] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  exact_mod_cast h.symm

private theorem sph_abs_le (θ : Sph) (i : Fin 3) : ‖(((θ : E3) i : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (θ : E3) i).trans (sph_norm θ).le

private theorem norm_cdot_le (w : Fin 3 → ℂ) (θ : Sph) : ‖cdot w (θ : E3)‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (sph_abs_le θ i)

private theorem cdot_add_smul (w p : Fin 3 → ℂ) (s : ℂ) (x : E3) :
    cdot (fun i => w i + s * p i) x = cdot w x + s * cdot p x := by
  simp only [cdot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integrable_cont (f : Sph → ℂ) (hf : Continuous f) : Integrable f sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The moment of the normal component, by differentiation of the plane wave formula in the wave vector. -/
private theorem integral_normal (w p z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (hp : ∑ i, p i * w i = 0) (l : ℕ)
    (hw : 2 * ‖∑ i, w i ^ 2‖ ≤ l + 1) :
    ∫ θ : Sph, cdot p (θ : E3) * planeWave w (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure =
      (l ! : ℂ) * (l * (2 * ∑ i, w i * z i) ^ (l - 1) * (2 * ∑ i, p i * z i)) * Phi l (∑ i, w i ^ 2) := by
  set Q : ℂ := ∑ i, w i ^ 2 with hQ
  set P : ℂ := ∑ i, p i ^ 2 with hP
  have hform : ∀ s : ℂ, ∫ θ : Sph, planeWave (fun i => w i + s * p i) (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure =
      (l ! : ℂ) * (2 * ∑ i, w i * z i + s * (2 * ∑ i, p i * z i)) ^ l * Phi l (Q + s ^ 2 * P) := by
    intro s
    have h := integral_sphere_planeWave_mul_cdot_pow (fun i => w i + s * p i) z hz l
    have h1 : ∑ i, (w i + s * p i) ^ 2 = Q + s ^ 2 * P := by
      have h2 : ∑ i, (w i + s * p i) ^ 2 = ∑ i, w i ^ 2 + 2 * s * ∑ i, p i * w i + s ^ 2 * ∑ i, p i ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hp, mul_zero, add_zero]
    have h3 : 2 * ∑ i, (w i + s * p i) * z i = 2 * ∑ i, w i * z i + s * (2 * ∑ i, p i * z i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h3] at h
    exact h
  -- the derivative of the closed form
  have hR : HasDerivAt (fun s : ℂ => (l ! : ℂ) * (2 * ∑ i, w i * z i + s * (2 * ∑ i, p i * z i)) ^ l * Phi l (Q + s ^ 2 * P))
      ((l ! : ℂ) * (l * (2 * ∑ i, w i * z i) ^ (l - 1) * (2 * ∑ i, p i * z i)) * Phi l Q) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 * ∑ i, w i * z i + s * (2 * ∑ i, p i * z i)) (2 * ∑ i, p i * z i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (2 * ∑ i, p i * z i)).const_add (2 * ∑ i, w i * z i)
    have h2 : HasDerivAt (fun s : ℂ => Q + s ^ 2 * P) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).mul_const P).const_add Q
    have h3 : HasDerivAt (Phi l) (deriv (Phi l) Q) (Q + (0 : ℂ) ^ 2 * P) := by
      have := (Phi_differentiableAt l Q hw).hasDerivAt
      simpa using this
    have h4 : HasDerivAt (fun s : ℂ => Phi l (Q + s ^ 2 * P)) (deriv (Phi l) Q * 0) 0 :=
      HasDerivAt.comp (h₂ := Phi l) (h := fun s : ℂ => Q + s ^ 2 * P) (0 : ℂ) h3 h2
    have h5 := ((h1.pow l).const_mul (l ! : ℂ)).mul h4
    convert h5 using 1
    simp
  -- the derivative under the integral
  have hL : HasDerivAt (fun s : ℂ => ∫ θ : Sph, planeWave (fun i => w i + s * p i) (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure)
      (∫ θ : Sph, cdot p (θ : E3) * planeWave (fun i => w i + (0 : ℂ) * p i) (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℂ) (θ : Sph) => planeWave (fun i => w i + s * p i) (θ : E3) * cdot z (θ : E3) ^ l)
      (F' := fun (s : ℂ) (θ : Sph) => cdot p (θ : E3) * planeWave (fun i => w i + s * p i) (θ : E3) * cdot z (θ : E3) ^ l)
      (bound := fun _ => (∑ i, ‖p i‖) * Real.exp (∑ i, ‖w i‖ + ∑ i, ‖p i‖) * (∑ i, ‖z i‖) ^ l)
      (Metric.ball_mem_nhds (0 : ℂ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun s => (integrable_cont _ (by fun_prop)).aestronglyMeasurable
    · exact integrable_cont _ (by fun_prop)
    · exact (integrable_cont _ (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ s hs => ?_
      rw [mem_ball_zero_iff] at hs
      rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖planeWave (fun i => w i + s * p i) (θ : E3)‖ ≤ Real.exp (∑ i, ‖w i‖ + ∑ i, ‖p i‖) := by
        rw [planeWave, Complex.norm_exp]
        refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
        rw [cdot_add_smul]
        refine (norm_add_le _ _).trans (add_le_add (norm_cdot_le w θ) ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans (norm_cdot_le p θ)
      gcongr
      · exact norm_cdot_le p θ
      · exact norm_cdot_le z θ
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun θ s _ => ?_
      have h1 : HasDerivAt (fun s : ℂ => cdot w (θ : E3) + s * cdot p (θ : E3)) (cdot p (θ : E3)) s := by
        simpa using ((hasDerivAt_id s).mul_const (cdot p (θ : E3))).const_add (cdot w (θ : E3))
      have h2 := (h1.cexp).mul_const (cdot z (θ : E3) ^ l)
      simp only [planeWave, cdot_add_smul]
      convert h2 using 1
      ring
  have hfun : (fun s : ℂ => ∫ θ : Sph, planeWave (fun i => w i + s * p i) (θ : E3) * cdot z (θ : E3) ^ l ∂sphereMeasure) =
      fun s : ℂ => (l ! : ℂ) * (2 * ∑ i, w i * z i + s * (2 * ∑ i, p i * z i)) ^ l * Phi l (Q + s ^ 2 * P) := funext hform
  rw [hfun] at hL
  have := hL.unique hR
  simpa using this

/-- A continuous function on the sphere as a square-integrable one. -/
private noncomputable def toLS : C(Sph, ℂ) →ₗ[ℂ] LS := (ContinuousMap.toLp (E := ℂ) 2 sphereMeasure ℂ).toLinearMap

private theorem inner_toLS (f g : C(Sph, ℂ)) : ⟪toLS f, toLS g⟫_ℂ = ∫ θ, g θ * conj (f θ) ∂sphereMeasure :=
  ContinuousMap.inner_toLp _ f g

/-- Three square-integrable components. -/
private abbrev LV : Type := PiLp 2 (fun _ : Fin 3 => LS)

private noncomputable def toLV (f : Fin 3 → C(Sph, ℂ)) : LV := WithLp.toLp 2 fun j => toLS (f j)

private theorem inner_toLV (f g : Fin 3 → C(Sph, ℂ)) :
    ⟪toLV f, toLV g⟫_ℂ = ∫ θ, ∑ j, g j θ * conj (f j θ) ∂sphereMeasure := by
  rw [PiLp.inner_apply, integral_finsetSum _ fun j _ => integrable_cont _ (by fun_prop)]
  exact Finset.sum_congr rfl fun j _ => inner_toLS _ _

/-- The conjugate power of a null form. -/
private noncomputable def eL (i : Idx) : LS := toLS ⟨fun θ => conj (cdot i.2.1 (θ : E3) ^ i.1), by fun_prop⟩

/-- The surface gradient of the conjugate power of a null form. -/
private noncomputable def vL (i : Idx) : LV := toLV fun j => ⟨fun θ => conj ((i.1 : ℂ) *
  (cdot i.2.1 (θ : E3) ^ (i.1 - 1) * i.2.1 j - cdot i.2.1 (θ : E3) ^ i.1 * (((θ : E3) j : ℝ) : ℂ))), by fun_prop⟩

private theorem moment_two (z z' : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (hz' : ∑ i, z' i ^ 2 = 0) (l l' : ℕ) :
    ∫ θ : Sph, conj (cdot z' (θ : E3) ^ l') * cdot z (θ : E3) ^ l ∂sphereMeasure =
      if l = l' then (l ! : ℂ) ^ 2 * (2 * ∑ i, z i * conj (z' i)) ^ l / ((2 * l + 1)! : ℂ) else 0 := by
  rw [← integral_sphere_cdot_pow_mul_cdot_pow z (fun i => conj (z' i)) hz (null_conj hz') l l']
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [map_pow, conj_cdot]
  ring

private theorem gram_e (i j : Idx) : ⟪eL i, eL j⟫_ℂ =
    if i.1 = j.1 then (i.1 ! : ℂ) ^ 2 * (2 * ∑ k, i.2.1 k * conj (j.2.1 k)) ^ i.1 / ((2 * i.1 + 1)! : ℂ) else 0 := by
  rw [← moment_two i.2.1 j.2.1 i.2.2 j.2.2, eL, eL, inner_toLS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [ContinuousMap.coe_mk, Complex.conj_conj]

private theorem gram_e_ne (i j : Idx) (h : i.1 ≠ j.1) : ⟪eL i, eL j⟫_ℂ = 0 := by
  rw [gram_e, if_neg h]

private theorem gram_v (i j : Idx) : ⟪vL i, vL j⟫_ℂ = (((i.1 : ℝ) * (i.1 + 1) : ℝ) : ℂ) * ⟪eL i, eL j⟫_ℂ := by
  obtain ⟨l, z, hz⟩ := i
  obtain ⟨l', z', hz'⟩ := j
  rw [gram_e, vL, vL, inner_toLV]
  simp only [ContinuousMap.coe_mk, Complex.conj_conj]
  rcases l with _ | m
  · simp
  rcases l' with _ | n
  · simp
  have hpt : ∀ θ : Sph, ∑ k, conj (((n + 1 : ℕ) : ℂ) *
        (cdot z' (θ : E3) ^ (n + 1 - 1) * z' k - cdot z' (θ : E3) ^ (n + 1) * (((θ : E3) k : ℝ) : ℂ))) *
        (((m + 1 : ℕ) : ℂ) * (cdot z (θ : E3) ^ (m + 1 - 1) * z k - cdot z (θ : E3) ^ (m + 1) * (((θ : E3) k : ℝ) : ℂ))) =
      ((n + 1 : ℂ) * (m + 1) * ∑ k, z k * conj (z' k)) * (conj (cdot z' (θ : E3) ^ n) * cdot z (θ : E3) ^ m) -
        ((n + 1 : ℂ) * (m + 1)) * (conj (cdot z' (θ : E3) ^ (n + 1)) * cdot z (θ : E3) ^ (m + 1)) := by
    intro θ
    have h3 := sph_sq θ
    have h1 : ∑ k, z k * (((θ : E3) k : ℝ) : ℂ) = cdot z (θ : E3) := rfl
    have h2 : ∑ k, conj (z' k) * (((θ : E3) k : ℝ) : ℂ) = conj (cdot z' (θ : E3)) := by rw [conj_cdot]; rfl
    simp only [map_mul, map_sub, map_pow, Complex.conj_natCast, Complex.conj_ofReal, Nat.add_sub_cancel]
    generalize cdot z (θ : E3) = cc at *
    generalize conj (cdot z' (θ : E3)) = dd at *
    simp only [Fin.sum_univ_three] at *
    push_cast
    linear_combination ((n + 1 : ℂ) * (m + 1)) * (-(cc ^ m * dd ^ (n + 1)) * h1 - cc ^ (m + 1) * dd ^ n * h2 +
      cc ^ (m + 1) * dd ^ (n + 1) * h3)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub
    ((integrable_cont _ (by fun_prop)).const_mul _) ((integrable_cont _ (by fun_prop)).const_mul _),
    integral_const_mul, integral_const_mul, moment_two z z' hz hz', moment_two z z' hz hz']
  by_cases hmn : m = n
  · subst hmn
    simp only [if_true]
    have hf : (((2 * (m + 1) + 1)! : ℕ) : ℂ) = (2 * m + 3) * ((2 * m + 2) * ((2 * m + 1)! : ℂ)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hg : (((m + 1)! : ℕ) : ℂ) = (m + 1) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h0 : ((2 * m + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
    have h2 : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
    have hA : ((2 * m + 1)! : ℂ)⁻¹ =
        (2 * m + 3) * (2 * m + 2) * ((2 * m + 3) * ((2 * m + 2) * ((2 * m + 1)! : ℂ)))⁻¹ := by
      rw [← mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h1 h2), one_mul]
    rw [hf, hg]
    simp only [div_eq_mul_inv]
    rw [hA]
    generalize ((2 * (m : ℂ) + 3) * ((2 * m + 2) * ((2 * m + 1)! : ℂ)))⁻¹ = uu
    push_cast
    ring
  · simp [hmn]

private theorem norm_waveVec_le (α : ℝ) (i : Fin 3) : ‖waveVec 1 1 α i‖ ≤ 1 := by
  have h1 : ‖(Real.cos α : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact Real.abs_cos_le_one α
  have h2 : ‖(Real.sin α : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact Real.abs_sin_le_one α
  fin_cases i
  · simpa [waveVec] using h1
  · simpa [waveVec] using h2
  · simp [waveVec]

private theorem waveVec_null (α : ℝ) : ∑ i, waveVec 1 1 α i ^ 2 = 0 := by
  have h : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq α
  simp only [waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) * Complex.I_sq - h

private theorem inner_eL (i : Idx) (v : LS) : ⟪eL i, v⟫_ℂ = ∫ θ, v θ * cdot i.2.1 (θ : E3) ^ i.1 ∂sphereMeasure := by
  rw [L2.inner_def]
  have h := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) sphereMeasure
    (⟨fun θ => conj (cdot i.2.1 (θ : E3) ^ i.1), by fun_prop⟩ : C(Sph, ℂ))
  refine integral_congr_ae ?_
  filter_upwards [h] with θ hθ
  have h2 : (eL i : Sph → ℂ) θ = conj (cdot i.2.1 (θ : E3) ^ i.1) := hθ
  rw [h2]
  simp

/-- The powers of null forms are total. -/
private theorem total_e (v : LS) (hv : ∀ i, ⟪eL i, v⟫_ℂ = 0) : v = 0 := by
  refine harm_total v fun m i => ?_
  have hint : Integrable (v : Sph → ℂ) sphereMeasure := (Lp.memLp v).integrable (by norm_num)
  have hc : ∀ n : ℕ, Continuous fun q : Sph × ℝ => conj (cdot (waveVec 1 1 q.2) (q.1 : E3) ^ n / (n ! : ℂ) * cexp (-(I * m * q.2))) := by
    intro n
    have h1 : Continuous fun q : Sph × ℝ => cdot (waveVec 1 1 q.2) (q.1 : E3) := by
      simp only [cdot, waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fun_prop
    fun_prop
  set n : ℕ := deg m i with hn
  let ker : Sph → ℝ → ℂ := fun θ α => conj (cdot (waveVec 1 1 α) (θ : E3) ^ n / (n ! : ℂ) * cexp (-(I * m * α)))
  have hker : ∀ θ α, ker θ α = cdot (fun j => conj (waveVec 1 1 α j)) (θ : E3) ^ n * (conj ((n ! : ℂ)⁻¹ * cexp (-(I * m * α)))) := by
    intro θ α
    simp only [ker, div_eq_mul_inv, map_mul, map_pow, conj_cdot, mul_assoc]
  have hbound : ∀ θ α, ‖ker θ α‖ ≤ 3 ^ n := by
    intro θ α
    have h1 : ‖cdot (waveVec 1 1 α) (θ : E3)‖ ≤ 3 := by
      refine (norm_cdot_le _ θ).trans ((Finset.sum_le_sum fun j _ => norm_waveVec_le α j).trans ?_)
      simp
    have h2 : ‖cexp (-(I * m * α))‖ = 1 := by
      have : -(I * m * α) = ((-(m * α) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h3 : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    simp only [ker, RCLike.norm_conj, norm_mul, norm_div, norm_pow, Complex.norm_natCast, h2, mul_one]
    refine (div_le_self (by positivity) h3).trans ?_
    gcongr
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  haveI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hprod : Integrable (Function.uncurry fun (θ : Sph) (α : ℝ) => v θ * ker θ α) (sphereMeasure.prod ν) := by
    refine Integrable.mul_bdd (c := 3 ^ n) (hint.comp_fst ν) (hc n).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => hbound q.1 q.2
  have hzero : ∀ α : ℝ, ∫ θ, v θ * ker θ α ∂sphereMeasure = 0 := by
    intro α
    have h1 := hv (n, ⟨fun j => conj (waveVec 1 1 α j), null_conj (waveVec_null α)⟩)
    rw [inner_eL] at h1
    simp only [hker, ← mul_assoc]
    rw [integral_mul_const, h1, zero_mul]
  have hharm : ∀ θ : Sph, conj (harm m i (θ : E3)) * v θ =
      conj ((√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ)))) *
        ∫ α, v θ * ker θ α ∂ν := by
    intro θ
    rw [integral_const_mul, integral_conj, harm, intervalIntegral.integral_of_le (by positivity)]
    simp only [map_mul, ν, hn]
    ring
  simp only [hharm]
  rw [integral_const_mul, integral_integral_swap hprod]
  simp only [hzero, integral_zero, mul_zero]

/-! ### Restriction of functions to spheres, and the coefficients of plane waves -/

/-- Restriction to the sphere of radius `r`. -/
private noncomputable def res (r : ℝ) : C(Space3, ℂ) →ₗ[ℂ] LS :=
  toLS ∘ₗ
    { toFun := fun g => ⟨fun θ : Sph => g (r • (θ : E3)), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem inner_eL_res (i : Idx) (r : ℝ) (g : C(Space3, ℂ)) :
    ⟪eL i, res r g⟫_ℂ = ∫ θ : Sph, g (r • (θ : E3)) * cdot i.2.1 (θ : E3) ^ i.1 ∂sphereMeasure := by
  have h : res r g = toLS ⟨fun θ : Sph => g (r • (θ : E3)), by fun_prop⟩ := rfl
  rw [h, eL, inner_toLS]
  simp only [ContinuousMap.coe_mk, Complex.conj_conj]

/-- A component of a vector field. -/
private def comp (j : Fin 3) : C(Space3, Vec3) →ₗ[ℂ] C(Space3, ℂ) where
  toFun g := ⟨fun x => g x j, by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product `x · g(x)`. -/
private def nor : C(Space3, Vec3) →ₗ[ℂ] C(Space3, ℂ) where
  toFun g := ⟨fun x => ∑ j, ((x j : ℝ) : ℂ) * g x j, by fun_prop⟩
  map_add' f g := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The radial part on the sphere of radius `a`. -/
private noncomputable def rad (a : ℝ) : C(Space3, Vec3) →ₗ[ℂ] C(Space3, Vec3) where
  toFun g := ⟨fun x => WithLp.toLp 2 fun j => ((a : ℂ) ^ 2)⁻¹ * nor g x * ((x j : ℝ) : ℂ), by fun_prop⟩
  map_add' f g := by
    ext x j
    simp [mul_add, add_mul]
  map_smul' c g := by
    ext x j
    simp only [map_smul, ContinuousMap.coe_mk, ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Restriction of the three components. -/
private noncomputable def resV (r : ℝ) : C(Space3, Vec3) →ₗ[ℂ] LV where
  toFun g := WithLp.toLp 2 fun j => res r (comp j g)
  map_add' f g := by
    ext1 j
    simp
  map_smul' c g := by
    ext1 j
    simp

private theorem inner_vL_resV (i : Idx) (r : ℝ) (g : C(Space3, Vec3)) :
    ⟪vL i, resV r g⟫_ℂ = ∫ θ : Sph, (i.1 : ℂ) * (cdot i.2.1 (θ : E3) ^ (i.1 - 1) * ∑ j, i.2.1 j * g (r • (θ : E3)) j -
      cdot i.2.1 (θ : E3) ^ i.1 * ∑ j, (((θ : E3) j : ℝ) : ℂ) * g (r • (θ : E3)) j) ∂sphereMeasure := by
  have h : resV r g = toLV fun j => ⟨fun θ : Sph => g (r • (θ : E3)) j, by fun_prop⟩ := rfl
  rw [h, vL, inner_toLV]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [ContinuousMap.coe_mk, Complex.conj_conj, Fin.sum_univ_three]
  ring

/-- The scalar plane wave as a continuous function. -/
private noncomputable def pw (w : Fin 3 → ℂ) : C(Space3, ℂ) := ⟨planeWave w, continuous_planeWave w⟩

/-- The polarized plane wave as a continuous field. -/
private noncomputable def pf (p w : Fin 3 → ℂ) : C(Space3, Vec3) :=
  ⟨fun x => WithLp.toLp 2 fun i => p i * planeWave w x, by fun_prop⟩

private theorem planeWave_smul (w : Fin 3 → ℂ) (r : ℝ) (x : E3) : planeWave w (r • x) = planeWave (fun i => r * w i) x := by
  simp only [planeWave, cdot]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem sq_scale (w : Fin 3 → ℂ) (r : ℝ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y) :
    ∑ i, ((r : ℂ) * w i) ^ 2 = (r : ℂ) ^ 2 * y := by
  rw [← hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The moments of a plane wave. -/
private theorem coef_pw (i : Idx) (r : ℝ) (w : Fin 3 → ℂ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y) :
    ⟪eL i, res r (pw w)⟫_ℂ = (r : ℂ) ^ i.1 * Phi i.1 ((r : ℂ) ^ 2 * y) * ((i.1 ! : ℂ) * (2 * ∑ j, w j * i.2.1 j) ^ i.1) := by
  rw [inner_eL_res]
  have h := integral_sphere_planeWave_mul_cdot_pow (fun j => (r : ℂ) * w j) i.2.1 i.2.2 i.1
  rw [sq_scale w r y hw] at h
  have h1 : 2 * ∑ j, (r : ℂ) * w j * i.2.1 j = (r : ℂ) * (2 * ∑ j, w j * i.2.1 j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_pow] at h
  have h2 : ∀ θ : Sph, pw w (r • (θ : E3)) = planeWave (fun j => (r : ℂ) * w j) (θ : E3) := fun θ => planeWave_smul w r _
  simp only [h2]
  rw [h, Phi]
  ring

/-- The moments of the normal component of a polarized plane wave. -/
private theorem coef_nor (i : Idx) (r : ℝ) (p w : Fin 3 → ℂ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y) (hp : ∑ i, p i * w i = 0)
    (hy : 2 * ‖(r : ℂ) ^ 2 * y‖ ≤ i.1 + 1) :
    ⟪eL i, res r (nor (pf p w))⟫_ℂ = r * ((i.1 ! : ℂ) * (i.1 * (2 * ∑ j, (r : ℂ) * w j * i.2.1 j) ^ (i.1 - 1) *
      (2 * ∑ j, p j * i.2.1 j)) * Phi i.1 ((r : ℂ) ^ 2 * y)) := by
  rw [inner_eL_res]
  have hp' : ∑ j, p j * ((r : ℂ) * w j) = 0 := by
    have : ∑ j, p j * ((r : ℂ) * w j) = r * ∑ j, p j * w j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hp, mul_zero]
  have h := integral_normal (fun j => (r : ℂ) * w j) p i.2.1 i.2.2 hp' i.1 (by rw [sq_scale w r y hw]; exact hy)
  rw [sq_scale w r y hw] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [nor, pf, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, planeWave_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  simp only [cdot, Fin.sum_univ_three]
  ring

/-- The moments of the tangential part of a polarized plane wave. -/
private theorem coef_tan (i : Idx) (hi : i.1 ≠ 0) (r : ℝ) (hr : r ≠ 0) (p w : Fin 3 → ℂ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y) :
    ⟪vL i, resV r (pf p w - rad r (pf p w))⟫_ℂ = i.1 * (∑ j, p j * i.2.1 j) *
        (((i.1 - 1)! : ℂ) * (2 * ∑ j, (r : ℂ) * w j * i.2.1 j) ^ (i.1 - 1) * Phi (i.1 - 1) ((r : ℂ) ^ 2 * y)) -
      i.1 * ((r : ℂ)⁻¹ * ⟪eL i, res r (nor (pf p w))⟫_ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h := integral_sphere_planeWave_mul_cdot_pow (fun j => (r : ℂ) * w j) i.2.1 i.2.2 (i.1 - 1)
  rw [sq_scale w r y hw] at h
  rw [inner_vL_resV, inner_eL_res, Phi, ← h, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_cont _ (by fun_prop))) ((integrable_cont _ (by fun_prop)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have h3 := sph_sq θ
  have h1 : ∑ k, i.2.1 k * (((θ : E3) k : ℝ) : ℂ) = cdot i.2.1 (θ : E3) := rfl
  have hpow : cdot i.2.1 (θ : E3) ^ i.1 = cdot i.2.1 (θ : E3) ^ (i.1 - 1) * cdot i.2.1 (θ : E3) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)]
  simp only [ContinuousMap.sub_apply, PiLp.sub_apply, nor, rad, pf, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    planeWave_smul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hpow]
  generalize cdot i.2.1 (θ : E3) = cc at *
  generalize planeWave (fun j => (r : ℂ) * w j) (θ : E3) = ww
  have hrr : (r : ℂ)⁻¹ * r = 1 := inv_mul_cancel₀ hr'
  generalize (r : ℂ)⁻¹ = rr at *
  generalize ((r : ℂ) ^ 2)⁻¹ = r2 at *
  generalize cc ^ (i.1 - 1) = dd
  simp only [Fin.sum_univ_three] at *
  linear_combination (-((i.1 : ℂ) * dd * (r2 * (r * (θ : E3) 0 * (p 0 * ww) + r * (θ : E3) 1 * (p 1 * ww) +
      r * (θ : E3) 2 * (p 2 * ww)) * r))) * h1 +
    ((i.1 : ℂ) * dd * cc * (r2 * (r * (θ : E3) 0 * (p 0 * ww) + r * (θ : E3) 1 * (p 1 * ww) +
      r * (θ : E3) 2 * (p 2 * ww)) * r)) * h3 +
    ((i.1 : ℂ) * dd * cc * ww * ((θ : E3) 0 * p 0 + (θ : E3) 1 * p 1 + (θ : E3) 2 * p 2)) * hrr

/-- The ratio of the normal to the tangential coefficients. -/
private noncomputable def bet (l : ℕ) (y : ℂ) : ℂ := 2 * l * Phi l y / (Phi (l - 1) y - 2 * l ^ 2 * Phi l y)

private theorem bet_bound (l : ℕ) (hl : l ≠ 0) (y : ℂ) (hy : 2 * ‖y‖ ≤ l) :
    Phi (l - 1) y - 2 * l ^ 2 * Phi l y ≠ 0 ∧ ‖bet l y‖ ^ 2 * (l * (l + 1)) ≤ 2 ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  have hD := Phi_near_one (m + 1) y (by push_cast at hy ⊢; linarith)
  have hE := Phi_near_one m y (by push_cast at hy ⊢; linarith)
  have hf : (((2 * (m + 1) + 1)! : ℕ) : ℂ) = (2 * m + 3) * ((2 * m + 2) * ((2 * m + 1)! : ℂ)) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hF0 : (((2 * (m + 1) + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  set dl : ℂ := (((2 * (m + 1) + 1)! : ℕ) : ℂ) * Phi (m + 1) y - 1 with hdl
  set ep : ℂ := (((2 * m + 1)! : ℕ) : ℂ) * Phi m y - 1 with hep
  have hm2 : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
  have hden : (((2 * (m + 1) + 1)! : ℕ) : ℂ) * (Phi m y - 2 * ((m + 1 : ℕ) : ℂ) ^ 2 * Phi (m + 1) y) =
      (2 * m + 2) * ((m + 2 : ℕ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl) := by
    have h1 : (((2 * (m + 1) + 1)! : ℕ) : ℂ) * Phi m y = (2 * m + 3) * (2 * m + 2) * (1 + ep) := by
      rw [hf, hep]; ring
    have h2 : (((2 * (m + 1) + 1)! : ℕ) : ℂ) * Phi (m + 1) y = 1 + dl := by rw [hdl]; ring
    push_cast
    linear_combination h1 - 2 * ((m : ℂ) + 1) ^ 2 * h2
  have hlow : ((4 * m + 10 : ℕ) : ℝ) / 7 ≤ ‖((m + 2 : ℕ) : ℂ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl‖ := by
    have h1 : ‖((2 * m + 3 : ℕ) : ℂ) * ep‖ ≤ (2 * m + 3 : ℕ) * (1 / 7) := by
      rw [norm_mul, Complex.norm_natCast]; gcongr
    have h2 : ‖((m + 1 : ℕ) : ℂ) * dl‖ ≤ (m + 1 : ℕ) * (1 / 7) := by
      rw [norm_mul, Complex.norm_natCast]; gcongr
    have h3 : ‖((m + 2 : ℕ) : ℂ)‖ = (m + 2 : ℕ) := Complex.norm_natCast _
    have h4 : ‖((m + 2 : ℕ) : ℂ)‖ ≤ ‖((m + 2 : ℕ) : ℂ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl‖ +
        ‖((2 * m + 3 : ℕ) : ℂ) * ep‖ + ‖((m + 1 : ℕ) : ℂ) * dl‖ := by
      calc _ = ‖(((m + 2 : ℕ) : ℂ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl) - (2 * m + 3 : ℕ) * ep + (m + 1 : ℕ) * dl‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [h3] at h4
    push_cast at *
    linarith
  have hlow0 : ((m + 2 : ℕ) : ℂ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) hlow
  have hne : Phi m y - 2 * ((m + 1 : ℕ) : ℂ) ^ 2 * Phi (m + 1) y ≠ 0 := by
    intro h
    rw [h, mul_zero] at hden
    exact mul_ne_zero hm2 hlow0 hden.symm
  refine ⟨hne, ?_⟩
  have hb : bet (m + 1) y = (1 + dl) / ((m + 2 : ℕ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl) := by
    rw [bet, Nat.add_sub_cancel, div_eq_div_iff hne hlow0]
    refine mul_left_cancel₀ (mul_ne_zero hF0 hm2) ?_
    have h2 : (((2 * (m + 1) + 1)! : ℕ) : ℂ) * Phi (m + 1) y = 1 + dl := by rw [hdl]; ring
    calc _ = 2 * ((m + 1 : ℕ) : ℂ) * ((((2 * (m + 1) + 1)! : ℕ) : ℂ) * Phi (m + 1) y) *
          ((2 * m + 2) * ((m + 2 : ℕ) + (2 * m + 3 : ℕ) * ep - (m + 1 : ℕ) * dl)) := by ring
      _ = _ := by
        rw [h2, ← hden]
        push_cast
        ring
  have hnum : ‖1 + dl‖ ≤ 8 / 7 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hbn : ‖bet (m + 1) y‖ ≤ 2 / (m + 2) := by
    rw [hb, norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlow) (by positivity)]
    push_cast at hlow ⊢
    nlinarith [norm_nonneg (1 + dl), Nat.cast_nonneg (α := ℝ) m]
  calc _ ≤ (2 / ((m : ℝ) + 2)) ^ 2 * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by gcongr
    _ ≤ 2 ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Normal against tangential moments, for one polarized plane wave. -/
private theorem coef_nor_eq (i : Idx) (hi : i.1 ≠ 0) (r : ℝ) (hr : r ≠ 0) (p w : Fin 3 → ℂ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y)
    (hp : ∑ i, p i * w i = 0) (hy : 2 * ‖(r : ℂ) ^ 2 * y‖ ≤ i.1) :
    ⟪eL i, res r (nor (pf p w))⟫_ℂ = r * bet i.1 ((r : ℂ) ^ 2 * y) * ⟪vL i, resV r (pf p w - rad r (pf p w))⟫_ℂ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 := (bet_bound i.1 hi _ hy).1
  have hfac : (i.1 ! : ℂ) = i.1 * ((i.1 - 1)! : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred hi).symm
  rw [coef_tan i hi r hr p w y hw, coef_nor i r p w y hw hp (hy.trans (by linarith)), bet, hfac, inv_mul_cancel_left₀ hr']
  generalize Phi i.1 ((r : ℂ) ^ 2 * y) = aa at *
  generalize Phi (i.1 - 1) ((r : ℂ) ^ 2 * y) = bb at *
  rw [mul_div_assoc', div_mul_eq_mul_div, eq_div_iff h1]
  ring

/-- The ratio of the coefficients of a wave on two spheres. -/
private noncomputable def rat (r a : ℝ) (y : ℂ) (l : ℕ) : ℂ :=
  ((r : ℂ) ^ l * Phi l ((r : ℂ) ^ 2 * y)) / ((a : ℂ) ^ l * Phi l ((a : ℂ) ^ 2 * y))

private theorem rat_bound (r a : ℝ) (hr : 0 ≤ r) (hra : r ≤ a) (ha : 0 < a) (y : ℂ) (l : ℕ)
    (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ l + 1) : ‖rat r a y l‖ ^ 2 ≤ 2 ^ 2 := by
  have hyr : 2 * ‖(r : ℂ) ^ 2 * y‖ ≤ l + 1 := by
    refine le_trans ?_ hy
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_pos ha]
    gcongr
  have h1 := Phi_near_one l _ hyr
  have h2 := Phi_near_one l _ hy
  have hF : (0 : ℝ) < ((2 * l + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : ((2 * l + 1)! : ℝ) * ‖Phi l ((r : ℂ) ^ 2 * y)‖ ≤ 8 / 7 := by
    have h := norm_le_norm_add_norm_sub' (((2 * l + 1)! : ℂ) * Phi l ((r : ℂ) ^ 2 * y)) 1
    rw [norm_mul, Complex.norm_natCast, norm_one] at h
    linarith
  have h4 : 6 / 7 ≤ ((2 * l + 1)! : ℝ) * ‖Phi l ((a : ℂ) ^ 2 * y)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (((2 * l + 1)! : ℂ) * Phi l ((a : ℂ) ^ 2 * y))
    rw [norm_mul, Complex.norm_natCast, norm_one, norm_sub_rev] at h
    linarith
  have h5 : ‖Phi l ((r : ℂ) ^ 2 * y)‖ ≤ 2 * ‖Phi l ((a : ℂ) ^ 2 * y)‖ := by
    refine le_of_mul_le_mul_left ?_ hF
    linarith
  have h6 : 0 < ‖Phi l ((a : ℂ) ^ 2 * y)‖ := norm_pos_iff.2 (Phi_ne_zero l _ hy)
  have h7 : ‖rat r a y l‖ ≤ 2 := by
    rw [rat, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr, abs_of_pos ha, div_le_iff₀ (by positivity)]
    calc _ ≤ a ^ l * (2 * ‖Phi l ((a : ℂ) ^ 2 * y)‖) := by gcongr
      _ = _ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) h7 2

private theorem coef_pw_eq (i : Idx) (r a : ℝ) (ha : 0 < a) (w : Fin 3 → ℂ) (y : ℂ) (hw : ∑ i, w i ^ 2 = y)
    (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ i.1 + 1) :
    ⟪eL i, res r (pw w)⟫_ℂ = rat r a y i.1 * ⟪eL i, res a (pw w)⟫_ℂ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := Phi_ne_zero i.1 _ hy
  have h2 : ∀ nr na cc : ℂ, na ≠ 0 → nr * cc = nr / na * (na * cc) := fun nr na cc h => by
    rw [← mul_assoc, div_mul_cancel₀ _ h]
  rw [coef_pw i r w y hw, coef_pw i a w y hw, rat]
  exact h2 _ _ _ (mul_ne_zero (pow_ne_zero _ ha') h1)

/-! ### The estimates on spheres -/

/-- Duality against the powers of null forms, with factors that depend on the degree only. -/
private theorem dual_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (E : Idx → F) (κ : ℕ → ℝ)
    (hE : ∀ i j, ⟪E i, E j⟫_ℂ = (κ i.1 : ℂ) * ⟪eL i, eL j⟫_ℂ) (c : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ l, ‖c l‖ ^ 2 * κ l ≤ C ^ 2) (v : LS) (u : F) (hu : ∀ i, ⟪eL i, v⟫_ℂ = c i.1 * ⟪E i, u⟫_ℂ) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine norm_le_of_dual (fun i : Idx => i.1) eL (fun i => conj (c i.1) • E i) C hC gram_e_ne
    (fun l => ‖c l‖ ^ 2 * κ l) hc ?_ total_e v u ?_
  · intro i j
    rw [inner_smul_left, inner_smul_right, hE, Complex.conj_conj]
    by_cases hij : i.1 = j.1
    · rw [← hij]
      have h := Complex.mul_conj (c i.1)
      rw [Complex.normSq_eq_norm_sq] at h
      push_cast at h ⊢
      rw [← h]
      ring
    · rw [gram_e_ne i j hij]
      ring
  · intro i
    rw [inner_smul_left, Complex.conj_conj, hu]

/-- Finite sums of plane waves with `w·w = y`. -/
private noncomputable def Sc (y : ℂ) : Submodule ℂ C(Space3, ℂ) :=
  Submodule.span ℂ {g | ∃ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = y ∧ g = pw w}

/-- Finite sums of divergence free plane waves with `w·w = y`. -/
private noncomputable def Sv (y : ℂ) : Submodule ℂ C(Space3, Vec3) :=
  Submodule.span ℂ {g | ∃ p w : Fin 3 → ℂ, ∑ i, w i ^ 2 = y ∧ ∑ i, p i * w i = 0 ∧ g = pf p w}

private theorem comp_mem (y : ℂ) (j : Fin 3) (g : C(Space3, Vec3)) (hg : g ∈ Sv y) : comp j g ∈ Sc y := by
  have h : Sv y ≤ (Sc y).comap (comp j) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, w, hw, -, rfl⟩
    have h1 : comp j (pf p w) = p j • pw w := rfl
    change comp j (pf p w) ∈ Sc y
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  exact h hg

private theorem coef_Sc (i : Idx) (r a : ℝ) (ha : 0 < a) (y : ℂ) (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ i.1 + 1)
    (g : C(Space3, ℂ)) (hg : g ∈ Sc y) : ⟪eL i, res r g⟫_ℂ = rat r a y i.1 * ⟪eL i, res a g⟫_ℂ := by
  have h := LinearMap.eqOn_span (f := (innerₛₗ ℂ (eL i)) ∘ₗ res r) (g := rat r a y i.1 • ((innerₛₗ ℂ (eL i)) ∘ₗ res a))
    (s := {g | ∃ w : Fin 3 → ℂ, ∑ i, w i ^ 2 = y ∧ g = pw w}) (by
      rintro _ ⟨w, hw, rfl⟩
      exact coef_pw_eq i r a ha w y hw hy)
  exact h hg

private theorem coef_Sv (i : Idx) (hi : i.1 ≠ 0) (r : ℝ) (hr : r ≠ 0) (y : ℂ) (hy : 2 * ‖(r : ℂ) ^ 2 * y‖ ≤ i.1)
    (g : C(Space3, Vec3)) (hg : g ∈ Sv y) :
    ⟪eL i, res r (nor g)⟫_ℂ = r * bet i.1 ((r : ℂ) ^ 2 * y) * ⟪vL i, resV r (g - rad r g)⟫_ℂ := by
  have h := LinearMap.eqOn_span (f := (innerₛₗ ℂ (eL i)) ∘ₗ res r ∘ₗ nor)
    (g := (r * bet i.1 ((r : ℂ) ^ 2 * y)) • ((innerₛₗ ℂ (vL i)) ∘ₗ resV r ∘ₗ (LinearMap.id - rad r)))
    (s := {g | ∃ p w : Fin 3 → ℂ, ∑ i, w i ^ 2 = y ∧ ∑ i, p i * w i = 0 ∧ g = pf p w}) (by
      rintro _ ⟨p, w, hw, hp, rfl⟩
      exact coef_nor_eq i hi r hr p w y hw hp hy)
  exact h hg

/-- The scalar estimate: apart from the low degrees, the values on a sphere bound the values on the smaller spheres. -/
private theorem scalar_estimate (r0 r a : ℝ) (hr0 : 0 < r0) (hr : 0 ≤ r) (hra : r ≤ a) (ha : 0 < a) (y : ℂ) (l0 : ℕ)
    (h0 : 2 * ‖(r0 : ℂ) ^ 2 * y‖ ≤ 1) (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ l0) (g : C(Space3, ℂ)) (hg : g ∈ Sc y)
    (hlow : ∀ i : Idx, i.1 < l0 → ⟪eL i, res r0 g⟫_ℂ = 0) : ‖res r g‖ ≤ 2 * ‖res a g‖ := by
  refine dual_bound eL (fun _ => 1) (fun i j => by simp) (fun l => if l < l0 then 0 else rat r a y l) 2 (by norm_num) ?_ _ _ ?_
  · intro l
    by_cases hl : l < l0
    · simp [hl]
    · simp only [hl, if_false, mul_one]
      have hl' : (l0 : ℝ) ≤ l := by exact_mod_cast not_lt.1 hl
      exact rat_bound r a hr hra ha y l (by linarith)
  · intro i
    by_cases hl : i.1 < l0
    · simp only [hl, if_true, zero_mul]
      rw [coef_Sc i r r0 hr0 y (h0.trans (by linarith [Nat.cast_nonneg (α := ℝ) i.1])) g hg, hlow i hl, mul_zero]
    · simp only [hl, if_false]
      have hl' : (l0 : ℝ) ≤ i.1 := by exact_mod_cast not_lt.1 hl
      exact coef_Sc i r a ha y (by linarith) g hg

/-- The normal component is bounded by the tangential part, apart from the low degrees. -/
private theorem normal_estimate (a : ℝ) (ha : 0 < a) (y : ℂ) (l0 : ℕ) (hl0 : l0 ≠ 0) (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ l0)
    (g : C(Space3, Vec3)) (hg : g ∈ Sv y) (hlow : ∀ i : Idx, i.1 < l0 → ⟪eL i, res a (nor g)⟫_ℂ = 0) :
    ‖res a (nor g)‖ ≤ 2 * (a * ‖resV a (g - rad a g)‖) := by
  have h1 : a * ‖resV a (g - rad a g)‖ = ‖(a : ℂ) • resV a (g - rad a g)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [h1]
  refine dual_bound vL (fun l => (l : ℝ) * (l + 1)) gram_v
    (fun l => if l < l0 then 0 else bet l ((a : ℂ) ^ 2 * y)) 2 (by norm_num) ?_ _ _ ?_
  · intro l
    by_cases hl : l < l0
    · simp [hl]
    · simp only [hl, if_false]
      have hl' : (l0 : ℝ) ≤ l := by exact_mod_cast not_lt.1 hl
      exact (bet_bound l (by omega) _ (hy.trans hl')).2
  · intro i
    by_cases hl : i.1 < l0
    · simp only [hl, if_true, zero_mul]
      exact hlow i hl
    · simp only [hl, if_false]
      have hl' : (l0 : ℝ) ≤ i.1 := by exact_mod_cast not_lt.1 hl
      rw [coef_Sv i (by omega) a ha.ne' y (hy.trans hl') g hg, inner_smul_right]
      ring

/-- The radial part is bounded by the normal component. -/
private theorem rad_estimate (a : ℝ) (ha : 0 < a) (g : C(Space3, Vec3)) :
    ‖resV a (rad a g)‖ ≤ 2 * (a⁻¹ * ‖res a (nor g)‖) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : ∀ j, ‖res a (comp j (rad a g))‖ ≤ a⁻¹ * ‖res a (nor g)‖ := by
    intro j
    have h2 : a⁻¹ * ‖res a (nor g)‖ = ‖((a : ℂ)⁻¹) • res a (nor g)‖ := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    rw [h2, ← map_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) sphereMeasure
      (⟨fun θ : Sph => comp j (rad a g) (a • (θ : E3)), by fun_prop⟩ : C(Sph, ℂ))
    have h4 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) sphereMeasure
      (⟨fun θ : Sph => ((a : ℂ)⁻¹ • nor g) (a • (θ : E3)), by fun_prop⟩ : C(Sph, ℂ))
    filter_upwards [h3, h4] with θ h5 h6
    have h5' : (res a (comp j (rad a g)) : Sph → ℂ) θ = comp j (rad a g) (a • (θ : E3)) := h5
    have h6' : (res a ((a : ℂ)⁻¹ • nor g) : Sph → ℂ) θ = ((a : ℂ)⁻¹ • nor g) (a • (θ : E3)) := h6
    rw [h5', h6']
    have h7 : comp j (rad a g) (a • (θ : E3)) = ((a : ℂ)⁻¹ • nor g) (a • (θ : E3)) * (((θ : E3) j : ℝ) : ℂ) := by
      have h8 : ((a : ℂ) ^ 2)⁻¹ * a = (a : ℂ)⁻¹ := by field_simp
      change ((a : ℂ) ^ 2)⁻¹ * nor g (a • (θ : E3)) * ((a * (θ : E3) j : ℝ) : ℂ) =
        (a : ℂ)⁻¹ * nor g (a • (θ : E3)) * (((θ : E3) j : ℝ) : ℂ)
      rw [Complex.ofReal_mul]
      linear_combination nor g (a • (θ : E3)) * (((θ : E3) j : ℝ) : ℂ) * h8
    rw [h7, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (sph_abs_le θ j)
  have h8 : ‖resV a (rad a g)‖ ^ 2 ≤ (2 * (a⁻¹ * ‖res a (nor g)‖)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc _ ≤ ∑ _j : Fin 3, (a⁻¹ * ‖res a (nor g)‖) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg (a⁻¹ * ‖res a (nor g)‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h8

/-- The vector estimate: apart from the low degrees, the tangential part on a sphere bounds the field on the smaller spheres. -/
private theorem vector_estimate (r0 r a : ℝ) (hr0 : 0 < r0) (hr : 0 ≤ r) (hra : r ≤ a) (ha : 0 < a) (y : ℂ) (l0 : ℕ)
    (hl0 : l0 ≠ 0) (h0 : 2 * ‖(r0 : ℂ) ^ 2 * y‖ ≤ 1) (hy : 2 * ‖(a : ℂ) ^ 2 * y‖ ≤ l0) (g : C(Space3, Vec3)) (hg : g ∈ Sv y)
    (hlow : ∀ i : Idx, i.1 < l0 → ∀ j, ⟪eL i, res r0 (comp j g)⟫_ℂ = 0)
    (hlow' : ∀ i : Idx, i.1 < l0 → ⟪eL i, res a (nor g)⟫_ℂ = 0) :
    ‖resV r g‖ ≤ 10 * ‖resV a (g - rad a g)‖ := by
  have h1 : ‖resV r g‖ ≤ 2 * ‖resV a g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (scalar_estimate r0 r a hr0 hr hra ha y l0 h0 hy (comp j g) (comp_mem y j g hg)
      fun i hi => hlow i hi j) 2
  have h2 : ‖resV a g‖ ≤ ‖resV a (g - rad a g)‖ + ‖resV a (rad a g)‖ := by
    have : resV a g = resV a (g - rad a g) + resV a (rad a g) := by rw [← map_add, sub_add_cancel]
    rw [this]
    exact norm_add_le _ _
  have h3 := rad_estimate a ha g
  have h4 := normal_estimate a ha y l0 hl0 hy g hg hlow'
  have h5 : a⁻¹ * ‖res a (nor g)‖ ≤ 2 * ‖resV a (g - rad a g)‖ := by
    calc _ ≤ a⁻¹ * (2 * (a * ‖resV a (g - rad a g)‖)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- The powers of null forms of low degree lie in a space of finite dimension. -/
private theorem low_degree (l0 : ℕ) : ∃ H : Submodule ℂ LS, FiniteDimensional ℂ H ∧ ∀ i : Idx, i.1 < l0 → eL i ∈ H := by
  let mon : (Σ l : Fin l0, (Fin l → Fin 3)) → LS := fun q =>
    toLS ⟨fun θ => ∏ k, (((θ : E3) (q.2 k) : ℝ) : ℂ), by fun_prop⟩
  refine ⟨Submodule.span ℂ (Set.range mon), FiniteDimensional.span_of_finite ℂ (Set.finite_range mon), ?_⟩
  rintro ⟨l, z, hz⟩ hl
  have h : eL ⟨l, z, hz⟩ = ∑ qq : Fin l → Fin 3, (∏ k, conj (z (qq k))) • mon ⟨⟨l, hl⟩, qq⟩ := by
    simp only [mon, eL, ← map_smul, ← map_sum]
    congr 1
    ext θ
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_pow, conj_cdot, cdot, ← Finset.prod_mul_distrib]
    rw [← Fintype.sum_pow (fun j : Fin 3 => conj (z j) * (((θ : E3) j : ℝ) : ℂ)) l]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [h]
  exact Submodule.sum_mem _ fun qq _ =>Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Sphere

/-! ### From the unit sphere to the sphere of radius `a` and the ball of radius `b` -/

section Transfer

open scoped ENNReal ComplexConjugate InnerProductSpace

/-- The total area of the unit sphere. -/
private noncomputable def tau : ℝ≥0∞ := (volume : Measure E3).toSphere Set.univ

private theorem tau_ne_zero : tau ≠ 0 := by
  rw [tau, Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

private theorem tau_ne_top : tau ≠ ⊤ := measure_ne_top _ _

private theorem toSphere_eq : (volume : Measure E3).toSphere = tau • sphereMeasure := by
  rw [sphereMeasure, smul_smul, ← tau, ENNReal.mul_inv_cancel tau_ne_zero tau_ne_top, one_smul]

private theorem lintegral_sphereArea (a : ℝ) (h : Space3 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h x ∂sphereArea 0 a = ENNReal.ofReal (a ^ 2) * (tau * ∫⁻ θ : Sph, h (a • (θ : E3)) ∂sphereMeasure) := by
  rw [sphereArea, lintegral_smul_measure, lintegral_map hh (by fun_prop), toSphere_eq, lintegral_smul_measure]
  simp only [zero_add, smul_eq_mul]

/-- The radial weight of the ball of radius `b`. -/
private noncomputable def radWeight (b : ℝ) : ℝ≥0∞ := Measure.volumeIoiPow 2 {r : Set.Ioi (0 : ℝ) | (r : ℝ) ≤ b}

private theorem radWeight_ne_top (b : ℝ) (hb : 0 < b) : radWeight b ≠ ⊤ := by
  have h1 : {r : Set.Ioi (0 : ℝ) | (r : ℝ) ≤ b} ⊆ Set.Iio ⟨b + 1, by simp only [Set.mem_Ioi]; linarith⟩ := by
    intro r hr
    have hr' : (r : ℝ) ≤ b := hr
    change (r : ℝ) < b + 1
    linarith
  refine ne_top_of_le_ne_top ?_ (measure_mono h1)
  rw [Measure.volumeIoiPow_apply_Iio]
  exact ENNReal.ofReal_ne_top

private theorem lintegral_ball_le (b : ℝ) (h : Space3 → ℝ≥0∞) (hh : Measurable h) (M : ℝ≥0∞)
    (hM : ∀ r : ℝ, 0 < r → r ≤ b → ∫⁻ θ : Sph, h (r • (θ : E3)) ∂sphereMeasure ≤ M) :
    ∫⁻ x, h x ∂ballVol 0 b ≤ tau * M * radWeight b := by
  let hi : Space3 → ℝ≥0∞ := (Metric.closedBall (0 : Space3) b).indicator h
  have hhi : Measurable hi := hh.indicator measurableSet_closedBall
  have h1 : ∫⁻ x, h x ∂ballVol 0 b = ∫⁻ x, hi x ∂(volume : Measure Space3) := by
    rw [ballVol, lintegral_indicator measurableSet_closedBall]
  let gg : Sph × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun q => hi ((q.2 : ℝ) • (q.1 : E3))
  have hgg : Measurable gg := hhi.comp (by fun_prop)
  have h2 : ∫⁻ x, hi x ∂(volume : Measure Space3) =
      ∫⁻ q, gg q ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) gg]
    have h3 : ∀ x : ({0}ᶜ : Set E3), gg (homeomorphUnitSphereProd E3 x) = hi (x : E3) := by
      intro x
      have h4 := congrArg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h4
      exact congrArg hi h4
    simp only [h3]
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp
  rw [h1, h2, hdim, lintegral_prod_symm' _ hgg]
  have h5 : ∀ r : Set.Ioi (0 : ℝ), ∫⁻ θ, gg (θ, r) ∂(volume : Measure E3).toSphere ≤
      Set.indicator {r : Set.Ioi (0 : ℝ) | (r : ℝ) ≤ b} (fun _ => tau * M) r := by
    intro r
    have hr0 : (0 : ℝ) < r := r.2
    have hnorm : ∀ θ : Sph, ‖(r : ℝ) • (θ : E3)‖ = r := by
      intro θ
      rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    by_cases hr : (r : ℝ) ≤ b
    · rw [Set.indicator_of_mem (by exact hr), toSphere_eq, lintegral_smul_measure, smul_eq_mul]
      gcongr
      refine le_trans (lintegral_mono fun θ => ?_) (hM r hr0 hr)
      exact Set.indicator_le_self _ _ _
    · rw [Set.indicator_of_notMem (by exact hr)]
      refine le_of_eq ?_
      have : ∀ θ : Sph, gg (θ, r) = 0 := by
        intro θ
        refine Set.indicator_of_notMem ?_ _
        rw [mem_closedBall_zero_iff, hnorm]
        exact hr
      simp only [this, lintegral_zero]
  refine (lintegral_mono h5).trans ?_
  rw [lintegral_indicator_const (measurableSet_le measurable_subtype_coe measurable_const)]
  exact le_rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [SecondCountableTopologyEither Space3 V]

private theorem enorm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp V 2 μ) (g : α → V) (h : F =ᵐ[μ] g) :
    ‖F‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable F)
  have h2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  rw [h2, Lp.enorm_def]
  simpa using h1

private theorem memLp_sphereArea (a : ℝ) (g : C(Space3, V)) : MemLp g 2 (sphereArea 0 a) := by
  rw [sphereArea]
  refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [memLp_map_measure_iff g.continuous.aestronglyMeasurable (by fun_prop)]
  exact Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private theorem memLp_ballVol (b : ℝ) (g : C(Space3, V)) : MemLp g 2 (ballVol 0 b) := by
  haveI : IsFiniteMeasure (ballVol 0 b) := ⟨by
    rw [ballVol, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) b).exists_bound_of_continuousOn g.continuous.continuousOn
  refine MemLp.of_bound g.continuous.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_closedBall hC

/-- A continuous function as a square-integrable one. -/
private noncomputable def toL2 (μ : Measure Space3) (hμ : ∀ g : C(Space3, V), MemLp g 2 μ) : C(Space3, V) →ₗ[ℂ] Lp V 2 μ where
  toFun g := (hμ g).toLp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem toL2_ae (μ : Measure Space3) (hμ : ∀ g : C(Space3, V), MemLp g 2 μ) (g : C(Space3, V)) : toL2 μ hμ g =ᵐ[μ] g :=
  (hμ g).coeFn_toLp

/-- An estimate between spheres gives an estimate between the ball and the sphere. -/
private theorem transfer_local (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (C : ℝ) : ∃ C' : ℝ, ∀ g h : C(Space3, V),
    (∀ r : ℝ, 0 < r → r ≤ b → ∫⁻ θ : Sph, ‖g (r • (θ : E3))‖ₑ ^ 2 ∂sphereMeasure ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ θ : Sph, ‖h (a • (θ : E3))‖ₑ ^ 2 ∂sphereMeasure) →
    ‖toL2 (ballVol 0 b) (memLp_ballVol b) g‖ ≤ C' * ‖toL2 (sphereArea 0 a) (memLp_sphereArea a) h‖ := by
  let ca : ℝ≥0∞ := ENNReal.ofReal (a ^ 2) * tau
  have hca0 : ca ≠ 0 := mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) tau_ne_zero
  have hcat : ca ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top tau_ne_top
  let K : ℝ≥0∞ := tau * ENNReal.ofReal (C ^ 2) * radWeight b * ca⁻¹
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top tau_ne_top ENNReal.ofReal_ne_top)
    (radWeight_ne_top b hb)) (ENNReal.inv_ne_top.2 hca0)
  refine ⟨√K.toReal, fun g h hgh => ?_⟩
  have h1 := enorm_sq_Lp _ _ (toL2_ae (ballVol 0 b) (memLp_ballVol b) g)
  have h2 := enorm_sq_Lp _ _ (toL2_ae (sphereArea 0 a) (memLp_sphereArea a) h)
  have hmeas : ∀ f : C(Space3, V), Measurable fun x => ‖f x‖ₑ ^ 2 := fun f =>
    ((ENNReal.continuous_pow 2).comp f.continuous.enorm).measurable
  rw [lintegral_sphereArea a (fun x => ‖h x‖ₑ ^ 2) (hmeas h), ← mul_assoc] at h2
  have h3 := lintegral_ball_le b (fun x => ‖g x‖ₑ ^ 2) (hmeas g) _ hgh
  rw [← h1] at h3
  have h4 : ‖toL2 (ballVol 0 b) (memLp_ballVol b) g‖ₑ ^ 2 ≤ K * ‖toL2 (sphereArea 0 a) (memLp_sphereArea a) h‖ₑ ^ 2 := by
    refine h3.trans (le_of_eq ?_)
    rw [h2]
    change _ = tau * ENNReal.ofReal (C ^ 2) * radWeight b * ca⁻¹ * (ca * _)
    rw [mul_assoc (tau * ENNReal.ofReal (C ^ 2) * radWeight b), ← mul_assoc ca⁻¹, ENNReal.inv_mul_cancel hca0 hcat, one_mul]
    ring
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (by simp)) h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h5
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact h5

private theorem enorm_sq_eq_ofReal {W : Type*} [SeminormedAddCommGroup W] (x : W) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem enorm_sq_piLp {β : Fin 3 → Type*} [∀ j, SeminormedAddCommGroup (β j)] (x : PiLp 2 β) :
    ‖x‖ₑ ^ 2 = ∑ j, ‖x j‖ₑ ^ 2 := by
  simp only [enorm_sq_eq_ofReal]
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]

private theorem enorm_sq_le {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W'] (x : W) (y : W') (C : ℝ)
    (h : ‖x‖ ≤ C * ‖y‖) : ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) * ‖y‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)

private theorem enorm_sq_res (r : ℝ) (g : C(Space3, ℂ)) :
    ‖res r g‖ₑ ^ 2 = ∫⁻ θ : Sph, ‖g (r • (θ : E3))‖ₑ ^ 2 ∂sphereMeasure :=
  enorm_sq_Lp _ _ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) sphereMeasure
    (⟨fun θ : Sph => g (r • (θ : E3)), by fun_prop⟩ : C(Sph, ℂ)))

private theorem enorm_sq_resV (r : ℝ) (g : C(Space3, Vec3)) :
    ‖resV r g‖ₑ ^ 2 = ∫⁻ θ : Sph, ‖g (r • (θ : E3))‖ₑ ^ 2 ∂sphereMeasure := by
  rw [enorm_sq_piLp]
  simp only [enorm_sq_piLp (β := fun _ : Fin 3 => ℂ)]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  exact Finset.sum_congr rfl fun j _ => enorm_sq_res r (comp j g)

/-- A radius and a degree that serve all estimates. -/
private theorem exists_radius_degree (k a : ℝ) : ∃ (r0 : ℝ) (l0 : ℕ), 0 < r0 ∧ l0 ≠ 0 ∧
    2 * ‖(r0 : ℂ) ^ 2 * (-(k : ℂ) ^ 2)‖ ≤ 1 ∧ 2 * ‖(a : ℂ) ^ 2 * (-(k : ℂ) ^ 2)‖ ≤ l0 := by
  have hn : ∀ r : ℝ, ‖(r : ℂ) ^ 2 * (-(k : ℂ) ^ 2)‖ = (r * |k|) ^ 2 := by
    intro r
    rw [norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, mul_pow]
  refine ⟨(2 * (|k| + 1))⁻¹, ⌈2 * (a * |k|) ^ 2⌉₊ + 1, by positivity, by omega, ?_, ?_⟩
  · rw [hn]
    have h1 : (2 * (|k| + 1))⁻¹ * |k| ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [abs_nonneg k]
    have h2 : 0 ≤ (2 * (|k| + 1))⁻¹ * |k| := by positivity
    nlinarith
  · rw [hn]
    push_cast
    linarith [Nat.le_ceil (2 * (a * |k|) ^ 2)]

private theorem ae_sphereArea_sq (a : ℝ) : ∀ᵐ x ∂sphereArea 0 a, ∑ j, ((x j : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 := by
  rw [sphereArea]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  refine Filter.Eventually.of_forall fun θ => ?_
  have h := sph_sq θ
  have h1 : ∀ j, ((((0 : Space3) + a • (θ : Space3)) j : ℝ) : ℂ) = a * (((θ : E3) j : ℝ) : ℂ) := by
    intro j
    simp
  simp only [h1, mul_pow, ← Finset.mul_sum]
  rw [h, mul_one]

/-- The projection onto the tangential fields removes the radial part. -/
private theorem proj_toL2 (a : ℝ) (ha : 0 < a) (g : C(Space3, Vec3)) :
    (tangential 0 a).starProjection (toL2 (sphereArea 0 a) (memLp_sphereArea a) g) =
      toL2 (sphereArea 0 a) (memLp_sphereArea a) (g - rad a g) := by
  have ha' : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change ∀ᵐ x ∂sphereArea 0 a, ∑ i, ((x i - (0 : Space3) i : ℝ) : ℂ) *
      toL2 (sphereArea 0 a) (memLp_sphereArea a) (g - rad a g) x i = 0
    filter_upwards [toL2_ae (sphereArea 0 a) (memLp_sphereArea a) (g - rad a g), ae_sphereArea_sq a] with x h1 h2
    rw [h1]
    have h3 : ∀ i, (g - rad a g) x i = g x i - ((a : ℂ) ^ 2)⁻¹ * nor g x * ((x i : ℝ) : ℂ) := fun i => rfl
    have h4 : nor g x = ∑ j, ((x j : ℝ) : ℂ) * g x j := rfl
    have h5 : ((a : ℂ) ^ 2)⁻¹ * (a : ℂ) ^ 2 = 1 := inv_mul_cancel₀ ha'
    simp only [h3, PiLp.zero_apply, sub_zero]
    generalize nor g x = nn at *
    generalize ((a : ℂ) ^ 2)⁻¹ = a2 at *
    simp only [Fin.sum_univ_three] at *
    linear_combination -h4 - a2 * nn * h2 - nn * h5
  · intro w hw
    have hw' : ∀ᵐ x ∂sphereArea 0 a, ∑ i, ((x i - (0 : Space3) i : ℝ) : ℂ) * w x i = 0 := hw
    rw [← map_sub, sub_sub_cancel, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [toL2_ae (sphereArea 0 a) (memLp_sphereArea a) (rad a g), hw'] with x h1 h2
    rw [h1, PiLp.inner_apply]
    have h3 : ∀ i, rad a g x i = ((a : ℂ) ^ 2)⁻¹ * nor g x * ((x i : ℝ) : ℂ) := fun i => rfl
    simp only [PiLp.zero_apply, sub_zero] at h2
    simp only [h3, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Pi.zero_apply]
    simp only [Fin.sum_univ_three] at *
    linear_combination (conj ((a : ℂ) ^ 2)⁻¹ * conj (nor g x)) * h2

/-- Low moments vanish on the kernel of a map into a space of finite dimension. -/
private theorem low_vanish (H : Submodule ℂ LS) [H.HasOrthogonalProjection] (e v : LS) (he : e ∈ H)
    (hv : H.orthogonalProjectionOnto v = 0) : ⟪e, v⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).1 (Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hv) e he

end Transfer

/-- The wave in the smaller ball is a bounded function of the tangential part on the sphere, up to a fixed space of finite
dimension (interior resonances). -/
theorem exists_recovery (k a b : ℝ) (hk : 0 < k) (hb : 0 < b) (hba : b < a) :
    ∃ (L : tangential 0 a →L[ℂ] Lp Vec3 2 (ballVol 0 b)) (Z : Submodule ℂ (Lp Vec3 2 (ballVol 0 b))),
      FiniteDimensional ℂ Z ∧
      ∀ (p w : Fin 3 → ℂ) (F : Lp Vec3 2 (sphereArea 0 a)) (G : Lp Vec3 2 (ballVol 0 b)),
        ∑ i, w i ^ 2 = -(k : ℂ) ^ 2 → ∑ i, p i * w i = 0 → IsWaveField p w F → IsWaveField p w G →
          G - L ((tangential 0 a).orthogonalProjectionOnto F) ∈ Z := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨r0, l0, hr0, hl0, h0, hy⟩ := exists_radius_degree k a
  obtain ⟨H, hH, hlow⟩ := low_degree l0
  haveI : CompleteSpace (tangential 0 a) := (isClosed_tangential 0 a).completeSpace_coe
  obtain ⟨C, hC⟩ := transfer_local (V := Vec3) a b ha hb 10
  let y : ℂ := -(k : ℂ) ^ 2
  let A : Sv y →ₗ[ℂ] tangential 0 a := (tangential 0 a).orthogonalProjectionOnto.toLinearMap ∘ₗ
    toL2 (sphereArea 0 a) (memLp_sphereArea a) ∘ₗ (Sv y).subtype
  let B : Sv y →ₗ[ℂ] Lp Vec3 2 (ballVol 0 b) := toL2 (ballVol 0 b) (memLp_ballVol b) ∘ₗ (Sv y).subtype
  let ell : Sv y →ₗ[ℂ] (Fin 3 → H) × H :=
    (LinearMap.pi fun j => H.orthogonalProjectionOnto.toLinearMap ∘ₗ res r0 ∘ₗ comp j ∘ₗ (Sv y).subtype).prod
      (H.orthogonalProjectionOnto.toLinearMap ∘ₗ res a ∘ₗ nor ∘ₗ (Sv y).subtype)
  have hAB : ∀ s, ell s = 0 → ‖B s‖ ≤ C * ‖A s‖ := by
    intro s hs
    have hs1 : ∀ j, H.orthogonalProjectionOnto (res r0 (comp j (s : C(Space3, Vec3)))) = 0 := fun j =>
      congrFun (congrArg Prod.fst hs) j
    have hs2 : H.orthogonalProjectionOnto (res a (nor (s : C(Space3, Vec3)))) = 0 := congrArg Prod.snd hs
    have hA : ‖A s‖ = ‖toL2 (sphereArea 0 a) (memLp_sphereArea a) ((s : C(Space3, Vec3)) - rad a s)‖ := by
      rw [← proj_toL2 a ha]
      rfl
    rw [hA]
    refine hC s _ fun r hr hrb => ?_
    rw [← enorm_sq_resV, ← enorm_sq_resV]
    exact enorm_sq_le _ _ _ (vector_estimate r0 r a hr0 hr.le (hrb.trans hba.le) ha y l0 hl0 h0 hy s s.2
      (fun i hi j => low_vanish H _ _ (hlow i hi) (hs1 j)) fun i hi => low_vanish H _ _ (hlow i hi) hs2)
  obtain ⟨L, Z, hZ, hLZ⟩ := exists_recovery_of_bound (S := Sv y) (X := tangential 0 a) (Y := Lp Vec3 2 (ballVol 0 b))
    (W := (Fin 3 → H) × H) A B ell C hAB
  refine ⟨L, Z, hZ, fun p w F G hw hp hF hG => ?_⟩
  have hF' : F = toL2 (sphereArea 0 a) (memLp_sphereArea a) (pf p w) :=
    Lp.ext (hF.trans (toL2_ae _ _ (pf p w)).symm)
  have hG' : G = toL2 (ballVol 0 b) (memLp_ballVol b) (pf p w) :=
    Lp.ext (hG.trans (toL2_ae _ _ (pf p w)).symm)
  rw [hF', hG']
  exact hLZ ⟨pf p w, Submodule.subset_span ⟨p, w, hw, hp, rfl⟩⟩

/-- The same for scalar waves, without a projection. -/
theorem exists_recovery_scalar (k a b : ℝ) (hb : 0 < b) (hba : b < a) :
    ∃ (L : Lp ℂ 2 (sphereArea 0 a) →L[ℂ] Lp ℂ 2 (ballVol 0 b)) (Z : Submodule ℂ (Lp ℂ 2 (ballVol 0 b))),
      FiniteDimensional ℂ Z ∧
      ∀ (w : Fin 3 → ℂ) (F : Lp ℂ 2 (sphereArea 0 a)) (G : Lp ℂ 2 (ballVol 0 b)), ∑ i, w i ^ 2 = -(k : ℂ) ^ 2 →
        F =ᵐ[sphereArea 0 a] planeWave w → G =ᵐ[ballVol 0 b] planeWave w → G - L F ∈ Z := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨r0, l0, hr0, hl0, h0, hy⟩ := exists_radius_degree k a
  obtain ⟨H, hH, hlow⟩ := low_degree l0
  obtain ⟨C, hC⟩ := transfer_local (V := ℂ) a b ha hb 2
  let y : ℂ := -(k : ℂ) ^ 2
  let A : Sc y →ₗ[ℂ] Lp ℂ 2 (sphereArea 0 a) := toL2 (sphereArea 0 a) (memLp_sphereArea a) ∘ₗ (Sc y).subtype
  let B : Sc y →ₗ[ℂ] Lp ℂ 2 (ballVol 0 b) := toL2 (ballVol 0 b) (memLp_ballVol b) ∘ₗ (Sc y).subtype
  let ell : Sc y →ₗ[ℂ] H := H.orthogonalProjectionOnto.toLinearMap ∘ₗ res r0 ∘ₗ (Sc y).subtype
  have hAB : ∀ s, ell s = 0 → ‖B s‖ ≤ C * ‖A s‖ := by
    intro s hs
    refine hC s s fun r hr hrb => ?_
    rw [← enorm_sq_res, ← enorm_sq_res]
    exact enorm_sq_le _ _ _ (scalar_estimate r0 r a hr0 hr.le (hrb.trans hba.le) ha y l0 h0 hy s s.2
      fun i hi => low_vanish H _ _ (hlow i hi) hs)
  obtain ⟨L, Z, hZ, hLZ⟩ := exists_recovery_of_bound (S := Sc y) (X := Lp ℂ 2 (sphereArea 0 a))
    (Y := Lp ℂ 2 (ballVol 0 b)) (W := H) A B ell C hAB
  refine ⟨L, Z, hZ, fun w F G hw hF hG => ?_⟩
  have hF' : F = toL2 (sphereArea 0 a) (memLp_sphereArea a) (pw w) :=
    Lp.ext (hF.trans (toL2_ae _ _ (pw w)).symm)
  have hG' : G = toL2 (ballVol 0 b) (memLp_ballVol b) (pw w) :=
    Lp.ext (hG.trans (toL2_ae _ _ (pw w)).symm)
  rw [hF', hG']
  exact hLZ ⟨pw w, Submodule.subset_span ⟨w, hw, rfl⟩⟩

end MaxwellCapacity
