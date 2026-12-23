/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! One-sided factorization of the moment functions `t ^ (i + m) e^{-t a cosh θ}` through one isometry
that depends only on `a sinh θ`. -/

@[expose] public section

open MeasureTheory Set
open scoped Nat Topology

namespace MaxwellCapacity

/-- Real square-summable sequences. -/
abbrev Seq2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- Real square-integrable functions on the half line. -/
abbrev Half2 : Type := Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))

/-- The normalized moment functions of order `m`. -/
noncomputable def modeFun (a θ : ℝ) (m i : ℕ) (t : ℝ) : ℝ :=
  (a * t) ^ (i + m) / √((i ! : ℝ) * ((i + 2 * m)! : ℝ)) * Real.exp (-(t * (a * Real.cosh θ)))

/-! Elementary facts about the moment functions. -/

private lemma continuous_modeFun (a θ : ℝ) (m i : ℕ) :
    Continuous (modeFun a θ m i) := by
  unfold modeFun
  fun_prop

private lemma aestronglyMeasurable_modeFun (a θ : ℝ) (m i : ℕ) :
    AEStronglyMeasurable (modeFun a θ m i)
      (volume.restrict (Ioi (0 : ℝ))) := by
  exact (continuous_modeFun a θ m i).aestronglyMeasurable

private lemma modeFun_nonneg {a : ℝ} (θ : ℝ) (m i : ℕ)
    (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ modeFun a θ m i t := by
  unfold modeFun
  positivity

private lemma abs_modeFun {a : ℝ} (θ : ℝ) (m i : ℕ)
    (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    |modeFun a θ m i t| = modeFun a θ m i t := by
  exact abs_of_nonneg (modeFun_nonneg θ m i ha ht)

/-! Square integrability of the moment functions. -/

open Real in
private lemma integrableOn_pow_mul_exp_neg_mul (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(r * t)))
      (Ioi (0 : ℝ)) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (n : ℝ)) (p := 1) (b := r)
      (by
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith)
      (by norm_num) hr)

private lemma integrableOn_modeFun_sq {a : ℝ} (θ : ℝ) (m i : ℕ)
    (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => modeFun a θ m i t ^ 2)
      (Ioi (0 : ℝ)) := by
  have hr : 0 < 2 * (a * Real.cosh θ) :=
    mul_pos (by norm_num) (mul_pos ha (Real.cosh_pos θ))
  have hbase :=
    integrableOn_pow_mul_exp_neg_mul ((i + m) * 2) hr
  have hscaled :=
    hbase.const_mul
      ((a ^ (i + m)) ^ 2 /
        (√((i ! : ℝ) * ((i + 2 * m)! : ℝ))) ^ 2)
  refine hscaled.congr (Filter.Eventually.of_forall (fun t => ?_))
  symm
  have he :
      Real.exp (-(t * (a * Real.cosh θ))) ^ 2 =
        Real.exp (-((2 * (a * Real.cosh θ)) * t)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [modeFun, mul_pow, div_pow]
  rw [he, pow_mul]
  ring

private lemma memLp_modeFun {a : ℝ} (θ : ℝ) (m i : ℕ)
    (ha : 0 < a) :
    MemLp (modeFun a θ m i) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply
    (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_modeFun a θ m i)).2
  exact integrableOn_modeFun_sq θ m i ha

/-! Elementary bounds for the diagonal coefficients. -/

private lemma damping_bounds {θ : ℝ} (hθ : 0 ≤ θ) (m i : ℕ) :
    0 < Real.exp (-(θ * ((i + m : ℕ) : ℝ))) ∧
      Real.exp (-(θ * ((i + m : ℕ) : ℝ))) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    have hnat : 0 ≤ ((i + m : ℕ) : ℝ) := by positivity
    exact neg_nonpos.mpr (mul_nonneg hθ hnat)

private lemma damping_parameter_mem_Ioo {θ : ℝ} (hθ : 0 < θ) :
    Real.exp (-θ) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_lt_one_iff.mpr
    linarith

private lemma damping_eq_pow (θ : ℝ) (n : ℕ) :
    Real.exp (-(θ * (n : ℝ))) = Real.exp (-θ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ]
      rw [show -(θ * ((n : ℝ) + 1)) =
        -(θ * (n : ℝ)) + -θ by ring]
      rw [Real.exp_add, ih, pow_succ]

private lemma damping_split (θ : ℝ) (m i : ℕ) :
    Real.exp (-(θ * ((i + m : ℕ) : ℝ))) =
      Real.exp (-θ) ^ m * Real.exp (-θ) ^ i := by
  rw [damping_eq_pow, pow_add, mul_comm]

private lemma abs_damping_mul_le {θ : ℝ} (hθ : 0 ≤ θ)
    (m i : ℕ) (x : ℝ) :
    |Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x| ≤ |x| := by
  rw [abs_mul, abs_of_pos (damping_bounds hθ m i).1]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (damping_bounds hθ m i).2 (abs_nonneg x)

/-! Construction of the bounded diagonal operator. -/

private noncomputable def dampingSeq (θ : ℝ) (m : ℕ) (hθ : 0 ≤ θ)
    (x : Seq2) : Seq2 :=
  ⟨fun i => Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x i,
    (lp.memℓp x).mono' (fun i => by
      simpa only [Real.norm_eq_abs] using
        (abs_damping_mul_le hθ m i (x i)))⟩

private noncomputable def dampingLinear (θ : ℝ) (m : ℕ) (hθ : 0 ≤ θ) :
    Seq2 →ₗ[ℝ] Seq2 where
  toFun := dampingSeq θ m hθ
  map_add' x y := by
    ext i
    change
      Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * (x i + y i) =
        Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x i +
          Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * y i
    ring
  map_smul' r x := by
    ext i
    change
      Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * (r * x i) =
        r * (Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x i)
    ring

private lemma dampingLinear_norm_le (θ : ℝ) (m : ℕ) (hθ : 0 ≤ θ)
    (x : Seq2) :
    ‖dampingLinear θ m hθ x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  change ‖Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x i‖ ≤ ‖x i‖
  simpa only [Real.norm_eq_abs] using
    (abs_damping_mul_le hθ m i (x i))

private noncomputable def dampingOperator (θ : ℝ) (m : ℕ) (hθ : 0 ≤ θ) :
    Seq2 →L[ℝ] Seq2 :=
  (dampingLinear θ m hθ).mkContinuous 1 (fun x => by
    simpa only [one_mul] using dampingLinear_norm_le θ m hθ x)

private lemma dampingOperator_apply (θ : ℝ) (m : ℕ) (hθ : 0 ≤ θ)
    (x : Seq2) (i : ℕ) :
    dampingOperator θ m hθ x i =
      Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * x i := by
  rfl

/-! Scalar coordinates of the binomial kernel vectors. -/

private noncomputable def kernelCoeff (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) * z ^ i

private lemma kernelCoeff_mul (m : ℕ) (z w : ℝ) (i : ℕ) :
    kernelCoeff m z i * kernelCoeff m w i =
      ((i + 2 * m).choose (2 * m) : ℝ) * (z * w) ^ i := by
  have hs :
      Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) ^ 2 =
        ((i + 2 * m).choose (2 * m) : ℝ) :=
    Real.sq_sqrt (by positivity)
  unfold kernelCoeff
  calc
    (Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) * z ^ i) *
        (Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) * w ^ i) =
      Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) ^ 2 *
        (z * w) ^ i := by
          rw [mul_pow]
          ring
    _ = _ := by rw [hs]

private lemma norm_mul_lt_one_of_abs_lt_one {z w : ℝ}
    (hz : |z| < 1) (hw : |w| < 1) :
    ‖z * w‖ < 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |z| * |w| ≤ 1 * |w| :=
      mul_le_mul_of_nonneg_right hz.le (abs_nonneg w)
    _ = |w| := one_mul _
    _ < 1 := hw

private lemma kernelCoeff_hasSum (m : ℕ) {z w : ℝ}
    (hz : |z| < 1) (hw : |w| < 1) :
    HasSum (fun i : ℕ => kernelCoeff m z i * kernelCoeff m w i)
      (1 / (1 - z * w) ^ (2 * m + 1)) := by
  simpa only [kernelCoeff_mul] using
    (hasSum_choose_mul_geometric_of_norm_lt_one
      (2 * m) (r := z * w) (norm_mul_lt_one_of_abs_lt_one hz hw))

private lemma kernelCoeff_sq_hasSum (m : ℕ) {z : ℝ}
    (hz : |z| < 1) :
    HasSum (fun i : ℕ => kernelCoeff m z i ^ 2)
      (1 / (1 - z ^ 2) ^ (2 * m + 1)) := by
  simpa only [pow_two] using kernelCoeff_hasSum m hz hz

private lemma kernelCoeff_sq_summable (m : ℕ) {z : ℝ}
    (hz : |z| < 1) :
    Summable (fun i : ℕ => kernelCoeff m z i ^ 2) :=
  (kernelCoeff_sq_hasSum m hz).summable

private lemma damping_kernelCoeff (θ : ℝ) (m i : ℕ) (z : ℝ) :
    Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * kernelCoeff m z i =
      Real.exp (-θ) ^ m * kernelCoeff m (Real.exp (-θ) * z) i := by
  rw [damping_split]
  unfold kernelCoeff
  rw [mul_pow]
  ring

/-! The finite-sum part of the Gram-matrix construction. -/

private lemma norm_sum_eq_of_gram_eq
    {ι H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (k : ι → H) (g : ι → H')
    (hgram : ∀ z w, inner ℝ (k z) (k w) = inner ℝ (g z) (g w))
    (s : Finset ι) (b : ι → ℝ) :
    ‖∑ z ∈ s, b z • k z‖ = ‖∑ z ∈ s, b z • g z‖ := by
  classical
  have hinner :
      inner ℝ (∑ z ∈ s, b z • k z) (∑ z ∈ s, b z • k z) =
        inner ℝ (∑ z ∈ s, b z • g z) (∑ z ∈ s, b z • g z) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hgram]
  have hsq :
      ‖∑ z ∈ s, b z • k z‖ ^ 2 =
        ‖∑ z ∈ s, b z • g z‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! Passing from finite linear combinations to an isometry on the whole space. -/

/-- The range of the finite-linear-combination map is precisely the algebraic span. -/
private lemma linearCombination_range_eq_span
    {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (k : ι → H) :
    LinearMap.range (Finsupp.linearCombination ℝ k) =
      Submodule.span ℝ (Set.range k) := by
  classical
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    change (∑ z ∈ b.support, b z • k z) ∈
      Submodule.span ℝ (Set.range k)
    exact Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨Finsupp.single z (1 : ℝ), ?_⟩
    simp only [Finsupp.linearCombination_single, one_smul]

private lemma denseRange_linearCombination_iff
    {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ι → H) :
    DenseRange (Finsupp.linearCombination ℝ k) ↔
      Dense (Submodule.span ℝ (Set.range k) : Set H) := by
  change
    Dense ((LinearMap.range (Finsupp.linearCombination ℝ k) :
      Submodule ℝ H) : Set H) ↔
      Dense (Submodule.span ℝ (Set.range k) : Set H)
  rw [linearCombination_range_eq_span k]

/-- Equal Gram matrices and totality of the source family give an isometry. -/
private lemma exists_isometry_of_gram_eq
    {ι H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (k : ι → H) (g : ι → H')
    (hgram : ∀ z w, inner ℝ (k z) (k w) = inner ℝ (g z) (g w))
    (hdense : Dense (Submodule.span ℝ (Set.range k) : Set H)) :
    ∃ V : H →ₗᵢ[ℝ] H', ∀ z, V (k z) = g z := by
  classical
  let e : (ι →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ k
  let f : (ι →₀ ℝ) →ₗ[ℝ] H' := Finsupp.linearCombination ℝ g
  have he : DenseRange e :=
    (denseRange_linearCombination_iff k).2 hdense
  have hn : ∀ b : ι →₀ ℝ, ‖f b‖ = ‖e b‖ := by
    intro b
    change
      ‖∑ z ∈ b.support, b z • g z‖ =
        ‖∑ z ∈ b.support, b z • k z‖
    exact (norm_sum_eq_of_gram_eq k g hgram b.support (fun z => b z)).symm
  let V : H →ₗᵢ[ℝ] H' := f.extendOfIsometry (e := e) he hn
  refine ⟨V, ?_⟩
  intro z
  have hz :
      V (e (Finsupp.single z (1 : ℝ))) =
        f (Finsupp.single z (1 : ℝ)) :=
    f.extendOfIsometry_eq (e := e) he hn (Finsupp.single z (1 : ℝ))
  simpa only [e, f, Finsupp.linearCombination_single, one_smul] using hz

/-- Reindexing and multiplying generators by nonzero scalars preserves their span. -/
private lemma span_range_smul_reindex
    {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (k : ι → H) (e : ι ≃ ι) (b : ι → ℝ)
    (hb : ∀ z, b z ≠ 0) :
    Submodule.span ℝ (Set.range fun z => b z • k (e z)) =
      Submodule.span ℝ (Set.range k) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e z, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    change k z ∈ Submodule.span ℝ (Set.range fun w : ι => b w • k (e w))
    have hmem :
        b (e.symm z) • k (e (e.symm z)) ∈
          Submodule.span ℝ (Set.range fun w => b w • k (e w)) :=
      Submodule.subset_span ⟨e.symm z, rfl⟩
    rw [e.apply_symm_apply] at hmem
    have hmem' :=
      (Submodule.span ℝ (Set.range fun w => b w • k (e w))).smul_mem
        ((b (e.symm z))⁻¹) hmem
    rw [smul_smul, inv_mul_cancel₀ (hb (e.symm z)), one_smul] at hmem'
    exact hmem'

/-! Algebra for the real disk automorphism used in the factorization. -/

private noncomputable def diskMobius (s z : ℝ) : ℝ :=
  (s - z) / (1 - s * z)

private lemma diskMobius_den_pos {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    0 < 1 - s * z := by
  have hz1 : z < 1 := (abs_lt.mp hz).2
  have hp : 0 < s * (1 - z) := mul_pos hs0 (sub_pos.mpr hz1)
  nlinarith

private lemma diskMobius_mem {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    |diskMobius s z| < 1 := by
  have hzl : -1 < z := (abs_lt.mp hz).1
  have hzu : z < 1 := (abs_lt.mp hz).2
  have hd : 0 < 1 - s * z := diskMobius_den_pos hs0 hs1 hz
  change |(s - z) / (1 - s * z)| < 1
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ hd).2
    have hp : 0 < (1 + s) * (1 - z) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · apply (div_lt_iff₀ hd).2
    have hp : 0 < (1 - s) * (1 + z) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

private lemma one_sub_mul_diskMobius {s z : ℝ}
    (hd : 1 - s * z ≠ 0) :
    1 - s * diskMobius s z = (1 - s ^ 2) / (1 - s * z) := by
  dsimp [diskMobius]
  field_simp [hd] <;> ring

private lemma one_add_mul_diskMobius {s z : ℝ}
    (hd : 1 - s * z ≠ 0) :
    1 + s * diskMobius s z =
      (1 + s ^ 2 - 2 * s * z) / (1 - s * z) := by
  dsimp [diskMobius]
  field_simp [hd] <;> ring

private lemma diskMobius_involutive {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    diskMobius s (diskMobius s z) = z := by
  have hd : 1 - s * z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hz)
  have hdσ : 1 - s * diskMobius s z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 (diskMobius_mem hs0 hs1 hz))
  change (s - diskMobius s z) / (1 - s * diskMobius s z) = z
  apply (div_eq_iff hdσ).2
  dsimp [diskMobius]
  field_simp [hd] <;> ring

private lemma diskMobius_kernel_identity {s z w : ℝ}
    (hdz : 1 - s * z ≠ 0) (hdw : 1 - s * w ≠ 0) :
    1 - diskMobius s z * diskMobius s w =
      (1 - s ^ 2) * (1 - z * w) / ((1 - s * z) * (1 - s * w)) := by
  dsimp [diskMobius]
  field_simp [hdz, hdw] <;> ring

private abbrev DiskParameter : Type := {z : ℝ // |z| < 1}

/-! Packaging the binomial coordinates as square-summable vectors. -/

private lemma memℓp_kernelCoeff (m : ℕ) {z : ℝ}
    (hz : |z| < 1) :
    Memℓp (kernelCoeff m z) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
  simpa only [
    show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
    Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    kernelCoeff_sq_summable m hz

private noncomputable def kernelVector (m : ℕ) (z : DiskParameter) : Seq2 :=
  ⟨kernelCoeff m (z : ℝ), memℓp_kernelCoeff m z.property⟩

private lemma kernelVector_apply (m : ℕ) (z : DiskParameter) (i : ℕ) :
    kernelVector m z i = kernelCoeff m (z : ℝ) i := by
  rfl

private lemma kernelVector_inner (m : ℕ) (z w : DiskParameter) :
    inner ℝ (kernelVector m z) (kernelVector m w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1) := by
  calc
    inner ℝ (kernelVector m z) (kernelVector m w) =
        ∑' i : ℕ, kernelCoeff m (z : ℝ) i * kernelCoeff m (w : ℝ) i := by
      rw [lp.inner_eq_tsum]
      congr 1
      funext i
      change inner ℝ (kernelCoeff m (z : ℝ) i) (kernelCoeff m (w : ℝ) i) =
        kernelCoeff m (z : ℝ) i * kernelCoeff m (w : ℝ) i
      first
      | rfl
      | exact mul_comm _ _
    _ = _ := (kernelCoeff_hasSum m z.property w.property).tsum_eq

private lemma damping_mul_mem_disk {θ : ℝ} (hθ : 0 < θ)
    (z : DiskParameter) :
    |Real.exp (-θ) * (z : ℝ)| < 1 := by
  have hs : |Real.exp (-θ)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (damping_parameter_mem_Ioo hθ).2
  simpa only [Real.norm_eq_abs] using
    norm_mul_lt_one_of_abs_lt_one hs z.property

private noncomputable def dampedDiskParameter (θ : ℝ) (hθ : 0 < θ)
    (z : DiskParameter) : DiskParameter :=
  ⟨Real.exp (-θ) * (z : ℝ), damping_mul_mem_disk hθ z⟩

private lemma dampingOperator_kernelVector (θ : ℝ) (m : ℕ)
    (hθ : 0 < θ) (z : DiskParameter) :
    dampingOperator θ m hθ.le (kernelVector m z) =
      Real.exp (-θ) ^ m • kernelVector m (dampedDiskParameter θ hθ z) := by
  ext i
  change
    Real.exp (-(θ * ((i + m : ℕ) : ℝ))) * kernelCoeff m (z : ℝ) i =
      Real.exp (-θ) ^ m *
        kernelCoeff m (Real.exp (-θ) * (z : ℝ)) i
  exact damping_kernelCoeff θ m i (z : ℝ)

private noncomputable def diskMobiusEquiv (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) : DiskParameter ≃ DiskParameter where
  toFun z := ⟨diskMobius s z, diskMobius_mem hs0 hs1 z.property⟩
  invFun z := ⟨diskMobius s z, diskMobius_mem hs0 hs1 z.property⟩
  left_inv z := by
    apply Subtype.ext
    exact diskMobius_involutive hs0 hs1 z.property
  right_inv z := by
    apply Subtype.ext
    exact diskMobius_involutive hs0 hs1 z.property

private lemma disk_one_sub_sq_pos {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    0 < 1 - s ^ 2 := by
  have hp : 0 < (1 - s) * (1 + s) :=
    mul_pos (sub_pos.mpr hs1) (by linarith)
  nlinarith

private lemma disk_kernel_pos {z w : ℝ}
    (hz : |z| < 1) (hw : |w| < 1) :
    0 < 1 - z * w := by
  have hmul : |z| * |w| ≤ |w| := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg w)
  have hzw : z * w < 1 := calc
    z * w ≤ |z * w| := le_abs_self _
    _ = |z| * |w| := abs_mul _ _
    _ ≤ |w| := hmul
    _ < 1 := hw
  exact sub_pos.mpr hzw

/-! The positive weights implementing the disk automorphism on the kernel. -/

private noncomputable def diskWeight (m : ℕ) (s z : ℝ) : ℝ :=
  √((1 - s ^ 2) ^ (2 * m + 1)) / (1 - s * z) ^ (2 * m + 1)

private lemma diskWeight_pos (m : ℕ) {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    0 < diskWeight m s z := by
  unfold diskWeight
  exact div_pos
    (Real.sqrt_pos.2 (pow_pos (disk_one_sub_sq_pos hs0 hs1) _))
    (pow_pos (diskMobius_den_pos hs0 hs1 hz) _)

private lemma diskWeight_product (m : ℕ) (s z w : ℝ)
    (hs : 0 ≤ 1 - s ^ 2) :
    diskWeight m s z * diskWeight m s w =
      (1 - s ^ 2) ^ (2 * m + 1) /
        ((1 - s * z) ^ (2 * m + 1) * (1 - s * w) ^ (2 * m + 1)) := by
  have hroot :
      √((1 - s ^ 2) ^ (2 * m + 1)) *
          √((1 - s ^ 2) ^ (2 * m + 1)) =
        (1 - s ^ 2) ^ (2 * m + 1) := by
    simpa only [pow_two] using
      (Real.sq_sqrt (pow_nonneg hs (2 * m + 1)))
  unfold diskWeight
  rw [div_mul_div_comm, hroot]

private lemma diskWeight_mul (m : ℕ) {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    diskWeight m s z * diskWeight m s (diskMobius s z) = 1 := by
  have hA : 0 < 1 - s ^ 2 := disk_one_sub_sq_pos hs0 hs1
  have hd : 1 - s * z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hz)
  rw [diskWeight_product m s z (diskMobius s z) hA.le,
    one_sub_mul_diskMobius hd, div_pow]
  field_simp [ne_of_gt hA, hd] <;> ring

private lemma diskWeight_kernel (m : ℕ) {s z w : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hz : |z| < 1) (hw : |w| < 1) :
    diskWeight m s z * diskWeight m s w /
        (1 - diskMobius s z * diskMobius s w) ^ (2 * m + 1) =
      1 / (1 - z * w) ^ (2 * m + 1) := by
  have hA : 0 < 1 - s ^ 2 := disk_one_sub_sq_pos hs0 hs1
  have hdz : 1 - s * z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hz)
  have hdw : 1 - s * w ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hw)
  have hzw : 1 - z * w ≠ 0 := ne_of_gt (disk_kernel_pos hz hw)
  rw [diskWeight_product m s z w hA.le,
    diskMobius_kernel_identity hdz hdw, div_pow, mul_pow, mul_pow]
  field_simp [ne_of_gt hA, hdz, hdw, hzw] <;> ring

/-- The weighted, reindexed kernel family has the same Gram matrix. -/
private lemma diskWeight_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (k : DiskParameter → H)
    (hgram : ∀ z w, inner ℝ (k z) (k w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (z w : DiskParameter) :
    inner ℝ
        (diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z))
        (diskWeight m s w • k (diskMobiusEquiv s hs0 hs1 w)) =
      inner ℝ (k z) (k w) := by
  simp only [real_inner_smul_left, inner_smul_right, hgram]
  change
    diskWeight m s (w : ℝ) *
        (diskWeight m s (z : ℝ) *
          (1 / (1 - diskMobius s (z : ℝ) * diskMobius s (w : ℝ)) ^
            (2 * m + 1))) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1)
  simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    (diskWeight_kernel m hs0 hs1 z.property w.property)

/-- The weighted, reindexed kernel family generates the same subspace. -/
private lemma diskWeight_span_eq
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (m : ℕ) (k : DiskParameter → H)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Submodule.span ℝ
        (Set.range fun z : DiskParameter =>
          diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z)) =
      Submodule.span ℝ (Set.range k) := by
  exact span_range_smul_reindex k (diskMobiusEquiv s hs0 hs1)
    (fun z => diskWeight m s (z : ℝ))
    (fun z => ne_of_gt (diskWeight_pos m hs0 hs1 z.property))

/-- A total family with the disk kernel admits the weighted disk isometry,
and that isometry has dense range. -/
private lemma exists_diskWeight_isometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (m : ℕ) (k : DiskParameter → H)
    (hgram : ∀ z w, inner ℝ (k z) (k w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1))
    (hdense : Dense (Submodule.span ℝ (Set.range k) : Set H))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ V : H →ₗᵢ[ℝ] H,
      (∀ z : DiskParameter, V (k z) =
        diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z)) ∧
      DenseRange V := by
  obtain ⟨V, hV⟩ := exists_isometry_of_gram_eq k
    (fun z : DiskParameter =>
      diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z))
    (fun z w => (diskWeight_gram m k hgram hs0 hs1 z w).symm) hdense
  refine ⟨V, hV, ?_⟩
  have hle :
      Submodule.span ℝ
          (Set.range fun z : DiskParameter =>
            diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z)) ≤
        LinearMap.range V.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨k z, hV z⟩
  rw [diskWeight_span_eq m k hs0 hs1] at hle
  exact hdense.mono (fun x hx => hle hx)

/-! Surjectivity from the involutive action on a total family. -/

/-- An isometry whose square fixes a total family is involutive everywhere. -/
private lemma involutive_of_total_generators
    {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ι → H) (V : H →ₗᵢ[ℝ] H)
    (hdense : Dense (Submodule.span ℝ (Set.range k) : Set H))
    (hVV : ∀ z, V (V (k z)) = k z) :
    Function.Involutive V := by
  let S : Submodule ℝ H :=
    { carrier := {x : H | V (V x) = x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change V (V x) = x at hx
        change V (V y) = y at hy
        change V (V (x + y)) = x + y
        simp only [map_add, hx, hy]
      smul_mem' := by
        intro r x hx
        change V (V x) = x at hx
        change V (V (r • x)) = r • x
        simp only [map_smul, hx] }
  have hspan : Submodule.span ℝ (Set.range k) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact hVV z
  have hclosed : IsClosed (S : Set H) := by
    change IsClosed {x : H | V (V x) = x}
    exact isClosed_eq (V.continuous.comp V.continuous) continuous_id
  have hsub :
      (Submodule.span ℝ (Set.range k) : Set H) ⊆ (S : Set H) :=
    fun _ hx => hspan hx
  intro x
  have hx : x ∈ (S : Set H) :=
    (closure_minimal hsub hclosed) (hdense x)
  exact hx

/-- The weighted disk isometry is involutive, hence gives an isometric equivalence. -/
private lemma exists_diskWeight_equiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (m : ℕ) (k : DiskParameter → H)
    (hgram : ∀ z w, inner ℝ (k z) (k w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1))
    (hdense : Dense (Submodule.span ℝ (Set.range k) : Set H))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ V : H ≃ₗᵢ[ℝ] H,
      ∀ z : DiskParameter, V (k z) =
        diskWeight m s z • k (diskMobiusEquiv s hs0 hs1 z) := by
  obtain ⟨V, hV, _⟩ :=
    exists_diskWeight_isometry m k hgram hdense hs0 hs1
  have hee (z : DiskParameter) :
      diskMobiusEquiv s hs0 hs1 (diskMobiusEquiv s hs0 hs1 z) = z := by
    apply Subtype.ext
    exact diskMobius_involutive hs0 hs1 z.property
  have hinv : Function.Involutive V := by
    apply involutive_of_total_generators k V hdense
    intro z
    have hw :
        diskWeight m s z *
          diskWeight m s (diskMobiusEquiv s hs0 hs1 z) = 1 :=
      diskWeight_mul m hs0 hs1 z.property
    rw [hV z, map_smul, hV, smul_smul, hw, one_smul, hee z]
  have hsurj : Function.Surjective V := by
    intro x
    exact ⟨V x, hinv x⟩
  refine ⟨LinearIsometryEquiv.ofSurjective V hsurj, ?_⟩
  intro z
  exact hV z

/-! The half-line kernel family and its square integrability. -/

private noncomputable def laplaceRate (c z : ℝ) : ℝ :=
  c * (1 + z) / (1 - z)

private noncomputable def laplaceNorm (m : ℕ) (c : ℝ) : ℝ :=
  √((2 * c) ^ (2 * m + 1) / ((2 * m)! : ℝ))

private noncomputable def laplaceFun (m : ℕ) (c z t : ℝ) : ℝ :=
  (laplaceNorm m c / (1 - z) ^ (2 * m + 1)) *
    t ^ m * Real.exp (-(t * laplaceRate c z))

private lemma laplaceRate_pos {c z : ℝ}
    (hc : 0 < c) (hz : |z| < 1) :
    0 < laplaceRate c z := by
  have hzl : -1 < z := (abs_lt.mp hz).1
  have hzu : z < 1 := (abs_lt.mp hz).2
  unfold laplaceRate
  exact div_pos (mul_pos hc (by linarith)) (by linarith)

private lemma laplaceNorm_sq (m : ℕ) {c : ℝ} (hc : 0 < c) :
    laplaceNorm m c ^ 2 =
      (2 * c) ^ (2 * m + 1) / ((2 * m)! : ℝ) := by
  have hfac : 0 < ((2 * m)! : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m)
  unfold laplaceNorm
  exact Real.sq_sqrt
    (div_nonneg (pow_nonneg (by linarith : 0 ≤ 2 * c) _) hfac.le)

private lemma continuous_laplaceFun (m : ℕ) (c z : ℝ) :
    Continuous (laplaceFun m c z) := by
  unfold laplaceFun
  fun_prop

private lemma aestronglyMeasurable_laplaceFun (m : ℕ) (c z : ℝ) :
    AEStronglyMeasurable (laplaceFun m c z)
      (volume.restrict (Ioi (0 : ℝ))) := by
  exact (continuous_laplaceFun m c z).aestronglyMeasurable

private lemma integrableOn_laplaceFun_sq (m : ℕ) {c z : ℝ}
    (hc : 0 < c) (hz : |z| < 1) :
    IntegrableOn (fun t : ℝ => laplaceFun m c z t ^ 2)
      (Ioi (0 : ℝ)) := by
  have hr : 0 < 2 * laplaceRate c z :=
    mul_pos (by norm_num) (laplaceRate_pos hc hz)
  have hbase := integrableOn_pow_mul_exp_neg_mul (m * 2) hr
  have hscaled :=
    hbase.const_mul ((laplaceNorm m c / (1 - z) ^ (2 * m + 1)) ^ 2)
  refine hscaled.congr (Filter.Eventually.of_forall (fun t => ?_))
  symm
  have he :
      Real.exp (-(t * laplaceRate c z)) ^ 2 =
        Real.exp (-((2 * laplaceRate c z) * t)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [laplaceFun, mul_pow]
  rw [he, pow_mul]
  ring

private lemma memLp_laplaceFun (m : ℕ) {c z : ℝ}
    (hc : 0 < c) (hz : |z| < 1) :
    MemLp (laplaceFun m c z) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply
    (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_laplaceFun m c z)).2
  exact integrableOn_laplaceFun_sq m hc hz

private noncomputable def laplaceVector (m : ℕ) (c : ℝ) (hc : 0 < c)
    (z : DiskParameter) : Half2 :=
  (memLp_laplaceFun m hc z.property).toLp (laplaceFun m c (z : ℝ))

/-! Rational identities for the exponential rates. -/

private lemma laplaceRate_add (c z w : ℝ)
    (hz : 1 - z ≠ 0) (hw : 1 - w ≠ 0) :
    laplaceRate c z + laplaceRate c w =
      2 * c * (1 - z * w) / ((1 - z) * (1 - w)) := by
  unfold laplaceRate
  field_simp [hz, hw] <;> ring

private lemma laplaceRate_mobius (c : ℝ) {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    laplaceRate c (s * diskMobius s z) =
      c * (1 + s ^ 2 - 2 * s * z) / (1 - s ^ 2) := by
  have hd : 1 - s * z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hz)
  have hA : 1 - s ^ 2 ≠ 0 :=
    ne_of_gt (disk_one_sub_sq_pos hs0 hs1)
  unfold laplaceRate
  rw [one_add_mul_diskMobius hd, one_sub_mul_diskMobius hd]
  field_simp [hd, hA] <;> ring

private lemma laplaceRate_mobius_affine (c : ℝ) {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hz : |z| < 1) :
    laplaceRate c (s * diskMobius s z) =
      c * (1 + s ^ 2) / (1 - s ^ 2) -
        (2 * c * s / (1 - s ^ 2)) * z := by
  rw [laplaceRate_mobius c hs0 hs1 hz]
  have hA : 1 - s ^ 2 ≠ 0 :=
    ne_of_gt (disk_one_sub_sq_pos hs0 hs1)
  field_simp [hA] <;> ring

/-! Evaluation of the half-line Gram matrix. -/

/-- The elementary Gamma integral at a natural exponent. -/
private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (∫ t : ℝ in Ioi (0 : ℝ), t ^ n * Real.exp (-(r * t))) =
      (n ! : ℝ) / r ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := r) (by positivity) hr
  have hgamma : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) :=
    Real.Gamma_nat_eq_factorial n
  rw [hgamma] at h
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring] at h
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
    simp
  calc
    (∫ t : ℝ in Ioi (0 : ℝ), t ^ n * Real.exp (-(r * t))) =
        (1 / r) ^ (n + 1) * (n ! : ℝ) := by
      simpa only [hcast, Real.rpow_natCast] using h
    _ = (n ! : ℝ) / r ^ (n + 1) := by
      rw [one_div_pow]
      ring

private lemma laplaceFun_mul (m : ℕ) (c z w t : ℝ) :
    laplaceFun m c z t * laplaceFun m c w t =
      ((laplaceNorm m c / (1 - z) ^ (2 * m + 1)) *
        (laplaceNorm m c / (1 - w) ^ (2 * m + 1))) *
      (t ^ (2 * m) *
        Real.exp (-((laplaceRate c z + laplaceRate c w) * t))) := by
  have he :
      Real.exp (-(t * laplaceRate c z)) *
          Real.exp (-(t * laplaceRate c w)) =
        Real.exp (-((laplaceRate c z + laplaceRate c w) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ht : t ^ m * t ^ m = t ^ (2 * m) := by
    rw [two_mul, pow_add]
  calc
    laplaceFun m c z t * laplaceFun m c w t =
        ((laplaceNorm m c / (1 - z) ^ (2 * m + 1)) *
          (laplaceNorm m c / (1 - w) ^ (2 * m + 1))) *
        ((t ^ m * t ^ m) *
          (Real.exp (-(t * laplaceRate c z)) *
            Real.exp (-(t * laplaceRate c w)))) := by
      unfold laplaceFun
      ring
    _ = _ := by rw [ht, he]

private lemma integral_laplaceFun_mul (m : ℕ) {c z w : ℝ}
    (hc : 0 < c) (hz : |z| < 1) (hw : |w| < 1) :
    (∫ t : ℝ in Ioi (0 : ℝ),
      laplaceFun m c z t * laplaceFun m c w t) =
      1 / (1 - z * w) ^ (2 * m + 1) := by
  have hr : 0 < laplaceRate c z + laplaceRate c w :=
    add_pos (laplaceRate_pos hc hz) (laplaceRate_pos hc hw)
  have hdz : 1 - z ≠ 0 :=
    ne_of_gt (sub_pos.mpr (abs_lt.mp hz).2)
  have hdw : 1 - w ≠ 0 :=
    ne_of_gt (sub_pos.mpr (abs_lt.mp hw).2)
  have hzw : 1 - z * w ≠ 0 :=
    ne_of_gt (disk_kernel_pos hz hw)
  have hfac : 0 < ((2 * m)! : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m)
  calc
    (∫ t : ℝ in Ioi (0 : ℝ),
      laplaceFun m c z t * laplaceFun m c w t) =
        ((laplaceNorm m c / (1 - z) ^ (2 * m + 1)) *
          (laplaceNorm m c / (1 - w) ^ (2 * m + 1))) *
        (∫ t : ℝ in Ioi (0 : ℝ),
          t ^ (2 * m) *
            Real.exp (-((laplaceRate c z + laplaceRate c w) * t))) := by
      simp_rw [laplaceFun_mul]
      rw [integral_const_mul]
    _ = (laplaceNorm m c ^ 2 /
          ((1 - z) ^ (2 * m + 1) * (1 - w) ^ (2 * m + 1))) *
        (((2 * m)! : ℝ) /
          (laplaceRate c z + laplaceRate c w) ^ (2 * m + 1)) := by
      rw [integral_pow_mul_exp_neg_mul_Ioi (2 * m) hr,
        div_mul_div_comm, ← pow_two]
    _ = 1 / (1 - z * w) ^ (2 * m + 1) := by
      rw [laplaceNorm_sq m hc, laplaceRate_add c z w hdz hdw]
      simp only [div_pow, mul_pow]
      field_simp [hdz, hdw, hzw, ne_of_gt hc, ne_of_gt hfac] <;> ring

private lemma laplaceVector_coeFn (m : ℕ) (c : ℝ) (hc : 0 < c)
    (z : DiskParameter) :
    (laplaceVector m c hc z : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] laplaceFun m c (z : ℝ) := by
  exact (memLp_laplaceFun m hc z.property).coeFn_toLp

private lemma laplaceVector_inner (m : ℕ) (c : ℝ) (hc : 0 < c)
    (z w : DiskParameter) :
    inner ℝ (laplaceVector m c hc z) (laplaceVector m c hc w) =
      1 / (1 - (z : ℝ) * (w : ℝ)) ^ (2 * m + 1) := by
  calc
    inner ℝ (laplaceVector m c hc z) (laplaceVector m c hc w) =
        ∫ t : ℝ in Ioi (0 : ℝ),
          laplaceFun m c (z : ℝ) t * laplaceFun m c (w : ℝ) t := by
      change
        (∫ t : ℝ in Ioi (0 : ℝ),
          inner ℝ (laplaceVector m c hc z t) (laplaceVector m c hc w t)) = _
      apply integral_congr_ae
      filter_upwards [laplaceVector_coeFn m c hc z,
        laplaceVector_coeFn m c hc w] with t hz hw
      rw [hz, hw]
      first
      | rfl
      | exact mul_comm _ _
    _ = _ := integral_laplaceFun_mul m hc z.property w.property

/-! Uniqueness of scalar coefficients and totality of the sequence kernels. -/

/-- A scalar power series vanishing on the real unit disk has zero coefficients. -/
private lemma scalar_coeff_eq_zero_of_hasSum_zero
    (b : ℕ → ℝ)
    (h : ∀ z : ℝ, |z| < 1 →
      HasSum (fun n : ℕ => b n * z ^ n) 0) :
    ∀ n : ℕ, b n = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ b
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    have hsmall : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 := by
      filter_upwards
        [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)]
        with z hz
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hz
    filter_upwards [hsmall] with z hz
    simpa only [p, FormalMultilinearSeries.coeff_ofScalars,
      zero_add, Pi.zero_apply, smul_eq_mul, mul_comm] using h z hz
  have hb : b = 0 := by
    simpa only [p, FormalMultilinearSeries.ofScalars_series_eq_zero] using hp.eq_zero
  intro n
  exact congrFun hb n

/-- Pairing an arbitrary square-summable sequence with a kernel is an ordinary
convergent scalar series. -/
private lemma kernelVector_hasSum_inner (m : ℕ) (x : Seq2)
    (z : DiskParameter) :
    HasSum (fun i : ℕ => x i * kernelCoeff m (z : ℝ) i)
      (inner ℝ x (kernelVector m z)) := by
  have hxsq : Summable (fun i : ℕ => x i ^ 2) := by
    have hx :=
      (memℓp_gen_iff
        (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp x)
    simpa only [
      show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,
      Real.rpow_two, Real.norm_eq_abs, sq_abs] using hx
  have hksq := kernelCoeff_sq_summable m z.property
  have hbound : ∀ i : ℕ,
      ‖x i * kernelCoeff m (z : ℝ) i‖ ≤
        x i ^ 2 + kernelCoeff m (z : ℝ) i ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [
      sq_nonneg (|x i| - |kernelCoeff m (z : ℝ) i|),
      sq_nonneg (x i),
      sq_nonneg (kernelCoeff m (z : ℝ) i),
      sq_abs (x i),
      sq_abs (kernelCoeff m (z : ℝ) i)]
  have hnorm :
      Summable (fun i : ℕ => ‖x i * kernelCoeff m (z : ℝ) i‖) := by
    first
    | exact Summable.of_nonneg_of_le
        (fun i => norm_nonneg _) hbound (hxsq.add hksq)
    | exact (hxsq.add hksq).of_nonneg_of_le
        (fun i => norm_nonneg _) hbound
  have hs : Summable (fun i : ℕ => x i * kernelCoeff m (z : ℝ) i) :=
    hnorm.of_norm
  have hi :
      inner ℝ x (kernelVector m z) =
        ∑' i : ℕ, x i * kernelCoeff m (z : ℝ) i := by
    rw [lp.inner_eq_tsum]
    congr 1
    funext i
    change inner ℝ (x i) (kernelCoeff m (z : ℝ) i) =
      x i * kernelCoeff m (z : ℝ) i
    first
    | rfl
    | exact mul_comm _ _
  rw [hi]
  exact hs.hasSum

private lemma kernelCoeff_weight_pos (m i : ℕ) :
    0 < Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) := by
  apply Real.sqrt_pos.2
  exact_mod_cast (Nat.choose_pos (by omega : 2 * m ≤ i + 2 * m))

/-- Orthogonality to every kernel vector forces every sequence coordinate to vanish. -/
private lemma kernelVector_eq_zero_of_inner_eq_zero
    (m : ℕ) (x : Seq2)
    (hx : ∀ z : DiskParameter, inner ℝ x (kernelVector m z) = 0) :
    x = 0 := by
  have hc : ∀ i : ℕ,
      x i * Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) = 0 := by
    apply scalar_coeff_eq_zero_of_hasSum_zero
    intro z hz
    have hs := kernelVector_hasSum_inner m x (⟨z, hz⟩ : DiskParameter)
    rw [hx] at hs
    simpa only [kernelCoeff, mul_assoc] using hs
  ext i
  change x i = 0
  exact (mul_eq_zero.mp (hc i)).resolve_right
    (ne_of_gt (kernelCoeff_weight_pos m i))

/-- The real binomial kernel vectors form a total family in `Seq2`. -/
private lemma kernelVector_total (m : ℕ) :
    Dense (Submodule.span ℝ (Set.range (kernelVector m)) : Set Seq2) := by
  have hbot :
      (Submodule.span ℝ (Set.range (kernelVector m)))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply kernelVector_eq_zero_of_inner_eq_zero m x
    intro z
    have hk :
        kernelVector m z ∈ Submodule.span ℝ (Set.range (kernelVector m)) :=
      Submodule.subset_span ⟨z, rfl⟩
    first
    | simpa only [real_inner_comm] using
        (Submodule.inner_right_of_mem_orthogonal hk hx)
    | simpa only [real_inner_comm] using
        (inner_right_of_mem_orthogonal hk hx)
  have hclosure :
      (Submodule.span ℝ (Set.range (kernelVector m))).topologicalClosure = ⊤ := by
    first
    | exact (Submodule.topologicalClosure_eq_top_iff
        (K := Submodule.span ℝ (Set.range (kernelVector m)))).2 hbot
    | exact
        ((Submodule.span ℝ (Set.range (kernelVector m))).topologicalClosure_eq_top_iff).2
          hbot
  intro x
  change x ∈ (Submodule.span ℝ (Set.range (kernelVector m))).topologicalClosure
  rw [hclosure]
  trivial

/-- The disk action specialized to the total binomial kernel family. -/
private lemma exists_kernel_diskWeight_equiv
    (m : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ V : Seq2 ≃ₗᵢ[ℝ] Seq2,
      ∀ z : DiskParameter, V (kernelVector m z) =
        diskWeight m s z •
          kernelVector m (diskMobiusEquiv s hs0 hs1 z) := by
  exact exists_diskWeight_equiv m (kernelVector m)
    (kernelVector_inner m) (kernelVector_total m) hs0 hs1

/-! Construction of the common half-line isometry. -/

/-- The Laplace kernel realizes the binomial kernel isometrically. -/
private lemma exists_laplace_isometry (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ O : Seq2 →ₗᵢ[ℝ] Half2,
      ∀ z : DiskParameter, O (kernelVector m z) = laplaceVector m c hc z := by
  refine exists_isometry_of_gram_eq
    (kernelVector m) (laplaceVector m c hc) ?_ (kernelVector_total m)
  intro z w
  rw [kernelVector_inner, laplaceVector_inner]

/-- The composition on kernel vectors, before simplifying the hyperbolic parameters. -/
private lemma factorized_kernel_action
    (m : ℕ) (c : ℝ) (hc : 0 < c)
    (O : Seq2 →ₗᵢ[ℝ] Half2)
    (hO : ∀ z : DiskParameter,
      O (kernelVector m z) = laplaceVector m c hc z)
    (θ : ℝ) (hθ : 0 < θ)
    (V : Seq2 ≃ₗᵢ[ℝ] Seq2)
    (hV : ∀ z : DiskParameter, V (kernelVector m z) =
      diskWeight m (Real.exp (-θ)) z •
        kernelVector m
          (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
            (damping_parameter_mem_Ioo hθ).2 z))
    (z : DiskParameter) :
    O (dampingOperator θ m hθ.le (V (kernelVector m z))) =
      (diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m) •
        laplaceVector m c hc
          (dampedDiskParameter θ hθ
            (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
              (damping_parameter_mem_Ioo hθ).2 z)) := by
  rw [hV z, map_smul, dampingOperator_kernelVector θ m hθ,
    map_smul, map_smul, hO, smul_smul]

/-! The damped kernel action as a generating function of the moment functions. -/

/-- The generating function of the moment functions. -/
private noncomputable def modeKernel (a θ : ℝ) (m : ℕ) (z t : ℝ) : ℝ :=
  (a * t) ^ m / √((2 * m)! : ℝ) *
    Real.exp (-(t * (a * Real.cosh θ - a * z)))

private lemma sqrt_factorial_two_mul_pos (m : ℕ) :
    0 < √((2 * m)! : ℝ) := by
  have hfac : 0 < ((2 * m)! : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m)
  exact Real.sqrt_pos.2 hfac

/-- The exponential rate at the damped Möbius parameter is affine. -/
private lemma laplaceRate_damped {c a θ z : ℝ}
    (hθ : 0 < θ) (hac : a * Real.sinh θ = c) (hz : |z| < 1) :
    laplaceRate c (Real.exp (-θ) * diskMobius (Real.exp (-θ)) z) =
      a * Real.cosh θ - a * z := by
  have hs0 : 0 < Real.exp (-θ) := Real.exp_pos _
  have hs1 : Real.exp (-θ) < 1 := (damping_parameter_mem_Ioo hθ).2
  have hA : 1 - Real.exp (-θ) ^ 2 ≠ 0 :=
    ne_of_gt (disk_one_sub_sq_pos hs0 hs1)
  have he : Real.exp θ = (Real.exp (-θ))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  rw [laplaceRate_mobius_affine c hs0 hs1 hz, ← hac,
    Real.sinh_eq, Real.cosh_eq, he]
  generalize Real.exp (-θ) = s at hs0 hA ⊢
  have hs : s ≠ 0 := hs0.ne'
  field_simp

/-- Extraction of the square root in the scalar factor. -/
private lemma scalar_root_identity (m : ℕ) {A b F : ℝ}
    (hA : 0 < A) (hb : 0 < b) :
    √(A ^ (2 * m + 1)) * √((b * A) ^ (2 * m + 1) / F) =
      A ^ (2 * m + 1) * b ^ m * (√b / √F) := by
  have harg :
      A ^ (2 * m + 1) * ((b * A) ^ (2 * m + 1) / F) =
        (A ^ (2 * m + 1) * b ^ m) ^ 2 * (b / F) := by
    rw [mul_pow b A, pow_succ b (2 * m), mul_comm 2 m, pow_mul b m 2]
    ring
  rw [← Real.sqrt_mul (pow_pos hA _).le, harg,
    Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_pos (pow_pos hA _) (pow_pos hb _)).le,
    Real.sqrt_div hb.le]

/-- The scalar in front of the damped Laplace kernel does not depend on `z`. -/
private lemma damped_scalar (m : ℕ) {c a θ z : ℝ}
    (ha : 0 < a) (hθ : 0 < θ)
    (hac : a * Real.sinh θ = c) (hz : |z| < 1) :
    diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m *
        (laplaceNorm m c /
          (1 - Real.exp (-θ) * diskMobius (Real.exp (-θ)) z) ^ (2 * m + 1)) =
      √(a * Real.exp θ) * (a ^ m / √((2 * m)! : ℝ)) := by
  have hs0 : 0 < Real.exp (-θ) := Real.exp_pos _
  have hs1 : Real.exp (-θ) < 1 := (damping_parameter_mem_Ioo hθ).2
  have hA : 0 < 1 - Real.exp (-θ) ^ 2 := disk_one_sub_sq_pos hs0 hs1
  have hd : 1 - Real.exp (-θ) * z ≠ 0 :=
    ne_of_gt (diskMobius_den_pos hs0 hs1 hz)
  have he : Real.exp θ = (Real.exp (-θ))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  have h2c : 2 * c =
      (a * (Real.exp (-θ))⁻¹) * (1 - Real.exp (-θ) ^ 2) := by
    rw [← hac, Real.sinh_eq, he]
    field_simp
  rw [one_sub_mul_diskMobius hd, he]
  unfold diskWeight laplaceNorm
  rw [h2c]
  have hF := sqrt_factorial_two_mul_pos m
  generalize Real.exp (-θ) = s at hs0 hA hd ⊢
  have hb : 0 < a * s⁻¹ := mul_pos ha (inv_pos.mpr hs0)
  have hroot := scalar_root_identity m (F := ((2 * m)! : ℝ)) hA hb
  have hAN : (1 - s ^ 2) ^ (2 * m + 1) ≠ 0 := (pow_pos hA _).ne'
  have hdN : (1 - s * z) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hd
  have hsm : s ^ m ≠ 0 := (pow_pos hs0 m).ne'
  rw [div_pow]
  calc
    _ = (√((1 - s ^ 2) ^ (2 * m + 1)) *
          √((a * s⁻¹ * (1 - s ^ 2)) ^ (2 * m + 1) / ((2 * m)! : ℝ))) *
          s ^ m / (1 - s ^ 2) ^ (2 * m + 1) := by
      field_simp
    _ = _ := by
      rw [hroot, mul_pow a s⁻¹ m, inv_pow]
      field_simp

/-- The damped Laplace kernel is a constant multiple of the generating function. -/
private lemma damped_laplaceFun (m : ℕ) {c a θ z : ℝ}
    (ha : 0 < a) (hθ : 0 < θ)
    (hac : a * Real.sinh θ = c) (hz : |z| < 1) (t : ℝ) :
    diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m *
        laplaceFun m c (Real.exp (-θ) * diskMobius (Real.exp (-θ)) z) t =
      √(a * Real.exp θ) * modeKernel a θ m z t := by
  have hscalar := damped_scalar m ha hθ hac hz
  unfold laplaceFun modeKernel
  rw [laplaceRate_damped hθ hac hz, mul_pow]
  linear_combination
    (t ^ m * Real.exp (-(t * (a * Real.cosh θ - a * z)))) * hscalar

/-- The binomial weight against the normalization of the moment functions. -/
private lemma choose_factorial_weight (m i : ℕ) :
    Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) /
        √((i ! : ℝ) * ((i + 2 * m)! : ℝ)) =
      1 / (√((2 * m)! : ℝ) * (i ! : ℝ)) := by
  have hfac :
      ((i + 2 * m).choose (2 * m) : ℝ) * (i ! : ℝ) * ((2 * m)! : ℝ) =
        ((i + 2 * m)! : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i (2 * m)
  have hi : 0 < (i ! : ℝ) := by
    exact_mod_cast Nat.factorial_pos i
  have hC := kernelCoeff_weight_pos m i
  have hF := sqrt_factorial_two_mul_pos m
  have hroot :
      √((i ! : ℝ) * ((i + 2 * m)! : ℝ)) =
        (i ! : ℝ) * (Real.sqrt ((i + 2 * m).choose (2 * m) : ℝ) *
          √((2 * m)! : ℝ)) := by
    rw [← hfac,
      show (i ! : ℝ) * (((i + 2 * m).choose (2 * m) : ℝ) * (i ! : ℝ) *
          ((2 * m)! : ℝ)) =
        (i ! : ℝ) ^ 2 * (((i + 2 * m).choose (2 * m) : ℝ) *
          ((2 * m)! : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.le,
      Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hroot]
  field_simp

private lemma modeFun_mul_kernelCoeff (a θ : ℝ) (m : ℕ) (z t : ℝ) (i : ℕ) :
    modeFun a θ m i t * kernelCoeff m z i =
      ((a * t) ^ m / √((2 * m)! : ℝ) *
          Real.exp (-(t * (a * Real.cosh θ)))) *
        ((a * t * z) ^ i / (i ! : ℝ)) := by
  have hw := choose_factorial_weight m i
  unfold modeFun kernelCoeff
  rw [mul_pow (a * t) z i, pow_add]
  linear_combination
    ((a * t) ^ i * (a * t) ^ m *
      Real.exp (-(t * (a * Real.cosh θ))) * z ^ i) * hw

/-- The pointwise generating series of the moment functions. -/
private lemma modeFun_hasSum (a θ : ℝ) (m : ℕ) (z t : ℝ) :
    HasSum (fun i : ℕ => modeFun a θ m i t * kernelCoeff m z i)
      (modeKernel a θ m z t) := by
  have hexp : HasSum (fun i : ℕ => (a * t * z) ^ i / (i ! : ℝ))
      (Real.exp (a * t * z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * t * z)
  have h := hexp.mul_left
    ((a * t) ^ m / √((2 * m)! : ℝ) *
      Real.exp (-(t * (a * Real.cosh θ))))
  have hvalue :
      (a * t) ^ m / √((2 * m)! : ℝ) *
          Real.exp (-(t * (a * Real.cosh θ))) * Real.exp (a * t * z) =
        modeKernel a θ m z t := by
    unfold modeKernel
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hvalue] at h
  simpa only [modeFun_mul_kernelCoeff] using h

/-! Square integrability of the generating function. -/

private lemma continuous_modeKernel (a θ : ℝ) (m : ℕ) (z : ℝ) :
    Continuous (modeKernel a θ m z) := by
  unfold modeKernel
  fun_prop

private lemma memLp_modeKernel {a : ℝ} (θ : ℝ) (m : ℕ) {z : ℝ}
    (ha : 0 < a) (hz : |z| < 1) :
    MemLp (modeKernel a θ m z) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply
    (memLp_two_iff_integrable_sq
      (continuous_modeKernel a θ m z).aestronglyMeasurable).2
  have hrate : 0 < a * Real.cosh θ - a * z := by
    have hcz : 0 < Real.cosh θ - z := by
      linarith [Real.one_le_cosh θ, (abs_lt.mp hz).2]
    nlinarith [mul_pos ha hcz]
  have hr : 0 < 2 * (a * Real.cosh θ - a * z) :=
    mul_pos (by norm_num) hrate
  have hscaled :=
    (integrableOn_pow_mul_exp_neg_mul (m * 2) hr).const_mul
      ((a ^ m / √((2 * m)! : ℝ)) ^ 2)
  refine hscaled.congr (Filter.Eventually.of_forall (fun t => ?_))
  symm
  have he :
      Real.exp (-(t * (a * Real.cosh θ - a * z))) ^ 2 =
        Real.exp (-((2 * (a * Real.cosh θ - a * z)) * t)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [modeKernel, mul_pow, div_pow]
  rw [he, pow_mul]
  ring

/-! Pairing with a fixed square-integrable function. -/

private lemma half2_integrable_mul (h : Half2) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun t => h t * g t) (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp h).integrable_mul hg

private lemma half2_inner_eq (h u : Half2) {g : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) :
    inner ℝ h u = ∫ t in Ioi (0 : ℝ), h t * g t := by
  change (∫ t in Ioi (0 : ℝ), inner ℝ (h t) (u t)) = _
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  rw [ht]
  first
  | rfl
  | exact mul_comm _ _

private lemma abs_kernelCoeff (m : ℕ) (z : ℝ) (i : ℕ) :
    |kernelCoeff m z i| = kernelCoeff m |z| i := by
  unfold kernelCoeff
  rw [abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma kernelCoeff_abs_nonneg (m : ℕ) (z : ℝ) (i : ℕ) :
    0 ≤ kernelCoeff m |z| i := by
  rw [← abs_kernelCoeff]
  exact abs_nonneg _

/-- The integrals of the absolute terms of the paired series are summable. -/
private lemma paired_modeFun_summable (m : ℕ) {a : ℝ} (θ : ℝ)
    (ha : 0 < a) (h : Half2) {z : ℝ} (hz : |z| < 1) :
    Summable (fun i : ℕ => ∫ t in Ioi (0 : ℝ),
      ‖h t * modeFun a θ m i t * kernelCoeff m z i‖) := by
  have hint : ∀ i : ℕ, Integrable
      (fun t => h t * modeFun a θ m i t * kernelCoeff m z i)
      (volume.restrict (Ioi (0 : ℝ))) := fun i =>
    (half2_integrable_mul h (memLp_modeFun θ m i ha)).mul_const _
  have hzabs : |(|z|)| < 1 := by rwa [abs_abs]
  have hbound : Integrable
      (fun t => ‖h t * modeKernel a θ m |z| t‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (half2_integrable_mul h (memLp_modeKernel θ m ha hzabs)).norm
  refine summable_of_sum_le
    (c := ∫ t in Ioi (0 : ℝ), ‖h t * modeKernel a θ m |z| t‖)
    (fun i => integral_nonneg (fun t => norm_nonneg _)) ?_
  intro u
  rw [← integral_finsetSum u (fun i _ => (hint i).norm)]
  refine setIntegral_mono_on
    (integrable_finsetSum u (fun i _ => (hint i).norm)) hbound
    measurableSet_Ioi ?_
  intro t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hterm : ∀ i : ℕ,
      ‖h t * modeFun a θ m i t * kernelCoeff m z i‖ =
        |h t| * (modeFun a θ m i t * kernelCoeff m |z| i) := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_modeFun θ m i ha.le ht0, abs_kernelCoeff, mul_assoc]
  have hsum := modeFun_hasSum a θ m |z| t
  have hnonneg : ∀ i : ℕ,
      0 ≤ modeFun a θ m i t * kernelCoeff m |z| i := fun i =>
    mul_nonneg (modeFun_nonneg θ m i ha.le ht0)
      (kernelCoeff_abs_nonneg m z i)
  have hle := sum_le_hasSum u (fun i _ => hnonneg i) hsum
  simp only [hterm]
  rw [← Finset.mul_sum, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hle.trans (le_abs_self _))
    (abs_nonneg _)

/-- The generating series may be integrated against a square-integrable function. -/
private lemma paired_modeFun_hasSum (m : ℕ) {a : ℝ} (θ : ℝ)
    (ha : 0 < a) (h : Half2) {z : ℝ} (hz : |z| < 1) :
    HasSum
      (fun i : ℕ =>
        (∫ t in Ioi (0 : ℝ), h t * modeFun a θ m i t) * kernelCoeff m z i)
      (∫ t in Ioi (0 : ℝ), h t * modeKernel a θ m z t) := by
  have hint : ∀ i : ℕ, Integrable
      (fun t => h t * modeFun a θ m i t * kernelCoeff m z i)
      (volume.restrict (Ioi (0 : ℝ))) := fun i =>
    (half2_integrable_mul h (memLp_modeFun θ m i ha)).mul_const _
  have hmain := hasSum_integral_of_summable_integral_norm hint
    (paired_modeFun_summable m θ ha h hz)
  have hpoint : ∀ t : ℝ,
      (∑' i : ℕ, h t * modeFun a θ m i t * kernelCoeff m z i) =
        h t * modeKernel a θ m z t := by
    intro t
    have hs := (modeFun_hasSum a θ m z t).mul_left (h t)
    simpa only [mul_assoc] using hs.tsum_eq
  simpa only [hpoint, integral_mul_const] using hmain

/-- The coordinate expansion of a kernel vector under a continuous functional. -/
private lemma kernelVector_hasSum_functional (m : ℕ) (z : DiskParameter)
    (L : Seq2 →L[ℝ] ℝ) :
    HasSum
      (fun i : ℕ => L (lp.single 2 i (1 : ℝ)) * kernelCoeff m (z : ℝ) i)
      (L (kernelVector m z)) := by
  have hs := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤)
    (kernelVector m z)).mapL L
  refine hs.congr_fun ?_
  intro i
  have hsingle :
      (lp.single 2 i (kernelVector m z i) : Seq2) =
        kernelCoeff m (z : ℝ) i •
          (lp.single 2 i (1 : ℝ) : Seq2) := by
    rw [← lp.single_smul, kernelVector_apply, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm]

/-! Coefficient identification. -/

/-- The computed kernel action in terms of the generating function. -/
private lemma kernel_action_coeFn
    (m : ℕ) (c : ℝ) (hc : 0 < c)
    (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ)
    (hac : a * Real.sinh θ = c) (z : DiskParameter) :
    (((diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m) •
        laplaceVector m c hc
          (dampedDiskParameter θ hθ
            (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
              (damping_parameter_mem_Ioo hθ).2 z)) : Half2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => √(a * Real.exp θ) * modeKernel a θ m (z : ℝ) t := by
  filter_upwards [
    Lp.coeFn_smul (diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m)
      (laplaceVector m c hc
        (dampedDiskParameter θ hθ
          (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
            (damping_parameter_mem_Ioo hθ).2 z))),
    laplaceVector_coeFn m c hc
      (dampedDiskParameter θ hθ
        (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
          (damping_parameter_mem_Ioo hθ).2 z))] with t hsmul hlap
  rw [hsmul, Pi.smul_apply, hlap, smul_eq_mul]
  exact damped_laplaceFun m ha hθ hac z.property t

/-- Weak form of the coefficient identification for an operator with the
right action on all kernel vectors. -/
private lemma weak_mode_identity (m : ℕ) {a : ℝ} (θ : ℝ) (ha : 0 < a) (r : ℝ)
    (T : Seq2 →L[ℝ] Half2)
    (hT : ∀ z : DiskParameter,
      (T (kernelVector m z) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => r * modeKernel a θ m (z : ℝ) t)
    (h : Half2) (i : ℕ) :
    inner ℝ h (T (lp.single 2 i (1 : ℝ))) =
      r * ∫ t in Ioi (0 : ℝ), h t * modeFun a θ m i t := by
  let L : Seq2 →L[ℝ] ℝ := (innerSL ℝ h).comp T
  have hzero : ∀ j : ℕ,
      (L (lp.single 2 j (1 : ℝ)) -
          r * ∫ t in Ioi (0 : ℝ), h t * modeFun a θ m j t) *
        Real.sqrt ((j + 2 * m).choose (2 * m) : ℝ) = 0 := by
    apply scalar_coeff_eq_zero_of_hasSum_zero
    intro z hz
    have hleft := kernelVector_hasSum_functional m ⟨z, hz⟩ L
    have hright := (paired_modeFun_hasSum m θ ha h hz).mul_left r
    have hvalue : L (kernelVector m ⟨z, hz⟩) =
        r * ∫ t in Ioi (0 : ℝ), h t * modeKernel a θ m z t := by
      change inner ℝ h (T (kernelVector m ⟨z, hz⟩)) = _
      rw [half2_inner_eq h _ (hT ⟨z, hz⟩), ← integral_const_mul]
      congr 1
      funext t
      ring
    rw [hvalue] at hleft
    have hdiff := hleft.sub hright
    rw [sub_self] at hdiff
    refine hdiff.congr_fun ?_
    intro j
    unfold kernelCoeff
    ring
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp (hzero i)).resolve_right
      (ne_of_gt (kernelCoeff_weight_pos m i)))

/-- Extracting the normalized moment functions from the computed kernel action. -/
private lemma mode_identity_of_kernel_action
    (m : ℕ) (c : ℝ) (hc : 0 < c)
    (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ)
    (hac : a * Real.sinh θ = c)
    (O : Seq2 →ₗᵢ[ℝ] Half2)
    (V : Seq2 ≃ₗᵢ[ℝ] Seq2)
    (hkernel : ∀ z : DiskParameter,
      O (dampingOperator θ m hθ.le (V (kernelVector m z))) =
        (diskWeight m (Real.exp (-θ)) z * Real.exp (-θ) ^ m) •
          laplaceVector m c hc
            (dampedDiskParameter θ hθ
              (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ))
                (damping_parameter_mem_Ioo hθ).2 z))) :
    ∀ i : ℕ,
      (O (dampingOperator θ m hθ.le
        (V (lp.single 2 i (1 : ℝ)))) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t => √(a * Real.exp θ) * modeFun a θ m i t := by
  intro i
  let T : Seq2 →L[ℝ] Half2 :=
    O.toContinuousLinearMap.comp
      ((dampingOperator θ m hθ.le).comp
        V.toLinearIsometry.toContinuousLinearMap)
  have hT : ∀ z : DiskParameter,
      (T (kernelVector m z) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => √(a * Real.exp θ) * modeKernel a θ m (z : ℝ) t := by
    intro z
    have hz : T (kernelVector m z) = _ := hkernel z
    rw [hz]
    exact kernel_action_coeFn m c hc a θ ha hθ hac z
  have hmem : MemLp (fun t => √(a * Real.exp θ) * modeFun a θ m i t) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_modeFun θ m i ha).const_mul _
  have hweak : ∀ h : Half2,
      inner ℝ h (T (lp.single 2 i (1 : ℝ)) - hmem.toLp _) = 0 := by
    intro h
    rw [inner_sub_right,
      weak_mode_identity m θ ha (√(a * Real.exp θ)) T hT h i,
      half2_inner_eq h _ hmem.coeFn_toLp, ← integral_const_mul,
      sub_eq_zero]
    congr 1
    funext t
    ring
  have heq : T (lp.single 2 i (1 : ℝ)) = hmem.toLp _ :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hweak _))
  change (T (lp.single 2 i (1 : ℝ)) : ℝ → ℝ) =ᵐ[_] _
  rw [heq]
  exact hmem.coeFn_toLp

/-- The remaining factorization problem with the diagonal operator already fixed. -/
private lemma oneSided_factorization_core (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ O : Seq2 →ₗᵢ[ℝ] Half2,
      ∀ (a θ : ℝ) (_ha : 0 < a) (hθ : 0 < θ),
        a * Real.sinh θ = c →
        ∃ V : Seq2 ≃ₗᵢ[ℝ] Seq2,
          ∀ i : ℕ,
            (O (dampingOperator θ m hθ.le
              (V (lp.single 2 i (1 : ℝ)))) : ℝ → ℝ)
              =ᵐ[volume.restrict (Ioi (0 : ℝ))]
                fun t => √(a * Real.exp θ) * modeFun a θ m i t := by
  obtain ⟨O, hO⟩ := exists_laplace_isometry m c hc
  refine ⟨O, ?_⟩
  intro a θ ha hθ hac
  obtain ⟨V, hV⟩ := exists_kernel_diskWeight_equiv m
    (Real.exp_pos (-θ)) (damping_parameter_mem_Ioo hθ).2
  refine ⟨V, ?_⟩
  exact mode_identity_of_kernel_action m c hc a θ ha hθ hac O V
    (fun z => factorized_kernel_action m c hc O hO θ hθ V hV z)

/-- One isometry `O` serves all pairs `(a, θ)` with the same `c = a sinh θ`. -/
theorem oneSided_factorization (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ O : Seq2 →ₗᵢ[ℝ] Half2, ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
      ∃ (V : Seq2 ≃ₗᵢ[ℝ] Seq2) (Q : Seq2 →L[ℝ] Seq2),
        (∀ (x : Seq2) (i : ℕ), Q x i = Real.exp (-(θ * (i + m))) * x i) ∧
        ∀ i : ℕ, (O (Q (V (lp.single 2 i (1 : ℝ)))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t => √(a * Real.exp θ) * modeFun a θ m i t := by
  obtain ⟨O, hO⟩ := oneSided_factorization_core m c hc
  refine ⟨O, ?_⟩
  intro a θ ha hθ hac
  obtain ⟨V, hV⟩ := hO a θ ha hθ hac
  refine ⟨V, dampingOperator θ m hθ.le, ?_, hV⟩
  intro x i
  simpa only [Nat.cast_add] using dampingOperator_apply θ m hθ.le x i

/-- The same factorization together with the action of `V` on the vectors `(√C(i+2m, i) z^i)_i`: it is the Möbius map of the disk
with the parameter `e^{-θ}`. -/
theorem oneSided_factorization_disk (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ O : Seq2 →ₗᵢ[ℝ] Half2, ∀ a θ : ℝ, 0 < a → 0 < θ → a * Real.sinh θ = c →
      ∃ (V : Seq2 ≃ₗᵢ[ℝ] Seq2) (Q : Seq2 →L[ℝ] Seq2),
        (∀ (x : Seq2) (i : ℕ), Q x i = Real.exp (-(θ * (i + m))) * x i) ∧
        (∀ i : ℕ, (O (Q (V (lp.single 2 i (1 : ℝ)))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t => √(a * Real.exp θ) * modeFun a θ m i t) ∧
        ∀ (z : ℝ) (x y : Seq2), |z| < 1 → (∀ i, x i = √((i + 2 * m).choose i : ℝ) * z ^ i) →
          (∀ i, y i = √((i + 2 * m).choose i : ℝ) * ((Real.exp (-θ) - z) / (1 - Real.exp (-θ) * z)) ^ i) →
          V x = (√(1 - Real.exp (-θ) ^ 2) ^ (2 * m + 1) / (1 - Real.exp (-θ) * z) ^ (2 * m + 1)) • y := by
  obtain ⟨O, hO⟩ := exists_laplace_isometry m c hc
  refine ⟨O, fun a θ ha hθ hac => ?_⟩
  obtain ⟨V, hV⟩ := exists_kernel_diskWeight_equiv m (Real.exp_pos (-θ)) (damping_parameter_mem_Ioo hθ).2
  refine ⟨V, dampingOperator θ m hθ.le, fun x i => ?_, ?_, fun z x y hz hx hy => ?_⟩
  · simpa only [Nat.cast_add] using dampingOperator_apply θ m hθ.le x i
  · exact mode_identity_of_kernel_action m c hc a θ ha hθ hac O V
      (fun z => factorized_kernel_action m c hc O hO θ hθ V hV z)
  · have hchoose : ∀ i : ℕ, (i + 2 * m).choose i = (i + 2 * m).choose (2 * m) := fun i => Nat.choose_symm_add
    have h1 : x = kernelVector m ⟨z, hz⟩ := by
      ext i
      rw [hx, hchoose, kernelVector_apply, kernelCoeff]
    have h2 : y = kernelVector m (diskMobiusEquiv (Real.exp (-θ)) (Real.exp_pos (-θ)) (damping_parameter_mem_Ioo hθ).2 ⟨z, hz⟩) := by
      ext i
      rw [hy, hchoose, kernelVector_apply, kernelCoeff]
      rfl
    have h3 : 0 ≤ 1 - Real.exp (-θ) ^ 2 := by
      have h4 := (damping_parameter_mem_Ioo hθ).1
      have h5 := (damping_parameter_mem_Ioo hθ).2
      nlinarith
    have h6 : √((1 - Real.exp (-θ) ^ 2) ^ (2 * m + 1)) = √(1 - Real.exp (-θ) ^ 2) ^ (2 * m + 1) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg h3 _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow, Real.mul_self_sqrt h3]
    rw [h1, h2, hV, diskWeight, h6]

end MaxwellCapacity
