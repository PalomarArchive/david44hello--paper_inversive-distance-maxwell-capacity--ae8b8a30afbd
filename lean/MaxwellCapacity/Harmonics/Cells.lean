/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.RealHarm
public import MaxwellCapacity.Harmonics.SphereInt

/-! Sampling of the spherical harmonics up to a degree `J` by integrals over about `J²` cells. The proof uses the kernel
`e^{κ θ·η}`: the harmonics are its eigenfunctions, and it dominates pairs of points in one cell. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Nat ComplexConjugate

namespace MaxwellCapacity

namespace CellSampling

/-! ### The eigenvalues -/

/-- Terms of the series of the eigenvalue of degree `l`. -/
private noncomputable def term (l : ℕ) (κ : ℝ) (n : ℕ) : ℝ := 2 ^ l * κ ^ (l + 2 * n) * (l + n)! / (n ! * (2 * l + 2 * n + 1)!)

/-- The eigenvalue of degree `l` of the kernel `e^{κ θ·η}`. -/
private noncomputable def bes (l : ℕ) (κ : ℝ) : ℝ := ∑' n, term l κ n

private theorem term_eq (l n : ℕ) (κ : ℝ) :
    term l κ n = l ! * (2 * κ) ^ l * (((l + n).choose n : ℝ) * (κ ^ 2) ^ n / (2 * l + 2 * n + 1)!) := by
  have h1 : ((l + n).choose n : ℝ) = (l + n)! / (n ! * l !) := by
    rw [add_comm l n]
    exact Nat.cast_add_choose ℝ
  have h2 : (l ! : ℝ) ≠ 0 := by positivity
  rw [term, h1, pow_add, pow_mul, mul_pow]
  field_simp

private theorem term_nonneg (l : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : 0 ≤ term l κ n := by
  unfold term
  positivity

private theorem summable_term (l : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : Summable (term l κ) := by
  have h1 : Summable fun n : ℕ => l ! * (2 * κ) ^ l * 2 ^ l * ((2 * κ ^ 2) ^ n / n !) :=
    (Real.summable_pow_div_factorial (2 * κ ^ 2)).mul_left _
  refine Summable.of_nonneg_of_le (term_nonneg l hκ) (fun n => ?_) h1
  have h2 : ((l + n).choose n : ℝ) ≤ 2 ^ (l + n) := by exact_mod_cast Nat.choose_le_two_pow (l + n) n
  have h3 : (n ! : ℝ) ≤ (2 * l + 2 * n + 1)! := by exact_mod_cast Nat.factorial_le (by omega)
  have h4 : (0 : ℝ) < n ! := by positivity
  rw [term_eq, mul_assoc (l ! * (2 * κ) ^ l)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((l + n).choose n : ℝ) * (κ ^ 2) ^ n / (2 * l + 2 * n + 1)! ≤ 2 ^ (l + n) * (κ ^ 2) ^ n / n ! :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity)) h4 h3
    _ = _ := by rw [pow_add, mul_pow]; ring

private theorem bes_nonneg (l : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ bes l κ := tsum_nonneg (term_nonneg l hκ)

private theorem fac_two (N : ℕ) : ((N + 2)! : ℝ) = (N + 2) * (N + 1) * N ! := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

/-- The three-term recursion of the eigenvalues. -/
private theorem bes_recursion (l : ℕ) {κ : ℝ} (hκ : 0 < κ) : bes l κ - bes (l + 2) κ = (2 * l + 3) / κ * bes (l + 1) κ := by
  have hs := fun l => summable_term l hκ.le
  have hκ' := hκ.ne'
  have h0 : term l κ 0 = (2 * l + 3) / κ * term (l + 1) κ 0 := by
    have e1 : ((2 * (l + 1) + 2 * 0 + 1)! : ℝ) = (2 * l + 3) * (2 * l + 2) * (2 * l + 1)! := by
      rw [show 2 * (l + 1) + 2 * 0 + 1 = 2 * l + 1 + 2 by ring, fac_two]
      push_cast
      ring
    have e2 : ((l + 1 + 0)! : ℝ) = (l + 1) * l ! := by
      rw [add_zero, Nat.factorial_succ]
      push_cast
      ring
    have e3 : ((2 * l + 1)! : ℝ) ≠ 0 := by positivity
    have e4 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
    have e5 : (2 * (l : ℝ) + 2) ≠ 0 := by positivity
    rw [term, term, e1, e2]
    simp only [mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [pow_succ κ, pow_succ (2 : ℝ)]
    field_simp <;> ring
  have hstep : ∀ n, term l κ (n + 1) - term (l + 2) κ n = (2 * l + 3) / κ * term (l + 1) κ (n + 1) := by
    intro n
    have e1 : ((2 * (l + 1) + 2 * (n + 1) + 1)! : ℝ) = (2 * l + 2 * n + 5) * (2 * l + 2 * n + 4) * (2 * l + 2 * n + 3)! := by
      rw [show 2 * (l + 1) + 2 * (n + 1) + 1 = 2 * l + 2 * n + 3 + 2 by ring, fac_two]
      push_cast
      ring
    have e1' : ((2 * (l + 2) + 2 * n + 1)! : ℝ) = (2 * l + 2 * n + 5) * (2 * l + 2 * n + 4) * (2 * l + 2 * n + 3)! := by
      rw [← e1]
      congr 2
      ring
    have e1'' : ((2 * l + 2 * (n + 1) + 1)! : ℝ) = (2 * l + 2 * n + 3)! := by
      congr 2
    have e2 : ((l + 1 + (n + 1))! : ℝ) = (l + n + 2) * (l + n + 1)! := by
      rw [show l + 1 + (n + 1) = l + n + 1 + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have e2' : ((l + 2 + n)! : ℝ) = (l + n + 2) * (l + n + 1)! := by
      rw [← e2]
      congr 2
      ring
    have e2'' : ((l + (n + 1))! : ℝ) = (l + n + 1)! := by
      congr 2
    have e3 : ((n + 1)! : ℝ) = (n + 1) * n ! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have f1 : ((2 * l + 2 * n + 3)! : ℝ) ≠ 0 := by positivity
    have f2 : (2 * (l : ℝ) + 2 * n + 5) ≠ 0 := by positivity
    have f3 : (2 * (l : ℝ) + 2 * n + 4) ≠ 0 := by positivity
    have f4 : (n : ℝ) + 1 ≠ 0 := by positivity
    have f5 : (n ! : ℝ) ≠ 0 := by positivity
    rw [term, term, term, e1, e1', e1'', e2, e2', e2'', e3, show l + 2 + 2 * n = l + 2 * (n + 1) by ring,
      show l + 1 + 2 * (n + 1) = l + 2 * (n + 1) + 1 by ring, pow_succ κ, pow_add (2 : ℝ) l 2, pow_succ (2 : ℝ) l]
    field_simp
    ring
  have h1 : bes l κ = term l κ 0 + ∑' n, term l κ (n + 1) := (hs l).tsum_eq_zero_add
  have h2 : bes (l + 1) κ = term (l + 1) κ 0 + ∑' n, term (l + 1) κ (n + 1) := (hs (l + 1)).tsum_eq_zero_add
  have h3 : ∑' n, term l κ (n + 1) - bes (l + 2) κ = (2 * l + 3) / κ * ∑' n, term (l + 1) κ (n + 1) := by
    rw [bes, ← ((summable_nat_add_iff 1).2 (hs l)).tsum_sub (hs (l + 2)), ← tsum_mul_left]
    exact tsum_congr hstep
  rw [h1, h2, mul_add, ← h3, ← h0]
  ring

private theorem bes_zero {κ : ℝ} (hκ : κ ≠ 0) : bes 0 κ = Real.sinh κ / κ := by
  rw [← (Real.hasSum_sinh κ).tsum_eq, bes, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  have h : (n ! : ℝ) ≠ 0 := by positivity
  rw [term]
  simp only [pow_zero, one_mul, zero_add, mul_zero]
  rw [pow_succ]
  field_simp

private theorem bes_one {κ : ℝ} (hκ : κ ≠ 0) : bes 1 κ = Real.cosh κ / κ - Real.sinh κ / κ ^ 2 := by
  have h1 := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh κ)
  have h2 := (hasSum_nat_add_iff' 1).2 (Real.hasSum_sinh κ)
  have h3 := (h1.div_const κ).sub (h2.div_const (κ ^ 2))
  have h4 : bes 1 κ = (Real.cosh κ - ∑ i ∈ Finset.range 1, κ ^ (2 * i) / (2 * i)!) / κ -
      (Real.sinh κ - ∑ i ∈ Finset.range 1, κ ^ (2 * i + 1) / (2 * i + 1)!) / κ ^ 2 := by
    rw [← h3.tsum_eq, bes]
    refine tsum_congr fun n => ?_
    have e1 : ((2 * (n + 1) + 1)! : ℝ) = (2 * n + 3) * (2 * (n + 1))! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have e2 : ((2 * 1 + 2 * n + 1)! : ℝ) = (2 * n + 3) * (2 * (n + 1))! := by
      rw [← e1]
      congr 2
      ring
    have e3 : ((1 + n)! : ℝ) = (n + 1) * n ! := by
      rw [add_comm, Nat.factorial_succ]
      push_cast
      ring
    have f1 : (n ! : ℝ) ≠ 0 := by positivity
    have f2 : ((2 * (n + 1))! : ℝ) ≠ 0 := by positivity
    have f3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    rw [term, e1, e2, e3, show 2 * (n + 1) + 1 = 1 + 2 * n + 2 by ring, show 2 * (n + 1) = 1 + 2 * n + 1 by ring, pow_add κ (1 + 2 * n) 2,
      pow_add κ (1 + 2 * n) 1]
    field_simp
    ring
  rw [h4]
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]
  field_simp
  ring

/-- The eigenvalues decrease, and not faster than quadratically in the degree. -/
private theorem bes_bounds {κ : ℝ} (hκ : 0 < κ) (l : ℕ) : bes l κ ≤ bes 0 κ ∧ bes 0 κ - bes l κ ≤ l ^ 2 / κ * bes 0 κ := by
  have h0 := bes_nonneg 0 hκ.le
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one =>
      have hsinh : Real.sinh κ = (Real.exp κ - Real.exp (-κ)) / 2 := Real.sinh_eq κ
      have hcosh : Real.cosh κ = (Real.exp κ + Real.exp (-κ)) / 2 := Real.cosh_eq κ
      have hprod : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hneg := Real.exp_pos (-κ)
      rw [bes_zero hκ.ne', bes_one hκ.ne']
      constructor
      · have h1 : 2 * κ * Real.exp (-κ) ≤ Real.exp κ - Real.exp (-κ) := by
          have h2 : 2 * κ + 1 ≤ Real.exp κ * Real.exp κ := by
            rw [← Real.exp_add, ← two_mul]
            exact Real.add_one_le_exp _
          have h3 := mul_le_mul_of_nonneg_right h2 hneg.le
          rw [mul_assoc, hprod, mul_one] at h3
          linarith
        rw [div_sub_div _ _ hκ.ne' (pow_ne_zero 2 hκ.ne'), div_le_div_iff₀ (by positivity) hκ, hsinh, hcosh]
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ ^ 2 / 2)]
      · have h1 : Real.sinh κ / κ - (Real.cosh κ / κ - Real.sinh κ / κ ^ 2) = (Real.sinh κ - Real.cosh κ) / κ + Real.sinh κ / κ ^ 2 := by ring
        have h2 : (Real.sinh κ - Real.cosh κ) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [hsinh, hcosh]; linarith) hκ.le
        have h3 : ((1 : ℕ) : ℝ) ^ 2 / κ * (Real.sinh κ / κ) = Real.sinh κ / κ ^ 2 := by
          push_cast
          field_simp
        rw [h1, h3]
        linarith
  | more l ih1 ih2 =>
      have h1 := bes_recursion l hκ
      have h2 := bes_nonneg (l + 1) hκ.le
      have h3 : 0 ≤ (2 * (l : ℝ) + 3) / κ := by positivity
      constructor
      · have h4 := mul_nonneg h3 h2
        linarith [ih1.1]
      · have h4 := mul_le_mul_of_nonneg_left ih2.1 h3
        have h5 : (l : ℝ) ^ 2 / κ * bes 0 κ + (2 * l + 3) / κ * bes 0 κ ≤ ((l + 2 : ℕ) : ℝ) ^ 2 / κ * bes 0 κ := by
          rw [← add_mul, ← add_div]
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hκ.le) h0
          push_cast
          nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
        linarith [ih1.2]

private theorem exp_mul_bes_zero {κ : ℝ} (hκ : 0 < κ) : Real.exp (-κ) * bes 0 κ = (1 - Real.exp (-(2 * κ))) / (2 * κ) := by
  have hprod : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-(2 * κ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [bes_zero hκ.ne', Real.sinh_eq]
  calc Real.exp (-κ) * ((Real.exp κ - Real.exp (-κ)) / 2 / κ) =
        (Real.exp (-κ) * Real.exp κ - Real.exp (-κ) * Real.exp (-κ)) / (2 * κ) := by
          field_simp
    _ = _ := by rw [hprod, hsq]

/-! ### Eigenfunctions -/

/-- The unit sphere. -/
private abbrev Sph : Type := Metric.sphere (0 : E3) 1

/-- The Euclidean product of two points of the sphere. -/
private noncomputable def dotS (θ η : Sph) : ℝ := ∑ i, (θ : E3) i * (η : E3) i

private theorem dotS_comm (θ η : Sph) : dotS θ η = dotS η θ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem sum_sq (θ : Sph) : ∑ i, (θ : E3) i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (θ : E3)
  rw [mem_sphere_zero_iff_norm.1 θ.2, one_pow] at h
  exact h.symm

private theorem dist_sq (θ η : Sph) : dist θ η ^ 2 = 2 * (1 - dotS θ η) := by
  rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ i, ((θ : E3) - (η : E3)) i ^ 2 = (θ : E3) i ^ 2 + (η : E3) i ^ 2 - 2 * ((θ : E3) i * (η : E3) i) := fun i => by
    rw [PiLp.sub_apply]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_sq, sum_sq, ← Finset.mul_sum, dotS]
  ring

private theorem dotS_le_one (θ η : Sph) : dotS θ η ≤ 1 := by
  have h1 := dist_sq θ η
  have h2 := sq_nonneg (dist θ η)
  linarith

private theorem continuous_coordS (i : Fin 3) : Continuous fun θ : Sph => (θ : E3) i := (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

private theorem continuous_dotS : Continuous fun p : Sph × Sph => dotS p.1 p.2 :=
  continuous_finsetSum _ fun i _ => ((continuous_coordS i).comp continuous_fst).mul ((continuous_coordS i).comp continuous_snd)

private noncomputable def ker (κ : ℝ) (θ η : Sph) : ℝ := Real.exp (κ * dotS θ η)

private theorem continuous_ker (κ : ℝ) : Continuous fun p : Sph × Sph => ker κ p.1 p.2 :=
  Real.continuous_exp.comp (continuous_const.mul continuous_dotS)

private theorem continuous_ker_left (κ : ℝ) (η : Sph) : Continuous fun θ => ker κ θ η :=
  (continuous_ker κ).comp (continuous_id.prodMk continuous_const)

private theorem ker_comm (κ : ℝ) (θ η : Sph) : ker κ θ η = ker κ η θ := by rw [ker, ker, dotS_comm]

private theorem integrable_cont {X F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup F] (μ : Measure X) [IsFiniteMeasure μ] {f : X → F} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨K, hK⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have h1 : AEStronglyMeasurable f μ := by
    refine (hf.stronglyMeasurable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).aestronglyMeasurable
  exact Integrable.of_bound h1 K (Eventually.of_forall fun x => hK _ (Set.mem_range_self x))

private theorem int_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private theorem wave_eq (κ : ℝ) (θ η : Sph) : planeWave (fun i => (κ : ℂ) * ((η : E3) i : ℂ)) (θ : E3) = ((ker κ θ η : ℝ) : ℂ) := by
  rw [planeWave, cdot, ker, dotS, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Powers of null forms are eigenfunctions. -/
private theorem integral_ker_mul_pow (κ : ℝ) (η : Sph) (z : Fin 3 → ℂ) (hz : ∑ i, z i ^ 2 = 0) (l : ℕ) :
    ∫ θ, ((ker κ θ η : ℝ) : ℂ) * cdot z (θ : E3) ^ l ∂sphereMeasure = ((bes l κ : ℝ) : ℂ) * cdot z (η : E3) ^ l := by
  have h1 := integral_sphere_planeWave_mul_cdot_pow (fun i => (κ : ℂ) * ((η : E3) i : ℂ)) z hz l
  have h2 : ∑ i, ((κ : ℂ) * ((η : E3) i : ℂ)) ^ 2 = ((κ ^ 2 : ℝ) : ℂ) := by
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) (sum_sq η)
    push_cast at h3 ⊢
    calc _ = (κ : ℂ) ^ 2 * ∑ i, ((η : E3) i : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h3, mul_one]
  have h4 : ∑ i, (κ : ℂ) * ((η : E3) i : ℂ) * z i = κ * cdot z (η : E3) := by
    rw [cdot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h4] at h1
  simp only [wave_eq] at h1
  rw [h1, bes, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [term_eq]
  push_cast
  ring

private theorem integral_ker (κ : ℝ) (η : Sph) : ∫ θ, ker κ θ η ∂sphereMeasure = bes 0 κ := by
  have h := integral_ker_mul_pow κ η 0 (by simp) 0
  simp only [pow_zero, mul_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private theorem null_waveVec (α : ℝ) : ∑ i, waveVec 1 1 α i ^ 2 = 0 := by
  have h : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  simp only [waveVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -h + ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) * Complex.I_sq

private theorem continuous_waveVec_cdot : Continuous fun p : Sph × ℝ => cdot (waveVec 1 1 p.2) (p.1 : E3) := by
  unfold cdot
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ (Complex.continuous_ofReal.comp ((continuous_coordS i).comp continuous_fst))
  have h : Continuous fun α : ℝ => waveVec 1 1 α i := by
    fin_cases i
    · change Continuous fun α : ℝ => Complex.I * 1 * (Real.cos α : ℂ)
      fun_prop
    · change Continuous fun α : ℝ => Complex.I * 1 * (Real.sin α : ℂ)
      fun_prop
    · change Continuous fun _ : ℝ => (1 : ℂ)
      fun_prop
  exact h.comp continuous_snd

/-- The harmonics are eigenfunctions. -/
private theorem integral_ker_mul_harm (κ : ℝ) (η : Sph) (m : ℤ) (i : ℕ) :
    ∫ θ, ((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3) ∂sphereMeasure = ((bes (deg m i) κ : ℝ) : ℂ) * harm m i (η : E3) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let g : Sph → ℝ → ℂ := fun θ α => cdot (waveVec 1 1 α) (θ : E3) ^ (deg m i) / ((deg m i)! : ℂ) * Complex.exp (-(Complex.I * m * α))
  have hg : Continuous fun p : Sph × ℝ => g p.1 p.2 :=
    ((continuous_waveVec_cdot.pow _).div_const _).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
  have hG : Continuous fun p : Sph × ℝ => ((ker κ p.1 η : ℝ) : ℂ) * g p.1 p.2 :=
    (Complex.continuous_ofReal.comp ((continuous_ker_left κ η).comp continuous_fst)).mul hg
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ x : Sph, harm m i (x : E3) = c * ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), g x α := by
    refine ⟨(√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ))), fun x => ?_⟩
    rw [harm, intervalIntegral.integral_of_le hpi]
    exact (mul_assoc _ _ _).symm
  have hint : Integrable (Function.uncurry fun (θ : Sph) (α : ℝ) => ((ker κ θ η : ℝ) : ℂ) * g θ α)
      (sphereMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    obtain ⟨K, hK⟩ := ((isCompact_univ (X := Sph)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
      hG.continuousOn
    refine Integrable.of_bound hG.aestronglyMeasurable K ?_
    have h1 : ∀ᵐ p ∂sphereMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), p.2 ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with p hp
    exact hK p ⟨Set.mem_univ _, Set.Ioc_subset_Icc_self hp⟩
  have h1 : ∀ α, ∫ θ, ((ker κ θ η : ℝ) : ℂ) * g θ α ∂sphereMeasure = ((bes (deg m i) κ : ℝ) : ℂ) * g η α := fun α => by
    have h2 := integral_ker_mul_pow κ η (waveVec 1 1 α) (null_waveVec α) (deg m i)
    have h3 : ∀ θ : Sph, ((ker κ θ η : ℝ) : ℂ) * g θ α = ((ker κ θ η : ℝ) : ℂ) * cdot (waveVec 1 1 α) (θ : E3) ^ (deg m i) *
        (((deg m i)! : ℂ)⁻¹ * Complex.exp (-(Complex.I * m * α))) := fun θ => by
      simp only [g, div_eq_mul_inv]
      ring
    simp only [h3]
    rw [integral_mul_const, h2]
    simp only [g, div_eq_mul_inv]
    ring
  calc ∫ θ, ((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3) ∂sphereMeasure =
        c * ∫ θ, (∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), ((ker κ θ η : ℝ) : ℂ) * g θ α) ∂sphereMeasure := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          change _ * harm m i (θ : E3) = c * ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), ((ker κ θ η : ℝ) : ℂ) * g θ α
          rw [hc, integral_const_mul]
          ring
    _ = c * ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), ((bes (deg m i) κ : ℝ) : ℂ) * g η α := by
          rw [integral_integral_swap hint]
          simp only [h1]
    _ = _ := by
          rw [integral_const_mul, hc η]
          ring

/-- The real harmonics are eigenfunctions. -/
private theorem integral_ker_mul_sharm (κ : ℝ) (η : Sph) (j : ℕ) :
    ∫ θ, ker κ θ η * sharm j (θ : E3) ∂sphereMeasure = bes (Nat.sqrt j) κ * sharm j (η : E3) := by
  have hint : ∀ (c : ℂ) (m : ℤ) (i : ℕ), Integrable (fun θ : Sph => c * (((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3))) sphereMeasure :=
    fun c m i => integrable_cont _ (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_ker_left κ η)).mul
      ((harm_continuous m i).comp continuous_subtype_val)))
  have hre : ∀ (c : ℂ) (m : ℤ) (i : ℕ), ∫ θ, ker κ θ η * (c * harm m i (θ : E3)).re ∂sphereMeasure =
      bes (deg m i) κ * (c * harm m i (η : E3)).re := fun c m i => by
    have h1 := Complex.reCLM.integral_comp_comm (hint c m i)
    rw [integral_const_mul, integral_ker_mul_harm] at h1
    calc _ = ∫ θ, Complex.reCLM (c * (((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3))) ∂sphereMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          change _ = (c * (((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3))).re
          rw [mul_left_comm, Complex.re_ofReal_mul]
      _ = _ := by
          rw [h1]
          change (c * (((bes (deg m i) κ : ℝ) : ℂ) * harm m i (η : E3))).re = _
          rw [mul_left_comm, Complex.re_ofReal_mul]
  have him : ∀ (c : ℂ) (m : ℤ) (i : ℕ), ∫ θ, ker κ θ η * (c * harm m i (θ : E3)).im ∂sphereMeasure =
      bes (deg m i) κ * (c * harm m i (η : E3)).im := fun c m i => by
    have h1 := Complex.imCLM.integral_comp_comm (hint c m i)
    rw [integral_const_mul, integral_ker_mul_harm] at h1
    calc _ = ∫ θ, Complex.imCLM (c * (((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3))) ∂sphereMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          change _ = (c * (((ker κ θ η : ℝ) : ℂ) * harm m i (θ : E3))).im
          rw [mul_left_comm, Complex.im_ofReal_mul]
      _ = _ := by
          rw [h1]
          change (c * (((bes (deg m i) κ : ℝ) : ℂ) * harm m i (η : E3))).im = _
          rw [mul_left_comm, Complex.im_ofReal_mul]
  have hdeg := hNum_add_natAbs_hOrd j
  have hdeg0 : hOrd j = 0 → deg 0 (hNum j) = Nat.sqrt j := fun h => by
    rw [h] at hdeg
    exact hdeg
  have hdeg1 : deg ((hOrd j).natAbs : ℤ) (hNum j) = Nat.sqrt j := by
    rw [deg, Int.natAbs_natCast]
    exact hdeg
  unfold sharm
  split_ifs with h0 h1
  · have h := hre 1 0 (hNum j)
    simp only [one_mul] at h
    rw [h, hdeg0 h0]
  · have h := hre ((-Complex.I) ^ (hOrd j).natAbs) ((hOrd j).natAbs : ℤ) (hNum j)
    rw [hdeg1] at h
    simp only [mul_left_comm _ (√2)]
    rw [integral_const_mul, h]
  · have h := him ((-Complex.I) ^ (hOrd j).natAbs) ((hOrd j).natAbs : ℤ) (hNum j)
    rw [hdeg1] at h
    simp only [mul_left_comm _ (√2)]
    rw [integral_const_mul, h]

/-! ### The energy of the differences -/

private theorem continuous_sharmS (j : ℕ) : Continuous fun θ : Sph => sharm j (θ : E3) := (continuous_sharm j).comp continuous_subtype_val

/-- A combination of the harmonics with the numbers below `n`. -/
private noncomputable def comb (n : ℕ) (q : ℕ → ℝ) (θ : Sph) : ℝ := ∑ j ∈ Finset.range n, q j * sharm j (θ : E3)

private theorem continuous_comb (n : ℕ) (q : ℕ → ℝ) : Continuous (comb n q) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_sharmS j)

private theorem integral_comb_mul (n : ℕ) (q q' : ℕ → ℝ) :
    ∫ θ, comb n q θ * comb n q' θ ∂sphereMeasure = ∑ j ∈ Finset.range n, q j * q' j := by
  have h1 : ∀ θ : Sph, comb n q θ * comb n q' θ =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, q i * q' j * (sharm i (θ : E3) * sharm j (θ : E3)) := fun θ => by
    rw [comb, comb, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i j, Integrable (fun θ : Sph => q i * q' j * (sharm i (θ : E3) * sharm j (θ : E3))) sphereMeasure := fun i j =>
    integrable_cont _ (continuous_const.mul ((continuous_sharmS i).mul (continuous_sharmS j)))
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j, Finset.sum_eq_single i]
  · rw [integral_const_mul, sharm_orthonormal, if_pos rfl, mul_one]
  · intro j _ hij
    rw [integral_const_mul, sharm_orthonormal, if_neg hij.symm, mul_zero]
  · exact fun h => absurd hi h

private theorem integral_ker_mul_comb (κ : ℝ) (n : ℕ) (q : ℕ → ℝ) (η : Sph) :
    ∫ θ, ker κ θ η * comb n q θ ∂sphereMeasure = comb n (fun j => q j * bes (Nat.sqrt j) κ) η := by
  have h1 : ∀ θ : Sph, ker κ θ η * comb n q θ = ∑ j ∈ Finset.range n, q j * (ker κ θ η * sharm j (θ : E3)) := fun θ => by
    rw [comb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  have i1 : ∀ j, Integrable (fun θ : Sph => q j * (ker κ θ η * sharm j (θ : E3))) sphereMeasure := fun j =>
    integrable_cont _ (continuous_const.mul ((continuous_ker_left κ η).mul (continuous_sharmS j)))
  rw [integral_finsetSum _ fun j _ => i1 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_ker_mul_sharm]
  ring

private noncomputable def diffE (κ : ℝ) (p : Sph → ℝ) (η θ : Sph) : ℝ := ker κ θ η * (p θ - p η) ^ 2

private theorem continuous_diffE (κ : ℝ) {p : Sph → ℝ} (hp : Continuous p) : Continuous (Function.uncurry (diffE κ p)) :=
  ((continuous_ker κ).comp (continuous_snd.prodMk continuous_fst)).mul (((hp.comp continuous_snd).sub (hp.comp continuous_fst)).pow 2)

private theorem diffE_nonneg (κ : ℝ) (p : Sph → ℝ) (η θ : Sph) : 0 ≤ diffE κ p η θ := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem energy_le (κ : ℝ) (hκ : 0 < κ) (J : ℕ) (q : ℕ → ℝ) :
    ∫ η, ∫ θ, diffE κ (comb (J ^ 2) q) η θ ∂sphereMeasure ∂sphereMeasure ≤ 2 * (J ^ 2 / κ * bes 0 κ) * ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = comb (J ^ 2) q := ⟨_, rfl⟩
  have hp : Continuous p := by rw [hpdef]; exact continuous_comb _ _
  have hpp : ∫ θ, p θ ^ 2 ∂sphereMeasure = ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 := by
    simp only [pow_two, hpdef]
    exact integral_comb_mul _ _ _
  rw [← hpdef]
  let r : Sph → ℝ := comb (J ^ 2) (fun j => q j * bes (Nat.sqrt j) κ)
  have hinner : ∀ η, ∫ θ, diffE κ p η θ ∂sphereMeasure = ∫ θ, ker κ θ η * p θ ^ 2 ∂sphereMeasure + (p η ^ 2 * bes 0 κ - 2 * (p η * r η)) := by
    intro η
    have i1 : Integrable (fun θ => ker κ θ η * p θ ^ 2) sphereMeasure := integrable_cont _ ((continuous_ker_left κ η).mul (hp.pow 2))
    have i2 : Integrable (fun θ => p η ^ 2 * ker κ θ η) sphereMeasure := integrable_cont _ (continuous_const.mul (continuous_ker_left κ η))
    have i3 : Integrable (fun θ => 2 * p η * (ker κ θ η * p θ)) sphereMeasure :=
      integrable_cont _ (continuous_const.mul ((continuous_ker_left κ η).mul hp))
    have h1 : ∀ θ, diffE κ p η θ = ker κ θ η * p θ ^ 2 + (p η ^ 2 * ker κ θ η - 2 * p η * (ker κ θ η * p θ)) := fun θ => by
      rw [diffE]
      ring
    have h2 : ∫ θ, ker κ θ η * p θ ∂sphereMeasure = r η := by
      rw [hpdef]
      exact integral_ker_mul_comb κ _ q η
    simp only [h1]
    rw [integral_add i1 (int_sub i2 i3), integral_sub i2 i3, integral_const_mul, integral_const_mul, integral_ker, h2]
    ring
  have hF : Continuous (Function.uncurry fun η θ => ker κ θ η * p θ ^ 2) :=
    ((continuous_ker κ).comp (continuous_snd.prodMk continuous_fst)).mul ((hp.comp continuous_snd).pow 2)
  have hFi : Integrable (Function.uncurry fun η θ => ker κ θ η * p θ ^ 2) (sphereMeasure.prod sphereMeasure) := integrable_cont _ hF
  have hswap : ∫ η, ∫ θ, ker κ θ η * p θ ^ 2 ∂sphereMeasure ∂sphereMeasure = bes 0 κ * ∫ θ, p θ ^ 2 ∂sphereMeasure := by
    rw [integral_integral_swap hFi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change ∫ η, ker κ θ η * p θ ^ 2 ∂sphereMeasure = _
    rw [integral_mul_const]
    simp only [ker_comm κ θ]
    rw [integral_ker]
  have hr : Continuous r := continuous_comb _ _
  have i4 : Integrable (fun η => p η ^ 2 * bes 0 κ) sphereMeasure := integrable_cont _ ((hp.pow 2).mul continuous_const)
  have i5 : Integrable (fun η => 2 * (p η * r η)) sphereMeasure := integrable_cont _ (continuous_const.mul (hp.mul hr))
  have hpr : ∫ η, p η * r η ∂sphereMeasure = ∑ j ∈ Finset.range (J ^ 2), q j * (q j * bes (Nat.sqrt j) κ) := by
    rw [hpdef]
    exact integral_comb_mul _ _ _
  simp only [hinner]
  have i6 : Integrable (fun η => ∫ θ, ker κ θ η * p θ ^ 2 ∂sphereMeasure) sphereMeasure := hFi.integral_prod_left
  rw [integral_add i6 (int_sub i4 i5), integral_sub i4 i5, hswap, integral_mul_const, integral_const_mul, hpr, hpp]
  have h3 : ∀ j ∈ Finset.range (J ^ 2), q j ^ 2 * (bes 0 κ - bes (Nat.sqrt j) κ) ≤ q j ^ 2 * (J ^ 2 / κ * bes 0 κ) := by
    intro j hj
    refine mul_le_mul_of_nonneg_left ((bes_bounds hκ (Nat.sqrt j)).2.trans ?_) (sq_nonneg _)
    have h4 : Nat.sqrt j < J := Nat.sqrt_lt'.2 (Finset.mem_range.1 hj)
    have h5 : (Nat.sqrt j : ℝ) ≤ J := by exact_mod_cast h4.le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2) hκ.le) (bes_nonneg 0 hκ.le)
  have h6 := Finset.sum_le_sum h3
  rw [← Finset.sum_mul] at h6
  have h7 : ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 * (bes 0 κ - bes (Nat.sqrt j) κ) =
      bes 0 κ * ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 - ∑ j ∈ Finset.range (J ^ 2), q j * (q j * bes (Nat.sqrt j) κ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h7] at h6
  linarith

/-! ### Caps -/

private theorem measurableSet_cap (x : Sph) (t : ℝ) : MeasurableSet {θ : Sph | 1 - dotS θ x ≤ t} :=
  (isClosed_le (continuous_const.sub (continuous_dotS.comp (continuous_id.prodMk continuous_const))) continuous_const).measurableSet

/-- The cap of height `t` has at least the mass `t / 32`. -/
private theorem cap_mass (x : Sph) (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 1) : t / 32 ≤ sphereMeasure.real {θ : Sph | 1 - dotS θ x ≤ t} := by
  have hker : ∀ κ : ℝ, 0 < κ → ∫ θ, Real.exp (-(κ * (1 - dotS θ x))) ∂sphereMeasure = (1 - Real.exp (-(2 * κ))) / (2 * κ) := fun κ hκ => by
    rw [← exp_mul_bes_zero hκ, ← integral_ker κ x, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change _ = Real.exp (-κ) * Real.exp (κ * dotS θ x)
    rw [← Real.exp_add]
    congr 1
    ring
  have hcont : ∀ κ : ℝ, Integrable (fun θ : Sph => Real.exp (-(κ * (1 - dotS θ x)))) sphereMeasure := fun κ =>
    integrable_cont _ (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_dotS.comp (continuous_id.prodMk continuous_const)))).neg)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 / t := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκt : κ * t = 4 := by rw [hκ]; field_simp
  have hpoint : ∀ θ : Sph, Real.exp (-(κ * (1 - dotS θ x))) - 1 / 4 * Real.exp (-(κ / 2 * (1 - dotS θ x))) ≤
      {θ : Sph | 1 - dotS θ x ≤ t}.indicator (fun _ => (1 : ℝ)) θ := by
    intro θ
    have hu : 0 ≤ 1 - dotS θ x := by linarith [dotS_le_one θ x]
    obtain ⟨u, hu'⟩ : ∃ u, u = 1 - dotS θ x := ⟨_, rfl⟩
    by_cases h : 1 - dotS θ x ≤ t
    · have hmem : θ ∈ {θ : Sph | 1 - dotS θ x ≤ t} := h
      rw [Set.indicator_of_mem hmem]
      have h1 : Real.exp (-(κ * (1 - dotS θ x))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0.le hu))
      have h2 := Real.exp_pos (-(κ / 2 * (1 - dotS θ x)))
      linarith
    · have hmem : θ ∉ {θ : Sph | 1 - dotS θ x ≤ t} := h
      rw [Set.indicator_of_notMem hmem, ← hu']
      rw [← hu'] at h hu
      have hut : t < u := not_le.1 h
      have h4 : 4 ≤ κ * u := by nlinarith
      have h5 : Real.exp (-(κ * u)) = Real.exp (-(κ / 2 * u)) * Real.exp (-(κ / 2 * u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h6 : Real.exp (-(κ / 2 * u)) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h7 : Real.exp 2 ≤ Real.exp (κ / 2 * u) := Real.exp_le_exp.2 (by linarith)
        have h8 : (1 / 4 : ℝ)⁻¹ ≤ Real.exp 2 := by
          have h9 := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
          norm_num at h9 ⊢
          linarith
        exact h8.trans h7
      rw [h5]
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(κ / 2 * u))).le
      linarith
  have hκ2 : 0 < κ / 2 := by positivity
  have hsum : (1 - Real.exp (-(2 * κ))) / (2 * κ) - 1 / 4 * ((1 - Real.exp (-(2 * (κ / 2)))) / (2 * (κ / 2))) ≤
      sphereMeasure.real {θ : Sph | 1 - dotS θ x ≤ t} := by
    rw [← hker κ hκ0, ← hker (κ / 2) hκ2, ← integral_const_mul, ← integral_sub (hcont κ) ((hcont (κ / 2)).const_mul _)]
    refine (integral_mono ((hcont κ).sub ((hcont (κ / 2)).const_mul _)) ?_ hpoint).trans (le_of_eq ?_)
    · exact (integrable_const _).indicator (measurableSet_cap x t)
    · rw [integral_indicator_const _ (measurableSet_cap x t), smul_eq_mul, mul_one]
  refine le_trans ?_ hsum
  have h1 : Real.exp (-(2 * κ)) ≤ 1 / 5 := by
    have h2 : 4 ≤ κ := by
      rw [hκ, le_div_iff₀ ht]
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h3 := Real.add_one_le_exp (2 * κ)
    norm_num
    linarith
  have h2 := Real.exp_pos (-(2 * (κ / 2)))
  have h3 : 1 / κ = t / 4 := by rw [hκ, one_div_div]
  have h4 : (1 - Real.exp (-(2 * κ))) / (2 * κ) - 1 / 4 * ((1 - Real.exp (-(2 * (κ / 2)))) / (2 * (κ / 2))) =
      1 / κ * ((1 - Real.exp (-(2 * κ))) / 2 - (1 - Real.exp (-(2 * (κ / 2)))) / 4) := by
    field_simp
  rw [h4, h3]
  nlinarith

/-! ### Voronoi cells -/

private theorem ball_mass (x : Sph) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ρ ^ 2 / 288 ≤ sphereMeasure.real (Metric.ball x (ρ / 2)) := by
  have h1 := cap_mass x (ρ ^ 2 / 9) (by positivity) (by nlinarith)
  refine (le_of_eq (by ring)).trans (h1.trans (measureReal_mono fun θ hθ => ?_))
  have h2 := dist_sq θ x
  have h3 : 1 - dotS θ x ≤ ρ ^ 2 / 9 := hθ
  rw [Metric.mem_ball]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  nlinarith [sq_pos_of_pos hρ]

/-- Points at mutual distance at least `ρ`. -/
private def Separated (ρ : ℝ) {N : ℕ} (x : Fin N → Sph) : Prop := ∀ i j, i ≠ j → ρ ≤ dist (x i) (x j)

private theorem card_separated (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (x : Fin N → Sph) (hx : Separated ρ x) : (N : ℝ) * (ρ ^ 2 / 288) ≤ 1 := by
  have hdis : Pairwise fun i j => Disjoint (Metric.ball (x i) (ρ / 2)) (Metric.ball (x j) (ρ / 2)) := fun i j hij => by
    refine Metric.ball_disjoint_ball ?_
    linarith [hx i j hij]
  have h1 : ∑ i, sphereMeasure.real (Metric.ball (x i) (ρ / 2)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdis fun i => measurableSet_ball]
    exact measureReal_le_one
  refine le_trans ?_ h1
  calc (N : ℝ) * (ρ ^ 2 / 288) = ∑ _i : Fin N, ρ ^ 2 / 288 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => ball_mass (x i) ρ hρ hρ1

private theorem exists_net (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (N : ℕ) (x : Fin N → Sph), Separated ρ x ∧ ∀ θ, ∃ i, dist θ (x i) < ρ := by
  classical
  let P : ℕ → Prop := fun N => ∃ x : Fin N → Sph, Separated ρ x
  obtain ⟨B, hB⟩ := exists_nat_ge (288 / ρ ^ 2)
  have hbound : ∀ N, P N → N ≤ B := fun N ⟨x, hx⟩ => by
    have h1 := card_separated ρ hρ hρ1 x hx
    have h2 : (N : ℝ) ≤ 288 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact_mod_cast h2.trans hB
  have h0 : P 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hN : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) h0
  obtain ⟨x, hx⟩ := hN
  refine ⟨_, x, hx, fun θ => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : P (Nat.findGreatest P B + 1) := by
    refine ⟨Fin.cons θ x, fun i j hij => ?_⟩
    induction i using Fin.cases with
    | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hcon j
    | succ i =>
        induction j using Fin.cases with
        | zero =>
            rw [dist_comm]
            exact hcon i
        | succ j => exact hx i j fun h => hij (congrArg Fin.succ h)
  exact absurd (Nat.le_findGreatest (hbound _ h1) h1) (by omega)

/-- A partition of the sphere into cells of diameter about `ρ`. -/
private theorem exists_cells (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ (N : ℕ) (ω : Fin N → Set Sph), (N : ℝ) * (ρ ^ 2 / 288) ≤ 1 ∧
    (∀ i, MeasurableSet (ω i)) ∧ (∀ i j, i ≠ j → Disjoint (ω i) (ω j)) ∧ (∀ θ, ∃ i, θ ∈ ω i) ∧
    (∀ i, ρ ^ 2 / 288 ≤ sphereMeasure.real (ω i)) ∧ ∀ i, ∀ θ ∈ ω i, ∀ η ∈ ω i, dist θ η ≤ 2 * ρ := by
  obtain ⟨N, x, hx, hcov⟩ := exists_net ρ hρ hρ1
  let ω : Fin N → Set Sph := fun i => {θ | ∀ j, dist θ (x i) < dist θ (x j) ∨ (dist θ (x i) = dist θ (x j) ∧ i ≤ j)}
  have hle : ∀ i, ∀ θ ∈ ω i, ∀ j, dist θ (x i) ≤ dist θ (x j) := fun i θ hθ j => by
    rcases hθ j with h | h
    · exact h.le
    · exact h.1.le
  have hin : ∀ i, ∀ θ ∈ ω i, dist θ (x i) ≤ ρ := fun i θ hθ => by
    obtain ⟨j, hj⟩ := hcov θ
    exact (hle i θ hθ j).trans hj.le
  refine ⟨N, ω, card_separated ρ hρ hρ1 x hx, fun i => ?_, fun i j hij => ?_, fun θ => ?_, fun i => ?_, fun i θ hθ η hη => ?_⟩
  · have h1 : ω i = ⋂ j, ({θ | dist θ (x i) < dist θ (x j)} ∪ ({θ | dist θ (x i) = dist θ (x j)} ∩ {_θ | i ≤ j})) := by
      ext θ
      simp only [ω, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
    rw [h1]
    have hd : ∀ i, Continuous fun θ : Sph => dist θ (x i) := fun i => continuous_id.dist continuous_const
    exact MeasurableSet.iInter fun j => (isOpen_lt (hd i) (hd j)).measurableSet.union
      ((isClosed_eq (hd i) (hd j)).measurableSet.inter (MeasurableSet.const _))
  · rw [Set.disjoint_left]
    intro θ hi hj
    have h1 := hi j
    have h2 := hj i
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact lt_asymm h1 h2
    · exact h1.ne' h2.1
    · exact h2.ne' h1.1
    · exact hij (le_antisymm h1.2 h2.2)
  · obtain ⟨j₀, _⟩ := hcov θ
    haveI : Nonempty (Fin N) := ⟨j₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => toLex (dist θ (x i), i)
    refine ⟨i, fun j => ?_⟩
    have h1 := hi j
    rw [Prod.Lex.toLex_le_toLex] at h1
    exact h1
  · refine (ball_mass (x i) ρ hρ hρ1).trans (measureReal_mono fun θ hθ => ?_)
    intro j
    by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨rfl, le_rfl⟩
    · left
      have h1 : dist θ (x i) < ρ / 2 := hθ
      have h2 := hx i j hij
      have h3 := dist_triangle_left (x i) (x j) θ
      linarith
  · have h1 := dist_triangle_right θ η (x i)
    linarith [hin i θ hθ, hin i η hη]

/-! ### Sampling -/

private theorem pair_identity (μ : Measure Sph) [IsFiniteMeasure μ] {p : Sph → ℝ} (hp : Continuous p) :
    ∫ η, ∫ θ, (p θ - p η) ^ 2 ∂μ ∂μ = 2 * (μ.real Set.univ * ∫ θ, p θ ^ 2 ∂μ) - 2 * (∫ θ, p θ ∂μ) ^ 2 := by
  have i1 : Integrable (fun θ => p θ ^ 2) μ := integrable_cont _ (hp.pow 2)
  have i2 : Integrable p μ := integrable_cont _ hp
  have h1 : ∀ η, ∫ θ, (p θ - p η) ^ 2 ∂μ = ∫ θ, p θ ^ 2 ∂μ + (μ.real Set.univ * p η ^ 2 - 2 * (∫ θ, p θ ∂μ) * p η) := fun η => by
    have h2 : ∀ θ, (p θ - p η) ^ 2 = p θ ^ 2 + (p η ^ 2 - 2 * p η * p θ) := fun θ => by ring
    simp only [h2]
    rw [integral_add i1 (int_sub (integrable_const _) (i2.const_mul _)), integral_sub (integrable_const _) (i2.const_mul _), integral_const,
      integral_const_mul, smul_eq_mul]
    ring
  simp only [h1]
  rw [integral_add (integrable_const _) (int_sub (i1.const_mul _) (i2.const_mul _)), integral_sub (i1.const_mul _) (i2.const_mul _), integral_const,
    integral_const_mul, integral_const_mul, smul_eq_mul]
  ring

private theorem sum_setIntegral {N : ℕ} (ω : Fin N → Set Sph) (hm : ∀ i, MeasurableSet (ω i)) (hd : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (hc : ∀ θ, ∃ i, θ ∈ ω i) {g : Sph → ℝ} (hg : Integrable g sphereMeasure) :
    ∑ i, ∫ θ in ω i, g θ ∂sphereMeasure = ∫ θ, g θ ∂sphereMeasure := by
  simp only [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ fun i _ => hg.indicator (hm i)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  obtain ⟨i, hi⟩ := hc θ
  change ∑ i, (ω i).indicator g θ = g θ
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hij
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.1 (hd j i hij) h hi) _
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem sampling (J : ℕ) (hJ : 1 ≤ J) (ρ : ℝ) (hρ : 0 < ρ) (hρJ : (J : ℝ) ^ 2 * ρ ^ 2 ≤ 1 / 2304) {N : ℕ} (ω : Fin N → Set Sph)
    (hm : ∀ i, MeasurableSet (ω i)) (hd : ∀ i j, i ≠ j → Disjoint (ω i) (ω j)) (hc : ∀ θ, ∃ i, θ ∈ ω i)
    (hmass : ∀ i, ρ ^ 2 / 288 ≤ sphereMeasure.real (ω i)) (hdiam : ∀ i, ∀ θ ∈ ω i, ∀ η ∈ ω i, dist θ η ≤ 2 * ρ) (q : ℕ → ℝ) :
    ρ ^ 2 / 576 * ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 ≤ ∑ i, (∫ θ in ω i, comb (J ^ 2) q θ ∂sphereMeasure) ^ 2 := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = comb (J ^ 2) q := ⟨_, rfl⟩
  have hp : Continuous p := by rw [hpdef]; exact continuous_comb _ _
  have hpp : ∫ θ, p θ ^ 2 ∂sphereMeasure = ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 := by
    simp only [pow_two, hpdef]
    exact integral_comb_mul _ _ _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / ρ ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκρ : κ * ρ ^ 2 = 1 := by rw [hκ]; field_simp
  have hE := energy_le κ hκ0 J q
  rw [← hpdef, ← hQ] at hE
  have hFc := continuous_diffE κ hp
  have hFi : Integrable (Function.uncurry (diffE κ p)) (sphereMeasure.prod sphereMeasure) := integrable_cont _ hFc
  have hG : Integrable (fun η => ∫ θ, diffE κ p η θ ∂sphereMeasure) sphereMeasure := hFi.integral_prod_left
  have hsec : ∀ η, Continuous fun θ => diffE κ p η θ := fun η => hFc.comp (continuous_const.prodMk continuous_id)
  -- pairs in one cell
  have hcell : ∀ i, ∫ η in ω i, ∫ θ in ω i, (p θ - p η) ^ 2 ∂sphereMeasure ∂sphereMeasure ≤
      Real.exp (2 - κ) * ∫ η in ω i, ∫ θ, diffE κ p η θ ∂sphereMeasure ∂sphereMeasure := by
    intro i
    rw [← integral_const_mul]
    have hc1 : Continuous (Function.uncurry fun η θ => (p θ - p η) ^ 2) := ((hp.comp continuous_snd).sub (hp.comp continuous_fst)).pow 2
    have i1 : Integrable (fun η => ∫ θ in ω i, (p θ - p η) ^ 2 ∂sphereMeasure) (sphereMeasure.restrict (ω i)) :=
      (integrable_cont ((sphereMeasure.restrict (ω i)).prod (sphereMeasure.restrict (ω i))) hc1).integral_prod_left
    refine setIntegral_mono_on i1 (hG.integrableOn.const_mul _) (hm i) fun η hη => ?_
    have i2 : Integrable (fun θ => Real.exp (2 - κ) * diffE κ p η θ) sphereMeasure := (integrable_cont _ (hsec η)).const_mul _
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := ω i) i2 (Eventually.of_forall fun θ => mul_nonneg (Real.exp_pos _).le (diffE_nonneg κ p η θ)))
    refine setIntegral_mono_on (integrable_cont (sphereMeasure.restrict (ω i)) ((hp.sub continuous_const).pow 2)) i2.integrableOn (hm i) fun θ hθ => ?_
    have h1 := hdiam i θ hθ η hη
    have h2 := dist_sq θ η
    have h3 : dist θ η ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    have h4 : 1 ≤ Real.exp (2 - κ) * ker κ θ η := by
      rw [ker, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    rw [diffE, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) h4
  have hid : ∀ i, 2 * (ρ ^ 2 / 288 * ∫ θ in ω i, p θ ^ 2 ∂sphereMeasure) - 2 * (∫ θ in ω i, p θ ∂sphereMeasure) ^ 2 ≤
      ∫ η in ω i, ∫ θ in ω i, (p θ - p η) ^ 2 ∂sphereMeasure ∂sphereMeasure := by
    intro i
    rw [pair_identity (sphereMeasure.restrict (ω i)) hp]
    have h1 : (sphereMeasure.restrict (ω i)).real Set.univ = sphereMeasure.real (ω i) := by
      rw [Measure.real, Measure.restrict_apply_univ, Measure.real]
    rw [h1]
    have h2 : 0 ≤ ∫ θ in ω i, p θ ^ 2 ∂sphereMeasure := integral_nonneg fun θ => sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right (hmass i) h2]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hid i).trans (hcell i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_setIntegral ω hm hd hc (g := fun θ => p θ ^ 2) (integrable_cont _ (hp.pow 2)), sum_setIntegral ω hm hd hc hG, hpp, ← hQ] at hsum
  have hb0 : Real.exp (-κ) * bes 0 κ ≤ ρ ^ 2 / 2 := by
    rw [exp_mul_bes_zero hκ0]
    have h1 : (1 - Real.exp (-(2 * κ))) / (2 * κ) ≤ 1 / (2 * κ) :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(2 * κ))]) (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hκ]
    field_simp
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hfinal : Real.exp (2 - κ) * (2 * (J ^ 2 / κ * bes 0 κ) * Q) ≤ ρ ^ 2 / 288 * Q := by
    have h1 : Real.exp (2 - κ) = Real.exp 2 * Real.exp (-κ) := by
      rw [← Real.exp_add]
      congr 1
    have h2 : (J : ℝ) ^ 2 / κ = J ^ 2 * ρ ^ 2 := by
      rw [hκ]
      field_simp
    calc Real.exp (2 - κ) * (2 * (J ^ 2 / κ * bes 0 κ) * Q) = Real.exp 2 * (2 * (J ^ 2 * ρ ^ 2)) * (Real.exp (-κ) * bes 0 κ) * Q := by
          rw [h1, h2]
          ring
      _ ≤ 8 * (2 * (1 / 2304)) * (ρ ^ 2 / 2) * Q := by
          have hbn := bes_nonneg 0 hκ0.le
          have hen := Real.exp_pos (-κ)
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul he2 (mul_le_mul_of_nonneg_left hρJ (by norm_num)) (by positivity) (by norm_num))
            hb0 (by positivity) (by norm_num)) hQ0
      _ = ρ ^ 2 / 288 * Q := by ring
  have h9 := mul_le_mul_of_nonneg_left hE (Real.exp_pos (2 - κ)).le
  rw [← hpdef, ← hQ]
  linarith

end CellSampling

open CellSampling in
/-- About `J²` disjoint cells of the sphere whose integrals control the harmonics of degree below `J`. -/
theorem exists_sampling_cells :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∃ (N : ℕ) (ω : Fin N → Set (Metric.sphere (0 : E3) 1)),
      N ≤ C * J ^ 2 ∧ (∀ i, MeasurableSet (ω i)) ∧ (∀ i j, i ≠ j → Disjoint (ω i) (ω j)) ∧
      ∀ q : ℕ → ℝ, c / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), q j ^ 2 ≤
        ∑ i, (∫ θ in ω i, ∑ j ∈ Finset.range (J ^ 2), q j * sharm j (θ : E3) ∂sphereMeasure) ^ 2 := by
  refine ⟨663552, 1 / 1327104, by norm_num, fun J hJ => ?_⟩
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  obtain ⟨N, ω, hN, hm, hd, hc, hmass, hdiam⟩ := exists_cells (1 / (48 * J)) (by positivity) (by
    rw [div_le_one (by positivity)]
    linarith)
  refine ⟨N, ω, ?_, hm, hd, fun q => ?_⟩
  · have h1 : (1 / (48 * (J : ℝ))) ^ 2 / 288 = 1 / (663552 * J ^ 2) := by
      field_simp
      norm_num
    rw [h1, mul_one_div, div_le_one (by positivity)] at hN
    exact_mod_cast hN
  · have h1 := sampling J hJ (1 / (48 * J)) (by positivity) (le_of_eq (by field_simp; norm_num)) ω hm hd hc hmass hdiam q
    refine (le_of_eq ?_).trans h1
    congr 1
    field_simp
    norm_num

end MaxwellCapacity
