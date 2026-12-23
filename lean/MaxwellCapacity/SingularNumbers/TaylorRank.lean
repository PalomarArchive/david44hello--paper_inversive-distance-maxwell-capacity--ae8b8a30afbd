/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumRules
public import MaxwellCapacity.Waves.WaveDefs

/-! Plane waves with wave vectors in a bounded set give operators whose singular numbers decay faster than any exponential. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat

namespace MaxwellCapacity

private theorem cone_vertical_sq {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ) (ω : Ω) :
    w ω 2 ^ 2 = κ - w ω 0 ^ 2 - w ω 1 ^ 2 := by
  have h := hκ ω
  simp only [Fin.sum_univ_three] at h
  linear_combination h

private theorem cone_monomial_step (u v z κ : ℂ)
    (hz : z ^ 2 = κ - u ^ 2 - v ^ 2) (p q s : ℕ) :
    u ^ p * v ^ q * z ^ (s + 2) =
      κ * (u ^ p * v ^ q * z ^ s) -
        u ^ (p + 2) * v ^ q * z ^ s -
        u ^ p * v ^ (q + 2) * z ^ s := by
  rw [pow_add z s 2, hz, pow_add u p 2, pow_add v q 2]
  ring

/-- The algebraic span of the reduced monomials, before passing to `Lp`. -/
private noncomputable def reducedWaveSpan {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) : Submodule ℂ (Ω → ℂ) :=
  Submodule.span ℂ
    {g | ∃ p q ε : ℕ, p + q ≤ J ∧ ε ≤ 1 ∧
      g = fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ ε}

/-- The cone relation eliminates all but the first power of the third coordinate. -/
private theorem waveMonomial_mem_reducedWaveSpan {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (J p q s : ℕ) (hdeg : p + q + s ≤ J) :
    (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) ∈
      reducedWaveSpan w J := by
  induction s using Nat.strong_induction_on generalizing p q with
  | h s ih =>
      cases s with
      | zero =>
          apply Submodule.subset_span
          exact ⟨p, q, 0, by omega, by omega, rfl⟩
      | succ s =>
          cases s with
          | zero =>
              apply Submodule.subset_span
              exact ⟨p, q, 1, by omega, by omega, rfl⟩
          | succ s =>
              have h0 :
                  (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) ∈
                    reducedWaveSpan w J :=
                ih s (by omega) p q (by omega)
              have h1 :
                  (fun ω => w ω 0 ^ (p + 2) * w ω 1 ^ q * w ω 2 ^ s) ∈
                    reducedWaveSpan w J :=
                ih s (by omega) (p + 2) q (by omega)
              have h2 :
                  (fun ω => w ω 0 ^ p * w ω 1 ^ (q + 2) * w ω 2 ^ s) ∈
                    reducedWaveSpan w J :=
                ih s (by omega) p (q + 2) (by omega)
              have heq :
                  (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ (s + 2)) =
                    κ • (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) -
                      (fun ω => w ω 0 ^ (p + 2) * w ω 1 ^ q * w ω 2 ^ s) -
                      (fun ω => w ω 0 ^ p * w ω 1 ^ (q + 2) * w ω 2 ^ s) := by
                funext ω
                simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
                  cone_monomial_step (w ω 0) (w ω 1) (w ω 2) κ
                    (cone_vertical_sq w κ hκ ω) p q s
              change
                (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ (s + 2)) ∈
                  reducedWaveSpan w J
              rw [heq]
              exact (reducedWaveSpan w J).sub_mem
                ((reducedWaveSpan w J).sub_mem
                  ((reducedWaveSpan w J).smul_mem κ h0) h1) h2

/-- Multiplication by a power of the linear form preserves the total-degree bound. -/
private theorem waveMonomial_mul_cdot_pow_mem_reducedWaveSpan {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (x : E3) (J p q s n : ℕ) (hdeg : p + q + s + n ≤ J) :
    (fun ω =>
      (w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) * cdot (w ω) x ^ n) ∈
      reducedWaveSpan w J := by
  induction n generalizing p q s with
  | zero =>
      simpa only [pow_zero, mul_one] using
        waveMonomial_mem_reducedWaveSpan w κ hκ J p q s (by omega)
  | succ n ih =>
      have h0 :
          (fun ω =>
            (w ω 0 ^ (p + 1) * w ω 1 ^ q * w ω 2 ^ s) *
              cdot (w ω) x ^ n) ∈ reducedWaveSpan w J :=
        ih (p + 1) q s (by omega)
      have h1 :
          (fun ω =>
            (w ω 0 ^ p * w ω 1 ^ (q + 1) * w ω 2 ^ s) *
              cdot (w ω) x ^ n) ∈ reducedWaveSpan w J :=
        ih p (q + 1) s (by omega)
      have h2 :
          (fun ω =>
            (w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ (s + 1)) *
              cdot (w ω) x ^ n) ∈ reducedWaveSpan w J :=
        ih p q (s + 1) (by omega)
      have heq :
          (fun ω =>
            (w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) *
              cdot (w ω) x ^ (n + 1)) =
            (x 0 : ℂ) •
                (fun ω =>
                  (w ω 0 ^ (p + 1) * w ω 1 ^ q * w ω 2 ^ s) *
                    cdot (w ω) x ^ n) +
              (x 1 : ℂ) •
                (fun ω =>
                  (w ω 0 ^ p * w ω 1 ^ (q + 1) * w ω 2 ^ s) *
                    cdot (w ω) x ^ n) +
              (x 2 : ℂ) •
                (fun ω =>
                  (w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ (s + 1)) *
                    cdot (w ω) x ^ n) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          cdot, Fin.sum_univ_three, pow_succ]
        ring
      change
        (fun ω =>
          (w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) *
            cdot (w ω) x ^ (n + 1)) ∈ reducedWaveSpan w J
      rw [heq]
      exact (reducedWaveSpan w J).add_mem
        ((reducedWaveSpan w J).add_mem
          ((reducedWaveSpan w J).smul_mem (x 0 : ℂ) h0)
          ((reducedWaveSpan w J).smul_mem (x 1 : ℂ) h1))
        ((reducedWaveSpan w J).smul_mem (x 2 : ℂ) h2)

/-- A uniform coordinate bound gives a uniform bound for the linear form on the ball. -/
private theorem cdot_norm_le_of_closedBall {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (W a : ℝ)
    (hWnonneg : 0 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (ω : Ω) (x : E3) (hx : x ∈ Metric.closedBall 0 a) :
    ‖cdot (w ω) x‖ ≤ 3 * W * a := by
  have hxnorm : ‖x‖ ≤ a := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord (i : Fin 3) : ‖(x i : ℂ)‖ ≤ a := by
    calc
      ‖(x i : ℂ)‖ = ‖x i‖ := by simp
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ ≤ a := hxnorm
  calc
    ‖cdot (w ω) x‖ ≤ ∑ i : Fin 3, ‖w ω i * (x i : ℂ)‖ := by
      unfold cdot
      exact norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, W * a := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hW ω i) (hcoord i) (norm_nonneg _) hWnonneg
    _ = 3 * W * a := by
      simp only [Fin.sum_univ_three]
      ring

/-- Taylor polynomial of the plane-wave kernel. -/
private noncomputable def waveTaylorKernel {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) (ω : Ω) (x : E3) : ℂ :=
  ∑ n ∈ Finset.range (J + 1), cdot (w ω) x ^ n / (n ! : ℂ)

/-- The factorial denominator in a shifted exponential series dominates
the product of the two separate factorial denominators. -/
private theorem taylor_factorial_product_le (n k : ℕ) :
    n ! * k ! ≤ (n + k)! := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      calc
        n ! * (k + 1)! = (k + 1) * (n ! * k !) := by
          rw [Nat.factorial_succ]
          ring
        _ ≤ (n + k + 1) * (n + k)! :=
          Nat.mul_le_mul (by omega) ih
        _ = (n + (k + 1))! := by
          rw [show n + (k + 1) = n + k + 1 by omega,
            Nat.factorial_succ]

/-- A single shifted exponential-series term has the required factorial factor. -/
private theorem taylor_shifted_term_le (r : ℝ) (hr : 0 ≤ r) (n k : ℕ) :
    r ^ (n + k) / ((n + k)! : ℝ) ≤
      (r ^ n / (n ! : ℝ)) * (r ^ k / (k ! : ℝ)) := by
  have hfact :
      (n ! : ℝ) * (k ! : ℝ) ≤ ((n + k)! : ℝ) := by
    exact_mod_cast taylor_factorial_product_le n k
  rw [pow_add, div_mul_div_comm]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
    (by positivity) hfact

/-- Every finite block of the exponential-series tail satisfies the sharp
factorial estimate, uniformly in the length of the block. -/
private theorem taylor_shifted_sum_norm_le (z : ℂ) (n m : ℕ) :
    ‖∑ k ∈ Finset.range m, z ^ (n + k) / ((n + k)! : ℂ)‖ ≤
      (‖z‖ ^ n / (n ! : ℝ)) * Real.exp ‖z‖ := by
  calc
    ‖∑ k ∈ Finset.range m, z ^ (n + k) / ((n + k)! : ℂ)‖ ≤
        ∑ k ∈ Finset.range m,
          ‖z ^ (n + k) / ((n + k)! : ℂ)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m,
        ‖z‖ ^ (n + k) / ((n + k)! : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ k ∈ Finset.range m,
        (‖z‖ ^ n / (n ! : ℝ)) * (‖z‖ ^ k / (k ! : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact taylor_shifted_term_le ‖z‖ (norm_nonneg _) n k
    _ = (‖z‖ ^ n / (n ! : ℝ)) *
        ∑ k ∈ Finset.range m, ‖z‖ ^ k / (k ! : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (‖z‖ ^ n / (n ! : ℝ)) * Real.exp ‖z‖ :=
      mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (norm_nonneg _) _)
        (by positivity)

/-- Passing the finite tail estimate to the limit only needs the series identity. -/
private theorem taylor_remainder_norm_le_of_hasSum
    (z e : ℂ)
    (hsum : HasSum (fun k : ℕ => z ^ k / (k ! : ℂ)) e)
    (n : ℕ) :
    ‖e - ∑ k ∈ Finset.range n, z ^ k / (k ! : ℂ)‖ ≤
      (‖z‖ ^ n / (n ! : ℝ)) * Real.exp ‖z‖ := by
  apply le_of_tendsto
    ((hsum.tendsto_sum_nat.sub_const
      (∑ k ∈ Finset.range n, z ^ k / (k ! : ℂ))).norm)
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, add_sub_cancel_left]
  exact taylor_shifted_sum_norm_le z n k

/-- The series identity gives the desired uniform Taylor-kernel remainder bound. -/
private theorem waveTaylorKernel_remainder_norm_le_of_hasSum {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) (ω : Ω) (x : E3)
    (b : ℝ) (hb : ‖cdot (w ω) x‖ ≤ b)
    (hsum : HasSum
      (fun n : ℕ => cdot (w ω) x ^ n / (n ! : ℂ))
      (cexp (cdot (w ω) x))) :
    ‖planeWave (w ω) x - waveTaylorKernel w J ω x‖ ≤
      Real.exp b * b ^ (J + 1) / ((J + 1)! : ℝ) := by
  have hbnonneg : 0 ≤ b := (norm_nonneg _).trans hb
  have hpow :
      ‖cdot (w ω) x‖ ^ (J + 1) / ((J + 1)! : ℝ) ≤
        b ^ (J + 1) / ((J + 1)! : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)
  calc
    ‖planeWave (w ω) x - waveTaylorKernel w J ω x‖ ≤
        (‖cdot (w ω) x‖ ^ (J + 1) / ((J + 1)! : ℝ)) *
          Real.exp ‖cdot (w ω) x‖ :=
      taylor_remainder_norm_le_of_hasSum
        (cdot (w ω) x) (cexp (cdot (w ω) x)) hsum (J + 1)
    _ ≤ (b ^ (J + 1) / ((J + 1)! : ℝ)) * Real.exp b :=
      mul_le_mul hpow (Real.exp_le_exp.mpr hb)
        (le_of_lt (Real.exp_pos _))
        (div_nonneg (pow_nonneg hbnonneg _) (by positivity))
    _ = Real.exp b * b ^ (J + 1) / ((J + 1)! : ℝ) := by
      ring

/-- The exponential series supplies the unconditional Taylor remainder estimate. -/
private theorem waveTaylorKernel_remainder_norm_le {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) (ω : Ω) (x : E3)
    (b : ℝ) (hb : ‖cdot (w ω) x‖ ≤ b) :
    ‖planeWave (w ω) x - waveTaylorKernel w J ω x‖ ≤
      Real.exp b * b ^ (J + 1) / ((J + 1)! : ℝ) := by
  apply waveTaylorKernel_remainder_norm_le_of_hasSum w J ω x b hb
  first
  | simpa only [← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (cdot (w ω) x))
  | simpa only [← Complex.exp_eq_exp_ℂ, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (cdot (w ω) x))

/-- The absolute value of a Taylor polynomial is bounded by the exponential
of any upper bound for the norm of its argument. -/
private theorem waveTaylorKernel_norm_le {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) (ω : Ω) (x : E3)
    (b : ℝ) (hb : ‖cdot (w ω) x‖ ≤ b) :
    ‖waveTaylorKernel w J ω x‖ ≤ Real.exp b := by
  calc
    ‖waveTaylorKernel w J ω x‖ ≤
        ∑ n ∈ Finset.range (J + 1),
          ‖cdot (w ω) x ^ n / (n ! : ℂ)‖ := by
      unfold waveTaylorKernel
      exact norm_sum_le _ _
    _ = ∑ n ∈ Finset.range (J + 1),
        ‖cdot (w ω) x‖ ^ n / (n ! : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ Real.exp ‖cdot (w ω) x‖ :=
      Real.sum_le_exp_of_nonneg (norm_nonneg _) _
    _ ≤ Real.exp b := Real.exp_le_exp.mpr hb

/-- Taylor-kernel sections are measurable in the wave parameter. -/
private theorem waveTaylorKernel_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w) (J : ℕ) (x : E3) :
    Measurable (fun ω => waveTaylorKernel w J ω x) := by
  unfold waveTaylorKernel cdot
  fun_prop

/-- Taylor-kernel sections are continuous in the spatial variable. -/
private theorem waveTaylorKernel_continuous {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) (ω : Ω) :
    Continuous (fun x : E3 => waveTaylorKernel w J ω x) := by
  unfold waveTaylorKernel cdot
  fun_prop

/-- Every section of the Taylor kernel belongs to the reduced monomial span. -/
private theorem waveTaylorKernel_mem_reducedWaveSpan {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (J : ℕ) (x : E3) :
    (fun ω => waveTaylorKernel w J ω x) ∈ reducedWaveSpan w J := by
  classical
  have hterm (n : ℕ) (hn : n ∈ Finset.range (J + 1)) :
      (fun ω => cdot (w ω) x ^ n / (n ! : ℂ)) ∈ reducedWaveSpan w J := by
    have hnJ : n ≤ J := by
      have := Finset.mem_range.mp hn
      omega
    have hbase :
        (fun ω => cdot (w ω) x ^ n) ∈ reducedWaveSpan w J := by
      simpa only [pow_zero, one_mul] using
        waveMonomial_mul_cdot_pow_mem_reducedWaveSpan
          w κ hκ x J 0 0 0 n (by omega)
    have hsm :=
      (reducedWaveSpan w J).smul_mem ((n ! : ℂ)⁻¹) hbase
    change
      (fun ω => (n ! : ℂ)⁻¹ * cdot (w ω) x ^ n) ∈
        reducedWaveSpan w J at hsm
    simpa only [div_eq_mul_inv, mul_comm] using hsm
  have heq :
      (fun ω => waveTaylorKernel w J ω x) =
        ∑ n ∈ Finset.range (J + 1),
          (fun ω => cdot (w ω) x ^ n / (n ! : ℂ)) := by
    funext ω
    simp only [waveTaylorKernel, Finset.sum_apply]
  rw [heq]
  exact (reducedWaveSpan w J).sum_mem hterm

/-- The two triangular families fit into a rectangle of the desired cardinality. -/
private theorem reducedWaveSpan_rank_le {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (J : ℕ) :
    Module.rank ℂ (reducedWaveSpan w J) ≤
      (((J + 1) * (J + 2) : ℕ) : Cardinal) := by
  classical
  let g : Fin (J + 1) × Fin (J + 2) → (Ω → ℂ) := fun ij =>
    if (ij.1 : ℕ) + (ij.2 : ℕ) ≤ J then
      fun ω => w ω 0 ^ (ij.1 : ℕ) * w ω 1 ^ (ij.2 : ℕ) * w ω 2 ^ 0
    else
      fun ω =>
        w ω 0 ^ (J - (ij.1 : ℕ)) *
          w ω 1 ^ (J + 1 - (ij.2 : ℕ)) * w ω 2 ^ 1
  have hle :
      reducedWaveSpan w J ≤
        Submodule.span ℂ (↑(Finset.univ.image g) : Set (Ω → ℂ)) := by
    apply Submodule.span_le.mpr
    rintro f ⟨p, q, ε, hpq, hε, rfl⟩
    apply Submodule.subset_span
    change
      (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ ε) ∈
        Finset.univ.image g
    have hcases : ε = 0 ∨ ε = 1 := by omega
    rcases hcases with rfl | rfl
    · apply Finset.mem_image.mpr
      refine ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), Finset.mem_univ _, ?_⟩
      change (if p + q ≤ J then _ else _) = _
      rw [if_pos hpq]
    · have hupper : ¬ (J - p + (J + 1 - q) ≤ J) := by omega
      have hpback : J - (J - p) = p := by omega
      have hqback : J + 1 - (J + 1 - q) = q := by omega
      apply Finset.mem_image.mpr
      refine
        ⟨(⟨J - p, by omega⟩, ⟨J + 1 - q, by omega⟩),
          Finset.mem_univ _, ?_⟩
      change (if J - p + (J + 1 - q) ≤ J then _ else _) = _
      rw [if_neg hupper, hpback, hqback]
  have hcard : (Finset.univ.image g).card ≤ (J + 1) * (J + 2) := by
    calc
      (Finset.univ.image g).card ≤
          (Finset.univ : Finset (Fin (J + 1) × Fin (J + 2))).card :=
        Finset.card_image_le
      _ = (J + 1) * (J + 2) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  calc
    Module.rank ℂ (reducedWaveSpan w J) ≤
        Module.rank ℂ
          (Submodule.span ℂ (↑(Finset.univ.image g) : Set (Ω → ℂ))) :=
      Submodule.rank_mono hle
    _ ≤ ((Finset.univ.image g).card : Cardinal) := by
      first
      | exact rank_span_finset_le _
      | exact Submodule.rank_span_finset_le _
    _ ≤ (((J + 1) * (J + 2) : ℕ) : Cardinal) := by
      exact_mod_cast hcard

/-- Coordinate bounds also bound every wave-vector monomial. -/
private theorem waveMonomial_norm_le {Ω : Type*}
    (w : Ω → Fin 3 → ℂ) (W : ℝ)
    (hWnonneg : 0 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (p q s : ℕ) (ω : Ω) :
    ‖w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s‖ ≤ W ^ (p + q + s) := by
  have h0 : ‖w ω 0‖ ^ p ≤ W ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) (hW ω 0) p
  have h1 : ‖w ω 1‖ ^ q ≤ W ^ q :=
    pow_le_pow_left₀ (norm_nonneg _) (hW ω 1) q
  have h2 : ‖w ω 2‖ ^ s ≤ W ^ s :=
    pow_le_pow_left₀ (norm_nonneg _) (hW ω 2) s
  calc
    ‖w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s‖ =
        ‖w ω 0‖ ^ p * ‖w ω 1‖ ^ q * ‖w ω 2‖ ^ s := by
      simp only [norm_mul, norm_pow]
    _ ≤ W ^ p * W ^ q * W ^ s :=
      mul_le_mul
        (mul_le_mul h0 h1
          (pow_nonneg (norm_nonneg _) q) (pow_nonneg hWnonneg p))
        h2 (pow_nonneg (norm_nonneg _) s)
        (mul_nonneg (pow_nonneg hWnonneg p) (pow_nonneg hWnonneg q))
    _ = W ^ (p + q + s) := by
      simp only [pow_add]

/-- Wave-vector monomials define square-integrable functions on a finite measure space. -/
private theorem waveMonomial_memLp {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν]
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w)
    (W : ℝ) (hWnonneg : 0 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (p q s : ℕ) :
    MemLp (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) 2 ν := by
  have hmeas :
      Measurable (fun ω => w ω 0 ^ p * w ω 1 ^ q * w ω 2 ^ s) := by
    fun_prop
  apply MemLp.of_bound hmeas.aestronglyMeasurable (W ^ (p + q + s))
  exact Filter.Eventually.of_forall
    (waveMonomial_norm_le w W hWnonneg hW p q s)

/-- Every member of the reduced algebraic span has an `L²` realization. -/
private theorem reducedWaveSpan_memLp {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν]
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w)
    (W : ℝ) (hWnonneg : 0 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (J : ℕ) {f : Ω → ℂ} (hf : f ∈ reducedWaveSpan w J) :
    MemLp f 2 ν := by
  change f ∈ Submodule.span ℂ _ at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨p, q, ε, hpq, hε, rfl⟩
      exact waveMonomial_memLp ν w hw W hWnonneg hW p q ε
  | zero =>
      exact memLp_const (0 : ℂ)
  | add f g hf hg ihf ihg =>
      exact ihf.add ihg
  | smul c f hf ih =>
      exact ih.const_smul c

/-- Passing from the reduced algebraic span to `L²` is linear. -/
private noncomputable def reducedWaveSpanToLp
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν]
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w)
    (W : ℝ) (hWnonneg : 0 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (J : ℕ) :
    reducedWaveSpan w J →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f :=
    (reducedWaveSpan_memLp ν w hw W hWnonneg hW J f.property).toLp
      (f : Ω → ℂ)
  map_add' f g := by
    exact MemLp.toLp_add
      (reducedWaveSpan_memLp ν w hw W hWnonneg hW J f.property)
      (reducedWaveSpan_memLp ν w hw W hWnonneg hW J g.property)
  map_smul' c f := by
    exact MemLp.toLp_const_smul c
      (reducedWaveSpan_memLp ν w hw W hWnonneg hW J f.property)

private theorem lp_eq_zero_of_measure_univ_eq_zero
    {X : Type*} [MeasurableSpace X]
    (m : Measure X) (hm : m Set.univ = 0) (f : Lp ℂ 2 m) :
    f = 0 := by
  have hfalse : ∀ᵐ _x ∂m, False := by
    rw [ae_iff]
    simpa using hm
  apply Lp.ext
  filter_upwards [hfalse] with x hx
  exact hx.elim

private theorem snum_eq_zero_of_measure_univ_eq_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (μ : Measure E3) (hμ0 : μ Set.univ = 0)
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (n : ℕ) :
    snum S n = 0 := by
  have hf (f : Lp ℂ 2 μ) : f = 0 :=
    lp_eq_zero_of_measure_univ_eq_zero μ hμ0 f
  have hS0 : S = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [hf f, map_zero, ContinuousLinearMap.zero_apply]
  apply le_antisymm
  · calc
      snum S n ≤ ‖S‖ := snum_le_norm S n
      _ = 0 := by rw [hS0, norm_zero]
  · exact snum_nonneg S n

/-- Convert factorial approximation estimates into strictly positive constants. -/
private theorem snum_factorial_bound_of_rank_approx
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (B b : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (happrox : ∀ J : ℕ, ∃ R : E →L[ℂ] F,
      LinearMap.rank (R : E →ₗ[ℂ] F) ≤
        (((J + 1) * (J + 2) : ℕ) : Cardinal) ∧
      ‖T - R‖ ≤ B * b ^ (J + 1) / ((J + 1)! : ℝ)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ J : ℕ,
        snum T ((J + 1) * (J + 2)) ≤
          C * ρ ^ (J + 1) / ((J + 1)! : ℝ) := by
  refine ⟨B + 1, b + 1, by linarith, by linarith, ?_⟩
  intro J
  obtain ⟨R, hR, herr⟩ := happrox J
  have hpow : b ^ (J + 1) ≤ (b + 1) ^ (J + 1) :=
    pow_le_pow_left₀ hb (by linarith) _
  have hmul :
      B * b ^ (J + 1) ≤ (B + 1) * (b + 1) ^ (J + 1) :=
    mul_le_mul (by linarith) hpow (pow_nonneg hb _) (by linarith)
  calc
    snum T ((J + 1) * (J + 2)) ≤ ‖T - R‖ :=
      snum_le_of_rank T R _ hR
    _ ≤ B * b ^ (J + 1) / ((J + 1)! : ℝ) := herr
    _ ≤ (B + 1) * (b + 1) ^ (J + 1) / ((J + 1)! : ℝ) :=
      div_le_div_of_nonneg_right hmul (by positivity)

/-- An almost-everywhere uniform kernel bound controls its scalar integral
against any integrable function. -/
private theorem norm_integral_mul_le_of_ae_bound
    {X : Type*} [MeasurableSpace X]
    (m : Measure X) (k f : X → ℂ) (B : ℝ)
    (hkf : Integrable (fun x => k x * f x) m)
    (hf : Integrable f m)
    (hk : ∀ᵐ x ∂m, ‖k x‖ ≤ B) :
    ‖∫ x, k x * f x ∂m‖ ≤ B * ∫ x, ‖f x‖ ∂m := by
  calc
    ‖∫ x, k x * f x ∂m‖ ≤ ∫ x, ‖k x * f x‖ ∂m :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖f x‖ ∂m := by
      apply integral_mono_ae hkf.norm (hf.norm.const_mul B)
      filter_upwards [hk] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = B * ∫ x, ‖f x‖ ∂m := integral_const_mul _ _

/-- Spatial monomials used to expand the Taylor integral algebraically. -/
private noncomputable def spatialWaveMonomial (p q s : ℕ) (x : E3) : ℂ :=
  (x 0 : ℂ) ^ p * (x 1 : ℂ) ^ q * (x 2 : ℂ) ^ s

private theorem spatialWaveMonomial_norm_le
    (a : ℝ) (ha : 0 ≤ a) (p q s : ℕ)
    (x : E3) (hx : x ∈ Metric.closedBall 0 a) :
    ‖spatialWaveMonomial p q s x‖ ≤ a ^ (p + q + s) := by
  have hxnorm : ‖x‖ ≤ a := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord (i : Fin 3) : ‖(x i : ℂ)‖ ≤ a := by
    calc
      ‖(x i : ℂ)‖ = ‖x i‖ := by simp
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ ≤ a := hxnorm
  have h0 : ‖(x 0 : ℂ)‖ ^ p ≤ a ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) (hcoord 0) p
  have h1 : ‖(x 1 : ℂ)‖ ^ q ≤ a ^ q :=
    pow_le_pow_left₀ (norm_nonneg _) (hcoord 1) q
  have h2 : ‖(x 2 : ℂ)‖ ^ s ≤ a ^ s :=
    pow_le_pow_left₀ (norm_nonneg _) (hcoord 2) s
  calc
    ‖spatialWaveMonomial p q s x‖ =
        ‖(x 0 : ℂ)‖ ^ p * ‖(x 1 : ℂ)‖ ^ q * ‖(x 2 : ℂ)‖ ^ s := by
      simp only [spatialWaveMonomial, norm_mul, norm_pow]
    _ ≤ a ^ p * a ^ q * a ^ s :=
      mul_le_mul
        (mul_le_mul h0 h1
          (pow_nonneg (norm_nonneg _) q) (pow_nonneg ha p))
        h2 (pow_nonneg (norm_nonneg _) s)
        (mul_nonneg (pow_nonneg ha p) (pow_nonneg ha q))
    _ = a ^ (p + q + s) := by
      simp only [pow_add]

/-- Integrating polynomial coefficients does not change the wave-degree bound.
The integrability hypothesis permits a purely algebraic induction. -/
private theorem waveMoment_mem_reducedWaveSpan
    {Ω : Type*}
    (μ : Measure E3) (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (f : E3 → ℂ)
    (hInt : ∀ (ω : Ω) (p q s n : ℕ),
      Integrable
        (fun x => spatialWaveMonomial p q s x * cdot (w ω) x ^ n * f x) μ)
    (J P Q T p q s n : ℕ) (hdeg : P + Q + T + n ≤ J) :
    (fun ω =>
      (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ T) *
        ∫ x, spatialWaveMonomial p q s x * cdot (w ω) x ^ n * f x ∂μ) ∈
      reducedWaveSpan w J := by
  induction n generalizing P Q T p q s with
  | zero =>
      have heq :
          (fun ω =>
            (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ T) *
              ∫ x, spatialWaveMonomial p q s x *
                cdot (w ω) x ^ 0 * f x ∂μ) =
            (∫ x, spatialWaveMonomial p q s x * f x ∂μ) •
              (fun ω => w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ T) := by
        funext ω
        simp only [pow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (reducedWaveSpan w J).smul_mem _
        (waveMonomial_mem_reducedWaveSpan w κ hκ J P Q T (by omega))
  | succ n ih =>
      have h0 :
          (fun ω =>
            (w ω 0 ^ (P + 1) * w ω 1 ^ Q * w ω 2 ^ T) *
              ∫ x, spatialWaveMonomial (p + 1) q s x *
                cdot (w ω) x ^ n * f x ∂μ) ∈ reducedWaveSpan w J :=
        ih (P + 1) Q T (p + 1) q s (by omega)
      have h1 :
          (fun ω =>
            (w ω 0 ^ P * w ω 1 ^ (Q + 1) * w ω 2 ^ T) *
              ∫ x, spatialWaveMonomial p (q + 1) s x *
                cdot (w ω) x ^ n * f x ∂μ) ∈ reducedWaveSpan w J :=
        ih P (Q + 1) T p (q + 1) s (by omega)
      have h2 :
          (fun ω =>
            (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ (T + 1)) *
              ∫ x, spatialWaveMonomial p q (s + 1) x *
                cdot (w ω) x ^ n * f x ∂μ) ∈ reducedWaveSpan w J :=
        ih P Q (T + 1) p q (s + 1) (by omega)
      have hrec (ω : Ω) :
          (∫ x, spatialWaveMonomial p q s x *
            cdot (w ω) x ^ (n + 1) * f x ∂μ) =
            w ω 0 *
                (∫ x, spatialWaveMonomial (p + 1) q s x *
                  cdot (w ω) x ^ n * f x ∂μ) +
              w ω 1 *
                (∫ x, spatialWaveMonomial p (q + 1) s x *
                  cdot (w ω) x ^ n * f x ∂μ) +
              w ω 2 *
                (∫ x, spatialWaveMonomial p q (s + 1) x *
                  cdot (w ω) x ^ n * f x ∂μ) := by
        have hi0 :=
          (hInt ω (p + 1) q s n).const_mul (w ω 0)
        have hi1 :=
          (hInt ω p (q + 1) s n).const_mul (w ω 1)
        have hi2 :=
          (hInt ω p q (s + 1) n).const_mul (w ω 2)
        calc
          _ = ∫ x,
              w ω 0 * (spatialWaveMonomial (p + 1) q s x *
                cdot (w ω) x ^ n * f x) +
              w ω 1 * (spatialWaveMonomial p (q + 1) s x *
                cdot (w ω) x ^ n * f x) +
              w ω 2 * (spatialWaveMonomial p q (s + 1) x *
                cdot (w ω) x ^ n * f x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [spatialWaveMonomial, cdot, Fin.sum_univ_three, pow_succ]
            ring
          _ = _ := by
            have hadd01 := integral_add hi0 hi1
            have hadd012 := integral_add (hi0.add hi1) hi2
            simp only [Pi.add_apply] at hadd01 hadd012
            rw [hadd012, hadd01]
            simp only [integral_const_mul]
      have heq :
          (fun ω =>
            (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ T) *
              ∫ x, spatialWaveMonomial p q s x *
                cdot (w ω) x ^ (n + 1) * f x ∂μ) =
            (fun ω =>
              (w ω 0 ^ (P + 1) * w ω 1 ^ Q * w ω 2 ^ T) *
                ∫ x, spatialWaveMonomial (p + 1) q s x *
                  cdot (w ω) x ^ n * f x ∂μ) +
            (fun ω =>
              (w ω 0 ^ P * w ω 1 ^ (Q + 1) * w ω 2 ^ T) *
                ∫ x, spatialWaveMonomial p (q + 1) s x *
                  cdot (w ω) x ^ n * f x ∂μ) +
            (fun ω =>
              (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ (T + 1)) *
                ∫ x, spatialWaveMonomial p q (s + 1) x *
                  cdot (w ω) x ^ n * f x ∂μ) := by
        funext ω
        simp only [Pi.add_apply]
        rw [hrec ω]
        simp only [pow_succ]
        ring
      change
        (fun ω =>
          (w ω 0 ^ P * w ω 1 ^ Q * w ω 2 ^ T) *
            ∫ x, spatialWaveMonomial p q s x *
              cdot (w ω) x ^ (n + 1) * f x ∂μ) ∈ reducedWaveSpan w J
      rw [heq]
      exact (reducedWaveSpan w J).add_mem
        ((reducedWaveSpan w J).add_mem h0 h1) h2

/-- The scalar Taylor integral itself lies in the reduced algebraic span.
This avoids any vector-valued integration or parameter-measurability argument. -/
private theorem waveTaylorIntegral_mem_reducedWaveSpan
    {Ω : Type*}
    (μ : Measure E3) (w : Ω → Fin 3 → ℂ) (κ : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (f : E3 → ℂ)
    (hInt : ∀ (ω : Ω) (p q s n : ℕ),
      Integrable
        (fun x => spatialWaveMonomial p q s x * cdot (w ω) x ^ n * f x) μ)
    (J : ℕ) :
    (fun ω => ∫ x, waveTaylorKernel w J ω x * f x ∂μ) ∈
      reducedWaveSpan w J := by
  classical
  have hpow (n : ℕ) (hn : n ∈ Finset.range (J + 1)) :
      (fun ω => ∫ x, cdot (w ω) x ^ n * f x ∂μ) ∈
        reducedWaveSpan w J := by
    have hnJ : n ≤ J := by
      have := Finset.mem_range.mp hn
      omega
    simpa only [spatialWaveMonomial, pow_zero, one_mul] using
      waveMoment_mem_reducedWaveSpan μ w κ hκ f hInt
        J 0 0 0 0 0 0 n (by omega)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (J + 1)) :
      (fun ω => (n ! : ℂ)⁻¹ *
        ∫ x, cdot (w ω) x ^ n * f x ∂μ) ∈ reducedWaveSpan w J := by
    exact (reducedWaveSpan w J).smul_mem ((n ! : ℂ)⁻¹) (hpow n hn)
  have heq :
      (fun ω => ∫ x, waveTaylorKernel w J ω x * f x ∂μ) =
        ∑ n ∈ Finset.range (J + 1),
          (fun ω => (n ! : ℂ)⁻¹ *
            ∫ x, cdot (w ω) x ^ n * f x ∂μ) := by
    funext ω
    simp only [Finset.sum_apply]
    have hi (n : ℕ) (_hn : n ∈ Finset.range (J + 1)) :
        Integrable
          (fun x => (n ! : ℂ)⁻¹ * (cdot (w ω) x ^ n * f x)) μ := by
      have h := hInt ω 0 0 0 n
      simp only [spatialWaveMonomial, pow_zero, one_mul] at h
      exact h.const_mul _
    calc
      _ = ∫ x, ∑ n ∈ Finset.range (J + 1),
          (n ! : ℂ)⁻¹ * (cdot (w ω) x ^ n * f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        unfold waveTaylorKernel
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n hn
        rw [div_eq_mul_inv]
        ring
      _ = _ := by
        first
        | rw [integral_finset_sum _ hi]
          simp only [integral_const_mul]
        | rw [integral_finset_sum hi]
          simp only [integral_const_mul]
  rw [heq]
  exact (reducedWaveSpan w J).sum_mem hterm

/-- The mean of the norm is bounded by the `L²` norm. -/
private theorem integral_norm_le_sqrt_mul {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (f : Lp ℂ 2 m) :
    ∫ x, ‖f x‖ ∂m ≤ Real.sqrt ((m Set.univ).toReal) * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two (Lp.aestronglyMeasurable f)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top m _))) h
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)] at h2
  · rw [Real.sqrt_eq_rpow, mul_comm]
    refine h2.trans (le_of_eq ?_)
    norm_num
  · exact Lp.aestronglyMeasurable f

private theorem norm_le_sqrt_mul_of_ae_bound {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (f : Lp ℂ 2 m)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ᵐ x ∂m, ‖f x‖ ≤ C) : ‖f‖ ≤ Real.sqrt ((m Set.univ).toReal) * C := by
  refine (Lp.norm_le_of_ae_bound hC h).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow]
  congr 2
  norm_num

/-- Remaining construction: realize the Taylor kernel as a finite-rank bounded
operator and estimate its remainder in operator norm. -/
private theorem boundedWaves_rank_approx
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν]
    (μ : Measure E3) [IsFiniteMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w)
    (W : ℝ) (hWone : 1 ≤ W) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (κ : ℂ) (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hS : ∀ f : Lp ℂ 2 μ,
      S f =ᵐ[ν] fun ω => ∫ y, planeWave (w ω) y * f y ∂μ)
    (J : ℕ) :
    ∃ R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
      LinearMap.rank (R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤
        (((J + 1) * (J + 2) : ℕ) : Cardinal) ∧
      ‖S - R‖ ≤
        (Real.exp (3 * W * a) *
          Real.sqrt ((μ Set.univ).toReal) *
          Real.sqrt ((ν Set.univ).toReal)) *
            (3 * W * a) ^ (J + 1) / ((J + 1)! : ℝ) := by
  have hWnonneg : 0 ≤ W := le_trans zero_le_one hWone
  by_cases hμ0 : μ Set.univ = 0
  · have hS0 : S = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      have hf := lp_eq_zero_of_measure_univ_eq_zero μ hμ0 f
      simp only [hf, map_zero, ContinuousLinearMap.zero_apply]
    refine ⟨0, ?_, ?_⟩
    · change
        LinearMap.rank (0 : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤ _
      simp
    · rw [hS0, sub_self, norm_zero]
      positivity
  · by_cases hν0 : ν Set.univ = 0
    · have hS0 : S = 0 := by
        apply ContinuousLinearMap.ext
        intro f
        simpa only [ContinuousLinearMap.zero_apply] using
          lp_eq_zero_of_measure_univ_eq_zero ν hν0 (S f)
      refine ⟨0, ?_, ?_⟩
      · change
          LinearMap.rank (0 : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤ _
        simp
      · rw [hS0, sub_self, norm_zero]
        positivity
    · have hball : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 a := by
        rw [ae_iff]
        exact hμ
      have hdot (ω : Ω) (x : E3)
          (hx : x ∈ Metric.closedBall 0 a) :
          ‖cdot (w ω) x‖ ≤ 3 * W * a :=
        cdot_norm_le_of_closedBall w W a hWnonneg hW ω x hx
      have hplane (ω : Ω) (x : E3)
          (hx : x ∈ Metric.closedBall 0 a) :
          ‖planeWave (w ω) x‖ ≤ Real.exp (3 * W * a) := by
        exact (Complex.norm_exp_le_exp_norm (cdot (w ω) x)).trans
          (Real.exp_le_exp.mpr (hdot ω x hx))
      have htaylor (ω : Ω) (x : E3)
          (hx : x ∈ Metric.closedBall 0 a) :
          ‖waveTaylorKernel w J ω x‖ ≤ Real.exp (3 * W * a) :=
        waveTaylorKernel_norm_le w J ω x (3 * W * a) (hdot ω x hx)
      have hrem (ω : Ω) (x : E3)
          (hx : x ∈ Metric.closedBall 0 a) :
          ‖planeWave (w ω) x - waveTaylorKernel w J ω x‖ ≤
            Real.exp (3 * W * a) * (3 * W * a) ^ (J + 1) /
              ((J + 1)! : ℝ) :=
        waveTaylorKernel_remainder_norm_le
          w J ω x (3 * W * a) (hdot ω x hx)
      have htaylorMeas (x : E3) :
          Measurable (fun ω => waveTaylorKernel w J ω x) :=
        waveTaylorKernel_measurable w hw J x
      have htaylorCont (ω : Ω) :
          Continuous (fun x : E3 => waveTaylorKernel w J ω x) :=
        waveTaylorKernel_continuous w J ω
      have hplaneSpatialLp (ω : Ω) :
          MemLp (fun x : E3 => planeWave (w ω) x) 2 μ := by
        have hcont : Continuous (fun x : E3 => planeWave (w ω) x) := by
          unfold planeWave cdot
          fun_prop
        apply MemLp.of_bound hcont.aestronglyMeasurable
          (Real.exp (3 * W * a))
        filter_upwards [hball] with x hx
        exact hplane ω x hx
      have htaylorSpatialLp (ω : Ω) :
          MemLp (fun x : E3 => waveTaylorKernel w J ω x) 2 μ := by
        apply MemLp.of_bound (htaylorCont ω).aestronglyMeasurable
          (Real.exp (3 * W * a))
        filter_upwards [hball] with x hx
        exact htaylor ω x hx
      have hremSpatialLp (ω : Ω) :
          MemLp
            (fun x : E3 => planeWave (w ω) x - waveTaylorKernel w J ω x)
            2 μ :=
        (hplaneSpatialLp ω).sub (htaylorSpatialLp ω)
      have hplaneMulIntegrable (ω : Ω) (f : Lp ℂ 2 μ) :
          Integrable (fun x : E3 => planeWave (w ω) x * f x) μ := by
        apply (hplaneSpatialLp ω).integrable_mul (Lp.memLp f) <;> norm_num
      have htaylorMulIntegrable (ω : Ω) (f : Lp ℂ 2 μ) :
          Integrable (fun x : E3 => waveTaylorKernel w J ω x * f x) μ := by
        apply (htaylorSpatialLp ω).integrable_mul (Lp.memLp f) <;> norm_num
      have hremMulIntegrable (ω : Ω) (f : Lp ℂ 2 μ) :
          Integrable
            (fun x : E3 =>
              (planeWave (w ω) x - waveTaylorKernel w J ω x) * f x) μ := by
        apply (hremSpatialLp ω).integrable_mul (Lp.memLp f) <;> norm_num
      have hremIntegral (ω : Ω) (f : Lp ℂ 2 μ) :
          (∫ x, planeWave (w ω) x * f x ∂μ) -
              (∫ x, waveTaylorKernel w J ω x * f x ∂μ) =
            ∫ x, (planeWave (w ω) x - waveTaylorKernel w J ω x) * f x ∂μ := by
        calc
          (∫ x, planeWave (w ω) x * f x ∂μ) -
                (∫ x, waveTaylorKernel w J ω x * f x ∂μ) =
              ∫ x, planeWave (w ω) x * f x -
                waveTaylorKernel w J ω x * f x ∂μ :=
            (integral_sub (hplaneMulIntegrable ω f)
              (htaylorMulIntegrable ω f)).symm
          _ = ∫ x, (planeWave (w ω) x - waveTaylorKernel w J ω x) * f x ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
      have hfIntegrable (f : Lp ℂ 2 μ) :
          Integrable (fun x : E3 => f x) μ := by
        exact (Lp.memLp f).integrable (by norm_num)
      have htaylorIntegralNorm (ω : Ω) (f : Lp ℂ 2 μ) :
          ‖∫ x, waveTaylorKernel w J ω x * f x ∂μ‖ ≤
            Real.exp (3 * W * a) * ∫ x, ‖f x‖ ∂μ := by
        apply norm_integral_mul_le_of_ae_bound μ
          (fun x => waveTaylorKernel w J ω x) (fun x => f x)
          (Real.exp (3 * W * a))
          (htaylorMulIntegrable ω f) (hfIntegrable f)
        filter_upwards [hball] with x hx
        exact htaylor ω x hx
      have hremIntegralNorm (ω : Ω) (f : Lp ℂ 2 μ) :
          ‖(∫ x, planeWave (w ω) x * f x ∂μ) -
              (∫ x, waveTaylorKernel w J ω x * f x ∂μ)‖ ≤
            (Real.exp (3 * W * a) * (3 * W * a) ^ (J + 1) /
              ((J + 1)! : ℝ)) * ∫ x, ‖f x‖ ∂μ := by
        rw [hremIntegral ω f]
        apply norm_integral_mul_le_of_ae_bound μ
          (fun x => planeWave (w ω) x - waveTaylorKernel w J ω x)
          (fun x => f x)
          (Real.exp (3 * W * a) * (3 * W * a) ^ (J + 1) /
            ((J + 1)! : ℝ))
          (hremMulIntegrable ω f) (hfIntegrable f)
        filter_upwards [hball] with x hx
        exact hrem ω x hx
      have htaylorSpan (x : E3) :
          (fun ω => waveTaylorKernel w J ω x) ∈ reducedWaveSpan w J :=
        waveTaylorKernel_mem_reducedWaveSpan w κ hκ J x
      have htaylorLp (x : E3) :
          MemLp (fun ω => waveTaylorKernel w J ω x) 2 ν :=
        reducedWaveSpan_memLp ν w hw W hWnonneg hW J (htaylorSpan x)
      let L : reducedWaveSpan w J →ₗ[ℂ] Lp ℂ 2 ν :=
        reducedWaveSpanToLp ν w hw W hWnonneg hW J
      let V : Submodule ℂ (Lp ℂ 2 ν) := LinearMap.range L
      have htaylorRange (x : E3) :
          (htaylorLp x).toLp (fun ω => waveTaylorKernel w J ω x) ∈ V := by
        refine ⟨⟨(fun ω => waveTaylorKernel w J ω x), htaylorSpan x⟩, ?_⟩
        rfl
      have hVrank :
          Module.rank ℂ V ≤
            (((J + 1) * (J + 2) : ℕ) : Cardinal) := by
        exact (LinearMap.rank_le_domain L).trans
          (reducedWaveSpan_rank_le w J)
      have hfiniteCard :
          (((J + 1) * (J + 2) : ℕ) : Cardinal) < Cardinal.aleph0 := by
        first
        | exact Cardinal.natCast_lt_aleph0
        | exact Cardinal.natCast_lt_aleph0 _
        | exact Cardinal.nat_lt_aleph0 _
        | exact?
      haveI : FiniteDimensional ℂ V :=
        Module.rank_lt_aleph0_iff.mp (hVrank.trans_lt hfiniteCard)
      have hVclosed : IsClosed (V : Set (Lp ℂ 2 ν)) :=
        V.closed_of_finiteDimensional
      have hrank_of_mem
          (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
          (hR : ∀ f, R f ∈ V) :
          LinearMap.rank (R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤
            (((J + 1) * (J + 2) : ℕ) : Cardinal) := by
        have hrange :
            LinearMap.range (R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν) ≤ V := by
          rintro g ⟨f, rfl⟩
          exact hR f
        exact (Submodule.rank_mono hrange).trans hVrank
      have hweightedIntegral (f : Lp ℂ 2 μ) (ω : Ω) (p q s n : ℕ) :
          Integrable
            (fun x => spatialWaveMonomial p q s x *
              cdot (w ω) x ^ n * f x) μ := by
        have hcont :
            Continuous (fun x : E3 =>
              spatialWaveMonomial p q s x * cdot (w ω) x ^ n) := by
          unfold spatialWaveMonomial cdot
          fun_prop
        have hLp :
            MemLp
              (fun x : E3 =>
                spatialWaveMonomial p q s x * cdot (w ω) x ^ n) 2 μ := by
          apply MemLp.of_bound hcont.aestronglyMeasurable
            (a ^ (p + q + s) * (3 * W * a) ^ n)
          filter_upwards [hball] with x hx
          rw [norm_mul, norm_pow]
          exact mul_le_mul
            (spatialWaveMonomial_norm_le a ha p q s x hx)
            (pow_le_pow_left₀ (norm_nonneg _) (hdot ω x hx) n)
            (pow_nonneg (norm_nonneg _) n) (pow_nonneg ha _)
        apply hLp.integrable_mul (Lp.memLp f) <;> norm_num
      have htaylorIntegralSpan (f : Lp ℂ 2 μ) :
          (fun ω => ∫ x, waveTaylorKernel w J ω x * f x ∂μ) ∈
            reducedWaveSpan w J :=
        waveTaylorIntegral_mem_reducedWaveSpan μ w κ hκ
          (fun x => f x) (hweightedIntegral f) J
      let A : Lp ℂ 2 μ →ₗ[ℂ] reducedWaveSpan w J :=
        { toFun := fun f =>
            ⟨(fun ω => ∫ x, waveTaylorKernel w J ω x * f x ∂μ),
              htaylorIntegralSpan f⟩
          map_add' := by
            intro f g
            apply Subtype.ext
            funext ω
            change
              (∫ x, waveTaylorKernel w J ω x * (f + g) x ∂μ) =
                (∫ x, waveTaylorKernel w J ω x * f x ∂μ) +
                  (∫ x, waveTaylorKernel w J ω x * g x ∂μ)
            calc
              _ = ∫ x, waveTaylorKernel w J ω x * f x +
                  waveTaylorKernel w J ω x * g x ∂μ := by
                apply integral_congr_ae
                filter_upwards [Lp.coeFn_add f g] with x hx
                rw [hx]
                change
                  waveTaylorKernel w J ω x * (f x + g x) =
                    waveTaylorKernel w J ω x * f x +
                      waveTaylorKernel w J ω x * g x
                ring
              _ = _ :=
                integral_add (htaylorMulIntegrable ω f)
                  (htaylorMulIntegrable ω g)
          map_smul' := by
            intro c f
            apply Subtype.ext
            funext ω
            change
              (∫ x, waveTaylorKernel w J ω x * (c • f) x ∂μ) =
                c * (∫ x, waveTaylorKernel w J ω x * f x ∂μ)
            calc
              _ = ∫ x, c * (waveTaylorKernel w J ω x * f x) ∂μ := by
                apply integral_congr_ae
                filter_upwards [Lp.coeFn_smul c f] with x hx
                rw [hx]
                simp only [Pi.smul_apply, smul_eq_mul]
                ring
              _ = _ := integral_const_mul _ _ }
      let Rlin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν := L.comp A
      have hRlinRange (f : Lp ℂ 2 μ) : Rlin f ∈ V := by
        exact ⟨A f, rfl⟩
      have hRlinRank :
          LinearMap.rank Rlin ≤
            (((J + 1) * (J + 2) : ℕ) : Cardinal) := by
        have hrange : LinearMap.range Rlin ≤ V := by
          rintro g ⟨f, rfl⟩
          exact hRlinRange f
        exact (Submodule.rank_mono hrange).trans hVrank
      have hRlinAE (f : Lp ℂ 2 μ) :
          Rlin f =ᵐ[ν] fun ω =>
            ∫ x, waveTaylorKernel w J ω x * f x ∂μ := by
        exact
          (reducedWaveSpan_memLp ν w hw W hWnonneg hW J
            (A f).property).coeFn_toLp
      have hRlinNorm (f : Lp ℂ 2 μ) : ‖Rlin f‖ ≤
          (Real.sqrt ((ν Set.univ).toReal) * (Real.exp (3 * W * a) * Real.sqrt ((μ Set.univ).toReal))) * ‖f‖ := by
        have h1 := norm_le_sqrt_mul_of_ae_bound ν (Rlin f) (Real.exp (3 * W * a) * ∫ x, ‖f x‖ ∂μ)
          (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x => norm_nonneg (f x))) (by
            filter_upwards [hRlinAE f] with ω hω
            rw [hω]
            exact htaylorIntegralNorm ω f)
        have h2 := integral_norm_le_sqrt_mul μ f
        calc ‖Rlin f‖ ≤ _ := h1
          _ ≤ Real.sqrt ((ν Set.univ).toReal) * (Real.exp (3 * W * a) * (Real.sqrt ((μ Set.univ).toReal) * ‖f‖)) := by gcongr
          _ = _ := by ring
      refine ⟨Rlin.mkContinuous _ hRlinNorm, hrank_of_mem _ fun f => hRlinRange f, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      have h1 := norm_le_sqrt_mul_of_ae_bound ν ((S - Rlin.mkContinuous _ hRlinNorm) f)
        (Real.exp (3 * W * a) * (3 * W * a) ^ (J + 1) / ((J + 1)! : ℝ) * ∫ x, ‖f x‖ ∂μ)
        (mul_nonneg (by positivity) (integral_nonneg fun x => norm_nonneg (f x))) (by
          have h0 : (S - Rlin.mkContinuous _ hRlinNorm) f = S f - Rlin f := rfl
          rw [h0]
          filter_upwards [Lp.coeFn_sub (S f) (Rlin f), hS f, hRlinAE f] with ω h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          exact hremIntegralNorm ω f)
      have h2 := integral_norm_le_sqrt_mul μ f
      calc _ ≤ _ := h1
        _ ≤ Real.sqrt ((ν Set.univ).toReal) * (Real.exp (3 * W * a) * (3 * W * a) ^ (J + 1) / ((J + 1)! : ℝ) *
              (Real.sqrt ((μ Set.univ).toReal) * ‖f‖)) := by gcongr
        _ = _ := by ring

/-- The amplitude operator of a bounded family of wave vectors on the cone `w · w = κ`. -/
theorem snum_boundedWaves_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (μ : Measure E3) [IsFiniteMeasure μ] (a : ℝ) (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w) (W : ℝ) (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (κ : ℂ) (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hS : ∀ f : Lp ℂ 2 μ, S f =ᵐ[ν] fun ω => ∫ y, planeWave (w ω) y * f y ∂μ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ J : ℕ, snum S ((J + 1) * (J + 2)) ≤ C * ρ ^ (J + 1) / ((J + 1)! : ℝ) := by
  by_cases ha : 0 ≤ a
  · let W' : ℝ := max W 1
    have hW'one : 1 ≤ W' := le_max_right W 1
    have hW'nonneg : 0 ≤ W' := le_trans zero_le_one hW'one
    have hW' : ∀ ω i, ‖w ω i‖ ≤ W' := by
      intro ω i
      exact (hW ω i).trans (le_max_left W 1)
    let b : ℝ := 3 * W' * a
    let B : ℝ :=
      Real.exp b *
        Real.sqrt ((μ Set.univ).toReal) *
        Real.sqrt ((ν Set.univ).toReal)
    have hb : 0 ≤ b := by
      dsimp [b]
      positivity
    have hB : 0 ≤ B := by
      dsimp [B]
      positivity
    apply snum_factorial_bound_of_rank_approx S B b hB hb
    intro J
    simpa only [B, b] using
      boundedWaves_rank_approx ν μ a ha hμ w hw W' hW'one hW'
        κ hκ S hS J
  · have hball : Metric.closedBall (0 : E3) a = ∅ := by
      apply Set.ext
      intro y
      constructor
      · intro hy
        exact False.elim
          (ha ((dist_nonneg : 0 ≤ dist y (0 : E3)).trans
            (Metric.mem_closedBall.mp hy)))
      · intro hy
        exact False.elim hy
    have hμ0 : μ Set.univ = 0 := by
      simpa only [hball, Set.compl_empty] using hμ
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro J
    rw [snum_eq_zero_of_measure_univ_eq_zero ν μ hμ0 S
      ((J + 1) * (J + 2))]
    positivity

end MaxwellCapacity
