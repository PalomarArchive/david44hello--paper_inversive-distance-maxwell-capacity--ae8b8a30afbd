/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapBounds
public import MaxwellCapacity.Capacity.CapInfo

/-! The capacity is the supremum of `∑ ln (1 + P_i s_i²)` over all ways to divide the power. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MaxwellCapacity

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The sum of the logarithms is monotone in the singular numbers. -/
private theorem sum_log_mono {n : ℕ} (p s t : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, 0 ≤ s i)
    (hst : ∀ i, s i ≤ t i) :
    ∑ i, Real.log (1 + p i * s i ^ 2) ≤ ∑ i, Real.log (1 + p i * t i ^ 2) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ p i * s i ^ 2 := mul_nonneg (hp i) (sq_nonneg _)
  have h2 : p i * s i ^ 2 ≤ p i * t i ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs i) (hst i) 2) (hp i)
  exact Real.log_le_log (by linarith) (by linarith)

/-- If every factor is at most `s i` and the product is more than `θ ∏ s i`, every factor is at least `θ s i`. -/
private theorem le_of_prod_lt {n : ℕ} (σ s : Fin n → ℝ) (θ : ℝ) (h0 : ∀ i, 0 ≤ σ i) (hle : ∀ i, σ i ≤ s i)
    (hprod : θ * ∏ i, s i < ∏ i, σ i) (i : Fin n) : θ * s i ≤ σ i := by
  by_contra h
  push Not at h
  have h1 : ∏ j ∈ Finset.univ.erase i, σ j ≤ ∏ j ∈ Finset.univ.erase i, s j :=
    Finset.prod_le_prod₀ (fun j _ => h0 j) fun j _ => hle j
  have h2 : 0 ≤ ∏ j ∈ Finset.univ.erase i, s j := Finset.prod_nonneg fun j _ => (h0 j).trans (hle j)
  rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i), ← Finset.mul_prod_erase _ σ (Finset.mem_univ i)] at hprod
  have h3 : σ i * ∏ j ∈ Finset.univ.erase i, σ j ≤ (θ * s i) * ∏ j ∈ Finset.univ.erase i, s j :=
    (mul_le_mul_of_nonneg_left h1 (h0 i)).trans (mul_le_mul_of_nonneg_right h.le h2)
  linarith

/-- One division of the power, up to a factor `θ < 1`, when the singular numbers are positive. -/
private theorem sum_log_theta_le_capacity (K : E →L[ℂ] F) (P : ℝ) (n : ℕ) (hpos : ∀ i : Fin n, 0 < snum K i)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ P) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (∑ i, Real.log (1 + p i * (θ * snum K i) ^ 2)) ≤ capacity K P := by
  letI : MeasurableSpace E := borel E
  let D : Set ℝ := {d | ∃ (v : Fin n → E) (u : Fin n → F),
    Orthonormal ℂ v ∧ Orthonormal ℂ u ∧ d = ‖(frameMatrix K u v).det‖}
  have hD : ∏ i : Fin n, snum K i = sSup D := by
    rw [← Finset.prod_range fun j => snum K j]
    exact prod_snum_eq_frameDet K n
  have hprod : 0 < ∏ i : Fin n, snum K i := Finset.prod_pos fun i _ => hpos i
  have hne : D.Nonempty := by
    by_contra h
    rw [hD, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hprod
    exact lt_irrefl _ hprod
  have hlt : θ * ∏ i : Fin n, snum K i < sSup D := by
    rw [← hD]
    nlinarith
  obtain ⟨d, ⟨v, u, hv, hu, rfl⟩, hd⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨σ, hσ0, hσle, hσdet, -, hinput⟩ := exists_channel_data K n u hu
  have hge := le_of_prod_lt σ (fun i : Fin n => snum K i) θ hσ0 hσle (hd.trans_le (hσdet v hv))
  have hσ : ∀ i, 0 < σ i := fun i => (mul_pos hθ0 (hpos i)).trans_le (hge i)
  obtain ⟨π, hπ, hpower, hinfo⟩ := hinput hσ p hp
  refine (ENNReal.ofReal_le_ofReal
    (sum_log_mono p _ σ hp (fun i => (mul_pos hθ0 (hpos i)).le) hge)).trans (hinfo.trans ?_)
  unfold capacity
  exact le_iSup_of_le n <| le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le π <| le_iSup_of_le hπ <|
    le_iSup_of_le (hpower.trans (ENNReal.ofReal_le_ofReal hsum)) le_rfl

/-- One division of the power, when the singular numbers are positive. -/
private theorem sum_log_le_capacity_of_pos (K : E →L[ℂ] F) (P : ℝ) (n : ℕ) (hpos : ∀ i : Fin n, 0 < snum K i)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ P) :
    ENNReal.ofReal (∑ i, Real.log (1 + p i * snum K i ^ 2)) ≤ capacity K P := by
  have hcont : Continuous fun θ : ℝ => ENNReal.ofReal (∑ i : Fin n, Real.log (1 + p i * (θ * snum K i) ^ 2)) := by
    refine ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => ?_)
    refine Continuous.log (by fun_prop) fun θ => ?_
    have := mul_nonneg (hp i) (sq_nonneg (θ * snum K i))
    linarith
  have hlim : Filter.Tendsto (fun θ : ℝ => ENNReal.ofReal (∑ i : Fin n, Real.log (1 + p i * (θ * snum K i) ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (ENNReal.ofReal (∑ i, Real.log (1 + p i * snum K i ^ 2)))) := by
    have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa only [one_mul] using h
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with θ hθ
  exact sum_log_theta_le_capacity K P n hpos p hp hsum θ hθ.1 hθ.2

/-- One division of the power. Vanishing singular numbers are at the end and do not contribute. -/
private theorem sum_log_le_capacity (K : E →L[ℂ] F) (P : ℝ) (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i ≤ P) :
    ENNReal.ofReal (∑ i, Real.log (1 + p i * snum K i ^ 2)) ≤ capacity K P := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : snum K n = 0
    · rw [Fin.sum_univ_castSucc] at hsum ⊢
      have h1 := ih (fun i => p i.castSucc) (fun i => hp _) (by linarith [hp (Fin.last n)])
      simpa [h] using h1
    · refine sum_log_le_capacity_of_pos K P (n + 1) (fun i => ?_) p hp hsum
      exact ((snum_nonneg K n).lt_of_ne' h).trans_le (snum_antitone K (Nat.lt_succ_iff.mp i.isLt))

end

/-- For a bounded operator between complex Hilbert spaces and a power `P > 0` the capacity is given by the usual formula:
the supremum of `∑ ln (1 + P_i s_i²)` over all ways to divide the power `P`. -/
theorem capacity_eq_power_allocation {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P) :
    capacity K P = ⨆ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i ≤ P),
      ENNReal.ofReal (∑ i, Real.log (1 + p i * snum K i ^ 2)) := by
  apply le_antisymm
  · letI : MeasurableSpace E := borel E
    unfold capacity
    refine iSup_le fun n => iSup_le fun g => iSup_le fun hg => iSup_le fun π => iSup_le fun hπ =>
      iSup_le fun hpower => ?_
    obtain ⟨σ, hσ0, hσle, -, hupper, -⟩ := exists_channel_data K n g hg
    obtain ⟨p, hp, hsum, hinfo⟩ := hupper P π hP.le hπ hpower
    refine (hinfo.trans (ENNReal.ofReal_le_ofReal (sum_log_mono p σ _ hp hσ0 hσle))).trans ?_
    exact le_iSup_of_le n <| le_iSup_of_le p <| le_iSup_of_le hp <| le_iSup_of_le hsum le_rfl
  · exact iSup_le fun n => iSup_le fun p => iSup_le fun hp => iSup_le fun hsum =>
      sum_log_le_capacity K P n p hp hsum

end MaxwellCapacity
