/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Harmonics.AngularMult
public import MaxwellCapacity.SingularNumbers.DiagCore

/-! Two-sided bounds for the moment matrices of two spheres, uniform in the order. -/

@[expose] public section

open MeasureTheory Set Complex Filter
open scoped Nat InnerProductSpace Topology

namespace MaxwellCapacity

/-- The angular weight: `1` for `t < T₀` and `(1 + k²/t²)^{|m|} w(t)` for `t ≥ T₀`. -/
noncomputable def cutWeight (k T₀ : ℝ) (w : ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  if t < T₀ then 1 else (1 + k ^ 2 / t ^ 2) ^ m.natAbs * w t

/-- The entry with row `(m, i')` (radius `b`) and column `(m, i)` (radius `a`) of the moment matrix with distance `d`. -/
noncomputable def momentEntry (a b d : ℝ) (s : ℤ → ℝ → ℝ) (m : ℤ) (i' i : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ((b * t) ^ (i' + m.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ))) *
    ((a * t) ^ (i + m.natAbs) / √((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) * s m t * Real.exp (-(t * d))

/-- `M` has the moment matrix with the weight `s`. -/
def IsMomentOp (a b d : ℝ) (s : ℤ → ℝ → ℝ) (M : HarmSeq →L[ℂ] HarmSeq) : Prop :=
  ∀ (m m' : ℤ) (i i' : ℕ), ⟪harmUnit m' i', M (harmUnit m i)⟫_ℂ = if m' = m then (momentEntry a b d s m i' i : ℂ) else 0

private theorem inner_harmUnit_eq
    (m : ℤ) (i : ℕ) (x : HarmSeq) :
    ⟪harmUnit m i, x⟫_ℂ = x (m, i) := by
  simpa [harmUnit] using
    (lp.inner_single_left (𝕜 := ℂ) (m, i) (1 : ℂ) x)

private theorem harmSeq_map_ext
    (T S : HarmSeq →L[ℂ] HarmSeq)
    (h : ∀ (m : ℤ) (i : ℕ), T (harmUnit m i) = S (harmUnit m i)) :
    T = S := by
  have hsingle (z : ℤ × ℕ) (c : ℂ) :
      lp.single 2 z c = c • harmUnit z.1 z.2 := by
    simpa only [lp.singleContinuousLinearMap_apply, smul_eq_mul, mul_one,
      harmUnit] using
      (lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℕ => ℂ) 2 z).map_smul
        c (1 : ℂ)
  have hsingle_image (z : ℤ × ℕ) (c : ℂ) :
      T (lp.single 2 z c) = S (lp.single 2 z c) := by
    simp only [hsingle, map_smul, h]
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro z
  apply ContinuousLinearMap.ext
  intro c
  change T (lp.single 2 z c) = S (lp.single 2 z c)
  exact hsingle_image z c

private theorem momentOp_unique
    {a b d : ℝ} {s : ℤ → ℝ → ℝ}
    {M N : HarmSeq →L[ℂ] HarmSeq}
    (hM : IsMomentOp a b d s M) (hN : IsMomentOp a b d s N) :
    M = N := by
  apply harmSeq_map_ext M N
  intro m i
  apply lp.ext
  funext z
  rcases z with ⟨m', i'⟩
  have hentry :
      ⟪harmUnit m' i', M (harmUnit m i)⟫_ℂ =
        ⟪harmUnit m' i', N (harmUnit m i)⟫_ℂ :=
    (hM m m' i i').trans (hN m m' i i').symm
  simpa only [inner_harmUnit_eq] using hentry

/-- An order-dependent scalar can be pulled out of a moment entry. -/
private theorem momentEntry_order_scale
    (a b d : ℝ) (r : ℤ → ℝ) (s : ℤ → ℝ → ℝ)
    (m : ℤ) (i' i : ℕ) :
    momentEntry a b d (fun m t => r m * s m t) m i' i =
      r m * momentEntry a b d s m i' i := by
  unfold momentEntry
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  ring

/-- Undo damping that is constant on each angular order. -/
private theorem momentEntry_remove_damping
    (a b d δ : ℝ) (s : ℤ → ℝ → ℝ)
    (m : ℤ) (i' i : ℕ) :
    momentEntry a b d s m i' i =
      Real.exp (δ * (m.natAbs : ℝ)) *
        momentEntry a b d
          (fun m t => Real.exp (-(δ * (m.natAbs : ℝ))) * s m t)
          m i' i := by
  have hscale :=
    momentEntry_order_scale a b d
      (fun m => Real.exp (-(δ * (m.natAbs : ℝ)))) s m i' i
  rw [hscale, ← mul_assoc, ← Real.exp_add]
  simp

/-- The residual factor after moving an order weight into a degree diagonal. -/
private theorem exp_order_shift_degree
    (θ δ : ℝ) (m : ℤ) (i : ℕ) :
    Real.exp (δ * (m.natAbs : ℝ)) *
        Real.exp (-(θ * ((i + m.natAbs : ℕ) : ℝ))) =
      Real.exp (-(δ * (i : ℝ))) *
        Real.exp (-((θ - δ) * ((i + m.natAbs : ℕ) : ℝ))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem measurable_cutWeight
    (k T₀ : ℝ) (w : ℝ → ℝ) (hw : Measurable w) (m : ℤ) :
    Measurable (cutWeight k T₀ w m) := by
  unfold cutWeight
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
  · exact measurable_const
  · fun_prop

private theorem cut_factor_le_exp
    (k T₀ t : ℝ) (hT : 0 < T₀) (ht : T₀ ≤ t) (n : ℕ) :
    (1 + k ^ 2 / t ^ 2) ^ n ≤
      Real.exp (k ^ 2 / T₀ ^ 2 * (n : ℝ)) := by
  have hsq : T₀ ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ t + T₀ by linarith)]
  have hquot : k ^ 2 / t ^ 2 ≤ k ^ 2 / T₀ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg k) (by positivity) hsq
  have hbase :
      1 + k ^ 2 / t ^ 2 ≤ Real.exp (k ^ 2 / T₀ ^ 2) := by
    linarith [Real.add_one_le_exp (k ^ 2 / T₀ ^ 2)]
  have hbase0 : 0 ≤ 1 + k ^ 2 / t ^ 2 := by positivity
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        (1 + k ^ 2 / t ^ 2) ^ (n + 1) =
            (1 + k ^ 2 / t ^ 2) ^ n * (1 + k ^ 2 / t ^ 2) :=
          pow_succ _ _
        _ ≤ Real.exp (k ^ 2 / T₀ ^ 2 * (n : ℝ)) *
            Real.exp (k ^ 2 / T₀ ^ 2) :=
          mul_le_mul ih hbase hbase0 (Real.exp_pos _).le
        _ = Real.exp (k ^ 2 / T₀ ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]

private theorem abs_cutWeight_le_exp
    (k T₀ C : ℝ) (hT : 0 < T₀) (hC : 1 ≤ C)
    (w : ℝ → ℝ) (hwC : ∀ t, T₀ ≤ t → |w t| ≤ C)
    (m : ℤ) (t : ℝ) :
    |cutWeight k T₀ w m t| ≤
      C * Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) := by
  have hC0 : 0 ≤ C := by linarith
  by_cases ht : t < T₀
  · rw [cutWeight, if_pos ht, abs_one]
    have hx : 0 ≤ k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ) := by
      positivity
    have he : 1 ≤ Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) := by
      linarith [Real.add_one_le_exp
        (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))]
    calc
      1 ≤ C := hC
      _ = C * 1 := by ring
      _ ≤ C * Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_left he hC0
  · have ht' : T₀ ≤ t := le_of_not_gt ht
    have hfac0 : 0 ≤ (1 + k ^ 2 / t ^ 2) ^ m.natAbs := by
      positivity
    rw [cutWeight, if_neg ht, abs_mul, abs_of_nonneg hfac0]
    calc
      (1 + k ^ 2 / t ^ 2) ^ m.natAbs * |w t| ≤
          Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) * C :=
        mul_le_mul (cut_factor_le_exp k T₀ t hT ht' m.natAbs)
          (hwC t ht') (abs_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) :=
        mul_comm _ _

private theorem abs_damped_cutWeight_le
    (k T₀ C : ℝ) (hT : 0 < T₀) (hC : 1 ≤ C)
    (w : ℝ → ℝ) (hwC : ∀ t, T₀ ≤ t → |w t| ≤ C)
    (m : ℤ) (t : ℝ) :
    |Real.exp (-(k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) *
        cutWeight k T₀ w m t| ≤ C := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) *
        |cutWeight k T₀ w m t| ≤
      Real.exp (-(k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) *
        (C * Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (abs_cutWeight_le_exp k T₀ C hT hC w hwC m t)
        (Real.exp_pos _).le
    _ = C *
        (Real.exp (-(k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) *
          Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) := by
      ring
    _ = C := by
      rw [← Real.exp_add]
      simp

private theorem cutWeight_lower
    (k T₀ c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (w : ℝ → ℝ) (hwc : ∀ t, T₀ ≤ t → c ≤ w t)
    (m : ℤ) (t : ℝ) :
    c ≤ cutWeight k T₀ w m t := by
  by_cases ht : t < T₀
  · simpa only [cutWeight, if_pos ht] using hc1
  · have ht' : T₀ ≤ t := le_of_not_gt ht
    have hbase : 1 ≤ 1 + k ^ 2 / t ^ 2 := by
      have hq : 0 ≤ k ^ 2 / t ^ 2 := by positivity
      linarith
    have hpow : 1 ≤ (1 + k ^ 2 / t ^ 2) ^ m.natAbs := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase m.natAbs)
    rw [cutWeight, if_neg ht]
    calc
      c ≤ w t := hwc t ht'
      _ = 1 * w t := by ring
      _ ≤ (1 + k ^ 2 / t ^ 2) ^ m.natAbs * w t :=
        mul_le_mul_of_nonneg_right hpow (hc.trans (hwc t ht'))

private theorem momentEntry_eq_integral_modes
    (a b d θa θb : ℝ)
    (hdist : a * Real.cosh θa + b * Real.cosh θb = d)
    (s : ℤ → ℝ → ℝ) (m : ℤ) (i' i : ℕ) :
    momentEntry a b d s m i' i =
      ∫ t in Ioi (0 : ℝ),
        modeFun b θb m.natAbs i' t *
          modeFun a θa m.natAbs i t * s m t := by
  unfold momentEntry modeFun
  apply integral_congr_ae
  filter_upwards [] with t
  have hexp :
      Real.exp (-(t * d)) =
        Real.exp (-(t * (b * Real.cosh θb))) *
          Real.exp (-(t * (a * Real.cosh θa))) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hdist]
    ring
  rw [hexp]
  ring

private theorem exists_harm_degree_enumeration :
    ∃ e : ℕ ≃ (ℤ × ℕ),
      ∀ n : ℕ, (e n).2 + (e n).1.natAbs = Nat.sqrt n := by
  obtain ⟨e, he⟩ := exists_degree_enumeration 1 (by decide)
  let forget : (Fin 1 × ℤ × ℕ) ≃ (ℤ × ℕ) :=
    { toFun := fun z => z.2
      invFun := fun z => (0, z)
      left_inv := by
        rintro ⟨j, z⟩
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      right_inv := by
        intro z
        rfl }
  refine ⟨e.trans forget, ?_⟩
  intro n
  change (e n).2.2 + (e n).2.1.natAbs = Nat.sqrt n
  simpa only [Nat.div_one] using he n

private theorem exists_order_split
    (θa θb δ : ℝ) (hθa : 0 < θa) (hθb : 0 < θb)
    (hδ0 : 0 ≤ δ) (hδ : δ < θa + θb) :
    ∃ δa δb : ℝ,
      0 ≤ δa ∧ 0 ≤ δb ∧ δa < θa ∧ δb < θb ∧ δa + δb = δ := by
  have hh : 0 < θa + θb := by linarith
  refine ⟨δ * θa / (θa + θb), δ * θb / (θa + θb),
    by positivity, by positivity, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hh).2
    nlinarith [mul_lt_mul_of_pos_right hδ hθa]
  · apply (div_lt_iff₀ hh).2
    nlinarith [mul_lt_mul_of_pos_right hδ hθb]
  · rw [← add_div]
    apply (div_eq_iff (ne_of_gt hh)).2
    ring

/-- The supplied lifted factorization already supplies every positive degree diagonal. -/
private theorem exists_harm_degree_diagonal
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ D : HarmSeq →L[ℂ] HarmSeq,
      ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
        D x (m, i) =
          (Real.exp (-(τ * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
            x (m, i) := by
  obtain ⟨O, hO⟩ :=
    lifted_factorization (Real.sinh τ) (Real.sinh_pos_iff.mpr hτ)
  obtain ⟨V, Q, hQ, hV, hmode⟩ :=
    hO 1 τ (by norm_num) hτ (by simp)
  refine ⟨Q, ?_⟩
  intro x m i
  simpa only [Nat.cast_add] using hQ x m i

/-- Coordinate multiplication by coefficients of norm at most one is bounded on `HarmSeq`. -/
private theorem exists_harm_coordinate_contraction
    (r : (ℤ × ℕ) → ℂ) (hr : ∀ z, ‖r z‖ ≤ 1) :
    ∃ R : HarmSeq →L[ℂ] HarmSeq,
      ∀ (x : HarmSeq) (z : ℤ × ℕ), R x z = r z * x z := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hpoint (x : HarmSeq) (z : ℤ × ℕ) :
      ‖r z * x z‖ ≤ ‖x z‖ := by
    calc
      ‖r z * x z‖ = ‖r z‖ * ‖x z‖ := norm_mul _ _
      _ ≤ 1 * ‖x z‖ :=
        mul_le_mul_of_nonneg_right (hr z) (norm_nonneg _)
      _ = ‖x z‖ := one_mul _
  have hmem (x : HarmSeq) :
      Memℓp (fun z : ℤ × ℕ => r z * x z) (2 : ENNReal) := by
    apply memℓp_gen
    refine Summable.of_nonneg_of_le
      (fun z => Real.rpow_nonneg (norm_nonneg _) _) ?_
      ((memℓp_gen_iff hp).mp x.property)
    intro z
    exact Real.rpow_le_rpow (norm_nonneg _) (hpoint x z) hp.le
  let L : HarmSeq →ₗ[ℂ] HarmSeq :=
    { toFun := fun x => ⟨fun z => r z * x z, hmem x⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext z
        change r z * (x z + y z) = r z * x z + r z * y z
        ring
      map_smul' := by
        intro c x
        apply lp.ext
        funext z
        change r z * (c * x z) = c * (r z * x z)
        ring }
  have hL (x : HarmSeq) : ‖L x‖ ≤ ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow hp (L x), lp.norm_eq_tsum_rpow hp x]
    apply Real.rpow_le_rpow
    · exact tsum_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
    · refine Summable.tsum_le_tsum ?_ ?_ ?_
      · intro z
        apply Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
        change ‖r z * x z‖ ≤ ‖x z‖
        exact hpoint x z
      · exact (memℓp_gen_iff hp).mp (L x).property
      · exact (memℓp_gen_iff hp).mp x.property
    · positivity
  let R : HarmSeq →L[ℂ] HarmSeq :=
    L.mkContinuous 1 (fun x => by simpa only [one_mul] using hL x)
  refine ⟨R, ?_⟩
  intro x z
  rfl

/-- The bounded residual diagonal has entries `exp (-δ i)`. -/
private theorem exists_harm_order_residual
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ R : HarmSeq →L[ℂ] HarmSeq,
      ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
        R x (m, i) =
          (Real.exp (-(δ * (i : ℝ))) : ℂ) * x (m, i) := by
  have hr (z : ℤ × ℕ) :
      ‖(Real.exp (-(δ * (z.2 : ℝ))) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-(δ * (z.2 : ℝ))) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr
          (neg_nonpos.mpr (mul_nonneg hδ (Nat.cast_nonneg _)))
      _ = 1 := Real.exp_zero
  obtain ⟨R, hR⟩ :=
    exists_harm_coordinate_contraction
      (fun z => (Real.exp (-(δ * (z.2 : ℝ))) : ℂ)) hr
  refine ⟨R, ?_⟩
  intro x m i
  exact hR x (m, i)

/-- On one order, the residual and the slower degree diagonal recover the shifted original. -/
private theorem residual_degree_diagonal_on_order
    (θ δ : ℝ) (Q D R : HarmSeq →L[ℂ] HarmSeq)
    (hQ : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      Q x (m, i) =
        (Real.exp (-(θ * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
          x (m, i))
    (hD : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      D x (m, i) =
        (Real.exp (-((θ - δ) * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
          x (m, i))
    (hR : ∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
      R x (m, i) =
        (Real.exp (-(δ * (i : ℝ))) : ℂ) * x (m, i))
    (m : ℤ) (x : HarmSeq)
    (hx : ∀ (m' : ℤ) (i' : ℕ), m' ≠ m → x (m', i') = 0) :
    R (D x) =
      (Real.exp (δ * (m.natAbs : ℝ)) : ℂ) • Q x := by
  apply lp.ext
  funext z
  rcases z with ⟨m', i'⟩
  change
    R (D x) (m', i') =
      (Real.exp (δ * (m.natAbs : ℝ)) : ℂ) * Q x (m', i')
  rw [hR, hD, hQ]
  by_cases hmm : m' = m
  · subst m'
    simpa only [Complex.ofReal_mul, mul_assoc] using
      congrArg (fun r : ℝ => (r : ℂ) * x (m, i'))
        (exp_order_shift_degree θ δ m i').symm
  · simp only [hx m' i' hmm, mul_zero]

/-- A coordinate diagonal acts diagonally on the standard basis. -/
private theorem harm_diagonal_unit
    (T : HarmSeq →L[ℂ] HarmSeq) (r : (ℤ × ℕ) → ℝ)
    (hT : ∀ (x : HarmSeq) (z : ℤ × ℕ),
      T x z = (r z : ℂ) * x z)
    (m : ℤ) (i : ℕ) :
    T (harmUnit m i) = (r (m, i) : ℂ) • harmUnit m i := by
  classical
  apply lp.ext
  funext z
  change T (harmUnit m i) z =
    (r (m, i) : ℂ) * harmUnit m i z
  rw [hT]
  change
    (r z : ℂ) * (Pi.single (m, i) (1 : ℂ) : (ℤ × ℕ) → ℂ) z =
      (r (m, i) : ℂ) * (Pi.single (m, i) (1 : ℂ) : (ℤ × ℕ) → ℂ) z
  by_cases hz : (m, i) = z
  · subst z
    rfl
  · simp [Pi.single_apply, hz, Ne.symm hz]

/-- A bounded real coordinate diagonal can be moved across an inner product. -/
private theorem inner_harm_real_diagonal
    (T : HarmSeq →L[ℂ] HarmSeq) (r : (ℤ × ℕ) → ℝ)
    (hT : ∀ (x : HarmSeq) (z : ℤ × ℕ),
      T x z = (r z : ℂ) * x z)
    (x y : HarmSeq) :
    ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ := by
  have hadj (v : HarmSeq) :
      ContinuousLinearMap.adjoint T v = T v := by
    apply lp.ext
    funext z
    change (ContinuousLinearMap.adjoint T v) z = (T v) z
    calc
      (ContinuousLinearMap.adjoint T v) z =
          ⟪harmUnit z.1 z.2, ContinuousLinearMap.adjoint T v⟫_ℂ :=
        (inner_harmUnit_eq z.1 z.2 _).symm
      _ = ⟪T (harmUnit z.1 z.2), v⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪(r z : ℂ) • harmUnit z.1 z.2, v⟫_ℂ := by
        rw [harm_diagonal_unit T r hT]
      _ = (r z : ℂ) * v z := by
        simp [inner_smul_left, inner_harmUnit_eq]
      _ = T v z := (hT v z).symm
  calc
    ⟪x, T y⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint T x, y⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪T x, y⟫_ℂ := by rw [hadj]

private theorem inner_harm_equiv_symm
    (V : HarmSeq ≃ₗᵢ[ℂ] HarmSeq) (x y : HarmSeq) :
    ⟪x, V.symm y⟫_ℂ = ⟪V x, y⟫_ℂ := by
  simpa using (V.inner_map_map x (V.symm y)).symm

/-- The integral of an integer angular character over one period. -/
private theorem integral_angular_character (q : ℤ) :
    (∫ α in Ioc (0 : ℝ) (2 * Real.pi),
      cexp (I * (q : ℂ) * (α : ℂ))) =
      if q = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hq : q = 0
  · subst q
    simp
  · have hqC : (q : ℂ) ≠ 0 := by
      exact_mod_cast hq
    have hexp :
        cexp (I * (q : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      calc
        _ = cexp ((q : ℂ) * (2 * (Real.pi : ℂ) * I)) := by
          congr 1
          push_cast
          ring
        _ = 1 := Complex.exp_int_mul_two_pi_mul_I q
    rw [if_neg hq,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hqC),
      hexp]
    simp

/--
The purely angular integration step, independent of the moment functions
and of the multiplier construction.
-/
private theorem inner_angular_separated
    (m m' : ℤ) (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (F G : Lp ℂ 2 ampMeasure)
    (hF : F =ᵐ[ampMeasure]
      fun p => (f p.1 : ℂ) * cexp (I * m * p.2))
    (hG : G =ᵐ[ampMeasure]
      fun p => (g p.1 : ℂ) * cexp (I * m' * p.2)) :
    ⟪G, F⟫_ℂ =
      if m' = m then
        ((2 * Real.pi *
          ∫ t in Ioi (0 : ℝ), g t * f t : ℝ) : ℂ)
      else 0 := by
  have hpoint (p : ℝ × ℝ) :
      ⟪(g p.1 : ℂ) * cexp (I * m' * p.2),
        (f p.1 : ℂ) * cexp (I * m * p.2)⟫_ℂ =
        ((g p.1 * f p.1 : ℝ) : ℂ) *
          cexp (I * ((m - m' : ℤ) : ℂ) * p.2) := by
    calc
      _ = ((g p.1 * f p.1 : ℝ) : ℂ) *
          (cexp (-(I * (m' : ℂ) * (p.2 : ℂ))) *
            cexp (I * (m : ℂ) * (p.2 : ℂ))) := by
        simp only [RCLike.inner_apply, map_mul, ← Complex.exp_conj,
          Complex.conj_ofReal, Complex.conj_I, map_intCast,
          Complex.ofReal_mul, neg_mul]
        ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  have hprod :
      ⟪G, F⟫_ℂ =
        (∫ t in Ioi (0 : ℝ), ((g t * f t : ℝ) : ℂ)) *
          (∫ α in Ioc (0 : ℝ) (2 * Real.pi),
            cexp (I * ((m - m' : ℤ) : ℂ) * α)) := by
    rw [L2.inner_def]
    calc
      (∫ p, ⟪G p, F p⟫_ℂ ∂ampMeasure) =
          ∫ p, ((g p.1 * f p.1 : ℝ) : ℂ) *
            cexp (I * ((m - m' : ℤ) : ℂ) * p.2) ∂ampMeasure := by
        apply integral_congr_ae
        filter_upwards [hF, hG] with p hpF hpG
        rw [hpF, hpG]
        exact hpoint p
      _ = _ := by
        simpa only [ampMeasure] using
          (integral_prod_mul
            (μ := volume.restrict (Ioi (0 : ℝ)))
            (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
            (fun t : ℝ => ((g t * f t : ℝ) : ℂ))
            (fun α : ℝ => cexp (I * ((m - m' : ℤ) : ℂ) * α)))
  rw [hprod, integral_angular_character]
  by_cases hmm : m' = m
  · subst m'
    simp only [sub_self, if_pos rfl]
    rw [integral_complex_ofReal]
    push_cast
    ring
  · have hdiff : m - m' ≠ 0 := sub_ne_zero.mpr (Ne.symm hmm)
    simp only [if_neg hmm, if_neg hdiff, mul_zero]

/--
The remaining integration step: angular orthogonality and the radial
product formula identify the matrix coefficients of a bounded multiplier.
-/
private theorem angular_mode_pairing
    (a b d θa θb C : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hdist : a * Real.cosh θa + b * Real.cosh θb = d)
    (s : ℤ → ℝ → ℝ) (hs : ∀ m, Measurable (s m))
    (hC0 : 0 ≤ C) (hsC : ∀ m t, 0 < t → |s m t| ≤ C)
    (W : Lp ℂ 2 ampMeasure →L[ℂ] Lp ℂ 2 ampMeasure)
    (hWmode :
      ∀ (m : ℤ) (g : ℝ → ℂ) (F : Lp ℂ 2 ampMeasure),
        Measurable g →
        F =ᵐ[ampMeasure] (fun p => g p.1 * cexp (I * m * p.2)) →
        W F =ᵐ[ampMeasure]
          fun p => (s m p.1 : ℂ) * g p.1 * cexp (I * m * p.2))
    (Fa Fb : ℤ → ℕ → Lp ℂ 2 ampMeasure)
    (hFa : ∀ (m : ℤ) (i : ℕ), Fa m i =ᵐ[ampMeasure]
      fun p =>
        ((√(a * Real.exp θa) * modeFun a θa m.natAbs i p.1 /
          √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2))
    (hFb : ∀ (m : ℤ) (i : ℕ), Fb m i =ᵐ[ampMeasure]
      fun p =>
        ((√(b * Real.exp θb) * modeFun b θb m.natAbs i p.1 /
          √(2 * Real.pi) : ℝ) : ℂ) * cexp (I * m * p.2))
    (m m' : ℤ) (i i' : ℕ) :
    ⟪Fb m' i', W (Fa m i)⟫_ℂ =
      if m' = m then
        ((√(a * Real.exp θa) * √(b * Real.exp θb) *
          momentEntry a b d s m i' i : ℝ) : ℂ)
      else 0 := by
  let f : ℝ → ℝ := fun t =>
    √(a * Real.exp θa) * modeFun a θa m.natAbs i t /
      √(2 * Real.pi)
  let g : ℝ → ℝ := fun t =>
    √(b * Real.exp θb) * modeFun b θb m'.natAbs i' t /
      √(2 * Real.pi)
  have hf : Measurable f := by
    dsimp only [f, modeFun]
    fun_prop
  have hg : Measurable g := by
    dsimp only [g, modeFun]
    fun_prop
  have hWFa : W (Fa m i) =ᵐ[ampMeasure]
      fun p => ((s m p.1 * f p.1 : ℝ) : ℂ) *
        cexp (I * m * p.2) := by
    have h := hWmode m (fun t => (f t : ℂ)) (Fa m i)
      (by fun_prop) (hFa m i)
    simpa only [Complex.ofReal_mul] using h
  have hinner := inner_angular_separated m m'
    (fun t => s m t * f t) g ((hs m).mul hf) hg
    (W (Fa m i)) (Fb m' i') hWFa (hFb m' i')
  rw [hinner]
  by_cases hmm : m' = m
  · subst m'
    simp only [if_pos rfl]
    apply congrArg (fun r : ℝ => (r : ℂ))
    have hnorm : √(2 * Real.pi) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have hradial :
        (∫ t in Ioi (0 : ℝ), g t * (s m t * f t)) =
          (√(a * Real.exp θa) * √(b * Real.exp θb) /
            (√(2 * Real.pi)) ^ 2) *
              momentEntry a b d s m i' i := by
      rw [momentEntry_eq_integral_modes a b d θa θb hdist s m i' i,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp only [f, g]
      field_simp [hnorm] <;> ring
    rw [hradial,
      Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) * Real.pi)]
    field_simp [Real.pi_ne_zero] <;> ring
  · simp only [if_neg hmm]

/--
Construct one factorized operator with the prescribed entries.
Uniqueness of a bounded operator with these entries is handled separately.
-/
private theorem exists_diagonal_moment_model
    (k T₀ a b d C : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : a + b < d) (hT : 0 < T₀) (hC : 1 ≤ C)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwC : ∀ t, T₀ ≤ t → |w t| ≤ C)
    (hk : k ^ 2 / T₀ ^ 2 < inversiveDist a b d) :
    ∃ τa τb : ℝ,
      0 < τa ∧ 0 < τb ∧
      τa + τb = inversiveDist a b d - k ^ 2 / T₀ ^ 2 ∧
      ∃ (Da Db P Ba Bb : HarmSeq →L[ℂ] HarmSeq),
        (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
          Da x (m, i) =
            (Real.exp (-(τa * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
              x (m, i)) ∧
        (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
          Db x (m, i) =
            (Real.exp (-(τb * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
              x (m, i)) ∧
        IsMomentOp a b d (cutWeight k T₀ w)
          (Bb ∘L Db ∘L P ∘L Da ∘L Ba) := by
  obtain ⟨θa, θb, hθa, hθb, hdist, hradius, hsum⟩ :=
    exists_radical_plane a b d ha hb hd
  have hδ0 : 0 ≤ k ^ 2 / T₀ ^ 2 := by positivity
  have hδ : k ^ 2 / T₀ ^ 2 < θa + θb := by
    simpa only [hsum] using hk
  obtain ⟨δa, δb, hδa0, hδb0, hδa, hδb, hδsum⟩ :=
    exists_order_split θa θb (k ^ 2 / T₀ ^ 2) hθa hθb hδ0 hδ
  refine ⟨θa - δa, θb - δb, sub_pos.mpr hδa,
    sub_pos.mpr hδb, ?_, ?_⟩
  · linarith
  · let s : ℤ → ℝ → ℝ := fun m t =>
      Real.exp (-(k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ))) *
        cutWeight k T₀ w m t
    have hs (m : ℤ) : Measurable (s m) := by
      exact measurable_const.mul (measurable_cutWeight k T₀ w hw m)
    have hsC : ∀ m t, 0 < t → |s m t| ≤ C := by
      intro m t ht
      exact abs_damped_cutWeight_le k T₀ C hT hC w hwC m t
    obtain ⟨W, hW, hWmode⟩ :=
      exists_angular_multiplier s hs C (by linarith) hsC
    have hc0 : 0 < a * Real.sinh θa :=
      mul_pos ha (Real.sinh_pos_iff.mpr hθa)
    obtain ⟨O, hOorder, hO⟩ :=
      lifted_factorization_order (a * Real.sinh θa) hc0
    obtain ⟨Va, Qa, hQa, hVa, hmodea⟩ :=
      hO a θa ha hθa rfl
    obtain ⟨Vb, Qb, hQb, hVb, hmodeb⟩ :=
      hO b θb hb hθb hradius.symm
    obtain ⟨Da, hDa⟩ :=
      exists_harm_degree_diagonal (θa - δa) (sub_pos.mpr hδa)
    obtain ⟨Db, hDb⟩ :=
      exists_harm_degree_diagonal (θb - δb) (sub_pos.mpr hδb)
    suffices hmiddle :
        ∃ P : HarmSeq →L[ℂ] HarmSeq,
          ∀ (m m' : ℤ) (i i' : ℕ),
            ⟪harmUnit m' i',
              (Vb.symm.toLinearIsometry.toContinuousLinearMap ∘L
                Db ∘L P ∘L Da ∘L
                  Va.toLinearIsometry.toContinuousLinearMap)
                (harmUnit m i)⟫_ℂ =
              if m' = m then
                (Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) : ℂ) *
                  (momentEntry a b d s m i' i : ℂ)
              else 0 by
      obtain ⟨P, hP⟩ := hmiddle
      refine ⟨Da, Db, P,
        Va.toLinearIsometry.toContinuousLinearMap,
        Vb.symm.toLinearIsometry.toContinuousLinearMap,
        hDa, hDb, ?_⟩
      intro m m' i i'
      rw [hP m m' i i']
      split_ifs with hmm
      · have hscale :
            momentEntry a b d (cutWeight k T₀ w) m i' i =
              Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) *
                momentEntry a b d s m i' i :=
          momentEntry_remove_damping a b d (k ^ 2 / T₀ ^ 2)
            (cutWeight k T₀ w) m i' i
        simpa only [Complex.ofReal_mul] using
          congrArg (fun r : ℝ => (r : ℂ)) hscale.symm
      · rfl
    obtain ⟨Ra, hRa⟩ := exists_harm_order_residual δa hδa0
    obtain ⟨Rb, hRb⟩ := exists_harm_order_residual δb hδb0
    let κ : ℝ :=
      √(a * Real.exp θa) * √(b * Real.exp θb)
    have hκ : 0 < κ := by
      dsimp only [κ]
      exact mul_pos
        (Real.sqrt_pos.2 (mul_pos ha (Real.exp_pos _)))
        (Real.sqrt_pos.2 (mul_pos hb (Real.exp_pos _)))
    have hκinv : ((κ⁻¹ : ℝ) : ℂ) * (κ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hκ)]
      rfl
    have hδexp (m : ℤ) :
        Real.exp (δa * (m.natAbs : ℝ)) *
            Real.exp (δb * (m.natAbs : ℝ)) =
          Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) := by
      rw [← Real.exp_add, ← add_mul, hδsum]
    have hδexpC (m : ℤ) :
        (Real.exp (δb * (m.natAbs : ℝ)) : ℂ) *
            (Real.exp (δa * (m.natAbs : ℝ)) : ℂ) =
          (Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) : ℂ) := by
      rw [mul_comm]
      exact_mod_cast hδexp m
    have hDb_inner (x y : HarmSeq) :
        ⟪x, Db y⟫_ℂ = ⟪Db x, y⟫_ℂ := by
      exact inner_harm_real_diagonal Db
        (fun z =>
          Real.exp (-((θb - δb) * ((z.2 + z.1.natAbs : ℕ) : ℝ))))
        (by
          rintro v ⟨m, i⟩
          exact hDb v m i) x y
    have hRb_inner (x y : HarmSeq) :
        ⟪x, Rb y⟫_ℂ = ⟪Rb x, y⟫_ℂ := by
      exact inner_harm_real_diagonal Rb
        (fun z => Real.exp (-(δb * (z.2 : ℝ))))
        (by
          rintro v ⟨m, i⟩
          exact hRb v m i) x y
    let P : HarmSeq →L[ℂ] HarmSeq :=
      ((κ⁻¹ : ℝ) : ℂ) •
        (Rb ∘L ContinuousLinearMap.adjoint O.toContinuousLinearMap ∘L
          W ∘L O.toContinuousLinearMap ∘L Ra)
    refine ⟨P, ?_⟩
    intro m m' i i'
    have hshift_a :
        Ra (Da (Va (harmUnit m i))) =
          (Real.exp (δa * (m.natAbs : ℝ)) : ℂ) •
            Qa (Va (harmUnit m i)) := by
      exact residual_degree_diagonal_on_order θa δa Qa Da Ra
        (by
          intro x m i
          simpa only [Nat.cast_add] using hQa x m i)
        hDa hRa m (Va (harmUnit m i))
        (fun m'' i'' hmm => hVa m i m'' i'' hmm)
    have hshift_b :
        Rb (Db (Vb (harmUnit m' i'))) =
          (Real.exp (δb * (m'.natAbs : ℝ)) : ℂ) •
            Qb (Vb (harmUnit m' i')) := by
      exact residual_degree_diagonal_on_order θb δb Qb Db Rb
        (by
          intro x m i
          simpa only [Nat.cast_add] using hQb x m i)
        hDb hRb m' (Vb (harmUnit m' i'))
        (fun m'' i'' hmm => hVb m' i' m'' i'' hmm)
    have hpair :
        ⟪O (Qb (Vb (harmUnit m' i'))),
          W (O (Qa (Va (harmUnit m i))))⟫_ℂ =
          if m' = m then
            (κ : ℂ) * (momentEntry a b d s m i' i : ℂ)
          else 0 := by
      simpa only [κ, Complex.ofReal_mul] using
        angular_mode_pairing a b d θa θb C ha hb hdist s hs
          (by linarith) hsC W hWmode
          (fun m i => O (Qa (Va (harmUnit m i))))
          (fun m i => O (Qb (Vb (harmUnit m i))))
          hmodea hmodeb m m' i i'
    have hreduce :
        ⟪harmUnit m' i',
          (Vb.symm.toLinearIsometry.toContinuousLinearMap ∘L
            Db ∘L P ∘L Da ∘L
              Va.toLinearIsometry.toContinuousLinearMap)
            (harmUnit m i)⟫_ℂ =
          ((κ⁻¹ : ℝ) : ℂ) *
            ((Real.exp (δb * (m'.natAbs : ℝ)) : ℂ) *
              (Real.exp (δa * (m.natAbs : ℝ)) : ℂ) *
                ⟪O (Qb (Vb (harmUnit m' i'))),
                  W (O (Qa (Va (harmUnit m i))))⟫_ℂ) := by
      change
        ⟪harmUnit m' i',
          Vb.symm (Db (P (Da (Va (harmUnit m i)))))⟫_ℂ = _
      rw [inner_harm_equiv_symm, hDb_inner]
      change
        ⟪Db (Vb (harmUnit m' i')),
          ((κ⁻¹ : ℝ) : ℂ) •
            Rb (ContinuousLinearMap.adjoint O.toContinuousLinearMap
              (W (O (Ra (Da (Va (harmUnit m i)))))))⟫_ℂ = _
      rw [inner_smul_right, hRb_inner,
        ContinuousLinearMap.adjoint_inner_right]
      rw [hshift_a, hshift_b]
      simp only [map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      ring <;> rfl
    rw [hreduce]
    by_cases hmm : m' = m
    · subst m'
      simp only [eq_self_iff_true, ite_true] at hpair ⊢
      rw [hpair]
      calc
        _ = (((κ⁻¹ : ℝ) : ℂ) * (κ : ℂ)) *
            (((Real.exp (δb * (m.natAbs : ℝ)) : ℂ) *
              (Real.exp (δa * (m.natAbs : ℝ)) : ℂ)) *
                (momentEntry a b d s m i' i : ℂ)) := by
          ring
        _ = _ := by rw [hκinv, one_mul, hδexpC]
    · rw [hpair]
      simp only [if_neg hmm, mul_zero]

/--
The remaining analytic bridge for the upper bound and existence:
identify the moment matrix with one bounded factorization whose two
diagonals have the required combined degree decay.
-/
private theorem exists_diagonal_moment_factorization
    (k T₀ a b d C : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : a + b < d) (hT : 0 < T₀) (hC : 1 ≤ C)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwC : ∀ t, T₀ ≤ t → |w t| ≤ C)
    (hk : k ^ 2 / T₀ ^ 2 < inversiveDist a b d) :
    ∃ τa τb : ℝ,
      0 < τa ∧ 0 < τb ∧
      τa + τb = inversiveDist a b d - k ^ 2 / T₀ ^ 2 ∧
      ∃ (Da Db P Ba Bb : HarmSeq →L[ℂ] HarmSeq),
        (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
          Da x (m, i) =
            (Real.exp (-(τa * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
              x (m, i)) ∧
        (∀ (x : HarmSeq) (m : ℤ) (i : ℕ),
          Db x (m, i) =
            (Real.exp (-(τb * ((i + m.natAbs : ℕ) : ℝ))) : ℂ) *
              x (m, i)) ∧
        (∀ M : HarmSeq →L[ℂ] HarmSeq,
          IsMomentOp a b d (cutWeight k T₀ w) M ↔
            M = Bb ∘L Db ∘L P ∘L Da ∘L Ba) := by
  obtain ⟨τa, τb, hτa, hτb, hτsum,
      Da, Db, P, Ba, Bb, hDa, hDb, hmodel⟩ :=
    exists_diagonal_moment_model
      k T₀ a b d C ha hb hd hT hC w hw hwC hk
  refine ⟨τa, τb, hτa, hτb, hτsum,
    Da, Db, P, Ba, Bb, hDa, hDb, ?_⟩
  intro M
  constructor
  · intro hM
    exact momentOp_unique hM hmodel
  · intro hM
    rw [hM]
    exact hmodel

theorem master_upper (k T₀ a b d C : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (hT : 0 < T₀) (hC : 1 ≤ C)
    (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ t, T₀ ≤ t → 0 ≤ w t) (hwC : ∀ t, T₀ ≤ t → w t ≤ C)
    (hk : k ^ 2 / T₀ ^ 2 < inversiveDist a b d) (M : HarmSeq →L[ℂ] HarmSeq)
    (hM : IsMomentOp a b d (cutWeight k T₀ w) M) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∏ j ∈ Finset.range n, snum M j ≤
      A ^ n * ∏ j ∈ Finset.range n, Real.exp (-((inversiveDist a b d - k ^ 2 / T₀ ^ 2) * (Nat.sqrt j : ℝ))) := by
  have hwabs : ∀ t, T₀ ≤ t → |w t| ≤ C := by
    intro t ht
    rw [abs_of_nonneg (hw0 t ht)]
    exact hwC t ht
  obtain ⟨τa, τb, hτa, hτb, hτsum,
      Da, Db, P, Ba, Bb, hDa, hDb, hfactor⟩ :=
    exists_diagonal_moment_factorization
      k T₀ a b d C ha hb hd hT hC w hw hwabs hk
  obtain ⟨e, he⟩ := exists_harm_degree_enumeration
  let qa : (ℤ × ℕ) → ℝ := fun z =>
    Real.exp (-(τa * ((z.2 + z.1.natAbs : ℕ) : ℝ)))
  let qb : (ℤ × ℕ) → ℝ := fun z =>
    Real.exp (-(τb * ((z.2 + z.1.natAbs : ℕ) : ℝ)))
  have hmono (τ : ℝ) (hτ : 0 ≤ τ) :
      Antitone (fun n : ℕ =>
        Real.exp (-(τ * (((e n).2 + (e n).1.natAbs : ℕ) : ℝ)))) := by
    intro i j hij
    change
      Real.exp (-(τ * (((e j).2 + (e j).1.natAbs : ℕ) : ℝ))) ≤
        Real.exp (-(τ * (((e i).2 + (e i).1.natAbs : ℕ) : ℝ)))
    rw [he i, he j]
    apply Real.exp_le_exp.mpr
    have hsqrt : (Nat.sqrt i : ℝ) ≤ (Nat.sqrt j : ℝ) := by
      exact_mod_cast Nat.sqrt_le_sqrt hij
    exact neg_le_neg (mul_le_mul_of_nonneg_left hsqrt hτ)
  have hqa : ∀ n : ℕ,
      qa (e n) = Real.exp (-(τa * (Nat.sqrt n : ℝ))) := by
    intro n
    dsimp only [qa]
    rw [he n]
  have hqb : ∀ n : ℕ,
      qb (e n) = Real.exp (-(τb * (Nat.sqrt n : ℝ))) := by
    intro n
    dsimp only [qb]
    rw [he n]
  have hEq : M = Bb ∘L Db ∘L P ∘L Da ∘L Ba :=
    (hfactor M).mp hM
  let K : ℝ := ‖Bb‖ * ‖P‖ * ‖Ba‖
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K + 1, by linarith, ?_⟩
  intro n
  have hdiag := prod_snum_le_of_diagonal e qa qb
    (fun z => (Real.exp_pos _).le)
    (fun z => (Real.exp_pos _).le)
    (hmono τa hτa.le) (hmono τb hτb.le)
    Da Db P
    (by
      intro x z
      rcases z with ⟨m, i⟩
      exact hDa x m i)
    (by
      intro x z
      rcases z with ⟨m, i⟩
      exact hDb x m i)
    Ba Bb n
  rw [← hEq] at hdiag
  have hprod :
      ((∏ j ∈ Finset.range n, qb (e j)) *
        ∏ j ∈ Finset.range n, qa (e j)) =
      ∏ j ∈ Finset.range n,
        Real.exp (-((inversiveDist a b d - k ^ 2 / T₀ ^ 2) *
          (Nat.sqrt j : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [hqb j, hqa j, ← Real.exp_add]
    congr 1
    rw [← hτsum]
    ring
  calc
    ∏ j ∈ Finset.range n, snum M j ≤
        K ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-((inversiveDist a b d - k ^ 2 / T₀ ^ 2) *
            (Nat.sqrt j : ℝ))) := by
      simpa only [K, hprod] using hdiag
    _ ≤ (K + 1) ^ n * ∏ j ∈ Finset.range n,
          Real.exp (-((inversiveDist a b d - k ^ 2 / T₀ ^ 2) *
            (Nat.sqrt j : ℝ))) := by
      apply mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK0 (by linarith : K ≤ K + 1) n)
      exact Finset.prod_nonneg fun j hj => (Real.exp_pos _).le

/-! ### Operators with nonnegative entries -/

private theorem harm_single_eq (z : ℤ × ℕ) (c : ℂ) :
    (lp.single 2 z c : HarmSeq) = c • harmUnit z.1 z.2 := by
  simpa only [lp.singleContinuousLinearMap_apply, smul_eq_mul, mul_one, harmUnit] using
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℕ => ℂ) 2 z).map_smul c (1 : ℂ)

private theorem inner_units (p q : ℤ × ℕ) : ⟪harmUnit p.1 p.2, harmUnit q.1 q.2⟫_ℂ = if p = q then 1 else 0 := by
  rw [inner_harmUnit_eq]
  change (Pi.single (q.1, q.2) (1 : ℂ) : (ℤ × ℕ) → ℂ) (p.1, p.2) = _
  rw [Pi.single_apply]

private theorem orthonormal_harmUnit : Orthonormal ℂ (fun p : ℤ × ℕ => harmUnit p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_units

private theorem hasSum_row (T : HarmSeq →L[ℂ] HarmSeq) (y : HarmSeq) (p : ℤ × ℕ) :
    HasSum (fun q : ℤ × ℕ => ⟪harmUnit p.1 p.2, T (harmUnit q.1 q.2)⟫_ℂ * y q) (T y p) := by
  have h1 : HasSum (fun q : ℤ × ℕ => (lp.single 2 q (y q) : HarmSeq)) y :=
    lp.hasSum_single (E := fun _ : ℤ × ℕ => ℂ) (p := 2) (by norm_num) y
  have h2 := (h1.mapL T).mapL (innerSL ℂ (harmUnit p.1 p.2))
  have h3 : innerSL ℂ (harmUnit p.1 p.2) (T y) = T y p := inner_harmUnit_eq p.1 p.2 _
  rw [← h3]
  convert h2 using 1
  funext q
  change _ = ⟪harmUnit p.1 p.2, T (lp.single 2 q (y q))⟫_ℂ
  rw [harm_single_eq, map_smul, inner_smul_right, mul_comm]

private theorem exists_abs (x : HarmSeq) : ∃ y : HarmSeq, ∀ p, y p = ((‖x p‖ : ℝ) : ℂ) := by
  refine ⟨⟨fun p => ((‖x p‖ : ℝ) : ℂ), ?_⟩, fun p => rfl⟩
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 x.property
  refine memℓp_gen ((summable_congr fun p => ?_).2 h)
  rw [Complex.norm_real, norm_norm]

/-- The form of an operator with nonnegative entries is an absolutely convergent double sum. -/
private theorem form_eq_tsum (T : HarmSeq →L[ℂ] HarmSeq) (E : (ℤ × ℕ) → (ℤ × ℕ) → ℝ) (hE0 : ∀ p q, 0 ≤ E p q)
    (hE : ∀ p q : ℤ × ℕ, ⟪harmUnit p.1 p.2, T (harmUnit q.1 q.2)⟫_ℂ = (E p q : ℂ)) (x y : HarmSeq) :
    Summable (fun z : (ℤ × ℕ) × (ℤ × ℕ) => ‖x z.1‖ * E z.1 z.2 * ‖y z.2‖) ∧
      ⟪x, T y⟫_ℂ = ∑' z : (ℤ × ℕ) × (ℤ × ℕ), starRingEnd ℂ (x z.1) * (E z.1 z.2 : ℂ) * y z.2 := by
  have hrow : ∀ (y : HarmSeq) (p : ℤ × ℕ), HasSum (fun q => (E p q : ℂ) * y q) (T y p) := fun y p => by
    have h := hasSum_row T y p
    simpa only [hE] using h
  obtain ⟨x', hx'⟩ := exists_abs x
  obtain ⟨y', hy'⟩ := exists_abs y
  have hrow' : ∀ p, HasSum (fun q => E p q * ‖y q‖) (T y' p).re := fun p => by
    have h5 := (hrow y' p).mapL Complex.reCLM
    change HasSum _ (T y' p).re at h5
    convert h5 using 1
    funext q
    change _ = ((E p q : ℂ) * y' q).re
    rw [hy' q, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hS : Summable (fun z : (ℤ × ℕ) × (ℤ × ℕ) => ‖x z.1‖ * E z.1 z.2 * ‖y z.2‖) := by
    refine (summable_prod_of_nonneg ?_).2 ⟨fun p => ?_, ?_⟩
    · intro z
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (hE0 _ _)) (norm_nonneg _)
    · exact (summable_congr fun q => by ring).2 ((hrow' p).summable.mul_left ‖x p‖)
    · have h1 : ∀ p, ∑' q, ‖x p‖ * E p q * ‖y q‖ = ‖x p‖ * (T y' p).re := fun p => by
        rw [← (hrow' p).tsum_eq, ← tsum_mul_left]
        exact tsum_congr fun q => by ring
      have h2 : Summable fun p => (⟪x' p, T y' p⟫_ℂ).re := Complex.reCLM.summable (lp.summable_inner (𝕜 := ℂ) x' (T y'))
      refine (summable_congr fun p => ?_).2 h2
      rw [h1 p, hx' p, RCLike.inner_apply, Complex.conj_ofReal, Complex.re_mul_ofReal, mul_comm]
  refine ⟨hS, ?_⟩
  have hS' : Summable (fun z : (ℤ × ℕ) × (ℤ × ℕ) => starRingEnd ℂ (x z.1) * (E z.1 z.2 : ℂ) * y z.2) := by
    refine Summable.of_norm ((summable_congr fun z => ?_).2 hS)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hE0 _ _)]
  rw [hS'.tsum_prod, ← (lp.hasSum_inner (𝕜 := ℂ) x (T y)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [RCLike.inner_apply, ← (hrow y p).tsum_eq, mul_comm, ← tsum_mul_left]
  exact tsum_congr fun q => by ring

/-- Weak convergence follows from the convergence of the entries, if they increase to the entries of a bounded operator. -/
private theorem tendsto_form_of_entries (T : HarmSeq →L[ℂ] HarmSeq) (S : ℕ → HarmSeq →L[ℂ] HarmSeq) (E : (ℤ × ℕ) → (ℤ × ℕ) → ℝ)
    (E' : ℕ → (ℤ × ℕ) → (ℤ × ℕ) → ℝ) (hE : ∀ p q : ℤ × ℕ, ⟪harmUnit p.1 p.2, T (harmUnit q.1 q.2)⟫_ℂ = (E p q : ℂ))
    (hE' : ∀ K, ∀ p q : ℤ × ℕ, ⟪harmUnit p.1 p.2, S K (harmUnit q.1 q.2)⟫_ℂ = (E' K p q : ℂ)) (h0 : ∀ K p q, 0 ≤ E' K p q)
    (hle : ∀ K p q, E' K p q ≤ E p q) (hlim : ∀ p q, Tendsto (fun K => E' K p q) atTop (𝓝 (E p q))) (x y : HarmSeq) :
    Tendsto (fun K => ⟪x, S K y⟫_ℂ) atTop (𝓝 ⟪x, T y⟫_ℂ) := by
  have hE0 : ∀ p q, 0 ≤ E p q := fun p q => (h0 0 p q).trans (hle 0 p q)
  obtain ⟨hsum, htot⟩ := form_eq_tsum T E hE0 hE x y
  rw [htot]
  refine Tendsto.congr (fun K => (form_eq_tsum (S K) (E' K) (h0 K) (hE' K) x y).2.symm) ?_
  refine tendsto_tsum_of_dominated_convergence hsum (fun z => ?_) (Eventually.of_forall fun K z => ?_)
  · exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hlim z.1 z.2))).mul tendsto_const_nhds
  · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (h0 K _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle K _ _) (norm_nonneg _)) (norm_nonneg _)

/-! ### The entries as integrals -/

/-- The part of the integrand of `momentEntry` without the weight. -/
private noncomputable def entryBase (a b d : ℝ) (m : ℤ) (i' i : ℕ) (t : ℝ) : ℝ :=
  ((b * t) ^ (i' + m.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ))) *
    ((a * t) ^ (i + m.natAbs) / √((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) * Real.exp (-(t * d))

private theorem momentEntry_eq_base (a b d : ℝ) (s : ℤ → ℝ → ℝ) (m : ℤ) (i' i : ℕ) :
    momentEntry a b d s m i' i = ∫ t in Ioi (0 : ℝ), entryBase a b d m i' i t * s m t := by
  unfold momentEntry entryBase
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

private theorem entryBase_nonneg (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℤ) (i' i : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ entryBase a b d m i' i t := by
  unfold entryBase
  positivity

private theorem measurable_entryBase (a b d : ℝ) (m : ℤ) (i' i : ℕ) : Measurable (entryBase a b d m i' i) := by
  unfold entryBase
  fun_prop

private theorem integrableOn_pow_mul_exp (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(r * t))) (Ioi (0 : ℝ)) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := r)
      (by
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith)
      (by norm_num) hr)

private theorem integrable_base_growth (a b d : ℝ) (hd : 0 < d) (m : ℤ) (i' i : ℕ) :
    IntegrableOn (fun t => entryBase a b d m i' i t * (1 + t ^ 2)) (Ioi (0 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = b ^ (i' + m.natAbs) / √((i' ! : ℝ) * ((i' + 2 * m.natAbs)! : ℝ)) *
    (a ^ (i + m.natAbs) / √((i ! : ℝ) * ((i + 2 * m.natAbs)! : ℝ))) := ⟨_, rfl⟩
  have h1 := ((integrableOn_pow_mul_exp (i' + m.natAbs + (i + m.natAbs)) hd).const_mul L).add
    ((integrableOn_pow_mul_exp (i' + m.natAbs + (i + m.natAbs) + 2) hd).const_mul L)
  refine h1.congr (Eventually.of_forall fun t => ?_)
  change L * (t ^ (i' + m.natAbs + (i + m.natAbs)) * Real.exp (-(d * t))) +
    L * (t ^ (i' + m.natAbs + (i + m.natAbs) + 2) * Real.exp (-(d * t))) = entryBase a b d m i' i t * (1 + t ^ 2)
  unfold entryBase
  rw [hL, mul_comm t d, mul_pow, mul_pow]
  ring

/-- A weight of quadratic growth gives a weight of quadratic growth on every order. -/
private theorem cutWeight_growth (k T₀ Cw : ℝ) (hT : 0 < T₀) (w : ℝ → ℝ) (hwC : ∀ t, T₀ ≤ t → w t ≤ Cw * (1 + t ^ 2)) (m : ℤ) :
    ∃ Q : ℝ, ∀ t, cutWeight k T₀ w m t ≤ Q * (1 + t ^ 2) := by
  refine ⟨1 + Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) * |Cw|, fun t => ?_⟩
  have h0 : 0 ≤ t ^ 2 := sq_nonneg t
  have h1 : 0 ≤ Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) * |Cw| := by positivity
  by_cases ht : t < T₀
  · rw [cutWeight, if_pos ht]
    nlinarith
  · rw [cutWeight, if_neg ht]
    have ht' := le_of_not_gt ht
    have hfac0 : 0 ≤ (1 + k ^ 2 / t ^ 2) ^ m.natAbs := by positivity
    have h2 : w t ≤ |Cw| * (1 + t ^ 2) := (hwC t ht').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc (1 + k ^ 2 / t ^ 2) ^ m.natAbs * w t ≤ (1 + k ^ 2 / t ^ 2) ^ m.natAbs * (|Cw| * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hfac0
      _ ≤ Real.exp (k ^ 2 / T₀ ^ 2 * (m.natAbs : ℝ)) * (|Cw| * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right (cut_factor_le_exp k T₀ t hT ht' m.natAbs) (by positivity)
      _ ≤ _ := by nlinarith

/-- The entries of the truncated weights increase to the entries of the weight. -/
private theorem truncated_entries (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (s : ℤ → ℝ → ℝ) (hs : ∀ m, Measurable (s m))
    (hs0 : ∀ m t, 0 ≤ s m t) (hgrow : ∀ m, ∃ Q : ℝ, ∀ t, s m t ≤ Q * (1 + t ^ 2)) (m : ℤ) (i' i : ℕ) :
    (∀ K : ℕ, 0 ≤ momentEntry a b d (fun m t => min (s m t) (K + 1)) m i' i) ∧
    (∀ K : ℕ, momentEntry a b d (fun m t => min (s m t) (K + 1)) m i' i ≤ momentEntry a b d s m i' i) ∧
    Tendsto (fun K : ℕ => momentEntry a b d (fun m t => min (s m t) (K + 1)) m i' i) atTop (𝓝 (momentEntry a b d s m i' i)) := by
  obtain ⟨Q, hQ⟩ := hgrow m
  have hmin0 : ∀ (K : ℕ) t, 0 ≤ min (s m t) ((K : ℝ) + 1) := fun K t => le_min (hs0 m t) (by positivity)
  have hB := measurable_entryBase a b d m i' i
  have hint : IntegrableOn (fun t => entryBase a b d m i' i t * s m t) (Ioi (0 : ℝ)) := by
    refine ((integrable_base_growth a b d hd m i' i).const_mul Q).mono' (hB.mul (hs m)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := entryBase_nonneg a b d ha hb m i' i ht
    rw [Real.norm_of_nonneg (mul_nonneg h1 (hs0 m t))]
    calc _ ≤ entryBase a b d m i' i t * (Q * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left (hQ t) h1
      _ = _ := by ring
  have hmeas : ∀ K : ℕ, Measurable fun t => entryBase a b d m i' i t * min (s m t) ((K : ℝ) + 1) := fun K =>
    hB.mul ((hs m).min measurable_const)
  have hle : ∀ (K : ℕ), ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖entryBase a b d m i' i t * min (s m t) ((K : ℝ) + 1)‖ ≤
      entryBase a b d m i' i t * s m t := fun K => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := entryBase_nonneg a b d ha hb m i' i ht
    rw [Real.norm_of_nonneg (mul_nonneg h1 (hmin0 K t))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) h1
  simp only [momentEntry_eq_base]
  refine ⟨fun K => ?_, fun K => ?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (entryBase_nonneg a b d ha hb m i' i ht) (hmin0 K t)
  · refine integral_mono_ae (hint.mono' (hmeas K).aestronglyMeasurable (hle K)) hint ?_
    filter_upwards [hle K] with t ht
    exact (le_abs_self _).trans ht
  · refine tendsto_integral_of_dominated_convergence _ (fun K => (hmeas K).aestronglyMeasurable) hint hle ?_
    refine Eventually.of_forall fun t => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (s m t)
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have h1 : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
    rw [min_eq_left (by linarith)]

/-! ### The model for bounded weights -/

open scoped ComplexOrder

/-- Measurable profiles of the images of the basis vectors. -/
private theorem exists_profile (O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure)
    (hO : ∀ (m : ℤ) (i : ℕ), ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      O (harmUnit m i) =ᵐ[ampMeasure] fun p => (g p.1 : ℂ) * cexp (I * m * p.2)) (m : ℤ) (i : ℕ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      O (harmUnit m i) =ᵐ[ampMeasure] fun p => (g p.1 : ℂ) * cexp (I * m * p.2) := by
  obtain ⟨g, hg, hgO⟩ := hO m i
  refine ⟨hg.aestronglyMeasurable.mk g, hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hg.ae_eq hg.aestronglyMeasurable.ae_eq_mk, ?_⟩
  have h1 : ∀ᵐ p ∂ampMeasure, g p.1 = hg.aestronglyMeasurable.mk g p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).ae
      hg.aestronglyMeasurable.ae_eq_mk
  filter_upwards [hgO, h1] with p hp1 hp2
  rw [hp1, hp2]

/-- A multiplier that is at least `c` has a positive definite matrix, up to `c`, between the images of the basis vectors. -/
private theorem multiplier_ge (O : HarmSeq →ₗᵢ[ℂ] Lp ℂ 2 ampMeasure)
    (hO : ∀ (m : ℤ) (i : ℕ), ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      O (harmUnit m i) =ᵐ[ampMeasure] fun p => (g p.1 : ℂ) * cexp (I * m * p.2))
    (s : ℤ → ℝ → ℝ) (hs : ∀ m, Measurable (s m)) (c C : ℝ) (hc : 0 ≤ c) (hsc : ∀ m t, 0 < t → c ≤ s m t ∧ s m t ≤ C)
    (W : Lp ℂ 2 ampMeasure →L[ℂ] Lp ℂ 2 ampMeasure)
    (hW : ∀ (m : ℤ) (g : ℝ → ℂ) (F : Lp ℂ 2 ampMeasure), Measurable g → F =ᵐ[ampMeasure] (fun p => g p.1 * cexp (I * m * p.2)) →
      W F =ᵐ[ampMeasure] fun p => (s m p.1 : ℂ) * g p.1 * cexp (I * m * p.2)) :
    ∃ V : (ℤ × ℕ) → Lp ℂ 2 ampMeasure, ∀ p q : ℤ × ℕ,
      ⟪V p, V q⟫_ℂ = ⟪O (harmUnit p.1 p.2), W (O (harmUnit q.1 q.2))⟫_ℂ - (c : ℂ) * ⟪O (harmUnit p.1 p.2), O (harmUnit q.1 q.2)⟫_ℂ := by
  have hcC : c ≤ C := (hsc 0 1 one_pos).1.trans (hsc 0 1 one_pos).2
  have hr : ∀ m, Measurable fun t => √(s m t - c) := fun m => ((hs m).sub_const c).sqrt
  obtain ⟨R, _, hR⟩ := exists_angular_multiplier (fun m t => √(s m t - c)) hr (√C) (Real.sqrt_nonneg _) fun m t ht => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(hsc m t ht).2])
  choose g hgm hg2 hgO using exists_profile O hO
  have hRg : ∀ (m : ℤ) (i : ℕ), R (O (harmUnit m i)) =ᵐ[ampMeasure] fun p => ((√(s m p.1 - c) * g m i p.1 : ℝ) : ℂ) * cexp (I * m * p.2) :=
    fun m i => by
      have h := hR m (fun t => (g m i t : ℂ)) _ (Complex.measurable_ofReal.comp (hgm m i)) (hgO m i)
      simpa only [Complex.ofReal_mul] using h
  have hWg : ∀ (m : ℤ) (i : ℕ), W (O (harmUnit m i)) =ᵐ[ampMeasure] fun p => ((s m p.1 * g m i p.1 : ℝ) : ℂ) * cexp (I * m * p.2) :=
    fun m i => by
      have h := hW m (fun t => (g m i t : ℂ)) _ (Complex.measurable_ofReal.comp (hgm m i)) (hgO m i)
      simpa only [Complex.ofReal_mul] using h
  refine ⟨fun p => R (O (harmUnit p.1 p.2)), fun p q => ?_⟩
  obtain ⟨m', i'⟩ := p
  obtain ⟨m, i⟩ := q
  rw [inner_angular_separated m m' _ _ ((hr m).mul (hgm m i)) ((hr m').mul (hgm m' i')) _ _ (hRg m i) (hRg m' i'),
    inner_angular_separated m m' _ _ ((hs m).mul (hgm m i)) (hgm m' i') _ _ (hWg m i) (hgO m' i'),
    inner_angular_separated m m' _ _ (hgm m i) (hgm m' i') _ _ (hgO m i) (hgO m' i')]
  by_cases hmm : m' = m
  · subst hmm
    simp only [if_true, Pi.mul_apply]
    have hgg : Integrable (fun t => g m' i' t * g m' i t) (volume.restrict (Ioi (0 : ℝ))) := (hg2 m' i').integrable_mul (hg2 m' i)
    have hsgg : Integrable (fun t => s m' t * (g m' i' t * g m' i t)) (volume.restrict (Ioi (0 : ℝ))) := by
      refine hgg.bdd_mul (c := C) (hs m').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hc.trans (hsc m' t ht).1)]
      exact (hsc m' t ht).2
    have h1 : ∫ t in Ioi (0 : ℝ), √(s m' t - c) * g m' i' t * (√(s m' t - c) * g m' i t) =
        (∫ t in Ioi (0 : ℝ), g m' i' t * (s m' t * g m' i t)) - c * ∫ t in Ioi (0 : ℝ), g m' i' t * g m' i t := by
      rw [← integral_const_mul, ← integral_sub (hsgg.congr (Eventually.of_forall fun t => by ring)) (hgg.const_mul c)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h2 := Real.mul_self_sqrt (sub_nonneg.2 (hsc m' t ht).1)
      calc _ = (√(s m' t - c) * √(s m' t - c)) * (g m' i' t * g m' i t) := by ring
        _ = _ := by rw [h2]; ring
    rw [h1]
    push_cast
    ring
  · simp only [if_neg hmm, mul_zero, sub_zero]

/-- One pair of rotations serves all bounded weights with a positive lower bound `c`. -/
private theorem exists_bounded_weight_model (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) :
    ∃ (θa θb κ : ℝ) (Va Vb : HarmSeq ≃ₗᵢ[ℂ] HarmSeq), θa + θb = inversiveDist a b d ∧ 0 < κ ∧
      ∀ (s : ℤ → ℝ → ℝ) (c C : ℝ), (∀ m, Measurable (s m)) → 0 ≤ c → (∀ m t, 0 < t → c ≤ s m t ∧ s m t ≤ C) →
        ∃ (S : HarmSeq →L[ℂ] HarmSeq) (P : (ℤ × ℕ) → (ℤ × ℕ) → ℂ), IsMomentOp a b d s S ∧
          (∀ p q : ℤ × ℕ, ⟪Vb.symm (harmUnit p.1 p.2), S (Va.symm (harmUnit q.1 q.2))⟫_ℂ =
            ((κ⁻¹ * Real.exp (-(θb * ((p.2 + p.1.natAbs : ℕ) : ℝ))) : ℝ) : ℂ) * P p q *
              ((Real.exp (-(θa * ((q.2 + q.1.natAbs : ℕ) : ℝ))) : ℝ) : ℂ)) ∧
          ∀ (n : ℕ) (e : Fin n → ℤ × ℕ), Function.Injective e →
            ((Matrix.of fun i j => P (e i) (e j)) - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  classical
  obtain ⟨θa, θb, hθa, hθb, hdist, hradius, hsum⟩ := exists_radical_plane a b d ha hb hd
  obtain ⟨O, hOorder, hO⟩ := lifted_factorization_order (a * Real.sinh θa) (mul_pos ha (Real.sinh_pos_iff.mpr hθa))
  obtain ⟨Va, Qa, hQa, _, hmodea⟩ := hO a θa ha hθa rfl
  obtain ⟨Vb, Qb, hQb, _, hmodeb⟩ := hO b θb hb hθb hradius.symm
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(a * Real.exp θa) * √(b * Real.exp θb) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  have hdiag : ∀ (θ : ℝ) (Q : HarmSeq →L[ℂ] HarmSeq),
      (∀ (x : HarmSeq) (m : ℤ) (i : ℕ), Q x (m, i) = (Real.exp (-(θ * (i + m.natAbs))) : ℂ) * x (m, i)) →
      ∀ (x : HarmSeq) (z : ℤ × ℕ), Q x z = ((Real.exp (-(θ * ((z.2 + z.1.natAbs : ℕ) : ℝ))) : ℝ) : ℂ) * x z := by
    rintro θ Q hQ x ⟨m, i⟩
    simpa only [Nat.cast_add] using hQ x m i
  refine ⟨θa, θb, κ, Va, Vb, hsum, hκ0, fun s c C hs hc hsc => ?_⟩
  have hC0 : 0 ≤ C := hc.trans ((hsc 0 1 one_pos).1.trans (hsc 0 1 one_pos).2)
  have hsC : ∀ m t, 0 < t → |s m t| ≤ C := fun m t ht => by
    rw [abs_of_nonneg (hc.trans (hsc m t ht).1)]
    exact (hsc m t ht).2
  obtain ⟨W, _, hW⟩ := exists_angular_multiplier s hs C hC0 hsC
  obtain ⟨V, hV⟩ := multiplier_ge O hOorder s hs c C hc hsc W hW
  let S : HarmSeq →L[ℂ] HarmSeq := ((κ⁻¹ : ℝ) : ℂ) • (Vb.symm.toLinearIsometry.toContinuousLinearMap ∘L Qb ∘L
    ContinuousLinearMap.adjoint O.toContinuousLinearMap ∘L W ∘L O.toContinuousLinearMap ∘L Qa ∘L Va.toLinearIsometry.toContinuousLinearMap)
  have hS : ∀ x y : HarmSeq, ⟪x, S y⟫_ℂ = ((κ⁻¹ : ℝ) : ℂ) * ⟪O (Qb (Vb x)), W (O (Qa (Va y)))⟫_ℂ := by
    intro x y
    change ⟪x, ((κ⁻¹ : ℝ) : ℂ) • Vb.symm (Qb (ContinuousLinearMap.adjoint O.toContinuousLinearMap (W (O (Qa (Va y))))))⟫_ℂ = _
    rw [inner_smul_right, inner_harm_equiv_symm, inner_harm_real_diagonal Qb _ (hdiag θb Qb hQb), ContinuousLinearMap.adjoint_inner_right]
    rfl
  refine ⟨S, fun p q => ⟪O (harmUnit p.1 p.2), W (O (harmUnit q.1 q.2))⟫_ℂ, ?_, fun p q => ?_, fun n e he => ?_⟩
  · intro m m' i i'
    rw [hS, angular_mode_pairing a b d θa θb C ha hb hdist s hs hC0 hsC W hW (fun m i => O (Qa (Va (harmUnit m i))))
      (fun m i => O (Qb (Vb (harmUnit m i)))) hmodea hmodeb m m' i i', ← hκ]
    split_ifs
    · rw [← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
    · rw [mul_zero]
  · rw [hS, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      harm_diagonal_unit Qb _ (hdiag θb Qb hQb), harm_diagonal_unit Qa _ (hdiag θa Qa hQa)]
    simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  · have h1 : ((Matrix.of fun i j => ⟪O (harmUnit (e i).1 (e i).2), W (O (harmUnit (e j).1 (e j).2))⟫_ℂ) -
        (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = Matrix.gram ℂ (fun i => V (e i)) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.gram_apply, hV, O.inner_map_map, inner_units,
        smul_eq_mul]
      simp only [he.eq_iff]
    rw [h1]
    exact Matrix.posSemidef_gram ℂ _

private theorem posSemidef_of_tendsto {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, Tendsto (fun K => A K i j) atTop (𝓝 (B i j))) (hA : ∀ K, (A K).PosSemidef) : B.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    have h1 : Tendsto (fun K => star (A K j i)) atTop (𝓝 (star (B j i))) := (h j i).star
    refine tendsto_nhds_unique (h1.congr fun K => ?_) (h i j)
    exact (hA K).1.apply i j
  · have h1 : Tendsto A atTop (𝓝 B) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j
    have h2 : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ => star x ⬝ᵥ (Z.mulVec x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto' ((h2.tendsto B).comp h1) fun K => (hA K).dotProduct_mulVec_nonneg x

/-- The lower bound. The weight may grow like `t²`. -/
theorem master_lower (k T₀ a b d c : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (hT : 0 < T₀) (hc : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ → ℝ) (hw : Measurable w) (hwc : ∀ t, T₀ ≤ t → c ≤ w t) (M : HarmSeq →L[ℂ] HarmSeq)
    (hM : IsMomentOp a b d (cutWeight k T₀ w) M) (Cw : ℝ) (hwC : ∀ t, T₀ ≤ t → w t ≤ Cw * (1 + t ^ 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, A ^ n * ∏ j ∈ Finset.range n, Real.exp (-(inversiveDist a b d * (Nat.sqrt j : ℝ))) ≤
      ∏ j ∈ Finset.range n, snum M j := by
  classical
  obtain ⟨θa, θb, κ, Va, Vb, hsum, hκ, hmodel⟩ := exists_bounded_weight_model a b d ha hb hd
  obtain ⟨e, he⟩ := exists_harm_degree_enumeration
  have hlow := cutWeight_lower k T₀ c hc.le hc1 w hwc
  choose S P hS hentry hpsd using fun K : ℕ => hmodel (fun m t => min (cutWeight k T₀ w m t) (K + 1)) c (K + 1)
    (fun m => (measurable_cutWeight k T₀ w hw m).min measurable_const) hc.le
    (fun m t _ => ⟨le_min (hlow m t) (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]), min_le_right _ _⟩)
  have htr := truncated_entries a b d ha hb (by linarith) (cutWeight k T₀ w) (measurable_cutWeight k T₀ w hw)
    (fun m t => hc.le.trans (hlow m t)) (cutWeight_growth k T₀ Cw hT w hwC)
  have hweak : ∀ x y : HarmSeq, Tendsto (fun K => ⟪x, S K y⟫_ℂ) atTop (𝓝 ⟪x, M y⟫_ℂ) := by
    refine tendsto_form_of_entries M S (fun p q => if p.1 = q.1 then momentEntry a b d (cutWeight k T₀ w) q.1 p.2 q.2 else 0)
      (fun K p q => if p.1 = q.1 then momentEntry a b d (fun m t => min (cutWeight k T₀ w m t) (K + 1)) q.1 p.2 q.2 else 0)
      (fun p q => ?_) (fun K p q => ?_) (fun K p q => ?_) (fun K p q => ?_) (fun p q => ?_)
    · rw [hM q.1 p.1 q.2 p.2]
      split_ifs <;> simp
    · rw [hS K q.1 p.1 q.2 p.2]
      split_ifs <;> simp
    · split_ifs
      · exact (htr q.1 p.2 q.2).1 K
      · exact le_rfl
    · split_ifs
      · exact (htr q.1 p.2 q.2).2.1 K
      · exact le_rfl
    · split_ifs
      · exact (htr q.1 p.2 q.2).2.2
      · exact tendsto_const_nhds
  refine ⟨c / κ, by positivity, fun n => ?_⟩
  let qa : Fin n → ℝ := fun j => Real.exp (-(θa * (Nat.sqrt j : ℝ)))
  let qb : Fin n → ℝ := fun j => κ⁻¹ * Real.exp (-(θb * (Nat.sqrt j : ℝ)))
  have hqa : ∀ j, 0 < qa j := fun j => Real.exp_pos _
  have hqb : ∀ j, 0 < qb j := fun j => mul_pos (inv_pos.2 hκ) (Real.exp_pos _)
  let ε : Fin n → ℤ × ℕ := fun j => e j
  have hε : Function.Injective ε := fun i j hij => Fin.ext (e.injective hij)
  let u : Fin n → HarmSeq := fun j => Vb.symm (harmUnit (ε j).1 (ε j).2)
  let v : Fin n → HarmSeq := fun j => Va.symm (harmUnit (ε j).1 (ε j).2)
  have hu : Orthonormal ℂ u := (orthonormal_harmUnit.comp ε hε).comp_linearIsometryEquiv Vb.symm
  have hv : Orthonormal ℂ v := (orthonormal_harmUnit.comp ε hε).comp_linearIsometryEquiv Va.symm
  have hent : ∀ K i j, ⟪u i, S K (v j)⟫_ℂ = (qb i : ℂ) * P K (ε i) (ε j) * (qa j : ℂ) := fun K i j => by
    have h1 := hentry K (ε i) (ε j)
    rw [he i, he j] at h1
    exact h1
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ((qb i : ℂ))⁻¹ * ⟪u i, M (v j)⟫_ℂ * ((qa j : ℂ))⁻¹
  have hBlim : ∀ i j, Tendsto (fun K => P K (ε i) (ε j)) atTop (𝓝 (B i j)) := fun i j => by
    refine Tendsto.congr (fun K => ?_) ((tendsto_const_nhds.mul (hweak (u i) (v j))).mul tendsto_const_nhds)
    have h1 : (qb i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqb i).ne'
    have h2 : (qa j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqa j).ne'
    rw [hent]
    field_simp
  have hB : (B - (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
    posSemidef_of_tendsto _ _ (fun i j => (hBlim i j).sub_const _) fun K => hpsd K n ε hε
  have hfin := prod_le_prod_snum_of_posDef M n u v hu hv qa qb (fun j => (hqa j).le) (fun j => (hqb j).le) c hc.le B hB fun i j => by
    have h1 : (qb i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqb i).ne'
    have h2 : (qa j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqa j).ne'
    change _ = (qb i : ℂ) * (((qb i : ℂ))⁻¹ * ⟪u i, M (v j)⟫_ℂ * ((qa j : ℂ))⁻¹) * (qa j : ℂ)
    field_simp
  refine le_trans (le_of_eq ?_) hfin
  rw [← Finset.prod_mul_distrib, Finset.prod_range, div_pow, div_eq_mul_inv, ← inv_pow, mul_assoc]
  congr 1
  have h5 : κ⁻¹ ^ n = ∏ _j : Fin n, κ⁻¹ := by simp
  rw [h5, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  change κ⁻¹ * Real.exp _ = Real.exp _ * (κ⁻¹ * Real.exp _)
  rw [mul_left_comm, ← Real.exp_add, ← hsum]
  congr 2
  ring

end MaxwellCapacity
