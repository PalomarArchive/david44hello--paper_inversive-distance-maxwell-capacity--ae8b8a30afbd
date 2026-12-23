/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.Maurey
public import MaxwellCapacity.Harmonics.MobMap
public import MaxwellCapacity.Harmonics.NormingMesh
public import MaxwellCapacity.Harmonics.RealHarm

/-! `e^{O(J²)}` centers for the moments of degree `< J` of all mass distributions of bounded mass. -/

@[expose] public noncomputable section

open MeasureTheory

namespace MaxwellCapacity

private def IsMomentMesh (J : ℕ) {m : ℕ} (p : Fin m → Space3) : Prop :=
  ∀ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ J →
    ∀ B : ℝ, (∀ k, |MvPolynomial.eval (fun i => p k i) q| ≤ B) →
      ∀ x : Space3, ‖x‖ = 1 →
        |MvPolynomial.eval (fun i => x i) q| ≤ 2 * B

private theorem norming_points_nonempty {m : ℕ} (J : ℕ) (p : Fin m → Space3)
    (hmesh : IsMomentMesh J p) : Nonempty (Fin m) := by
  classical
  by_contra hnone
  have hsphere :
      ∀ x : Space3, ‖x‖ = 1 →
        |MvPolynomial.eval (fun i => x i) (1 : MvPolynomial (Fin 3) ℝ)| ≤ 0 := by
    intro x hx
    have hb := hmesh (1 : MvPolynomial (Fin 3) ℝ) (by simp) 0
      (by
        intro k
        exact (hnone ⟨k⟩).elim) x hx
    simpa using hb
  have hb := harmonic_poly_max (1 : MvPolynomial (Fin 3) ℝ)
    (by simp) 0 hsphere (0 : Space3) (by simp)
  norm_num at hb

private def momentDot {n : ℕ} (v : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∑ j, q j * v j
  map_add' q r := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem exists_poly_moment_sum
    (J : ℕ) (q : Fin (J ^ 2) → ℝ) :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      P.totalDegree ≤ J ∧
      (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
      ∀ x : Space3,
        (∑ j, q j * sharm j x) = MvPolynomial.eval (fun i => x i) P := by
  classical
  have hpoly :
      ∀ t : Finset (Fin (J ^ 2)),
        ∃ P : MvPolynomial (Fin 3) ℝ,
          P.totalDegree ≤ J ∧
          (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
          ∀ x : Space3,
            (∑ j ∈ t, q j * sharm j x) =
              MvPolynomial.eval (fun i => x i) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨0, by simp, by simp, ?_⟩
        intro x
        simp
    | @insert j t hj ih =>
        obtain ⟨P, hPdeg, hPharm, hPeval⟩ := ih
        obtain ⟨Q, hQdeg, hQharm, hQeval⟩ := exists_poly_sharm (j : ℕ)
        have hjdeg : Nat.sqrt (j : ℕ) ≤ J :=
          (Nat.sqrt_lt'.2 j.isLt).le
        refine ⟨MvPolynomial.C (q j) * Q + P, ?_, ?_, ?_⟩
        · apply (MvPolynomial.totalDegree_add _ _).trans
          apply max_le _ hPdeg
          calc
            (MvPolynomial.C (q j) * Q).totalDegree ≤
                (MvPolynomial.C (q j)).totalDegree + Q.totalDegree :=
              MvPolynomial.totalDegree_mul _ _
            _ ≤ J := by
              simpa only [MvPolynomial.totalDegree_C, zero_add] using
                hQdeg.trans hjdeg
        · simp only [map_add, MvPolynomial.pderiv_C_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum,
            hQharm, hPharm, mul_zero, add_zero]
        · intro x
          rw [Finset.sum_insert hj, hPeval x, hQeval x]
          simp only [map_add, map_mul, MvPolynomial.eval_C]
  exact hpoly Finset.univ

/--
The remaining analytic step: turn the mesh bound for a harmonic polynomial
into a bound for its integral against a supported finite measure.
-/
private theorem moment_mesh_bound
    (s a M : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 < a) (hM : 0 ≤ M)
    (J : ℕ) (hJ : 1 ≤ J) {m : ℕ} (p : Fin m → Space3)
    (hp : ∀ k, ‖p k‖ = 1) (hmesh : IsMomentMesh J p)
    (μ : Measure Space3)
    (hμsupp : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hμmass : μ Set.univ ≤ ENNReal.ofReal M)
    (q : Fin (J ^ 2) → ℝ) (B : ℝ)
    (hB : ∀ k, |∑ j, q j * sharm j (p k)| ≤ B) :
    |∑ j, q j * sourceMoment s a μ j| ≤
      (2 * M * Real.sqrt ((1 + s) / (1 - s))) * B := by
  classical
  let c : ℝ := Real.sqrt ((1 + s) / (1 - s))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  letI : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt hμmass ENNReal.ofReal_lt_top⟩
  have hmass : μ.real Set.univ ≤ M := by
    change (μ Set.univ).toReal ≤ M
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμmass
    simpa only [ENNReal.toReal_ofReal hM] using h
  obtain ⟨k₀⟩ := norming_points_nonempty J p hmesh
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB k₀)
  obtain ⟨P, hPdeg, hPharm, hPeval⟩ := exists_poly_moment_sum J q
  have hQ :
      ∀ x : Space3, ‖x‖ ≤ 1 →
        |∑ j, q j * sharm j x| ≤ 2 * B := by
    intro x hx
    rw [hPeval x]
    apply harmonic_poly_max P hPharm (2 * B) ?_ x hx
    intro z hz
    apply hmesh P hPdeg B ?_ z hz
    intro k
    rw [← hPeval (p k)]
    exact hB k
  have hball (j : Fin (J ^ 2)) (x : Space3) (hx : ‖x‖ ≤ 1) :
      |sharm j x| ≤ 2 * ∑ k, |sharm j (p k)| := by
    obtain ⟨Pj, hPjdeg, hPjharm, hPjeval⟩ := exists_poly_sharm (j : ℕ)
    have hjdeg : Nat.sqrt (j : ℕ) ≤ J :=
      (Nat.sqrt_lt'.2 j.isLt).le
    rw [hPjeval x]
    apply harmonic_poly_max Pj hPjharm
      (2 * ∑ k, |sharm j (p k)|) ?_ x hx
    intro z hz
    apply hmesh Pj (hPjdeg.trans hjdeg)
      (∑ k, |sharm j (p k)|) ?_ z hz
    intro k
    rw [← hPjeval (p k)]
    exact Finset.single_le_sum
      (fun k _ => abs_nonneg (sharm j (p k))) (Finset.mem_univ k)
  have hnormalized : ∀ᵐ y ∂μ, ‖a⁻¹ • y‖ ≤ 1 := by
    have hmemball :
        ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a :=
      ae_iff.mpr hμsupp
    filter_upwards [hmemball] with y hy
    have hy' : ‖y‖ ≤ a := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    calc
      ‖a⁻¹ • y‖ = a⁻¹ * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
      _ ≤ a⁻¹ * a :=
        mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hfactor (y : Space3) (hy : ‖a⁻¹ • y‖ ≤ 1) :
      |mobFactor s (a⁻¹ • y)| ≤ c := by
    have hb := mobFactor_bounds hs hs1 (a⁻¹ • y) hy
    have hn : 0 ≤ mobFactor s (a⁻¹ • y) :=
      (Real.sqrt_nonneg _).trans hb.1
    rw [abs_of_nonneg hn]
    exact hb.2
  let F : Fin (J ^ 2) → Space3 → ℝ :=
    fun j y => mobFactor s (a⁻¹ • y) * sharm j (mob s (a⁻¹ • y))
  have hscaleMeas : Measurable (fun y : Space3 => a⁻¹ • y) :=
    ((continuous_const : Continuous (fun _ : Space3 => (a⁻¹ : ℝ))).smul
      (continuous_id : Continuous (fun y : Space3 => y))).measurable
  have hFint (j : Fin (J ^ 2)) : Integrable (F j) μ := by
    have hmeas : Measurable (F j) :=
      ((measurable_mobFactor s).comp hscaleMeas).mul
        ((continuous_sharm j).measurable.comp
          ((measurable_mob s).comp hscaleMeas))
    refine (integrable_const (c * (2 * ∑ k, |sharm j (p k)|))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [hnormalized] with y hy
    change ‖mobFactor s (a⁻¹ • y) * sharm j (mob s (a⁻¹ • y))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfactor y hy)
      (hball j (mob s (a⁻¹ • y)) (norm_mob_le hs hs1 _ hy))
      (abs_nonneg _) hc
  have hidentity :
      (∑ j, q j * sourceMoment s a μ j) =
        ∫ y, mobFactor s (a⁻¹ • y) *
          (∑ j, q j * sharm j (mob s (a⁻¹ • y))) ∂μ := by
    calc
      (∑ j, q j * sourceMoment s a μ j) =
          ∑ j : Fin (J ^ 2), ∫ y, q j * F j y ∂μ := by
        simp only [sourceMoment, F, integral_const_mul]
      _ = ∫ y, ∑ j : Fin (J ^ 2), q j * F j y ∂μ := by
        symm
        exact integral_finsetSum Finset.univ
          (fun j _ => (hFint j).const_mul (q j))
      _ = ∫ y, mobFactor s (a⁻¹ • y) *
          (∑ j, q j * sharm j (mob s (a⁻¹ • y))) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          simp only [F, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
  rw [hidentity]
  calc
    |∫ y, mobFactor s (a⁻¹ • y) *
        (∑ j, q j * sharm j (mob s (a⁻¹ • y))) ∂μ| ≤
        (c * (2 * B)) * μ.real Set.univ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hnormalized] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfactor y hy)
        (hQ (mob s (a⁻¹ • y)) (norm_mob_le hs hs1 _ hy))
        (abs_nonneg _) hc
    _ ≤ (c * (2 * B)) * M :=
      mul_le_mul_of_nonneg_left hmass
        (mul_nonneg hc (mul_nonneg (by norm_num) hB0))
    _ = (2 * M * Real.sqrt ((1 + s) / (1 - s))) * B := by
      dsimp [c]
      ring

private theorem moment_point_weights
    (s a M : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 < a) (hM : 0 ≤ M)
    (J : ℕ) (hJ : 1 ≤ J) {m : ℕ} (p : Fin m → Space3)
    (hp : ∀ k, ‖p k‖ = 1) (hmesh : IsMomentMesh J p)
    (μ : Measure Space3)
    (hμsupp : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hμmass : μ Set.univ ≤ ENNReal.ofReal M) :
    ∃ α : Fin m → ℝ,
      (∑ k, |α k|) ≤ 2 * M * Real.sqrt ((1 + s) / (1 - s)) ∧
      ∀ j : Fin (J ^ 2),
        sourceMoment s a μ j = ∑ k, α k * sharm j (p k) := by
  classical
  letI : Nonempty (Fin m) := norming_points_nonempty J p hmesh
  let K : ℝ := 2 * M * Real.sqrt ((1 + s) / (1 - s))
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  obtain ⟨α, hα, hrep⟩ := exists_point_weights
    (fun k => momentDot (fun j : Fin (J ^ 2) => sharm j (p k)))
    (momentDot (fun j : Fin (J ^ 2) => sourceMoment s a μ j))
    K hK
    (by
      intro q B hB
      exact moment_mesh_bound s a M hs hs1 ha hM J hJ p hp hmesh
        μ hμsupp hμmass q B hB)
  refine ⟨α, hα, ?_⟩
  intro j
  simpa [momentDot, ite_mul] using
    hrep (fun k => if k = j then (1 : ℝ) else 0)

private theorem sum_sq_sharm_range (J : ℕ) (x : Space3) (hx : ‖x‖ = 1) :
    ∑ j ∈ Finset.range (J ^ 2), sharm j x ^ 2 = (J : ℝ) ^ 2 := by
  induction J with
  | zero =>
      simp
  | succ J ih =>
      have hle : J ^ 2 ≤ (J + 1) ^ 2 := by
        gcongr <;> omega
      calc
        ∑ j ∈ Finset.range ((J + 1) ^ 2), sharm j x ^ 2 =
            (∑ j ∈ Finset.range (J ^ 2), sharm j x ^ 2) +
              ∑ j ∈ Finset.Ico (J ^ 2) ((J + 1) ^ 2), sharm j x ^ 2 :=
          (Finset.sum_range_add_sum_Ico _ hle).symm
        _ = (J : ℝ) ^ 2 + (2 * (J : ℝ) + 1) := by
          rw [ih, sum_sq_sharm, hx]
          simp
        _ = ((J + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast
          ring

private def harmonicVector (J : ℕ) (x : Space3) :
    EuclideanSpace ℝ (Fin (J ^ 2)) :=
  WithLp.toLp 2 (fun j => sharm j x)

private theorem norm_sq_harmonicVector
    (J : ℕ) (x : Space3) (hx : ‖x‖ = 1) :
    ‖harmonicVector J x‖ ^ 2 = (J : ℝ) ^ 2 := by
  calc
    ‖harmonicVector J x‖ ^ 2 =
        ∑ j : Fin (J ^ 2), sharm j x ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, harmonicVector, Real.norm_eq_abs, sq_abs]
    _ = (J : ℝ) ^ 2 := by
      have h := sum_sq_sharm_range J x hx
      rw [← Fin.sum_univ_eq_sum_range] at h
      exact h

private def extendVector {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : ℕ) : ℝ :=
  if h : j < n then v ⟨j, h⟩ else 0

private theorem sum_sq_extendVector {n : ℕ}
    (f : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ j ∈ Finset.range n, (f j - extendVector v j) ^ 2) =
      ‖WithLp.toLp 2 (fun j : Fin n => f j) - v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [extendVector]

private theorem two_pow_le_exp (n : ℕ) :
    (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by
          rw [pow_succ]
        _ ≤ Real.exp (n : ℝ) * Real.exp 1 :=
          mul_le_mul ih htwo (by norm_num) (Real.exp_pos _).le
        _ = Real.exp ((n + 1 : ℕ) : ℝ) := by
          rw [← Real.exp_add]
          simp

theorem exists_moment_net (s a M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → ∃ T : Finset (ℕ → ℝ), T.Nonempty ∧ (T.card : ℝ) ≤ Real.exp (C * J ^ 2) ∧
      ∀ μ : Measure Space3, μ (Metric.closedBall 0 a)ᶜ = 0 → μ Set.univ ≤ ENNReal.ofReal M →
        ∃ t ∈ T, ∑ j ∈ Finset.range (J ^ 2), (sourceMoment s a μ j - t j) ^ 2 ≤ C := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_norming_mesh
  let K : ℝ := 2 * M * Real.sqrt ((1 + s) / (1 - s))
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let C : ℝ := max (1 + 2 * (C₁ : ℝ)) (K ^ 2)
  refine ⟨C, ?_⟩
  intro J hJ
  obtain ⟨S, hScard, hSnorm, hSmesh⟩ := hC₁ J hJ
  let m : ℕ := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  let p : Fin m → Space3 := fun k => (e k : Space3)
  have hm : m ≤ C₁ * J ^ 2 := by
    simpa [m] using hScard
  have hp : ∀ k, ‖p k‖ = 1 := by
    intro k
    exact hSnorm (e k : Space3) (e k).property
  have hpmesh : IsMomentMesh J p := by
    intro q hq B hB x hx
    apply hSmesh q hq B ?_ x hx
    intro y hy
    have hb := hB (e.symm ⟨y, hy⟩)
    simpa [p] using hb
  have hN : 1 ≤ J ^ 2 := by
    nlinarith
  have hv : ∀ k, ‖harmonicVector J (p k)‖ ^ 2 ≤ (J : ℝ) ^ 2 := by
    intro k
    exact le_of_eq (norm_sq_harmonicVector J (p k) (hp k))
  obtain ⟨U, hUne, hUcard, hUapprox⟩ :=
    exists_maurey_net m (J ^ 2) hN
      (fun k => harmonicVector J (p k))
      ((J : ℝ) ^ 2) K (sq_nonneg _) hK hv
  refine ⟨U.image (fun z => extendVector z), ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hUne
    exact ⟨extendVector z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  · calc
      ((U.image (fun z => extendVector z)).card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast
          (Finset.card_image_le (s := U) (f := fun z => extendVector z))
      _ ≤ (2 : ℝ) ^ (J ^ 2 + 2 * m) := by
        exact_mod_cast hUcard
      _ ≤ Real.exp ((J ^ 2 + 2 * m : ℕ) : ℝ) :=
        two_pow_le_exp _
      _ ≤ Real.exp (C * (J : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hmreal : (m : ℝ) ≤ (C₁ : ℝ) * (J : ℝ) ^ 2 := by
          exact_mod_cast hm
        have hC : 1 + 2 * (C₁ : ℝ) ≤ C :=
          le_max_left _ _
        calc
          ((J ^ 2 + 2 * m : ℕ) : ℝ) ≤
              (1 + 2 * (C₁ : ℝ)) * (J : ℝ) ^ 2 := by
            push_cast
            nlinarith [hmreal]
          _ ≤ C * (J : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  · intro μ hμsupp hμmass
    obtain ⟨α, hα, hrep⟩ :=
      moment_point_weights s a M hs hs1 ha hM J hJ p hp hpmesh
        μ hμsupp hμmass
    obtain ⟨z, hz, herr⟩ := hUapprox α hα
    refine ⟨extendVector z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    have hvec :
        WithLp.toLp 2 (fun j : Fin (J ^ 2) => sourceMoment s a μ j) =
          ∑ k, α k • harmonicVector J (p k) := by
      ext j
      simpa [harmonicVector, smul_eq_mul] using hrep j
    have hJreal : (J : ℝ) ≠ 0 := by
      exact_mod_cast (show J ≠ 0 by omega)
    calc
      ∑ j ∈ Finset.range (J ^ 2),
          (sourceMoment s a μ j - extendVector z j) ^ 2 =
          ‖WithLp.toLp 2 (fun j : Fin (J ^ 2) => sourceMoment s a μ j) - z‖ ^ 2 :=
        sum_sq_extendVector (sourceMoment s a μ) z
      _ = ‖∑ k, α k • harmonicVector J (p k) - z‖ ^ 2 := by
        rw [hvec]
      _ ≤ K ^ 2 * (J : ℝ) ^ 2 / ((J ^ 2 : ℕ) : ℝ) :=
        herr
      _ = K ^ 2 := by
        rw [Nat.cast_pow]
        exact (div_eq_iff (pow_ne_zero 2 hJreal)).2 rfl
      _ ≤ C :=
        le_max_right _ _

end MaxwellCapacity
