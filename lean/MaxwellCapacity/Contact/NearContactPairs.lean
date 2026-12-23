/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Contact.ContactDefs

/-! The bodies of Theorem 3 and two equal balls are near contact in the sense of the proof. -/

@[expose] public noncomputable section

open Filter Topology
open scoped NNReal

namespace MaxwellCapacity

private lemma quad_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    quad M x =
      M 0 0 * (x 0) ^ 2 +
        (M 0 1 + M 1 0) * x 0 * x 1 +
        M 1 1 * (x 1) ^ 2 := by
  simp only [quad, Fin.sum_univ_two]
  ring

private lemma quad_smul_arg (M : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (x : Plane) :
    quad M (a • x) = a ^ 2 * quad M x := by
  simp only [quad_fin_two, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma quad_smul_one (a : ℝ) (x : Plane) :
    quad (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
      a * ((x 0) ^ 2 + (x 1) ^ 2) := by
  simp [quad, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul] <;> ring

private def secondMatrix (f : Plane → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    iteratedFDeriv ℝ 2 f 0
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

private lemma secondMatrix_add (f q : Plane → ℝ) :
    secondMatrix f + secondMatrix q = contactHessian f q := by
  ext i j
  rfl

private lemma secondMatrix_quad (f : Plane → ℝ) (x : Plane) :
    quad (secondMatrix f) x = fderiv ℝ (fderiv ℝ f) 0 x x := by
  have hentry (i j : Fin 2) :
      secondMatrix f i j =
        fderiv ℝ (fderiv ℝ f) 0
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp [secondMatrix, iteratedFDeriv_two_apply]
  have hx :
      x = x 0 • EuclideanSpace.single 0 1 +
        x 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  calc
    quad (secondMatrix f) x =
        fderiv ℝ (fderiv ℝ f) 0
          (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1)
          (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1) := by
      rw [quad_fin_two]
      simp only [hentry, map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = fderiv ℝ (fderiv ℝ f) 0 x x := by
      rw [← hx]

private lemma fderiv_zero_of_nonneg_zero (f : Plane → ℝ)
    (hnonneg : ∀ x, 0 ≤ f x) (hzero : f 0 = 0) :
    fderiv ℝ f 0 = 0 := by
  have hmin : IsLocalMin f (0 : Plane) := by
    show ∀ᶠ x in 𝓝 (0 : Plane), f 0 ≤ f x
    exact Filter.Eventually.of_forall fun x => by
      rw [hzero]
      exact hnonneg x
  exact hmin.fderiv_eq_zero

private lemma smooth_second_order_expansion (f : Plane → ℝ)
    (hf : ContDiff ℝ 2 f) (hzero : f 0 = 0)
    (hdf : fderiv ℝ f 0 = 0) :
    ∀ ε > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r →
      |f x - quad (secondMatrix f) x / 2| ≤ ε * ‖x‖ ^ 2 := by
  intro ε hε
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (fderiv ℝ f) 0 := ⟨_, rfl⟩
  have hsymm : ∀ v w, A v w = A w v := by
    have h1 : IsSymmSndFDerivAt ℝ f 0 := hf.contDiffAt.isSymmSndFDerivAt (by simp)
    intro v w
    rw [hA]
    exact h1 v w
  have hdiff : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2 : HasFDerivAt (fderiv ℝ f) A 0 := by
    rw [hA]
    exact (hdiff 0).hasFDerivAt
  have h3 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h2).def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨r, hr, fun x hx => ?_⟩
  have hderiv : ∀ y, HasFDerivAt (fun y => f y - A y y / 2) (fderiv ℝ f y - A y) y := by
    intro y
    have h4 : HasFDerivAt (fun y => A y y) (A y + A.flip y) y := by
      have h5 := (A.hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)
      simpa using h5
    have h6 : HasFDerivAt (fun y => A y y / 2) (A y) y := by
      have h7 := h4.const_mul (1 / 2 : ℝ)
      have h8 : (1 / 2 : ℝ) • (A y + A.flip y) = A y := by
        ext v
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
        rw [hsymm v y]
        ring
      rw [h8] at h7
      refine h7.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      change A z z / 2 = 1 / 2 * A z z
      ring
    exact ((hf.differentiable two_ne_zero) y).hasFDerivAt.sub h6
  have hbound : ∀ y ∈ Metric.closedBall (0 : Plane) ‖x‖, ‖fderiv ℝ f y - A y‖ ≤ ε * ‖x‖ := by
    intro y hy
    have h4 : ‖y‖ ≤ ‖x‖ := by simpa using hy
    have h5 := hball (show dist y 0 < r by rw [dist_zero_right]; exact h4.trans_lt hx)
    rw [zero_add, hdf, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h4 hε.le)
  have h4 := (convex_closedBall (0 : Plane) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hderiv y).hasFDerivWithinAt) hbound (Metric.mem_closedBall_self (norm_nonneg x)) (show x ∈ Metric.closedBall (0 : Plane) ‖x‖ by simp)
  rw [hzero, secondMatrix_quad, ← hA, Real.norm_eq_abs] at *
  simp only [map_zero, zero_div, sub_zero] at h4
  refine h4.trans (le_of_eq ?_)
  ring

private lemma smooth_lipschitz_at_critical_point (f : Plane → ℝ)
    (hf : ContDiff ℝ 2 f) (hdf : fderiv ℝ f 0 = 0) :
    ∃ r > 0, ∀ x y : Plane, ‖x‖ < r → ‖y‖ < r →
      |f x - f y| ≤ ‖x - y‖ := by
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f 0) (0 : Plane) :=
    hf.contDiffAt.hasStrictFDerivAt (by norm_num)
  rw [hdf] at hstrict
  rcases hstrict.exists_lipschitzOnWith_of_nnnorm_lt (1 : ℝ≥0)
      (show ‖(0 : Plane →L[ℝ] ℝ)‖₊ < (1 : ℝ≥0) by simp) with
    ⟨s, hs, hLip⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro x y hx hy
  have hxs : x ∈ s := hball (by
    simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hys : y ∈ s := hball (by
    simpa only [Metric.mem_ball, dist_zero_right] using hy)
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
    NNReal.coe_one, one_mul] using hLip.dist_le_mul x hxs y hys

private lemma positive_form_coercive (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.PosDef) :
    ∃ c > 0, ∀ x : Plane, c * ‖x‖ ^ 2 ≤ quad M x := by
  classical
  have hpos (x : Plane) (hx : x ≠ 0) : 0 < quad M x := by
    have hx' : (fun i => x i) ≠ (0 : Fin 2 → ℝ) := by
      intro hzero
      apply hx
      ext i
      simpa using congrFun hzero i
    have hp :
        0 < dotProduct (star (fun i => x i)) (Matrix.mulVec M (fun i => x i)) := by
      apply (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2
      exact hx'
    have heq :
        dotProduct (star (fun i => x i)) (Matrix.mulVec M (fun i => x i)) =
          quad M x := by
      simp [dotProduct, Matrix.mulVec, quad, Fin.sum_univ_two] <;> ring
    rwa [heq] at hp
  have hcont : Continuous (fun x : Plane => quad M x) := by
    simp only [quad_fin_two]
    fun_prop
  have hsne : (Metric.sphere (0 : Plane) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  obtain ⟨u, hu, hmin⟩ :=
    (isCompact_sphere (0 : Plane) 1).exists_isMinOn hsne hcont.continuousOn
  have hun : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu
  have hune : u ≠ 0 := by
    intro hzero
    simpa [hzero] using hun
  refine ⟨quad M u, hpos u hune, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp [quad]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : Plane := ‖x‖⁻¹ • x
  have hyn : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn)]
    exact inv_mul_cancel₀ (ne_of_gt hxn)
  have hy : y ∈ Metric.sphere (0 : Plane) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hyn
  have hmin_y : quad M u ≤ quad M y := by
    apply hmin
    exact hy
  have hscale : ‖x‖ ^ 2 * quad M y = quad M x := by
    dsimp only [y]
    rw [quad_smul_arg]
    field_simp [ne_of_gt hxn] <;> ring
  calc
    quad M u * ‖x‖ ^ 2 = ‖x‖ ^ 2 * quad M u := mul_comm _ _
    _ ≤ ‖x‖ ^ 2 * quad M y :=
      mul_le_mul_of_nonneg_left hmin_y (sq_nonneg ‖x‖)
    _ = quad M x := hscale

private lemma contact_graphs_ball {A B : Set Space3} {f q : Plane → ℝ}
    (h : IsContactPair A B f q) :
    ∃ r > 0,
      (∀ x : Space3, ‖x‖ < r → (x ∈ A ↔ x 2 ≤ -f (horiz x))) ∧
      ∀ x : Space3, ‖x‖ < r → (x ∈ B ↔ q (horiz x) ≤ x 2) := by
  rcases h.graphs with ⟨U, hU, hzero, hleft, hright⟩
  rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hzero) with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ U := hball (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)
    simpa only [horiz] using hleft x hxU
  · intro x hx
    have hxU : x ∈ U := hball (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)
    simpa only [horiz] using hright x hxU

theorem IsContactPair.nearContact {A B : Set Space3} {f q : Plane → ℝ} (h : IsContactPair A B f q)
    (hH : (contactHessian f q).PosDef) :
    ∃ F Q : Matrix (Fin 2) (Fin 2) ℝ, F + Q = contactHessian f q ∧ NearContact A B f q F Q := by
  have hdf : fderiv ℝ f 0 = 0 :=
    fderiv_zero_of_nonneg_zero f h.nonneg_left h.zero_left
  have hdq : fderiv ℝ q 0 = 0 :=
    fderiv_zero_of_nonneg_zero q h.nonneg_right h.zero_right
  refine ⟨secondMatrix f, secondMatrix q, secondMatrix_add f q, ?_⟩
  refine
    { measurable_left := h.measurable_left
      measurable_right := h.measurable_right
      bounded_left := h.bounded_left
      bounded_right := h.bounded_right
      below := h.below
      above := h.above
      contact := by
        intro x hx
        rw [h.contact] at hx
        exact hx
      nonneg_left := h.nonneg_left
      nonneg_right := h.nonneg_right
      graphs := contact_graphs_ball h
      expand_left := smooth_second_order_expansion f h.smooth_left h.zero_left hdf
      expand_right := smooth_second_order_expansion q h.smooth_right h.zero_right hdq
      lipschitz_left := smooth_lipschitz_at_critical_point f h.smooth_left hdf
      posDef := ?_ }
  rw [secondMatrix_add f q]
  exact positive_form_coercive (contactHessian f q) hH

private lemma plane_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private lemma space3_norm_sq (x : Space3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private lemma horiz_norm_sq_add (x : Space3) :
    ‖horiz x‖ ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
  rw [plane_norm_sq, space3_norm_sq]
  simp [horiz]

private lemma shifted_ball_mem_iff (x : Space3) (t ρ : ℝ) (hρ : 0 ≤ ρ) :
    x ∈ Metric.closedBall (t • EuclideanSpace.single 2 1) ρ ↔
      ‖horiz x‖ ^ 2 + (x 2 - t) ^ 2 ≤ ρ ^ 2 := by
  have hn :
      ‖x - t • EuclideanSpace.single 2 1‖ ^ 2 =
        ‖horiz x‖ ^ 2 + (x 2 - t) ^ 2 := by
    rw [space3_norm_sq, plane_norm_sq]
    simp [horiz, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hx
    have hs :=
      (sq_le_sq₀ (norm_nonneg (x - t • EuclideanSpace.single 2 1)) hρ).mpr hx
    simpa only [hn] using hs
  · intro hx
    apply (sq_le_sq₀ (norm_nonneg (x - t • EuclideanSpace.single 2 1)) hρ).mp
    rw [hn]
    exact hx

private lemma ball_profile_nonneg (ρ : ℝ) (hρ : 0 < ρ) (x : Plane) :
    0 ≤ ρ - √(ρ ^ 2 - ‖x‖ ^ 2) := by
  have hs := Real.sqrt_le_sqrt
    (show ρ ^ 2 - ‖x‖ ^ 2 ≤ ρ ^ 2 from sub_le_self _ (sq_nonneg _))
  rw [Real.sqrt_sq hρ.le] at hs
  exact sub_nonneg.mpr hs

private lemma ball_profile_expansion (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ ε > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r →
      |(ρ - √(ρ ^ 2 - ‖x‖ ^ 2)) -
        quad (ρ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x / 2| ≤
          ε * ‖x‖ ^ 2 := by
  intro ε hε
  let R : ℝ := 2 * ρ ^ 3 * ε
  have hR : 0 < R := by
    dsimp only [R]
    positivity
  refine ⟨min ρ (√R), lt_min hρ (Real.sqrt_pos.2 hR), ?_⟩
  intro x hx
  have hxρ : ‖x‖ < ρ := lt_of_lt_of_le hx (min_le_left _ _)
  have hxR : ‖x‖ < √R := lt_of_lt_of_le hx (min_le_right _ _)
  let u : ℝ := ‖x‖ ^ 2
  let s : ℝ := √(ρ ^ 2 - u)
  let d : ℝ := ρ - s
  have huρ : u ≤ ρ ^ 2 := by
    dsimp only [u]
    exact (sq_le_sq₀ (norm_nonneg x) hρ.le).mpr hxρ.le
  have huR : u ≤ R := by
    dsimp only [u]
    calc
      ‖x‖ ^ 2 ≤ (√R) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg R)).mpr hxR.le
      _ = R := Real.sq_sqrt hR.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ρ ^ 2 - u :=
    Real.sq_sqrt (sub_nonneg.mpr huρ)
  have hd0 : 0 ≤ d := by
    dsimp only [d, s, u]
    exact ball_profile_nonneg ρ hρ x
  have hdu : d * (ρ + s) = u := by
    dsimp only [d]
    nlinarith [hs2]
  have hdρ : d * ρ ≤ u := by
    nlinarith [mul_nonneg hd0 hs0]
  have hdsmall : d ≤ 2 * ρ ^ 2 * ε := by
    apply (mul_le_mul_iff_right₀ hρ).mp
    dsimp only [R] at huR
    nlinarith [hdρ]
  have hd2 : d ^ 2 ≤ (2 * ρ ^ 2 * ε) * d := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hdsmall hd0
  have hprod :
      (2 * ρ * ε) * (ρ * d) ≤ (2 * ρ * ε) * u :=
    mul_le_mul_of_nonneg_left (by nlinarith [hdρ]) (by positivity)
  have hrel : 2 * ρ * d - u = d ^ 2 := by
    dsimp only [d]
    nlinarith [hs2]
  have hquot : u / (2 * ρ) * (2 * ρ) = u :=
    div_mul_cancel₀ _ (by positivity)
  have hid : (d - u / (2 * ρ)) * (2 * ρ) = d ^ 2 := by
    nlinarith [hrel, hquot]
  have he0 : 0 ≤ d - u / (2 * ρ) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * ρ by positivity)).mp
    rw [zero_mul, hid]
    exact sq_nonneg d
  have he : d - u / (2 * ρ) ≤ ε * u := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * ρ by positivity)).mp
    rw [hid]
    calc
      d ^ 2 ≤ (2 * ρ ^ 2 * ε) * d := hd2
      _ = (2 * ρ * ε) * (ρ * d) := by ring
      _ ≤ (2 * ρ * ε) * u := hprod
      _ = ε * u * (2 * ρ) := by ring
  have hquad :
      quad (ρ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x / 2 =
        u / (2 * ρ) := by
    rw [quad_smul_one, ← plane_norm_sq]
    dsimp only [u]
    field_simp [ne_of_gt hρ] <;> ring
  rw [hquad]
  change |d - u / (2 * ρ)| ≤ ε * u
  rw [abs_of_nonneg he0]
  exact he

private lemma ball_profile_lipschitz (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ r > 0, ∀ x y : Plane, ‖x‖ < r → ‖y‖ < r →
      |(ρ - √(ρ ^ 2 - ‖x‖ ^ 2)) -
        (ρ - √(ρ ^ 2 - ‖y‖ ^ 2))| ≤ ‖x - y‖ := by
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro x y hx hy
  have hx2 : ‖x‖ ^ 2 ≤ (ρ / 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg x) (half_pos hρ).le).mpr hx.le
  have hy2 : ‖y‖ ^ 2 ≤ (ρ / 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg y) (half_pos hρ).le).mpr hy.le
  let sx : ℝ := √(ρ ^ 2 - ‖x‖ ^ 2)
  let sy : ℝ := √(ρ ^ 2 - ‖y‖ ^ 2)
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg _
  have hrx : 0 ≤ ρ ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ρ]
  have hry : 0 ≤ ρ ^ 2 - ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg ρ]
  have hsx2 : sx ^ 2 = ρ ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt hrx
  have hsy2 : sy ^ 2 = ρ ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt hry
  have hsxρ : ρ / 2 ≤ sx := by
    have hh : (ρ / 2) ^ 2 ≤ ρ ^ 2 - ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg ρ]
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (half_pos hρ).le] at hh'
    exact hh'
  have hsyρ : ρ / 2 ≤ sy := by
    have hh : (ρ / 2) ^ 2 ≤ ρ ^ 2 - ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg ρ]
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (half_pos hρ).le] at hh'
    exact hh'
  have hab :
      |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * ρ := by
    calc
      |‖x‖ ^ 2 - ‖y‖ ^ 2| =
          |(‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)| := by
        congr 1
        ring
      _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
          (add_nonneg (norm_nonneg x) (norm_nonneg y))
      _ ≤ ‖x - y‖ * ρ :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hsprod :
      |sx - sy| * (sx + sy) = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by
    calc
      |sx - sy| * (sx + sy) = |(sx - sy) * (sx + sy)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hsx0 hsy0)]
      _ = |-(‖x‖ ^ 2 - ‖y‖ ^ 2)| := by
        congr 1
        nlinarith [hsx2, hsy2]
      _ = |‖x‖ ^ 2 - ‖y‖ ^ 2| := abs_neg _
  have hfinal : |sx - sy| ≤ ‖x - y‖ := by
    apply (mul_le_mul_iff_right₀ hρ).mp
    calc
      ρ * |sx - sy| ≤ (sx + sy) * |sx - sy| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by
        rw [mul_comm, hsprod]
      _ ≤ ‖x - y‖ * ρ := hab
      _ = ρ * ‖x - y‖ := mul_comm _ _
  change |(ρ - sx) - (ρ - sy)| ≤ ‖x - y‖
  calc
    |(ρ - sx) - (ρ - sy)| = |sy - sx| := by
      congr 1
      ring
    _ = |sx - sy| := abs_sub_comm _ _
    _ ≤ ‖x - y‖ := hfinal

/-- Two balls of radius `ρ` that touch in the origin. -/
theorem nearContact_balls (ρ : ℝ) (hρ : 0 < ρ) :
    NearContact (Metric.closedBall ((-ρ) • EuclideanSpace.single 2 1) ρ) (Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ)
      (fun x => ρ - √(ρ ^ 2 - ‖x‖ ^ 2)) (fun x => ρ - √(ρ ^ 2 - ‖x‖ ^ 2)) (ρ⁻¹ • 1) (ρ⁻¹ • 1) := by
  have hbelow :
      ∀ (x : Space3),
        x ∈ Metric.closedBall ((-ρ) • EuclideanSpace.single 2 1) ρ → x 2 ≤ 0 := by
    intro x hx
    have hb := (shifted_ball_mem_iff x (-ρ) ρ hρ.le).mp hx
    have hsq : (x 2 + ρ) ^ 2 ≤ ρ ^ 2 := by
      nlinarith [sq_nonneg ‖horiz x‖]
    have hab : |x 2 + ρ| ≤ ρ :=
      (sq_le_sq₀ (abs_nonneg _) hρ.le).mp (by simpa only [sq_abs] using hsq)
    have hh := (abs_le.mp hab).2
    linarith
  have habove :
      ∀ (x : Space3),
        x ∈ Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ → 0 ≤ x 2 := by
    intro x hx
    have hb := (shifted_ball_mem_iff x ρ ρ hρ.le).mp hx
    have hsq : (x 2 - ρ) ^ 2 ≤ ρ ^ 2 := by
      nlinarith [sq_nonneg ‖horiz x‖]
    have hab : |x 2 - ρ| ≤ ρ :=
      (sq_le_sq₀ (abs_nonneg _) hρ.le).mp (by simpa only [sq_abs] using hsq)
    have hh := (abs_le.mp hab).1
    linarith
  have hlocal (x : Space3) (hx : ‖x‖ < ρ) :
      0 ≤ ρ ^ 2 - ‖horiz x‖ ^ 2 ∧
        0 < x 2 + ρ ∧ 0 < ρ - x 2 := by
    have hn : ‖x‖ ^ 2 < ρ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg x) hρ.le).mpr hx
    have hp := horiz_norm_sq_add x
    have hc : (x 2) ^ 2 < ρ ^ 2 := by
      nlinarith [sq_nonneg ‖horiz x‖]
    have ha : |x 2| < ρ :=
      (sq_lt_sq₀ (abs_nonneg _) hρ.le).mp (by simpa only [sq_abs] using hc)
    have hal := (abs_lt.mp ha).1
    have har := (abs_lt.mp ha).2
    refine ⟨?_, by linarith, by linarith⟩
    nlinarith [sq_nonneg (x 2)]
  refine
    { measurable_left := Metric.isClosed_closedBall.measurableSet
      measurable_right := Metric.isClosed_closedBall.measurableSet
      bounded_left := (isCompact_closedBall _ _).isBounded
      bounded_right := (isCompact_closedBall _ _).isBounded
      below := hbelow
      above := habove
      contact := ?_
      nonneg_left := ball_profile_nonneg ρ hρ
      nonneg_right := ball_profile_nonneg ρ hρ
      graphs := ?_
      expand_left := ball_profile_expansion ρ hρ
      expand_right := ball_profile_expansion ρ hρ
      lipschitz_left := ball_profile_lipschitz ρ hρ
      posDef := ?_ }
  · intro x hx
    have hxl :
        x ∈ Metric.closedBall ((-ρ) • EuclideanSpace.single 2 1) ρ := by
      simpa only [Metric.isClosed_closedBall.closure_eq] using hx.1
    have hxr :
        x ∈ Metric.closedBall (ρ • EuclideanSpace.single 2 1) ρ := by
      simpa only [Metric.isClosed_closedBall.closure_eq] using hx.2
    have hz : x 2 = 0 := le_antisymm (hbelow x hxl) (habove x hxr)
    have hb := (shifted_ball_mem_iff x (-ρ) ρ hρ.le).mp hxl
    have hh : ‖horiz x‖ = 0 := by
      rw [hz] at hb
      nlinarith [norm_nonneg (horiz x)]
    have hhor : horiz x = 0 := norm_eq_zero.mp hh
    have hxzero : x = 0 := by
      ext i
      fin_cases i
      · have hi := congrArg (fun y : Plane => y 0) hhor
        simpa [horiz] using hi
      · have hi := congrArg (fun y : Plane => y 1) hhor
        simpa [horiz] using hi
      · exact hz
    simpa only [Set.mem_singleton_iff] using hxzero
  · refine ⟨ρ, hρ, ?_, ?_⟩
    · intro x hx
      obtain ⟨hrad, hz, _⟩ := hlocal x hx
      have hs2 := Real.sq_sqrt hrad
      have hs0 := Real.sqrt_nonneg (ρ ^ 2 - ‖horiz x‖ ^ 2)
      rw [shifted_ball_mem_iff x (-ρ) ρ hρ.le]
      constructor
      · intro hb
        have hsq :
            (x 2 + ρ) ^ 2 ≤ (√(ρ ^ 2 - ‖horiz x‖ ^ 2)) ^ 2 := by
          nlinarith
        have hle := (sq_le_sq₀ hz.le hs0).mp hsq
        linarith
      · intro hb
        have hle : x 2 + ρ ≤ √(ρ ^ 2 - ‖horiz x‖ ^ 2) := by
          linarith
        have hsq := (sq_le_sq₀ hz.le hs0).mpr hle
        nlinarith
    · intro x hx
      obtain ⟨hrad, _, hz⟩ := hlocal x hx
      have hs2 := Real.sq_sqrt hrad
      have hs0 := Real.sqrt_nonneg (ρ ^ 2 - ‖horiz x‖ ^ 2)
      rw [shifted_ball_mem_iff x ρ ρ hρ.le]
      constructor
      · intro hb
        have hsq :
            (ρ - x 2) ^ 2 ≤ (√(ρ ^ 2 - ‖horiz x‖ ^ 2)) ^ 2 := by
          nlinarith
        have hle := (sq_le_sq₀ hz.le hs0).mp hsq
        linarith
      · intro hb
        have hle : ρ - x 2 ≤ √(ρ ^ 2 - ‖horiz x‖ ^ 2) := by
          linarith
        have hsq := (sq_le_sq₀ hz.le hs0).mpr hle
        nlinarith
  · refine ⟨2 / ρ, by positivity, ?_⟩
    intro x
    rw [← add_smul, quad_smul_one, ← plane_norm_sq]
    apply le_of_eq
    simp only [div_eq_mul_inv]
    ring

private def planeTriangular (a b c : ℝ) : Plane →L[ℝ] Plane :=
  ({ toFun := fun x => !₂[a * x 0 + b * x 1, c * x 1]
     map_add' := by
       intro x y
       ext i
       fin_cases i <;> simp [PiLp.add_apply, mul_add] <;> ring
     map_smul' := by
       intro r x
       ext i
       fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
    } : Plane →ₗ[ℝ] Plane).toContinuousLinearMap

private lemma planeTriangular_det (a b c : ℝ) :
    (planeTriangular a b c).det = a * c := by
  change LinearMap.det (planeTriangular a b c : Plane →ₗ[ℝ] Plane) = a * c
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeTriangular]

/-- A linear map of determinant one that turns a positive form into a round one. -/
theorem exists_round_map (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    ∃ L L' : Plane →L[ℝ] Plane, |L.det| = 1 ∧ |L'.det| = 1 ∧ (∀ x, ‖L x‖ ^ 2 * √H.det = quad H x) ∧
      ∀ x, quad H (L' x) = ‖x‖ ^ 2 * √H.det := by
  have ha : 0 < H 0 0 := by
    let e : Fin 2 → ℝ := ![1, 0]
    have he : e ≠ 0 := by
      intro hzero
      have hz := congrFun hzero 0
      norm_num [e] at hz
    have hp : 0 < dotProduct (star e) (Matrix.mulVec H e) := by
      apply (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2
      exact he
    simpa [e, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hp
  have hsym : H 1 0 = H 0 1 := by
    have hh : Matrix.conjTranspose H = H := hH.isHermitian
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hh
    simpa using hij
  have hdet : 0 < H.det := hH.det_pos
  let d : ℝ := √H.det
  have hd : 0 < d := Real.sqrt_pos.2 hdet
  have hd2 : d ^ 2 = H 0 0 * H 1 1 - (H 0 1) ^ 2 := by
    dsimp only [d]
    rw [Real.sq_sqrt hdet.le, Matrix.det_fin_two, hsym]
    ring
  have hc : H 1 1 = (d ^ 2 + (H 0 1) ^ 2) / H 0 0 := by
    apply (eq_div_iff (ne_of_gt ha)).2
    nlinarith [hd2]
  let s : ℝ := √(H 0 0 / d)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos ha hd)
  have hs2 : s ^ 2 = H 0 0 / d :=
    Real.sq_sqrt (div_pos ha hd).le
  have hsinv2 : (s⁻¹) ^ 2 = d / H 0 0 := by
    rw [inv_pow, hs2, inv_div]
  let L : Plane →L[ℝ] Plane :=
    planeTriangular s ((H 0 1 / H 0 0) * s) s⁻¹
  let L' : Plane →L[ℝ] Plane :=
    planeTriangular s⁻¹ (-(H 0 1 / H 0 0) * s) s
  have hL (x : Plane) :
      L x = !₂[s * x 0 + ((H 0 1 / H 0 0) * s) * x 1, s⁻¹ * x 1] := by
    rfl
  have hL' (x : Plane) :
      L' x = !₂[s⁻¹ * x 0 + (-(H 0 1 / H 0 0) * s) * x 1, s * x 1] := by
    rfl
  have hLd : L.det = 1 := by
    dsimp only [L]
    rw [planeTriangular_det, mul_inv_cancel₀ (ne_of_gt hs)]
  have hL'd : L'.det = 1 := by
    dsimp only [L']
    rw [planeTriangular_det, inv_mul_cancel₀ (ne_of_gt hs)]
  have hround (x : Plane) : ‖L x‖ ^ 2 * d = quad H x := by
    calc
      ‖L x‖ ^ 2 * d =
          (s ^ 2 * (x 0 + (H 0 1 / H 0 0) * x 1) ^ 2 +
            (s⁻¹) ^ 2 * (x 1) ^ 2) * d := by
        rw [hL x, plane_norm_sq]
        change
          ((s * x 0 + ((H 0 1 / H 0 0) * s) * x 1) ^ 2 +
            (s⁻¹ * x 1) ^ 2) * d = _
        ring
      _ = ((H 0 0 / d) * (x 0 + (H 0 1 / H 0 0) * x 1) ^ 2 +
            (d / H 0 0) * (x 1) ^ 2) * d := by
        rw [hs2, hsinv2]
      _ = quad H x := by
        rw [quad_fin_two, hsym, hc]
        field_simp [ne_of_gt ha, ne_of_gt hd] <;> ring
  have hLL' (x : Plane) : L (L' x) = x := by
    rw [hL (L' x), hL' x]
    ext i
    fin_cases i <;> simp <;>
      field_simp [ne_of_gt hs, ne_of_gt ha] <;> ring
  refine ⟨L, L', ?_, ?_, ?_, ?_⟩
  · rw [hLd]
    norm_num
  · rw [hL'd]
    norm_num
  · exact hround
  · intro x
    calc
      quad H (L' x) = ‖L (L' x)‖ ^ 2 * d := (hround (L' x)).symm
      _ = ‖x‖ ^ 2 * √H.det := by
        rw [hLL' x]

end MaxwellCapacity
