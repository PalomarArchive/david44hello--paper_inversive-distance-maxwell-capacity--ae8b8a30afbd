/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.List.Permutation

public section

namespace MaxwellCapacity

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Helper lemmas for `thm_5_4` (collinear relay amplification) -/

private lemma inversiveArg_unit_eq (d : ℝ) :
    inversiveArg 1 1 d = (d ^ 2 - 2) / 2 := by
  unfold inversiveArg
  ring

private lemma arcosh_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < Real.arcosh x := by
  have hnn : 0 ≤ Real.arcosh x := Real.arcosh_nonneg hx.le
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hc : Real.cosh (Real.arcosh x) = x := Real.cosh_arcosh hx.le
    rw [← h0, Real.cosh_zero] at hc
    linarith
  · exact hpos

private lemma cosh_strictMonoOn_Ici : StrictMonoOn Real.cosh (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hdiff : Real.cosh y - Real.cosh x =
      (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    have h1 : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have h2 : Real.exp y ≠ 0 := Real.exp_ne_zero y
    field_simp [h1, h2]
    ring
  have hexp1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hxy_pos : 0 < x + y := by linarith
  have hexp2 : Real.exp (-(x + y)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : 0 < (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) / 2 := by
    have : 0 < Real.exp y - Real.exp x := by linarith
    have : 0 < 1 - Real.exp (-(x + y)) := by linarith
    positivity
  linarith

private lemma cosh_two_mul (x : ℝ) : Real.cosh (2 * x) = 2 * (Real.cosh x) ^ 2 - 1 := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have h2x : Real.exp (2 * x) = (Real.exp x) ^ 2 := by
    rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add, sq]
  rw [h2x]
  have hne : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hne]
  ring

private lemma arcosh_unit_gap_div_sqrt_tendsto :
    Tendsto (fun g : ℝ => inversiveDist 1 1 (2 + g) / Real.sqrt g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  -- For g > 0, x(g) = 1 + u(g) with u(g) = 2g + g^2/2, t(g) = u(g) + sqrt(x(g)^2 - 1).
  -- arcosh(x(g)) = log(1 + t(g)), t(g) / sqrt(g) → 2, and log(1 + t) / t → 1.
  let u : ℝ → ℝ := fun g => 2 * g + g ^ 2 / 2
  let t : ℝ → ℝ := fun g => u g + Real.sqrt (g * (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4))
  have ht_div : Tendsto (fun g : ℝ => t g / Real.sqrt g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have hu_div : Tendsto (fun g : ℝ => u g / Real.sqrt g)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun g : ℝ => Real.sqrt g * (2 + g / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun g : ℝ => Real.sqrt g * (2 + g / 2)) :=
          Real.continuous_sqrt.mul (continuous_const.add (continuous_id.div_const 2))
        have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        simpa using h0
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g hg
      rw [Set.mem_Ioi] at hg
      have hsq : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      have hsq2 : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
      dsimp only [u]
      rw [eq_div_iff hsq]
      calc Real.sqrt g * (2 + g / 2) * Real.sqrt g
          = (Real.sqrt g * Real.sqrt g) * (2 + g / 2) := by ring
        _ = g * (2 + g / 2) := by rw [hsq2]
        _ = 2 * g + g ^ 2 / 2 := by ring
    have hrad_div : Tendsto (fun g : ℝ =>
        Real.sqrt (g * (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4)) / Real.sqrt g)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h1 : Tendsto (fun g : ℝ => Real.sqrt (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have hc : Continuous (fun g : ℝ => Real.sqrt (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4)) := by
          fun_prop
        have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        have hval : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simpa [hval] using h0
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g hg
      rw [Set.mem_Ioi] at hg
      rw [Real.sqrt_mul hg.le]
      have hsq : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      field_simp [hsq]
    have hsum := hu_div.add hrad_div
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g _
    simp only [t, add_div]
  have ht_zero : Tendsto t (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous t := by
        dsimp only [t, u]
        fun_prop
      have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      have hval : t 0 = 0 := by dsimp only [t, u]; norm_num
      simpa [hval] using h0
    · filter_upwards [self_mem_nhdsWithin] with g hg
      rw [Set.mem_Ioi] at hg ⊢
      dsimp only [t, u]
      have h1 : 0 < 2 * g + g ^ 2 / 2 := by positivity
      have h2 : 0 ≤ Real.sqrt (g * (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4)) := Real.sqrt_nonneg _
      linarith
  have hlog_slope : Tendsto (fun y : ℝ => Real.log (1 + y) / y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd : HasDerivAt (fun y : ℝ => Real.log (1 + y)) 1 0 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      have h2 := h1.log (by norm_num)
      simpa using h2
    have hsl := hd.tendsto_slope_zero_right
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [div_eq_inv_mul]
  have hcomp := (hlog_slope.comp ht_zero).mul ht_div
  rw [one_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  rw [Set.mem_Ioi] at hg
  have harg : inversiveArg 1 1 (2 + g) = 1 + u g := by
    unfold inversiveArg
    dsimp only [u]
    ring
  have hsq_eq : (1 + u g) ^ 2 - 1 = g * (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4) := by
    dsimp only [u]
    ring
  have harcosh : inversiveDist 1 1 (2 + g) = Real.log (1 + t g) := by
    unfold inversiveDist Real.arcosh
    rw [harg, hsq_eq]
    dsimp only [t]
    ring_nf
  have ht_pos : 0 < t g := by
    dsimp only [t, u]
    have h1 : 0 < 2 * g + g ^ 2 / 2 := by positivity
    have h2 : 0 ≤ Real.sqrt (g * (4 + 5 * g + 2 * g ^ 2 + g ^ 3 / 4)) := Real.sqrt_nonneg _
    linarith
  dsimp only [Function.comp_def]
  rw [harcosh]
  field_simp [ht_pos.ne']

theorem thm_5_4_collinear_relay_amplification_proved :
    Tendsto (fun g : ℝ => g * collinearGainRatio g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.arcosh 7) ^ 2 / 16)) ∧
    (∀ g : ℝ, 0 < g →
      (collinearGainRatio g = 1 ↔ g = Real.sqrt 3 - 1) ∧
      (1 < collinearGainRatio g ↔ g < Real.sqrt 3 - 1)) := by
  have hratio_eq : ∀ g : ℝ, 0 < g →
      collinearGainRatio g =
        (inversiveDist 1 1 (4 + 2 * g)) ^ 2 / (4 * (inversiveDist 1 1 (2 + g)) ^ 2) := by
    intro g hg
    unfold collinearGainRatio relayC1 relayC0
    have hAC_pos : 0 < inversiveDist 1 1 (2 + g) := by
      apply arcosh_pos_of_one_lt
      unfold inversiveArg
      nlinarith
    have hAB_pos : 0 < inversiveDist 1 1 (4 + 2 * g) := by
      apply arcosh_pos_of_one_lt
      unfold inversiveArg
      nlinarith
    field_simp [hAC_pos.ne', hAB_pos.ne']
    ring
  constructor
  · have hAB_tend : Tendsto (fun g : ℝ => inversiveDist 1 1 (4 + 2 * g))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.arcosh 7)) := by
      have harg_tend : Tendsto (fun g : ℝ => inversiveArg 1 1 (4 + 2 * g))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 7) := by
        have hc : Continuous (fun g : ℝ => inversiveArg 1 1 (4 + 2 * g)) := by
          unfold inversiveArg; fun_prop
        have h0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        have hval : inversiveArg 1 1 4 = 7 := by unfold inversiveArg; norm_num
        simpa [hval] using h0
      have hcont : ContinuousAt Real.arcosh 7 := by
        have hpos : (7 : ℝ) + Real.sqrt ((7 : ℝ) ^ 2 - 1) ≠ 0 := by positivity
        change ContinuousAt (fun x : ℝ => Real.log (x + Real.sqrt (x ^ 2 - 1))) 7
        exact ((continuousAt_id.add
          (Real.continuous_sqrt.continuousAt.comp
            ((continuous_pow 2).continuousAt.sub continuousAt_const))).log hpos)
      exact hcont.tendsto.comp harg_tend
    have hAC_sq : Tendsto (fun g : ℝ => (inversiveDist 1 1 (2 + g)) ^ 2 / g)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
      have h2 := arcosh_unit_gap_div_sqrt_tendsto.pow 2
      norm_num at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g hg
      rw [Set.mem_Ioi] at hg
      rw [div_pow, Real.sq_sqrt hg.le]
    have hquot := (hAB_tend.pow 2).div (hAC_sq.const_mul (4 : ℝ)) (by norm_num)
    norm_num at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    rw [Set.mem_Ioi] at hg
    simp only [Pi.div_apply]
    rw [hratio_eq g hg]
    have hAC_pos : 0 < inversiveDist 1 1 (2 + g) := by
      apply arcosh_pos_of_one_lt
      unfold inversiveArg; nlinarith
    field_simp [hg.ne', hAC_pos.ne']
  · intro g hg
    rw [hratio_eq g hg]
    set hAC := inversiveDist 1 1 (2 + g) with hhAC_def
    set hAB := inversiveDist 1 1 (4 + 2 * g) with hhAB_def
    have hAC_arg : 1 < inversiveArg 1 1 (2 + g) := by unfold inversiveArg; nlinarith
    have hAB_arg : 1 < inversiveArg 1 1 (4 + 2 * g) := by unfold inversiveArg; nlinarith
    have hAC_pos : 0 < hAC := arcosh_pos_of_one_lt hAC_arg
    have hAB_pos : 0 < hAB := arcosh_pos_of_one_lt hAB_arg
    have hcosh_diff : Real.cosh hAB - Real.cosh (2 * hAC) =
        (12 - (g ^ 2 + 4 * g) ^ 2) / 2 := by
      rw [hhAB_def, hhAC_def, inversiveDist, inversiveDist, cosh_two_mul,
          Real.cosh_arcosh hAB_arg.le, Real.cosh_arcosh hAC_arg.le]
      unfold inversiveArg
      ring
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h12 : (2 * Real.sqrt 3) ^ 2 = 12 := by nlinarith
    have hsq_id : (g + 2) ^ 2 - (1 + Real.sqrt 3) ^ 2 = (g ^ 2 + 4 * g) - 2 * Real.sqrt 3 := by
      nlinarith
    constructor
    · constructor
      · intro heq
        have hsq : hAB ^ 2 = (2 * hAC) ^ 2 := by
          have h4 : (4 : ℝ) * hAC ^ 2 ≠ 0 := by positivity
          have := (div_eq_one_iff_eq h4).mp heq
          linarith
        have hlin : hAB = 2 * hAC := by nlinarith
        have hch : Real.cosh hAB - Real.cosh (2 * hAC) = 0 := by rw [hlin, sub_self]
        rw [hcosh_diff] at hch
        have hquad : (g ^ 2 + 4 * g) ^ 2 = (2 * Real.sqrt 3) ^ 2 := by linarith
        have hpos1 : 0 < g ^ 2 + 4 * g := by positivity
        have hpos2 : 0 < 2 * Real.sqrt 3 := by positivity
        have hlin2 : g ^ 2 + 4 * g = 2 * Real.sqrt 3 := by nlinarith
        have hsq2 : (g + 2) ^ 2 = (1 + Real.sqrt 3) ^ 2 := by linarith
        nlinarith
      · intro hg_eq
        have hlin2 : g ^ 2 + 4 * g = 2 * Real.sqrt 3 := by
          have : (g + 2) ^ 2 = (1 + Real.sqrt 3) ^ 2 := by rw [hg_eq]; ring
          linarith
        have hch : Real.cosh hAB = Real.cosh (2 * hAC) := by
          have : (12 - (g ^ 2 + 4 * g) ^ 2) / 2 = 0 := by rw [hlin2]; nlinarith
          linarith
        have hlin : hAB = 2 * hAC :=
          cosh_strictMonoOn_Ici.injOn (Set.mem_Ici.mpr hAB_pos.le)
            (Set.mem_Ici.mpr (by linarith)) hch
        rw [hlin]
        have h4 : (4 : ℝ) * hAC ^ 2 ≠ 0 := by positivity
        field_simp [h4]
        ring
    · constructor
      · intro hgt
        have h4 : (0 : ℝ) < 4 * hAC ^ 2 := by positivity
        have hsq : (2 * hAC) ^ 2 < hAB ^ 2 := by
          have := (one_lt_div h4).mp hgt
          linarith
        have hlin : 2 * hAC < hAB := by nlinarith
        have hch : Real.cosh (2 * hAC) < Real.cosh hAB :=
          cosh_strictMonoOn_Ici (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr hAB_pos.le) hlin
        have hquad : (g ^ 2 + 4 * g) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by linarith
        have hpos1 : 0 < g ^ 2 + 4 * g := by positivity
        have hpos2 : 0 < 2 * Real.sqrt 3 := by positivity
        have hlin2 : g ^ 2 + 4 * g < 2 * Real.sqrt 3 := by
          have := (sq_lt_sq₀ hpos1.le hpos2.le).mp hquad
          exact this
        have hsq2 : (g + 2) ^ 2 < (1 + Real.sqrt 3) ^ 2 := by linarith
        have hlin3 : g + 2 < 1 + Real.sqrt 3 :=
          (sq_lt_sq₀ (by linarith) (by linarith)).mp hsq2
        linarith
      · intro hlt
        have hsq2 : (g + 2) ^ 2 < (1 + Real.sqrt 3) ^ 2 :=
          (sq_lt_sq₀ (by linarith) (by linarith)).mpr (by linarith)
        have hlin2 : g ^ 2 + 4 * g < 2 * Real.sqrt 3 := by linarith
        have hpos1 : 0 < g ^ 2 + 4 * g := by positivity
        have hquad : (g ^ 2 + 4 * g) ^ 2 < 12 := by
          have := (sq_lt_sq₀ hpos1.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)).mpr hlin2
          linarith
        have hch : Real.cosh (2 * hAC) < Real.cosh hAB := by linarith
        have hlin : 2 * hAC < hAB := by
          by_contra hge
          push Not at hge
          have := cosh_strictMonoOn_Ici.monotoneOn
            (Set.mem_Ici.mpr hAB_pos.le) (Set.mem_Ici.mpr (by linarith)) hge
          linarith
        have h4 : (0 : ℝ) < 4 * hAC ^ 2 := by positivity
        rw [one_lt_div h4]
        have hsq : (2 * hAC) ^ 2 < hAB ^ 2 :=
          (sq_lt_sq₀ (by positivity) hAB_pos.le).mpr hlin
        linarith

/-! ### Helper lemmas for `thm_5_5` (Schur dressing, Poynting, simple-path cycle resummation) -/

private lemma mem_simplePaths {ι : Type*} [DecidableEq ι] {R : Finset ι} {π : List ι} :
    π ∈ simplePaths R ↔ π ≠ [] ∧ π.Nodup ∧ ∀ x ∈ π, x ∈ R := by
  unfold simplePaths
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hπ⟩
    rw [Finset.mem_powerset] at hS
    split_ifs at hπ with hSne
    · rw [List.mem_toFinset, List.mem_permutations] at hπ
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        rw [hnil] at hπ
        have hnilS : S.toList = [] := (List.Perm.nil_eq hπ).symm
        rcases hSne with ⟨x, hx⟩
        have : x ∈ S.toList := Finset.mem_toList.mpr hx
        rw [hnilS] at this
        simp at this
      · exact hπ.nodup_iff.mpr (Finset.nodup_toList S)
      · intro x hx
        exact hS (Finset.mem_toList.mp (hπ.subset hx))
    · simp at hπ
  · rintro ⟨hne, hnodup, hsub⟩
    refine ⟨π.toFinset, Finset.mem_powerset.mpr (fun x hx => hsub x (List.mem_toFinset.mp hx)), ?_⟩
    have hSne : π.toFinset.Nonempty := by
      cases π with
      | nil => exact absurd rfl hne
      | cons a l => exact ⟨a, List.mem_toFinset.mpr (List.mem_cons_self)⟩
    simp only [hSne, ↓reduceIte, List.mem_toFinset, List.mem_permutations]
    rw [List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList π.toFinset)]
    intro x
    simp

private lemma simplePaths_filter_head_eq {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {c : ι} (hc : c ∈ S) :
    (simplePaths S).filter (fun l => l.head? = some c) =
      insert [c] ((simplePaths (S.erase c)).image (List.cons c)) := by
  ext π
  simp only [Finset.mem_filter, mem_simplePaths, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨hne, hnodup, hsub⟩, hhead⟩
    cases π with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil => exact Or.inl rfl
      | cons d tl =>
        right
        refine ⟨d :: tl, ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hnodup).2, ?_⟩, rfl⟩
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hsub x (List.mem_cons_of_mem a hx)⟩
        intro hxa
        subst hxa
        exact (List.nodup_cons.mp hnodup).1 hx
  · rintro (rfl | ⟨π', ⟨hne', hnodup', hsub'⟩, rfl⟩)
    · refine ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton c, ?_⟩, rfl⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hc
    · refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨?_, hnodup'⟩, ?_⟩, rfl⟩
      · intro hc_mem
        exact (Finset.mem_erase.mp (hsub' c hc_mem)).1 rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc
        · exact Finset.mem_of_mem_erase (hsub' x hx')

private lemma simplePaths_chain_induction {ι R_op : Type*} [DecidableEq ι] [Ring R_op]
    (G_cA : ι → R_op) (G_rel : ι → ι → R_op)
    (T_dress : Finset ι → ι → R_op) (F_cA : Finset ι → ι → R_op)
    (h_FcA_step : ∀ (R : Finset ι) (c : ι), c ∉ R →
      F_cA R c = G_cA c + ∑ d ∈ R, G_rel c d * T_dress (R.erase d) d * F_cA (R.erase d) d) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → ∀ c ∈ S,
      T_dress (S.erase c) c * F_cA (S.erase c) c =
        ∑ π ∈ (simplePaths S).filter (fun l => l.head? = some c),
          dressedChain G_cA G_rel T_dress S π := by
  intro n
  induction n with
  | zero =>
    intro S hcard c hc
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  | succ n ih =>
    intro S hcard c hc
    have hcard_erase : (S.erase c).card = n := by
      have := Finset.card_erase_of_mem hc
      omega
    rw [h_FcA_step (S.erase c) c (Finset.notMem_erase c S), mul_add, Finset.mul_sum]
    have hsum_step :
        ∑ d ∈ S.erase c,
          T_dress (S.erase c) c *
            (G_rel c d * T_dress ((S.erase c).erase d) d * F_cA ((S.erase c).erase d) d) =
        ∑ d ∈ S.erase c,
          ∑ π' ∈ (simplePaths (S.erase c)).filter (fun l => l.head? = some d),
            dressedChain G_cA G_rel T_dress S (c :: π') := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hih := ih (S.erase c) hcard_erase d hd
      calc T_dress (S.erase c) c *
            (G_rel c d * T_dress ((S.erase c).erase d) d * F_cA ((S.erase c).erase d) d)
          = (T_dress (S.erase c) c * G_rel c d) *
              (T_dress ((S.erase c).erase d) d * F_cA ((S.erase c).erase d) d) := by
                simp only [mul_assoc]
        _ = (T_dress (S.erase c) c * G_rel c d) *
              ∑ π' ∈ (simplePaths (S.erase c)).filter (fun l => l.head? = some d),
                dressedChain G_cA G_rel T_dress (S.erase c) π' := by rw [hih]
        _ = ∑ π' ∈ (simplePaths (S.erase c)).filter (fun l => l.head? = some d),
              (T_dress (S.erase c) c * G_rel c d) *
                dressedChain G_cA G_rel T_dress (S.erase c) π' := Finset.mul_sum _ _ _
        _ = ∑ π' ∈ (simplePaths (S.erase c)).filter (fun l => l.head? = some d),
              dressedChain G_cA G_rel T_dress S (c :: π') := by
                refine Finset.sum_congr rfl (fun π' hπ' => ?_)
                rw [Finset.mem_filter] at hπ'
                cases π' with
                | nil => simp at hπ'
                | cons d' rest =>
                  simp only [List.head?_cons, Option.some.injEq] at hπ'
                  rcases hπ' with ⟨_, rfl⟩
                  rfl
    rw [hsum_step]
    have hfiber :
        ∑ d ∈ S.erase c,
          ∑ π' ∈ (simplePaths (S.erase c)).filter (fun l => l.head? = some d),
            dressedChain G_cA G_rel T_dress S (c :: π') =
        ∑ π' ∈ simplePaths (S.erase c), dressedChain G_cA G_rel T_dress S (c :: π') := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext π'
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hπ', _⟩; exact hπ'
        · intro hπ'
          have hmem := mem_simplePaths.mp hπ'
          cases π' with
          | nil => exact absurd rfl hmem.1
          | cons d rest =>
            exact ⟨d, hmem.2.2 d List.mem_cons_self, hπ', rfl⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π' h1 h2
        rw [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        exact hne (Option.some.inj h2.2)
    rw [hfiber, simplePaths_filter_head_eq S hc]
    have hnotmem : [c] ∉ (simplePaths (S.erase c)).image (List.cons c) := by
      rw [Finset.mem_image]
      rintro ⟨π', hπ', heq⟩
      have hnil : π' = [] := List.cons.inj heq |>.2
      exact (mem_simplePaths.mp hπ').1 hnil
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    rfl

theorem thm_5_5_schur_dressing_and_poynting_proved :
    (∀ {H_A H_B H_R H_c : Type*}
      [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
      [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
      [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
      [NormedAddCommGroup H_c] [InnerProductSpace ℂ H_c] [CompleteSpace H_c]
      (G_BA : H_A →L[ℂ] H_B) (G_Bc : H_c →L[ℂ] H_B) (G_BR : H_R →L[ℂ] H_B)
      (G_cA : H_A →L[ℂ] H_c) (G_RA : H_A →L[ℂ] H_R)
      (G_cc : H_c →L[ℂ] H_c) (G_cR : H_R →L[ℂ] H_c)
      (G_Rc : H_c →L[ℂ] H_R) (G_RR : H_R →L[ℂ] H_R)
      (χ_R Q_R : (H_R →L[ℂ] H_R)ˣ) (χ_c : (H_c →L[ℂ] H_c)ˣ) (T_c : H_c →L[ℂ] H_c),
      let F_BA : H_A →L[ℂ] H_B := G_BA + G_BR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_RA)
      let F_Bc : H_c →L[ℂ] H_B := G_Bc + G_BR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)
      let F_cA : H_A →L[ℂ] H_c := G_cA + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_RA)
      let S_c : H_c →L[ℂ] H_c := G_cc + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)
      (Q_R : H_R →L[ℂ] H_R) = ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) - G_RR →
      T_c * (((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) - S_c) = 1 →
      ∀ (J_A : H_A) (J_c : H_c) (J_R : H_R),
        ((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) J_c - G_cc J_c - G_cR J_R = G_cA J_A →
        ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) J_R - G_Rc J_c - G_RR J_R = G_RA J_A →
        J_c = T_c (F_cA J_A) ∧
        G_BA J_A + G_Bc J_c + G_BR J_R = (F_BA + F_Bc.comp (T_c.comp F_cA)) J_A) ∧
    (∀ {H_R H_c : Type*}
      [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
      [NormedAddCommGroup H_c] [InnerProductSpace ℂ H_c] [CompleteSpace H_c]
      (G_cc : H_c →L[ℂ] H_c) (G_cR : H_R →L[ℂ] H_c)
      (G_Rc : H_c →L[ℂ] H_R) (G_RR : H_R →L[ℂ] H_R)
      (χ_R Q_R : (H_R →L[ℂ] H_R)ˣ),
      (Q_R : H_R →L[ℂ] H_R) = ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) - G_RR →
      (∀ (Jc : H_c) (JR : H_R),
        0 ≤ (⟪Jc, G_cc Jc + G_cR JR⟫_ℂ + ⟪JR, G_Rc Jc + G_RR JR⟫_ℂ).im) →
      (∀ E : H_R, 0 ≤ imQuad (χ_R : H_R →L[ℂ] H_R) E) →
      ∀ Jc : H_c, 0 ≤ imQuad (G_cc + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)) Jc) ∧
    (∀ {ι R_op : Type*} [DecidableEq ι] [Ring R_op]
      (G_BA : R_op) (G_Bc G_cA : ι → R_op) (G_rel : ι → ι → R_op)
      (T_dress : Finset ι → ι → R_op) (F_BA : Finset ι → R_op) (F_cA : Finset ι → ι → R_op),
      F_BA ∅ = G_BA →
      (∀ R : Finset ι, F_BA R = G_BA + ∑ c ∈ R, G_Bc c * T_dress (R.erase c) c * F_cA (R.erase c) c) →
      (∀ c : ι, F_cA ∅ c = G_cA c) →
      (∀ (R : Finset ι) (c : ι), c ∉ R →
        F_cA R c = G_cA c + ∑ d ∈ R, G_rel c d * T_dress (R.erase d) d * F_cA (R.erase d) d) →
      ∀ R : Finset ι,
        F_BA R - G_BA = ∑ π ∈ simplePaths R, dressedPathProd G_Bc G_cA G_rel T_dress R π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H_A H_B H_R H_c _ _ _ _ _ _ _ _ _ _ _ _
      G_BA G_Bc G_BR G_cA G_RA G_cc G_cR G_Rc G_RR χ_R Q_R χ_c T_c
      F_BA F_Bc F_cA S_c hQ_R hTc J_A J_c J_R h_eq_c h_eq_R
    have hQR_app : (Q_R : H_R →L[ℂ] H_R) J_R = G_RA J_A + G_Rc J_c := by
      rw [hQ_R, sub_apply]
      abel_nf at h_eq_R ⊢
      exact eq_add_of_sub_eq' (by rw [← h_eq_R]; abel)
    have hJR_eq : J_R = ((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_RA J_A) +
        ((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_Rc J_c) := by
      have hinv : ((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) ((Q_R : H_R →L[ℂ] H_R) J_R) = J_R := by
        have hmul : (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) * (Q_R : H_R →L[ℂ] H_R)) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        exact congrFun (congrArg DFunLike.coe hmul) J_R
      rw [← hinv, hQR_app, map_add]
    have hSchur : (((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) - S_c) J_c = F_cA J_A := by
      dsimp only [S_c, F_cA]
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
      rw [hJR_eq, map_add] at h_eq_c
      calc ((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) J_c -
            (G_cc J_c + G_cR (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_Rc J_c)))
          = (((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) J_c - G_cc J_c -
              (G_cR (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_RA J_A)) +
                G_cR (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_Rc J_c)))) +
              G_cR (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_RA J_A)) := by abel
        _ = G_cA J_A + G_cR (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_RA J_A)) := by
              rw [h_eq_c]
    have hJc_eq : J_c = T_c (F_cA J_A) := by
      have h1 : T_c ((((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) - S_c) J_c) = J_c :=
        congrFun (congrArg DFunLike.coe hTc) J_c
      rw [hSchur] at h1
      exact h1.symm
    refine ⟨hJc_eq, ?_⟩
    rw [hJR_eq, map_add, hJc_eq]
    dsimp only [F_BA, F_Bc]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    abel
  · intro H_R H_c _ _ _ _ _ _ G_cc G_cR G_Rc G_RR χ_R Q_R hQ_R hPoynting hχ_pos Jc
    set JR : H_R := ((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) (G_Rc Jc)
    set E : H_R := ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) JR
    have hJR_eq_χE : (χ_R : H_R →L[ℂ] H_R) E = JR := by
      have hmul : ((χ_R : H_R →L[ℂ] H_R) * ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact congrFun (congrArg DFunLike.coe hmul) JR
    have hQR_JR : (Q_R : H_R →L[ℂ] H_R) JR = G_Rc Jc := by
      have hmul : ((Q_R : H_R →L[ℂ] H_R) * ((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact congrFun (congrArg DFunLike.coe hmul) (G_Rc Jc)
    have hG_sum : G_Rc Jc + G_RR JR = E := by
      rw [hQ_R, sub_apply] at hQR_JR
      dsimp only [E]
      rw [← hQR_JR]
      abel
    have hrad : 0 ≤ (⟪Jc, G_cc Jc + G_cR JR⟫_ℂ).im + (⟪(χ_R : H_R →L[ℂ] H_R) E, E⟫_ℂ).im := by
      rw [hJR_eq_χE, ← Complex.add_im, ← hG_sum]
      exact hPoynting Jc JR
    have him_conj : (⟪(χ_R : H_R →L[ℂ] H_R) E, E⟫_ℂ).im = -imQuad (χ_R : H_R →L[ℂ] H_R) E := by
      unfold imQuad
      have hsym : ⟪(χ_R : H_R →L[ℂ] H_R) E, E⟫_ℂ = starRingEnd ℂ ⟪E, (χ_R : H_R →L[ℂ] H_R) E⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hsym, Complex.conj_im]
    have hχE := hχ_pos E
    unfold imQuad
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    change 0 ≤ (⟪Jc, G_cc Jc + G_cR JR⟫_ℂ).im
    rw [him_conj] at hrad
    linarith
  · intro ι R_op _ _ G_BA G_Bc G_cA G_rel T_dress F_BA F_cA _ hFBA _ hFcA R
    have hsub : F_BA R - G_BA =
        ∑ c ∈ R, G_Bc c * (T_dress (R.erase c) c * F_cA (R.erase c) c) := by
      rw [hFBA R, add_sub_cancel_left]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp only [mul_assoc]
    rw [hsub]
    have hstep : ∑ c ∈ R, G_Bc c * (T_dress (R.erase c) c * F_cA (R.erase c) c) =
        ∑ c ∈ R, ∑ π ∈ (simplePaths R).filter (fun l => l.head? = some c),
          dressedPathProd G_Bc G_cA G_rel T_dress R π := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [simplePaths_chain_induction G_cA G_rel T_dress F_cA hFcA R.card R rfl c hc,
          Finset.mul_sum]
      refine Finset.sum_congr rfl (fun π hπ => ?_)
      rw [Finset.mem_filter] at hπ
      cases π with
      | nil => simp at hπ
      | cons c' rest =>
        simp only [List.head?_cons, Option.some.injEq] at hπ
        rcases hπ with ⟨_, rfl⟩
        rfl
    rw [hstep, ← Finset.sum_biUnion]
    · congr 1
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hπ, _⟩; exact hπ
      · intro hπ
        have hmem := mem_simplePaths.mp hπ
        cases π with
        | nil => exact absurd rfl hmem.1
        | cons c rest =>
          exact ⟨c, hmem.2.2 c List.mem_cons_self, hπ, rfl⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      exact hne (Option.some.inj h2.2)

/-! ### Helper lemmas for `thm_5_6` (complex polynomial anti-concentration on arcs of `S¹`) -/

private lemma norm_exp_I_sub_exp_I (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hmid : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ)) := by
    have hsin : 2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ) =
        Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : -(((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) := by ring
      have h2 : (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) := by ring
      rw [h1, h2]
      calc 2 * Complex.I * ((Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) * Complex.I / 2)
          = (Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) * Complex.I ^ 2 := by ring
        _ = _ := by rw [hI2]; ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hmid, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma single_root_arc_measure {a b ε : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    (hε : 0 < ε) (r : ℂ) :
    volume {θ : ℝ | θ ∈ Set.Icc a b ∧ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ < ε} ≤
      ENNReal.ofReal (4 * Real.pi * ε) := by
  set S : Set ℝ := {θ : ℝ | θ ∈ Set.Icc a b ∧ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ < ε}
  by_cases hne : S.Nonempty
  · rcases hne with ⟨θ₀, hθ₀_Icc, hθ₀_lt⟩
    have hchord : ∀ t₁ t₂ : ℝ, |t₁ - t₂| ≤ Real.pi →
        (2 / Real.pi) * |t₁ - t₂| ≤
          ‖Complex.exp (Complex.I * (t₁ : ℂ)) - Complex.exp (Complex.I * (t₂ : ℂ))‖ := by
      intro t₁ t₂ hle
      rw [norm_exp_I_sub_exp_I]
      have habs_sin : |Real.sin ((t₁ - t₂) / 2)| = Real.sin (|t₁ - t₂| / 2) := by
        have hpi := Real.pi_pos
        rcases le_total 0 (t₁ - t₂) with h0 | h0
        · rw [abs_of_nonneg h0] at hle ⊢
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
        · have hneg : (t₁ - t₂) / 2 = -(|t₁ - t₂| / 2) := by rw [abs_of_nonpos h0]; ring
          rw [hneg, Real.sin_neg, abs_neg,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
      rw [habs_sin]
      have hbound := Real.mul_le_sin (by positivity : 0 ≤ |t₁ - t₂| / 2) (by linarith : |t₁ - t₂| / 2 ≤ Real.pi / 2)
      linarith
    have hsub : S ⊆ Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
        (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
         Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)) := by
      intro θ ⟨hθ_Icc, hθ_lt⟩
      have hdist : ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ₀ : ℂ))‖ < 2 * ε := by
        calc ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ₀ : ℂ))‖
            = ‖(Complex.exp (Complex.I * (θ : ℂ)) - r) + (r - Complex.exp (Complex.I * (θ₀ : ℂ)))‖ := by
                ring_nf
          _ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ + ‖r - Complex.exp (Complex.I * (θ₀ : ℂ))‖ :=
                norm_add_le _ _
          _ = ‖Complex.exp (Complex.I * (θ : ℂ)) - r‖ + ‖Complex.exp (Complex.I * (θ₀ : ℂ)) - r‖ := by
                rw [norm_sub_rev r (Complex.exp (Complex.I * (θ₀ : ℂ)))]
          _ < ε + ε := add_lt_add hθ_lt hθ₀_lt
          _ = 2 * ε := by ring
      have hdiff_le : |θ - θ₀| ≤ 2 * Real.pi := by
        rw [abs_le]
        constructor <;> linarith [hθ_Icc.1, hθ_Icc.2, hθ₀_Icc.1, hθ₀_Icc.2]
      by_cases hle : |θ - θ₀| ≤ Real.pi
      · left
        have hc := hchord θ θ₀ hle
        have hpi : 0 < Real.pi := Real.pi_pos
        have habs_lt : |θ - θ₀| < Real.pi * ε := by
          have : (2 / Real.pi) * |θ - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
          have h2 : |θ - θ₀| < (2 * ε) / (2 / Real.pi) := (lt_div_iff₀' (by positivity)).mpr this
          have h3 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
          linarith
        rw [abs_lt] at habs_lt
        exact ⟨by linarith, by linarith⟩
      · right
        push Not at hle
        rcases lt_or_gt_of_ne (show θ - θ₀ ≠ 0 by intro h0; rw [h0, abs_zero] at hle; linarith [Real.pi_pos]) with hneg | hpos
        · right
          have h1 : Real.pi < θ₀ - θ := by rw [abs_of_neg hneg] at hle; linarith
          have h2 : θ₀ - θ ≤ 2 * Real.pi := by linarith [hθ_Icc.1, hθ₀_Icc.2]
          have hshift : |(θ + 2 * Real.pi) - θ₀| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith
          have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (θ : ℂ)) := by
            push_cast
            rw [mul_add, Complex.exp_add]
            have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
              rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
              exact Complex.exp_two_pi_mul_I
            rw [h2pi, mul_one]
          have hc := hchord (θ + 2 * Real.pi) θ₀ hshift
          rw [hexp] at hc
          have hpi : 0 < Real.pi := Real.pi_pos
          have habs_lt : |(θ + 2 * Real.pi) - θ₀| < Real.pi * ε := by
            have : (2 / Real.pi) * |(θ + 2 * Real.pi) - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
            have h3 : |(θ + 2 * Real.pi) - θ₀| < (2 * ε) / (2 / Real.pi) :=
              (lt_div_iff₀' (by positivity)).mpr this
            have h4 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
            linarith
          rw [abs_lt] at habs_lt
          exact ⟨by linarith, by linarith⟩
        · left
          have h1 : Real.pi < θ - θ₀ := by rw [abs_of_pos hpos] at hle; linarith
          have h2 : θ - θ₀ ≤ 2 * Real.pi := by linarith [hθ_Icc.2, hθ₀_Icc.1]
          have hshift : |(θ - 2 * Real.pi) - θ₀| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith
          have hexp : Complex.exp (Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (θ : ℂ)) := by
            push_cast
            rw [mul_sub, Complex.exp_sub]
            have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
              rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
              exact Complex.exp_two_pi_mul_I
            rw [h2pi, div_one]
          have hc := hchord (θ - 2 * Real.pi) θ₀ hshift
          rw [hexp] at hc
          have hpi : 0 < Real.pi := Real.pi_pos
          have habs_lt : |(θ - 2 * Real.pi) - θ₀| < Real.pi * ε := by
            have : (2 / Real.pi) * |(θ - 2 * Real.pi) - θ₀| < 2 * ε := lt_of_le_of_lt hc hdist
            have h3 : |(θ - 2 * Real.pi) - θ₀| < (2 * ε) / (2 / Real.pi) :=
              (lt_div_iff₀' (by positivity)).mpr this
            have h4 : (2 * ε) / (2 / Real.pi) = Real.pi * ε := by field_simp [hpi.ne']
            linarith
          rw [abs_lt] at habs_lt
          exact ⟨by linarith, by linarith⟩
    calc volume S
        ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
            (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
             Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε))) := measure_mono hsub
      _ ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε)) +
            (volume (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi)) +
             volume (Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε))) := by
          calc volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε) ∪
                (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
                 Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)))
              ≤ volume (Set.Ioo (θ₀ - Real.pi * ε) (θ₀ + Real.pi * ε)) +
                  volume (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * ε) (θ₀ + 2 * Real.pi) ∪
                   Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * ε)) :=
                measure_union_le _ _
            _ ≤ _ := by gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (2 * Real.pi * ε) +
            (ENNReal.ofReal (Real.pi * ε) + ENNReal.ofReal (Real.pi * ε)) := by
          rw [Real.volume_Ioo, Real.volume_Ioc, Real.volume_Ico]
          congr 1
          · congr 1; ring
          · congr 1
            · congr 1; ring
            · congr 1; ring
      _ = ENNReal.ofReal (4 * Real.pi * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact bot_le

theorem thm_5_6_poly_anticoncentration_arc_proved :
    (∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      (2 / Real.pi) * |θ₁ - θ₂| ≤
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖) ∧
    (∀ (a b : ℝ) (n : ℕ) (roots : Fin n → ℂ) (ε : ℝ),
      a ≤ b → b - a ≤ 2 * Real.pi → 0 < ε →
      volume {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ≤
        ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε))) ∧
    (∀ (a b : ℝ) (N₀ : ℕ) (roots₁ roots₂ : (n : ℕ) → Fin n → ℂ) (ε : ℕ → ℝ),
      a < b → b - a ≤ 2 * Real.pi → (∀ n, 0 < ε n) →
      Summable (fun n : ℕ => if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) →
      (∑' n : ℕ, if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) < b - a →
      ∃ θ ∈ Set.Icc a b, ∀ n : ℕ, N₀ ≤ n →
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ ∧
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖) := by
  have hpart1 : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      (2 / Real.pi) * |θ₁ - θ₂| ≤
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ := by
    intro θ₁ θ₂ hle
    rw [norm_exp_I_sub_exp_I]
    have habs_sin : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin (|θ₁ - θ₂| / 2) := by
      have hpi := Real.pi_pos
      rcases le_total 0 (θ₁ - θ₂) with h0 | h0
      · rw [abs_of_nonneg h0] at hle ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · have hneg : (θ₁ - θ₂) / 2 = -(|θ₁ - θ₂| / 2) := by rw [abs_of_nonpos h0]; ring
        rw [hneg, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
    rw [habs_sin]
    have hbound := Real.mul_le_sin (by positivity : 0 ≤ |θ₁ - θ₂| / 2)
      (by linarith : |θ₁ - θ₂| / 2 ≤ Real.pi / 2)
    linarith
  have hpart2 : ∀ (a b : ℝ) (n : ℕ) (roots : Fin n → ℂ) (ε : ℝ),
      a ≤ b → b - a ≤ 2 * Real.pi → 0 < ε →
      volume {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ≤
        ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε)) := by
    intro a b n roots ε hab hlen hε
    have hsub : {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ⊆
        ⋃ j : Fin n, {θ : ℝ | θ ∈ Set.Icc a b ∧
          ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε} := by
      intro θ ⟨hIcc, hlt⟩
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      have hge : ∀ j : Fin n, ε ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ := by
        intro j
        have := hall j
        simp only [Set.mem_ofPred_eq, not_and, not_lt] at this
        exact this hIcc
      have hprod : ε ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ := by
        rw [norm_prod]
        calc ε ^ n = ∏ _j : Fin n, ε := by simp
          _ ≤ ∏ j : Fin n, ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ := by
            gcongr with j _
            exact hge j
      linarith
    calc volume {θ : ℝ | θ ∈ Set.Icc a b ∧
          ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n}
        ≤ volume (⋃ j : Fin n, {θ : ℝ | θ ∈ Set.Icc a b ∧
            ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε}) := measure_mono hsub
      _ ≤ ∑ j : Fin n, volume {θ : ℝ | θ ∈ Set.Icc a b ∧
            ‖Complex.exp (Complex.I * (θ : ℂ)) - roots j‖ < ε} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, ENNReal.ofReal (4 * Real.pi * ε) :=
          Finset.sum_le_sum (fun j _ => single_root_arc_measure hab hlen hε (roots j))
      _ = ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n), ENNReal.ofReal_natCast]
  refine ⟨hpart1, hpart2, ?_⟩
  intro a b N₀ roots₁ roots₂ ε hab hlen hε hsumm htsum
  let B : ℕ → Set ℝ := fun n =>
    if N₀ ≤ n then
      {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ < (ε n) ^ n} ∪
      {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖ < (ε n) ^ n}
    else ∅
  have hB_le : ∀ n : ℕ, volume (B n) ≤
      ENNReal.ofReal (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) := by
    intro n
    dsimp only [B]
    split_ifs with hn
    · calc volume _
          ≤ volume {θ : ℝ | θ ∈ Set.Icc a b ∧
              ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ < (ε n) ^ n} +
            volume {θ : ℝ | θ ∈ Set.Icc a b ∧
              ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖ < (ε n) ^ n} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε n)) +
            ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε n)) :=
            add_le_add (hpart2 a b n (roots₁ n) (ε n) hab.le hlen (hε n))
              (hpart2 a b n (roots₂ n) (ε n) hab.le hlen (hε n))
        _ = ENNReal.ofReal ((n : ℝ) * (8 * Real.pi * ε n)) := by
            rw [← ENNReal.ofReal_add (by have := hε n; positivity) (by have := hε n; positivity)]
            congr 1; ring
    · simp
  have hUnion_lt : volume (⋃ n : ℕ, B n) < volume (Set.Icc a b) := by
    have hnn : ∀ n : ℕ, 0 ≤ (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) := by
      intro n
      split_ifs
      · have := hε n; positivity
      · exact le_rfl
    calc volume (⋃ n : ℕ, B n)
        ≤ ∑' n : ℕ, volume (B n) := measure_iUnion_le B
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) :=
          ENNReal.tsum_le_tsum hB_le
      _ = ENNReal.ofReal (∑' n : ℕ, if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsumm).symm
      _ < ENNReal.ofReal (b - a) :=
          (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr htsum
      _ = volume (Set.Icc a b) := by rw [Real.volume_Icc]
  have hne : (Set.Icc a b \ ⋃ n : ℕ, B n).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact not_le_of_gt hUnion_lt (measure_mono hempty)
  rcases hne with ⟨θ, hθ_Icc, hθ_notB⟩
  refine ⟨θ, hθ_Icc, ?_⟩
  intro n hn
  have hnotBn : θ ∉ B n := fun h => hθ_notB (Set.mem_iUnion.mpr ⟨n, h⟩)
  dsimp only [B] at hnotBn
  simp only [hn, ↓reduceIte, Set.mem_union, not_or, Set.mem_ofPred_eq, not_and, not_lt] at hnotBn
  exact ⟨hnotBn.1 hθ_Icc, hnotBn.2 hθ_Icc⟩

/-! ### Helper lemmas for `thm_5_7` (principal-angle symmetric involution `W`) -/

private noncomputable def rankOneRecip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (w : H) : H →L[ℂ] H :=
  (innerSL ℂ (K.toFun w)).smulRight w

private lemma rankOneRecip_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (w x : H) :
    rankOneRecip K w x = ⟪K.toFun w, x⟫_ℂ • w :=
  rfl

private lemma isReciprocal_rankOneRecip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (w : H) :
    IsReciprocal K (rankOneRecip K w) := by
  unfold IsReciprocal transposeOp
  ext x
  apply ext_inner_left ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply]
  have hK_adj : ⟪y, K.toFun ((rankOneRecip K w).adjoint (K.toFun x))⟫_ℂ =
      starRingEnd ℂ ⟪K.toFun y, (rankOneRecip K w).adjoint (K.toFun x)⟫_ℂ := by
    have := K.inner_conj (K.toFun y) ((rankOneRecip K w).adjoint (K.toFun x))
    rw [K.involutive] at this
    exact this
  rw [hK_adj, ContinuousLinearMap.adjoint_inner_right, rankOneRecip_apply, rankOneRecip_apply,
      inner_smul_left, inner_smul_right]
  have h1 : ⟪K.toFun w, K.toFun y⟫_ℂ = starRingEnd ℂ ⟪w, y⟫_ℂ := K.inner_conj w y
  have h2 : ⟪w, K.toFun x⟫_ℂ = starRingEnd ℂ ⟪K.toFun w, x⟫_ℂ := by
    have := K.inner_conj (K.toFun w) x
    rw [K.involutive] at this
    exact this
  rw [h1, h2]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [inner_conj_symm, mul_comm]

private lemma transposeOp_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A + B) = transposeOp K A + transposeOp K B := by
  unfold transposeOp
  ext x
  simp [map_add]

private lemma transposeOp_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (A B : H →L[ℂ] H) :
    transposeOp K (A - B) = transposeOp K A - transposeOp K B := by
  unfold transposeOp
  ext x
  simp [map_sub]

private lemma transposeOp_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) :
    transposeOp K 0 = 0 := by
  unfold transposeOp
  ext x
  simp

private lemma isReciprocal_sum {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Conjugation H) (s : Finset ι)
    (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, IsReciprocal K (f i)) :
    IsReciprocal K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact transposeOp_zero K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    unfold IsReciprocal
    rw [transposeOp_add, hf a (Finset.mem_insert_self a s),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_sq_norm_orth {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero (fun i hi =>
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi)))
    have hpyth : ‖v a + ∑ i ∈ s, v i‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ i ∈ s, v i‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), hinner]
      simp
    rw [hpyth, ih (fun i hi j hj => horth i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj))]

private lemma bessel_suborthonormal {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (q : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪q i, q j⟫_ℂ = 0)
    (hnorm : ∀ i ∈ s, ‖q i‖ = 0 ∨ ‖q i‖ = 1) (x : H) :
    ∑ i ∈ s, ‖⟪q i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : H := ∑ i ∈ s, ⟪q i, x⟫_ℂ • q i
  have hp_sq : ‖p‖ ^ 2 = ∑ i ∈ s, ‖⟪q i, x⟫_ℂ‖ ^ 2 := by
    have horth' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪⟪q i, x⟫_ℂ • q i, ⟪q j, x⟫_ℂ • q j⟫_ℂ = 0 := by
      intro i hi j hj hij
      rw [inner_smul_left, inner_smul_right, horth i hi j hj hij, mul_zero, mul_zero]
    rw [sum_sq_norm_orth s _ horth']
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [norm_smul, mul_pow]
    rcases hnorm i hi with h0 | h1
    · have hqi : q i = 0 := norm_eq_zero.mp h0
      simp [hqi]
    · simp [h1]
  have hinner_px : ⟪p, x⟫_ℂ = ((∑ i ∈ s, ‖⟪q i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [p]
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_smul_left]
    have hmul : starRingEnd ℂ ⟪q i, x⟫_ℂ * ⟪q i, x⟫_ℂ = ((‖⟪q i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact hmul
  have hinner_xp_re : (⟪x, p⟫_ℂ).re = ∑ i ∈ s, ‖⟪q i, x⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm, hinner_px, Complex.conj_ofReal, Complex.ofReal_re]
  have hnonneg : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, hinner_xp_re, hp_sq] at hnonneg
  linarith

theorem thm_5_7_principal_angle_symmetric_involution_proved
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) {n : ℕ} {u v : Fin n → H} {σ : Fin n → ℝ}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hσ : ∀ j : Fin n, 0 ≤ σ j)
    (hgram : ∀ i j : Fin n, ⟪u i, v j⟫_ℂ = if i = j then (σ i : ℂ) else 0) :
    ∃ W : H →L[ℂ] H,
      IsReciprocal K W ∧
      ‖W‖ ≤ 1 ∧
      (∀ j : Fin n, W (K.toFun (u j)) = v j) ∧
      (∀ x : H, (∀ j : Fin n, ⟪K.toFun (u j), x⟫_ℂ = 0 ∧ ⟪K.toFun (v j), x⟫_ℂ = 0) →
        W x = 0) := by
  classical
  have hσ_le_one : ∀ j : Fin n, σ j ≤ 1 := by
    intro j
    have hcs := @norm_inner_le_norm ℂ _ _ _ _ (u j) (v j)
    rw [hgram j j] at hcs
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hσ j), hu.1 j, hv.1 j, mul_one] at hcs
    exact hcs
  have huv_eq_of_one : ∀ j : Fin n, σ j = 1 → u j = v j := by
    intro j h1
    have hsq : ‖u j - v j‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hu.1 j, hv.1 j, RCLike.re_eq_complex_re, hgram j j]
      simp only [↓reduceIte, Complex.ofReal_re, h1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  -- Symmetric and antisymmetric basis vectors e⁺, e⁻
  let ep : Fin n → H := fun j =>
    (((Real.sqrt (2 * (1 + σ j)))⁻¹ : ℝ) : ℂ) • (u j + v j)
  let em : Fin n → H := fun j =>
    if σ j = 1 then 0 else (((Real.sqrt (2 * (1 - σ j)))⁻¹ : ℝ) : ℂ) • (u j - v j)
  have hvu_gram : ∀ i j : Fin n, ⟪v i, u j⟫_ℂ = if i = j then (σ i : ℂ) else 0 := by
    intro i j
    rw [← inner_conj_symm, hgram j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hep_norm : ∀ j : Fin n, ‖ep j‖ = 1 := by
    intro j
    have hden_pos : 0 < 2 * (1 + σ j) := by linarith [hσ j]
    have hsq_uv : ‖u j + v j‖ ^ 2 = 2 * (1 + σ j) := by
      rw [norm_add_sq (𝕜 := ℂ), hu.1 j, hv.1 j, RCLike.re_eq_complex_re, hgram j j]
      simp only [↓reduceIte, Complex.ofReal_re]
      ring
    have hnorm_uv : ‖u j + v j‖ = Real.sqrt (2 * (1 + σ j)) := by
      rw [← hsq_uv, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [ep]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)),
        hnorm_uv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hden_pos).ne']
  have hem_norm : ∀ j : Fin n, ‖em j‖ = 0 ∨ ‖em j‖ = 1 := by
    intro j
    dsimp only [em]
    split_ifs with h1
    · left; simp
    · right
      have hlt : σ j < 1 := lt_of_le_of_ne (hσ_le_one j) h1
      have hden_pos : 0 < 2 * (1 - σ j) := by linarith
      have hsq_uv : ‖u j - v j‖ ^ 2 = 2 * (1 - σ j) := by
        rw [norm_sub_sq (𝕜 := ℂ), hu.1 j, hv.1 j, RCLike.re_eq_complex_re, hgram j j]
        simp only [↓reduceIte, Complex.ofReal_re]
        ring
      have hnorm_uv : ‖u j - v j‖ = Real.sqrt (2 * (1 - σ j)) := by
        rw [← hsq_uv, Real.sqrt_sq (norm_nonneg _)]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)),
          hnorm_uv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hden_pos).ne']
  have hinner_ep_ep : ∀ i j : Fin n, i ≠ j → ⟪ep i, ep j⟫_ℂ = 0 := by
    intro i j hij
    dsimp only [ep]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        hu.2 hij, hv.2 hij, hgram i j, hvu_gram i j]
    simp [hij]
  have hinner_em_em : ∀ i j : Fin n, i ≠ j → ⟪em i, em j⟫_ℂ = 0 := by
    intro i j hij
    dsimp only [em]
    split_ifs
    · simp
    · simp
    · simp
    · rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
          hu.2 hij, hv.2 hij, hgram i j, hvu_gram i j]
      simp [hij]
  have hinner_ep_em : ∀ i j : Fin n, ⟪ep i, em j⟫_ℂ = 0 := by
    intro i j
    dsimp only [ep, em]
    split_ifs
    · simp
    · rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right]
      by_cases hij : i = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
            hu.1 i, hv.1 i, hgram i i, hvu_gram i i]
        simp
      · rw [hu.2 hij, hv.2 hij, hgram i j, hvu_gram i j]
        simp [hij]
  -- Construct W = ∑ j, (rankOneRecip K (ep j) - rankOneRecip K (em j))
  let W : H →L[ℂ] H := ∑ j : Fin n, (rankOneRecip K (ep j) - rankOneRecip K (em j))
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · -- Reciprocity
    refine isReciprocal_sum K Finset.univ _ (fun j _ => ?_)
    unfold IsReciprocal
    rw [transposeOp_sub, isReciprocal_rankOneRecip K (ep j), isReciprocal_rankOneRecip K (em j)]
  · -- Contraction ‖W‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    -- Index the 2n basis vectors by Fin n ⊕ Fin n
    let e : Fin n ⊕ Fin n → H := Sum.elim ep em
    let sgn : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
    have hWx_eq : W x = ∑ a : Fin n ⊕ Fin n, (sgn a * ⟪K.toFun (e a), x⟫_ℂ) • e a := by
      dsimp only [W]
      rw [sum_apply, Fintype.sum_sum_type]
      simp only [sub_apply, rankOneRecip_apply, e, sgn, Sum.elim_inl,
        Sum.elim_inr, one_mul, neg_mul, neg_smul]
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, Finset.sum_neg_distrib]
    have he_orth : ∀ a ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
        ∀ b ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), a ≠ b → ⟪e a, e b⟫_ℂ = 0 := by
      intro a _ b _ hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact hinner_ep_ep i j (fun h => hab (congrArg Sum.inl h))
        | inr j => exact hinner_ep_em i j
      | inr i =>
        cases b with
        | inl j =>
          dsimp only [e]
          rw [← inner_conj_symm]
          simp only [Sum.elim_inl, Sum.elim_inr, hinner_ep_em j i, map_zero]
        | inr j => exact hinner_em_em i j (fun h => hab (congrArg Sum.inr h))
    have he_norm : ∀ a ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), ‖e a‖ = 0 ∨ ‖e a‖ = 1 := by
      intro a _
      cases a with
      | inl i => exact Or.inr (hep_norm i)
      | inr i => exact hem_norm i
    have hKe_orth : ∀ a ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
        ∀ b ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), a ≠ b →
        ⟪K.toFun (e a), K.toFun (e b)⟫_ℂ = 0 := by
      intro a ha b hb hab
      rw [K.inner_conj, he_orth a ha b hb hab, map_zero]
    have hKe_norm : ∀ a ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
        ‖K.toFun (e a)‖ = 0 ∨ ‖K.toFun (e a)‖ = 1 := by
      intro a ha
      have hKnorm : ‖K.toFun (e a)‖ = ‖e a‖ := by
        have hsq : ‖K.toFun (e a)‖ ^ 2 = ‖e a‖ ^ 2 := by
          have h1 : (⟪K.toFun (e a), K.toFun (e a)⟫_ℂ).re = (⟪e a, e a⟫_ℂ).re := by
            rw [K.inner_conj, Complex.conj_re]
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
          simpa [← Complex.ofReal_pow] using h1
        nlinarith [norm_nonneg (K.toFun (e a)), norm_nonneg (e a)]
      rw [hKnorm]
      exact he_norm a ha
    have hsq_le : ‖W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hWx_eq]
      have hterm_orth : ∀ a ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
          ∀ b ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), a ≠ b →
          ⟪(sgn a * ⟪K.toFun (e a), x⟫_ℂ) • e a, (sgn b * ⟪K.toFun (e b), x⟫_ℂ) • e b⟫_ℂ = 0 := by
        intro a ha b hb hab
        rw [inner_smul_left, inner_smul_right, he_orth a ha b hb hab, mul_zero, mul_zero]
      rw [sum_sq_norm_orth Finset.univ _ hterm_orth]
      calc ∑ a : Fin n ⊕ Fin n, ‖(sgn a * ⟪K.toFun (e a), x⟫_ℂ) • e a‖ ^ 2
          ≤ ∑ a : Fin n ⊕ Fin n, ‖⟪K.toFun (e a), x⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            rw [norm_smul, norm_mul, mul_pow, mul_pow]
            have hsgn_norm : ‖sgn a‖ = 1 := by
              cases a <;> simp [sgn]
            rw [hsgn_norm, one_pow, one_mul]
            rcases he_norm a (Finset.mem_univ a) with h0 | h1
            · rw [h0]; simp
            · rw [h1]; simp
        _ ≤ ‖x‖ ^ 2 := bessel_suborthonormal Finset.univ (fun a => K.toFun (e a)) hKe_orth hKe_norm x
    nlinarith [norm_nonneg (W x), norm_nonneg x]
  · -- W (K u_j) = v_j
    intro j
    dsimp only [W]
    rw [sum_apply]
    have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ j →
        (rankOneRecip K (ep i) - rankOneRecip K (em i)) (K.toFun (u j)) = 0 := by
      intro i _ hij
      rw [sub_apply, rankOneRecip_apply, rankOneRecip_apply,
          K.inner_conj, K.inner_conj]
      have h1 : ⟪ep i, u j⟫_ℂ = 0 := by
        dsimp only [ep]
        rw [inner_smul_left, inner_add_left, hu.2 hij, hvu_gram i j]
        simp [hij]
      have h2 : ⟪em i, u j⟫_ℂ = 0 := by
        dsimp only [em]
        split_ifs
        · simp
        · rw [inner_smul_left, inner_sub_left, hu.2 hij, hvu_gram i j]
          simp [hij]
      rw [h1, h2]
      simp
    rw [Finset.sum_eq_single j (fun i hi hij => hterm_zero i hi hij) (fun h => absurd (Finset.mem_univ j) h)]
    rw [sub_apply, rankOneRecip_apply, rankOneRecip_apply,
        K.inner_conj, K.inner_conj]
    have hden_p : 0 < 2 * (1 + σ j) := by linarith [hσ j]
    have hsq_p : Real.sqrt (2 * (1 + σ j)) ≠ 0 := (Real.sqrt_pos.mpr hden_p).ne'
    have hterm_p : starRingEnd ℂ ⟪ep j, u j⟫_ℂ • ep j = ((1 / 2 : ℝ) : ℂ) • (u j + v j) := by
      have hin : ⟪ep j, u j⟫_ℂ = (((Real.sqrt (2 * (1 + σ j)))⁻¹ * (1 + σ j) : ℝ) : ℂ) := by
        dsimp only [ep]
        rw [inner_smul_left, inner_add_left, inner_self_eq_norm_sq_to_K, hu.1 j, hvu_gram j j]
        simp [mul_comm]
      rw [hin, Complex.conj_ofReal]
      dsimp only [ep]
      rw [smul_smul]
      congr 1
      norm_cast
      field_simp [hsq_p]
      exact (Real.sq_sqrt hden_p.le).symm
    by_cases h1 : σ j = 1
    · have hem0 : em j = 0 := by dsimp only [em]; simp [h1]
      rw [hterm_p, hem0, inner_zero_left, map_zero, zero_smul, sub_zero, huv_eq_of_one j h1]
      rw [← two_smul ℂ (v j), smul_smul]
      norm_num
    · have hlt : σ j < 1 := lt_of_le_of_ne (hσ_le_one j) h1
      have hden_m : 0 < 2 * (1 - σ j) := by linarith
      have hsq_m : Real.sqrt (2 * (1 - σ j)) ≠ 0 := (Real.sqrt_pos.mpr hden_m).ne'
      have hterm_m : starRingEnd ℂ ⟪em j, u j⟫_ℂ • em j = ((1 / 2 : ℝ) : ℂ) • (u j - v j) := by
        have hin : ⟪em j, u j⟫_ℂ = (((Real.sqrt (2 * (1 - σ j)))⁻¹ * (1 - σ j) : ℝ) : ℂ) := by
          dsimp only [em]
          simp only [h1, ↓reduceIte]
          rw [inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K, hu.1 j, hvu_gram j j]
          simp [mul_comm]
        rw [hin, Complex.conj_ofReal]
        dsimp only [em]
        simp only [h1, ↓reduceIte]
        rw [smul_smul]
        congr 1
        norm_cast
        field_simp [hsq_m]
        exact (Real.sq_sqrt hden_m.le).symm
      rw [hterm_p, hterm_m, ← smul_sub]
      have hsub : (u j + v j) - (u j - v j) = (2 : ℂ) • v j := by
        rw [two_smul]
        abel
      rw [hsub, smul_smul]
      norm_num
  · -- Vanishing on orthogonal complement
    intro x hx
    dsimp only [W]
    rw [sum_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [sub_apply, rankOneRecip_apply, rankOneRecip_apply]
    have h1 : ⟪K.toFun (ep j), x⟫_ℂ = 0 := by
      dsimp only [ep]
      rw [map_smulₛₗ, map_add, inner_smul_left, inner_add_left, (hx j).1, (hx j).2,
          add_zero, mul_zero]
    have h2 : ⟪K.toFun (em j), x⟫_ℂ = 0 := by
      dsimp only [em]
      split_ifs
      · simp
      · rw [map_smulₛₗ, map_sub, inner_smul_left, inner_sub_left, (hx j).1, (hx j).2,
            sub_zero, mul_zero]
    rw [h1, h2]
    simp

/-! ### Helper lemmas for `thm_5_8` (Karamata weak-submajorization & `ln(1 + P e^{2u})`) -/

private lemma abel_sum_nonneg :
    ∀ (n : ℕ) (c w : Fin n → ℝ),
      Antitone c → (∀ i, 0 ≤ c i) →
      (∀ k : ℕ, k ≤ n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), w i) →
      0 ≤ ∑ i : Fin n, c i * w i
  | 0, _, _, _, _, _ => by simp
  | m + 1, c, w, hc_anti, hc_nn, hw_pref => by
    let c_last : ℝ := c (Fin.last m)
    let c' : Fin m → ℝ := fun i => c i.castSucc - c_last
    let w' : Fin m → ℝ := fun i => w i.castSucc
    have hsplit : ∑ i : Fin (m + 1), c i * w i =
        c_last * (∑ i : Fin (m + 1), w i) + ∑ i : Fin m, c' i * w' i := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      dsimp only [c', w', c_last]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit]
    have hfirst : 0 ≤ c_last * ∑ i : Fin (m + 1), w i := by
      have hall := hw_pref (m + 1) le_rfl
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => i.1 < m + 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact i.2
      rw [hfilt] at hall
      exact mul_nonneg (hc_nn (Fin.last m)) hall
    have hc'_anti : Antitone c' := fun i j hij =>
      sub_le_sub_right (hc_anti (Fin.castSucc_le_castSucc_iff.mpr hij)) c_last
    have hc'_nn : ∀ i : Fin m, 0 ≤ c' i := fun i =>
      sub_nonneg.mpr (hc_anti (Fin.le_last i.castSucc))
    have hw'_pref : ∀ k : ℕ, k ≤ m →
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), w' i := by
      intro k hk
      have h := hw_pref k (Nat.le_succ_of_le hk)
      have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k), w i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), w' i := by
        symm
        refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.castSucc_injective m heq
        · intro j hj
          rw [Finset.mem_filter] at hj
          have hjm : j.1 < m := lt_of_lt_of_le hj.2 hk
          refine ⟨⟨j.1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
        · intro i _; rfl
      rw [heq] at h
      exact h
    exact add_nonneg hfirst (abel_sum_nonneg m c' w' hc'_anti hc'_nn hw'_pref)

private lemma convex_monotone_subgradient {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hmono : Monotone φ) :
    ∃ d : ℝ → ℝ, Monotone d ∧ (∀ x, 0 ≤ d x) ∧ (∀ x y, d x * (y - x) ≤ φ y - φ x) := by
  let d : ℝ → ℝ := fun x => sInf ((fun y => slope φ x y) '' Set.Ioi x)
  have hS_ne : ∀ x : ℝ, ((fun y => slope φ x y) '' Set.Ioi x).Nonempty :=
    fun x => ⟨slope φ x (x + 1), x + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hS_bdd : ∀ x : ℝ, BddBelow ((fun y => slope φ x y) '' Set.Ioi x) := by
    intro x
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (le_of_lt hy))) (sub_pos.mpr hy).le
  have hd_nn : ∀ x : ℝ, 0 ≤ d x := by
    intro x
    refine le_csInf (hS_ne x) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (le_of_lt hy))) (sub_pos.mpr hy).le
  have hd_le_slope : ∀ {x y : ℝ}, x < y → d x ≤ slope φ x y :=
    fun {x y} hxy => csInf_le (hS_bdd x) ⟨y, hxy, rfl⟩
  have hslope_le_d : ∀ {z x : ℝ}, z < x → slope φ z x ≤ d x := by
    intro z x hzx
    refine le_csInf (hS_ne x) ?_
    rintro _ ⟨y, hxy, rfl⟩
    dsimp only
    rw [slope_def_field, slope_def_field]
    exact hconv.slope_mono_adjacent (Set.mem_univ z) (Set.mem_univ y) hzx hxy
  have hd_mono : Monotone d := by
    intro x₁ x₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_trans (hd_le_slope hlt) (hslope_le_d hlt)
  have hsubgrad : ∀ x y : ℝ, d x * (y - x) ≤ φ y - φ x := by
    intro x y
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have h1 := hslope_le_d hlt
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h1
      linarith
    · simp
    · have h1 := hd_le_slope hgt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h1
      linarith
  exact ⟨d, hd_mono, hd_nn, hsubgrad⟩

private lemma hasDerivAt_log_one_add_P_exp {P : ℝ} (hP : 0 < P) (u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (1 + P * Real.exp (2 * x)))
      (2 * P * Real.exp (2 * u) / (1 + P * Real.exp (2 * u))) u := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * 2) u := h1.exp
  have h3 : HasDerivAt (fun x : ℝ => 1 + P * Real.exp (2 * x)) (P * (Real.exp (2 * u) * 2)) u :=
    (h2.const_mul P).const_add 1
  have hpos : 0 < 1 + P * Real.exp (2 * u) := by positivity
  have h4 := h3.log hpos.ne'
  have hval : P * (Real.exp (2 * u) * 2) / (1 + P * Real.exp (2 * u)) =
      2 * P * Real.exp (2 * u) / (1 + P * Real.exp (2 * u)) := by ring
  rw [hval] at h4
  exact h4

private lemma hasDerivAt_deriv_log_one_add_P_exp {P : ℝ} (hP : 0 < P) (u : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * P * Real.exp (2 * x) / (1 + P * Real.exp (2 * x)))
      (4 * P * Real.exp (2 * u) / (1 + P * Real.exp (2 * u)) ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * 2) u := h1.exp
  have hnum : HasDerivAt (fun x : ℝ => 2 * P * Real.exp (2 * x))
      (2 * P * (Real.exp (2 * u) * 2)) u := h2.const_mul (2 * P)
  have hden : HasDerivAt (fun x : ℝ => 1 + P * Real.exp (2 * x))
      (P * (Real.exp (2 * u) * 2)) u := (h2.const_mul P).const_add 1
  have hpos : 0 < 1 + P * Real.exp (2 * u) := by positivity
  have hq := hnum.div hden hpos.ne'
  have hval : (2 * P * (Real.exp (2 * u) * 2) * (1 + P * Real.exp (2 * u)) -
      2 * P * Real.exp (2 * u) * (P * (Real.exp (2 * u) * 2))) /
      (1 + P * Real.exp (2 * u)) ^ 2 =
      4 * P * Real.exp (2 * u) / (1 + P * Real.exp (2 * u)) ^ 2 := by ring
  rw [hval] at hq
  exact hq

theorem thm_5_8_weyl_horn_capacity_majorization_proved :
    (∀ (n : ℕ) (a b : Fin n → ℝ) (φ : ℝ → ℝ),
      Antitone a → Antitone b →
      (∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b i) →
      ConvexOn ℝ Set.univ φ → Monotone φ →
      ∑ i : Fin n, φ (a i) ≤ ∑ i : Fin n, φ (b i)) ∧
    (∀ P : ℝ, 0 < P →
      ConvexOn ℝ Set.univ (fun u : ℝ => Real.log (1 + P * Real.exp (2 * u))) ∧
      Monotone (fun u : ℝ => Real.log (1 + P * Real.exp (2 * u)))) := by
  constructor
  · intro n a b φ ha_anti _ hpref hconv hmono
    rcases convex_monotone_subgradient hconv hmono with ⟨d, hd_mono, hd_nn, hsubgrad⟩
    have hc_anti : Antitone (fun i : Fin n => d (a i)) := fun i j hij => hd_mono (ha_anti hij)
    have hc_nn : ∀ i : Fin n, 0 ≤ d (a i) := fun i => hd_nn (a i)
    have hw_pref : ∀ k : ℕ, k ≤ n →
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (b i - a i) := by
      intro k hk
      rw [Finset.sum_sub_distrib, sub_nonneg]
      exact hpref k hk
    have habel := abel_sum_nonneg n (fun i => d (a i)) (fun i => b i - a i) hc_anti hc_nn hw_pref
    have hle : ∑ i : Fin n, d (a i) * (b i - a i) ≤ ∑ i : Fin n, (φ (b i) - φ (a i)) :=
      Finset.sum_le_sum (fun i _ => hsubgrad (a i) (b i))
    rw [Finset.sum_sub_distrib] at hle
    linarith
  · intro P hP
    constructor
    · apply convexOn_of_deriv2_nonneg convex_univ
      · exact Continuous.continuousOn
          (Continuous.log (by fun_prop) (fun u => (by positivity : 1 + P * Real.exp (2 * u) ≠ 0)))
      · exact (fun u _ => (hasDerivAt_log_one_add_P_exp hP u).differentiableAt.differentiableWithinAt)
      · intro u _
        have hderiv_eq : deriv (fun x : ℝ => Real.log (1 + P * Real.exp (2 * x))) =
            fun x : ℝ => 2 * P * Real.exp (2 * x) / (1 + P * Real.exp (2 * x)) := by
          ext x
          exact (hasDerivAt_log_one_add_P_exp hP x).deriv
        rw [hderiv_eq]
        exact (hasDerivAt_deriv_log_one_add_P_exp hP u).differentiableAt.differentiableWithinAt
      · intro u _
        have hderiv_eq : deriv (fun x : ℝ => Real.log (1 + P * Real.exp (2 * x))) =
            fun x : ℝ => 2 * P * Real.exp (2 * x) / (1 + P * Real.exp (2 * x)) := by
          ext x
          exact (hasDerivAt_log_one_add_P_exp hP x).deriv
        change 0 ≤ deriv (deriv (fun x : ℝ => Real.log (1 + P * Real.exp (2 * x)))) u
        rw [hderiv_eq, (hasDerivAt_deriv_log_one_add_P_exp hP u).deriv]
        positivity
    · intro u₁ u₂ hle
      have h1 : 1 + P * Real.exp (2 * u₁) ≤ 1 + P * Real.exp (2 * u₂) := by
        have := Real.exp_le_exp.mpr (by linarith : 2 * u₁ ≤ 2 * u₂)
        nlinarith
      exact Real.log_le_log (by positivity) h1

end MaxwellCapacity
