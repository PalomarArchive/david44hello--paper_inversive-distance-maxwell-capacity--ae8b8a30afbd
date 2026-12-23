/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.DyadicWaves
public import MaxwellCapacity.Waves.ScalarSplit
public import MaxwellCapacity.Waves.WaveFubini

/-! The electric dyadic operator between facing measures in wave form, with two polarizations. -/

@[expose] public section

open MeasureTheory Set Complex
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

/-- The signs of the two polarizations. -/
noncomputable def polSign (s : Fin 2) : ℂ := (((if s = 0 then 1 else -1) / (8 * Real.pi ^ 2) : ℝ) : ℂ)

private noncomputable def maxwellSplit_sign : Fin 3 → ℂ := ![1, 1, -1]

/-- Extract one component of an `L²` current. -/
private noncomputable def maxwellSplit_component
    (μ : Measure Space3) (i : Fin 3) :
    Lp Vec3 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).compLpL 2 μ

private theorem maxwellSplit_component_ae
    (μ : Measure Space3) (i : Fin 3) (f : Lp Vec3 2 μ) :
    maxwellSplit_component μ i f =ᵐ[μ] fun x => f x i := by
  exact (EuclideanSpace.proj i : Vec3 →L[ℂ] ℂ).coeFn_compLpL f

private theorem maxwellSplit_component_waveIntegral
    (μ : Measure Space3) (i : Fin 3) (f : Lp Vec3 2 μ)
    (w : Fin 3 → ℂ) :
    (∫ y, planeWave w y * (maxwellSplit_component μ i f) y ∂μ) =
      ∫ y, planeWave w y * f y i ∂μ := by
  apply integral_congr_ae
  filter_upwards [maxwellSplit_component_ae μ i f] with y hy
  rw [hy]

/-- A fixed nonnegative factor can be absorbed by increasing the decay parameter. -/
private theorem maxwellSplit_negligible_of_le_mul
    (u v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : IsNegligible v) (hu : ∀ n, u n ≤ C * v n) :
    IsNegligible u := by
  intro Λ
  obtain ⟨N, hN⟩ := exists_nat_ge (C ^ 2)
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, N ≤ n :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩
  filter_upwards [hv (Λ + 1), hlarge] with n hvn hn
  have hCn : C ^ 2 ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hsquare : (√(n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hroot : C ≤ √(n : ℝ) := by
    by_contra h
    have hlt : √(n : ℝ) < C := lt_of_not_ge h
    have hsum : 0 < C + √(n : ℝ) := by
      linarith [Real.sqrt_nonneg (n : ℝ)]
    have hprod : 0 < (C - √(n : ℝ)) * (C + √(n : ℝ)) :=
      mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hCn, hsquare, hprod]
  have hCexp : C ≤ Real.exp (√(n : ℝ)) := by
    linarith [Real.add_one_le_exp (√(n : ℝ))]
  calc
    u n ≤ C * v n := hu n
    _ ≤ C * Real.exp (-((Λ + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_left hvn hC
    _ ≤ Real.exp (√(n : ℝ)) *
        Real.exp (-((Λ + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
    _ = Real.exp (-(Λ * √(n : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring

private theorem maxwellSplit_negligible_comp_comp
    {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : F →L[ℂ] G) (T : E →L[ℂ] F) (A : H →L[ℂ] E)
    (hT : IsNegligible (snum T)) :
    IsNegligible (snum (B ∘L T ∘L A)) := by
  apply maxwellSplit_negligible_of_le_mul
    (snum (B ∘L T ∘L A)) (snum T) (‖B‖ * ‖A‖)
    (mul_nonneg (norm_nonneg B) (norm_nonneg A)) hT
  intro n
  calc
    snum (B ∘L T ∘L A) n ≤ ‖B‖ * snum T n * ‖A‖ :=
      snum_comp_comp_le B T A n
    _ = (‖B‖ * ‖A‖) * snum T n := by ring

/-- The index loss in the singular-number sum inequality preserves negligibility. -/
private theorem maxwellSplit_negligible_add
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S T : E →L[ℂ] F)
    (hS : IsNegligible (snum S)) (hT : IsNegligible (snum T)) :
    IsNegligible (snum (S + T)) := by
  intro Λ
  obtain ⟨NS, hNS⟩ :=
    Filter.eventually_atTop.1 (hS (2 * (|Λ| + 1)))
  obtain ⟨NT, hNT⟩ :=
    Filter.eventually_atTop.1 (hT (2 * (|Λ| + 1)))
  refine Filter.eventually_atTop.2 ⟨2 * (max NS NT + 1), ?_⟩
  intro n hn
  have hNSmax : NS ≤ max NS NT := le_max_left _ _
  have hNTmax : NT ≤ max NS NT := le_max_right _ _
  have hn₂ : 2 ≤ n := by omega
  have hhalfS : NS ≤ n / 2 := by omega
  have hhalfT : NT ≤ n / 2 := by omega
  have hnat : n ≤ 4 * (n / 2) := by omega
  have hreal : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsqn : (√(n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqhalf :
      (√((n / 2 : ℕ) : ℝ)) ^ 2 = ((n / 2 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg (n / 2))
  have hroots :
      √(n : ℝ) ≤ 2 * √((n / 2 : ℕ) : ℝ) := by
    by_contra h
    have hlt : 2 * √((n / 2 : ℕ) : ℝ) < √(n : ℝ) :=
      lt_of_not_ge h
    have hsum :
        0 < √(n : ℝ) + 2 * √((n / 2 : ℕ) : ℝ) := by
      linarith [Real.sqrt_nonneg ((n / 2 : ℕ) : ℝ)]
    have hprod :
        0 < (√(n : ℝ) - 2 * √((n / 2 : ℕ) : ℝ)) *
          (√(n : ℝ) + 2 * √((n / 2 : ℕ) : ℝ)) :=
      mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hreal, hsqn, hsqhalf, hprod]
  have hone : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hrootone : (1 : ℝ) ≤ √(n : ℝ) := by
    by_contra h
    have hlt : √(n : ℝ) < 1 := lt_of_not_ge h
    have hsum : 0 < 1 + √(n : ℝ) := by
      linarith [Real.sqrt_nonneg (n : ℝ)]
    have hprod :
        0 < (1 - √(n : ℝ)) * (1 + √(n : ℝ)) :=
      mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hone, hsqn, hprod]
  have htwo : (2 : ℝ) ≤ Real.exp (√(n : ℝ)) := by
    linarith [Real.add_one_le_exp (√(n : ℝ))]
  have hscale :=
    mul_le_mul_of_nonneg_left hroots
      (show 0 ≤ |Λ| + 1 by positivity)
  have hexponent :
      -(2 * (|Λ| + 1) * √((n / 2 : ℕ) : ℝ)) ≤
        -((|Λ| + 1) * √(n : ℝ)) := by
    nlinarith only [hscale]
  have hΛ :=
    mul_le_mul_of_nonneg_right (le_abs_self Λ)
      (Real.sqrt_nonneg (n : ℝ))
  calc
    snum (S + T) n ≤ snum (S + T) (n / 2 + n / 2) :=
      snum_antitone (S + T) (by omega)
    _ ≤ snum S (n / 2) + snum T (n / 2) :=
      snum_add_le S T (n / 2) (n / 2)
    _ ≤ 2 * Real.exp
        (-(2 * (|Λ| + 1) * √((n / 2 : ℕ) : ℝ))) := by
      linarith [hNS (n / 2) hhalfS, hNT (n / 2) hhalfT]
    _ ≤ 2 * Real.exp (-((|Λ| + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hexponent) (by norm_num)
    _ ≤ Real.exp (√(n : ℝ)) *
        Real.exp (-((|Λ| + 1) * √(n : ℝ))) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (√(n : ℝ) - (|Λ| + 1) * √(n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-(Λ * √(n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hΛ]

private theorem maxwellSplit_negligible_sum
    {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset ι) (T : ι → E →L[ℂ] F)
    (hT : ∀ i ∈ s, IsNegligible (snum (T i))) :
    IsNegligible (snum (∑ i ∈ s, T i)) := by
  classical
  revert hT
  induction s using Finset.induction_on with
  | empty =>
      intro hT
      simp only [Finset.sum_empty]
      have hz (n : ℕ) : snum (0 : E →L[ℂ] F) n ≤ 0 := by
        simpa only [norm_zero] using
          snum_le_norm (0 : E →L[ℂ] F) n
      intro Λ
      exact Filter.Eventually.of_forall
        (fun n => (hz n).trans (Real.exp_pos _).le)
  | @insert i s hi ih =>
      intro hT
      rw [Finset.sum_insert hi]
      apply maxwellSplit_negligible_add
      · exact hT i (Finset.mem_insert_self i s)
      · exact ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))

/-- The nine scalar bounded-wave blocks give a negligible vector-valued operator. -/
private theorem maxwellSplit_negligible_blocks
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : Fin 3 → Fin 3 → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (hL : ∀ i j, IsNegligible (snum (L i j))) :
    IsNegligible
      (snum
        (∑ i : Fin 3, ∑ j : Fin 3,
          ContinuousLinearMap.adjoint (maxwellSplit_component ν i) ∘L
            L i j ∘L maxwellSplit_component μ j)) := by
  apply maxwellSplit_negligible_sum
  intro i hi
  apply maxwellSplit_negligible_sum
  intro j hj
  exact maxwellSplit_negligible_comp_comp
    (ContinuousLinearMap.adjoint (maxwellSplit_component ν i))
    (L i j) (maxwellSplit_component μ j) (hL i j)

/-- The bounded-wave theorem lifted entrywise to currents, including its pairing formula. -/
private theorem maxwellSplit_negligible_vectorWaves
    {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) [IsFiniteMeasure τ]
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ)
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (w w' : Ω → Fin 3 → ℂ) (hw : Measurable w) (hw' : Measurable w')
    (W : ℝ)
    (hW : ∀ ω i, ‖w ω i‖ ≤ W)
    (hW' : ∀ ω i, ‖w' ω i‖ ≤ W)
    (κ κ' : ℂ)
    (hκ : ∀ ω, ∑ i, w ω i ^ 2 = κ)
    (hκ' : ∀ ω, ∑ i, w' ω i ^ 2 = κ')
    (ρ : Fin 3 → Fin 3 → Ω → ℂ)
    (hρ : ∀ i j, Measurable (ρ i j))
    (R : ℝ) (hR : ∀ i j ω, ‖ρ i j ω‖ ≤ R) :
    ∃ L : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      IsNegligible (snum L) ∧
      ∀ f g, ⟪g, L f⟫_ℂ =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ ω, ρ i j ω *
            (conj (∫ x, planeWave (w' ω) x * g x i ∂ν) *
              ∫ y, planeWave (w ω) y * f y j ∂μ) ∂τ := by
  classical
  have hex :
      ∀ i j : Fin 3,
        ∃ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν,
          IsNegligible (snum L) ∧
          ∀ f g, ⟪g, L f⟫_ℂ =
            ∫ ω, ρ i j ω *
              (conj (∫ x, planeWave (w' ω) x * g x ∂ν) *
                ∫ y, planeWave (w ω) y * f y ∂μ) ∂τ := by
    intro i j
    exact isNegligible_boundedWaves τ μ ν a b hμ hν
      w w' hw hw' W hW hW' κ κ' hκ hκ'
      (ρ i j) (hρ i j) R (hR i j)
  choose L hL hpair using hex
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3,
    ContinuousLinearMap.adjoint (maxwellSplit_component ν i) ∘L
      L i j ∘L maxwellSplit_component μ j,
    maxwellSplit_negligible_blocks μ ν L hL, ?_⟩
  intro f g
  simp only [ContinuousLinearMap.sum_apply, inner_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hpair i j]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by
    simp only [maxwellSplit_component_waveIntegral])

private theorem maxwellSplit_coord_le_norm (x : Space3) (i : Fin 3) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i)

private theorem maxwellSplit_upper_halfspace
    (a b d : ℝ) (hd : a + b < d) (x y : Space3)
    (hx : x ∈ Metric.closedBall 0 b)
    (hy : y ∈ Metric.closedBall 0 a) :
    0 < (mirror d x - y) 2 := by
  have hxnorm : ‖x‖ ≤ b := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hynorm : ‖y‖ ≤ a := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hx₂ : x 2 ≤ b :=
    (le_abs_self (x 2)).trans ((maxwellSplit_coord_le_norm x 2).trans hxnorm)
  have hy₂ : y 2 ≤ a :=
    (le_abs_self (y 2)).trans ((maxwellSplit_coord_le_norm y 2).trans hynorm)
  change 0 < d - x 2 - y 2
  linarith

private theorem maxwellSplit_cdot_facing
    (d : ℝ) (w w' : Fin 3 → ℂ)
    (h₀ : conj (w' 0) = -w 0)
    (h₁ : conj (w' 1) = -w 1)
    (h₂ : conj (w' 2) = w 2)
    (x y : Space3) :
    cdot (-w) (mirror d x - y) =
      -w 2 * (d : ℂ) + conj (cdot w' x) + cdot w y := by
  have hm₀ : (mirror d x - y) 0 = x 0 - y 0 := by rfl
  have hm₁ : (mirror d x - y) 1 = x 1 - y 1 := by rfl
  have hm₂ : (mirror d x - y) 2 = d - x 2 - y 2 := by rfl
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  simp only [cdot, Fin.sum_univ_three, Pi.neg_apply, hm₀, hm₁, hm₂,
    map_add, map_mul, hreal, h₀, h₁, h₂]
  push_cast
  ring

private theorem maxwellSplit_planeWave_facing
    (d : ℝ) (w w' : Fin 3 → ℂ)
    (h₀ : conj (w' 0) = -w 0)
    (h₁ : conj (w' 1) = -w 1)
    (h₂ : conj (w' 2) = w 2)
    (x y : Space3) :
    planeWave (-w) (mirror d x - y) =
      cexp (-w 2 * (d : ℂ)) *
        conj (planeWave w' x) * planeWave w y := by
  unfold planeWave
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  exact congrArg Complex.exp
    (maxwellSplit_cdot_facing d w w' h₀ h₁ h₂ x y)

private theorem maxwellSplit_continuous_wv (k : ℝ) :
    Continuous (fun q : ℝ × ℝ => wv k q.1 q.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [wv, waveVec] <;> fun_prop

private theorem maxwellSplit_waveVec_transverse (L z : ℂ) (α : ℝ) :
    -(waveVec L z α 0 ^ 2 + waveVec L z α 1 ^ 2) = L ^ 2 := by
  have htrig :
      (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast (Real.cos_sq_add_sin_sq α)
  change -((I * L * (Real.cos α : ℂ)) ^ 2 +
    (I * L * (Real.sin α : ℂ)) ^ 2) = L ^ 2
  calc
    _ = -(I ^ 2 * L ^ 2) *
        ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) := by ring
    _ = L ^ 2 := by
      rw [htrig, Complex.I_sq]
      ring

private theorem maxwellSplit_waveVec_sq_sum (L z : ℂ) (α : ℝ) :
    ∑ i, waveVec L z α i ^ 2 = z ^ 2 - L ^ 2 := by
  have h := maxwellSplit_waveVec_transverse L z α
  rw [Fin.sum_univ_three]
  change
    waveVec L z α 0 ^ 2 + waveVec L z α 1 ^ 2 + z ^ 2 =
      z ^ 2 - L ^ 2
  linear_combination -h

private theorem maxwellSplit_propagating_cone
    (k u α : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (huk : u ≤ k) :
    ∑ i, waveVec (√(k ^ 2 - u ^ 2) : ℝ) (-(I * (u : ℂ))) α i ^ 2 =
      -(k : ℂ) ^ 2 := by
  have hnon : 0 ≤ k ^ 2 - u ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr huk) (add_nonneg hk hu)
    nlinarith
  have hsq :
      ((√(k ^ 2 - u ^ 2) : ℝ) : ℂ) ^ 2 =
        (k : ℂ) ^ 2 - (u : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hnon)
  rw [maxwellSplit_waveVec_sq_sum, hsq]
  calc
    _ = (I ^ 2 + 1) * (u : ℂ) ^ 2 - (k : ℂ) ^ 2 := by ring
    _ = _ := by
      rw [Complex.I_sq]
      ring

private theorem maxwellSplit_transverse (k t α : ℝ) :
    -(wv k t α 0 ^ 2 + wv k t α 1 ^ 2) =
      ((t ^ 2 + k ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 :=
      maxwellSplit_waveVec_transverse _ _ _
    _ = _ := by
      exact_mod_cast
        (Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg k)))

private theorem maxwellSplit_cone (k t α : ℝ) :
    ∑ i, wv k t α i ^ 2 = -(k : ℂ) ^ 2 := by
  have h := maxwellSplit_transverse k t α
  have h₂ : wv k t α 2 = (t : ℂ) := by rfl
  rw [Fin.sum_univ_three, h₂]
  push_cast at h
  linear_combination -h

private theorem maxwellSplit_norm_wv_le (k t α : ℝ) (i : Fin 3) :
    ‖wv k t α i‖ ≤ |t| + |k| := by
  have hroot : √(t ^ 2 + k ^ 2) ≤ |t| + |k| := by
    have hs := Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg k))
    have hr := Real.sqrt_nonneg (t ^ 2 + k ^ 2)
    have ht := abs_nonneg t
    have hk := abs_nonneg k
    have hmul := mul_nonneg ht hk
    nlinarith [sq_abs t, sq_abs k]
  have hcos : |Real.cos α| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
  have hsin : |Real.sin α| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩
  fin_cases i
  · calc
      ‖wv k t α 0‖ = √(t ^ 2 + k ^ 2) * |Real.cos α| := by
        change
          ‖I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ)‖ = _
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg (t ^ 2 + k ^ 2)), one_mul]
      _ ≤ √(t ^ 2 + k ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _)
      _ ≤ |t| + |k| := by simpa only [mul_one] using hroot
  · calc
      ‖wv k t α 1‖ = √(t ^ 2 + k ^ 2) * |Real.sin α| := by
        change
          ‖I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ)‖ = _
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg (t ^ 2 + k ^ 2)), one_mul]
      _ ≤ √(t ^ 2 + k ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)
      _ ≤ |t| + |k| := by simpa only [mul_one] using hroot
  · simpa [wv, waveVec, Real.norm_eq_abs] using
      (le_add_of_nonneg_right (abs_nonneg k) : |t| ≤ |t| + |k|)

private theorem maxwellSplit_conj_wv_zero (k t α : ℝ) :
    conj (wv k t α 0) = -wv k t α 0 := by
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  have hI : conj I = -I := by simp
  change
    conj (I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ)) =
      -(I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ))
  simp only [map_mul, hreal, hI]
  ring

private theorem maxwellSplit_conj_wv_one (k t α : ℝ) :
    conj (wv k t α 1) = -wv k t α 1 := by
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  have hI : conj I = -I := by simp
  change
    conj (I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ)) =
      -(I * ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ))
  simp only [map_mul, hreal, hI]
  ring

private theorem maxwellSplit_conj_wv_two (k t α : ℝ) :
    conj (wv k t α 2) = wv k t α 2 := by
  simp [wv, waveVec]

private theorem maxwellSplit_planeWave_evanescent
    (k d t α : ℝ) (x y : Space3) :
    planeWave (-(wv k t α)) (mirror d x - y) =
      (Real.exp (-(t * d)) : ℂ) *
        conj (planeWave (wv k t α) x) * planeWave (wv k t α) y := by
  have hexp :
      cexp (-(wv k t α 2) * (d : ℂ)) =
        (Real.exp (-(t * d)) : ℂ) := by
    change cexp (-(t : ℂ) * (d : ℂ)) = _
    have hc :
        -(t : ℂ) * (d : ℂ) = ((-(t * d) : ℝ) : ℂ) := by
      push_cast <;> ring
    rw [hc]
    exact (Complex.ofReal_exp _).symm
  simpa only [hexp] using
    maxwellSplit_planeWave_facing d (wv k t α) (wv k t α)
      (maxwellSplit_conj_wv_zero k t α)
      (maxwellSplit_conj_wv_one k t α)
      (maxwellSplit_conj_wv_two k t α) x y

private theorem maxwellSplit_planeWave_propagating
    (L d u α : ℝ) (x y : Space3) :
    planeWave (-(waveVec (L : ℂ) (-(I * (u : ℂ))) α))
        (mirror d x - y) =
      cexp (I * (u : ℂ) * (d : ℂ)) *
        conj (planeWave (waveVec (L : ℂ) (I * (u : ℂ)) α) x) *
          planeWave (waveVec (L : ℂ) (-(I * (u : ℂ))) α) y := by
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  have hI : conj I = -I := by simp
  have h₀ :
      conj (waveVec (L : ℂ) (I * (u : ℂ)) α 0) =
        -waveVec (L : ℂ) (-(I * (u : ℂ))) α 0 := by
    change
      conj (I * (L : ℂ) * (Real.cos α : ℂ)) =
        -(I * (L : ℂ) * (Real.cos α : ℂ))
    simp only [map_mul, hreal, hI]
    ring
  have h₁ :
      conj (waveVec (L : ℂ) (I * (u : ℂ)) α 1) =
        -waveVec (L : ℂ) (-(I * (u : ℂ))) α 1 := by
    change
      conj (I * (L : ℂ) * (Real.sin α : ℂ)) =
        -(I * (L : ℂ) * (Real.sin α : ℂ))
    simp only [map_mul, hreal, hI]
    ring
  have h₂ :
      conj (waveVec (L : ℂ) (I * (u : ℂ)) α 2) =
        waveVec (L : ℂ) (-(I * (u : ℂ))) α 2 := by
    change conj (I * (u : ℂ)) = -(I * (u : ℂ))
    simp only [map_mul, hreal, hI]
    ring
  have hz :
      waveVec (L : ℂ) (-(I * (u : ℂ))) α 2 = -(I * (u : ℂ)) := by
    rfl
  simpa only [hz, neg_neg] using
    maxwellSplit_planeWave_facing d
      (waveVec (L : ℂ) (-(I * (u : ℂ))) α)
      (waveVec (L : ℂ) (I * (u : ℂ)) α)
      h₀ h₁ h₂ x y

/-- The transverse coordinates do not contribute to the modulus. -/
private theorem maxwellSplit_norm_planeWave_waveVec
    (L : ℝ) (z : ℂ) (α : ℝ) (x : Space3) :
    ‖planeWave (waveVec (L : ℂ) z α) x‖ =
      Real.exp (z.re * x 2) := by
  unfold planeWave
  rw [Complex.norm_exp]
  congr 1
  simp [cdot, Fin.sum_univ_three, waveVec, Complex.mul_re, Complex.mul_im]

private theorem maxwellSplit_norm_planeWave_propagating
    (L u α : ℝ) (x : Space3) :
    ‖planeWave (waveVec (L : ℂ) (-(I * (u : ℂ))) α) x‖ = 1 := by
  rw [maxwellSplit_norm_planeWave_waveVec]
  simp [Complex.mul_re]

private theorem maxwellSplit_reflected_polOne (k t α : ℝ) (i : Fin 3) :
    maxwellSplit_sign i * polOne (wv k t α) i =
      -conj (polOne (wv k t α) i) := by
  fin_cases i <;>
    simp [maxwellSplit_sign, polOne,
      maxwellSplit_conj_wv_zero, maxwellSplit_conj_wv_one]

private theorem maxwellSplit_reflected_polTwo (k t α : ℝ) (i : Fin 3) :
    maxwellSplit_sign i * polTwo k (wv k t α) i =
      -conj (polTwo k (wv k t α) i) := by
  fin_cases i <;>
    simp [maxwellSplit_sign, polTwo, map_mul, map_div, map_add, map_pow,
      maxwellSplit_conj_wv_zero, maxwellSplit_conj_wv_one,
      maxwellSplit_conj_wv_two] <;>
    ring

private theorem maxwellSplit_reflected_projector
    (k : ℝ) (hk : 0 < k) (t α : ℝ) (i j : Fin 3) :
    ((t ^ 2 + k ^ 2 : ℝ) : ℂ) *
        (maxwellSplit_sign i *
          ((if i = j then 1 else 0) +
            wv k t α i * wv k t α j / (k : ℂ) ^ 2)) =
      conj (polOne (wv k t α) i) * polOne (wv k t α) j -
        conj (polTwo k (wv k t α) i) * polTwo k (wv k t α) j := by
  have hproj :=
    projector_eq k hk (wv k t α) (maxwellSplit_cone k t α) i j
  rw [maxwellSplit_transverse] at hproj
  calc
    _ = maxwellSplit_sign i *
        (((t ^ 2 + k ^ 2 : ℝ) : ℂ) *
          ((if i = j then 1 else 0) +
            wv k t α i * wv k t α j / (k : ℂ) ^ 2)) := by ring
    _ = maxwellSplit_sign i *
        (polTwo k (wv k t α) i * polTwo k (wv k t α) j -
          polOne (wv k t α) i * polOne (wv k t α) j) := by
      rw [hproj]
    _ = (maxwellSplit_sign i * polTwo k (wv k t α) i) *
          polTwo k (wv k t α) j -
        (maxwellSplit_sign i * polOne (wv k t α) i) *
          polOne (wv k t α) j := by ring
    _ = _ := by
      rw [maxwellSplit_reflected_polTwo, maxwellSplit_reflected_polOne]
      ring

private theorem maxwellSplit_projector_pairing
    (k : ℝ) (hk : 0 < k) (t α : ℝ) (F G : Fin 3 → ℂ) :
    (∑ i, ∑ j, conj (G i) * maxwellSplit_sign i *
        ((if i = j then 1 else 0) +
          wv k t α i * wv k t α j / (k : ℂ) ^ 2) * F j) =
      ((t ^ 2 + k ^ 2 : ℝ) : ℂ)⁻¹ *
        (conj (∑ i, polOne (wv k t α) i * G i) *
            (∑ j, polOne (wv k t α) j * F j) -
          conj (∑ i, polTwo k (wv k t α) i * G i) *
            (∑ j, polTwo k (wv k t α) j * F j)) := by
  let L : ℂ := ((t ^ 2 + k ^ 2 : ℝ) : ℂ)
  have hpos : 0 < t ^ 2 + k ^ 2 := by positivity
  have hL : L ≠ 0 := by
    change ((t ^ 2 + k ^ 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt hpos)
  have hscaled :
      L * (∑ i, ∑ j, conj (G i) * maxwellSplit_sign i *
          ((if i = j then 1 else 0) +
            wv k t α i * wv k t α j / (k : ℂ) ^ 2) * F j) =
        conj (∑ i, polOne (wv k t α) i * G i) *
            (∑ j, polOne (wv k t α) j * F j) -
          conj (∑ i, polTwo k (wv k t α) i * G i) *
            (∑ j, polTwo k (wv k t α) j * F j) := by
    calc
      _ = ∑ i, ∑ j, conj (G i) *
          (L * (maxwellSplit_sign i *
            ((if i = j then 1 else 0) +
              wv k t α i * wv k t α j / (k : ℂ) ^ 2))) * F j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i, ∑ j, conj (G i) *
          (conj (polOne (wv k t α) i) * polOne (wv k t α) j -
            conj (polTwo k (wv k t α) i) * polTwo k (wv k t α) j) *
          F j := by
        dsimp only [L]
        simp_rw [maxwellSplit_reflected_projector k hk t α]
      _ = _ := by
        simp only [Fin.sum_univ_three, map_add, map_mul]
        ring
  have h := congrArg (fun z : ℂ => L⁻¹ * z) hscaled
  simpa only [← mul_assoc, inv_mul_cancel₀ hL, one_mul] using h

private theorem maxwellSplit_polarized_integrand
    (k : ℝ) (hk : 0 < k) (d t α : ℝ) (F G : Fin 3 → ℂ) :
    (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
        (((Real.exp (-(t * d)) : ℝ) : ℂ) *
          (∑ i, ∑ j, conj (G i) * maxwellSplit_sign i *
            ((if i = j then 1 else 0) +
              wv k t α i * wv k t α j / (k : ℂ) ^ 2) * F j)) =
      ∑ s : Fin 2, polSign s *
        (((Real.exp (-(t * d)) / (t ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
          (conj (∑ i, pol k s (wv k t α) i * G i) *
            (∑ j, pol k s (wv k t α) j * F j))) := by
  rw [maxwellSplit_projector_pairing k hk t α F G]
  simp [Fin.sum_univ_two, polSign, pol, div_eq_mul_inv, map_mul, map_inv] <;>
    ring

/-- Clipping permits use of the globally bounded-wave theorem on a restricted measure. -/
private noncomputable def maxwellSplit_clip (T t : ℝ) : ℝ :=
  max 0 (min T t)

private theorem maxwellSplit_clip_bounds
    (T t : ℝ) (hT : 0 ≤ T) :
    0 ≤ maxwellSplit_clip T t ∧ maxwellSplit_clip T t ≤ T := by
  exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private noncomputable def maxwellSplit_lowMeasure (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) T)).prod
    (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

private noncomputable def maxwellSplit_lowWeight
    (k d T : ℝ) (i j : Fin 3) (q : ℝ × ℝ) : ℂ :=
  (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
    (Real.exp (-(maxwellSplit_clip T q.1 * d)) : ℂ) *
    maxwellSplit_sign i *
    ((if i = j then 1 else 0) +
      wv k (maxwellSplit_clip T q.1) q.2 i *
        wv k (maxwellSplit_clip T q.1) q.2 j / (k : ℂ) ^ 2)

private noncomputable def maxwellSplit_lowForm
    (k d T : ℝ) (μ ν : Measure Space3)
    (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ∫ q : ℝ × ℝ, maxwellSplit_lowWeight k d T i j q *
      (conj (fieldAmp k ν g i (maxwellSplit_clip T q.1) q.2) *
        fieldAmp k μ f j (maxwellSplit_clip T q.1) q.2)
      ∂maxwellSplit_lowMeasure T

private theorem maxwellSplit_norm_sign (i : Fin 3) :
    ‖maxwellSplit_sign i‖ = 1 := by
  fin_cases i <;> norm_num [maxwellSplit_sign]

private theorem maxwellSplit_lowWeight_bound
    (k d T : ℝ) (hT : 0 ≤ T) (i j : Fin 3) (q : ℝ × ℝ) :
    ‖maxwellSplit_lowWeight k d T i j q‖ ≤
      ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
        Real.exp (T * |d|) *
        (1 + (T + |k|) ^ 2 / ‖(k : ℂ) ^ 2‖) := by
  let W : ℝ := T + |k|
  have hW : 0 ≤ W := add_nonneg hT (abs_nonneg k)
  obtain ⟨ht0, htT⟩ := maxwellSplit_clip_bounds T q.1 hT
  have hv (l : Fin 3) :
      ‖wv k (maxwellSplit_clip T q.1) q.2 l‖ ≤ W := by
    calc
      _ ≤ |maxwellSplit_clip T q.1| + |k| :=
        maxwellSplit_norm_wv_le k (maxwellSplit_clip T q.1) q.2 l
      _ = maxwellSplit_clip T q.1 + |k| := by
        rw [abs_of_nonneg ht0]
      _ ≤ W := by
        dsimp only [W]
        linarith
  have hδ : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [hij]
  have hprod :
      ‖wv k (maxwellSplit_clip T q.1) q.2 i‖ *
          ‖wv k (maxwellSplit_clip T q.1) q.2 j‖ ≤ W ^ 2 := by
    calc
      _ ≤ W * W := mul_le_mul (hv i) (hv j) (norm_nonneg _) hW
      _ = W ^ 2 := (pow_two W).symm
  have hP :
      ‖((if i = j then (1 : ℂ) else 0) +
        wv k (maxwellSplit_clip T q.1) q.2 i *
          wv k (maxwellSplit_clip T q.1) q.2 j / (k : ℂ) ^ 2)‖ ≤
        1 + W ^ 2 / ‖(k : ℂ) ^ 2‖ := by
    calc
      _ ≤ ‖(if i = j then (1 : ℂ) else 0)‖ +
          ‖wv k (maxwellSplit_clip T q.1) q.2 i *
            wv k (maxwellSplit_clip T q.1) q.2 j / (k : ℂ) ^ 2‖ :=
        norm_add_le _ _
      _ ≤ 1 + W ^ 2 / ‖(k : ℂ) ^ 2‖ := by
        apply add_le_add hδ
        rw [norm_div, norm_mul]
        exact div_le_div_of_nonneg_right hprod (norm_nonneg _)
  have hphase :
      -(maxwellSplit_clip T q.1 * d) ≤ T * |d| := by
    calc
      _ = maxwellSplit_clip T q.1 * (-d) := by ring
      _ ≤ maxwellSplit_clip T q.1 * |d| :=
        mul_le_mul_of_nonneg_left (neg_le_abs d) ht0
      _ ≤ T * |d| :=
        mul_le_mul_of_nonneg_right htT (abs_nonneg d)
  have hexp :
      ‖(Real.exp (-(maxwellSplit_clip T q.1 * d)) : ℂ)‖ ≤
        Real.exp (T * |d|) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hphase
  calc
    ‖maxwellSplit_lowWeight k d T i j q‖ =
        ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
          ‖(Real.exp (-(maxwellSplit_clip T q.1 * d)) : ℂ)‖ *
          ‖((if i = j then (1 : ℂ) else 0) +
            wv k (maxwellSplit_clip T q.1) q.2 i *
              wv k (maxwellSplit_clip T q.1) q.2 j / (k : ℂ) ^ 2)‖ := by
      simp only [maxwellSplit_lowWeight, norm_mul, maxwellSplit_norm_sign, mul_one]
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
      hP (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

set_option maxHeartbeats 1000000 in
/-- Construction of the negligible low evanescent part, independent of the kernel splitting. -/
private theorem maxwellSplit_low_evanescent
    (k a b d T : ℝ) (hT : 0 < T)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0) :
    ∃ E : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      IsNegligible (snum E) ∧
      ∀ f g, ⟪g, E f⟫_ℂ = maxwellSplit_lowForm k d T μ ν f g := by
  let τ : Measure (ℝ × ℝ) := maxwellSplit_lowMeasure T
  haveI : IsFiniteMeasure τ := by
    dsimp [τ, maxwellSplit_lowMeasure]
    infer_instance
  have ht : Continuous (fun q : ℝ × ℝ => maxwellSplit_clip T q.1) := by
    unfold maxwellSplit_clip
    exact continuous_const.max (continuous_const.min continuous_fst)
  have hq :=
    ht.prodMk (continuous_snd : Continuous (fun q : ℝ × ℝ => q.2))
  have hw := (maxwellSplit_continuous_wv k).comp hq
  have hbound :
      ∀ (q : ℝ × ℝ) (i : Fin 3),
        ‖wv k (maxwellSplit_clip T q.1) q.2 i‖ ≤ T + |k| := by
    intro q i
    obtain ⟨ht0, htT⟩ := maxwellSplit_clip_bounds T q.1 hT.le
    calc
      _ ≤ |maxwellSplit_clip T q.1| + |k| :=
        maxwellSplit_norm_wv_le k (maxwellSplit_clip T q.1) q.2 i
      _ = maxwellSplit_clip T q.1 + |k| := by rw [abs_of_nonneg ht0]
      _ ≤ T + |k| := by linarith
  have hρ (i j : Fin 3) : Measurable (maxwellSplit_lowWeight k d T i j) := by
    have hwi :=
      (continuous_apply i :
        Continuous (fun v : Fin 3 → ℂ => v i)).comp hw
    have hwj :=
      (continuous_apply j :
        Continuous (fun v : Fin 3 → ℂ => v j)).comp hw
    have heR := Real.continuous_exp.comp (ht.mul_const d).neg
    have he := Complex.continuous_ofReal.comp heR
    have hδ :
        Continuous (fun _ : ℝ × ℝ =>
          if i = j then (1 : ℂ) else 0) :=
      continuous_const
    have hP := hδ.add ((hwi.mul hwj).div_const ((k : ℂ) ^ 2))
    have hscale :
        Continuous (fun _ : ℝ × ℝ =>
          (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))) :=
      continuous_const
    have hsign :
        Continuous (fun _ : ℝ × ℝ => maxwellSplit_sign i) :=
      continuous_const
    have hc := ((hscale.mul he).mul hsign).mul hP
    exact hc.measurable
  obtain ⟨E, hE, hform⟩ :=
    maxwellSplit_negligible_vectorWaves τ μ ν a b hμ hν
      (fun q : ℝ × ℝ => wv k (maxwellSplit_clip T q.1) q.2)
      (fun q : ℝ × ℝ => wv k (maxwellSplit_clip T q.1) q.2)
      hw.measurable hw.measurable
      (T + |k|) hbound hbound
      (-(k : ℂ) ^ 2) (-(k : ℂ) ^ 2)
      (fun q => maxwellSplit_cone k (maxwellSplit_clip T q.1) q.2)
      (fun q => maxwellSplit_cone k (maxwellSplit_clip T q.1) q.2)
      (maxwellSplit_lowWeight k d T) hρ
      (‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
        Real.exp (T * |d|) *
        (1 + (T + |k|) ^ 2 / ‖(k : ℂ) ^ 2‖))
      (fun i j q => maxwellSplit_lowWeight_bound k d T hT.le i j q)
  refine ⟨E, hE, ?_⟩
  intro f g
  simpa only [maxwellSplit_lowForm, fieldAmp] using hform f g

private theorem maxwellSplit_norm_waveVec_le
    (L : ℝ) (z : ℂ) (α : ℝ) (i : Fin 3) :
    ‖waveVec (L : ℂ) z α i‖ ≤ |L| + ‖z‖ := by
  have hcos : |Real.cos α| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
  have hsin : |Real.sin α| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩
  fin_cases i
  · change ‖I * (L : ℂ) * (Real.cos α : ℂ)‖ ≤ _
    calc
      _ = |L| * |Real.cos α| := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
      _ ≤ |L| * 1 :=
        mul_le_mul_of_nonneg_left hcos (abs_nonneg L)
      _ ≤ |L| + ‖z‖ := by
        simpa only [mul_one] using
          (le_add_of_nonneg_right (norm_nonneg z) : |L| ≤ |L| + ‖z‖)
  · change ‖I * (L : ℂ) * (Real.sin α : ℂ)‖ ≤ _
    calc
      _ = |L| * |Real.sin α| := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
      _ ≤ |L| * 1 :=
        mul_le_mul_of_nonneg_left hsin (abs_nonneg L)
      _ ≤ |L| + ‖z‖ := by
        simpa only [mul_one] using
          (le_add_of_nonneg_right (norm_nonneg z) : |L| ≤ |L| + ‖z‖)
  · change ‖z‖ ≤ |L| + ‖z‖
    exact le_add_of_nonneg_left (abs_nonneg L)

/-- Globally bounded extensions of the propagating source and receiver waves. -/
private noncomputable def maxwellSplit_propWave
    (k : ℝ) (q : ℝ × ℝ) : Fin 3 → ℂ :=
  waveVec (√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) : ℝ)
    (-(I * (maxwellSplit_clip k q.1 : ℂ))) q.2

private noncomputable def maxwellSplit_propReceiver
    (k : ℝ) (q : ℝ × ℝ) : Fin 3 → ℂ :=
  waveVec (√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) : ℝ)
    (I * (maxwellSplit_clip k q.1 : ℂ)) q.2

private noncomputable def maxwellSplit_propWeight
    (k d : ℝ) (i j : Fin 3) (q : ℝ × ℝ) : ℂ :=
  (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) * I *
    cexp (I * (maxwellSplit_clip k q.1 : ℂ) * (d : ℂ)) *
    maxwellSplit_sign i *
    ((if i = j then 1 else 0) +
      maxwellSplit_propWave k q i * maxwellSplit_propWave k q j / (k : ℂ) ^ 2)

private noncomputable def maxwellSplit_propForm
    (k d : ℝ) (μ ν : Measure Space3)
    (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ∫ q : ℝ × ℝ, maxwellSplit_propWeight k d i j q *
      (conj (∫ x, planeWave (maxwellSplit_propReceiver k q) x * g x i ∂ν) *
        ∫ y, planeWave (maxwellSplit_propWave k q) y * f y j ∂μ)
      ∂maxwellSplit_lowMeasure k

private theorem maxwellSplit_continuous_propWave (k : ℝ) :
    Continuous (maxwellSplit_propWave k) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [maxwellSplit_propWave, waveVec, maxwellSplit_clip] <;>
    fun_prop

private theorem maxwellSplit_continuous_propReceiver (k : ℝ) :
    Continuous (maxwellSplit_propReceiver k) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [maxwellSplit_propReceiver, waveVec, maxwellSplit_clip] <;>
    fun_prop

private theorem maxwellSplit_prop_bounds
    (k : ℝ) (hk : 0 ≤ k) (q : ℝ × ℝ) :
    (∀ i, ‖maxwellSplit_propWave k q i‖ ≤ 2 * k) ∧
      (∀ i, ‖maxwellSplit_propReceiver k q i‖ ≤ 2 * k) := by
  obtain ⟨hu, huk⟩ := maxwellSplit_clip_bounds k q.1 hk
  have hnon : 0 ≤ k ^ 2 - (maxwellSplit_clip k q.1) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr huk) (add_nonneg hk hu)
    nlinarith
  have hroot :
      √(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) ≤ k := by
    have hs := Real.sq_sqrt hnon
    have hr := Real.sqrt_nonneg (k ^ 2 - (maxwellSplit_clip k q.1) ^ 2)
    nlinarith [sq_nonneg (maxwellSplit_clip k q.1)]
  have hbound (z : ℂ) (hz : ‖z‖ ≤ k) (i : Fin 3) :
      ‖waveVec (√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) : ℝ) z q.2 i‖ ≤
        2 * k := by
    calc
      _ ≤ |√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2)| + ‖z‖ :=
        maxwellSplit_norm_waveVec_le _ z q.2 i
      _ ≤ k + k := by
        apply add_le_add _ hz
        simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hroot
      _ = 2 * k := by ring
  have hplus : ‖I * (maxwellSplit_clip k q.1 : ℂ)‖ ≤ k := by
    simpa only [norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, abs_of_nonneg hu] using huk
  constructor
  · intro i
    exact hbound _ (by simpa only [norm_neg] using hplus) i
  · intro i
    exact hbound _ hplus i

private theorem maxwellSplit_prop_cones
    (k : ℝ) (hk : 0 ≤ k) (q : ℝ × ℝ) :
    (∑ i, maxwellSplit_propWave k q i ^ 2 = -(k : ℂ) ^ 2) ∧
      (∑ i, maxwellSplit_propReceiver k q i ^ 2 = -(k : ℂ) ^ 2) := by
  obtain ⟨hu, huk⟩ := maxwellSplit_clip_bounds k q.1 hk
  constructor
  · exact maxwellSplit_propagating_cone k (maxwellSplit_clip k q.1) q.2 hk hu huk
  · change
      ∑ i, waveVec (√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) : ℝ)
        (I * (maxwellSplit_clip k q.1 : ℂ)) q.2 i ^ 2 = -(k : ℂ) ^ 2
    calc
      _ = ∑ i, waveVec (√(k ^ 2 - (maxwellSplit_clip k q.1) ^ 2) : ℝ)
          (-(I * (maxwellSplit_clip k q.1 : ℂ))) q.2 i ^ 2 := by
        rw [maxwellSplit_waveVec_sq_sum, maxwellSplit_waveVec_sq_sum]
        ring
      _ = _ :=
        maxwellSplit_propagating_cone k (maxwellSplit_clip k q.1) q.2 hk hu huk

private theorem maxwellSplit_propWeight_bound
    (k d : ℝ) (hk : 0 ≤ k) (i j : Fin 3) (q : ℝ × ℝ) :
    ‖maxwellSplit_propWeight k d i j q‖ ≤
      ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
        (1 + (2 * k) ^ 2 / ‖(k : ℂ) ^ 2‖) := by
  have hv := (maxwellSplit_prop_bounds k hk q).1
  have hW : 0 ≤ 2 * k := by positivity
  have hδ : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [hij]
  have hprod :
      ‖maxwellSplit_propWave k q i‖ * ‖maxwellSplit_propWave k q j‖ ≤
        (2 * k) ^ 2 := by
    calc
      _ ≤ (2 * k) * (2 * k) :=
        mul_le_mul (hv i) (hv j) (norm_nonneg _) hW
      _ = (2 * k) ^ 2 := (pow_two (2 * k)).symm
  have hP :
      ‖((if i = j then (1 : ℂ) else 0) +
        maxwellSplit_propWave k q i * maxwellSplit_propWave k q j / (k : ℂ) ^ 2)‖ ≤
        1 + (2 * k) ^ 2 / ‖(k : ℂ) ^ 2‖ := by
    calc
      _ ≤ ‖(if i = j then (1 : ℂ) else 0)‖ +
          ‖maxwellSplit_propWave k q i *
            maxwellSplit_propWave k q j / (k : ℂ) ^ 2‖ :=
        norm_add_le _ _
      _ ≤ 1 + (2 * k) ^ 2 / ‖(k : ℂ) ^ 2‖ := by
        apply add_le_add hδ
        rw [norm_div, norm_mul]
        exact div_le_div_of_nonneg_right hprod (norm_nonneg _)
  have hexp :
      ‖cexp (I * (maxwellSplit_clip k q.1 : ℂ) * (d : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  calc
    ‖maxwellSplit_propWeight k d i j q‖ =
        ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
          ‖((if i = j then (1 : ℂ) else 0) +
            maxwellSplit_propWave k q i *
              maxwellSplit_propWave k q j / (k : ℂ) ^ 2)‖ := by
      simp only [maxwellSplit_propWeight, norm_mul, Complex.norm_I,
        hexp, maxwellSplit_norm_sign, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Construction of the negligible propagating contribution. -/
private theorem maxwellSplit_low_propagating
    (k a b d : ℝ) (hk : 0 < k)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0) :
    ∃ P : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      IsNegligible (snum P) ∧
      ∀ f g, ⟪g, P f⟫_ℂ = maxwellSplit_propForm k d μ ν f g := by
  let τ : Measure (ℝ × ℝ) := maxwellSplit_lowMeasure k
  haveI : IsFiniteMeasure τ := by
    dsimp [τ, maxwellSplit_lowMeasure]
    infer_instance
  have hw := maxwellSplit_continuous_propWave k
  have hw' := maxwellSplit_continuous_propReceiver k
  have hρ (i j : Fin 3) : Measurable (maxwellSplit_propWeight k d i j) := by
    have hwi :=
      (continuous_apply i :
        Continuous (fun v : Fin 3 → ℂ => v i)).comp hw
    have hwj :=
      (continuous_apply j :
        Continuous (fun v : Fin 3 → ℂ => v j)).comp hw
    have he :
        Continuous (fun q : ℝ × ℝ =>
          cexp (I * (maxwellSplit_clip k q.1 : ℂ) * (d : ℂ))) := by
      unfold maxwellSplit_clip
      fun_prop
    have hδ :
        Continuous (fun _ : ℝ × ℝ =>
          if i = j then (1 : ℂ) else 0) :=
      continuous_const
    have hP := hδ.add ((hwi.mul hwj).div_const ((k : ℂ) ^ 2))
    have hscale :
        Continuous (fun _ : ℝ × ℝ =>
          (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) * I) :=
      continuous_const
    have hsign :
        Continuous (fun _ : ℝ × ℝ => maxwellSplit_sign i) :=
      continuous_const
    have hc := ((hscale.mul he).mul hsign).mul hP
    exact hc.measurable
  obtain ⟨P, hP, hform⟩ :=
    maxwellSplit_negligible_vectorWaves τ μ ν a b hμ hν
      (maxwellSplit_propWave k) (maxwellSplit_propReceiver k)
      hw.measurable hw'.measurable
      (2 * k)
      (fun q i => (maxwellSplit_prop_bounds k hk.le q).1 i)
      (fun q i => (maxwellSplit_prop_bounds k hk.le q).2 i)
      (-(k : ℂ) ^ 2) (-(k : ℂ) ^ 2)
      (fun q => (maxwellSplit_prop_cones k hk.le q).1)
      (fun q => (maxwellSplit_prop_cones k hk.le q).2)
      (maxwellSplit_propWeight k d) hρ
      (‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ *
        (1 + (2 * k) ^ 2 / ‖(k : ℂ) ^ 2‖))
      (fun i j q => maxwellSplit_propWeight_bound k d hk.le i j q)
  refine ⟨P, hP, ?_⟩
  intro f g
  simpa only [maxwellSplit_propForm] using hform f g

/-! ### The kernel identity: domination of the three wave families -/

private theorem maxwellSplit_measurable_planeWave {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Fin 3 → ℂ) (hw : Measurable w) :
    Measurable fun p : Space3 × Ω => planeWave (w p.2) p.1 := by
  unfold planeWave cdot
  refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
  refine Measurable.mul ?_ ?_
  · exact ((measurable_pi_iff.1 hw) i).comp measurable_snd
  · have h : Continuous fun x : Space3 => ((x i : ℝ) : ℂ) := by fun_prop
    exact h.measurable.comp measurable_fst

/-- The hypotheses of `wave_fubini` for one weight and one pair of wave families. -/
private structure MaxwellSplitDominated {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) (a b : ℝ) (w w' : Ω → Fin 3 → ℂ) (ρ : Ω → ℂ) : Prop where
  wave : Measurable w
  receiver : Measurable w'
  weight : Measurable ρ
  bound : ∃ G : Ω → ℝ, Integrable G τ ∧
    ∀ᵐ ω ∂τ, ∀ x ∈ Metric.closedBall (0 : Space3) b,
      ∀ y ∈ Metric.closedBall (0 : Space3) a,
        ‖ρ ω‖ * (‖planeWave (w' ω) x‖ * ‖planeWave (w ω) y‖) ≤ G ω

/-- For two fixed points of the balls the kernel is an absolutely convergent superposition. -/
private theorem maxwellSplit_dominated_point {Ω : Type*} [MeasurableSpace Ω]
    {τ : Measure Ω} {a b : ℝ} {w w' : Ω → Fin 3 → ℂ} {ρ : Ω → ℂ}
    (h : MaxwellSplitDominated τ a b w w' ρ) (x y : Space3)
    (hx : x ∈ Metric.closedBall (0 : Space3) b)
    (hy : y ∈ Metric.closedBall (0 : Space3) a) :
    Integrable (fun ω => ρ ω * (conj (planeWave (w' ω) x) * planeWave (w ω) y)) τ := by
  obtain ⟨G, hG, hb⟩ := h.bound
  have hE (v : Ω → Fin 3 → ℂ) (hv : Measurable v) (z : Space3) :
      Measurable fun ω => planeWave (v ω) z :=
    (maxwellSplit_measurable_planeWave v hv).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable
      (fun ω => ρ ω * (conj (planeWave (w' ω) x) * planeWave (w ω) y)) :=
    h.weight.mul
      ((Complex.continuous_conj.measurable.comp (hE w' h.receiver x)).mul (hE w h.wave y))
  refine Integrable.mono' hG hm.aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  simpa only [norm_mul, RCLike.norm_conj] using hω x hx y hy

/-- The paired kernel is integrable on the product of the two measures, with the Fubini formula. -/
private theorem maxwellSplit_dominated_pair {Ω : Type*} [MeasurableSpace Ω]
    {τ : Measure Ω} [SFinite τ] {a b : ℝ} {w w' : Ω → Fin 3 → ℂ} {ρ : Ω → ℂ}
    (h : MaxwellSplitDominated τ a b w w' ρ)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (f g : Space3 → ℂ) (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun ω => ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) *
      ∫ y, planeWave (w ω) y * f y ∂μ)) τ ∧
    Integrable (fun p : Space3 × Space3 => conj (g p.1) *
      ((∫ ω, ρ ω * (conj (planeWave (w' ω) p.1) * planeWave (w ω) p.2) ∂τ) * f p.2))
      (ν.prod μ) ∧
    ∫ p : Space3 × Space3, conj (g p.1) *
      ((∫ ω, ρ ω * (conj (planeWave (w' ω) p.1) * planeWave (w ω) p.2) ∂τ) * f p.2)
      ∂(ν.prod μ) =
      ∫ ω, ρ ω * (conj (∫ x, planeWave (w' ω) x * g x ∂ν) *
        ∫ y, planeWave (w ω) y * f y ∂μ) ∂τ := by
  obtain ⟨G, hG, hb⟩ := h.bound
  obtain ⟨hint, hform⟩ := wave_fubini τ μ ν a b hμ hν w w' h.wave h.receiver ρ h.weight G hG hb
    f g hf hg
  have hball : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Metric.closedBall (0 : Space3) b ∧
      p.2 ∈ Metric.closedBall (0 : Space3) a := by
    have h1 : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : Space3) b := hν
    have h2 : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := hμ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4
    exact ⟨h3, h4⟩
  have hmker : AEStronglyMeasurable (fun q : (Space3 × Space3) × Ω =>
      ρ q.2 * (conj (planeWave (w' q.2) q.1.1) * planeWave (w q.2) q.1.2))
      ((ν.prod μ).prod τ) := by
    have h1 : Measurable fun q : (Space3 × Space3) × Ω => ((q.1.1, q.2) : Space3 × Ω) := by
      fun_prop
    have h2 : Measurable fun q : (Space3 × Space3) × Ω => ((q.1.2, q.2) : Space3 × Ω) := by
      fun_prop
    have h3 := (maxwellSplit_measurable_planeWave w' h.receiver).comp h1
    have h4 := (maxwellSplit_measurable_planeWave w h.wave).comp h2
    exact ((h.weight.comp measurable_snd).mul
      ((Complex.continuous_conj.measurable.comp h3).mul h4)).aestronglyMeasurable
  have hker : Integrable (fun q : (Space3 × Space3) × Ω => (conj (g q.1.1) * f q.1.2) *
      (ρ q.2 * (conj (planeWave (w' q.2) q.1.1) * planeWave (w q.2) q.1.2)))
      ((ν.prod μ).prod τ) := by
    refine Integrable.mono' ((hg.norm.mul_prod hf.norm).mul_prod hG) ?_ ?_
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) hmker
      · exact Complex.continuous_conj.comp_aestronglyMeasurable
          hg.aestronglyMeasurable.comp_fst.comp_fst
      · exact hf.aestronglyMeasurable.comp_snd.comp_fst
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hball,
        Measure.quasiMeasurePreserving_snd.ae hb] with q h1 h2
      simp only [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (h2 _ h1.1 _ h1.2) (by positivity)
  have hpair : Integrable (fun p : Space3 × Space3 => conj (g p.1) *
      ((∫ ω, ρ ω * (conj (planeWave (w' ω) p.1) * planeWave (w ω) p.2) ∂τ) * f p.2))
      (ν.prod μ) := by
    refine hker.integral_prod_left.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only
    rw [integral_const_mul]
    ring
  refine ⟨hint, hpair, ?_⟩
  rw [integral_prod _ hpair, ← hform]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]

/-- The unclipped weight of the evanescent waves. -/
private noncomputable def maxwellSplit_highWeight
    (k d : ℝ) (i j : Fin 3) (q : ℝ × ℝ) : ℂ :=
  (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
    (Real.exp (-(q.1 * d)) : ℂ) *
    maxwellSplit_sign i *
    ((if i = j then 1 else 0) + wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2)

private theorem maxwellSplit_ampHigh_mem (T₀ : ℝ) :
    ∀ᵐ q ∂ampHigh T₀, T₀ < q.1 := by
  have h : ∀ᵐ t ∂(volume.restrict (Ioi T₀)), t ∈ Ioi T₀ := ae_restrict_mem measurableSet_Ioi
  exact Measure.quasiMeasurePreserving_fst.ae h

private theorem maxwellSplit_lowMeasure_mem (T : ℝ) :
    ∀ᵐ q ∂maxwellSplit_lowMeasure T, maxwellSplit_clip T q.1 = q.1 := by
  have h : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), t ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  unfold maxwellSplit_clip
  rw [min_eq_right hq.2, max_eq_right hq.1.le]

/-- A polynomial factor of degree four is dominated by the exponential decay. -/
private theorem maxwellSplit_high_majorant (T₀ c C : ℝ) (hT : 0 < T₀) (hc : 0 < c) :
    Integrable (fun q : ℝ × ℝ => C * ((1 + q.1) ^ 4 * Real.exp (-(c * q.1)))) (ampHigh T₀) := by
  have h (n : ℕ) := integrable_ampHigh_exp T₀ c hT hc n
  have hsum := (((((h 0).add ((h 1).const_mul 4)).add ((h 2).const_mul 6)).add
    ((h 3).const_mul 4)).add (h 4)).const_mul C
  refine hsum.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply]
  ring

/-- Every weight of polynomial growth with the factor `e^{-td}` is dominated on the high waves. -/
private theorem maxwellSplit_dominated_high (k a b d T₀ C : ℝ) (hd : a + b < d) (hT : 0 < T₀)
    (ρ : ℝ × ℝ → ℂ) (hρ : Measurable ρ)
    (hC : ∀ q : ℝ × ℝ, 0 < q.1 →
      ‖ρ q‖ ≤ C * (1 + q.1) ^ 4 * Real.exp (-(q.1 * d))) :
    MaxwellSplitDominated (ampHigh T₀) a b
      (fun q => wv k q.1 q.2) (fun q => wv k q.1 q.2) ρ := by
  refine ⟨measurable_wv k, measurable_wv k, hρ, _,
    maxwellSplit_high_majorant T₀ (d - a - b) C hT (by linarith), ?_⟩
  filter_upwards [maxwellSplit_ampHigh_mem T₀] with q hq x hx y hy
  have ht : 0 < q.1 := hT.trans hq
  have h1 := norm_planeWave_wv_le k q.1 q.2 b ht.le x hx
  have h2 := norm_planeWave_wv_le k q.1 q.2 a ht.le y hy
  have h3 := hC q ht
  calc
    _ ≤ (C * (1 + q.1) ^ 4 * Real.exp (-(q.1 * d))) *
        (Real.exp (q.1 * b) * Real.exp (q.1 * a)) :=
      mul_le_mul h3 (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le)
        (by positivity) ((norm_nonneg _).trans h3)
    _ = C * ((1 + q.1) ^ 4 *
        (Real.exp (-(q.1 * d)) * (Real.exp (q.1 * b) * Real.exp (q.1 * a)))) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 3
      ring

private theorem maxwellSplit_norm_wv_high (k t α : ℝ) (hk : 0 < k) (ht : 0 < t) (i : Fin 3) :
    ‖wv k t α i‖ ≤ (1 + k) * (1 + t) := by
  refine (maxwellSplit_norm_wv_le k t α i).trans ?_
  rw [abs_of_pos hk, abs_of_pos ht]
  nlinarith [mul_pos hk ht]

private theorem maxwellSplit_continuous_projector (k : ℝ) (i j : Fin 3) :
    Continuous (fun q : ℝ × ℝ =>
      ((if i = j then (1 : ℂ) else 0) + wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2)) := by
  have hw := maxwellSplit_continuous_wv k
  have hwi := (continuous_apply i).comp hw
  have hwj := (continuous_apply j).comp hw
  exact continuous_const.add ((hwi.mul hwj).div_const ((k : ℂ) ^ 2))

private theorem maxwellSplit_measurable_highWeight (k d : ℝ) (i j : Fin 3) :
    Measurable (maxwellSplit_highWeight k d i j) := by
  have he : Continuous (fun q : ℝ × ℝ => (Real.exp (-(q.1 * d)) : ℂ)) := by fun_prop
  have h1 : Continuous (fun _ : ℝ × ℝ => (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))) := continuous_const
  have h2 : Continuous (fun _ : ℝ × ℝ => maxwellSplit_sign i) := continuous_const
  have hc := ((h1.mul he).mul h2).mul (maxwellSplit_continuous_projector k i j)
  exact hc.measurable

private theorem maxwellSplit_highWeight_bound (k d : ℝ) (hk : 0 < k) (i j : Fin 3)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    ‖maxwellSplit_highWeight k d i j q‖ ≤
      (‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ * (1 + (1 + k) ^ 2 / k ^ 2)) *
        (1 + q.1) ^ 4 * Real.exp (-(q.1 * d)) := by
  have hv (l : Fin 3) := maxwellSplit_norm_wv_high k q.1 q.2 hk hq l
  have hδ : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [hij]
  have hkn : ‖(k : ℂ) ^ 2‖ = k ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have h1 : (1 : ℝ) ≤ (1 + q.1) ^ 2 := by nlinarith
  have hP : ‖((if i = j then (1 : ℂ) else 0) +
      wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2)‖ ≤
      (1 + (1 + k) ^ 2 / k ^ 2) * (1 + q.1) ^ 4 := by
    calc
      _ ≤ 1 + ((1 + k) * (1 + q.1)) * ((1 + k) * (1 + q.1)) / k ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add hδ ?_)
        rw [norm_div, norm_mul, hkn]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hv i) (hv j) (norm_nonneg _) (by positivity)) (by positivity)
      _ = 1 + (1 + k) ^ 2 / k ^ 2 * (1 + q.1) ^ 2 := by ring
      _ ≤ (1 + q.1) ^ 4 + (1 + k) ^ 2 / k ^ 2 * (1 + q.1) ^ 4 := by
        have h2 : (1 + q.1) ^ 2 ≤ (1 + q.1) ^ 4 := by nlinarith
        exact add_le_add (h1.trans h2) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  have hexp : ‖(Real.exp (-(q.1 * d)) : ℂ)‖ = Real.exp (-(q.1 * d)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ = ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ * Real.exp (-(q.1 * d)) *
        ‖((if i = j then (1 : ℂ) else 0) +
          wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2)‖ := by
      simp only [maxwellSplit_highWeight, norm_mul, maxwellSplit_norm_sign, mul_one, hexp]
    _ ≤ ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ * Real.exp (-(q.1 * d)) *
        ((1 + (1 + k) ^ 2 / k ^ 2) * (1 + q.1) ^ 4) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by ring

private theorem maxwellSplit_dominated_highWeight (k a b d T₀ : ℝ) (hk : 0 < k) (hd : a + b < d)
    (hT : 0 < T₀) (i j : Fin 3) :
    MaxwellSplitDominated (ampHigh T₀) a b
      (fun q => wv k q.1 q.2) (fun q => wv k q.1 q.2) (maxwellSplit_highWeight k d i j) :=
  maxwellSplit_dominated_high k a b d T₀ _ hd hT _
    (maxwellSplit_measurable_highWeight k d i j)
    (maxwellSplit_highWeight_bound k d hk i j)

private instance maxwellSplit_lowMeasure_finite (T : ℝ) :
    IsFiniteMeasure (maxwellSplit_lowMeasure T) := by
  unfold maxwellSplit_lowMeasure
  infer_instance

private instance maxwellSplit_ampHigh_sfinite (T₀ : ℝ) : SFinite (ampHigh T₀) := by
  unfold ampHigh
  infer_instance

/-- On a finite measure bounded weights and bounded waves are dominated by a constant. -/
private theorem maxwellSplit_dominated_bounded {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) [IsFiniteMeasure τ] (a b : ℝ) (w w' : Ω → Fin 3 → ℂ) (ρ : Ω → ℂ)
    (hw : Measurable w) (hw' : Measurable w') (hρ : Measurable ρ) (R C C' : ℝ)
    (hR : ∀ ω, ‖ρ ω‖ ≤ R)
    (hC : ∀ ω, ∀ y ∈ Metric.closedBall (0 : Space3) a, ‖planeWave (w ω) y‖ ≤ C)
    (hC' : ∀ ω, ∀ x ∈ Metric.closedBall (0 : Space3) b, ‖planeWave (w' ω) x‖ ≤ C') :
    MaxwellSplitDominated τ a b w w' ρ := by
  refine ⟨hw, hw', hρ, fun _ => R * (C' * C), integrable_const _,
    Filter.Eventually.of_forall fun ω x hx y hy => ?_⟩
  exact mul_le_mul (hR ω)
    (mul_le_mul (hC' ω x hx) (hC ω y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC' ω x hx)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hR ω))

private theorem maxwellSplit_measurable_clip (T : ℝ) :
    Measurable (fun q : ℝ × ℝ => ((maxwellSplit_clip T q.1, q.2) : ℝ × ℝ)) := by
  have ht : Continuous (fun q : ℝ × ℝ => maxwellSplit_clip T q.1) := by
    unfold maxwellSplit_clip
    exact continuous_const.max (continuous_const.min continuous_fst)
  exact (ht.prodMk continuous_snd).measurable

private theorem maxwellSplit_measurable_lowWeight (k d T : ℝ) (i j : Fin 3) :
    Measurable (maxwellSplit_lowWeight k d T i j) := by
  have h := (maxwellSplit_measurable_highWeight k d i j).comp (maxwellSplit_measurable_clip T)
  have he : maxwellSplit_lowWeight k d T i j =
      maxwellSplit_highWeight k d i j ∘
        fun q : ℝ × ℝ => ((maxwellSplit_clip T q.1, q.2) : ℝ × ℝ) := by
    funext q
    simp only [maxwellSplit_lowWeight, maxwellSplit_highWeight, Function.comp_apply]
  rw [he]
  exact h

private theorem maxwellSplit_lowWave_bound (k T r : ℝ) (hT : 0 < T) (q : ℝ × ℝ) (z : Space3)
    (hz : z ∈ Metric.closedBall (0 : Space3) r) :
    ‖planeWave (wv k (maxwellSplit_clip T q.1) q.2) z‖ ≤ Real.exp (T * |r|) := by
  obtain ⟨ht0, htT⟩ := maxwellSplit_clip_bounds T q.1 hT.le
  refine (norm_planeWave_wv_le k _ q.2 r ht0 z hz).trans (Real.exp_le_exp.2 ?_)
  exact (mul_le_mul_of_nonneg_left (le_abs_self r) ht0).trans
    (mul_le_mul_of_nonneg_right htT (abs_nonneg r))

private theorem maxwellSplit_dominated_lowWeight (k a b d T : ℝ) (hT : 0 < T) (i j : Fin 3) :
    MaxwellSplitDominated (maxwellSplit_lowMeasure T) a b
      (fun q => wv k (maxwellSplit_clip T q.1) q.2)
      (fun q => wv k (maxwellSplit_clip T q.1) q.2) (maxwellSplit_lowWeight k d T i j) := by
  have hw : Measurable (fun q : ℝ × ℝ => wv k (maxwellSplit_clip T q.1) q.2) := by
    have h := (measurable_wv k).comp (maxwellSplit_measurable_clip T)
    simpa only [Function.comp_def] using h
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ q, ‖maxwellSplit_lowWeight k d T i j q‖ ≤ R :=
    ⟨_, fun q => maxwellSplit_lowWeight_bound k d T hT.le i j q⟩
  exact maxwellSplit_dominated_bounded _ a b _ _ _ hw hw
    (maxwellSplit_measurable_lowWeight k d T i j) R _ _ hR
    (fun q y hy => maxwellSplit_lowWave_bound k T a hT q y hy)
    (fun q x hx => maxwellSplit_lowWave_bound k T b hT q x hx)

private theorem maxwellSplit_measurable_propWeight (k d : ℝ) (i j : Fin 3) :
    Measurable (maxwellSplit_propWeight k d i j) := by
  have hw := maxwellSplit_continuous_propWave k
  have hwi := (continuous_apply i).comp hw
  have hwj := (continuous_apply j).comp hw
  have he : Continuous (fun q : ℝ × ℝ =>
      cexp (I * (maxwellSplit_clip k q.1 : ℂ) * (d : ℂ))) := by
    unfold maxwellSplit_clip
    fun_prop
  have hP : Continuous (fun q : ℝ × ℝ => (if i = j then (1 : ℂ) else 0) +
      maxwellSplit_propWave k q i * maxwellSplit_propWave k q j / (k : ℂ) ^ 2) :=
    continuous_const.add ((hwi.mul hwj).div_const ((k : ℂ) ^ 2))
  have h1 : Continuous (fun _ : ℝ × ℝ => (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) * I) :=
    continuous_const
  have h2 : Continuous (fun _ : ℝ × ℝ => maxwellSplit_sign i) := continuous_const
  have hc := ((h1.mul he).mul h2).mul hP
  exact hc.measurable

private theorem maxwellSplit_dominated_propWeight (k a b d : ℝ) (hk : 0 < k) (i j : Fin 3) :
    MaxwellSplitDominated (maxwellSplit_lowMeasure k) a b
      (maxwellSplit_propWave k) (maxwellSplit_propReceiver k)
      (maxwellSplit_propWeight k d i j) := by
  refine ⟨(maxwellSplit_continuous_propWave k).measurable,
    (maxwellSplit_continuous_propReceiver k).measurable,
    maxwellSplit_measurable_propWeight k d i j,
    fun _ => ‖(((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ))‖ * (1 + (2 * k) ^ 2 / ‖(k : ℂ) ^ 2‖),
    integrable_const _, Filter.Eventually.of_forall fun q x hx y hy => ?_⟩
  have h1 : ‖planeWave (maxwellSplit_propReceiver k q) x‖ = 1 := by
    unfold maxwellSplit_propReceiver
    rw [maxwellSplit_norm_planeWave_waveVec]
    simp [Complex.mul_re]
  have h2 : ‖planeWave (maxwellSplit_propWave k q) y‖ = 1 :=
    maxwellSplit_norm_planeWave_propagating _ _ _ _
  rw [h1, h2, mul_one, mul_one]
  exact maxwellSplit_propWeight_bound k d hk.le i j q

/-! ### The kernel entry as the sum of three superpositions -/

private theorem maxwellSplit_measure_split (T : ℝ) (hT : 0 < T) :
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      maxwellSplit_lowMeasure T + ampHigh T := by
  unfold maxwellSplit_lowMeasure ampHigh
  rw [← Measure.add_prod, ← Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi hT.le]

/-- The iterated integral of the kernel formula as integrals over the product measures. -/
private theorem maxwellSplit_iterated (k T : ℝ) (hk : 0 < k) (hT : 0 < T) (A B : ℝ × ℝ → ℂ)
    (hA₁ : Integrable A (maxwellSplit_lowMeasure T)) (hA₂ : Integrable A (ampHigh T))
    (hB : Integrable B (maxwellSplit_lowMeasure k)) :
    ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((∫ t in Ioi (0 : ℝ), A (t, α)) + I * ∫ u in (0 : ℝ)..k, B (u, α)) =
      ((∫ q, A q ∂maxwellSplit_lowMeasure T) + ∫ q, A q ∂ampHigh T) +
        I * ∫ q, B q ∂maxwellSplit_lowMeasure k := by
  have hA : Integrable A ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [maxwellSplit_measure_split T hT]
    exact hA₁.add_measure hA₂
  rw [← integral_add_measure hA₁ hA₂, ← maxwellSplit_measure_split T hT,
    integral_prod_symm _ hA]
  unfold maxwellSplit_lowMeasure at hB ⊢
  rw [integral_prod_symm _ hB, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [intervalIntegral.integral_of_le hk.le]
  rw [integral_add hA.integral_prod_right (hB.integral_prod_right.const_mul I),
    integral_const_mul]

set_option maxHeartbeats 1000000 in
private theorem maxwellSplit_entry_split (k a b d T : ℝ) (hk : 0 < k) (hd : a + b < d)
    (hT : 0 < T) (i j : Fin 3) (x y : Space3)
    (hx : x ∈ Metric.closedBall (0 : Space3) b)
    (hy : y ∈ Metric.closedBall (0 : Space3) a) :
    maxwellSplit_sign i * dyadic k (mirror d x - y) i j =
      (∫ q, maxwellSplit_lowWeight k d T i j q *
        (conj (planeWave (wv k (maxwellSplit_clip T q.1) q.2) x) *
          planeWave (wv k (maxwellSplit_clip T q.1) q.2) y) ∂maxwellSplit_lowMeasure T) +
      (∫ q, maxwellSplit_propWeight k d i j q *
        (conj (planeWave (maxwellSplit_propReceiver k q) x) *
          planeWave (maxwellSplit_propWave k q) y) ∂maxwellSplit_lowMeasure k) +
      ∫ q, maxwellSplit_highWeight k d i j q *
        (conj (planeWave (wv k q.1 q.2) x) * planeWave (wv k q.1 q.2) y) ∂ampHigh T := by
  have hX := maxwellSplit_upper_halfspace a b d hd x y hx hy
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.ofReal_ne_zero]
    have := Real.pi_pos
    positivity
  have hs0 : maxwellSplit_sign i ≠ 0 := by
    rw [← norm_ne_zero_iff, maxwellSplit_norm_sign]
    exact one_ne_zero
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → ℂ, A = fun q =>
      ((if i = j then 1 else 0) + wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2) *
        planeWave (-(wv k q.1 q.2)) (mirror d x - y) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ → ℂ, B = fun q =>
      ((if i = j then 1 else 0) +
        waveVec (√(k ^ 2 - q.1 ^ 2) : ℝ) (-(I * q.1)) q.2 i *
          waveVec (√(k ^ 2 - q.1 ^ 2) : ℝ) (-(I * q.1)) q.2 j / (k : ℂ) ^ 2) *
        planeWave (-(waveVec (√(k ^ 2 - q.1 ^ 2) : ℝ) (-(I * q.1)) q.2)) (mirror d x - y) :=
    ⟨_, rfl⟩
  have hhigh : ∀ q : ℝ × ℝ, maxwellSplit_highWeight k d i j q *
      (conj (planeWave (wv k q.1 q.2) x) * planeWave (wv k q.1 q.2) y) =
        (maxwellSplit_sign i * c) * A q := by
    intro q
    rw [hA, hc]
    simp only [maxwellSplit_highWeight]
    rw [maxwellSplit_planeWave_evanescent]
    ring
  have hlow : (fun q => maxwellSplit_lowWeight k d T i j q *
      (conj (planeWave (wv k (maxwellSplit_clip T q.1) q.2) x) *
        planeWave (wv k (maxwellSplit_clip T q.1) q.2) y)) =ᵐ[maxwellSplit_lowMeasure T]
        fun q => (maxwellSplit_sign i * c) * A q := by
    filter_upwards [maxwellSplit_lowMeasure_mem T] with q hq
    rw [← hhigh q]
    simp only [maxwellSplit_lowWeight, maxwellSplit_highWeight, hq]
  have hprop : (fun q => maxwellSplit_propWeight k d i j q *
      (conj (planeWave (maxwellSplit_propReceiver k q) x) *
        planeWave (maxwellSplit_propWave k q) y)) =ᵐ[maxwellSplit_lowMeasure k]
        fun q => (maxwellSplit_sign i * c * I) * B q := by
    filter_upwards [maxwellSplit_lowMeasure_mem k] with q hq
    rw [hB, hc]
    simp only [maxwellSplit_propWeight, maxwellSplit_propReceiver, maxwellSplit_propWave, hq]
    rw [maxwellSplit_planeWave_propagating]
    ring
  have hu : IsUnit (maxwellSplit_sign i * c) := (mul_ne_zero hs0 hc0).isUnit
  have hu' : IsUnit (maxwellSplit_sign i * c * I) :=
    (mul_ne_zero (mul_ne_zero hs0 hc0) Complex.I_ne_zero).isUnit
  have hA₁ : Integrable A (maxwellSplit_lowMeasure T) :=
    (integrable_const_mul_iff hu A).1
      ((maxwellSplit_dominated_point
        (maxwellSplit_dominated_lowWeight k a b d T hT i j) x y hx hy).congr hlow)
  have hA₂ : Integrable A (ampHigh T) :=
    (integrable_const_mul_iff hu A).1
      ((maxwellSplit_dominated_point
        (maxwellSplit_dominated_highWeight k a b d T hk hd hT i j) x y hx hy).congr
          (Filter.Eventually.of_forall hhigh))
  have hB₁ : Integrable B (maxwellSplit_lowMeasure k) :=
    (integrable_const_mul_iff hu' B).1
      ((maxwellSplit_dominated_point
        (maxwellSplit_dominated_propWeight k a b d hk i j) x y hx hy).congr hprop)
  have hiter := maxwellSplit_iterated k T hk hT A B hA₁ hA₂ hB₁
  have hdy : dyadic k (mirror d x - y) i j =
      c * (((∫ q, A q ∂maxwellSplit_lowMeasure T) + ∫ q, A q ∂ampHigh T) +
        I * ∫ q, B q ∂maxwellSplit_lowMeasure k) := by
    rw [← hiter, hc, hA, hB]
    exact dyadic_plane_waves k hk (mirror d x - y) hX i j
  rw [hdy, integral_congr_ae hlow, integral_congr_ae hprop, integral_congr_ae
    (Filter.Eventually.of_forall hhigh), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

/-! ### Pairings of one entry and of the whole operator -/

private theorem maxwellSplit_entry_pairing (k a b d T : ℝ) (hk : 0 < k) (hd : a + b < d)
    (hT : 0 < T) (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (i j : Fin 3) (f g : Space3 → ℂ) (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : Space3 × Space3 => conj (g p.1) *
      ((maxwellSplit_sign i * dyadic k (mirror d p.1 - p.2) i j) * f p.2)) (ν.prod μ) ∧
    ∫ p : Space3 × Space3, conj (g p.1) *
      ((maxwellSplit_sign i * dyadic k (mirror d p.1 - p.2) i j) * f p.2) ∂(ν.prod μ) =
      (∫ q, maxwellSplit_lowWeight k d T i j q *
        (conj (∫ x, planeWave (wv k (maxwellSplit_clip T q.1) q.2) x * g x ∂ν) *
          ∫ y, planeWave (wv k (maxwellSplit_clip T q.1) q.2) y * f y ∂μ)
          ∂maxwellSplit_lowMeasure T) +
      (∫ q, maxwellSplit_propWeight k d i j q *
        (conj (∫ x, planeWave (maxwellSplit_propReceiver k q) x * g x ∂ν) *
          ∫ y, planeWave (maxwellSplit_propWave k q) y * f y ∂μ)
          ∂maxwellSplit_lowMeasure k) +
      ∫ q, maxwellSplit_highWeight k d i j q *
        (conj (∫ x, planeWave (wv k q.1 q.2) x * g x ∂ν) *
          ∫ y, planeWave (wv k q.1 q.2) y * f y ∂μ) ∂ampHigh T := by
  obtain ⟨-, i₁, e₁⟩ := maxwellSplit_dominated_pair
    (maxwellSplit_dominated_lowWeight k a b d T hT i j) μ ν hμ hν f g hf hg
  obtain ⟨-, i₂, e₂⟩ := maxwellSplit_dominated_pair
    (maxwellSplit_dominated_propWeight k a b d hk i j) μ ν hμ hν f g hf hg
  obtain ⟨-, i₃, e₃⟩ := maxwellSplit_dominated_pair
    (maxwellSplit_dominated_highWeight k a b d T hk hd hT i j) μ ν hμ hν f g hf hg
  have h1 : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : Space3) b := hν
  have h2 : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : Space3) a := hμ
  have hae := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae h1
  have hae' := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae h2
  constructor
  · refine ((i₁.add i₂).add i₃).congr ?_
    filter_upwards [hae, hae'] with p hx hy
    rw [maxwellSplit_entry_split k a b d T hk hd hT i j p.1 p.2 hx hy]
    simp only [Pi.add_apply]
    ring
  · rw [← e₁, ← e₂, ← e₃, ← integral_add i₁ i₂]
    refine Eq.trans ?_ (integral_add (i₁.add i₂) i₃)
    refine integral_congr_ae ?_
    filter_upwards [hae, hae'] with p hx hy
    rw [maxwellSplit_entry_split k a b d T hk hd hT i j p.1 p.2 hx hy]
    ring

private theorem maxwellSplit_integrable_coord (μ : Measure Space3) [IsFiniteMeasure μ]
    (f : Lp Vec3 2 μ) (i : Fin 3) : Integrable (fun y => f y i) μ :=
  ((Lp.memLp (maxwellSplit_component μ i f)).integrable one_le_two).congr
    (maxwellSplit_component_ae μ i f)

private theorem maxwellSplit_mirrorVec_apply (v : Vec3) (i : Fin 3) :
    mirrorVec v i = maxwellSplit_sign i * v i := by
  fin_cases i <;> simp [mirrorVec, maxwellSplit_sign]

/-- The value of the matrix kernel operator at one point, paired with a vector. -/
private theorem maxwellSplit_point_pairing (μ : Measure Space3)
    (D : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (f : Space3 → Vec3) (v : Vec3)
    (h : ∀ i j, Integrable (fun y => D y i j * f y j) μ) :
    ⟪v, mirrorVec (∫ y, WithLp.toLp 2 ((D y).mulVec (f y)) ∂μ)⟫_ℂ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ y, conj (v i) * ((maxwellSplit_sign i * D y i j) * f y j) ∂μ := by
  have hrow (i : Fin 3) : Integrable (fun y => ∑ j, D y i j * f y j) μ :=
    integrable_finsetSum _ fun j _ => h i j
  have hcoord (i : Fin 3) :
      (∫ y, WithLp.toLp 2 ((D y).mulVec (f y)) ∂μ : Vec3) i = ∑ j, ∫ y, D y i j * f y j ∂μ := by
    rw [eval_integral_piLp (fun i => hrow i) i, ← integral_finsetSum _ fun j _ => h i j]
    rfl
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply', maxwellSplit_mirrorVec_apply, hcoord, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

private theorem maxwellSplit_inner_kernel
    (k a b d : ℝ) (hk : 0 < k) (hd : a + b < d)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hK : ∀ f, K f =ᵐ[ν] fun x =>
      mirrorVec (∫ y,
        WithLp.toLp 2 ((dyadic k (mirror d x - y)).mulVec (f y)) ∂μ))
    (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) :
    ⟪g, K f⟫_ℂ = ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ p : Space3 × Space3, conj (g p.1 i) *
        ((maxwellSplit_sign i * dyadic k (mirror d p.1 - p.2) i j) * f p.2 j) ∂(ν.prod μ) := by
  have hint (i j : Fin 3) := (maxwellSplit_entry_pairing k a b d 1 hk hd one_pos μ ν hμ hν i j
    (fun y => f y j) (fun x => g x i) (maxwellSplit_integrable_coord μ f j)
    (maxwellSplit_integrable_coord ν g i)).1
  have hone (i j : Fin 3) : ∀ᵐ x ∂ν,
      Integrable (fun y => dyadic k (mirror d x - y) i j * f y j) μ := by
    have h := (maxwellSplit_entry_pairing k a b d 1 hk hd one_pos μ ν hμ hν i j
      (fun y => f y j) (fun _ => 1) (maxwellSplit_integrable_coord μ f j)
      (integrable_const _)).1
    have hs0 : maxwellSplit_sign i ≠ 0 := by
      rw [← norm_ne_zero_iff, maxwellSplit_norm_sign]
      exact one_ne_zero
    filter_upwards [h.prod_right_ae] with x hx
    refine (integrable_const_mul_iff hs0.isUnit _).1 (hx.congr ?_)
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [map_one, one_mul]
    ring
  calc
    ⟪g, K f⟫_ℂ = ∫ x, ⟪g x, K f x⟫_ℂ ∂ν := rfl
    _ = ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ∫ y, conj (g x i) *
        ((maxwellSplit_sign i * dyadic k (mirror d x - y) i j) * f y j) ∂μ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hK f, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hone i j] with x hx hi
      rw [hx]
      exact maxwellSplit_point_pairing μ (fun y => dyadic k (mirror d x - y)) f (g x) hi
    _ = _ := by
      rw [integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hint i j).integral_prod_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hint i j).integral_prod_left]
      exact Finset.sum_congr rfl fun j _ => (integral_prod _ (hint i j)).symm

/-! ### Integrability of the polarized amplitudes -/

private noncomputable def maxwellSplit_polWeight
    (k d : ℝ) (s : Fin 2) (i j : Fin 3) (q : ℝ × ℝ) : ℂ :=
  ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
    (conj (pol k s (wv k q.1 q.2) i) * pol k s (wv k q.1 q.2) j)

private theorem maxwellSplit_continuous_pol (k : ℝ) (s : Fin 2) (i : Fin 3) :
    Continuous (fun q : ℝ × ℝ => pol k s (wv k q.1 q.2) i) := by
  have hw := maxwellSplit_continuous_wv k
  have h0 : Continuous fun q : ℝ × ℝ => wv k q.1 q.2 0 := (continuous_apply 0).comp hw
  have h1 : Continuous fun q : ℝ × ℝ => wv k q.1 q.2 1 := (continuous_apply 1).comp hw
  have h2 : Continuous fun q : ℝ × ℝ => wv k q.1 q.2 2 := (continuous_apply 2).comp hw
  by_cases hs : s = 0
  · simp only [pol, hs, if_true]
    fin_cases i
    · exact h1
    · exact h0.neg
    · exact continuous_const
  · simp only [pol, hs, if_false]
    fin_cases i
    · exact (h2.mul h0).div_const _
    · exact (h2.mul h1).div_const _
    · exact ((h0.pow 2).add (h1.pow 2)).neg.div_const _

private theorem maxwellSplit_norm_pol_le (k t α : ℝ) (hk : 0 < k) (ht : 0 < t)
    (s : Fin 2) (i : Fin 3) :
    ‖pol k s (wv k t α) i‖ ≤ (1 + 2 / k) * ((1 + k) * (1 + t)) ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (1 + k) * (1 + t) := ⟨_, rfl⟩
  have hv (l : Fin 3) : ‖wv k t α l‖ ≤ W := hW ▸ maxwellSplit_norm_wv_high k t α hk ht l
  have hW1 : 1 ≤ W := by
    rw [hW]
    nlinarith [mul_pos hk ht]
  have hW0 : 0 ≤ W := by linarith
  have hkn : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have hk2 : 0 ≤ 2 / k * W ^ 2 := by positivity
  have hWW : W ≤ (1 + 2 / k) * W ^ 2 := by nlinarith
  have hdiv (z : ℂ) (hz : ‖z‖ ≤ 2 * W ^ 2) : ‖z / (k : ℂ)‖ ≤ (1 + 2 / k) * W ^ 2 := by
    rw [norm_div, hkn]
    calc
      _ ≤ 2 * W ^ 2 / k := div_le_div_of_nonneg_right hz hk.le
      _ = 2 / k * W ^ 2 := by ring
      _ ≤ _ := by nlinarith [sq_nonneg W]
  have hmul (l m : Fin 3) : ‖wv k t α l * wv k t α m‖ ≤ W ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hv l) (hv m) (norm_nonneg _) hW0
  rw [← hW]
  by_cases hs : s = 0
  · simp only [pol, hs, if_true]
    fin_cases i
    · exact (hv 1).trans hWW
    · change ‖-wv k t α 0‖ ≤ _
      rw [norm_neg]
      exact (hv 0).trans hWW
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      positivity
  · simp only [pol, hs, if_false]
    fin_cases i
    · exact hdiv _ ((hmul 2 0).trans (by nlinarith [sq_nonneg W]))
    · exact hdiv _ ((hmul 2 1).trans (by nlinarith [sq_nonneg W]))
    · refine hdiv _ ?_
      rw [norm_neg, pow_two, pow_two]
      refine (norm_add_le _ _).trans ?_
      linarith [hmul 0 0, hmul 1 1]

private theorem maxwellSplit_measurable_polWeight (k d : ℝ) (s : Fin 2)
    (i j : Fin 3) : Measurable (maxwellSplit_polWeight k d s i j) := by
  have he : Measurable (fun q : ℝ × ℝ =>
      ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ)) := by fun_prop
  exact he.mul ((Complex.continuous_conj.comp (maxwellSplit_continuous_pol k s i)).mul
    (maxwellSplit_continuous_pol k s j)).measurable

private theorem maxwellSplit_polWeight_bound (k d : ℝ) (hk : 0 < k) (s : Fin 2) (i j : Fin 3)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    ‖maxwellSplit_polWeight k d s i j q‖ ≤
      ((1 + 2 / k) ^ 2 * (1 + k) ^ 4 / k ^ 2) * (1 + q.1) ^ 4 * Real.exp (-(q.1 * d)) := by
  have hv (l : Fin 3) := maxwellSplit_norm_pol_le k q.1 q.2 hk hq s l
  have hexp : ‖((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ)‖ ≤
      Real.exp (-(q.1 * d)) / k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (by nlinarith [sq_nonneg q.1])
  calc
    _ = ‖((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ)‖ *
        (‖pol k s (wv k q.1 q.2) i‖ * ‖pol k s (wv k q.1 q.2) j‖) := by
      simp only [maxwellSplit_polWeight, norm_mul, RCLike.norm_conj]
    _ ≤ Real.exp (-(q.1 * d)) / k ^ 2 *
        (((1 + 2 / k) * ((1 + k) * (1 + q.1)) ^ 2) *
          ((1 + 2 / k) * ((1 + k) * (1 + q.1)) ^ 2)) :=
      mul_le_mul hexp (mul_le_mul (hv i) (hv j) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem maxwellSplit_integrable_polAmp
    (k a b d T₀ : ℝ) (hk : 0 < k) (hd : a + b < d) (hT : 0 < T₀)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) (s : Fin 2) :
    Integrable
      (fun q : ℝ × ℝ =>
        ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
          (conj (polAmp k ν s g q.1 q.2) * polAmp k μ s f q.1 q.2))
      (ampHigh T₀) := by
  have hij (i j : Fin 3) : Integrable (fun q : ℝ × ℝ => maxwellSplit_polWeight k d s i j q *
      (conj (fieldAmp k ν g i q.1 q.2) * fieldAmp k μ f j q.1 q.2)) (ampHigh T₀) :=
    (maxwellSplit_dominated_pair
      (maxwellSplit_dominated_high k a b d T₀ _ hd hT _
        (maxwellSplit_measurable_polWeight k d s i j)
        (maxwellSplit_polWeight_bound k d hk s i j)) μ ν hμ hν
      (fun y => f y j) (fun x => g x i) (maxwellSplit_integrable_coord μ f j)
      (maxwellSplit_integrable_coord ν g i)).1
  refine (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hij i j).congr
      (Filter.Eventually.of_forall fun q => ?_)
  simp only [polAmp, map_sum, map_mul, maxwellSplit_polWeight]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/--
The kernel identity on the high waves and the integrability of the polarized amplitudes.
Both negligible bounded-wave operators are supplied with their pairing formulas.
-/
private theorem maxwellSplit_kernel_high_identity
    (k a b d : ℝ) (hk : 0 < k) (hd : a + b < d)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hK : ∀ f, K f =ᵐ[ν] fun x =>
      mirrorVec (∫ y,
        WithLp.toLp 2 ((dyadic k (mirror d x - y)).mulVec (f y)) ∂μ))
    (T₀ : ℝ) (hT : 0 < T₀)
    (E : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hE : ∀ f g, ⟪g, E f⟫_ℂ = maxwellSplit_lowForm k d T₀ μ ν f g)
    (P : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hP : ∀ f g, ⟪g, P f⟫_ℂ = maxwellSplit_propForm k d μ ν f g) :
    (∀ (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) (s : Fin 2),
      Integrable
        (fun q : ℝ × ℝ =>
          ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
            (conj (polAmp k ν s g q.1 q.2) * polAmp k μ s f q.1 q.2))
        (ampHigh T₀)) ∧
    ∀ f g, ⟪g, (K - (E + P)) f⟫_ℂ =
      (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
        ∫ q : ℝ × ℝ, ((Real.exp (-(q.1 * d)) : ℝ) : ℂ) *
          (∑ i : Fin 3, ∑ j : Fin 3,
            conj (fieldAmp k ν g i q.1 q.2) * maxwellSplit_sign i *
              ((if i = j then 1 else 0) +
                wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2) *
              fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ := by
  refine ⟨maxwellSplit_integrable_polAmp k a b d T₀ hk hd hT μ ν hμ hν, fun f g => ?_⟩
  have hentry (i j : Fin 3) := (maxwellSplit_entry_pairing k a b d T₀ hk hd hT μ ν hμ hν i j
    (fun y => f y j) (fun x => g x i) (maxwellSplit_integrable_coord μ f j)
    (maxwellSplit_integrable_coord ν g i)).2
  have hint (i j : Fin 3) : Integrable (fun q : ℝ × ℝ => maxwellSplit_highWeight k d i j q *
      (conj (fieldAmp k ν g i q.1 q.2) * fieldAmp k μ f j q.1 q.2)) (ampHigh T₀) :=
    (maxwellSplit_dominated_pair
      (maxwellSplit_dominated_highWeight k a b d T₀ hk hd hT i j) μ ν hμ hν
      (fun y => f y j) (fun x => g x i) (maxwellSplit_integrable_coord μ f j)
      (maxwellSplit_integrable_coord ν g i)).1
  have hK' : ⟪g, K f⟫_ℂ = maxwellSplit_lowForm k d T₀ μ ν f g +
      maxwellSplit_propForm k d μ ν f g +
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ q : ℝ × ℝ, maxwellSplit_highWeight k d i j q *
        (conj (fieldAmp k ν g i q.1 q.2) * fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ := by
    rw [maxwellSplit_inner_kernel k a b d hk hd μ ν hμ hν K hK f g]
    simp only [hentry, Finset.sum_add_distrib]
    rfl
  have hsub : ⟪g, (K - (E + P)) f⟫_ℂ = ⟪g, K f⟫_ℂ - (⟪g, E f⟫_ℂ + ⟪g, P f⟫_ℂ) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, inner_sub_right,
      inner_add_right]
  have hsum (i : Fin 3) : ∑ j : Fin 3, ∫ q : ℝ × ℝ, maxwellSplit_highWeight k d i j q *
        (conj (fieldAmp k ν g i q.1 q.2) * fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ =
      ∫ q : ℝ × ℝ, ∑ j : Fin 3, maxwellSplit_highWeight k d i j q *
        (conj (fieldAmp k ν g i q.1 q.2) * fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ :=
    (integral_finsetSum _ fun j _ => hint i j).symm
  rw [hsub, hE, hP, hK', add_sub_cancel_left, ← integral_const_mul]
  simp only [hsum]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [maxwellSplit_highWeight]
  ring

/--
After removing the constructed low evanescent operator, the remaining
negligible contribution is the propagating part.
-/
private theorem maxwellSplit_high_after_low_evanescent
    (k a b d : ℝ) (hk : 0 < k) (hd : a + b < d)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hK : ∀ f, K f =ᵐ[ν] fun x =>
      mirrorVec (∫ y,
        WithLp.toLp 2 ((dyadic k (mirror d x - y)).mulVec (f y)) ∂μ))
    (T₀ : ℝ) (hT : 0 < T₀)
    (E : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hE : ∀ f g, ⟪g, E f⟫_ℂ = maxwellSplit_lowForm k d T₀ μ ν f g) :
    ∃ P : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      IsNegligible (snum P) ∧
      (∀ (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) (s : Fin 2),
        Integrable
          (fun q : ℝ × ℝ =>
            ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
              (conj (polAmp k ν s g q.1 q.2) * polAmp k μ s f q.1 q.2))
          (ampHigh T₀)) ∧
      ∀ f g, ⟪g, (K - (E + P)) f⟫_ℂ =
        (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
          ∫ q : ℝ × ℝ, ((Real.exp (-(q.1 * d)) : ℝ) : ℂ) *
            (∑ i : Fin 3, ∑ j : Fin 3,
              conj (fieldAmp k ν g i q.1 q.2) * maxwellSplit_sign i *
                ((if i = j then 1 else 0) +
                  wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2) *
                fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ := by
  obtain ⟨P, hP, hPform⟩ :=
    maxwellSplit_low_propagating k a b d hk μ ν hμ hν
  obtain ⟨hint, hhigh⟩ :=
    maxwellSplit_kernel_high_identity
      k a b d hk hd μ ν hμ hν K hK T₀ hT E hE P hPform
  exact ⟨P, hP, hint, hhigh⟩

/--
The remaining analytic step: construct the negligible bounded-wave part,
justify the high-wave kernel formula, and establish the two integrability bounds.
The facing-wave identities and polarization algebra are proved separately above.
Negligibility of finite sums of lifted scalar blocks is handled by
`maxwellSplit_negligible_blocks` and `maxwellSplit_negligible_add`.
-/
private theorem maxwellSplit_analytic_remainder
    (k a b d : ℝ) (hk : 0 < k) (hd : a + b < d)
    (μ ν : Measure Space3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Metric.closedBall 0 a)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hK : ∀ f, K f =ᵐ[ν] fun x =>
      mirrorVec (∫ y,
        WithLp.toLp 2 ((dyadic k (mirror d x - y)).mulVec (f y)) ∂μ))
    (T₀ : ℝ) (hT : 0 < T₀) :
    ∃ K' : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν,
      IsNegligible (snum K') ∧
      (∀ (f : Lp Vec3 2 μ) (g : Lp Vec3 2 ν) (s : Fin 2),
        Integrable
          (fun q : ℝ × ℝ =>
            ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
              (conj (polAmp k ν s g q.1 q.2) * polAmp k μ s f q.1 q.2))
          (ampHigh T₀)) ∧
      ∀ f g, ⟪g, (K - K') f⟫_ℂ =
        (((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ)) *
          ∫ q : ℝ × ℝ, ((Real.exp (-(q.1 * d)) : ℝ) : ℂ) *
            (∑ i : Fin 3, ∑ j : Fin 3,
              conj (fieldAmp k ν g i q.1 q.2) * maxwellSplit_sign i *
                ((if i = j then 1 else 0) +
                  wv k q.1 q.2 i * wv k q.1 q.2 j / (k : ℂ) ^ 2) *
                fieldAmp k μ f j q.1 q.2) ∂ampHigh T₀ := by
  obtain ⟨E, hE, hEform⟩ :=
    maxwellSplit_low_evanescent k a b d T₀ hT μ ν hμ hν
  obtain ⟨P, hP, hint, hhigh⟩ :=
    maxwellSplit_high_after_low_evanescent
      k a b d hk hd μ ν hμ hν K hK T₀ hT E hEform
  exact ⟨E + P, maxwellSplit_negligible_add E P hE hP, hint, hhigh⟩

theorem maxwell_split (k a b d : ℝ) (hk : 0 < k) (hd : a + b < d) (μ ν : Measure Space3) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Metric.closedBall 0 a)ᶜ = 0) (hν : ν (Metric.closedBall 0 b)ᶜ = 0)
    (K : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν)
    (hK : ∀ f, K f =ᵐ[ν] fun x => mirrorVec (∫ y, WithLp.toLp 2 ((dyadic k (mirror d x - y)).mulVec (f y)) ∂μ)) :
    HasWaveForm k d 1 2 polSign (polAmp k μ) (polAmp k ν) K := by
  intro T₀ hT
  obtain ⟨K', hneg, hint, hhigh⟩ :=
    maxwellSplit_analytic_remainder k a b d hk hd μ ν hμ hν K hK T₀ hT
  refine ⟨K', hneg, ?_⟩
  intro f g
  let A : Fin 2 → (ℝ × ℝ) → ℂ := fun s q =>
    ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ 1 : ℝ) : ℂ) *
      (conj (polAmp k ν s g q.1 q.2) * polAmp k μ s f q.1 q.2)
  have hA (s : Fin 2) : Integrable (A s) (ampHigh T₀) := by
    exact hint f g s
  calc
    ⟪g, (K - K') f⟫_ℂ =
        ∫ q, ∑ s : Fin 2, polSign s * A s q ∂ampHigh T₀ := by
      rw [hhigh f g, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun q => by
        simpa only [A, polAmp] using
          maxwellSplit_polarized_integrand k hk d q.1 q.2
            (fun j => fieldAmp k μ f j q.1 q.2)
            (fun i => fieldAmp k ν g i q.1 q.2))
    _ = ∑ s : Fin 2, polSign s * ∫ q, A s q ∂ampHigh T₀ := by
      simp only [Fin.sum_univ_two]
      rw [integral_add ((hA 0).const_mul (polSign 0))
        ((hA 1).const_mul (polSign 1))]
      simp only [integral_const_mul]
    _ = _ := rfl

end MaxwellCapacity
