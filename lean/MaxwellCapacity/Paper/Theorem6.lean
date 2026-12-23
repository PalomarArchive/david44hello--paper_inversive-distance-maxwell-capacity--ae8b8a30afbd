/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Gravity.ArrayLower
public import MaxwellCapacity.Gravity.ArrayUpper
public import MaxwellCapacity.Gravity.GravityAdm
public import MaxwellCapacity.Gravity.GravityBases
public import MaxwellCapacity.Gravity.GravityCells
public import MaxwellCapacity.Gravity.GravityDensity
public import MaxwellCapacity.Gravity.GravityNet
public import MaxwellCapacity.Gravity.GravityRigid
public import MaxwellCapacity.Gravity.GravitySignal
public import MaxwellCapacity.Harmonics.AngularMult

/-! Theorem 6 in the form of the statements. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

/-- Upper and lower bound together. -/
theorem gravityLaw_of_model {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Adm : X → Prop) (u : X → Y) (v : X → ℕ → ℝ) (h : ℝ) (hh : 0 < h) (p : ℕ) (hp : p ≤ 1)
    (H : IsGravityModel Adm u v h p) : HasGravityLaw (fun σ r => arrayCapacity Adm u σ r) h (p + 1) := by
  refine hasGravityLaw_of_formula _ h _ hh ?_
  obtain ⟨E₁, L₁, h1⟩ := arrayCapacity_le Adm u v h hh p hp H
  obtain ⟨E₂, L₂, h2⟩ := le_arrayCapacity Adm u v h hh p hp H
  refine ⟨max |E₁| |E₂|, max L₁ L₂, fun σ hσ hL r => ?_⟩
  have h1 := h1 σ hσ ((le_max_left _ _).trans hL) r
  have h2 := h2 σ hσ ((le_max_right _ _).trans hL) r
  set L := Real.log (1 / σ)
  set D := degreeSum h (p + 1) L r
  have hD : 0 ≤ D := tsum_nonneg fun j => by split_ifs <;> simp
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hfin : arrayCapacity Adm u σ r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine ⟨hfin, ?_⟩
  have a1 : E₁ * L ^ 2 ≤ max |E₁| |E₂| * L ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hL2
  have a2 : E₂ * L ^ 2 ≤ max |E₁| |E₂| * L ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hL2
  have a0 : 0 ≤ max |E₁| |E₂| * L ^ 2 := mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hL2
  have b1 : (arrayCapacity Adm u σ r).toReal ≤ D + max |E₁| |E₂| * L ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hD a0) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    linarith
  have b2 : D - max |E₁| |E₂| * L ^ 2 ≤ (arrayCapacity Adm u σ r).toReal := by
    have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The parts of the model that hold for all masses. -/
theorem gravity_model (Adm : Measure Space3 → Prop) (a b d M θa θb : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (hM : 0 < M)
    (hθa : 0 < θa) (hθb : 0 < θb) (h1 : a * Real.cosh θa + b * Real.cosh θb = d) (h2 : a * Real.sinh θa = b * Real.sinh θb)
    (hAdm : ∀ μ, Adm μ → IsMassSymbol 0 a M μ) (hmeas : MeasurableSet {μ | Adm μ}) (p : ℕ)
    (hnet : ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → ∃ T : Finset (ℕ → ℝ), T.Nonempty ∧ (T.card : ℝ) ≤ Real.exp (C * J ^ 2) ∧
      ∀ μ, Adm μ → ∃ t ∈ T, ∑ j ∈ Finset.range (J ^ 2),
        (((Nat.sqrt j : ℝ) + 1) ^ (2 * p) * (sourceMoment (Real.exp (-θa)) a μ j - t j)) ^ 2 ≤ C * J ^ (2 * p))
    (hcells : ∃ (ε c₀ : ℝ) (C : ℕ), 0 < ε ∧ 0 < c₀ ∧ ∀ J : ℕ, 1 ≤ J →
      ∃ (N : ℕ) (x : (Fin N → ℝ) → Measure Space3) (v₀ : ℕ → ℝ) (W : Fin N → ℕ → ℝ) (Z : Fin 4 → ℕ → ℝ), N ≤ C * J ^ 2 ∧
        Measurable x ∧
        (∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) →
          Adm (x c) ∧ ∀ j, sourceMoment (Real.exp (-θa)) a (x c) j = v₀ j + ∑ i, c i * W i j) ∧
        ∀ q : ℕ → ℝ, (∀ k, ∑ j ∈ Finset.range (J ^ 2), q j * Z k j = 0) →
          c₀ / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), (q j / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 ≤
            ∑ i, (∑ j ∈ Finset.range (J ^ 2), q j * W i j) ^ 2) :
    IsGravityModel Adm (accelClass (d • axis3) b) (sourceMoment (Real.exp (-θa)) a) (θa + θb) p := by
  have hfin : ∀ μ, Adm μ → IsFiniteMeasure μ := fun μ hμ => ⟨by rw [(hAdm μ hμ).2.1]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hmeas, fun g => ?_, ?_, ?_, hnet, hcells⟩
  · obtain ⟨A, hA, hA'⟩ := exists_measurable_reading a b d ha hb hd g
    exact ⟨A, hA, fun μ hμ => hA' μ (hfin μ hμ) (hAdm μ hμ).1⟩
  · obtain ⟨S, R, z, hS, hR⟩ := exists_signal a b d θa θb ha hb hθa hθb h1 h2
    exact ⟨S, R, z, fun μ hμ => hS μ (hfin μ hμ) (hAdm μ hμ).1, hR⟩
  · obtain ⟨C, hC⟩ := sum_sq_sourceMoment_le (Real.exp (-θa)) a M (Real.exp_pos _) (by simpa using hθa) ha hM.le
    exact ⟨C, fun μ hμ => hC μ (hAdm μ hμ).1 (hAdm μ hμ).2.1.le⟩

/-- The volume measure of the unit ball, stretched by the factor `a`, has a density of at most `1 / a³`. -/
theorem isBase_volume_scaled (a : ℝ) (ha : 0 < a) :
    ((volume : Measure Space3).restrict (Metric.closedBall 0 1)).map (fun y => a • y) ≤
      ENNReal.ofReal ((a ^ 3)⁻¹) • (volume : Measure Space3) := by
  have h1 : ((volume : Measure Space3).map fun y => a • y) = ENNReal.ofReal ((a ^ 3)⁻¹) • (volume : Measure Space3) := by
    have := Measure.map_addHaar_smul (volume : Measure Space3) ha.ne'
    rw [this]
    simp [abs_of_pos (inv_pos.2 (pow_pos ha 3)), finrank_euclideanSpace]
  rw [← h1]
  exact Measure.map_mono Measure.restrict_le_self (measurable_const_smul a)

/-- The volume of a ball of radius `a`. -/
theorem volume_real_closedBall_scaled (a : ℝ) (ha : 0 < a) (c : Space3) :
    (volume (Metric.closedBall c a)).toReal = a ^ 3 * (volume : Measure Space3).real (Metric.closedBall 0 1) := by
  have := Measure.addHaar_closedBall (volume : Measure Space3) c ha.le
  rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
  rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]

/-- **Theorem 6.** Newtonian gravity: nonnegative mass of fixed total `M > 0` in one closed ball, with the center of mass at
the center of the ball, and the best array of at most `r` orthonormal weightings of the normal acceleration on the sphere of
a second, disjoint closed ball, both of positive radius, with independent Gaussian noise. General masses have `κ = 1`.
Densities below a bound `B` have `κ = 2`, for every `B` above the mean density. The gravitational constant is `1`: another
scale changes `L` by a constant, which is inside `O(L²)`. -/
theorem theorem6 (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (ca cb : Space3) (hd : a + b < dist ca cb) :
    HasGravityLaw (fun σ r => gravityCapacity (IsMassSymbol ca a M) cb b σ r) (inversiveDist a b (dist ca cb)) 1 ∧
    ∀ B : ℝ, M / (volume (Metric.closedBall ca a)).toReal < B →
      HasGravityLaw (fun σ r => gravityCapacity (IsCappedSymbol ca a M B) cb b σ r) (inversiveDist a b (dist ca cb)) 2 := by
  obtain ⟨e, he1, he2⟩ := exists_isometry_to_axis ca cb
  obtain ⟨θa, θb, hθa, hθb, h1, h2, h3⟩ := exists_radical_plane a b (dist ca cb) ha hb hd
  set d := dist ca cb with hd'
  have he2 : e cb = d • axis3 := he2
  have hs := Real.exp_pos (-θa)
  have hs1 : Real.exp (-θa) < 1 := by simpa using hθa
  have hh : 0 < θa + θb := add_pos hθa hθb
  have hmem : ∀ μ, IsMassSymbol 0 a M μ → MemLp (normalAcceleration (d • axis3) b μ) 2 (sphereArea (d • axis3) b) := by
    intro μ hμ
    haveI : IsFiniteMeasure μ := ⟨by rw [hμ.2.1]; exact ENNReal.ofReal_lt_top⟩
    exact memLp_normalAcceleration a b d ha hb hd μ hμ.1
  rw [← h3]
  constructor
  · have hmove : (fun σ r => gravityCapacity (IsMassSymbol ca a M) cb b σ r) =
        fun σ r => arrayCapacity (IsMassSymbol 0 a M) (accelClass (d • axis3) b) σ r := by
      funext σ r
      rw [← gravityCapacity_eq_arrayCapacity _ _ _ _ _ hmem, ← he2]
      exact (gravityCapacity_isometry e _ _ (fun μ => by rw [isMassSymbol_isometry e, he1]) cb b σ hb r).symm
    rw [hmove]
    have hmodel : IsGravityModel (IsMassSymbol 0 a M) (accelClass (d • axis3) b) (sourceMoment (Real.exp (-θa)) a) (θa + θb) 0 := by
      refine gravity_model _ a b d M θa θb ha hb hd hM hθa hθb h1 h2 (fun μ hμ => hμ) (measurableSet_isMassSymbol _ _ _) 0 ?_ ?_
      · obtain ⟨C, hC⟩ := exists_moment_net (Real.exp (-θa)) a M hs hs1 ha hM.le
        refine ⟨C, fun J hJ => ?_⟩
        obtain ⟨T, hT, hT', hT''⟩ := hC J hJ
        refine ⟨T, hT, hT', fun μ hμ => ?_⟩
        simpa using hT'' μ hμ.1 hμ.2.1.le
      · obtain ⟨ε, c₀, C, hε, hc₀, hC⟩ := exists_cell_symbols (Real.exp (-θa)) a M 1 0 hs hs1 ha hM one_pos _ (isBase_sphere _ hs hs1)
        refine ⟨ε, c₀, C, hε, hc₀, fun J hJ => ?_⟩
        obtain ⟨N, x, v₀, W, Z, hN, hx, hc, hq⟩ := hC J hJ
        exact ⟨N, x, v₀, W, Z, hN, hx, fun c hc' => ⟨(hc c hc').1, (hc c hc').2.2⟩, hq⟩
    have := gravityLaw_of_model _ _ _ _ hh 0 zero_le_one hmodel
    simpa using this
  · intro B hB
    have hmove : (fun σ r => gravityCapacity (IsCappedSymbol ca a M B) cb b σ r) =
        fun σ r => arrayCapacity (IsCappedSymbol 0 a M B) (accelClass (d • axis3) b) σ r := by
      funext σ r
      rw [← gravityCapacity_eq_arrayCapacity _ _ _ _ _ (fun μ hμ => hmem μ hμ.1), ← he2]
      exact (gravityCapacity_isometry e _ _ (fun μ => by rw [isCappedSymbol_isometry e, he1]) cb b σ hb r).symm
    rw [hmove]
    set V := (volume : Measure Space3).real (Metric.closedBall 0 1) with hV
    have hVpos : 0 < V := by
      rw [hV, Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (measure_closedBall_lt_top).ne
    have ha3 : 0 < a ^ 3 := pow_pos ha 3
    have hB0 : 0 < B := lt_trans (by rw [volume_real_closedBall_scaled a ha]; positivity) hB
    rw [volume_real_closedBall_scaled a ha, ← hV] at hB
    have hη : 0 < B * a ^ 3 - M / V := by
      have : M / (a ^ 3 * V) * a ^ 3 = M / V := by field_simp
      nlinarith [mul_lt_mul_of_pos_right hB ha3]
    have hmodel : IsGravityModel (IsCappedSymbol 0 a M B) (accelClass (d • axis3) b) (sourceMoment (Real.exp (-θa)) a) (θa + θb) 1 := by
      refine gravity_model _ a b d M θa θb ha hb hd hM hθa hθb h1 h2 (fun μ hμ => hμ.1) (measurableSet_isCappedSymbol _ _ _ _) 1 ?_ ?_
      · obtain ⟨C, hC⟩ := sum_weighted_sourceMoment_le (Real.exp (-θa)) a B hs hs1 ha hB0.le
        refine ⟨max C 0, fun J hJ => ⟨{0}, Finset.singleton_nonempty _, ?_, fun μ hμ => ⟨0, by simp, ?_⟩⟩⟩
        · simpa using mul_nonneg (le_max_right C 0) (sq_nonneg (J : ℝ))
        · have := hC μ hμ.1.1 hμ.2 J hJ
          simp only [Pi.zero_apply, sub_zero, mul_one]
          exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · obtain ⟨ε, c₀, C, hε, hc₀, hC⟩ := exists_cell_symbols (Real.exp (-θa)) a M _ 1 hs hs1 ha hM hη _ (isBase_ball _ hs hs1)
        refine ⟨ε, c₀, C, hε, hc₀, fun J hJ => ?_⟩
        obtain ⟨N, x, v₀, W, Z, hN, hx, hc, hq⟩ := hC J hJ
        refine ⟨N, x, v₀, W, Z, hN, hx, fun c hc' => ⟨⟨(hc c hc').1, ?_⟩, (hc c hc').2.2⟩, hq⟩
        refine (hc c hc').2.1.trans ?_
        have e1 : M / ((volume : Measure Space3).restrict (Metric.closedBall 0 1)).real Set.univ + (B * a ^ 3 - M / V) = B * a ^ 3 := by
          rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, ← hV]
          ring
        rw [e1]
        calc _ ≤ ENNReal.ofReal (B * a ^ 3) • (ENNReal.ofReal ((a ^ 3)⁻¹) • (volume : Measure Space3)) := by
              gcongr
              exact isBase_volume_scaled a ha
          _ = ENNReal.ofReal B • (volume : Measure Space3) := by
              rw [smul_smul, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              field_simp
    have := gravityLaw_of_model _ _ _ _ hh 1 le_rfl hmodel
    norm_num at this
    exact this

end MaxwellCapacity
