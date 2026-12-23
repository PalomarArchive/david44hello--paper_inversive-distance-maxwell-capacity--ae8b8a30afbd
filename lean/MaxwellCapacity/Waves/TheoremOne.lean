/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapSlope
public import MaxwellCapacity.Waves.Facing
public import MaxwellCapacity.Waves.MaxwellSplit
public import MaxwellCapacity.Waves.SlopeOfApertures
public import MaxwellCapacity.Waves.SurfaceAperture

/-! Theorems 1 and 2. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MaxwellCapacity

theorem ballVol_compl_closedBall (a : ℝ) : ballVol 0 a (Metric.closedBall 0 a)ᶜ = 0 := by
  unfold ballVol
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
  simp

theorem isFiniteMeasure_ballVol (c : Space3) (a : ℝ) : IsFiniteMeasure (ballVol c a) :=
  ⟨by unfold ballVol; rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall c a).measure_lt_top⟩

theorem slope_scalar_sphere (k : ℝ) (hk : 0 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    (∀ n, 0 < snum (scalarOp (outgoing k) (sphereArea ca a) (sphereArea cb b)) n) ∧
      Tendsto (fun n : ℕ => -Real.log (snum (scalarOp (outgoing k) (sphereArea ca a) (sphereArea cb b)) n) / √((n : ℝ) + 1))
        atTop (𝓝 (inversiveDist a b (dist ca cb))) := by
  obtain ⟨K, hK, hs⟩ := facing_scalar_sphere k a b ha hb ca cb hd
  haveI := isFiniteMeasure_sphereArea 0 a
  haveI := isFiniteMeasure_sphereArea 0 b
  have hw := scalar_split k a b (dist ca cb) hk hd _ _ (sphereArea_compl_closedBall a ha) (sphereArea_compl_closedBall b hb) K hK
  have h := slope_of_apertures k a b (dist ca cb) 0 1 (Or.inl rfl) (by norm_num) one_pos ha hb hd _
    (fun _ => by simp [Real.pi_ne_zero]) _ _ (aperture_sphere_scalar k a ha) (aperture_sphere_scalar k b hb) K hw
  simp only [hs]
  simpa using h

theorem slope_scalar_ball (k : ℝ) (hk : 0 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3) (hd : a + b < dist ca cb) :
    (∀ n, 0 < snum (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b)) n) ∧
      Tendsto (fun n : ℕ => -Real.log (snum (scalarOp (outgoing k) (ballVol ca a) (ballVol cb b)) n) / √((n : ℝ) + 1))
        atTop (𝓝 (inversiveDist a b (dist ca cb))) := by
  obtain ⟨K, hK, hs⟩ := facing_scalar_ball k a b ha hb ca cb hd
  haveI := isFiniteMeasure_ballVol 0 a
  haveI := isFiniteMeasure_ballVol 0 b
  have hw := scalar_split k a b (dist ca cb) hk hd _ _ (ballVol_compl_closedBall a) (ballVol_compl_closedBall b) K hK
  have h := slope_of_apertures k a b (dist ca cb) 0 1 (Or.inl rfl) (by norm_num) one_pos ha hb hd _
    (fun _ => by simp [Real.pi_ne_zero]) _ _ (aperture_ball_scalar k a ha) (aperture_ball_scalar k b hb) K hw
  simp only [hs]
  simpa using h

theorem polSign_ne_zero (s : Fin 2) : polSign s ≠ 0 := by
  unfold polSign
  have : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  split_ifs <;> simp [this.ne']

/-- All electric cases at once: an operator between two apertures of currents, cut out of an operator with the facing kernel. -/
theorem hasSlope_maxwell {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (k a b d : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hd : a + b < d) (φ : Fin 2 → X → ℝ → ℝ → ℂ) (ψ : Fin 2 → Y → ℝ → ℝ → ℂ) (hφ : IsAperture k a 1 2 φ)
    (hψ : IsAperture k b 1 2 ψ) (K : X →L[ℂ] Y) (hK : HasWaveForm k d 1 2 polSign φ ψ K) :
    HasSlope K 2 (inversiveDist a b d) := by
  have h := slope_of_apertures k a b d 1 2 (Or.inr hk.ne') le_rfl two_pos ha hb hd _ polSign_ne_zero φ ψ hφ hψ K hK
  exact hasSlope_of_slope K 2 two_pos _ (inversiveDist_pos a b d ha hb hd) h.1 h.2

end MaxwellCapacity
