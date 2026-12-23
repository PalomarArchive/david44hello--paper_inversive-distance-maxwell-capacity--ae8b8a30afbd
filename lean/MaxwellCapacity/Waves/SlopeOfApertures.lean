/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.JoinLower
public import MaxwellCapacity.Waves.JoinUpper

/-! The slope of every operator in wave form between two apertures. -/

@[expose] public section

open Filter Topology

namespace MaxwellCapacity

theorem inversiveDist_pos (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) : 0 < inversiveDist a b d := by
  unfold inversiveDist
  apply Real.arcosh_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem slope_of_apertures {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (k a b d : ℝ) (e p : ℕ) (hk : e = 0 ∨ k ≠ 0)
    (he : e ≤ 1) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) (σ : Fin p → ℂ) (hσ : ∀ s, σ s ≠ 0)
    (φ : Fin p → X → ℝ → ℝ → ℂ) (ψ : Fin p → Y → ℝ → ℝ → ℂ) (hφ : IsAperture k a e p φ) (hψ : IsAperture k b e p ψ)
    (K : X →L[ℂ] Y) (hK : HasWaveForm k d e p σ φ ψ K) :
    (∀ n, 0 < snum K n) ∧
      Tendsto (fun n : ℕ => -Real.log (snum K n) / √((n : ℝ) + 1)) atTop (𝓝 (inversiveDist a b d / √(p : ℝ))) :=
  slope_of_product_bounds (snum K) (snum_antitone K) (snum_nonneg K) _ (inversiveDist_pos a b d ha hb hd) p hp
    (fun ε hε hεh => upper_join k a b d e p hk hp ha hb hd σ φ ψ hφ hψ K hK ε hε hεh)
    (fun ε hε => lower_join k a b d e p hp ha hb hd σ hσ φ ψ hφ hψ he K hK ε hε)

end MaxwellCapacity
