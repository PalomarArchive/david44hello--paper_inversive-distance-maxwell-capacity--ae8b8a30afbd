/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SlopeStructure
public import MaxwellCapacity.Waves.Collar
public import MaxwellCapacity.Waves.Debye
public import MaxwellCapacity.Waves.Master

/-! Amplitudes of plane waves, apertures, and the wave form of an operator (Theorems 1 and 2). -/

@[expose] public noncomputable section

open MeasureTheory Set Complex
open scoped InnerProductSpace ComplexConjugate

namespace MaxwellCapacity

/-- The evanescent wave vector with vertical part `t` and azimuth `α`, on the cone `w · w = -k²`. -/
def wv (k t α : ℝ) : Fin 3 → ℂ := waveVec ((√(t ^ 2 + k ^ 2) : ℝ) : ℂ) ((t : ℝ) : ℂ) α

/-- The sum `∑ c_{m,i} β_l(r) λ^{|m|} t^i e^{imα}`. -/
def modeSum (k r : ℝ) (c : HarmSeq) (t α : ℝ) : ℂ := ∑' p : ℤ × ℕ, c p * modeAmp k r p.1 p.2 t α

/-- The measure `dt dα` on `(T₀, ∞) × (0, 2π]`. -/
def ampHigh (T₀ : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Ioi T₀)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

/-- The amplitude `∫ e^{w·y} f(y) dμ(y)` of a scalar density. -/
def scalarAmp (k : ℝ) (μ : Measure Space3) (f : Lp ℂ 2 μ) (t α : ℝ) : ℂ := ∫ y, planeWave (wv k t α) y * f y ∂μ

/-- The amplitude of the `i`-th component of a current. -/
def fieldAmp (k : ℝ) (μ : Measure Space3) (f : Lp Vec3 2 μ) (i : Fin 3) (t α : ℝ) : ℂ :=
  ∫ y, planeWave (wv k t α) y * f y i ∂μ

/-- The two polarization vectors. -/
def pol (k : ℝ) (s : Fin 2) (w : Fin 3 → ℂ) : Fin 3 → ℂ := if s = 0 then polOne w else polTwo k w

/-- The amplitude of a current in the polarization `s`. -/
def polAmp (k : ℝ) (μ : Measure Space3) (s : Fin 2) (f : Lp Vec3 2 μ) (t α : ℝ) : ℂ :=
  ∑ i, pol k s (wv k t α) i * fieldAmp k μ f i t α

section
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A space `X` of sources with `p` polarization amplitudes `φ s`: they are square-summable families of modes for every radius
above `a`, and for every radius below `a` all families of modes occur, up to finite rank. -/
structure IsAperture (k a : ℝ) (e p : ℕ) (φ : Fin p → X → ℝ → ℝ → ℂ) : Prop where
  modes : ∀ r, a < r → ∀ s, ∃ C : X →L[ℂ] HarmSeq, ∀ x t α, 0 < t → φ s x t α = modeSum k r (C x) t α
  full : ∀ r' r, 0 < r' → r' < a → a < r → ∃ (B : Fin p → HarmSeq →L[ℂ] X) (F : Fin p → Fin p → HarmSeq →L[ℂ] HarmSeq),
    (∀ s s', FiniteDimensional ℂ (LinearMap.range (F s s' : HarmSeq →ₗ[ℂ] HarmSeq))) ∧
    ∀ s s' c t α, 0 < t → φ s (B s' c) t α =
      (if s = s' then (((t ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * modeSum k r' c t α else 0) + modeSum k r (F s s' c) t α

/-- Up to negligible operators, `K` is a superposition of evanescent waves with the amplitudes `φ` of the sources and `ψ` of the
receivers, at distance `d`. -/
def HasWaveForm (k d : ℝ) (e p : ℕ) (σ : Fin p → ℂ) (φ : Fin p → X → ℝ → ℝ → ℂ) (ψ : Fin p → Y → ℝ → ℝ → ℂ) (K : X →L[ℂ] Y) :
    Prop :=
  ∀ T₀ : ℝ, 0 < T₀ → ∃ K' : X →L[ℂ] Y, IsNegligible (snum K') ∧ ∀ x y, ⟪y, (K - K') x⟫_ℂ =
    ∑ s, σ s * ∫ q, ((Real.exp (-(q.1 * d)) / (q.1 ^ 2 + k ^ 2) ^ e : ℝ) : ℂ) * (conj (ψ s y q.1 q.2) * φ s x q.1 q.2) ∂ampHigh T₀

end

/-- Reflection in a horizontal plane and shift: it maps a neighbourhood of the origin to the opposite side at distance `d`. -/
def mirror (d : ℝ) (x : Space3) : Space3 := !₂[x 0, x 1, d - x 2]

/-- The same reflection for vectors. -/
def mirrorVec (v : Vec3) : Vec3 := !₂[v 0, v 1, -v 2]

end MaxwellCapacity
