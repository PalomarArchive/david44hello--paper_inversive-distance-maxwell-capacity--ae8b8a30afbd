/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-! Plane waves with complex wave vectors, the normalized measure of the unit sphere, solid harmonics. -/

@[expose] public section

open MeasureTheory Complex
open scoped Nat

namespace MaxwellCapacity

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The bilinear product of a complex vector and a point. -/
noncomputable def cdot (w : Fin 3 → ℂ) (x : E3) : ℂ := ∑ i, w i * (x i : ℂ)

/-- The plane wave `e^{w·x}`. -/
noncomputable def planeWave (w : Fin 3 → ℂ) (x : E3) : ℂ := cexp (cdot w x)

/-- The wave vector with transverse length `lam`, azimuth `α` and vertical part `t`. -/
noncomputable def waveVec (lam t : ℂ) (α : ℝ) : Fin 3 → ℂ :=
  ![I * lam * (Real.cos α : ℂ), I * lam * (Real.sin α : ℂ), t]

/-- Rotation invariant probability measure on the unit sphere. -/
noncomputable def sphereMeasure : Measure (Metric.sphere (0 : E3) 1) :=
  ((volume : Measure E3).toSphere Set.univ)⁻¹ • (volume : Measure E3).toSphere

/-- The degree of the index `(m, i)`: `l = i + |m|`. -/
def deg (m : ℤ) (i : ℕ) : ℕ := i + m.natAbs

/-- Solid harmonic of order `m` and degree `l = i + |m|`, normalized on the unit sphere: a multiple of the
`m`-th Fourier coefficient of `(ζ_α · x)^l / l!` with the null vector `ζ_α = (i cos α, i sin α, 1)`. -/
noncomputable def harm (m : ℤ) (i : ℕ) (x : E3) : ℂ :=
  (√(((2 * deg m i + 1) * i ! * (i + 2 * m.natAbs)! : ℕ) : ℝ) : ℂ) *
    ((1 / (2 * (Real.pi : ℂ))) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      cdot (waveVec 1 1 α) x ^ (deg m i) / ((deg m i)! : ℂ) * cexp (-(I * m * α)))

/-- `β_{lm}(a) = a^l / √((2l+1)(l-m)!(l+m)!)`. -/
noncomputable def betaLM (a : ℝ) (l m : ℕ) : ℝ :=
  a ^ l / √(((2 * l + 1) * (l - m)! * (l + m)! : ℕ) : ℝ)

/-- Coefficient of `k^{2q} t^{l-m-2q}` in the monic Legendre polynomial of order `m`. -/
noncomputable def cLMQ (l m q : ℕ) : ℝ :=
  (((2 * l - 2 * q)! * l ! * (l - m)! : ℕ) : ℝ) / (((2 * l)! * q ! * (l - q)! * (l - m - 2 * q)! : ℕ) : ℝ)

/-- Triangular entry `(T_a)_{l, l-2q}` in the block of order `m`. -/
noncomputable def TEntry (k a : ℝ) (l m q : ℕ) : ℝ :=
  cLMQ l m q * k ^ (2 * q) * (betaLM a l m / betaLM a (l - 2 * q) m)

/-- The radial factor `D_l`, an entire function of `y = (k r)^2` with `D_l(0) = 1`. -/
noncomputable def radialFactor (l : ℕ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, (-y) ^ n * ((l + n).choose n : ℝ) * ((2 * l + 1)! : ℝ) / ((2 * l + 2 * n + 1)! : ℝ)

end MaxwellCapacity
