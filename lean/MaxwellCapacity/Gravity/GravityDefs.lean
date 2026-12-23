/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs
public import MaxwellCapacity.Waves.OneSided
public import MaxwellCapacity.Waves.WaveDefs

/-! Real solid harmonics in one list, the Möbius map of the unit ball, and the abstract channel of positive sources (Theorem 6). -/

@[expose] public noncomputable section

open MeasureTheory Set Complex
open scoped InnerProductSpace ENNReal Nat

namespace MaxwellCapacity

/-- The order `m` of the harmonic with the number `j`. Its degree is `l = ⌊√j⌋`, and `m` runs from `-l` to `l`. -/
def hOrd (j : ℕ) : ℤ := (j : ℤ) - (Nat.sqrt j : ℤ) ^ 2 - Nat.sqrt j

/-- The number `i = l - |m|` of the harmonic with the number `j` among those of its order. -/
def hNum (j : ℕ) : ℕ := Nat.sqrt j - (hOrd j).natAbs

/-- The number in the list of the harmonic with order `m` and number `i`, the inverse of `hOrd`, `hNum`. -/
def hIdx (m : ℤ) (i : ℕ) : ℕ := ((((i + m.natAbs) ^ 2 + (i + m.natAbs) : ℕ) : ℤ) + m).toNat

/-- Real solid harmonics, in one list: degree `⌊√j⌋`, orthonormal on the unit sphere. -/
def sharm (j : ℕ) (x : Space3) : ℝ :=
  if hOrd j = 0 then (harm 0 (hNum j) x).re
  else if 0 < hOrd j then √2 * ((-I) ^ (hOrd j).natAbs * harm ((hOrd j).natAbs : ℤ) (hNum j) x).re
  else √2 * ((-I) ^ (hOrd j).natAbs * harm ((hOrd j).natAbs : ℤ) (hNum j) x).im

/-- The third unit vector. -/
def axis3 : Space3 := EuclideanSpace.single 2 1

/-- The Möbius involution of the unit ball with parameter `s`: the inversion in the sphere with center `e₃ / s` that is
orthogonal to the unit sphere. -/
def mob (s : ℝ) (y : Space3) : Space3 := EuclideanGeometry.inversion (s⁻¹ • axis3) (√(1 - s ^ 2) / s) y

/-- Its conformal factor to the power `1/2`: `|mob y - mob x| = c(y) c(x) |y - x|`. -/
def mobFactor (s : ℝ) (y : Space3) : ℝ := √(1 - s ^ 2) / s / dist y (s⁻¹ • axis3)

/-- Moments of a mass distribution on the ball with center `0` and radius `a`, in the transformed ball. -/
def sourceMoment (s a : ℝ) (μ : Measure Space3) (j : ℕ) : ℝ :=
  ∫ y, mobFactor s (a⁻¹ • y) * sharm j (mob s (a⁻¹ • y)) ∂μ

open Classical in
/-- The normal acceleration as a square-integrable function on the receiving sphere. -/
def accelClass (c : Space3) (b : ℝ) (μ : Measure Space3) : Lp ℝ 2 (sphereArea c b) :=
  if h : MemLp (normalAcceleration c b μ) 2 (sphereArea c b) then h.toLp else 0

section
variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The capacity of the best array of at most `r` orthonormal readings of the signal `u x`, for inputs `x` in `Adm`. -/
def arrayCapacity (Adm : X → Prop) (u : X → Y) (σ : ℝ) (r : ℕ∞) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : (n : ℕ∞) ≤ r) (f : Fin n → Y) (_ : Orthonormal ℝ f)
    (π : Measure X) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ x ∂π, Adm x),
    mutualInfo (realChannelLaw π (fun x i => ⟪f i, u x⟫_ℝ) σ)

/-- What Theorem 6 needs to know about the signal. The signal `u x` is a bounded operator `S`, invertible up to one dimension,
applied to `e^{-h l_j} v_j(x)` with `l_j = ⌊√j⌋`. The moments `v x` of degree `< J` lie near `e^{O(J²)}` centers (weights
`(l + 1)^{2p}`, error `O(J^{2p})`), and `O(J²)` free parameters of the input move them in all directions but four, by at least
`(l + 1)^{-p} / J`. Here `p = 0` for general masses and `p = 1` for bounded densities. -/
structure IsGravityModel [CompleteSpace Y] (Adm : X → Prop) (u : X → Y) (v : X → ℕ → ℝ) (h : ℝ) (p : ℕ) : Prop where
  adm : MeasurableSet {x | Adm x}
  meas : ∀ g : Y, ∃ a : X → ℝ, Measurable a ∧ ∀ x, Adm x → ⟪g, u x⟫_ℝ = a x
  signal : ∃ (S R : Seq2 →L[ℝ] Y) (z : Seq2),
    (∀ x, Adm x → ∃ w : Seq2, (∀ j, w j = Real.exp (-(h * Nat.sqrt j)) * v x j) ∧ u x = S w) ∧
    ∀ q : Seq2, ⟪z, q⟫_ℝ = 0 → ContinuousLinearMap.adjoint S (R q) = q
  moments : ∃ C : ℝ, ∀ x, Adm x → ∀ l : ℕ, ∑ j ∈ Finset.Ico (l ^ 2) ((l + 1) ^ 2), v x j ^ 2 ≤ C * (l + 1)
  net : ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → ∃ T : Finset (ℕ → ℝ), T.Nonempty ∧ (T.card : ℝ) ≤ Real.exp (C * J ^ 2) ∧
    ∀ x, Adm x → ∃ t ∈ T, ∑ j ∈ Finset.range (J ^ 2), (((Nat.sqrt j : ℝ) + 1) ^ (2 * p) * (v x j - t j)) ^ 2 ≤ C * J ^ (2 * p)
  cells : ∃ (ε c₀ : ℝ) (C : ℕ), 0 < ε ∧ 0 < c₀ ∧ ∀ J : ℕ, 1 ≤ J →
    ∃ (N : ℕ) (x : (Fin N → ℝ) → X) (v₀ : ℕ → ℝ) (W : Fin N → ℕ → ℝ) (Z : Fin 4 → ℕ → ℝ), N ≤ C * J ^ 2 ∧ Measurable x ∧
      (∀ c : Fin N → ℝ, (∀ i, |c i| ≤ ε) → Adm (x c) ∧ ∀ j, v (x c) j = v₀ j + ∑ i, c i * W i j) ∧
      ∀ q : ℕ → ℝ, (∀ k, ∑ j ∈ Finset.range (J ^ 2), q j * Z k j = 0) →
        c₀ / J ^ 2 * ∑ j ∈ Finset.range (J ^ 2), (q j / ((Nat.sqrt j : ℝ) + 1) ^ p) ^ 2 ≤
          ∑ i, (∑ j ∈ Finset.range (J ^ 2), q j * W i j) ^ 2

end

/-- A distribution `ν` on the closed unit ball from which cell perturbations are cut: `p = 0` for the surface, `p = 1` for the
volume. Cells of the transformed sphere have weights `g i` with bounded sum whose moments are the integrals of the harmonics over
the cells, times factors of order `(l + 1)^{-p}`. -/
structure IsBase (s : ℝ) (p : ℕ) (ν : Measure Space3) : Prop where
  finite : IsFiniteMeasure ν
  support : ν (Metric.closedBall 0 1)ᶜ = 0
  pos : 0 < ν.real Set.univ
  center : ∀ i, ∫ y, y i ∂ν = 0
  second : ∃ t : ℝ, 0 < t ∧ ∀ i j, ∫ y, y i * y j ∂ν = if i = j then t else 0
  cells : ∃ (C c : ℝ) (γ : ℕ → ℝ), 0 < c ∧ (∀ j, c / ((Nat.sqrt j : ℝ) + 1) ^ p ≤ γ j) ∧
    ∀ (N : ℕ) (ω : Fin N → Set (Metric.sphere (0 : Space3) 1)), (∀ i, MeasurableSet (ω i)) →
      (∀ i j, i ≠ j → Disjoint (ω i) (ω j)) →
      ∃ g : Fin N → Space3 → ℝ, (∀ i, Measurable (g i)) ∧ (∀ i y, 0 ≤ g i y) ∧ (∀ y, ∑ i, g i y ≤ C) ∧
        ∀ i j, ∫ y, g i y * (mobFactor s y * sharm j (mob s y)) ∂ν = γ j * ∫ θ in ω i, sharm j (θ : Space3) ∂sphereMeasure

/-- The coefficients of `1 / |d e₃ + b θ - a y|` in the harmonics `sharm i θ` and `sharm j y`. -/
def twoCenter (b a d : ℝ) (i j : ℕ) : ℝ :=
  if hOrd i = hOrd j then
    (-1) ^ hNum i * (((Nat.sqrt i + Nat.sqrt j)! : ℕ) : ℝ) * b ^ Nat.sqrt i * a ^ Nat.sqrt j /
      (d ^ (Nat.sqrt i + Nat.sqrt j + 1) *
        √(((2 * Nat.sqrt i + 1) * (hNum i)! * (hNum i + 2 * (hOrd i).natAbs)! : ℕ) : ℝ) *
        √(((2 * Nat.sqrt j + 1) * (hNum j)! * (hNum j + 2 * (hOrd j).natAbs)! : ℕ) : ℝ))
  else 0

end MaxwellCapacity
