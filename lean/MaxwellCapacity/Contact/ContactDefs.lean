/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! Definitions for bodies near contact (Theorem 3). -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MaxwellCapacity

/-! ## Notions of the proof -/

/-- The horizontal plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The horizontal part of a point. -/
def horiz (x : Space3) : Plane := !₂[x 0, x 1]

/-- The half-open square with lower left corner `a` and side `l`. -/
def square (a : Plane) (l : ℝ) : Set Plane := {y | a 0 ≤ y 0 ∧ y 0 < a 0 + l ∧ a 1 ≤ y 1 ∧ y 1 < a 1 + l}

/-- The points above and below the footprint `S`. -/
def column (S : Set Plane) : Set Space3 := {x | horiz x ∈ S}

/-- The points over the footprint `S` with height between `u` and `v`. -/
def slab (S : Set Plane) (u v : ℝ) : Set Space3 := {x | horiz x ∈ S ∧ u ≤ x 2 ∧ x 2 ≤ v}

/-- Two bounded measurable sets at positive distance. -/
structure Apart (P Q : Set Space3) : Prop where
  measurable_left : MeasurableSet P
  measurable_right : MeasurableSet Q
  bounded_left : Bornology.IsBounded P
  bounded_right : Bornology.IsBounded Q
  dist_pos : ∃ ρ > 0, ∀ x ∈ P, ∀ y ∈ Q, ρ ≤ dist x y

/-- The rules that the density `lim N(t)/t²` of the operator from sources in `P` to receivers in `Q` obeys. -/
structure IsCounting (C₀ : ℝ≥0) (n : Set Space3 → Set Space3 → ℝ≥0∞) : Prop where
  empty_right : ∀ P, MeasurableSet P → Bornology.IsBounded P → n P ∅ = 0
  mono : ∀ P P' Q Q', MeasurableSet P → MeasurableSet Q → Apart P' Q' → P ⊆ P' → Q ⊆ Q' → n P Q ≤ n P' Q'
  union_left : ∀ P P' Q, Apart P Q → Apart P' Q → n (P ∪ P') Q ≤ n P Q + n P' Q
  union_right : ∀ P Q Q', Apart P Q → Apart P Q' → n P (Q ∪ Q') ≤ n P Q + n P Q'
  blocks : ∀ (ι : Type) [Fintype ι] (P Q : ι → Set Space3), (∀ i, MeasurableSet (P i)) → (∀ i, MeasurableSet (Q i)) →
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) → Apart (⋃ i, P i) (⋃ i, Q i) →
    ∑ i, n (P i) (Q i) ≤ n (⋃ i, P i) (⋃ i, Q i) + ∑ i, n (⋃ j, ⋃ (_ : j ≠ i), P j) (Q i)
  small : ∀ (P Q : Set Space3) (x₀ : Space3) (r : ℝ), 0 < r → Apart P Q → Q ⊆ Metric.closedBall x₀ r →
    (∀ y ∈ P, 16 * r ≤ dist y x₀) → n P Q ≤ C₀
  translate : ∀ (v : Space3) (P Q : Set Space3), Apart P Q → n ((fun x => x + v) '' P) ((fun x => x + v) '' Q) = n P Q

/-- The flat tile: sources of depth `D` under the square of side `l`, receivers from height `s` to height `D` above it. -/
def tile (n : Set Space3 → Set Space3 → ℝ≥0∞) (l D s : ℝ) : ℝ≥0∞ :=
  n (slab (square 0 l) (-D) 0) (slab (square 0 l) s D)

/-- The quadratic form `xᵀ M x`. -/
def quad (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) : ℝ := ∑ i, ∑ j, M i j * x i * x j

/-- What the proof of Theorem 3 uses of two bodies near contact. `F` and `Q` are the second derivatives of `f` and `q`. -/
structure NearContact (A B : Set Space3) (f q : Plane → ℝ) (F Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  measurable_left : MeasurableSet A
  measurable_right : MeasurableSet B
  bounded_left : Bornology.IsBounded A
  bounded_right : Bornology.IsBounded B
  below : ∀ x ∈ A, x 2 ≤ 0
  above : ∀ x ∈ B, 0 ≤ x 2
  contact : closure A ∩ closure B ⊆ {0}
  nonneg_left : ∀ x, 0 ≤ f x
  nonneg_right : ∀ x, 0 ≤ q x
  graphs : ∃ r > 0, (∀ x : Space3, ‖x‖ < r → (x ∈ A ↔ x 2 ≤ -f (horiz x))) ∧ ∀ x : Space3, ‖x‖ < r → (x ∈ B ↔ q (horiz x) ≤ x 2)
  expand_left : ∀ ε > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r → |f x - quad F x / 2| ≤ ε * ‖x‖ ^ 2
  expand_right : ∀ ε > 0, ∃ r > 0, ∀ x : Plane, ‖x‖ < r → |q x - quad Q x / 2| ≤ ε * ‖x‖ ^ 2
  lipschitz_left : ∃ r > 0, ∀ x y : Plane, ‖x‖ < r → ‖y‖ < r → |f x - f y| ≤ ‖x - y‖
  posDef : ∃ c > 0, ∀ x : Plane, c * ‖x‖ ^ 2 ≤ quad (F + Q) x

/-- The square number `k` of the grid with `2N × 2N` squares of side `l` around the origin. -/
def gridSquare (N : ℕ) (l : ℝ) (k : Fin (2 * N) × Fin (2 * N)) : Set Plane :=
  square !₂[((k.1 : ℕ) - (N : ℝ)) * l, ((k.2 : ℕ) - (N : ℝ)) * l] l

/-- The rules for the counting functions `t ↦ N(t)` of a family of operators. -/
structure IsCountFamily (C₀ : ℝ≥0) (c : Set Space3 → Set Space3 → ℝ → ℝ≥0∞) : Prop where
  monotone : ∀ P Q, Monotone (c P Q)
  empty_right : ∀ P t, MeasurableSet P → Bornology.IsBounded P → c P ∅ t = 0
  mono : ∀ P P' Q Q' t, MeasurableSet P → MeasurableSet Q → Apart P' Q' → P ⊆ P' → Q ⊆ Q' → c P Q t ≤ c P' Q' t
  union_left : ∀ P P' Q, Apart P Q → Apart P' Q → ∃ s, ∀ t, c (P ∪ P') Q t ≤ c P Q (t + s) + c P' Q (t + s)
  union_right : ∀ P Q Q', Apart P Q → Apart P Q' → ∃ s, ∀ t, c P (Q ∪ Q') t ≤ c P Q (t + s) + c P Q' (t + s)
  blocks : ∀ (ι : Type) [Fintype ι] (P Q : ι → Set Space3), (∀ i, MeasurableSet (P i)) → (∀ i, MeasurableSet (Q i)) →
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) → Apart (⋃ i, P i) (⋃ i, Q i) →
    ∃ s, ∀ t, ∑ i, c (P i) (Q i) t ≤ c (⋃ i, P i) (⋃ i, Q i) (t + s) + ∑ i, c (⋃ j, ⋃ (_ : j ≠ i), P j) (Q i) (t + s)
  small : ∀ (P Q : Set Space3) (x₀ : Space3) (r : ℝ), 0 < r → Apart P Q → Q ⊆ Metric.closedBall x₀ r →
    (∀ y ∈ P, 16 * r ≤ dist y x₀) → ∀ᶠ t : ℝ in atTop, c P Q t ≤ C₀ * ENNReal.ofReal (t ^ 2)
  translate : ∀ (v : Space3) (P Q : Set Space3) (t : ℝ), Apart P Q →
    c ((fun x => x + v) '' P) ((fun x => x + v) '' Q) t = c P Q t

/-- The operators with the kernel `κ (x - y)` between the square-integrable fields on two sets. -/
structure IsKernelFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (κ : Space3 → E →L[ℂ] E)
    (K : ∀ P Q : Set Space3, Lp E 2 (volume.restrict P) →L[ℂ] Lp E 2 (volume.restrict Q)) : Prop where
  measurable : StronglyMeasurable κ
  bounded : ∀ ρ R : ℝ, 0 < ρ → ∃ C, ∀ z, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ‖κ z‖ ≤ C
  apply : ∀ P Q, Apart P Q → ∀ f, K P Q f =ᵐ[volume.restrict Q] fun x => ∫ y, κ (x - y) (f y) ∂(volume.restrict P)

end MaxwellCapacity
