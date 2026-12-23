/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
Definitions for the relays and for the sums over the degrees: a conjugation of a complex Hilbert
space, the transpose of an operator, reciprocity, and the sums `gravCapSumR`, `gravCapSumInf` with
the curve `captureCurve`.
-/

namespace RelayCore

noncomputable section

open scoped InnerProductSpace BigOperators

/-! ### Conjugations, reciprocity and the norm of the self-operator -/

/-- A conjugation (antilinear isometric involution) on a complex Hilbert space `H`,
modeling componentwise complex conjugation on `L²(C)³`. -/
structure Conjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toFun : H →L⋆[ℂ] H
  involutive : ∀ x : H, toFun (toFun x) = x
  inner_conj : ∀ x y : H, ⟪toFun x, toFun y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ

/-- Operator transpose `Aᵀ := K A* K` relative to a conjugation `K` on a complex Hilbert space. -/
noncomputable def transposeOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  K.toFun.comp (A.adjoint.comp K.toFun)

/-- Reciprocity predicate `Aᵀ = A` (complex-symmetric without conjugation). -/
def IsReciprocal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) (A : H →L[ℂ] H) : Prop :=
  transposeOp K A = A

/-- Imaginary quadratic form `Im ⟨v, A v⟩ = ⟨v, (Im A) v⟩` (conjugate-linear in the first slot). -/
noncomputable def imQuad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (v : H) : ℝ :=
  (⟪v, A v⟫_ℂ).im

/-- Explicit vacuum self-operator norm bound `B(k, D) = k⁻² + (3/4) D² + (1/9) k D³`. -/
def selfOpBound (k D : ℝ) : ℝ :=
  k⁻¹ ^ 2 + (3 / 4 : ℝ) * D ^ 2 + (1 / 9 : ℝ) * k * D ^ 3

/-! ### Sums over the degrees -/

/-- Spherical harmonic degree `l_j` (0-indexed) when degrees `l ≥ 0` are listed with
multiplicity `2l + 1`: `l_j = ⌊√j⌋`. -/
def harmDeg (j : ℕ) : ℕ :=
  Nat.sqrt j

/-- Per-mode positive-part gravitational term `[L - h l - κ ln L]_+`. -/
noncomputable def gravTerm (L h κ : ℝ) (l : ℕ) : ℝ :=
  max 0 (L - h * (l : ℝ) - κ * Real.log L)

/-- Rank-`r` truncated gravitational capacity main sum `∑_{j < r} [L - h l_j - κ ln L]_+`. -/
noncomputable def gravCapSumR (r : ℕ) (L h κ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range r, gravTerm L h κ (harmDeg j)

/-- Unconstrained-array (`r = ∞`) gravitational capacity main sum
`∑_{j = 0}^∞ [L - h l_j - κ ln L]_+`. -/
noncomputable def gravCapSumInf (L h κ : ℝ) : ℝ :=
  ∑' j : ℕ, gravTerm L h κ (harmDeg j)

/-- Universal optimal `r`-sensor gravitational array capture curve `3t - 2 t^{3/2}`. -/
noncomputable def captureCurve (t : ℝ) : ℝ :=
  3 * t - 2 * t ^ ((3 : ℝ) / 2)

end

end RelayCore
