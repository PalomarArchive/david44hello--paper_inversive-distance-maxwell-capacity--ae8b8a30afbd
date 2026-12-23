/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Capacity.CapSlope
public import MaxwellCapacity.Relays.RelayDim

/-! Growth of the products of singular numbers, conjugations, and networks of relays (Theorems 4 and 5). -/

@[expose] public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace MaxwellCapacity

/-- All singular numbers are positive and `ln (s_1 ⋯ s_n) ≥ -(√2/3) (H + ε) n^{3/2}` for large `n`: the size of a two-fold family
with distance `H`. -/
def HasLogVolume {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : E →L[ℂ] F) (H : ℝ) : Prop :=
  (∀ n, 0 < snum K n) ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    -(√2 / 3) * (H + ε) * (n : ℝ) * √(n : ℝ) ≤ ∑ j ∈ Finset.range n, Real.log (snum K j)

/-- `κ` is a conjugation: antilinear, isometric, of order two. -/
structure IsConjugation {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] (κ : C →L⋆[ℂ] C) : Prop where
  involutive : ∀ x, κ (κ x) = x
  inner_conj : ∀ x y, ⟪κ x, κ y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ

/-- A Hilbert space split into `M` orthogonal blocks. -/
structure IsBlocks {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C] {M : ℕ}
    (P : Fin M → C →L[ℂ] C) : Prop where
  idem : ∀ i, P i ∘L P i = P i
  selfAdjoint : ∀ i, ContinuousLinearMap.adjoint (P i) = P i
  orthogonal : ∀ i j, i ≠ j → P i ∘L P j = 0
  sum_eq : ∑ i, P i = ContinuousLinearMap.id ℂ C

/-- The operator of a chain of relays `c₁, c₂, …` with bounded responses `D` at the relays and the coupling `S` between them. -/
inductive IsChainOp {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] {M : ℕ} (P : Fin M → C →L[ℂ] C) (S : C →L[ℂ] C) :
    List (Fin M) → (C →L[ℂ] C) → Prop
  | single (c : Fin M) (D : C →L[ℂ] C) : IsChainOp P S [c] (P c ∘L D ∘L P c)
  | snoc (l : List (Fin M)) (c c' : Fin M) (D T : C →L[ℂ] C) :
      IsChainOp P S (l ++ [c]) T → IsChainOp P S (l ++ [c, c']) ((P c' ∘L D ∘L P c') ∘L S ∘L (P c ∘L T))

/-- The length of a chain from the source through the relays in `l` to the receiver, with distances `hA`, `h`, `hB`. -/
def relayLength {M : ℕ} (hA : Fin M → ℝ) (h : Fin M → Fin M → ℝ) (hB : Fin M → ℝ) : List (Fin M) → ℝ
  | [] => 0
  | c :: l => hA c + go c l
where
  go : Fin M → List (Fin M) → ℝ
  | c, [] => hB c
  | c, c' :: l => h c c' + go c' l

end MaxwellCapacity
