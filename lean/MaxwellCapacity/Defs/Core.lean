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
# Core Definitions for 3D Maxwell Capacity, Passive Relays, and Gravitational Channels

Pure-Mathlib definitions underlying the formalization of *Inversive Distance Governs 3D Maxwell
Capacity, and Passive Relays Amplify It Arbitrarily*:
- Bispherical inversive distance `inversiveDist` and Kelvin inversion geometry (`kelvinPoly`,
  `kelvinCenter1`, `kelvinCenter2`, `kelvinRin`, `kelvinRout`).
- Outgoing Sommerfeld factorization coefficients (`betaLM`, `cLMQ`, `TEntry`, `UEntry`,
  `uBoundTerm`, `H0Entry`).
- Singular-value counting function `svCount`, the two-sided ideal predicate `IsNegligibleSV`,
  and exact Shannon water-filling capacity `waterFillCap`.
- Anisotropic near-contact curvature quadratic form `quadForm2`, rotation matrix `rotMat2`,
  and Maxwell `3 × 3` evanescent projector `maxwellEvanescentProj`.
- Complex Hilbert-space conjugation `Conjugation`, operator transpose `transposeOp`,
  reciprocity `IsReciprocal`, imaginary quadratic form `imQuad`, self-operator Schur bound
  `selfOpBound`, single-relay capacity coefficients `relayC0`/`relayC1`, and finite simple-path
  cycle-resummation structures.
- Static Newtonian gravitational harmonic degree sequence `harmDeg`, truncated capacity sums
  `gravCapSumR`/`gravCapSumInf`, universal array-capture curve `captureCurve`, and binary
  Shannon entropy `binaryEntropy`.
-/

namespace MaxwellCapacity

noncomputable section

open scoped InnerProductSpace BigOperators

/-! ### 1. Bispherical Inversive Distance and Kelvin Inversion -/

/-- The argument `(d² - a² - b²) / (2ab)` of `arccosh` for disjoint spheres of radii `a, b`
at center separation `d`. -/
def inversiveArg (a b d : ℝ) : ℝ :=
  (d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)

/-- The bispherical inversive distance `h = arccosh((d² - a² - b²) / (2ab))`. -/
noncomputable def inversiveDist (a b d : ℝ) : ℝ :=
  Real.arcosh (inversiveArg a b d)

/-- The quadratic polynomial `d z² - (d² + a² - b²) z + d a²` whose unique root in `(d - b, d)`
is the Kelvin inversion limiting point `z₀`. -/
def kelvinPoly (a b d z : ℝ) : ℝ :=
  d * z ^ 2 - (d ^ 2 + a ^ 2 - b ^ 2) * z + d * a ^ 2

/-- Axial center offset `-z₀ / (z₀² - a²)` of the inverted first sphere `∂B_a`. -/
def kelvinCenter1 (a z₀ : ℝ) : ℝ :=
  -z₀ / (z₀ ^ 2 - a ^ 2)

/-- Axial center offset `(d - z₀) / ((d - z₀)² - b²)` of the inverted second sphere `∂B_b`. -/
def kelvinCenter2 (b d z₀ : ℝ) : ℝ :=
  (d - z₀) / ((d - z₀) ^ 2 - b ^ 2)

/-- Inverted inner sphere radius `R_in = a / (z₀² - a²)`. -/
def kelvinRin (a z₀ : ℝ) : ℝ :=
  a / (z₀ ^ 2 - a ^ 2)

/-- Inverted outer sphere radius `R_out = b / (b² - (d - z₀)²)`. -/
def kelvinRout (b d z₀ : ℝ) : ℝ :=
  b / (b ^ 2 - (d - z₀) ^ 2)

/-! ### 2. Outgoing Sommerfeld Matrix Entries and Uniform Bounds -/

/-- Normalized spherical-harmonic radial prefactor
`β_{lm}(a) = a^l / √((2l+1)(l-m)!(l+m)!)` (for `m = |signed order|`). -/
noncomputable def betaLM (a : ℝ) (l m : ℕ) : ℝ :=
  a ^ l / Real.sqrt (((2 * l + 1) * (l - m).factorial * (l + m).factorial : ℕ) : ℝ)

/-- Associated Legendre polynomial continuation coefficient `c_{lmq}`. -/
noncomputable def cLMQ (l m q : ℕ) : ℝ :=
  (((2 * l - 2 * q).factorial * l.factorial * (l - m).factorial : ℕ) : ℝ) /
    (((2 * l).factorial * q.factorial * (l - q).factorial * (l - m - 2 * q).factorial : ℕ) : ℝ)

/-- Lower-triangular shift entry `(T_a)_{l, l - 2q}` in azimuthal block `m`. -/
noncomputable def TEntry (k a : ℝ) (l m q : ℕ) : ℝ :=
  cLMQ l m q * k ^ (2 * q) * (betaLM a l m / betaLM a (l - 2 * q) m)

/-- Lower-triangular shift entry `(U_a)_{l, l - 2j}^{(m)}` in azimuthal block `m`. -/
noncomputable def UEntry (k a : ℝ) (l m j : ℕ) : ℝ :=
  (Nat.choose m j : ℝ) * k ^ (2 * j) * (betaLM a l m / betaLM a (l - 2 * j) m)

/-- Uniform shift-norm bounding term `b_j(x) = (x (1 + j) / 3)^j / (j! √((2j)!))`
for `U_a` and `U_a⁻¹`. -/
noncomputable def uBoundTerm (x : ℝ) (j : ℕ) : ℝ :=
  (x * ((1 + j : ℕ) : ℝ) / 3) ^ j / ((j.factorial : ℝ) * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))

/-- Static (`k = 0`) moment matrix entry `(H_0)_{l, n}^{(m)} = β_{lm}(a) β_{nm}(b) (l+n)! / d^{l+n+1}`. -/
noncomputable def H0Entry (a b d : ℝ) (l n m : ℕ) : ℝ :=
  betaLM a l m * betaLM b n m * (((l + n).factorial : ℕ) : ℝ) / d ^ (l + n + 1)

/-! ### 3. Singular-Value Counting, Negligible Ideal, and Water-Filling Capacity -/

/-- Singular-value counting function `N_s(t) = #{n : s_n > e^{-t}}` for a 0-indexed sequence `s`. -/
noncomputable def svCount (s : ℕ → ℝ) (t : ℝ) : ℕ :=
  Set.ncard {n : ℕ | Real.exp (-t) < s n}

/-- A nonincreasing nonnegative singular-value sequence `s` tending to `0` is negligible if
`N_s(Λ t) = o(t²)` for every `Λ > 0` (equivalently, rank-`o(L²)` approximation to error `≤ e^{-Λ L}`). -/
def IsNegligibleSV (s : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ s n) ∧ Antitone s ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
    ∀ Λ : ℝ, 0 < Λ →
      Filter.Tendsto (fun t : ℝ => (svCount s (Λ * t) : ℝ) / t ^ 2) Filter.atTop (nhds 0)

/-- Admissible power allocation `p : ℕ → ℝ` under total squared-norm budget `P`. -/
def IsPowerAlloc (P : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ Summable p ∧ ∑' n, p n ≤ P

/-- Exact complex-Gaussian water-filling Shannon capacity
`C(P) = sup_{∑ P_n ≤ P} ∑_n ln(1 + P_n s_n²)` in nats per complex channel use. -/
noncomputable def waterFillCap (s : ℕ → ℝ) (P : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p : ℕ → ℝ, IsPowerAlloc P p ∧ v = ∑' n, Real.log (1 + p n * (s n) ^ 2)}

/-! ### 4. Anisotropic Near-Contact Curvature and Evanescent Maxwell Projector -/

/-- Real quadratic form `uᵀ H u` on `ℝ²`. -/
def quadForm2 (H : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) : ℝ :=
  H 0 0 * u.1 ^ 2 + (H 0 1 + H 1 0) * u.1 * u.2 + H 1 1 * u.2 ^ 2

/-- Planar rotation matrix `R_θ` by angle `θ`. -/
noncomputable def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Evanescent complex wavevector `w = (ξ₁, ξ₂, i √(ξ₁² + ξ₂² - k²))` for `|ξ| > k`. -/
noncomputable def evanescentVec (ξ₁ ξ₂ k : ℝ) : Fin 3 → ℂ :=
  ![(ξ₁ : ℂ), (ξ₂ : ℂ), Complex.I * ((Real.sqrt (ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2) : ℝ) : ℂ)]

/-- The `3 × 3` evanescent Maxwell dyadic projector `P_w = I - k⁻² w wᵀ`. -/
noncomputable def maxwellEvanescentProj (ξ₁ ξ₂ k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ((k : ℂ) ^ 2)⁻¹ • Matrix.of fun i j => evanescentVec ξ₁ ξ₂ k i * evanescentVec ξ₁ ξ₂ k j

/-! ### 5. Complex Hilbert-Space Reciprocity, Passivity, and Relay Dressing -/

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

/-- Vacuum high-SNR Maxwell capacity coefficient `c₀ = 1 / (6 h_AB²)`. -/
def relayC0 (hAB : ℝ) : ℝ :=
  1 / (6 * hAB ^ 2)

/-- Single-relay scattered-path capacity coefficient `c₁ = 1 / (6 (h_AC + h_CB)²)`. -/
def relayC1 (hAC hCB : ℝ) : ℝ :=
  1 / (6 * (hAC + hCB) ^ 2)

/-- Collinear unit-ball relay amplification ratio `c₁(g) / c₀(g)` at adjacent surface gap `g`. -/
noncomputable def collinearGainRatio (g : ℝ) : ℝ :=
  relayC1 (inversiveDist 1 1 (2 + g)) (inversiveDist 1 1 (2 + g)) /
    relayC0 (inversiveDist 1 1 (4 + 2 * g))

/-- A nonempty simple relay path through a finite relay subset `R`, represented as a
duplicate-free list of relays in `R`. -/
noncomputable def simplePaths {ι : Type*} [DecidableEq ι] (R : Finset ι) : Finset (List ι) :=
  R.powerset.biUnion fun S =>
    if S.Nonempty then (S.toList.permutations.toFinset) else ∅

/-- Recursive dressed chain product starting from the last relay `c` visited before `B`,
with remaining active subset `S` and dressed vertex responses `T_dress`. -/
def dressedChain {ι R_op : Type*} [DecidableEq ι] [Ring R_op]
    (G_cA : ι → R_op) (G_rel : ι → ι → R_op) (T_dress : Finset ι → ι → R_op)
    (S : Finset ι) : List ι → R_op
  | [] => 0
  | [c] => T_dress (S.erase c) c * G_cA c
  | c :: d :: rest =>
      T_dress (S.erase c) c * G_rel c d * dressedChain G_cA G_rel T_dress (S.erase c) (d :: rest)

/-- Total dressed simple-path product `G_{B, c} · T_c(R \ {c}) · ... · G_{c₁, A}` for a
nonempty simple path `π` ordered from the last relay visited (adjacent to `B`) back to the
first relay visited (adjacent to `A`). -/
def dressedPathProd {ι R_op : Type*} [DecidableEq ι] [Ring R_op]
    (G_Bc G_cA : ι → R_op) (G_rel : ι → ι → R_op) (T_dress : Finset ι → ι → R_op)
    (R : Finset ι) : List ι → R_op
  | [] => 0
  | c :: rest => G_Bc c * dressedChain G_cA G_rel T_dress R (c :: rest)

/-- Total inversive-distance path length `H(π)` along a simple relay path `π` ordered from
the last relay visited (adjacent to receiver `B`) back to the first relay visited (adjacent to
source `A`), matching the orientation of `dressedPathProd`. -/
def pathInversiveLength {ι : Type*} (h_AB : ℝ) (h_fromA h_toB : ι → ℝ) (h_rel : ι → ι → ℝ) :
    List ι → ℝ
  | [] => h_AB
  | [c] => h_toB c + h_fromA c
  | c :: d :: rest => h_toB c + chainLen c (d :: rest)
where
  chainLen (prev : ι) : List ι → ℝ
    | [] => h_fromA prev
    | d :: rest => h_rel prev d + chainLen d rest

/-! ### 6. Gravitational Harmonic Degrees, Capacity Sums, and Binary Entropy -/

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

/-- Binary Shannon entropy in bits `H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

end

end MaxwellCapacity
