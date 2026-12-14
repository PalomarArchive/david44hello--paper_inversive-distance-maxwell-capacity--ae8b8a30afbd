/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core
public import MaxwellCapacity.Defs.Inputs
import MaxwellCapacity.Proofs.KelvinSommerfeld
import MaxwellCapacity.Proofs.CapacityCurvature
import MaxwellCapacity.Proofs.RelaysCore
import MaxwellCapacity.Proofs.RelaysNetwork
import MaxwellCapacity.Proofs.GravityBinary
import MaxwellCapacity.Proofs.PaperHeadlines

public section

/-!
# Paper Statements

Public theorem interface for *Inversive Distance Governs 3D Maxwell Capacity, and Passive
Relays Amplify It Arbitrarily*, separating:
- Part I: Unconditional pure-Mathlib core engines (`25` declarations) covering Kelvin inversion
  geometry, asymptotic near-field `4a/g` tightening, Sommerfeld coefficient/path/series bounds, negligible
  ideal stability, outgoing `m = 0` contour integration by parts, slope-vs-count equivalence,
  universal water-filling capacity conversion, the 2D Derjaguin integral and anisotropic rotation
  ordering, the `3 × 3` Maxwell evanescent projector identities, the self-operator radial Schur
  integrals, the passive reciprocal `T`-operator ball on any complex Hilbert space, unconditional
  Lax–Milgram multi-relay well-posedness, log-volume-to-capacity rate conversion, collinear
  3-ball amplification and `√3 - 1` crossover, 2-block Schur dressing + dressed Poynting
  positivity + finite simple-path cycle resummation, `4π`-per-root arc polynomial
  anti-concentration, finite-rank reciprocal contractions from principal angles, finite Karamata
  weak-submajorization transfer, gravitational radial moment / two-term asymptotics / `3t - 2t^{3/2}`
  capture curve / variance-equalization Jensen lemma, and the binary entropy maximum + centered
  SNR identity (with the two-symbol information ceiling deduced given the entropy and Gaussian
  information inequalities).
- Part II: Abstract model consistency (non-vacuity) witnesses (`6` declarations) certifying
  inhabitation of the input bundles in `Defs.Inputs` (not full PDE or entropy realizations).
- Part III: Conditional deductions of Theorems 1–6 (`6` declarations) chaining the unconditional
  engines to strictly pre-limit / intermediate input bundles.
-/

namespace MaxwellCapacity

open Filter Asymptotics MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Part I: Unconditional Pure-Mathlib Core Engines -/

/-- Exact Kelvin inversion of two disjoint spheres into concentric spheres with radius ratio `e^{-h}`. -/
theorem thm_2_1_kelvin_inversion_exact {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) :
    (∃! z₀ : ℝ, d - b < z₀ ∧ z₀ < d ∧ kelvinPoly a b d z₀ = 0) ∧
    (∀ z₀ : ℝ, d - b < z₀ → z₀ < d → kelvinPoly a b d z₀ = 0 →
      kelvinCenter1 a z₀ = kelvinCenter2 b d z₀ ∧
      0 < kelvinRin a z₀ ∧
      0 < kelvinRout b d z₀ ∧
      0 < inversiveDist a b d ∧
      kelvinRin a z₀ / kelvinRout b d z₀ = Real.exp (-inversiveDist a b d)) :=
  thm_2_1_kelvin_inversion_exact_proved ha hb hd

/-- Near-field small-gap asymptotics `h ~ 2√(g/a)` for equal spheres, tightening over
concentric bounding spheres asymptotic to 4a/g for equal radii a as g tends to zero
from above, exact `h(1, 1, 5/2) = ln 4`, and general-radii limit
`g / h² → ab / (2(a+b))`. -/
theorem thm_2_2_near_field_tightening_4a_over_g :
    (∀ a g : ℝ, 0 < a → 0 < g →
      inversiveArg a a (2 * a + g) = 1 + 2 * g / a + g ^ 2 / (2 * a ^ 2)) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun g : ℝ => inversiveDist a a (2 * a + g) / Real.sqrt (g / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun g : ℝ =>
        (g / a) * ((inversiveDist a a (2 * a + g)) ^ 2 / (Real.log (1 + g / a)) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 4)) ∧
    (inversiveDist 1 1 (5 / 2) = Real.log 4) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      Tendsto (fun g : ℝ => g / (inversiveDist a b (a + b + g)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b / (2 * (a + b))))) :=
  thm_2_2_near_field_tightening_4a_over_g_proved

/-- Coefficient, falling-factorial, composition-path, and scalar exponential series bounds
underlying the uniform `T_a` and `T_a⁻¹` norm arguments (no infinite operator norms in type). -/
theorem thm_2_3_Ta_entry_and_norm_bounds :
    (∀ l q : ℕ, 1 ≤ q → 2 * q ≤ l →
      (Nat.descFactorial l q : ℝ) / (Nat.descFactorial (2 * l) (2 * q) : ℝ) ≤
        ((2 * (l : ℝ)) ^ q)⁻¹) ∧
    (∀ (k a : ℝ) (l m q : ℕ), 0 < a → m ≤ l → 2 * q ≤ l - m →
      |TEntry k a l m q| ≤ ((k * a) ^ 2 / 4) ^ q / (q.factorial : ℝ)) ∧
    (∀ (qs ls : List ℕ), (∀ q ∈ qs, 1 ≤ q) → ∀ hlen : ls.length = qs.length,
      (∀ i : Fin qs.length, 2 * (qs.drop i.1).sum ≤ ls.get (Fin.cast hlen.symm i)) →
      4 ^ qs.sum * qs.sum.factorial ≤
        ∏ i : Fin qs.length, (2 * ls.get (Fin.cast hlen.symm i)) ^ qs.get i) ∧
    (∀ x : ℝ, HasSum (fun q : ℕ => (x / 4) ^ q / (q.factorial : ℝ)) (Real.exp (x / 4))) ∧
    (∀ x : ℝ, HasSum
      (fun Q : ℕ => if Q = 0 then (1 : ℝ) else (2 : ℝ) ^ (Q - 1) * (x / 4) ^ Q / (Q.factorial : ℝ))
      ((1 + Real.exp (x / 2)) / 2)) :=
  thm_2_3_Ta_entry_and_norm_bounds_proved

/-- Exact triangular inverse binomial identity, scalar coefficient/ratio/summability bounds
underlying `U_a` and `U_a⁻¹`, `H_0` geometric envelope, and omitted-term strip ratio bound
(no infinite operator norms in type). -/
theorem thm_2_4_Ua_inverse_and_strip_bounds :
    (∀ m r : ℕ,
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (Nat.choose m (r - j) : ℤ) * (Nat.choose (m + j - 1) j : ℤ) =
        if r = 0 then 1 else 0) ∧
    (∀ (a : ℝ) (l m j : ℕ), 0 < a → 1 ≤ m → m + 2 * j ≤ l →
      betaLM a l m / betaLM a (l - 2 * j) m ≤
        a ^ (2 * j) / (((2 * m + 1 : ℕ) : ℝ) ^ j * Real.sqrt (((2 * j).factorial : ℕ) : ℝ))) ∧
    (∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
      max (Nat.choose m j : ℝ) (Nat.choose (m + j - 1) j : ℝ) ≤
        ((m + j : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) ∧
    (∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
      ((m + j : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ ((1 + j : ℕ) : ℝ) / 3) ∧
    (∀ x : ℝ, 0 ≤ x →
      (∀ j : ℕ, uBoundTerm x (j + 1) ≤ (Real.exp 1 * x / (3 * ((j + 1 : ℕ) : ℝ))) * uBoundTerm x j) ∧
      Summable (uBoundTerm x)) ∧
    (∀ (a b d : ℝ) (l n m : ℕ), 0 < a → 0 < b → 0 < d → m ≤ l → m ≤ n →
      H0Entry a b d l n m ≤ (1 / d) * ((a + b) / d) ^ (l + n)) ∧
    (∀ (k d : ℝ) (s m j : ℕ), 0 ≤ k → 0 < d → 1 ≤ s → 2 * m ≤ s → 2 * j ≤ s →
      (Nat.choose m j : ℝ) * (k * d) ^ (2 * j) / (Nat.descFactorial s (2 * j) : ℝ) ≤
        (Real.exp 2 * (k * d) ^ 2 / (2 * (s : ℝ))) ^ j / (j.factorial : ℝ)) :=
  thm_2_4_Ua_inverse_and_strip_bounds_proved

/-- Stability of quadratic singular-value count asymptotics under bounded-invertible scaling and
negligible perturbations obeying Weyl/Fan approximation-number inequalities. -/
theorem thm_2_5_negligible_ideal_stability
    {s_A s_B s_E : ℕ → ℝ} {c₁ c₂ L U : ℝ}
    (hsA_pos : ∀ n, 0 < s_A n) (hsA_anti : Antitone s_A) (hsA_tend : Tendsto s_A atTop (nhds 0))
    (hsB_pos : ∀ n, 0 < s_B n) (hsB_anti : Antitone s_B) (hsB_tend : Tendsto s_B atTop (nhds 0))
    (hE_neg : IsNegligibleSV s_E)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L)
    (h_up : ∀ r₁ r₂ : ℕ, s_B (r₁ + r₂) ≤ c₂ * s_A r₁ + s_E r₂)
    (h_lo : ∀ r₁ r₂ : ℕ, c₁ * s_A (r₁ + r₂) ≤ s_B r₁ + s_E r₂)
    (hA_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s_A t : ℝ) / t ^ 2 ∧ (svCount s_A t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s_B t : ℝ) / t ^ 2 ∧ (svCount s_B t : ℝ) / t ^ 2 ≤ U + ε :=
  thm_2_5_negligible_ideal_stability_proved hsA_pos hsA_anti hsA_tend hsB_pos hsB_anti hsB_tend
    hE_neg hc₁ hc₂ hL h_up h_lo hA_env

/-- Exact closed-form evaluation of the outgoing `m = 0` Sommerfeld contour integral by
repeated integration by parts. -/
theorem thm_7_1_sommerfeld_contour_ibp {d k : ℝ} (hd : 0 < d) (m : ℕ) :
    (∫ t in (0 : ℝ)..1,
        Complex.exp (-(d : ℂ) * (-Complex.I * (k : ℂ) * (1 - (t : ℂ)))) *
          (-Complex.I * (k : ℂ) * (1 - (t : ℂ))) ^ m * (Complex.I * (k : ℂ))) +
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(d : ℂ) * (t : ℂ)) * (t : ℂ) ^ m) =
      Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) *
        ∑ r ∈ Finset.range (m + 1),
          ((Nat.descFactorial m r : ℕ) : ℂ) * (-Complex.I * (k : ℂ)) ^ (m - r) /
            (d : ℂ) ^ (r + 1) :=
  thm_7_1_sommerfeld_contour_ibp_proved hd m

/-- Equivalence between root-index singular-value slope `(-ln s_n)/√n → c` and quadratic
counting asymptotics `N_s(t)/t² → 1/c²`. -/
theorem thm_3_1_slope_iff_count {s : ℕ → ℝ} {c : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => (-Real.log (s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (nhds c) ↔
      Tendsto (fun t : ℝ => (svCount s t : ℝ) / t ^ 2) atTop (nhds (1 / c ^ 2)) :=
  thm_3_1_slope_iff_count_proved hs_pos hs_anti hs_tend hc

/-- Universal high-SNR water-filling capacity conversion: count envelopes `[L, U]` for
`N_s(t)/t²` convert unconditionally to `[L/12, U/12]` for `C(P)/(ln P)³`. -/
theorem thm_3_2_waterfilling_capacity_asymptotics {s : ℕ → ℝ} {L U : ℝ}
    (hs_pos : ∀ n, 0 < s n) (hs_anti : Antitone s) (hs_tend : Tendsto s atTop (nhds 0))
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (h_env : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L - ε ≤ (svCount s t : ℝ) / t ^ 2 ∧ (svCount s t : ℝ) / t ^ 2 ≤ U + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      L / 12 - ε ≤ waterFillCap s P / (Real.log P) ^ 3 ∧
      waterFillCap s P / (Real.log P) ^ 3 ≤ U / 12 + ε :=
  thm_3_2_waterfilling_capacity_asymptotics_proved hs_pos hs_anti hs_tend hL hLU h_env

/-- Exact evaluation of the 2D Derjaguin curvature integral for any symmetric positive-definite
`2 × 2` Hessian `H`. -/
theorem thm_4_1_derjaguin_integral_exact {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH_sym : H.IsSymm) (hH00 : 0 < H 0 0) (hHdet : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2) :
    Integrable (fun u : ℝ × ℝ => (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) volume ∧
    (1 / (4 * Real.pi)) * (∫ u : ℝ × ℝ, (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) =
      1 / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)) :=
  thm_4_1_derjaguin_integral_exact_proved hH_sym hH00 hHdet

/-- Exact determinant formula under relative contact rotation, proving aligned principal
curvatures maximize `det(H(θ))^{-1/2}` whenever `lam₂, μ₂ ≥ 0` and `lam₂ + μ₂ > 0` (strictly
for every `sin θ ≠ 0` when both tensors are anisotropic), plus the spherical specialization
`p ab / (2(a+b))`. -/
theorem thm_4_2_anisotropic_orientation_ordering :
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ,
      (Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det =
        (lam₁ + μ₁) * (lam₂ + μ₂) + (lam₁ - lam₂) * (μ₁ - μ₂) * (Real.sin θ) ^ 2) ∧
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ, 0 ≤ lam₂ → lam₂ ≤ lam₁ → 0 ≤ μ₂ → μ₂ ≤ μ₁ → 0 < lam₂ + μ₂ →
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det) ^ (-(1 / 2 : ℝ)) ≤
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 0 * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 0).transpose).det) ^ (-(1 / 2 : ℝ))) ∧
    (∀ lam₁ lam₂ μ₁ μ₂ θ : ℝ, 0 ≤ lam₂ → lam₂ < lam₁ → 0 ≤ μ₂ → μ₂ < μ₁ → 0 < lam₂ + μ₂ →
      Real.sin θ ≠ 0 →
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 θ * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 θ).transpose).det)
          ^ (-(1 / 2 : ℝ)) <
      ((Matrix.diagonal ![lam₁, lam₂] +
        rotMat2 0 * Matrix.diagonal ![μ₁, μ₂] * (rotMat2 0).transpose).det) ^ (-(1 / 2 : ℝ))) ∧
    (∀ (a b : ℝ) (p : ℕ), 0 < a → 0 < b →
      (p : ℝ) / (2 * Real.sqrt (((a⁻¹ + b⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) =
        (p : ℝ) * a * b / (2 * (a + b))) :=
  thm_4_2_anisotropic_orientation_ordering_proved

/-- Algebraic and eigenvector identities for the `3 × 3` evanescent Maxwell projector
`P_w = I - k⁻² w wᵀ`: `wᵀ w = k²`, idempotence `P² = P`, `trace P = 2`, `P w = 0`,
`P u_perp = u_perp`, `(P* P) u_perp = u_perp`, and `(P* P) v_ev = σ_ev² v_ev` with
`σ_ev = (2|ξ|² - k²)/k² ≥ 1`. -/
theorem thm_4_3_maxwell_evanescent_projector {ξ₁ ξ₂ k : ℝ}
    (hk : 0 < k) (hξ : k ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2) :
    let P := maxwellEvanescentProj ξ₁ ξ₂ k
    let w := evanescentVec ξ₁ ξ₂ k
    let γ := Real.sqrt (ξ₁ ^ 2 + ξ₂ ^ 2 - k ^ 2)
    let u_perp : Fin 3 → ℂ := ![-(ξ₂ : ℂ), (ξ₁ : ℂ), 0]
    let v_ev : Fin 3 → ℂ :=
      ![Complex.I * (γ : ℂ) * (ξ₁ : ℂ), Complex.I * (γ : ℂ) * (ξ₂ : ℂ), ((ξ₁ ^ 2 + ξ₂ ^ 2 : ℝ) : ℂ)]
    let σ_ev : ℝ := (2 * (ξ₁ ^ 2 + ξ₂ ^ 2) - k ^ 2) / k ^ 2
    (∑ i : Fin 3, w i * w i = (k : ℂ) ^ 2) ∧
    (P * P = P) ∧
    (Matrix.trace P = 2) ∧
    (P.mulVec w = 0) ∧
    (P.mulVec u_perp = u_perp) ∧
    ((P.conjTranspose * P).mulVec u_perp = u_perp) ∧
    (1 ≤ σ_ev) ∧
    ((P.conjTranspose * P).mulVec v_ev = ((σ_ev ^ 2 : ℝ) : ℂ) • v_ev) :=
  thm_4_3_maxwell_evanescent_projector_proved hk hξ

/-- Derivative bounds on the radial remainder `f(r) = G(r) - G_0(r)` and exact radial Schur
integrals assembling `B(k, D) = k⁻² + (3/4) D² + (1/9) k D³` (`B(1, 2) = 44/9`). -/
theorem thm_5_1_self_operator_bound_integrals {k D : ℝ} (hk : 0 < k) (hD : 0 < D) :
    let f : ℝ → ℂ := fun r =>
      (Complex.I * (k : ℂ) / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    let f₁ : ℝ → ℂ := fun r =>
      (-(k : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    let f₂ : ℝ → ℂ := fun r =>
      (-Complex.I * (k : ℂ) ^ 3 / (4 * (Real.pi : ℂ))) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (t : ℂ))
    (∀ r : ℝ, HasDerivAt f (f₁ r) r ∧ ‖f₁ r‖ ≤ k ^ 2 / (8 * Real.pi)) ∧
    (∀ r : ℝ, HasDerivAt f₁ (f₂ r) r ∧ ‖f₂ r‖ ≤ k ^ 3 / (12 * Real.pi)) ∧
    (k⁻¹ ^ 2 + (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (1 / (4 * Real.pi * r))) +
      k⁻¹ ^ 2 * (∫ r in (0 : ℝ)..D, 4 * Real.pi * r ^ 2 * (k ^ 3 / (12 * Real.pi) + k ^ 2 / (8 * Real.pi * r))) =
      selfOpBound k D) ∧
    (selfOpBound 1 2 = 44 / 9) :=
  thm_5_1_self_operator_bound_integrals_proved hk hD

/-- Explicit strictly passive reciprocal `T`-operator ball on any complex Hilbert space:
constructs reciprocal `χ = (I + T S)⁻¹ T`, proves Lippmann–Schwinger equivalence, and certifies
explicit strict dissipation `Im χ ≥ (0.275 α / 1.15²) I` (`> 0.00425 I` at `B = 44/9`). -/
theorem thm_5_2_passive_reciprocal_ball
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) {S : H →L[ℂ] H} {B : ℝ}
    (hS_recip : IsReciprocal K S) (hS_poynting : ∀ v : H, 0 ≤ imQuad S v)
    (hB : 0 < B) (hS_norm : ‖S‖ ≤ B) :
    let α : ℝ := 1 / (10 * B)
    (∀ E : H →L[ℂ] H, IsReciprocal K E → ‖E‖ ≤ α / 2 →
      let T : H →L[ℂ] H := ((Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H) + E
      IsReciprocal K T ∧
      ‖T‖ ≤ (3 / 2 : ℝ) * α ∧
      IsUnit T ∧
      IsUnit (1 + T * S) ∧
      ∃ χ : H →L[ℂ] H,
        IsReciprocal K χ ∧
        (1 + T * S) * χ = T ∧
        (∀ E_inc J : H, J = χ (E_inc + S J) ↔ J = T E_inc) ∧
        (∀ v : H, ((11 / 40 : ℝ) * α / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤ imQuad χ v)) ∧
    ((425 : ℝ) / 100000 < (11 / 40 : ℝ) * (1 / (10 * selfOpBound 1 2)) / (23 / 20 : ℝ) ^ 2) :=
  thm_5_2_passive_reciprocal_ball_proved K hS_recip hS_poynting hB hS_norm

/-- Theorem 5 Part 1 (unconditional Lax–Milgram subsystem well-posedness): on any complex
Hilbert space, `‖χ‖ ≤ M₀`, `Im χ ≥ η I`, and `Im G ≥ 0` imply unconditional bounded invertibility
of `χ` and `Q = χ⁻¹ - G` with `‖Q⁻¹‖ ≤ M₀² / η`. -/
theorem thm_5_3_lax_milgram_multirelay_wellposed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {χ G : H →L[ℂ] H} {M₀ η : ℝ}
    (hM₀ : 0 < M₀) (hη : 0 < η)
    (hχ_norm : ‖χ‖ ≤ M₀)
    (hχ_coercive : ∀ v : H, η * ‖v‖ ^ 2 ≤ imQuad χ v)
    (hG_poynting : ∀ v : H, 0 ≤ imQuad G v) :
    ∃ uχ : (H →L[ℂ] H)ˣ,
      (uχ : H →L[ℂ] H) = χ ∧
      ‖((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ 1 / η ∧
      (∀ J : H, (η / M₀ ^ 2) * ‖J‖ ^ 2 ≤ -imQuad (((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - G) J) ∧
      ∃ uQ : (H →L[ℂ] H)ˣ,
        (uQ : H →L[ℂ] H) = ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - G ∧
        ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ M₀ ^ 2 / η :=
  thm_5_3_lax_milgram_multirelay_wellposed_proved hM₀ hη hχ_norm hχ_coercive hG_poynting

/-- Unconditional log-volume-to-capacity rate conversion: a compression bound
`C(P) ≥ n ln(P/n) + 2 V(n)` with `V(n) ≥ -(√2/3) H n^{3/2} - o(n^{3/2})` implies
`liminf C(P)/(ln P)³ ≥ 1/(6 H²)` by optimizing `n ~ (ln P)² / (2 H²)`. -/
theorem thm_5_9_log_volume_to_capacity_rate {H_len : ℝ} (hH : 0 < H_len)
    {V : ℕ → ℝ} {C : ℝ → ℝ} {N₀ : ℕ}
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      -(Real.sqrt 2 / 3) * H_len * (n : ℝ) * Real.sqrt (n : ℝ) -
        ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V n)
    (hC : ∀ P : ℝ, 1 < P → ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V n ≤ C P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in Filter.atTop,
      1 / (6 * H_len ^ 2) - ε ≤ C P / (Real.log P) ^ 3 :=
  thm_5_9_log_volume_to_capacity_rate_proved hH hV hC

/-- Theorem 4 Part 3 (collinear unit-ball relay amplification): `g · (c₁/c₀) → arccosh(7)² / 16`
as `g ↓ 0` on actual `h(4+2g)` and `h(2+g)`, with exact crossover `c₁ = c₀` at `g = √3 - 1`. -/
theorem thm_5_4_collinear_relay_amplification :
    Tendsto (fun g : ℝ => g * collinearGainRatio g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.arcosh 7) ^ 2 / 16)) ∧
    (∀ g : ℝ, 0 < g →
      (collinearGainRatio g = 1 ↔ g = Real.sqrt 3 - 1) ∧
      (1 < collinearGainRatio g ↔ g < Real.sqrt 3 - 1)) :=
  thm_5_4_collinear_relay_amplification_proved

/-- Exact 2-block Schur-complement dressing identity, dressed Poynting radiation positivity
`Im F_{cc}(R) ≥ 0`, and exact finite simple-path cycle resummation over all nonempty simple
relay paths. -/
theorem thm_5_5_schur_dressing_and_poynting :
    (∀ {H_A H_B H_R H_c : Type*}
      [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
      [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
      [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
      [NormedAddCommGroup H_c] [InnerProductSpace ℂ H_c] [CompleteSpace H_c]
      (G_BA : H_A →L[ℂ] H_B) (G_Bc : H_c →L[ℂ] H_B) (G_BR : H_R →L[ℂ] H_B)
      (G_cA : H_A →L[ℂ] H_c) (G_RA : H_A →L[ℂ] H_R)
      (G_cc : H_c →L[ℂ] H_c) (G_cR : H_R →L[ℂ] H_c)
      (G_Rc : H_c →L[ℂ] H_R) (G_RR : H_R →L[ℂ] H_R)
      (χ_R Q_R : (H_R →L[ℂ] H_R)ˣ) (χ_c : (H_c →L[ℂ] H_c)ˣ) (T_c : H_c →L[ℂ] H_c),
      let F_BA : H_A →L[ℂ] H_B := G_BA + G_BR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_RA)
      let F_Bc : H_c →L[ℂ] H_B := G_Bc + G_BR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)
      let F_cA : H_A →L[ℂ] H_c := G_cA + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_RA)
      let S_c : H_c →L[ℂ] H_c := G_cc + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)
      (Q_R : H_R →L[ℂ] H_R) = ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) - G_RR →
      T_c * (((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) - S_c) = 1 →
      ∀ (J_A : H_A) (J_c : H_c) (J_R : H_R),
        ((χ_c⁻¹ : (H_c →L[ℂ] H_c)ˣ) : H_c →L[ℂ] H_c) J_c - G_cc J_c - G_cR J_R = G_cA J_A →
        ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) J_R - G_Rc J_c - G_RR J_R = G_RA J_A →
        J_c = T_c (F_cA J_A) ∧
        G_BA J_A + G_Bc J_c + G_BR J_R = (F_BA + F_Bc.comp (T_c.comp F_cA)) J_A) ∧
    (∀ {H_R H_c : Type*}
      [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
      [NormedAddCommGroup H_c] [InnerProductSpace ℂ H_c] [CompleteSpace H_c]
      (G_cc : H_c →L[ℂ] H_c) (G_cR : H_R →L[ℂ] H_c)
      (G_Rc : H_c →L[ℂ] H_R) (G_RR : H_R →L[ℂ] H_R)
      (χ_R Q_R : (H_R →L[ℂ] H_R)ˣ),
      (Q_R : H_R →L[ℂ] H_R) = ((χ_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R) - G_RR →
      (∀ (Jc : H_c) (JR : H_R),
        0 ≤ (⟪Jc, G_cc Jc + G_cR JR⟫_ℂ + ⟪JR, G_Rc Jc + G_RR JR⟫_ℂ).im) →
      (∀ E : H_R, 0 ≤ imQuad (χ_R : H_R →L[ℂ] H_R) E) →
      ∀ Jc : H_c, 0 ≤ imQuad (G_cc + G_cR.comp (((Q_R⁻¹ : (H_R →L[ℂ] H_R)ˣ) : H_R →L[ℂ] H_R).comp G_Rc)) Jc) ∧
    (∀ {ι R_op : Type*} [DecidableEq ι] [Ring R_op]
      (G_BA : R_op) (G_Bc G_cA : ι → R_op) (G_rel : ι → ι → R_op)
      (T_dress : Finset ι → ι → R_op) (F_BA : Finset ι → R_op) (F_cA : Finset ι → ι → R_op),
      F_BA ∅ = G_BA →
      (∀ R : Finset ι, F_BA R = G_BA + ∑ c ∈ R, G_Bc c * T_dress (R.erase c) c * F_cA (R.erase c) c) →
      (∀ c : ι, F_cA ∅ c = G_cA c) →
      (∀ (R : Finset ι) (c : ι), c ∉ R →
        F_cA R c = G_cA c + ∑ d ∈ R, G_rel c d * T_dress (R.erase d) d * F_cA (R.erase d) d) →
      ∀ R : Finset ι,
        F_BA R - G_BA = ∑ π ∈ simplePaths R, dressedPathProd G_Bc G_cA G_rel T_dress R π) :=
  thm_5_5_schur_dressing_and_poynting_proved

/-- Chord-arc bound, `4π`-per-root polynomial anti-concentration measure bound on arcs of
length `≤ 2π`, and existence of a single common phase avoiding two infinite families of bad
sets simultaneously. -/
theorem thm_5_6_poly_anticoncentration_arc :
    (∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ Real.pi →
      (2 / Real.pi) * |θ₁ - θ₂| ≤
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖) ∧
    (∀ (a b : ℝ) (n : ℕ) (roots : Fin n → ℂ) (ε : ℝ),
      a ≤ b → b - a ≤ 2 * Real.pi → 0 < ε →
      volume {θ : ℝ | θ ∈ Set.Icc a b ∧
        ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots j)‖ < ε ^ n} ≤
        ENNReal.ofReal ((n : ℝ) * (4 * Real.pi * ε))) ∧
    (∀ (a b : ℝ) (N₀ : ℕ) (roots₁ roots₂ : (n : ℕ) → Fin n → ℂ) (ε : ℕ → ℝ),
      a < b → b - a ≤ 2 * Real.pi → (∀ n, 0 < ε n) →
      Summable (fun n : ℕ => if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) →
      (∑' n : ℕ, if N₀ ≤ n then (n : ℝ) * (8 * Real.pi * ε n) else 0) < b - a →
      ∃ θ ∈ Set.Icc a b, ∀ n : ℕ, N₀ ≤ n →
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₁ n j)‖ ∧
        (ε n) ^ n ≤ ‖∏ j : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) - roots₂ n j)‖) :=
  thm_5_6_poly_anticoncentration_arc_proved

/-- Explicit finite-rank reciprocal contraction `W` (`Wᵀ = W`, `‖W‖ ≤ 1`) constructed from
principal orthonormal bases `(u, v)` with real nonnegative diagonal cross-Gram matrix, mapping
`K u_j ↦ v_j` isometrically and vanishing on the orthogonal complement. -/
theorem thm_5_7_principal_angle_symmetric_involution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) {n : ℕ} {u v : Fin n → H} {σ : Fin n → ℝ}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hσ : ∀ j : Fin n, 0 ≤ σ j)
    (hgram : ∀ i j : Fin n, ⟪u i, v j⟫_ℂ = if i = j then (σ i : ℂ) else 0) :
    ∃ W : H →L[ℂ] H,
      IsReciprocal K W ∧
      ‖W‖ ≤ 1 ∧
      (∀ j : Fin n, W (K.toFun (u j)) = v j) ∧
      (∀ x : H, (∀ j : Fin n, ⟪K.toFun (u j), x⟫_ℂ = 0 ∧ ⟪K.toFun (v j), x⟫_ℂ = 0) →
        W x = 0) :=
  thm_5_7_principal_angle_symmetric_involution_proved K hu hv hσ hgram

/-- Finite Karamata weak-submajorization convex transfer for convex nondecreasing functions and
its specialization to `u ↦ ln(1 + P e^{2u})` (not proving the exterior-power singular-value
inequality itself). -/
theorem thm_5_8_weyl_horn_capacity_majorization :
    (∀ (n : ℕ) (a b : Fin n → ℝ) (φ : ℝ → ℝ),
      Antitone a → Antitone b →
      (∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b i) →
      ConvexOn ℝ Set.univ φ → Monotone φ →
      ∑ i : Fin n, φ (a i) ≤ ∑ i : Fin n, φ (b i)) ∧
    (∀ P : ℝ, 0 < P →
      ConvexOn ℝ Set.univ (fun u : ℝ => Real.log (1 + P * Real.exp (2 * u))) ∧
      Monotone (fun u : ℝ => Real.log (1 + P * Real.exp (2 * u)))) :=
  thm_5_8_weyl_horn_capacity_majorization_proved

/-- Exact density-capped gravitational radial-moment attenuation ratio `∫₀¹ ρ^{l+2} dρ = 1/(l+3)`. -/
theorem thm_6_1_gravity_radial_moment_ratio (l : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ (l + 2) = 1 / ((l + 3 : ℕ) : ℝ) :=
  thm_6_1_gravity_radial_moment_ratio_proved l

/-- Exact two-term asymptotic expansion of the unconstrained-array gravitational capacity sum
`L³/(3h²) - κ L² ln L / h² + O(L²)`. -/
theorem thm_6_2_gravity_two_term_asymptotics {h : ℝ} (hh : 0 < h) (κ : ℝ) :
    (fun L : ℝ => gravCapSumInf L h κ - (L ^ 3 / (3 * h ^ 2) - κ * L ^ 2 * Real.log L / h ^ 2))
      =O[atTop] (fun L : ℝ => L ^ 2) :=
  thm_6_2_gravity_two_term_asymptotics_proved hh κ

/-- Universal gravitational `r`-sensor array capture limit `3t - 2t^{3/2}` and its exact values,
strict monotonicity, strict concavity, and superiority over the linear baseline `t`. -/
theorem thm_6_3_gravity_array_capture_fraction :
    (∀ (h κ t : ℝ) (r : ℝ → ℕ), 0 < h → t ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun L : ℝ => min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) atTop (nhds t) →
      Tendsto (fun L : ℝ => gravCapSumR (r L) L h κ / gravCapSumInf L h κ)
        atTop (nhds (captureCurve t))) ∧
    (captureCurve 0 = 0 ∧ captureCurve (1 / 4) = 1 / 2 ∧ captureCurve 1 = 1) ∧
    StrictMonoOn captureCurve (Set.Icc 0 1) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) captureCurve ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t < captureCurve t) :=
  thm_6_3_gravity_array_capture_fraction_proved

/-- Variance equalization inequality `(1 + x_i p_i)/(1 + x_i/N) ≤ 1 + N p_i` and Jensen sum
bound from the gravitational capacity upper proof. -/
theorem thm_6_4_variance_equalization_jensen {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {x p : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i) :
    (∀ i, (1 + x i * p i) / (1 + x i / (N : ℝ)) ≤ 1 + (N : ℝ) * p i) ∧
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, Real.log (1 + (N : ℝ) * p i) ≤
      ((N : ℝ) / 2) * Real.log (1 + ∑ i ∈ Finset.range m, p i) :=
  thm_6_4_variance_equalization_jensen_proved hN hm hx hp

/-- Binary entropy maximum (`H₂(p) ≤ 1`, uniquely attained at `p = 1/2`) and centered equal-prior
averaged SNR identity (`n₀ Δ²/(4v)`), with the two-symbol information ceiling
`min(1, (1/2) log₂(1 + n₀ Δ²/(4v)))` deduced given the discrete-entropy and Gaussian-capacity
information inequalities (Proposition 6.1 algebraic/entropy core). -/
theorem prop_6_1_binary_protocol_ceiling :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, binaryEntropy p ≤ 1) ∧
    (binaryEntropy (1 / 2) = 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, binaryEntropy p = 1 → p = 1 / 2) ∧
    (∀ (a₀ a₁ v I p : ℝ) (n₀ : ℕ), 1 ≤ n₀ → 0 < v → p ∈ Set.Icc (0 : ℝ) 1 →
      let μ := (a₀ + a₁) / 2
      let Δ := |a₁ - a₀|
      ((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2 = Δ ^ 2 / 4 ∧
      (((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2) / (v / (n₀ : ℝ)) = (n₀ : ℝ) * Δ ^ 2 / (4 * v) ∧
      (I ≤ binaryEntropy p →
        I ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + (((a₀ - μ) ^ 2 + (a₁ - μ) ^ 2) / 2) / (v / (n₀ : ℝ))) →
        I ≤ min 1 ((1 / 2 : ℝ) * Real.logb 2 (1 + (n₀ : ℝ) * Δ ^ 2 / (4 * v))))) :=
  prop_6_1_binary_protocol_ceiling_proved

/-! ### Part II: Abstract Model Consistency Witnesses (`nv_*`) -/

/-- Abstract consistency witness showing `ScalarHelmholtzInput` is inhabited. -/
theorem nv_scalar_helmholtz_input :
    Nonempty (ScalarHelmholtzInput 1 1 (5 / 2) 1) :=
  nv_scalar_helmholtz_input_proved

/-- Abstract consistency witness showing `VectorMaxwellInput` is inhabited. -/
theorem nv_vector_maxwell_input :
    Nonempty (VectorMaxwellInput 1 1 (5 / 2) 1 2) :=
  nv_vector_maxwell_input_proved

/-- Abstract consistency witness showing `CurvatureApertureInput` is inhabited. -/
theorem nv_curvature_aperture_input :
    Nonempty (CurvatureApertureInput (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2) :=
  nv_curvature_aperture_input_proved

/-- Abstract consistency witness showing `SingleRelayInput` is inhabited. -/
theorem nv_single_relay_input :
    ∃ K : Conjugation ℂ, Nonempty (SingleRelayInput ℂ K) :=
  nv_single_relay_input_proved

/-- Abstract consistency witness showing `MultiRelayInput` is inhabited. -/
theorem nv_multirelay_input :
    ∃ K : Conjugation ℂ, Nonempty (MultiRelayInput (Fin 1) ℂ K) :=
  nv_multirelay_input_proved

/-- Abstract consistency witness showing `GravitationalChannelInput` is inhabited. -/
theorem nv_gravitational_channel_input :
    Nonempty (GravitationalChannelInput 1 1 (5 / 2) 2) :=
  nv_gravitational_channel_input_proved

/-! ### Part III: Conditional Paper Headline Deductions (Theorems 1–6) -/

/-- **Theorem 1** (conditional on `ScalarHelmholtzInput`): exact fixed-frequency scalar Helmholtz
counting law `N(t)/t² → 1/h²` and singular-value slope `(-ln s_n)/√n → h`. -/
theorem thm_1_scalar_helmholtz {a b d k : ℝ} (inp : ScalarHelmholtzInput a b d k) :
    Tendsto (fun t : ℝ => (svCount inp.s_k t : ℝ) / t ^ 2)
      atTop (nhds (1 / (inversiveDist a b d) ^ 2)) ∧
    Tendsto (fun n : ℕ => (-Real.log (inp.s_k n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (inversiveDist a b d)) :=
  thm_1_scalar_helmholtz_proved inp

/-- **Theorem 2** (conditional on `VectorMaxwellInput`): exact fixed-frequency Maxwell/scalar
counting law `p/h²`, singular-value slope `h/√p`, and high-SNR capacity `p(ln P)³/(12h²)`. -/
theorem thm_2_vector_maxwell {a b d k : ℝ} {p : ℕ}
    (inp : VectorMaxwellInput a b d k p) :
    Tendsto (fun t : ℝ => (svCount inp.s t : ℝ) / t ^ 2)
      atTop (nhds ((p : ℝ) / (inversiveDist a b d) ^ 2)) ∧
    Tendsto (fun n : ℕ => (-Real.log (inp.s n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (inversiveDist a b d / Real.sqrt (p : ℝ))) ∧
    Tendsto (fun P : ℝ => waterFillCap inp.s P / (Real.log P) ^ 3)
      atTop (nhds ((p : ℝ) / (12 * (inversiveDist a b d) ^ 2))) :=
  thm_2_vector_maxwell_proved inp

/-- **Theorem 3** (envelope formulation, conditional on `CurvatureApertureInput`): proves the
iterated near-contact Derjaguin limits `p / (2√(det H))` for count envelopes `L_g, U_g`
(implying the printed liminf/limsup squeeze) and `p / (24√(det H))` for high-SNR water-filling
capacity. -/
theorem thm_3_anisotropic_curvature {H : Matrix (Fin 2) (Fin 2) ℝ} {p : ℕ}
    (inp : CurvatureApertureInput H p) :
    Tendsto (fun g : ℝ => g * inp.L_g g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    Tendsto (fun g : ℝ => g * inp.U_g g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (2 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    (∀ g : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.L_g g / 12 - ε ≤ waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ∧
      waterFillCap (inp.s_g g) P / (Real.log P) ^ 3 ≤ inp.U_g g / 12 + ε) ∧
    Tendsto (fun g : ℝ => g * (inp.L_g g / 12))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) ∧
    Tendsto (fun g : ℝ => g * (inp.U_g g / 12))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((p : ℝ) / (24 * Real.sqrt (H 0 0 * H 1 1 - H 0 1 ^ 2)))) :=
  thm_3_anisotropic_curvature_proved inp

/-- **Theorem 4** (conditional on pre-limit `SingleRelayInput`): proves the universal upper
bounds `c₁` and `c₀ + c₁` for every bounded `T` (including `T = 0` and finite-rank `T`) from
positive-prefix Weyl–Horn majorization and finite-`P` noise splitting, and constructs one fixed
strictly passive reciprocal susceptibility `χ` (at explicit ball radius `α = 1/(10 B)`, without
quantifying an arbitrary norm ceiling) attaining scattered coefficient `c₁` and combined-channel
band `[max(c₀, c₁), c₀ + c₁]` from the pre-limit log-volume compression bounds. -/
theorem thm_4_single_passive_relay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Conjugation H} (inp : SingleRelayInput H K) :
    (∀ T : H →L[ℂ] H, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3 ≤ relayC1 inp.hAC inp.hCB + ε ∧
      inp.C_full T P / (Real.log P) ^ 3 ≤ relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε) ∧
    ∃ T χ : H →L[ℂ] H,
      IsReciprocal K T ∧
      IsReciprocal K χ ∧
      (1 + T * inp.S) * χ = T ∧
      (∀ E_inc J : H, J = χ (E_inc + inp.S J) ↔ J = T E_inc) ∧
      (∀ v : H, ((11 / 40 : ℝ) * (1 / (10 * inp.B)) / (23 / 20 : ℝ) ^ 2) * ‖v‖ ^ 2 ≤
        imQuad χ v) ∧
      Tendsto (fun P : ℝ => waterFillCap (inp.s_scat T) P / (Real.log P) ^ 3)
        atTop (nhds (relayC1 inp.hAC inp.hCB)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        max (relayC0 inp.hAB) (relayC1 inp.hAC inp.hCB) - ε ≤
          inp.C_full T P / (Real.log P) ^ 3 ∧
        inp.C_full T P / (Real.log P) ^ 3 ≤
          relayC0 inp.hAB + relayC1 inp.hAC inp.hCB + ε) :=
  thm_4_single_passive_relay_proved inp

/-- **Theorem 5** (conditional on pre-limit `MultiRelayInput`): proves universal Lax–Milgram
subsystem well-posedness `‖Q_R⁻¹‖ ≤ M₀²/η` and universal simple-path sum upper bounds over all
admissible coercive configurations (both full and bare-subtracted, using positive per-path
comparison sequences `s_path` and finite-`P` noise splitting as inputs), plus existence of a
single fixed reciprocal configuration (`IsReciprocal K (χ_R cfg₀)`) of arbitrarily small norm
ceiling `≤ δ` attaining the `max_π (6 H(π)²)⁻¹` lower bound simultaneously on full and
bare-subtracted channels (block-diagonal realization across distinct balls is external). -/
theorem thm_5_multirelay_network
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Conjugation H} (inp : MultiRelayInput ι H K) :
    let P_full : Finset (List ι) := insert ([] : List ι) (simplePaths (Finset.univ : Finset ι))
    let P_rel : Finset (List ι) := simplePaths (Finset.univ : Finset ι)
    let c_path : List ι → ℝ := fun π =>
      1 / (6 * (pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ^ 2)
    (∀ cfg : inp.Cfg,
      ∃ uχ : (H →L[ℂ] H)ˣ,
        (uχ : H →L[ℂ] H) = inp.χ_R cfg ∧
        ∃ uQ : (H →L[ℂ] H)ˣ,
          (uQ : H →L[ℂ] H) = ((uχ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - inp.G_RR ∧
          ‖((uQ⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ (inp.M₀ cfg) ^ 2 / inp.η cfg) ∧
    (∀ π ∈ P_full, 0 < pathInversiveLength inp.h_AB inp.h_fromA inp.h_toB inp.h_rel π) ∧
    (∀ cfg : inp.Cfg, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
      inp.C_net cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_full, c_path π) + ε ∧
      inp.C_sub cfg P / (Real.log P) ^ 3 ≤ (∑ π ∈ P_rel, c_path π) + ε) ∧
    (∀ δ : ℝ, 0 < δ → ∃ cfg₀ : inp.Cfg, IsReciprocal K (inp.χ_R cfg₀) ∧ inp.M₀ cfg₀ ≤ δ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_full.sup' (Finset.insert_nonempty _ _) c_path - ε ≤
          inp.C_net cfg₀ P / (Real.log P) ^ 3) ∧
      (∀ hne : P_rel.Nonempty, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        P_rel.sup' hne c_path - ε ≤
          inp.C_sub cfg₀ P / (Real.log P) ^ 3)) :=
  thm_5_multirelay_network_proved inp

/-- **Theorem 6** (conditional on the uniform `O(L²)` approximation in `GravitationalChannelInput`):
deduces the exact two-term unconstrained capacity `C_∞ = L³/(3h²) - κ L² ln L / h² + O(L²)`
and the universal `r`-sensor array capture limit `C_r / C_∞ → 3t - 2t^{3/2}`. -/
theorem thm_6_gravitational_capacity {a b d : ℝ} {κ : ℕ}
    (inp : GravitationalChannelInput a b d κ) :
    let h := inversiveDist a b d
    ((fun L : ℝ => inp.C_inf L - (L ^ 3 / (3 * h ^ 2) - (κ : ℝ) * L ^ 2 * Real.log L / h ^ 2))
      =O[atTop] (fun L : ℝ => L ^ 2)) ∧
    (∀ (t : ℝ) (r : ℝ → ℕ), t ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun L : ℝ => min (1 : ℝ) ((r L : ℝ) * h ^ 2 / L ^ 2)) atTop (nhds t) →
      Tendsto (fun L : ℝ => inp.C_r (r L) L / inp.C_inf L) atTop (nhds (captureCurve t))) :=
  thm_6_gravitational_capacity_proved inp

end MaxwellCapacity
