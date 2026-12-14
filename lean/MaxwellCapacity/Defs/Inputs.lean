/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs.Core

@[expose] public section

/-!
# Explicit PDE, Special-Function, and Operator-Theoretic Input Bundles

This module isolates the genuinely non-Mathlib PDE, special-function, infinite-dimensional
spectral, and probabilistic bridges used by the six headline theorems of the paper.
Every bundle supplies strictly pre-limit / intermediate estimates (never the target asymptotic
capacity or slope limits), and each bundle is certified inhabited by an explicit abstract
consistency witness (`nv_*`).
-/

namespace MaxwellCapacity

open scoped InnerProductSpace BigOperators
open Filter MeasureTheory

/-! ### 1. Theorem 1 (Scalar Helmholtz Singular-Value Slope) -/

/-- Analytic PDE/special-function bridge for Theorem 1 (`K_k^{(0)} : L²(∂B_a) → L²(∂B_b)`):
provides the static (`k = 0`) concentric Newton singular-value equivalence from Kelvin inversion
and the Weyl/Fan comparison against the combined negligible remainder from Sommerfeld
factorization (`E_vert`, `E_strip`, and finite-rank `D_a, D_b` resonance corrections). -/
structure ScalarHelmholtzInput (a b d k : ℝ) where
  ha : 0 < a
  hb : 0 < b
  hd : a + b < d
  hk : 0 ≤ k
  /-- Singular values of `K_k^{(0)}` (0-indexed, antitone, positive, tending to `0`). -/
  s_k : ℕ → ℝ
  hs_k_pos : ∀ n, 0 < s_k n
  hs_k_anti : Antitone s_k
  hs_k_tendsto : Tendsto s_k atTop (nhds 0)
  /-- Singular values of the static reference operator `K_0^{(0)}`. -/
  s_0 : ℕ → ℝ
  hs_0_pos : ∀ n, 0 < s_0 n
  hs_0_anti : Antitone s_0
  hs_0_tendsto : Tendsto s_0 atTop (nhds 0)
  /-- Singular values of the combined negligible remainder. -/
  s_E : ℕ → ℝ
  hE_neg : IsNegligibleSV s_E
  /-- Static Kelvin concentric equivalence: `s_0(n)` is comparable up to positive constants
  to the concentric-sphere Newton eigenvalues `e^{-h l_n} / (2 l_n + 1)` with `l_n = ⌊√n⌋`. -/
  c_kelvin_lo : ℝ
  c_kelvin_hi : ℝ
  hc_kelvin_lo : 0 < c_kelvin_lo
  hc_kelvin_hi : 0 < c_kelvin_hi
  hs_0_bounds : ∀ n : ℕ,
    c_kelvin_lo * (Real.exp (-inversiveDist a b d * (harmDeg n : ℝ)) / (2 * (harmDeg n : ℝ) + 1))
      ≤ s_0 n ∧
    s_0 n ≤
      c_kelvin_hi * (Real.exp (-inversiveDist a b d * (harmDeg n : ℝ)) / (2 * (harmDeg n : ℝ) + 1))
  /-- Bounded-invertible pre/post factors (`D_a T_a U_a` and `T_bᵀ D_b`) plus Weyl/Fan
  approximation-number inequalities between `s_k` and `s_0 + s_E`. -/
  c_fac_lo : ℝ
  c_fac_hi : ℝ
  hc_fac_lo : 0 < c_fac_lo
  hc_fac_hi : 0 < c_fac_hi
  h_weyl_upper : ∀ r₁ r₂ : ℕ, s_k (r₁ + r₂) ≤ c_fac_hi * s_0 r₁ + s_E r₂
  h_weyl_lower : ∀ r₁ r₂ : ℕ, c_fac_lo * s_0 (r₁ + r₂) ≤ s_k r₁ + s_E r₂

/-! ### 2. Theorem 2 (Vector Maxwell Slope, Tangential Surface Currents, and Capacity) -/

/-- Collar-enlargement and inner-collar PDE bridge for Theorem 2 (covering volume, full surface,
purely tangential surface, and mixed Maxwell operators for `p = 2`, and scalar volume operators
for `p = 1`). The collar bounds hold at every perturbed radii pair `(a_hi, b_hi)` / `(a_lo, b_lo)`
without taking the radius limits. -/
structure VectorMaxwellInput (a b d k : ℝ) (p : ℕ) where
  ha : 0 < a
  hb : 0 < b
  hd : a + b < d
  hk : 0 < k
  hp : p = 1 ∨ p = 2
  /-- Singular values of the transfer operator `K` (0-indexed, antitone, positive, tending to `0`). -/
  s : ℕ → ℝ
  hs_pos : ∀ n, 0 < s n
  hs_anti : Antitone s
  hs_tendsto : Tendsto s atTop (nhds 0)
  /-- Outer-collar Helmholtz-recovery upper count for arbitrarily close enlarged radii `a_hi > a, b_hi > b`. -/
  h_collar_upper : ∀ ε : ℝ, 0 < ε →
    ∃ a_hi b_hi : ℝ, a < a_hi ∧ b < b_hi ∧ a_hi + b_hi < d ∧ a_hi - a < ε ∧ b_hi - b < ε ∧
      (∀ᶠ t : ℝ in atTop, (svCount s t : ℝ) / t ^ 2 ≤
        ((p : ℝ) / (inversiveDist a_hi b_hi d) ^ 2) + ε)
  /-- Inner-collar solenoidal/tangential TE-TM lower count for arbitrarily close shrunken radii
  `a_lo < a, b_lo < b`. -/
  h_collar_lower : ∀ ε : ℝ, 0 < ε →
    ∃ a_lo b_lo : ℝ, 0 < a_lo ∧ a_lo < a ∧ 0 < b_lo ∧ b_lo < b ∧ a - a_lo < ε ∧ b - b_lo < ε ∧
      (∀ᶠ t : ℝ in atTop,
        ((p : ℝ) / (inversiveDist a_lo b_lo d) ^ 2) - ε ≤ (svCount s t : ℝ) / t ^ 2)

/-! ### 3. Theorem 3 (Anisotropic Near-Contact Curvature Invariant) -/

/-- Dyadic-cube localization and periodic-prism squeeze bridge for Theorem 3 (`p = 1` scalar or
`p = 2` Maxwell on smooth volume apertures with combined positive-definite contact Hessian `H`).
Provides count envelopes `L_g, U_g` (which sandwich the liminf/limsup of `N_g(t)/t²`) obeying
the finite-window Riemann-integral squeeze on `[-R, R]²` with `O(R⁻²)` exterior error, before
passing `R → ∞`, evaluating the Derjaguin integral, or converting to water-filling capacity. -/
structure CurvatureApertureInput (H : Matrix (Fin 2) (Fin 2) ℝ) (p : ℕ) where
  hH_sym : H.IsSymm
  hH00 : 0 < H 0 0
  hHdet : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2
  hp : p = 1 ∨ p = 2
  /-- Gap-indexed singular values `s_g` of the volume transfer operator between `A` and `B + (0,0,g)`. -/
  s_g : ℝ → ℕ → ℝ
  hs_pos : ∀ g, 0 < g → ∀ n, 0 < s_g g n
  hs_anti : ∀ g, 0 < g → Antitone (s_g g)
  hs_tendsto : ∀ g, 0 < g → Tendsto (s_g g) atTop (nhds 0)
  /-- Exterior dyadic-cube error constant `C_ext ≥ 0` independent of `R` and `g`. -/
  C_ext : ℝ
  hC_ext : 0 ≤ C_ext
  /-- Asymptotic count envelopes `L_g, U_g` sandwiching `N_{s_g}(t)/t²` at each fixed gap `g > 0`. -/
  L_g : ℝ → ℝ
  U_g : ℝ → ℝ
  h_count_envelopes : ∀ g, 0 < g →
    0 ≤ L_g g ∧ L_g g ≤ U_g g ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      L_g g - ε ≤ (svCount (s_g g) t : ℝ) / t ^ 2 ∧
      (svCount (s_g g) t : ℝ) / t ^ 2 ≤ U_g g + ε)
  h_window_squeeze : ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((p : ℝ) / (4 * Real.pi)) *
        (∫ u : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) - C_ext / R ^ 2 - ε
      ≤ g * L_g g ∧
      g * U_g g ≤
      ((p : ℝ) / (4 * Real.pi)) *
        (∫ u : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
          (1 + (1 / 2 : ℝ) * quadForm2 H u)⁻¹ ^ 2) + C_ext / R ^ 2 + ε

/-! ### 4. Theorem 4 (Single Passive Reciprocal Nonlocal Relay) -/

/-- Pre-limit operator-theoretic & probabilistic bridge for Theorem 4 on a complex Hilbert space
`H` with conjugation `K`:
- Supplies the reciprocal radiating self-operator `S = G_{CC}` (`‖S‖ ≤ B`), the pairwise
  two-ball singular-value sequences `s_D, s_X, s_Y` (obeying the Theorem 2 two-ball slope laws),
- For every bounded `T`, supplies finite-`n` Weyl–Horn log-product majorization of the scattered
  channel singular values `s_scat T` against `(‖T‖ + 1) · s_X · s_Y` and finite-`P` noise
  splitting `C_full T P ≤ waterFillCap s_D (2 P) + waterFillCap (s_scat T) (2 P)`,
- For every `α > 0`, supplies a reciprocal perturbation `E` (`‖E‖ ≤ α / 2`) in the passive ball
  together with pre-limit `n`-mode log-volume compressions `V_scat, V_rel, V_dir` bounded below
  by `-(√2/3) H n^{3/2} - o(n^{3/2})` and obeying `n ln(P/n) + 2 V(n) ≤ C(P)` at finite `P`.
Neither the strictly passive susceptibility `χ`, nor any `(ln P)³` capacity limit, is assumed. -/
structure SingleRelayInput (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Conjugation H) where
  hAB : ℝ
  hAC : ℝ
  hCB : ℝ
  hhAB : 0 < hAB
  hhAC : 0 < hAC
  hhCB : 0 < hCB
  /-- Vacuum self-operator `S = G_{CC}` on the relay ball. -/
  S : H →L[ℂ] H
  hS_recip : IsReciprocal K S
  hS_poynting : ∀ v : H, 0 ≤ imQuad S v
  B : ℝ
  hB_pos : 0 < B
  hS_norm : ‖S‖ ≤ B
  /-- Two-ball singular-value sequences `s_D` (`A→B`), `s_X` (`A→C`), `s_Y` (`C→B`). -/
  s_D : ℕ → ℝ
  s_X : ℕ → ℝ
  s_Y : ℕ → ℝ
  hs_D_pos : ∀ n, 0 < s_D n
  hs_D_anti : Antitone s_D
  hs_D_tend : Tendsto s_D atTop (nhds 0)
  hs_D_slope : Tendsto (fun n : ℕ => (-Real.log (s_D n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
    atTop (nhds (hAB / Real.sqrt 2))
  hs_X_pos : ∀ n, 0 < s_X n
  hs_X_anti : Antitone s_X
  hs_X_tend : Tendsto s_X atTop (nhds 0)
  hs_X_slope : Tendsto (fun n : ℕ => (-Real.log (s_X n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
    atTop (nhds (hAC / Real.sqrt 2))
  hs_Y_pos : ∀ n, 0 < s_Y n
  hs_Y_anti : Antitone s_Y
  hs_Y_tend : Tendsto s_Y atTop (nhds 0)
  hs_Y_slope : Tendsto (fun n : ℕ => (-Real.log (s_Y n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
    atTop (nhds (hCB / Real.sqrt 2))
  /-- Singular values of the scattered channel `Y T X` (nonnegative, antitone, tending to `0`,
  permitting `T = 0` and finite-rank `T`) and combined channel capacity `C_full T P`. -/
  s_scat : (H →L[ℂ] H) → ℕ → ℝ
  C_full : (H →L[ℂ] H) → ℝ → ℝ
  hs_scat_nonneg : ∀ T n, 0 ≤ s_scat T n
  hs_scat_anti : ∀ T, Antitone (s_scat T)
  hs_scat_tend : ∀ T, Tendsto (s_scat T) atTop (nhds 0)
  /-- Pre-limit Weyl–Horn finite-prefix log-product majorization on positive prefixes for every
  bounded `T` (using `‖T‖ + 1 > 0` so the comparison product is strictly positive even at `T = 0`). -/
  h_weyl_horn : ∀ (T : H →L[ℂ] H) (k : ℕ), (∀ j < k, 0 < s_scat T j) →
    ∑ j ∈ Finset.range k, Real.log (s_scat T j) ≤
      ∑ j ∈ Finset.range k, Real.log ((‖T‖ + 1) * s_X j * s_Y j)
  /-- Pre-limit finite-`P` noise-splitting upper bound `C_{D+YTX}(P) ≤ C_D(2P) + C_{YTX}(2P)`. -/
  h_noise_split : ∀ (T : H →L[ℂ] H) (P : ℝ), 0 < P →
    C_full T P ≤ waterFillCap s_D (2 * P) + waterFillCap (s_scat T) (2 * P)
  /-- Pre-limit Borel–Cantelli / small-arc log-volume compressions inside the passive ball
  `‖E‖ ≤ α / 2`, before optimizing `n ~ (ln P)² / (2 H²)`. -/
  h_log_vol_ball : ∀ α : ℝ, 0 < α →
    ∃ E : H →L[ℂ] H, IsReciprocal K E ∧ ‖E‖ ≤ α / 2 ∧
      let T : H →L[ℂ] H := ((Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ H) + E
      ∃ (V_scat V_rel V_dir : ℕ → ℝ) (N₀ : ℕ),
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          -(Real.sqrt 2 / 3) * (hAC + hCB) * (n : ℝ) * Real.sqrt (n : ℝ) -
            ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V_scat n) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          -(Real.sqrt 2 / 3) * (hAC + hCB) * (n : ℝ) * Real.sqrt (n : ℝ) -
            ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V_rel n) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          -(Real.sqrt 2 / 3) * hAB * (n : ℝ) * Real.sqrt (n : ℝ) -
            ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V_dir n) ∧
        (∀ P : ℝ, 1 < P → ∀ n : ℕ, N₀ ≤ n →
          (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V_scat n ≤ waterFillCap (s_scat T) P ∧
          (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V_rel n ≤ C_full T P ∧
          (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V_dir n ≤ C_full T P)

/-! ### 5. Theorem 5 (Multi-Relay Networks with Full Mutual Reflections) -/

/-- Pre-limit multi-relay network bridge for Theorem 5 on a finite relay index type `ι` and
complex Hilbert space `H` equipped with conjugation `K`:
- Parameterizes an admissible class `Cfg` of bounded uniformly coercive relay configurations
  (each with `‖χ_R cfg‖ ≤ M₀ cfg`, `Im χ_R cfg ≥ η cfg I`; block-diagonal physical realization
  across distinct balls is external to this abstract class),
- Supplies the radiating coupled Green operator `G_RR` (`Im G_RR ≥ 0`),
- Supplies finite-`P` noise-splitting upper bounds for BOTH the full channel `C_net cfg` (over
  all simple `A→B` paths `P_full`) and the bare-subtracted channel `C_sub cfg` (over nonempty
  simple relay paths `P_rel`), against positive per-path comparison sequences `s_path cfg π`
  (dominating each path cascade via Weyl–Horn with slope `H(π)/√2`),
- Supplies existential pre-limit sequential Schur-extension log-volume compressions for a
  reciprocal configuration (`IsReciprocal K (χ_R cfg₀)`) at arbitrarily small prescribed norm
  ceiling `δ > 0`.
Subsystem well-posedness (`‖Q_R⁻¹‖ ≤ M₀²/η`) and all `(ln P)³` capacity bounds are deduced,
never assumed. -/
structure MultiRelayInput (ι : Type*) [Fintype ι] [DecidableEq ι]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Conjugation H) where
  h_AB : ℝ
  h_fromA : ι → ℝ
  h_toB : ι → ℝ
  h_rel : ι → ι → ℝ
  hh_AB : 0 < h_AB
  hh_fromA : ∀ i, 0 < h_fromA i
  hh_toB : ∀ i, 0 < h_toB i
  hh_rel : ∀ i j, 0 < h_rel i j
  /-- Coupled vacuum Green operator `G_RR` on the relay network, obeying radiation positivity. -/
  G_RR : H →L[ℂ] H
  hG_poynting : ∀ v : H, 0 ≤ imQuad G_RR v
  /-- Class of admissible uniformly coercive relay susceptibility configurations. -/
  Cfg : Type
  χ_R : Cfg → (H →L[ℂ] H)
  M₀ : Cfg → ℝ
  η : Cfg → ℝ
  hM₀ : ∀ cfg, 0 < M₀ cfg
  hη : ∀ cfg, 0 < η cfg
  hχ_norm : ∀ cfg, ‖χ_R cfg‖ ≤ M₀ cfg
  hχ_coercive : ∀ cfg (v : H), η cfg * ‖v‖ ^ 2 ≤ imQuad (χ_R cfg) v
  /-- Full-network capacity `C_net cfg P` and bare-subtracted relay capacity `C_sub cfg P`. -/
  C_net : Cfg → ℝ → ℝ
  C_sub : Cfg → ℝ → ℝ
  /-- Positive per-path comparison sequences (dominating each path cascade via Weyl–Horn)
  obeying the path slope `H(π) / √2`. -/
  s_path : Cfg → List ι → ℕ → ℝ
  hs_path_pos : ∀ cfg π n, 0 < s_path cfg π n
  hs_path_anti : ∀ cfg π, Antitone (s_path cfg π)
  hs_path_tend : ∀ cfg π, Tendsto (s_path cfg π) atTop (nhds 0)
  hs_path_slope : ∀ cfg, ∀ π ∈ insert ([] : List ι) (simplePaths (Finset.univ : Finset ι)),
    Tendsto (fun n : ℕ => (-Real.log (s_path cfg π n)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds (pathInversiveLength h_AB h_fromA h_toB h_rel π / Real.sqrt 2))
  /-- Pre-limit finite-`P` noise-splitting upper bounds for every coercive configuration `cfg`,
  both with and without the bare direct field `G_{BA}`. -/
  h_net_split : ∀ (cfg : Cfg) (P : ℝ), 0 < P →
    let P_full := insert ([] : List ι) (simplePaths (Finset.univ : Finset ι))
    C_net cfg P ≤ ∑ π ∈ P_full, waterFillCap (s_path cfg π) ((P_full.card : ℝ) * P)
  h_sub_split : ∀ (cfg : Cfg) (P : ℝ), 0 < P →
    let P_rel := simplePaths (Finset.univ : Finset ι)
    C_sub cfg P ≤ ∑ π ∈ P_rel, waterFillCap (s_path cfg π) ((max 1 P_rel.card : ℝ) * P)
  /-- Pre-limit existential sequential Schur-extension log-volume compressions for a reciprocal
  configuration under any arbitrarily small prescribed norm ceiling `δ > 0`, simultaneously for
  full and bare-subtracted channels. -/
  h_exist_log_vol : ∀ δ : ℝ, 0 < δ →
    ∃ cfg₀ : Cfg, IsReciprocal K (χ_R cfg₀) ∧ M₀ cfg₀ ≤ δ ∧
      ∃ (V_net V_sub : List ι → ℕ → ℝ) (N₀ : ℕ),
        (∀ π ∈ insert ([] : List ι) (simplePaths (Finset.univ : Finset ι)),
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
            -(Real.sqrt 2 / 3) * pathInversiveLength h_AB h_fromA h_toB h_rel π *
              (n : ℝ) * Real.sqrt (n : ℝ) - ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V_net π n) ∧
          (∀ P : ℝ, 1 < P → ∀ n : ℕ, N₀ ≤ n →
            (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V_net π n ≤ C_net cfg₀ P)) ∧
        (∀ π ∈ simplePaths (Finset.univ : Finset ι),
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
            -(Real.sqrt 2 / 3) * pathInversiveLength h_AB h_fromA h_toB h_rel π *
              (n : ℝ) * Real.sqrt (n : ℝ) - ε * (n : ℝ) * Real.sqrt (n : ℝ) ≤ V_sub π n) ∧
          (∀ P : ℝ, 1 < P → ∀ n : ℕ, N₀ ≤ n →
            (n : ℝ) * Real.log (P / (n : ℝ)) + 2 * V_sub π n ≤ C_sub cfg₀ P))

/-! ### 6. Theorem 6 (Positive-Source and Bounded-Density Gravitational Capacity) -/

/-- Kelvin `H¹`-trace equivalence + Maurey/Šidák volume-entropy bridge for Theorem 6
(`κ = 1` general positive mass, `κ = 2` bounded density). Starts from the paper's uniform
`O(L²)` approximation between `C_r(L)` / `C_∞(L)` and the discrete harmonic sums
`gravCapSumR` / `gravCapSumInf`, from which the two-term asymptotic expansion and the
universal `3t - 2t^{3/2}` array-capture limit are deduced unconditionally. -/
structure GravitationalChannelInput (a b d : ℝ) (κ : ℕ) where
  ha : 0 < a
  hb : 0 < b
  hd : a + b < d
  hκ : κ = 1 ∨ κ = 2
  /-- Rank-`r` sensor-array gravitational capacity `C_r(L)` (in nats, `L = ln(1/σ)`). -/
  C_r : ℕ → ℝ → ℝ
  /-- Unconstrained-array gravitational capacity `C_∞(L)`. -/
  C_inf : ℝ → ℝ
  /-- Uniform `O(L²)` error envelope between `C_r(L)` and `gravCapSumR r L h κ`, and between
  `C_∞(L)` and `gravCapSumInf L h κ`. -/
  M_err : ℝ
  hM_err : 0 ≤ M_err
  L₀ : ℝ
  h_uniform_r : ∀ r : ℕ, ∀ L : ℝ, L₀ ≤ L →
    |C_r r L - gravCapSumR r L (inversiveDist a b d) (κ : ℝ)| ≤ M_err * L ^ 2
  h_uniform_inf : ∀ L : ℝ, L₀ ≤ L →
    |C_inf L - gravCapSumInf L (inversiveDist a b d) (κ : ℝ)| ≤ M_err * L ^ 2

end MaxwellCapacity
