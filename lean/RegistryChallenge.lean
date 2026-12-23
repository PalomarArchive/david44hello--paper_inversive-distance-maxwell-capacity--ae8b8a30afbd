/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Inversive distance and the capacity of Maxwell channels: the compared statements

Theorems 1 to 6 and Proposition 6.1 of the paper, its remarks on Theorem 3 and on equal spheres, and
Lemma 5.1. Lean proves them from Mathlib. No step of the paper's proofs and no theorem that the
paper cites is a hypothesis.

The operators are the integral operators of the paper, between square-integrable currents and fields
on balls, on spheres, and on the bodies of Theorem 3. `snum` is a singular number, `countAbove`
the counting function `N(t)`, `capacity` the supremum of the mutual information over all inputs of
bounded mean square, in nats. The self-operator `selfOp` contains the contact term.

**Setting.** `k` is the wave number: `k ≥ 0` in Theorem 1, and `k > 0` in every other statement in
which it occurs. All balls have positive radius, and different balls are disjoint as closed balls,
`a + b < dist` for the distance of the centers. Bodies are bounded and measurable. The power `P`,
the total mass, the gaps and the variance of the noise are positive. A network has at least one
relay, and strictly passive means one `η > 0` for all relays. In Theorem 3 the sum of the second
derivatives is positive definite.
-/

@[expose] public noncomputable section

namespace MaxwellCapacity

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-! ## Singular numbers, counting function, capacity -/

/-- The `n`-th singular number, counted from `0`: the distance of `T` to the bounded operators of
rank at most `n`. For compact operators these are the singular values with their multiplicities
(Allahverdiev's theorem, see Gohberg and Krein, Introduction to the theory of linear nonselfadjoint
operators, Chapter II, § 2). -/
def snum {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ R : E →L[𝕜] F, LinearMap.rank (R : E →ₗ[𝕜] F) ≤ (n : Cardinal) ∧ c = ‖T - R‖}

/-- `N_s(t)`, the number of indices with `s n > e^{-t}`, possibly infinite. -/
def countAbove (s : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ((Set.encard {n : ℕ | Real.exp (-t) < s n} : ℕ∞) : ℝ≥0∞)

/-- Mutual information (in nats) of a joint law: the divergence from the product of its
marginals. -/
def mutualInfo {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) : ℝ≥0∞ :=
  klDiv ρ (ρ.fst.prod ρ.snd)

/-- The circular complex Gaussian law with `E |z|² = 1`. -/
def complexGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map Complex.measurableEquivRealProd.symm

/-- `n` independent circular complex Gaussian variables of variance one. -/
def noiseLaw (n : ℕ) : Measure (Fin n → ℂ) := Measure.pi fun _ => complexGaussian

/-- The joint law of the input `x` and of the output `a x + z`, with noise `z` independent of
`x`. -/
def channelLaw {X : Type*} [MeasurableSpace X] {n : ℕ} (π : Measure X) (a : X → Fin n → ℂ) :
    Measure (X × (Fin n → ℂ)) :=
  (π.prod (noiseLaw n)).map fun q => (q.1, a q.1 + q.2)

/-- The capacity (nats for each complex channel use) of the operator `K` with mean squared input
norm at most `P`: the supremum of the mutual information over all finite orthonormal families of
output modes and all input laws. -/
def capacity {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (K : E →L[ℂ] F) (P : ℝ) : ℝ≥0∞ :=
  letI : MeasurableSpace E := borel E
  ⨆ (n : ℕ) (g : Fin n → F) (_ : Orthonormal ℂ g) (π : Measure E) (_ : IsProbabilityMeasure π)
    (_ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal P),
    mutualInfo (channelLaw π fun x i => ⟪g i, K x⟫_ℂ)

/-- The three asymptotic laws of Theorems 1 and 2 with multiplicity `p` and distance `h`: all
singular numbers are positive, `-ln s_n / √n → h / √p`, `N(t) / t² → p / h²` and
`C(P) / (ln P)³ → p / (12 h²)`. -/
def HasSlope {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (K : E →L[ℂ] F) (p : ℕ) (h : ℝ) : Prop :=
  (∀ n, 0 < snum K n) ∧
  Tendsto (fun n : ℕ => -Real.log (snum K n) / √((n : ℝ) + 1)) atTop (𝓝 (h / √(p : ℝ))) ∧
  Tendsto (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (p / h ^ 2))) ∧
  Tendsto (fun P : ℝ => capacity K P / ENNReal.ofReal (Real.log P ^ 3)) atTop
      (𝓝 (ENNReal.ofReal (p / (12 * h ^ 2))))

/-- The inversive distance of two spheres of radii `a`, `b` with center distance `d`. -/
def inversiveDist (a b d : ℝ) : ℝ := Real.arcosh ((d ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b))

/-! ## Space, surface measures, kernels -/

/-- Euclidean three-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Complex vectors with three components. -/
abbrev Vec3 : Type := EuclideanSpace ℂ (Fin 3)

/-- The area measure of the sphere with center `c` and radius `r`. -/
def sphereArea (c : Space3) (r : ℝ) : Measure Space3 :=
  ENNReal.ofReal (r ^ 2) •
    (volume : Measure Space3).toSphere.map fun θ : Metric.sphere (0 : Space3) 1 => c + r •
        (θ : Space3)

/-- The area measure divided by the total area. -/
def sphereMean (c : Space3) (r : ℝ) : Measure Space3 := (sphereArea c r Set.univ)⁻¹ • sphereArea c r

/-- The outgoing scalar kernel `e^{ik|z|} / |z|`. -/
def outgoing (k : ℝ) (z : Space3) : ℂ := cexp (I * k * ‖z‖) / ‖z‖

/-- The outgoing scalar Green function `e^{ik|z|} / (4π|z|)`. -/
def green (k : ℝ) (z : Space3) : ℂ := outgoing k z / (4 * Real.pi)

/-- The matrix of second derivatives of a function on space. -/
def hessian (g : Space3 → ℂ) (z : Space3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun z' => fderiv ℝ g z' (EuclideanSpace.single j 1)) z
      (EuclideanSpace.single i 1)

/-- The kernel of the electric dyadic Green operator `(I + k⁻² ∇∇·) G` away from the source point,
for `k ≠ 0`. -/
def dyadic (k : ℝ) (z : Space3) : Matrix (Fin 3) (Fin 3) ℂ :=
  green k z • (1 : Matrix (Fin 3) (Fin 3) ℂ) + ((k : ℂ) ^ 2)⁻¹ • hessian (green k) z

/-- `T` is the integral operator with the scalar kernel `κ (x - y)`. -/
def HasScalarKernel {μ ν : Measure Space3} (κ : Space3 → ℂ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ f : Lp ℂ 2 μ, T f =ᵐ[ν] fun x => ∫ y, κ (x - y) * f y ∂μ

/-- `T` is the integral operator with the matrix kernel `κ (x - y)`. -/
def HasMatrixKernel {μ ν : Measure Space3} (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν) : Prop :=
  ∀ f : Lp Vec3 2 μ, T f =ᵐ[ν] fun x => ∫ y, WithLp.toLp 2 ((κ (x - y)).mulVec (f y)) ∂μ

open Classical in
/-- The bounded integral operator with the scalar kernel `κ (x - y)`, if there is one. -/
def scalarOp (κ : Space3 → ℂ) (μ ν : Measure Space3) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  if h : ∃ T, HasScalarKernel (μ := μ) (ν := ν) κ T then h.choose else 0

open Classical in
/-- The bounded integral operator with the matrix kernel `κ (x - y)`, if there is one. -/
def matrixOp (κ : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (μ ν : Measure Space3) :
    Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν :=
  if h : ∃ T, HasMatrixKernel (μ := μ) (ν := ν) κ T then h.choose else 0

/-- The electric dyadic Green operator from currents on `μ` to fields on `ν`, for sources and
receivers that do not touch. -/
def maxwellOp (k : ℝ) (μ ν : Measure Space3) : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 ν :=
  matrixOp (dyadic k) μ ν

/-- Volume measure of the solid ball. -/
def ballVol (c : Space3) (r : ℝ) : Measure Space3 := volume.restrict (Metric.closedBall c r)

/-- The square-integrable tangential fields on the sphere with center `c` and radius `r`. -/
def tangential (c : Space3) (r : ℝ) : Submodule ℂ (Lp Vec3 2 (sphereArea c r)) where
  carrier := {f | ∀ᵐ x ∂sphereArea c r, ∑ i, ((x i - c i : ℝ) : ℂ) * f x i = 0}
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3
    rw [h3]
    simp only [Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero Vec3 2 (sphereArea c r)] with x hx
    rw [hx]
    simp
  smul_mem' := by
    intro z f hf
    filter_upwards [hf, Lp.coeFn_smul z f] with x h1 h2
    rw [h2]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ = z * ∑ i, ((x i - c i : ℝ) : ℂ) * f x i := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = 0 := by rw [h1, mul_zero]

/-! ## The operator of a body on itself -/

/-- The square-integrable fields that are limits of gradients of smooth functions with compact
support. -/
def gradientFields : Submodule ℂ (Lp Vec3 2 (volume : Measure Space3)) :=
  (Submodule.span ℂ {f : Lp Vec3 2 (volume : Measure Space3) | ∃ φ : Space3 → ℂ, ContDiff ℝ
      (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
    f =ᵐ[volume] fun x => WithLp.toLp 2 fun i => fderiv ℝ φ x
        (EuclideanSpace.single i 1)}).topologicalClosure

/-- Restriction of a field on space to the set `C`. -/
def restrictField (C : Set Space3) :
    Lp Vec3 2 (volume : Measure Space3) →L[ℂ] Lp Vec3 2 (volume.restrict C) :=
  LpToLpRestrictCLM Space3 Vec3 ℂ volume 2 C

/-- The part of the kernel `(I + k⁻² ∇∇·) G` that is locally integrable: `G I + k⁻² ∇∇ (G - G₀)`,
with the static function `G₀ = 1 / (4π|z|)` and `k ≠ 0`. -/
def dyadicRegular (k : ℝ) (z : Space3) : Matrix (Fin 3) (Fin 3) ℂ :=
  green k z • (1 : Matrix (Fin 3) (Fin 3) ℂ) + ((k : ℂ) ^ 2)⁻¹ • hessian
      (fun z' => green k z' - green 0 z') z

/-- The outgoing electric Green operator of a bounded body `C` on itself, with its contact term. The
static part `∇∇· (G₀ * J)` has the Fourier multiplier `-ξ ξᵀ / |ξ|²`, which is minus the orthogonal
projection onto the gradient fields. -/
def selfOp (k : ℝ) (C : Set Space3) :
    Lp Vec3 2 (volume.restrict C) →L[ℂ] Lp Vec3 2 (volume.restrict C) :=
  haveI : gradientFields.HasOrthogonalProjection := by
    haveI : CompleteSpace gradientFields := (Submodule.isClosed_topologicalClosure
        _).completeSpace_coe
    infer_instance
  matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C) -
    ((k : ℂ) ^ 2)⁻¹ • (restrictField C ∘L gradientFields.starProjection ∘L
        ContinuousLinearMap.adjoint (restrictField C))

/-- The bilinear product `∫ f · g`, without complex conjugation. -/
def bilin {μ : Measure Space3} (f g : Lp Vec3 2 μ) : ℂ := ∫ x, ∑ i, f x i * g x i ∂μ

/-- Reciprocity: `T` equals its transpose, without complex conjugation. -/
def IsReciprocal {μ : Measure Space3} (T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) : Prop :=
  ∀ f g, bilin (T f) g = bilin f (T g)

/-- Coercive dissipation: `Im ⟨f, χ f⟩ ≥ η ‖f‖²`. -/
def IsDissipative {μ : Measure Space3} (η : ℝ) (χ : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) : Prop :=
  ∀ f, η * ‖f‖ ^ 2 ≤ (⟪f, χ f⟫_ℂ).im

/-- `T` is the response of the material `χ` with the self-operator `S`: the current `j` solves
`j = χ (e + S j)` exactly when `j = T e`. -/
def IsResponse {μ : Measure Space3} (χ S T : Lp Vec3 2 μ →L[ℂ] Lp Vec3 2 μ) : Prop :=
  ∀ e j, j = χ (e + S j) ↔ j = T e

/-! ## The channel of positive sources (Theorem 6) -/

/-- `r` independent real Gaussian variables of standard deviation `σ`. -/
def realNoise (r : ℕ) (σ : ℝ) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (σ ^ 2))

/-- The joint law of the input `x` and of the output `a x + z` with independent noise. -/
def realChannelLaw {X : Type*} [MeasurableSpace X] {r : ℕ} (π : Measure X) (a : X → Fin r → ℝ)
    (σ : ℝ) :
    Measure (X × (Fin r → ℝ)) :=
  (π.prod (realNoise r σ)).map fun q => (q.1, a q.1 + q.2)

/-- Nonnegative mass distributions on the closed ball with center `c` and radius `a`, total mass
`M`, center of mass `c`. -/
def IsMassSymbol (c : Space3) (a M : ℝ) (μ : Measure Space3) : Prop :=
  μ (Metric.closedBall c a)ᶜ = 0 ∧ μ Set.univ = ENNReal.ofReal M ∧ ∫ y, (y - c) ∂μ = 0

/-- As before, with a volume density at most `B`. -/
def IsCappedSymbol (c : Space3) (a M B : ℝ) (μ : Measure Space3) : Prop :=
  IsMassSymbol c a M μ ∧ μ ≤ ENNReal.ofReal B • volume

/-- The outward normal component at `x` of the Newtonian acceleration of the mass distribution `μ`,
on the sphere with center `c` and radius `b`. -/
def normalAcceleration (c : Space3) (b : ℝ) (μ : Measure Space3) (x : Space3) : ℝ :=
  ∫ y, ⟪y - x, b⁻¹ • (x - c)⟫_ℝ / ‖y - x‖ ^ 3 ∂μ

/-- The capacity (nats for each use) of the best array of at most `r` orthonormal weightings of the
normal acceleration on the receiving sphere, noise of standard deviation `σ` in each reading, input
laws carried by the symbols in `Adm`. -/
def gravityCapacity (Adm : Measure Space3 → Prop) (c : Space3) (b σ : ℝ) (r : ℕ∞) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : (n : ℕ∞) ≤ r) (f : Fin n → Lp ℝ 2 (sphereArea c b)) (_ : Orthonormal ℝ f)
    (π : Measure (Measure Space3)) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ μ ∂π, Adm μ),
    mutualInfo (realChannelLaw π
      (fun μ i => ∫ x, f i x * normalAcceleration c b μ x ∂sphereArea c b) σ)

end MaxwellCapacity

namespace MaxwellCapacity

/-! ## The statements, with the notions of Theorems 3 to 6 -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-- **Theorem 1.** Scalar kernel `e^{ik|x-y|} / |x-y|` between the spheres of two disjoint closed
balls of positive radii, any `k ≥ 0`. A constant factor `z ≠ 0` and other positive multiples `α`,
`β` of the normalized surface measures change nothing. Exchanging source and receiver is the same
theorem with the two spheres exchanged. -/
theorem theorem1 (k : ℝ) (hk : 0 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3)
    (hd : a + b < dist ca cb) (z : ℂ) (hz : z ≠ 0) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    let μ := ENNReal.ofReal α • sphereMean ca a
    let ν := ENNReal.ofReal β • sphereMean cb b
    let K := scalarOp (fun x => z * outgoing k x) μ ν
    let h := inversiveDist a b (dist ca cb)
    0 < h ∧ HasScalarKernel (fun x => z * outgoing k x) K ∧ (∀ n, 0 < snum K n) ∧
      Tendsto (fun n : ℕ => -Real.log (snum K n) / √((n : ℝ) + 1)) atTop (𝓝 h) ∧
      Tendsto (fun t : ℝ => countAbove (snum K) t / ENNReal.ofReal (t ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (1 / h ^ 2))) := by sorry

/-- For `k > 0` and bounded measurable sets at positive distance `maxwellOp` is the integral
operator with the kernel `dyadic k`, so the fallback in its definition is never used below. The same
holds for the scalar kernel. -/
theorem hasKernels_of_apart (k : ℝ) (hk : 0 < k) (A B : Set Space3) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA' : Bornology.IsBounded A) (hB' : Bornology.IsBounded B)
    (hAB : ∃ ρ > 0, ∀ x ∈ A, ∀ y ∈ B, ρ ≤ dist x y) :
    HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict A) (volume.restrict B)) ∧
      HasScalarKernel (green k) (scalarOp (green k) (volume.restrict A) (volume.restrict B))
    := by sorry

/-- For a bounded operator between complex Hilbert spaces and a power `P > 0` the capacity is given
by the usual formula: the supremum of `∑ ln (1 + P_i s_i²)` over all ways to divide the power `P`.
-/
theorem capacity_eq_power_allocation {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : E →L[ℂ] F) (P : ℝ) (hP : 0 < P) :
    capacity K P = ⨆ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i ≤ P),
      ENNReal.ofReal (∑ i, Real.log (1 + p i * snum K i ^ 2)) := by sorry

/-- The spaces of tangential fields are closed, so the orthogonal projections in Theorem 2 exist. -/
instance hasOrthogonalProjection_tangential (c : Space3) (r : ℝ) :
    (tangential c r).HasOrthogonalProjection := by sorry

/-- **Theorem 2.** The electric dyadic Green operator between two disjoint closed balls of radii
`a, b > 0`, for `k > 0`: volume currents and fields, full surface currents and fields, tangential
currents and fields, and both mixed cases have the slope with `p = 2`. The scalar Green function on
the solid balls has `p = 1`. -/
theorem theorem2 (k : ℝ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ca cb : Space3)
    (hd : a + b < dist ca cb) :
    let h := inversiveDist a b (dist ca cb)
    let V := maxwellOp k (ballVol ca a) (ballVol cb b)
    let F := maxwellOp k (sphereArea ca a) (sphereArea cb b)
    let G := scalarOp (green k) (ballVol ca a) (ballVol cb b)
    0 < h ∧ HasMatrixKernel (dyadic k) V ∧ HasMatrixKernel (dyadic k) F ∧
      HasScalarKernel (green k) G ∧
      HasSlope V 2 h ∧ HasSlope F 2 h ∧
      HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L F ∘L (tangential ca a).subtypeL) 2 h ∧
      HasSlope ((tangential cb b).orthogonalProjectionOnto ∘L F) 2 h ∧
      HasSlope (F ∘L (tangential ca a).subtypeL) 2 h ∧
      HasSlope G 1 h := by sorry

/-- The matrix `f''(0) + q''(0)` of second derivatives at the contact point. -/
def contactHessian (f q : EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    iteratedFDeriv ℝ 2 f 0 ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
    iteratedFDeriv ℝ 2 q 0 ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The two bodies of Theorem 3: bounded, measurable, on two sides of the plane `x₃ = 0`, closures
meeting only at the origin, near the origin bounded by the graphs of `-f` and `q`. Here `f` and `q`
are nonnegative functions of class `C²` on the whole plane that are `0` at the origin. That they are
given on the whole plane is no loss: a function that is given near `0` only can be multiplied by a
smooth cutoff. -/
structure IsContactPair (A B : Set Space3) (f q : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  measurable_left : MeasurableSet A
  measurable_right : MeasurableSet B
  bounded_left : Bornology.IsBounded A
  bounded_right : Bornology.IsBounded B
  below : ∀ x ∈ A, x 2 ≤ 0
  above : ∀ x ∈ B, 0 ≤ x 2
  contact : closure A ∩ closure B = {0}
  smooth_left : ContDiff ℝ 2 f
  smooth_right : ContDiff ℝ 2 q
  nonneg_left : ∀ x, 0 ≤ f x
  nonneg_right : ∀ x, 0 ≤ q x
  zero_left : f 0 = 0
  zero_right : q 0 = 0
  graphs : ∃ U : Set Space3, IsOpen U ∧ 0 ∈ U ∧
    (∀ x ∈ U, x ∈ A ↔ x 2 ≤ -f !₂[x 0, x 1]) ∧ (∀ x ∈ U, x ∈ B ↔ q !₂[x 0, x 1] ≤ x 2)

/-- The body `B` moved up by the gap `g`. -/
def raised (B : Set Space3) (g : ℝ) : Set Space3 :=
  (fun x : Space3 => x + g • EuclideanSpace.single 2 1) '' B

/-- The four iterated limits of Theorem 3 for a family of operators indexed by the gap. -/
def HasContactLimits {E : Type*} {F : ℝ → Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [∀ g, NormedAddCommGroup (F g)] [∀ g, InnerProductSpace ℂ (F g)] (K : ∀ g, E →L[ℂ] F g)
    (p : ℕ) (Δ : ℝ) : Prop :=
  Tendsto (fun g => ENNReal.ofReal g *
      limsup (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop)
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √Δ)))) ∧
  Tendsto (fun g => ENNReal.ofReal g *
      liminf (fun t : ℝ => countAbove (snum (K g)) t / ENNReal.ofReal (t ^ 2)) atTop)
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (2 * √Δ)))) ∧
  Tendsto (fun g => ENNReal.ofReal g *
      limsup (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop)
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (24 * √Δ)))) ∧
  Tendsto (fun g => ENNReal.ofReal g *
      liminf (fun P : ℝ => capacity (K g) P / ENNReal.ofReal (Real.log P ^ 3)) atTop)
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p / (24 * √Δ))))

/-- **Theorem 3.** Near contact only the determinant of the sum `H` of the second derivatives
counts. Let `k > 0`, let `A` and `B` be two bodies as in `IsContactPair`, and let `H` be positive
definite. If `B` is moved away by a gap `g > 0` that closes, then `g` times the upper and the lower
limit of `N(t)/t²` tend to `p / (2 √(det H))`, and `g` times those of `C(P)/(ln P)³` tend to
`p / (24 √(det H))`, with `p = 2` for Maxwell and `p = 1` for the scalar Green function. -/
theorem theorem3 (k : ℝ) (hk : 0 < k) (A B : Set Space3) (f q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hAB : IsContactPair A B f q) (hH : (contactHessian f q).PosDef) :
    (∀ g > 0,
      HasMatrixKernel (dyadic k) (maxwellOp k (volume.restrict A) (volume.restrict (raised B g))) ∧
      HasScalarKernel (green k)
        (scalarOp (green k) (volume.restrict A) (volume.restrict (raised B g)))) ∧
    HasContactLimits (fun g => maxwellOp k (volume.restrict A) (volume.restrict (raised B g)))
      2 (contactHessian f q).det ∧
    HasContactLimits
      (fun g => scalarOp (green k) (volume.restrict A) (volume.restrict (raised B g)))
      1 (contactHessian f q).det := by sorry

/-- **Remark after Theorem 3, two balls** of radii `a, b > 0` at a gap `g > 0` that closes, for
`k > 0`: `g` times the upper limit of `N(t)/t²` tends to `a b / (a + b)`, that is
`p a b / (2 (a + b))` with `p = 2`. For the scalar kernel `p = 1`. -/
theorem remark_two_balls (k : ℝ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ca cb : ℝ → Space3) (hd : ∀ g > 0, dist (ca g) (cb g) = a + b + g) :
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ =>
        countAbove (snum (maxwellOp k (ballVol (ca g) a) (ballVol (cb g) b))) t /
          ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * (a * b) / (2 * (a + b))))) ∧
    Tendsto (fun g => ENNReal.ofReal g * limsup (fun t : ℝ =>
        countAbove (snum (scalarOp (green k) (ballVol (ca g) a) (ballVol (cb g) b))) t /
          ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a * b / (2 * (a + b))))) := by sorry

/-- The sum of the curvature matrices `diag (a₁, a₂)` and `diag (b₁, b₂)` after a rotation of the
second one by `θ`. -/
def rotatedSum (a₁ a₂ b₁ b₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a₁, a₂] +
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] * Matrix.diagonal ![b₁, b₂] *
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- **Remark after Theorem 3, orientation.** Let `a₁ > a₂ ≥ 0`, `b₁ > b₂ ≥ 0` and `a₂ + b₂ > 0`. The
coefficient `(det H)^(-1/2)` is largest exactly when the axes of larger curvature are aligned, that
is for `sin θ = 0`. -/
theorem remark_orientation (a₁ a₂ b₁ b₂ : ℝ) (ha : a₂ < a₁) (hb : b₂ < b₁) (ha₂ : 0 ≤ a₂)
    (hb₂ : 0 ≤ b₂) (h : 0 < a₂ + b₂) (θ : ℝ) :
    0 < (rotatedSum a₁ a₂ b₁ b₂ θ).det ∧
      1 / √(rotatedSum a₁ a₂ b₁ b₂ θ).det ≤ 1 / √(rotatedSum a₁ a₂ b₁ b₂ 0).det ∧
      (1 / √(rotatedSum a₁ a₂ b₁ b₂ θ).det = 1 / √(rotatedSum a₁ a₂ b₁ b₂ 0).det ↔
        Real.sin θ = 0) := by sorry

/-- The flat body over the square `[0, l)²` between the heights `u` and `v`. -/
def flatBody (l u v : ℝ) : Set Space3 :=
  {x | 0 ≤ x 0 ∧ x 0 < l ∧ 0 ≤ x 1 ∧ x 1 < l ∧ u ≤ x 2 ∧ x 2 ≤ v}

/-- **Remark after Theorem 3, flat parallel faces.** For `k > 0` and two flat bodies of thickness `D > 0` with
square faces of area `l²`, `l > 0`, the upper limit of `N(t)/t²` is at most `10⁶ l² / g²` for all sufficiently small
gaps `g > 0`. -/
theorem remark_flat_faces (k : ℝ) (hk : 0 < k) (l D : ℝ) (hl : 0 < l) (hD : 0 < D) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), limsup (fun t : ℝ =>
        countAbove (snum (maxwellOp k (volume.restrict (flatBody l (-D) 0))
          (volume.restrict (flatBody l g (g + D))))) t / ENNReal.ofReal (t ^ 2)) atTop ≤
      ENNReal.ofReal (1000000 * l ^ 2 / g ^ 2) := by sorry

/-- **Remark after Theorem 3, flat parallel faces, the other side.** For the same two bodies, with
`k, l, D > 0`, `g · N(t)/t²` tends to infinity as the gap closes, where the lower limit in `t` comes
first. At gap zero these faces meet in a square and not in one point, so the case of a singular sum of the
second derivatives with contact in one point is not treated. -/
theorem remark_flat_faces_unbounded (k : ℝ) (hk : 0 < k) (l D : ℝ) (hl : 0 < l) (hD : 0 < D) :
    Tendsto (fun g => ENNReal.ofReal g * liminf (fun t : ℝ =>
        countAbove (snum (maxwellOp k (volume.restrict (flatBody l (-D) 0))
          (volume.restrict (flatBody l g (g + D))))) t / ENNReal.ofReal (t ^ 2)) atTop)
      (𝓝[>] 0) (𝓝 ⊤) := by sorry

/-- **Lemma 5.1.** The self-operator of a bounded measurable body for `k > 0`: an explicit bound for
its norm, reciprocity and nonnegative radiated power. -/
theorem selfOp_properties (k : ℝ) (hk : 0 < k) (C : Set Space3) (hC : MeasurableSet C)
    (hb : Bornology.IsBounded C) :
    HasMatrixKernel (dyadicRegular k)
      (matrixOp (dyadicRegular k) (volume.restrict C) (volume.restrict C)) ∧
    ‖selfOp k C‖ ≤ 1 / k ^ 2 + 3 / 4 * Metric.diam C ^ 2 + 1 / 9 * k * Metric.diam C ^ 3 ∧
    IsReciprocal (selfOp k C) ∧ IsDissipative 0 (selfOp k C) := by sorry

/-- The vector potential `G * φ` of a smooth current. -/
def vectorPotential (k : ℝ) (φ : Space3 → Vec3) (x : Space3) : Vec3 := ∫ y, green k (x - y) • φ y

/-- The divergence of a complex vector field. -/
def divergence (u : Space3 → Vec3) (x : Space3) : ℂ :=
  ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i

/-- The gradient of a complex function. -/
def cgrad (q : Space3 → ℂ) (x : Space3) : Vec3 :=
  WithLp.toLp 2 fun i => fderiv ℝ q x (EuclideanSpace.single i 1)

/-- For `k > 0` and a bounded measurable body the self-operator is, on smooth currents with compact
support inside the body, the printed formula `S J = (I + k⁻² ∇∇·)(G * J)`, with its contact term. -/
theorem selfOp_eq_dyadic_operator (k : ℝ) (hk : 0 < k) (C : Set Space3) (hC : MeasurableSet C)
    (hb : Bornology.IsBounded C) (φ : Space3 → Vec3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (hsC : tsupport φ ⊆ interior C) (J : Lp Vec3 2 (volume.restrict C))
    (hJ : J =ᵐ[volume.restrict C] φ) :
    selfOp k C J =ᵐ[volume.restrict C] fun x =>
      vectorPotential k φ x + ((k : ℂ) ^ 2)⁻¹ • cgrad (divergence (vectorPotential k φ)) x
    := by sorry

/-- **Theorem 4, parts (1) and (2).** Three disjoint closed balls of positive radii, `k > 0`: `A`
sends, `B` receives, `C` is the relay. All limits are for `P → ∞`. For the scattered part alone the
upper limit of `C(P)/(ln P)³` is at most `c₁`, even if the response with `‖T‖ ≤ τ` may depend on
`P`. For the total field it is at most `c₀ + c₁`, for every bounded response `T`. One fixed strictly
passive reciprocal material, with a response as weak as prescribed, gives the limit `c₁` for the
scattered part and a lower limit of at least `max c₀ c₁` for the total field. -/
theorem theorem4 (k : ℝ) (hk : 0 < k) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cA cB cC : Space3) (hAB : a + b < dist cA cB) (hAC : a + c < dist cA cC)
    (hCB : c + b < dist cC cB) :
    let D := maxwellOp k (ballVol cA a) (ballVol cB b)
    let X := maxwellOp k (ballVol cA a) (ballVol cC c)
    let Y := maxwellOp k (ballVol cC c) (ballVol cB b)
    let S := selfOp k (Metric.closedBall cC c)
    let c₀ := 1 / (6 * inversiveDist a b (dist cA cB) ^ 2)
    let c₁ := 1 / (6 * (inversiveDist a c (dist cA cC) + inversiveDist c b (dist cC cB)) ^ 2)
    (∀ τ : ℝ, limsup (fun P : ℝ =>
        (⨆ (T) (_ : ‖T‖ ≤ τ), capacity (Y ∘L T ∘L X) P) / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal c₁) ∧
    (∀ T, limsup (fun P : ℝ =>
        capacity (D + Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (c₀ + c₁)) ∧
    ∀ τ > 0, ∃ χ T, ‖T‖ ≤ τ ∧ IsReciprocal χ ∧ (∃ η > 0, IsDissipative η χ) ∧ IsResponse χ S T ∧
      Tendsto (fun P : ℝ => capacity (Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop
        (𝓝 (ENNReal.ofReal c₁)) ∧
      ENNReal.ofReal (max c₀ c₁) ≤
        liminf (fun P : ℝ =>
          capacity (D + Y ∘L T ∘L X) P / ENNReal.ofReal (Real.log P ^ 3)) atTop := by sorry

/-- The point at height `s` on the third axis. -/
def axisPoint (s : ℝ) : Space3 := s • EuclideanSpace.single 2 1

/-- **Theorem 4, part (3).** Three unit balls in a row, both gaps `g > 0`, and `k > 0`: as `g` tends
to `0`, the direct distance tends to `arcosh 7` and the relay distances behave like `2 √g`. With one
strictly passive reciprocal relay material for each gap the capacity is at least `N` times the
direct one for all large `P`, for any factor `N`, as soon as the gap is smaller than `G N`. -/
theorem theorem4_collinear (k : ℝ) (hk : 0 < k) :
    Tendsto (fun g => inversiveDist 1 1 (4 + 2 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7)) ∧
    Tendsto (fun g => inversiveDist 1 1 (2 + g) / (2 * √g)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun g => (1 / (6 * (2 * inversiveDist 1 1 (2 + g)) ^ 2)) /
        (1 / (6 * inversiveDist 1 1 (4 + 2 * g) ^ 2)) * (16 * g)) (𝓝[>] 0) (𝓝 (Real.arcosh 7 ^ 2)) ∧
    ∃ G : ℝ → ℝ, (∀ N, 0 < G N) ∧ ∀ g : ℝ, 0 < g →
      let A := ballVol (axisPoint 0) 1
      let C := ballVol (axisPoint (2 + g)) 1
      let B := ballVol (axisPoint (4 + 2 * g)) 1
      ∃ (χ T : Lp Vec3 2 C →L[ℂ] Lp Vec3 2 C), IsReciprocal χ ∧ (∃ η > 0, IsDissipative η χ) ∧
        IsResponse χ (selfOp k (Metric.closedBall (axisPoint (2 + g)) 1)) T ∧
        ∀ N : ℝ, g < G N → ∀ᶠ P : ℝ in atTop, ENNReal.ofReal N * capacity (maxwellOp k A B) P ≤
          capacity (maxwellOp k A B + maxwellOp k C B ∘L T ∘L maxwellOp k A C) P := by sorry

/-- Transfer of fields between two sets: extend by zero from `A` to space, then restrict to `B`. -/
def transfer (A B : Set Space3) :
    Lp Vec3 2 (volume.restrict A) →L[ℂ] Lp Vec3 2 (volume.restrict B) :=
  restrictField B ∘L ContinuousLinearMap.adjoint (restrictField A)

/-- A finite system of relay balls with positive radii and with disjoint closed balls, and their
materials. The response `χ i` acts inside the ball `i` only. -/
structure RelaySystem (M : ℕ) where
  center : Fin M → Space3
  radius : Fin M → ℝ
  radius_pos : ∀ i, 0 < radius i
  disjoint : ∀ i j, i ≠ j → radius i + radius j < dist (center i) (center j)
  χ : ∀ i, Lp Vec3 2 (ballVol (center i) (radius i)) →L[ℂ] Lp Vec3 2 (ballVol (center i) (radius i))

namespace RelaySystem

variable (k : ℝ) {M : ℕ} (N : RelaySystem M)

/-- The closed ball number `i`. -/
def ball (i : Fin M) : Set Space3 := Metric.closedBall (N.center i) (N.radius i)

/-- The union of the relay balls in the set `s`. -/
def region (s : Finset (Fin M)) : Set Space3 := ⋃ i ∈ s, N.ball i

/-- The material response of the balls in `s`, without coupling between different balls. -/
def material (s : Finset (Fin M)) :
    Lp Vec3 2 (volume.restrict (N.region s)) →L[ℂ] Lp Vec3 2 (volume.restrict (N.region s)) :=
  ∑ i ∈ s, transfer (N.ball i) (N.region s) ∘L N.χ i ∘L transfer (N.region s) (N.ball i)

/-- `Q_s = χ_s⁻¹ - G_ss`, with all mutual reflections of the balls in `s`. -/
def scattering (s : Finset (Fin M)) :
    Lp Vec3 2 (volume.restrict (N.region s)) →L[ℂ] Lp Vec3 2 (volume.restrict (N.region s)) :=
  Ring.inverse (N.material s) - selfOp k (N.region s)

/-- The total field at `B` of currents in `A`: the direct field and the field of the currents
induced in all relays. -/
def total (A B : Measure Space3) : Lp Vec3 2 A →L[ℂ] Lp Vec3 2 B :=
  maxwellOp k A B + maxwellOp k (volume.restrict (N.region Finset.univ)) B ∘L
    Ring.inverse (N.scattering k Finset.univ) ∘L
    maxwellOp k A (volume.restrict (N.region Finset.univ))

/-- The sum of the inversive distances along a chain of balls, given by centers and radii. -/
def chainLength : List (Space3 × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: l => inversiveDist p.2 q.2 (dist p.1 q.1) + chainLength (q :: l)

/-- The length `H(π)` of the path from the ball `A` through the relays in the list `l` to the ball
`B`. -/
def pathLength (A B : Space3 × ℝ) (l : List (Fin M)) : ℝ :=
  chainLength (A :: l.map (fun i => (N.center i, N.radius i)) ++ [B])

end RelaySystem

/-- **Theorem 5, part (1).** Let `k > 0`. Every nonempty subsystem of relays with bounded strictly
passive materials (one `η > 0` for all) in disjoint closed balls is well posed, with an explicit
bound and no smallness, and the inverse is the response of the subsystem with all mutual
reflections. -/
theorem theorem5_wellposed (k : ℝ) (hk : 0 < k) {M : ℕ} (N : RelaySystem M) (M₀ η : ℝ)
    (hη : 0 < η) (hM : ∀ i, ‖N.χ i‖ ≤ M₀) (hdiss : ∀ i, IsDissipative η (N.χ i))
    (s : Finset (Fin M)) (hs : s.Nonempty) :
    IsUnit (N.material s) ∧ IsUnit (N.scattering k s) ∧
      ‖Ring.inverse (N.scattering k s)‖ ≤ M₀ ^ 2 / η ∧
      IsResponse (N.material s) (selfOp k (N.region s)) (Ring.inverse (N.scattering k s))
    := by sorry

/-- **Theorem 5, part (2), upper bound.** Let `k > 0`, and let the closed balls of the sender, of
the receiver and of the `M ≥ 1` relays have positive radii and be pairwise disjoint. For all bounded
strictly passive materials (one `η > 0` for all) the upper limit of `C(P)/(ln P)³` is at most the
sum of `1 / (6 H(π)²)` over the simple paths `π`, and at most the sum over the paths with at least
one relay if the direct field is subtracted. -/
theorem theorem5_upper (k : ℝ) (hk : 0 < k) {M : ℕ} (hM : 1 ≤ M) (N : RelaySystem M) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (cA cB : Space3) (hAB : a + b < dist cA cB)
    (hA : ∀ i, a + N.radius i < dist cA (N.center i))
    (hB : ∀ i, N.radius i + b < dist (N.center i) cB) (η : ℝ) (hη : 0 < η)
    (hdiss : ∀ i, IsDissipative η (N.χ i)) :
    let F := N.total k (ballVol cA a) (ballVol cB b)
    let G := maxwellOp k (ballVol cA a) (ballVol cB b)
    limsup (fun P : ℝ => capacity F P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (∑ l : {l : List (Fin M) // l.Nodup},
        1 / (6 * N.pathLength (cA, a) (cB, b) l.1 ^ 2)) ∧
    limsup (fun P : ℝ => capacity (F - G) P / ENNReal.ofReal (Real.log P ^ 3)) atTop ≤
      ENNReal.ofReal (∑ l : {l : List (Fin M) // l.Nodup}, if l.1 = [] then 0 else
        1 / (6 * N.pathLength (cA, a) (cB, b) l.1 ^ 2)) := by sorry

/-- **Theorem 5, part (2), lower bound.** Let `k > 0`, and let the closed balls of the sender, of
the receiver and of the `M ≥ 1` relays have positive radii and be pairwise disjoint. One fixed
family of strictly passive reciprocal materials, as weak as prescribed, brings the lower limit of
`C(P)/(ln P)³` at least to the value `1 / (6 H(π)²)` of the best simple path `π`, and at the same
time without the direct field at least to that of the best path with at least one relay. -/
theorem theorem5_lower (k : ℝ) (hk : 0 < k) {M : ℕ} (hM : 1 ≤ M) (N₀ : RelaySystem M) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (cA cB : Space3) (hAB : a + b < dist cA cB)
    (hA : ∀ i, a + N₀.radius i < dist cA (N₀.center i))
    (hB : ∀ i, N₀.radius i + b < dist (N₀.center i) cB) (τ : ℝ) (hτ : 0 < τ) :
    ∃ χ : ∀ i, Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)) →L[ℂ]
        Lp Vec3 2 (ballVol (N₀.center i) (N₀.radius i)),
      let N : RelaySystem M := { N₀ with χ := χ }
      let F := N.total k (ballVol cA a) (ballVol cB b)
      let G := maxwellOp k (ballVol cA a) (ballVol cB b)
      (∀ i, ‖χ i‖ ≤ τ ∧ IsReciprocal (χ i)) ∧ (∃ η > 0, ∀ i, IsDissipative η (χ i)) ∧
      (∀ l : List (Fin M), l.Nodup → ENNReal.ofReal (1 / (6 * N.pathLength (cA, a) (cB, b) l ^ 2)) ≤
        liminf (fun P : ℝ => capacity F P / ENNReal.ofReal (Real.log P ^ 3)) atTop) ∧
      (∀ l : List (Fin M), l.Nodup → l ≠ [] →
        ENNReal.ofReal (1 / (6 * N.pathLength (cA, a) (cB, b) l ^ 2)) ≤
        liminf (fun P : ℝ => capacity (F - G) P / ENNReal.ofReal (Real.log P ^ 3)) atTop)
    := by sorry

/-! ## Positive sources (Theorem 6 and Proposition 6.1) -/

/-- The sum of `[L - h l_j - κ ln L]₊` over the first `r` indices `j = 0, 1, 2, …`. The degree `l_j`
is `⌊√j⌋`, so the degree `l` occurs `2 l + 1` times. -/
def degreeSum (h κ L : ℝ) (r : ℕ∞) : ℝ :=
  ∑' j : ℕ, if (j : ℕ∞) < r then max 0 (L - h * (Nat.sqrt j : ℝ) - κ * Real.log L) else 0

/-- The conclusions of Theorem 6 for a capacity `C σ r` with penalty `κ`: the formula with an error
`O(L²)` uniform in `r`, its two leading terms for `r = ∞`, and the captured fraction. -/
def HasGravityLaw (C : ℝ → ℕ∞ → ℝ≥0∞) (h κ : ℝ) : Prop :=
  (∃ E L₀ : ℝ, ∀ σ : ℝ, 0 < σ → L₀ ≤ Real.log (1 / σ) → ∀ r : ℕ∞, C σ r ≠ ∞ ∧
    |(C σ r).toReal - degreeSum h κ (Real.log (1 / σ)) r| ≤ E * Real.log (1 / σ) ^ 2) ∧
  (∃ E L₀ : ℝ, ∀ σ : ℝ, 0 < σ → L₀ ≤ Real.log (1 / σ) →
    |(C σ ⊤).toReal - (Real.log (1 / σ) ^ 3 / (3 * h ^ 2) -
      κ * Real.log (1 / σ) ^ 2 * Real.log (Real.log (1 / σ)) / h ^ 2)| ≤ E * Real.log (1 / σ) ^ 2) ∧
  ∀ (r : ℝ → ℕ∞) (t : ℝ),
    Tendsto (fun σ : ℝ =>
      (min 1 ((r σ : ℝ≥0∞) * ENNReal.ofReal (h ^ 2 / Real.log (1 / σ) ^ 2))).toReal)
      (𝓝[>] 0) (𝓝 t) →
    Tendsto (fun σ : ℝ => (C σ (r σ)).toReal / (C σ ⊤).toReal)
      (𝓝[>] 0) (𝓝 (3 * t - 2 * t ^ (3 / 2 : ℝ)))

/-- **Theorem 6.** Newtonian gravity: nonnegative mass of fixed total `M > 0` in one closed ball,
with the center of mass at the center of the ball, and the best array of at most `r` orthonormal
weightings of the normal acceleration on the sphere of a second, disjoint closed ball, both of
positive radius, with independent Gaussian noise. General masses have `κ = 1`. Densities below a
bound `B` have `κ = 2`, for every `B` above the mean density. The gravitational constant is `1`:
another scale changes `L` by a constant, which is inside `O(L²)`. -/
theorem theorem6 (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (ca cb : Space3)
    (hd : a + b < dist ca cb) :
    HasGravityLaw (fun σ r => gravityCapacity (IsMassSymbol ca a M) cb b σ r)
      (inversiveDist a b (dist ca cb)) 1 ∧
    ∀ B : ℝ, M / (volume (Metric.closedBall ca a)).toReal < B →
      HasGravityLaw (fun σ r => gravityCapacity (IsCappedSymbol ca a M B) cb b σ r)
        (inversiveDist a b (dist ca cb)) 2 := by sorry

/-- **Proposition 6.1.** With two symbols, `n` uses carry at most `n ln 2` nats, whatever the output
is, and this is attained by equally likely symbols that are read without noise. If `n₀` independent
Gaussian samples of variance `v > 0` separate two equally likely levels at distance `Δ`, the
information is at most `ln 2` and at most `½ ln (1 + n₀ Δ² / (4 v))` nats. Divide by `ln 2` for
bits. -/
theorem proposition6_1 :
    (∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (ρ : Measure ((Fin n → Bool) × Y))
      [IsProbabilityMeasure ρ], mutualInfo ρ ≤ ENNReal.ofReal (n * Real.log 2)) ∧
    (∀ n : ℕ, mutualInfo
        ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Bool))).map fun x => (x, x)) =
      ENNReal.ofReal (n * Real.log 2)) ∧
    ∀ (n₀ : ℕ) (v Δ y₀ : ℝ), 0 < v →
      mutualInfo (realChannelLaw (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        (fun (s : Bool) (_ : Fin n₀) => y₀ + if s then Δ else 0) (√v)) ≤
      ENNReal.ofReal (min (Real.log 2) (Real.log (1 + n₀ * Δ ^ 2 / (4 * v)) / 2)) := by sorry

/-- **Remark 3.2.** Equal spheres of radius `a > 0` at gap `g > 0`: `h = 2 √(g/a) (1 + O(g/a))`, and
the coefficient `p / h²` of the concentric bound, with `ln (1 + g/a)` in place of `h`, is larger by
a factor that behaves like `4a/g` as the gap closes. -/
theorem remark3_2 (a : ℝ) (ha : 0 < a) :
    (∀ g : ℝ, 0 < g → |inversiveDist a a (2 * a + g) / (2 * √(g / a)) - 1| ≤ g / a) ∧
    Tendsto (fun g => inversiveDist a a (2 * a + g) / (2 * √(g / a))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun g =>
      ((1 / Real.log (1 + g / a) ^ 2) / (1 / inversiveDist a a (2 * a + g) ^ 2)) / (4 * a / g))
      (𝓝[>] 0) (𝓝 1) := by sorry

end MaxwellCapacity
