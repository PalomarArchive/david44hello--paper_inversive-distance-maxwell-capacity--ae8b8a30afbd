# What to read

This guide explains what the Lean files prove about *Inversive Distance Governs 3D Maxwell Capacity, and Passive Relays Amplify It Arbitrarily* and where to look.

## The short version

1. The theorems are in the folder `MaxwellCapacity/Paper`: Theorems 1 to 6, Proposition 6.1, Lemma 5.1, Remark 3.2 and the remark after Theorem 3. All numbers are those of version 3 of the paper.
2. No step of the paper and no theorem that it cites is a hypothesis. Everything is proved from Mathlib with Lean's three standard axioms.
3. To trust the result you need to read `RegistryChallenge.lean`. This one file has every definition and the 20 compared statements, and it imports only Mathlib. Lean checks the rest. The definitions in the library are the same, in `Defs.lean`.

## The statements

All names are in the namespace `MaxwellCapacity`, and all of them are compared.

| Paper | Lean |
| --- | --- |
| Theorem 1 | `theorem1` |
| Theorem 2 | `theorem2`, `hasOrthogonalProjection_tangential` |
| Remark 3.2 | `remark3_2` |
| Theorem 3 | `theorem3` |
| Remark after Theorem 3 | `remark_two_balls`, `remark_orientation`, `remark_flat_faces`, `remark_flat_faces_unbounded` |
| Lemma 5.1 and the facts on the self-operator before it | `selfOp_properties`, `selfOp_eq_dyadic_operator` |
| Theorem 4, parts (1) and (2) | `theorem4` |
| Theorem 4, part (3) | `theorem4_collinear` |
| Theorem 5, part (1) | `theorem5_wellposed` |
| Theorem 5, part (2) | `theorem5_lower`, `theorem5_upper` |
| Theorem 6 | `theorem6` |
| Proposition 6.1 | `proposition6_1` |
| The definitions mean what the paper says | `hasKernels_of_apart`, `capacity_eq_power_allocation` |

`CLAIM_MAP.tsv` has one line for each of them, with its scope.

**Setting.** $k$ is the wave number: $k \ge 0$ in Theorem 1, and $k > 0$ in every other statement in which it occurs. All balls have positive radius, and different balls are disjoint as closed balls. Bodies are bounded and measurable. The power $P$, the total mass, the gaps and the variance of the noise are positive. A network has at least one relay, and strictly passive means one $\eta > 0$ for all relays. In Theorem 3 the sum of the second derivatives is positive definite.

## How to read the definitions

- **Singular numbers.** `snum K n` is the distance of $K$ to the operators of rank at most $n$. For compact operators these are the singular values with multiplicity. The count starts at $0$, so `snum K n` is $s_{n+1}$ of the paper. Theorems 1 and 2 also prove that all of them are positive, so that no logarithm of zero occurs.
- **Counting function.** `countAbove s t` is $N(t)$, an extended number. An infinite count is $\infty$ and not $0$.
- **Capacity.** `capacity K P` is the supremum of the mutual information over all finite orthonormal families of output modes and all input laws with $\mathbb{E}\lVert J\rVert^2 \le P$. The noise is circular complex Gaussian with variance $1$ in each mode, independent of the input and between the modes. `capacity_eq_power_allocation` proves for $P > 0$ that this is the usual formula, the supremum of $\sum_i \ln(1 + P_i s_i^2)$ over all ways to divide the power.
- **Operators.** `HasScalarKernel` and `HasMatrixKernel` say that an operator is the integral operator with a given kernel. `scalarOp` and `matrixOp` choose the bounded operator with this kernel and are $0$ if there is none. The theorems contain the proof that it exists, and `hasKernels_of_apart` proves it for all bounded measurable sets at positive distance and all $k > 0$.
- **Dyadic kernel.** `dyadic k` is $(I + k^{-2}\nabla\nabla\cdot)\,e^{ikr}/(4\pi r)$ away from the source.
- **Surface currents.** `sphereArea` is the area measure, `tangential` the closed space of tangential square-integrable fields.
- **The self-operator.** For the field of a body on itself the kernel is too singular for an integral. `selfOp` is the sum of an integral operator (`dyadicRegular`) and of $-k^{-2}$ times the orthogonal projection onto the gradient fields, restricted to the body. Minus this projection, extended by zero and restricted to the body, is the static part before the factor $k^{-2}$. It has the Fourier multiplier $-\xi\xi^T/\lvert\xi\rvert^2$ and contains the contact term. For $k > 0$ and a bounded measurable body `selfOp_eq_dyadic_operator` proves that this operator is the printed formula $(I + k^{-2}\nabla\nabla\cdot)(G * J)$ on smooth currents with compact support in the interior of the body.
- **Materials.** `IsReciprocal` is $\chi^T = \chi$ without complex conjugation. `IsDissipative η` is $\operatorname{Im}\langle f, \chi f\rangle \ge \eta\lVert f\rVert^2$. `IsResponse χ S T` says that $j = \chi(e + Sj)$ holds exactly for $j = Te$.
- **Networks.** In `RelaySystem` the closed balls are disjoint, and every material acts inside its own ball. `total` is the field of the network with all mutual reflections. A list of relays without repetition is a simple path, and `pathLength` is $H(\pi)$.
- **Bodies near contact.** `IsContactPair` has the conditions of Theorem 3 on the two bodies: bounded, measurable, on two sides of a plane, with closures that meet in one point, and near this point bounded by the graphs of two nonnegative $C^2$ functions. The theorem also asks that the sum of the second derivatives is positive definite. The limits are iterated: first $t \to \infty$ or $P \to \infty$, then $g \downarrow 0$.
- **Gravity.** A symbol is a measure on the closed ball with fixed total mass and with its center of mass at the center of the ball (`IsMassSymbol`), or also with a density below a bound $B$ (`IsCappedSymbol`). Theorem 6 holds for every $B$ above the mean density. `gravityCapacity` is a supremum over the readings and over the laws of the random symbol. The constant in $O(L^2)$ depends on the geometry, on $M$ and on $B$, and not on $r$ or $\sigma$ (`HasGravityLaw`).

## How the proofs are organized

| Part of the paper | Folders and files |
| --- | --- |
| Theorems 1 and 2 | `Waves`, `Harmonics`, `SingularNumbers`, `Capacity`, `Kernels` |
| Theorem 3 and its remark | `Contact` |
| Lemma 5.1 and the self-operator | `SelfOperator`, `Kernels`, `Paper/Lemma51`, `Paper/SelfOperatorFormula` |
| Theorems 4 and 5 | `Relays`, `Capacity/LogVolume`, `Capacity/CapSums` |
| Theorem 6 | `Gravity`, `Harmonics`, `Capacity/InfoCore`, `Capacity/InfoUpper`, `Capacity/CubeChannel` |

The ideas, in the order of the proofs:

1. **Plane waves.** The outgoing kernel is a superposition of plane waves $e^{w\cdot x}$ with complex wave vectors, $w \cdot w = -k^2$ (`Sommerfeld`, `DyadicWaves`). The part with bounded wave vectors has singular numbers that decay faster than any exponential of $\sqrt n$ (`TaylorRank`).
2. **Both spheres at once.** On a sphere the plane waves are expanded in solid harmonics. At $k = 0$ the matrix of a sphere of radius $a$ is a product of three factors (`OneSided`): an isometry that is the same for both spheres, a diagonal matrix with the entries $e^{-\theta_a l}$, and a second isometry. So the two diagonals together give $e^{-hl}$, because $h = \theta_a + \theta_b$. The case $k > 0$ changes the middle factor only a little (`Master`).
3. **Products of singular numbers.** Horn's inequality and determinants give bounds for $s_1 \cdots s_n$ from both sides, and these give the slope of $\ln s_n$ (`SNumHorn`, `JoinUpper`, `JoinLower`, `SlopeStructure`).
4. **Apertures.** A space of currents enters only through the amplitudes of the waves that it radiates (`IsAperture`). Balls, full surfaces and tangential surface currents have the same amplitudes up to small changes of the radius and finitely many dimensions, so one theorem covers all cases of Theorem 2 (`BallAperture`, `SphereAperture`, `SurfaceAperture`, `Tangential`, `SlopeOfApertures`).
5. **Capacity.** The mutual information is bounded from above with Gaussian output laws and from below with Gaussian inputs, and a sum over the singular numbers becomes an integral of $N(t)$ (`CapInfo`, `CapBounds`, `CapSlope`).
6. **Near contact.** For a limit along an ultrafilter the coefficient of $t^2$ is additive over separated blocks and subadditive in general (`UltraCount`, `FamilyRules`). The two bodies are cut into columns over a fine grid. A body and a pair of equal balls with the same $\det H$ have the same integral over the columns, and Theorem 2 gives the value for the balls (`GridSplit`, `ColumnTile`, `ContactCompare`).
7. **Relays.** The response of a network is a finite sum over simple chains (`PathExpansion`). For the lower bound the relays are added one after the other. Each new relay is a sum of small reciprocal operators with random phases, which keeps the determinants that were large before (`OneRelay`, `RelayChain`).
8. **Gravity.** In the coordinates of a Möbius map the signal of a mass distribution is diagonal with factors $e^{-hl}$ (`TwoCenter`, `MobMap`, `SignalOp`). For the upper bound the moments up to the degree $J$ have a net of $e^{O(J^2)}$ centers (`GravityNet`, `Maurey`, `GravityDensity`). For the lower bound a base distribution is changed in about $J^2$ cells (`GravityCells`, `Cells`).

## Differences from the paper

**Statements.** They agree with the paper. In a few places Lean says more, or makes a condition explicit:

- Theorem 4 (1) has the supremum over all responses with $\lVert T\rVert \le \tau$ inside the limit $P \to \infty$, so the best response may depend on $P$. The material that reaches $c_1$ can be chosen with $\lVert T\rVert \le \tau$, for every $\tau > 0$.
- Theorem 4 (3) also states the last sentence of the theorem: for every factor $N$ there is a gap below which the capacity is at least $N$ times the direct one, for all large $P$.
- Theorem 5 assumes $k > 0$ and $M \ge 1$, that all closed balls are disjoint, and one $\eta > 0$ with $\operatorname{Im}\chi_i \ge \eta$ for all relays. Part (1) is for every nonempty subsystem.
- Remark 3.2 has the explicit error $\lvert h/(2\sqrt{g/a}) - 1\rvert \le g/a$ for every $g > 0$. It compares the coefficients of the two bounds. The concentric bound of Kuang, Miller and Miller itself is not proved in Lean.
- For flat faces Lean has both sides: for all small gaps the upper limit of $N(t)/t^2$ is at most $10^6\,\ell^2/g^2$, and $g$ times the lower limit tends to $\infty$ as the gap closes. At gap zero these faces meet in a square and not in one point. The last words of the remark, that positive definiteness of $H$ cannot be dropped, are about contact in one point as well, and they are not a Lean statement.

**Proofs.** Several proofs take another way than the paper:

- Theorem 1 at $k = 0$ uses the factorization of point 2 and no Kelvin inversion, and for $k > 0$ no separate operators $T_a$ and $U_a$. The Sommerfeld factorization (Lemma 2.1) stands inside the proof and is not stated on its own.
- The recovery lemma (Lemma 3.1) is not in Lean. The proof of Theorem 2 does not need it.
- Theorem 3 is proved by comparison with two balls. The formula for two prisms in the proof of the paper is not in Lean.
- The limits of the capacity come from bounds on both sides by the singular numbers, not from the optimal division of the power.
- The lower bound of Theorem 6 does not use the inequality of Šidák. It changes a base distribution in small cells.

**Not formalized:** the numerical computations of Section 7, Conjecture 8.3 and the other open questions, the example with numbers in Remark 3.2, the explicit value $0.00425$ for the unit ball in Section 5.1, and the discussion.

## Sources of the library

The comparison of `snum` with the singular values of matrices rests on 12 files of the public library Tau Ceti (`MaxwellCapacity/TauCeti`). The rules for the Kullback–Leibler divergence in `MaxwellCapacity/External/KLTools.lean` are from <https://github.com/openai/math>. The divergence of two Gaussian laws follows a proof in the public library PaperLib. `../NOTICE` has the places and licenses.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
