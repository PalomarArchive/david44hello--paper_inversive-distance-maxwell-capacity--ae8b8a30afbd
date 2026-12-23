# Notes on scope

## Inputs

No theorem has a step of the paper or a theorem that the paper cites as a hypothesis. The project declares no axioms. The hypotheses of the compared theorems are the conditions of the paper: positive radii, disjoint closed balls, `k > 0` (in Theorem 1 `k ≥ 0`), the contact conditions of Theorem 3, bounded and strictly passive materials, positive mass, and a density bound above the mean density.

## Conventions

- `snum K n` counts from `0` and is `s_{n+1}` of the paper. `Real.log 0 = 0` in Lean, so Theorems 1 and 2 state that all singular numbers are positive.
- `N(t)` and all capacities are extended nonnegative numbers. The limits superior and inferior are taken there, so no value is filled in for an unbounded function.
- The inner product is conjugate linear in the first argument, as in the paper.
- `dyadic k` has the second derivatives of the Green function, computed with Lean's derivative. At the source point the kernel has no meaning, and it is never used there.
- `scalarOp`, `matrixOp` and `maxwellOp` are `0` if there is no bounded operator with the kernel. In every compared theorem there is one: Theorems 1, 2 and 3 say so, and `hasKernels_of_apart` covers the legs of Theorems 4 and 5 and the flat bodies.
- `Ring.inverse` in `RelaySystem.scattering` and `RelaySystem.total` is `0` for an operator without inverse. `theorem5_wellposed` proves that the inverses exist.
- In Theorem 6 the noise is real, elsewhere it is circular complex Gaussian with variance `1` in each mode. Capacities are in nats.
- The gravitational constant is `1`. Another unit changes `L = ln (1/σ)` by a constant, and this is part of the error `O(L²)`.
- `degreeSum` numbers the harmonics by one index `j = 0, 1, 2, …` with the degree `⌊√j⌋`, so that the degree `l` occurs `2l + 1` times.

## Theorem by theorem

- **Theorem 1.** The factor `z ≠ 0` and the positive multiples `α`, `β` of the normalized surface measures cover the last sentence of the theorem. Source and receiver can be exchanged, because the theorem holds for every such pair of spheres.
- **Theorem 2.** `HasSlope` has the three laws together: the slope of `ln s_n`, the count `N(t)`, and the capacity.
- **Theorem 3.** The functions `f` and `q` are defined on the whole plane. A function that is given near `0` only can be multiplied by a smooth cutoff, so this is no loss. That their first derivatives vanish at `0` follows from `f, q ≥ 0` and `f(0) = q(0) = 0`.
- **Theorem 4.** The upper bounds hold for every bounded operator `T` on the relay, passive or not. In the lower bounds one material `χ` is chosen before `P`.
- **Theorem 5.** The empty list stands for the direct path. Without the direct field it is left out of the sum and of the maximum.
- **Theorem 6.** The random symbol is a random measure, with the usual σ-algebra on measures. The number of readings may depend on `σ` in the limit of the captured fraction, and `r = ∞` is allowed.
- **Proposition 6.1.** The statement is in nats. Division by `ln 2` gives bits.

## Checks

The axiom report `AUDIT.md` lists the axioms of every declaration in `CLAIM_MAP.tsv`. `lake comparator` compares `RegistryChallenge.lean` with the library: all statements and definitions must agree, and the proofs are checked again by independent kernels.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
