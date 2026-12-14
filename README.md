# One passive reciprocal relay under direct-path interference

Can one fixed relay preserve transmission through two successive legs even when a direct signal interferes? Lean proves the **simultaneous determinant lower bounds** behind Theorem 4 of [the paper](https://doi.org/10.5281/zenodo.25162744).

Choose the entire sequence of tests first. At dimension n the two relay frames are orthonormal and may change freely with n. The two legs are arbitrary complex square matrices. So are the direct terms. The second family of tests uses arbitrary input and output vectors.

Given a complex Hilbert space with conjugation, a reciprocal self-interaction with nonnegative imaginary quadratic form and any positive response norm ceiling, the theorem constructs one strictly passive reciprocal susceptibility. Its response T respects that ceiling. The same T works for all sufficiently large n.

| Determinant modulus tested | Lower bound |
|---|---|
| Scattered transfer | aₙ times the product of the two leg determinant moduli |
| Scattered transfer plus the direct matrix | The same lower bound |
| Combined transfer in the second family | aₙ times the direct determinant modulus for that family |

Here aₙ = (c/(n+1)¹⁵)ⁿ with a fixed c > 0. For nonzero references the log-volume loss is at most O(n log n). The comparison allows nonlocal operators. The Maxwell singular-value asymptotics, capacity conversion and upper bounds are outside its scope.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide and supporting results](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
