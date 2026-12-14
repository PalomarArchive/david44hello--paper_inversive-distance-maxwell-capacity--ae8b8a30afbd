# One passive reciprocal relay under direct-path interference

See [the paper](https://doi.org/10.5281/zenodo.25162744), Sections 5.1 and 5.2, Theorem 4.

The [single comparison](RegistryChallenge.lean) proves the simultaneous determinant lower bounds for one fixed, strictly passive reciprocal susceptibility. The response T satisfies any prescribed positive norm ceiling. The hypotheses include a conjugation, a reciprocal self-interaction with nonnegative imaginary quadratic form, two orthonormal frames in each dimension, arbitrary second tests and arbitrary complex leg and direct matrices.

For all sufficiently large n the scattered and combined determinant moduli retain the leg product. The second combined test retains its direct determinant modulus. Each lower bound includes the factor (c/(n+1)¹⁵)ⁿ for some fixed c > 0. The [guide](WHAT_TO_READ.md) explains the proof and the 37 supporting declarations, including six conditional deductions. The full physical capacity theorem and its upper bounds are separate.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The proof and supporting library have none. The command audits the axiom dependencies of all 38 mapped declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
