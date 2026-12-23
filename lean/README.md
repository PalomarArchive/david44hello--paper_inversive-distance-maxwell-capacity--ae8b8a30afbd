# Lean 4 formalization: Inversive Distance Governs 3D Maxwell Capacity, and Passive Relays Amplify It Arbitrarily

This folder proves the theorems of the paper as they are stated there.

- **Theorem 1** (singular values of scalar waves between two spheres): proved, for every real wave number `k ≥ 0`.
- **Theorem 2** (Maxwell, volume and surface currents, capacity): proved in all cases.
- **Theorem 3** (bodies near contact, with positive definite second derivatives): proved, for scalar densities and for Maxwell.
- **Theorem 4** (one passive relay): proved in all three parts.
- **Theorem 5** (networks of relays): proved in both parts.
- **Theorem 6** (gravity): proved, for general masses and for bounded densities.
- **Proposition 6.1** (two symbols), **Lemma 5.1** (a bound for the norm of the self-operator, reciprocity, radiated power), **Remark 3.2** (factor `4a/g`) and the **remark after Theorem 3** (two balls, best orientation, parallel square faces): proved. Not in Lean: the last words of that remark, that positive definiteness cannot be dropped.

No step of the paper and no theorem that it cites is a hypothesis. The hypotheses are the conditions of the theorems themselves. All proofs use only Lean's three standard axioms.

The one file with open proofs is `RegistryChallenge.lean`. It states the 20 compared theorems for an independent check with `lake comparator`. The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md). Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
