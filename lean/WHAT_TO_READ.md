# One passive reciprocal relay under direct-path interference

The [comparison](RegistryChallenge.lean) selects `PassiveRelay.simultaneous_transmission`. It formalizes the determinant construction in [Theorem 4](https://doi.org/10.5281/zenodo.25162744), including the final rotation that preserves the direct path. [Kuang, Miller and Miller, Section V](https://doi.org/10.1109/TAP.2025.3533263) discuss the underlying question about the effect of external scatterers on channel strengths.

## What the quantifiers mean

Fix a complex Hilbert space H, a conjugation K and a bounded linear self-interaction S with K S* K = S and Im⟨x,Sx⟩ ≥ 0. Choose any b > 0. For every n, provide two orthonormal n-frames u,v in H, arbitrary n-tuples p,q in H and complex n by n matrices X,Y,D,F. The frames may vary freely with n. Their existence in all dimensions requires an infinite-dimensional H.

**After the whole sequence has been specified**, a single reciprocal response T with ‖T‖ ≤ b and a single reciprocal susceptibility χ work for every sufficiently large n. The bound b applies to T. Strict passivity means Im⟨x,χx⟩ ≥ η‖x‖² for some η > 0 and all x. The equation j = χ(e + Sj) has the unique solution j = Te for every e.

Write M(u,v,T) for the matrix with entry ⟨vᵢ,T uⱼ⟩ and R = Y M(u,v,T) X. For a fixed c > 0 put aₙ = (c/(n+1)¹⁵)ⁿ. Lean proves all three bounds simultaneously.

```text
|det R|              ≥ aₙ |det Y| |det X|
|det(D + R)|         ≥ aₙ |det Y| |det X|
|det(F + M(p,q,T))|  ≥ aₙ |det F|
```

The first two tests use the relay legs. In the paper’s direct-path test, p is obtained by applying the first leg to the right singular vectors of the direct channel, and q by applying the adjoint of the second leg to its left singular vectors. This absorbs the leg operators into the two vector families. Their images need not be orthonormal.

When a reference determinant vanishes its bound is automatic. For nonzero references taking logarithms costs at most 15n log(n+1) − n log c, smaller in order than n raised to the power 3/2. The comparison stops at the displayed determinant inequalities. Computing the reference volumes for Maxwell fields and converting the resulting bounds into channel capacities are separate steps.

## How the proof obtains one relay

The [proof](RegistrySolution.lean) uses δₙ = 1/(n+1)³. The power 15 comes from five factors of δₙ per mode. No optimality of this exponent is claimed.

1. **Avoid small determinants.** For A + zB with |z| = 1 and invertible B, factoring out B leaves a characteristic polynomial. At distance at least δₙ from every root its modulus is at least δₙⁿ. The [arc estimate](MaxwellCapacity/Proofs/RelaysNetwork.lean) bounds the exceptional angular length by 4πnδₙ. This series converges. Taking adjoints and multiplying by the unit phase exchanges the roles of A and B in modulus. Borel–Cantelli therefore gives a common phase close to one that protects a leading coefficient in one family and a constant term in another.

2. **Build test operators without choosing principal bases.** For a unit phase z set wⱼ = vⱼ + z K uⱼ. Let Wₙ send x to the sum of ⟨K wⱼ,x⟩ wⱼ over j. This reciprocal operator has norm at most 4n. Its compression factors as (I + zD₀)(A₀ + zI), where D₀ has entries ⟨vᵢ,K uⱼ⟩ and A₀ has entries ⟨K vᵢ,uⱼ⟩. The phase argument applied to those two factors yields determinant modulus at least (δₙ²)ⁿ eventually. This accounts for two factors.

3. **Sum the operators.** Choose α small enough for the [passive ball](MaxwellCapacity/Proofs/RelaysCore.lean) and the prescribed ceiling. Scale Wₙ by cδₙ with 0 < c ≤ 1 so the sum of the norms is at most α/4. Give each term a unit phase and add the resulting norm-convergent series to iαI. Rotating coordinate n on the countable product of circles gives a determinant of the form in step 1. Haar invariance and Fubini bound the measure of each exceptional set. Borel–Cantelli selects one phase sequence for which every sufficiently large compression succeeds. Scaling and phase selection contribute the third and fourth factors.

4. **Preserve the direct term.** Rotate the whole response by one more phase within 1/8 of one. Step 1 protects the scattered term in the first combined family and the direct term in the second. This costs at most one more factor per mode. The rotated response stays within α/2 of iαI. The passive-ball result supplies χ and proves the scattering equivalence and strict dissipation.

## Supporting library and limits

The [claim map](CLAIM_MAP.tsv) uses the paper’s version 1.06 source lines. The [37 supporting declarations](MaxwellCapacity/Paper/Statements.lean) are separate from the one compared theorem. There are 24 direct results and a mixed result for Proposition 6.1. Lean proves its binary entropy maximum and centered signal-to-noise identity directly. The information ceiling uses the supplied entropy and Gaussian information bounds. Six consistency witnesses exhibit abstract instances of the [input structures](MaxwellCapacity/Defs/Inputs.lean). The other six declarations deduce consequences of those inputs.

| Supporting application | What is taken as given |
|---|---|
| Scalar Helmholtz | Static spectral estimates, a negligible remainder and singular-value comparisons |
| Vector Maxwell | Upper and lower counts for nearby radii |
| Near-contact apertures | Localized count envelopes and an integral squeeze on finite windows |
| Single relay | Leg and direct slopes, prefix inequalities, noise splitting and the perturbation and volume estimates in `h_log_vol_ball` |
| Multiple relays | Path comparison data, capacity splitting and a configuration with lower volume estimates |
| Newtonian gravity | A uniform capacity approximation by the finite or infinite scalar sum |

The new proof does not invoke these six structures. The separate capacity deduction still takes its stated inputs. The comparison gives no general capacity upper bound or realization by local isotropic media. In the supporting geometry, the concentric-to-Maxwell coefficient ratio is **asymptotic to 4a/g for equal radii a as g tends to zero from above**. The example h(1,1,5/2) = log 4 is exact.

## Checking the code

See [How to verify](README.md) and [the 38 probes](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent challenge contains a single placeholder. Use `lake comparator --paranoid` for extended statement comparison.

For proof replay, install the checkers, ripgrep and GNU time and run `bash scripts/kernel_replay.sh`. It reads the public, server and private parts of split modules. The declaration export covers safe names from the library and solution. Two generated recursion helpers for `dressedChain` and `pathInversiveLength.chainLen` are excluded from that export. They are in the native module replay scope.

Seven Lean 4.35.0 export checks passed. They used `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified`, bundled NanoDa and standalone NanoDa 0.4.32. The two NanoDa runs used the same configuration and each reported zero type-checking errors with a separate diagnostic while printing axioms. The script uses bundled NanoDa. For the seventh run, pass the generated `export.ndjson.nanoda.json` file to the separate 0.4.32 binary.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
