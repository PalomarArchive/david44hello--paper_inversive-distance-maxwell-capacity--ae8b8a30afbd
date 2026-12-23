# Inversive Distance Governs 3D Maxwell Capacity, and Passive Relays Amplify It Arbitrarily

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25162744](https://doi.org/10.5281/zenodo.25162744)).

Currents in one ball radiate a field into a second ball. How fast do the singular values $`s_n`$ of this map decay, and how much information can it carry at high power? The paper answers this for scalar waves and for Maxwell's equations in three dimensions. For balls of radii $`a, b`$ at distance $`d`$ only one number counts, the inversive distance $`h = \operatorname{arccosh}\frac{d^2-a^2-b^2}{2ab}`$. The paper also treats bodies near contact, passive relays, and messages sent by the Newtonian field of a mass distribution.

Lean proves all six theorems of the paper, Proposition 6.1, and the remarks that the abstract uses, for the operators and channels of the paper. No step of the paper and no theorem that it cites is a hypothesis. All proofs use only Lean's three standard axioms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 20 statements. It imports Mathlib only. The library in `lean/MaxwellCapacity/` proves them, and `lean/RegistrySolution.lean` collects them.

**Setting.** $`k`$ is the wave number: $`k \ge 0`$ in Theorem 1, and $`k > 0`$ in every other statement in which it occurs. All balls have positive radius, and different balls are disjoint as closed balls. Bodies are bounded and measurable. The power $`P`$, the total mass, the gaps and the variance of the noise are positive. A network has at least one relay, and strictly passive means one $`\eta > 0`$ for all relays. In Theorem 3 the sum of the second derivatives is positive definite.

1. **Scalar waves** (Theorem 1). For the kernel $`e^{ik|x-y|}/|x-y|`$ between the spheres of two disjoint closed balls and any $`k \ge 0`$, $`-\ln s_n/\sqrt n \to h`$.
2. **Maxwell** (Theorem 2). Between two disjoint balls and for $`k > 0`$, $`-\ln s_n/\sqrt n \to h/\sqrt 2`$ for volume currents, surface currents, tangential surface currents and the two mixed cases. The capacity $`C(P)`$, with mean squared source norm at most $`P`$ and independent circular complex Gaussian noise of variance $`1`$ in orthonormal output modes, is asymptotic to $`(\ln P)^3/(6h^2)`$ nats. For scalar densities on the balls the limits are $`h`$ and $`(\ln P)^3/(12h^2)`$.
3. **Near contact** (Theorem 3). Two bounded measurable bodies on two sides of a plane touch in one point, and near it they are bounded by the graphs of two nonnegative $`C^2`$ functions. One of them is moved away by a small gap $`g`$. Then the upper and lower limits of $`N(t)/t^2`$, where $`N(t)`$ is the number of singular values above $`e^{-t}`$, and of $`C(P)/(\ln P)^3`$ behave like $`\frac{p}{2g\sqrt{\det H}}`$ and $`\frac{p}{24g\sqrt{\det H}}`$. Here $`H`$ is the sum of the second derivatives of the two functions at the contact point, which has to be positive definite, $`p = 2`$ for Maxwell and $`p = 1`$ for scalar densities. The limit $`t \to \infty`$ or $`P \to \infty`$ comes first.
4. **One passive relay** (Theorem 4). Without a relay the coefficient of $`(\ln P)^3`$ is $`c_0 = \frac{1}{6h_{AB}^2}`$. A third ball $`C`$, disjoint from the other two, with one fixed, strictly passive, reciprocal, nonlocal material brings the lower limit of $`C(P)/(\ln P)^3`$ to at least $`\max(c_0, c_1)`$, where $`c_1 = \frac{1}{6(h_{AC}+h_{CB})^2}`$, and with no bounded response the upper limit is above $`c_0 + c_1`$. For three unit balls in a row with equal gaps the capacity at all large $`P`$ is larger by any given factor than without the relay, if the gaps are small enough.
5. **Networks of relays** (Theorem 5). Take finitely many relay balls, at least one, disjoint from each other and from the other two balls, whose bounded materials satisfy $`\operatorname{Im}\chi_i \ge \eta`$ with one $`\eta > 0`$. With all mutual reflections the scattering problem is well posed, without a smallness condition, and the sum of $`\frac{1}{6H(\pi)^2}`$ over the simple paths $`\pi`$ is an upper bound for the upper limit of $`C(P)/(\ln P)^3`$. Here $`H(\pi)`$ is the sum of the inversive distances along $`\pi`$. One fixed choice of such materials, which are also reciprocal, brings the lower limit at least to the value of the best simple path.
6. **Gravity** (Theorem 6). The symbols are nonnegative masses in one ball with fixed total mass $`M > 0`$ and with the center of mass at the center of the ball. With the best array of at most $`r`$ orthonormal readings of the normal acceleration on the sphere of a second ball, and independent Gaussian noise of standard deviation $`\sigma`$ in each reading, the capacity is $`\sum_{j\le r}[L - hl_j - \kappa\ln L]_+ + O(L^2)`$ with $`L = \ln(1/\sigma)`$, uniformly in $`r`$. The $`l_j`$ are the degrees $`0, 1, 2, \dots`$, each degree $`l`$ listed $`2l+1`$ times, $`\kappa = 1`$ for general masses and $`\kappa = 2`$ for densities below a bound $`B > M/\operatorname{vol}(B_a)`$. If $`\min(1, rh^2/L^2) \to t`$, then $`r`$ readings capture the part $`3t - 2t^{3/2}`$ of the full capacity.

The reading guide in the [`lean` folder](lean/README.md) explains the definitions, the proofs and the differences from the paper. The numerical Section 7 of the paper and its open questions are not part of the formalization.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
