# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MaxwellCapacity.capacity_eq_power_allocation` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.hasKernels_of_apart` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.hasOrthogonalProjection_tangential` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.proposition6_1` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.remark3_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.remark_flat_faces` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.remark_flat_faces_unbounded` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.remark_orientation` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.remark_two_balls` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.selfOp_eq_dyadic_operator` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.selfOp_properties` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem4_collinear` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem5_lower` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem5_upper` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem5_wellposed` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaxwellCapacity.theorem6` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
