# Spatial capacity numerical supplement
## version 1.00 · CPU replay, optional high-precision checks and finite-grid data for independent review

Run these commands from the extracted directory. The fast checks need only Python 3.10 or newer, NumPy and SciPy. They use one BLAS thread by default and require neither a GPU nor network access. Leave Python assertions enabled. A reference run with the additional interval checks took about eight seconds. Timing depends on hardware.

```sh
sha256sum -c SHA256SUMS
python3 replay_verify.py
```

The final line should start with **ALL PASS**. Results are checked against tolerances, with four deliberate negative controls. The program independently forms a Cartesian matrix and compares it with the azimuthal Fourier decomposition of the same grid. It covers full and tangential readout, k = 1, 3 and π, at distance 2.5 with unit radii. A small direct test also covers volume weights. The two relay resolutions are 4 and 6 per axis with k = 3 and adjacent gaps 0.25. For computational tractability the fast tests check a representative subset of the tables.

| Check | Reference or tolerance |
|---|---|
| Maximum full and tangential spectral discrepancy | Below 1e−12, including the resonant example |
| Same-grid three-body capacity discrepancy | Relative error below 1e−7 for powers 10⁴, 10¹² and 10²⁴ |
| Rotated ellipsoid example at power 10¹² | Approximately 615.448 and 623.293 nats for 0° and 90° |
| Two-relay elimination, five simple paths and radial gravity factor | Errors below 1e−12 |
| Seed and two saved finite relay designs | Approximately 6.739024, 11.238719 and 28.486278 nats |
| Deliberate faults detected | Radiation sign, active response, broken reciprocity and wrong inversion pole |

### Optional interval checks

With python-flint 0.9.0 installed, run the following. It uses two workers unless REPLAY_WORKERS is set to a different positive integer.

```sh
python3 replay_verify.py --arb
```

This additionally runs certify.py and gravity_check.py in a temporary directory and checks interval overlap with reference/certs.json and reference/gravity.json. Expect 20 parameter combinations, 260 axial scalar checks at 512 bits, and 189 admissible positive-source checks at 384 bits. The latter use real sectoral modes of degrees 2 through 64. These verify individual identities, signs and bounds. They cannot prove the large-index limit by numerical sampling.

### Data and full runs

Rebuild the four CSV files from the supplied summaries and compare them. Use a new output directory each time.

```sh
python3 export_tables.py --out rebuilt
for file in convergence.csv relay.csv refined_volume.csv refined_relay.csv
do
  cmp "reference/$file" "rebuilt/$file" || exit 1
done
```

The original vacuum table has 550 rows (55 geometry, frequency and readout combinations at ten powers, each with two resolutions). The original relay table has 1,080 rows. The two smaller tables have 40 and 60 rows. Fine-grid capacity and the relative change between resolutions appear separately. Empty scattered-only entries in the refined relay file indicate that only the coherent total and vacuum capacities were recorded in that refinement.

For a full optional run use a CUDA GPU with PyTorch and NumPy. The reference run used double precision. Use fresh output directories. Inspect the JSON success indicators before using any results. The scripts preserve failure diagnostics in their output files.

```sh
OUTPUT_DIR=base_run python3 sweep.py
OUTPUT_DIR=fine_run python3 refine.py
python3 export_tables.py --base base_run/sweep.json --refined fine_run/sweep.json --out new_tables
```

The full runs write the reference/sweep.json and reference/refined.json formats, plus singular-value arrays for plots. The saved vacuum arrays omit values below 1e−15. The capacity calculations use the untruncated computed spectra, subject to the small-value guard in maxwell.py. Software versions, timings and roundoff can vary. The reference tables use a squared input norm budget P, independent unit complex noise per measured mode and natural logs. The largest powers are numerical stress tests. Discretization, unresolved modes and numerical noise can dominate them.

The refined volume table uses k = 3 and gaps 0.25 and 0.5, two unit balls or two coaxial spheroids with transverse radii 0.85 and 1.15 and axial radii one. Each grid concentrates nodes near the gap. At power 10⁸ the finest values for balls are 164.61458 and 130.11153 nats. For spheroids they are 161.16900 and 127.83285. The last two grids differ by less than 0.0002 nats in each instance. These are consistency checks, not rigorous error bounds.

The three-body volume model uses a uniform voxel grid, a real depolarization self term and the outgoing imaginary radiation self term. The local examples use relative permittivities 12 + 0.1i and −2 + 0.2i. The nonlocal example pairs mirror voxel locations while keeping the Cartesian basis fixed. These are finite discretizations. Resolution dependence remains appreciable even when two implementations agree on the same grid. They do not demonstrate physical realization of an optimal continuum scatterer.

The separate point-array problem uses different port normalization and a finite reactive norm budget. To replay its deterministic search, run `python3 benchmark.py --test` in a writable directory containing evaluator.py. Each response class gets 16 starts and 400 alternating proposals per start. The optimized numerical path can depend on floating-point details. The fast replay scores the actual saved designs in reference/control.json. No global optimality claim is made.
