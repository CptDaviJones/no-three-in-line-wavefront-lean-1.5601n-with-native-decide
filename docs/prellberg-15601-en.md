# A Lean formalization of Prellberg's 40 × 40 construction

[Chinese mathematical guide](prellberg-15601.md) · [Final statements](../Conjectures/NoThreeInLine/Prellberg/Result.lean) · [Input check](prellberg-inputs.log) · [Theory audit](prellberg-theory.log) · [Theory replay](prellberg-theory-replay.log) · [Axioms](prellberg-axioms.log) · [Kernel replay](prellberg-replay.log) · [Build record](prellberg-build.log) · [Groups](prellberg-coverage.tsv) · [Isolated build](prellberg-isolated.log)

Let $D(n)$ be the largest size of a subset of $\{0,\ldots,n-1\}^2$ with no three collinear points. The formalized claim is

$$
\liminf_{n\to\infty}\frac{D(n)}n
\ \ge\ \frac{12480795587}{8000000000}
\frac{\pi}{\sqrt{3(328986/100000)}}\ >\ 1.5601013769.
$$

Thomas Prellberg's [note of 11 December 2026](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/blob/4484667001fc1735b639f91b60df1b3fec708551/manuscript/Sweep.tex) states Theorem 1 with the strict bound $1.56010135$. The extra digits come from the same exact expression.

In the `Conjectures.NoThreeInLine` namespace, `PrellbergExact` is the exact lower bound, `PrellbergTheorem1` is Theorem 1, and `PrellbergEventually` gives $1.5601013769n$ for every sufficiently large side. `Prellberg15601` gives the requested $1.5601n$ statement with grid membership and the determinant inequality written out. `Wavefront.Prellberg.maxPoints` is defined as the maximum over legal subsets. [Extremal.lean](../Conjectures/NoThreeInLine/Prellberg/Extremal.lean) proves attainment and the elementary upper bound $2n$ used for the real liminf.

## Trust boundary

The implication `Wavefront.Prellberg.AllBlocks.exact` uses only `propext`, `Classical.choice` and `Quot.sound`. A separate [file](../Conjectures/NoThreeInLine/Prellberg/Certificate.lean) discharges its finite premise. All three of the elementary table checks, the clock symmetry check, the short-line calculation and four empty groups use kernel reduction. The 96 nonempty groups use Lean 4.36's `native_decide`. This adds 96 computational axioms to the final theorem, visible in `#print axioms`. This part trusts the Lean compiler, native toolchain and runtime. It does not import the paper's C++ results. All arithmetic used by the checker is on unbounded Lean integers and natural numbers.

The post-build kernel replay uses the same `Lean.Kernel.Environment.replay` function as `leanchecker`. It replays local declarations over Mathlib, including the probabilistic argument. It verifies the exact proposition, Boolean decision instance and group indices of every native axiom. It rejects duplicates and other local axioms. Replaying a proof term does not rerun a native computation. For independent verification, build from the sources in a fresh directory.

The replay also follows constants in the proof terms. The [theory log](prellberg-theory-replay.log) identifies twelve transitive dependencies, including `Sweep.clock_sweep`, `Weights.jensen_square`, `Weights.concave` and `Warped.sqrt_le_tangent`. The construction-specific `Check.le_deadlines` combines the tangent bound with triangular interpolation and directed rounding. The discrete proof controls the clipped lattice sums directly.

In the [isolated build](prellberg-isolated.log), 56 support modules, 4 integer checker modules and 25 mathematical modules were rebuilt from sources. The group results from the main build were checked by digest and reused for a separate assembly and kernel replay. A further pilot rebuilt three groups (B000, B040, B050) from an extracted source bundle.

## Reproduction

Use the pinned Lean 4.36.0 and Mathlib versions and Python 3.9 or later. No Python dependencies are required. The commands below assume the working directory contains `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get
lake build Conjectures.NoThreeInLine.UniversalSweep Conjectures.NoThreeInLine.MovingDeadline
python tools/prellberg_inputs.py
lake env python tools/prellberg_verify.py --jobs 8
```

The full replay checked 3,587 local declarations in 187 project modules. The numerical stage took about 95 minutes with 14 Lean workers on the verification machine. Timings vary with hardware and concurrent load. The default target of the standalone package builds just the mathematical implication. For the complete result use the four commands above.

The last command builds `Tables`, `Compute`, `Run` and `Plan` with `lean -c` and `leanc`. It builds the proof modules, recomputes 100 groups in separate Lean processes using the compiled library, assembles the results, prints the axioms, and replays local declarations. `--jobs` sets the number of threads for one group. For numerical replay, use this driver to load the compiled library and avoid simultaneous evaluation of all groups by an unrestricted build. The generated library is local to the build. No precompiled proof or library is needed.

For an audit of the analytic implication only, run the following.

```sh
lake build Conjectures.NoThreeInLine.Prellberg.Extremal Conjectures.NoThreeInLine.Prellberg.BlockCases
lake env lean tools/PrellbergTheory.lean
```

The driver also accepts `--stage core`, `--stage math`, `--stage checks` and `--stage finish` in that order. After the core build, `--stage checks --block B040` tests a small nonempty group. Use `--resume` only on your own trusted build directory. The default complete run does not reuse numerical receipts. The logs go to `.lake/build/prellberg/`. To inspect the final declarations and repeat the post-build replay after a complete run, use

```sh
lake env lean tools/PrellbergAxioms.lean
lake env lean --tstack=131072 --run tools/PrellbergReplay.lean
```

## Proof route

1. **Discrete reference masses.** The inputs are Prellberg's [density](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/blob/4484667001fc1735b639f91b60df1b3fec708551/baseline/h.in) and [nodal warp](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/blob/4484667001fc1735b639f91b60df1b3fec708551/baseline/t.in). `prellberg_inputs.py` unpacks the Lean data and checks both original SHA-256 digests. Take $N=40k$ and evaluate the tables at pixel centres. This avoids all macro-cell boundaries. With reference scale $s=1.00000123$, total mass is exactly $sMN$, with $M=12480795587/8000000000$. The reference line capacity is $1.994$. Integer directions of height at most two reduce to 980 coarse-line tests by grouping points modulo $k$.
2. **Moving deadlines.** Affine interpolation on the two halves of each cell uses the same four root weights in every direction. Square-root tangents bound the root time above. Concavity bounds donor time below by triangular interpolation. The resulting moving half-plane clips the donor triangle. Whole cells can be expressed by pairs of signed horizontal edges. `Check.scene_covers` in [Scene.lean](../Conjectures/NoThreeInLine/Prellberg/Scene.lean) covers every earlier donor, including ties, after edge cancellation.
3. **Angular enclosure.** Each slope bin stores two endpoint estimates for each of the four corners. For a fraction with numerator $z$ and linearly interpolated denominators $a,b$, the conditions $xa\ge z$, $yb\ge z$, $xb+ya\ge2z$ certify the affine majorant with endpoints $x,y$. The same interpolation controls the cut planes and signed jumps. The square is bounded by the common-weight average of squared endpoint bounds. Maximization over corners takes place after summing all directions.
4. **From the lattice to the sweep.** Each signed edge or clipped triangle costs at most two lattice samples in the discrepancy estimate. The main term in a direction of primitive height $d$ is divided by $d$ and the remaining error is $O(1/N)$. Isolated rational bin boundaries get a coarse estimate with zero integral. Primitive-direction summation of a fixed bounded-variation envelope yields $R_p\le(3s^2K/\pi^2)\log N+O(1)$ for unordered earlier pairs at every positive site, with $K=3.28986$. Finiteness of the subdivision makes the error uniform. This proves the discrete estimate needed for the theorem directly.
5. **Optimization.** Multiply the masses by any $0<a<\pi/(s\sqrt{3K})$. The line load scales by $a$ and the pair risk by $a^2$. Both margins are strict. The previous `Wavefront.Sweep.clock_sweep` theorem now gives every coefficient below $asM$ on the sides $40k$. Padding by at most 39 rows and columns gives all sufficiently large sides. Taking the supremum gives the stated exact lower bound.

## Attribution

Prellberg supplied the theorem, probability strategy, fitted tables and sharp constant. See [the original discrete wavefront paper](https://arxiv.org/abs/2612.12629v1). The square-root order is due to [radon_spectrist](https://rstation.ai/problems/no_three_in_line/papers/133/v3). The warped clock, interpolation and signed-edge method follow [agolkjaoi](https://github.com/agolkjaoi/no-three-in-line-lean/tree/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront), with the [upstream MIT notice](prellberg-upstream-LICENSE.txt). The common-weight four-corner argument builds on [Yiming Liu's earlier certificate](https://github.com/CptDaviJones/no-three-in-line-wavefront-lean/blob/9994b01170125ae13791cacbfe3e40ae7e40b3a9/docs/four-corner-certificate.md). This Lean development uses `UniversalSweep`, `UniversalCorners` and `MovingDeadline`, with a different finite verifier from the one in Prellberg's note.

