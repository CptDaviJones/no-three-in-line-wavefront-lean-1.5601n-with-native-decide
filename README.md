# Prellberg's 1.5601 bound in Lean 4

[中文说明与数学路线](docs/prellberg-15601.md) · [English guide](docs/prellberg-15601-en.md) · [Lean statements](Conjectures/NoThreeInLine/Prellberg/Result.lean) · [Printed axioms](docs/prellberg-axioms.log) · [Kernel replay](docs/prellberg-replay.log)

For the maximum size $D(n)$ of a subset of $\{0,\ldots,n-1\}^2$ with no three collinear points, the proof gives

$$
\liminf_{n\to\infty}\frac{D(n)}n
\ \ge\ \frac{12480795587}{8000000000}\,
\frac{\pi}{\sqrt{3(328986/100000)}}\ >\ 1.5601013769.
$$

This is the exact constant in [Thomas Prellberg's note of 11 December 2026](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/tree/4484667001fc1735b639f91b60df1b3fec708551). In particular, `Conjectures.NoThreeInLine.PrellbergTheorem1` proves the stated strict inequality with $1.56010135$. The theorem `Conjectures.NoThreeInLine.Prellberg15601` spells out the determinant condition and the bound $1.5601n$ for every sufficiently large integer $n$.

## Verify the source files

Run `python tools/verify_checksums.py` in a fresh checkout or an extracted source archive (Python 3.9+). This checks every listed file against `SHA256SUMS.txt`. To recompute the proof, follow the separate steps below.

In `V1.0.0`, Git normalized the line endings of `Tables.lean` and two logs, causing three checksum mismatches. `V1.0.1` preserves the original build inputs and logs byte for byte, including the mixed line endings in `Tables.lean`. All table entries and proof statements are unchanged.

## Recompute the full proof

Use a fresh directory, the pinned Lean 4.36.0 toolchain and Python 3.9 or later. No additional Python packages are needed.

```sh
lake exe cache get
lake build Conjectures.NoThreeInLine.UniversalSweep Conjectures.NoThreeInLine.MovingDeadline
python tools/prellberg_inputs.py
lake env python tools/prellberg_verify.py --jobs 8
```

The final command compiles the integer checker from Lean sources, builds the mathematical proof, evaluates every group, combines the results, prints the axioms and replays local declarations in the Lean kernel. Use a smaller `--jobs` value to limit parallel work per group. The numerical stage can take hours. The supplied logs and `SHA256SUMS.txt` document this source release. None of the logs are proof inputs.

## Inspect the trust boundary

The implication from successful finite checks to the exact bound has only `propext`, `Classical.choice` and `Quot.sound` as axioms. To inspect that implication on its own, run `lake build` in this standalone package followed by `lake env lean tools/PrellbergTheory.lean`. The default target builds that part only.

The four final theorems have **no hypotheses left**. Four empty groups use kernel reduction. The other 96 groups use Lean's `native_decide` and hence trust the compiler, the native toolchain and the runtime. The [post-build check](tools/PrellbergReplay.lean) verifies the exact propositions of those 96 computational axioms. Independent numerical verification requires rerunning the full command above.

## 中文速览

[最终定理](Conjectures/NoThreeInLine/Prellberg/Result.lean)给出精确下极限界，并证明对所有充分大的边长 $n$，至少能放置 $1.5601013769n$ 个无三点共线的格点。证明使用教授原始的两张整数表，无须运行上游 C++ 验证器。

在项目根目录运行 `python tools/verify_checksums.py` 可逐文件核对 SHA-256。`V1.0.1` 修复了 Git 自动转换换行符导致的三处校验不符。表格和两份日志保留了原始构建时的字节。校验文件不执行 Lean 证明。

请在解压后的项目根目录执行上面的四条命令。单独执行 `lake build` 可以核验从有限检查成立到精确下界的推导。要核验完整结果，需继续运行数值计算和组装。96 个非空组使用 `native_decide`，具体信任范围见[中文说明](docs/prellberg-15601.md)。
