# Prellberg 的 40×40 构造与 1.5601 下界

[English verification guide](prellberg-15601-en.md) · [Lean 结论](../Conjectures/NoThreeInLine/Prellberg/Result.lean) · [输入核对](prellberg-inputs.log) · [数学部分的公理](prellberg-theory.log) · [数学部分的重放](prellberg-theory-replay.log) · [完整定理的公理](prellberg-axioms.log) · [内核复核](prellberg-replay.log) · [构建记录](prellberg-build.log) · [逐组记录](prellberg-coverage.tsv) · [隔离重建](prellberg-isolated.log)

## 结论与核验范围

令 $D(n)$ 为 $\{0,\ldots,n-1\}^2$ 中无三点共线的点集的最大基数。[Extremal.lean](../Conjectures/NoThreeInLine/Prellberg/Extremal.lean) 定义 `maxPoints`，并证明这个最大值可以取到。

$$
\liminf_{n\to\infty}\frac{D(n)}n
\ \ge\ \frac{12480795587}{8000000000}\,
\frac{\pi}{\sqrt{3(328986/100000)}}
\ >\ 1.5601013769.
$$

严格小数比较使用 Lean 的精确有理数、平方根不等式和圆周率界。原稿定理 1 写的是严格超过 $1.56010135$。上式的小数多保留了几位，使用同一个精确常数。

[Result.lean](../Conjectures/NoThreeInLine/Prellberg/Result.lean) 的四个公开定理都在 `Conjectures.NoThreeInLine` 命名空间中。

| 名称 | 内容 |
|---|---|
| `PrellbergExact` | 上式含 $\pi$ 的精确下界 |
| `PrellbergTheorem1` | 原文定理 1，$\liminf D(n)/n>1.56010135$ |
| `PrellbergEventually` | 对所有充分大的 $n$，存在至少 $1.5601013769n$ 个合法点 |
| `Prellberg15601` | 对所有充分大的 $n$，存在至少 $1.5601n$ 个点，在陈述中直接展开坐标范围与非共线行列式 |

本次核验共重放 187 个项目模块中的 3,587 条本地声明。两次组装的 `Certificate.olean`、`Result.olean`、公理清单和重放日志逐字节一致。详细的计算信任范围见下节。

证明给出渐近存在性。它没有给出可实用的起始边长 $N$，也没有输出特定 $n$ 的最优点集。

### 信任范围

1. [数学推导](../Conjectures/NoThreeInLine/Prellberg/Scale.lean) 把全部有限检查通过记成 `AllBlocks`。`AllBlocks.exact` 和 `AllBlocks.eventually` 的 `#print axioms` 只含 `propext`、`Classical.choice`、`Quot.sound`。质量、对称性和低高度本原方向的直线检验使用 `decide +kernel`。
2. [有限计算](../Conjectures/NoThreeInLine/Prellberg/Coverage) 共 100 组。4 组没有正密度格，直接用 `decide +kernel`。96 个非空组使用 Lean 4.36 的 `native_decide`。每个非空组产生一条名称含 `_native.native_decide.ax` 的计算公理。完整定理因此还信任 Lean 编译器、原生工具链和求值运行时。重放程序将这些计算公理作为已知命题。要独立验证数值，须从源码重新运行计算。
3. [Certificate.lean](../Conjectures/NoThreeInLine/Prellberg/Certificate.lean) 把各组的结果组装成 `verified : AllBlocks`。最终定理没有留给调用者的前提。数学证明不导入教授的 C++ 验证器、历史计算结果、浮点输出或 Python 生成的布尔值。原生库由本仓库的四个 Lean 模块生成，脚本只负责构建和调度。

### 与原有三个通用模块的关系

[数学部分的重放记录](prellberg-theory-replay.log)沿实际证明项追溯依赖。这也说明了之前的通用工具在这里分别用到了哪一步。

| 原模块 | 被调用的引理 | 在这次构造中的作用 |
|---|---|---|
| [UniversalSweep](../Conjectures/NoThreeInLine/UniversalSweep.lean) | `Sweep.clock_sweep` | 把容量、时钟和更早点对风险变成合法点集 |
| [UniversalCorners](../Conjectures/NoThreeInLine/UniversalCorners.lean) | `Weights.jensen_square`、`Weights.concave` | 所有方向共享权重。先处理平方和，再在四个角上取最大值 |
| [MovingDeadline](../Conjectures/NoThreeInLine/MovingDeadline.lean) | `Warped.sqrt_le_tangent` | 控制当前点时间中的平方根。新引理 `Check.le_deadlines` 把它推广到跨对角线的分片仿射修正，并加入整数舍入 |

旧的连续弦长积分定理没有直接用于最后的推导。这里对每条格点直线计算裁剪后的质量上界，单独处理分箱端点和格点计数误差。

## 数学思路

### 1. 在离散棋盘上使用原稿的两张表

[Tables.lean](../Conjectures/NoThreeInLine/Prellberg/Tables.lean) 把每个整数存成 26 位，按行打包。密度表 $b$ 为 $40\times40$，时钟节点表 $c$ 为 $41\times41$。节点表先加 $2^{25}$ 再存储。`tools/prellberg_inputs.py` 可以把它们还原，并与上游文件的 SHA-256 比较。两表均对称。密度总和是 24,961,591,174，非零格 1,569 个，转置后保留 802 个代表格。

取 $N=40k$，在每个格点 $(i,j)$ 对应的正方形中心 $((i+1/2)/N,(j+1/2)/N)$ 取样，这样不会落在宏格边界上。非共线性判定始终使用原始整数坐标。时钟为

$$
T(x,y)=\sqrt{x}+\sqrt{y}+\Phi(x,y),
$$

其中 $\Phi$ 在各个宏格的上升对角线两侧分片仿射，节点值为 $c_{ij}/10^8$。密度为 $b_{ij}/10^7$。程序在空间上每个宏格使用 8,192 个整数单位，整张棋盘宽度 $P=327680$。时间比较统一换算为 $10^8 T/256$。程序在向上或向下舍入时，方向由相应的 Lean 不等式保证。

[Mass.lean](../Conjectures/NoThreeInLine/Prellberg/Mass.lean) 先用参考缩放 $s=1.00000123$，质量总和恰为 $sMN$，其中 $M=12480795587/8000000000$。[Lines.lean](../Conjectures/NoThreeInLine/Prellberg/Lines.lean) 对本原方向高度不超过 2 的直线按坐标模 $k$ 分组，归约到 980 个粗网格整数检验。其余方向直接计数。参考缩放下每条直线的质量至多 $1.994$，每个点至多 $5.57/N$。

### 2. 移动截止时间与斜边

对一个待核验小方块中的当前点，令 $u,v$ 为相对坐标，按左下、右下、左上、右上取四个权重

$$
w=(1-\max(u,v),\,u-\min(u,v),\,v-\min(u,v),\,\min(u,v)).
$$

[Geometry.lean](../Conjectures/NoThreeInLine/Prellberg/Geometry.lean) 证明二分以后，小方块仍位于一个仿射片内，或沿同一条上升对角线分成两片。上述权重精确重现位置和修正项。[Clock.lean](../Conjectures/NoThreeInLine/Prellberg/Clock.lean) 用平方根切线给当前点一个分片仿射上界 $\tau=\sum_i w_i\tau_i$，再用平方根凹性给可能的更早点一个下界。

把供给格的时间下界与 $\tau$ 比较。完全无关的格子可以丢弃，整格计入时用两条带符号水平边表示。其余格子细分成三角形并加上随 $\tau$ 移动的半平面约束。[Scene.lean](../Conjectures/NoThreeInLine/Prellberg/Scene.lean) 证明这种表示逐点非负，覆盖 $T(q)\le T(p)$ 的每个点，并证明合并相同边不影响结果。时间并列、对角线和网格边界都计入证明。

### 3. 每个方向分箱保留四角的两端

在四张方向图上分别处理正斜率、负斜率和坐标转置。对某个方向箱，用 $0<t<1$ 表示相对位置。沿直线解裁剪半平面，得到分母随 $t$ 线性变化的位移界。对 $z/((1-t)a+tb)$，如两端候选上界 $x,y$ 满足

$$
xa\ge z,\qquad yb\ge z,\qquad xb+ya\ge2z,
$$

则 $((1-t)x+ty)((1-t)a+tb)\ge z$。这来自二次 Bernstein 基底的非负性。[Bernstein.lean](../Conjectures/NoThreeInLine/Prellberg/Bernstein.lean) 还处理分母在某一端为零的情形。[Walls.lean](../Conjectures/NoThreeInLine/Prellberg/Walls.lean) 和 [Rays.lean](../Conjectures/NoThreeInLine/Prellberg/Rays.lean) 分别证明三角形和带符号边的估计。负跳跃需要长度下界。程序给候选边排序只是为了收紧估计，证明对每个获选的合法候选都有效。

[Buffer.lean](../Conjectures/NoThreeInLine/Prellberg/Buffer.lean) 核对区间增量及前缀和。[Scan.lean](../Conjectures/NoThreeInLine/Prellberg/Scan.lean) 核对整数上舍入。固定当前点后，所有方向都使用同一组 $w$。用平方函数的凸性先把平方放入加权平均，再对方向求和，最后才在四角取最大值。同一方向箱内的仿射值平方也用两端平方的仿射插值控制。

### 4. 直接控制格点风险

[Lattice.lean](../Conjectures/NoThreeInLine/Prellberg/Lattice.lean) 对移位等距格点计数。每条边或裁剪三角形只需按两个格点估计边界误差。对本原方向高度 $d$，直线上的更早质量有形如 $L/d+E/N$ 的上界，其中 $E$ 只依赖已固定的证书。分箱边界上的有理斜率单独用粗界处理。[Variation.lean](../Conjectures/NoThreeInLine/Prellberg/Variation.lean) 把该粗界写成只在有限个点上非零的函数，积分恰为零。

[Angular.lean](../Conjectures/NoThreeInLine/Prellberg/Angular.lean) 对有界变差的四角包络作本原方向求和。离散误差在全部方向的平方和中只贡献 $O(1)$。[Pairs.lean](../Conjectures/NoThreeInLine/Prellberg/Pairs.lean) 使用直线参数化覆盖共线点对，按无序对计数得到因子 $1/2$。每个参考质量为正的点，其更早点对风险满足

$$
R_p\ \le\ \frac{3s^2 K}{\pi^2}\log N+O(1),\qquad K=3.28986 .
$$

[Spatial.lean](../Conjectures/NoThreeInLine/Prellberg/Spatial.lean) 通过整棵有限细分树和对称性把常数统一到所有点、所有 $k$。它还从程序的返回值证明每个成功方块或其全部四个子方块都已经被覆盖。

### 5. 使用通用概率定理并取极限

[Scale.lean](../Conjectures/NoThreeInLine/Prellberg/Scale.lean) 允许再乘任意 $0<a<\pi/(s\sqrt{3K})$。直线质量乘 $a$，点对风险乘 $a^2$。两条约束都有严格余量，因而能调用 [Sweep.clock_sweep](../Conjectures/NoThreeInLine/UniversalSweep.lean)。对任意低于 $asM$ 的常数，都能在所有充分大的 $40k$ 棋盘上达到该系数。最后取 $k=\lfloor n/40\rfloor$，由系数余量吸收最多 39 行、列，得到所有充分大边长的结论。对所有这样的常数取上确界即可得到精确下极限界。

本证明直接建立离散点对风险所需的估计。它没有逐行复现教授的多边形程序，也没有声称独立形式化原稿关于任意连续密度的全部中间引理。


## 复现步骤

使用 `lean-toolchain` 指定的 Lean 4.36.0、仓库锁定的 Mathlib 和 Python 3.9 或以上版本。原生库由该 Lean 工具链的 `leanc` 构建。以下命令在项目根目录执行，独立复核请使用新的目录。

```sh
lake exe cache get
lake build Conjectures.NoThreeInLine.UniversalSweep Conjectures.NoThreeInLine.MovingDeadline
python tools/prellberg_inputs.py
lake env python tools/prellberg_verify.py --jobs 8
```

本次 14 线程的数值阶段用时约 95 分钟，另有数学模块编译和复核用时。计算耗时随硬件和并发负载变化。独立源码包中的 `lake build` 默认只构建数学部分。原仓库保留原来的 Lake 配置，整库构建可能同时调度大量计算。完整复核建议用上面的分组脚本。

`--jobs` 控制单组计算可用的 Lean 工作线程数。脚本串行构建各组，避免同时载入许多 Lean 进程。各组耗时差异很大。在一次干净的核验中，直接运行上述命令即可。下面列出分别执行各阶段的命令。

```sh
lake env python tools/prellberg_verify.py --stage core
lake env python tools/prellberg_verify.py --stage math
lake env python tools/prellberg_verify.py --stage checks --jobs 8
lake env python tools/prellberg_verify.py --stage finish
```

- `core` 用 `lean -c` 生成四个计算模块的 C 代码，再用 `leanc` 编译并链接。所有输入和代码都在 Lean 源码中。
- `math` 独立编译 25 个数学模块并打印数学部分的公理。若只希望检查条件证明，也可以直接执行 `lake build Conjectures.NoThreeInLine.Prellberg.Extremal Conjectures.NoThreeInLine.Prellberg.BlockCases`，再执行 `lake env lean tools/PrellbergTheory.lean`。
- `checks` 计算 100 组。可以加 `--block B040` 单独试跑一组。中断后只在自己可信的工作目录使用 `--resume`。脚本通过源码、编译结果、Lean 版本和动态库的哈希判断能否复用。默认完整命令不复用以前的结果。
- `finish` 要求所有模块已经在本机生成，负责组装、打印公理和复核证明项。若使用分阶段命令，变更源码后要重新运行受影响的阶段。独立复核以完整命令为准。

[复核程序](../tools/PrellbergReplay.lean) 先加载 Mathlib，接着把本项目各模块的声明重新交给 Lean 内核。对 96 条原生计算公理，逐一检查它们的完整命题、布尔判定实例与分组编号。复核程序不允许同一分组重复，也不允许额外的本地公理。

[隔离重建](prellberg-isolated.log)在单独的项目目录中，从源码重编译了 56 个既有模块、4 个计算模块和 25 个数学模块。它复用了经过哈希核对的 100 组计算结果，重新编译结论并重放证明项。另外，在解压测试包中从头重算了 B000、B040、B050 三组。只有这三组做了额外的解压复算。

本机日志写入 `.lake/build/prellberg/`。核验完成后，也可以单独查看最终声明和重新检查证明项。

```sh
lake env lean tools/PrellbergAxioms.lean
lake env lean --tstack=131072 --run tools/PrellbergReplay.lean
```

可选的 `python tools/prellberg_inputs.py 上游仓库目录` 会与本地上游副本逐项对照。独立核验不需要下载教授的 C++ 代码。

## 来源与署名

- Thomas Prellberg，[2026 年 12 月 11 日手稿和精确整数表](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/tree/4484667001fc1735b639f91b60df1b3fec708551)。概率策略见 [A discrete wavefront construction for the no-three-in-line problem](https://arxiv.org/abs/2612.12629v1) 的定理 2。
- 平方根顺序来自 [radon_spectrist](https://rstation.ai/problems/no_three_in_line/papers/133/v3)。分片仿射时钟修正、三角插值与带符号边见 [agolkjaoi 的构造](https://github.com/agolkjaoi/no-three-in-line-lean/tree/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront)。随附[上游许可说明](prellberg-upstream-LICENSE.txt)。
- 共享权重的四角法见 [Yiming Liu 的原始说明](https://github.com/CptDaviJones/no-three-in-line-wavefront-lean/blob/9994b01170125ae13791cacbfe3e40ae7e40b3a9/docs/four-corner-certificate.md)。本次形式化沿用本项目的 `UniversalSweep`、`UniversalCorners` 与 `MovingDeadline`，并为这套扭曲时钟补上从整数计算到概率输入的证明。

