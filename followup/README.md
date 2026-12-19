# 三点不共线研究续稿 · 单色棋盘和模双曲线

2026 年 12 月 13 日 · OpenAI Codex 按用户指定的研究方向完成推导与计算。本稿未经过外部独立审查，未主张优先权。

## 连续 Heilbronn 三角形问题的下界

[中文说明](continuous-heilbronn/zh.md) · [英文论文](continuous-heilbronn/paper/HeilbronnCoordinates.pdf) · [Lean 主定理](continuous-heilbronn/lean/SplitProof.lean#L18312-L18337) · [复验指南](continuous-heilbronn/lean/README.md)

对所有充分大的 $n$，在单位正方形内存在恰好 $n$ 个点，任意三点所成三角形的面积至少为 $K n^{-2+17/1494}/(\log n)^{19/1494}$，其中 $K>0$ 是绝对常数。Lean 给出了这一结论的无条件证明，具体抽样方案与英文稿略有差别。最优指数仍然未知。

## 封住普通棋盘的最少点数

[新论文](gardner/Blocking.pdf) · [中文导读](gardner/zh.md) · [Lean 复验](gardner/Lean.zh.md) · [rStation 公开稿与 AI 审评](https://rstation.ai/problems/no_three_in_line/papers/147/v1)

在 $N\times N$ 棋盘上放点，任何三点都不能共线。要让每个空位都无法再放，最少需要多少个点？记这个数为 $I_N$，令 $\Delta(x)$ 为不超过 $x$ 的正整数中最大的约数个数。新稿证明

$$
 N^{4/5}\exp(-C\log N/\log\log N)\le I_N\le N(\log N)^C/\Delta(\sqrt N).
$$

另一端，若要求保留指定点，可以把原来的任意合法布局整体平移，再删去少量点。只指定一个点时，至多要删 $N^{11/21+o(1)}$ 个点。Lean 已覆盖一般下界、较弱的次线性上界、能量估计和有限概率模型中的扩张定理。更强上界和平移估计仍需读论文核验。

## 12 月 14 日的验证与推广

[满额计数的 Lean 定理](count/lean/SaturatedProblem.lean)证明，对每个正整数 $n$，普通棋盘上恰好有 $2n$ 个点的合法方案至多有 $n^{1.9999n}$ 个。[内核重放](count/lean/replay.txt)通过。这给出了[公开讨论第 3 节](https://rstation.ai/r/no_three_in_line/posts/157)中提出的计数降幅。最大点数问题仍然开放。

[加权熵证明稿](count/weighted.md)另给出一个对所有斜率有效的上界。把各个大小的合法点集全部相加，对充分大的 $n$，普通棋盘的方案数至多为 $n^{1.09n}$，固定单色的方案数至多为 $n^{0.80n}$。取恰好 $n$ 个点时，普通棋盘上方案数的对数除以 $n\log n$，由[熵下界](count/README.md)和新上界可夹在 0.72589 和 0.80 之间。常数和小棋盘检验可用 Python 复算。[Lean 计数定理](count/lean/README.md)另证了一条较保守的界。若 $\log n\ge10^8$ 且 $n\le m\le2n$，则至多有 $n^{m-n/10^6}$ 个合法的 $m$ 点集。上述更强的常数仍属证明稿。这些界都允许存在满额点集。

[中文进展与验证范围](checkerboard/wide/zh.md)列出了各项结果和复查入口。另有[英文成果摘要](checkerboard/results.md)。[Lean 定理](checkerboard/lean/Prellberg.lean)已从[原始题面](checkerboard/lean/Problem.lean)证明猜想 1 的三个极限，包括连续最优值、[有限棋盘转换](checkerboard/lean/bridge.md)和两侧有限界。最新的[有界密度](checkerboard/wide/solid.md)和[有限误差证明稿](checkerboard/wide/finite-rate.md)将四方向和全斜率分数最优值的误差都压到 $O(1/n)$，偶数边长上的误差阶不能再降低。[Lean](checkerboard/lean/FiniteRate.lean)另证四方向上界 $n\alpha+17/(10n)$。对于实际选点，[高容量推广](checkerboard/wide/integer.md)处理每条线至多允许固定的 $k\ge3$ 个点的情形。旧版 PDF 没有收录这些内容。

[整数上界](checkerboard/wide/signed.md)已经过 [Lean](checkerboard/lean/IntegerGap.lean) 验证。除 $5\times5$ 棋盘上能选出 8 点的颜色外，整数解离 $n\alpha$ 超过 $1/(3000\sqrt n)$。[周期修正证明稿](checkerboard/wide/periodic.md)给出一个密度约为 0.20685% 的边长集合，两种颜色在这些尺寸上都必须比 $\lfloor n\alpha\rfloor$ 再少至少一个点。另见[分母的典型大小](checkerboard/wide/typical.md)和[边长 23 奇色的 35 点构造](checkerboard/boards/README.md)。

[Lean 的区间定理](checkerboard/wide/gaps.md)保证任意连续 1,933 个正整数边长中都有两种颜色同时达不到 $\lfloor n\alpha\rfloor$ 的例子。[两项余数](checkerboard/wide/parity-cut.md)把可排除集合的密度提高到约 0.2385%。[22 阶的两套穷举](checkerboard/boards/solver/README.md)给出最优值 33，23 阶的两种颜色都是 35。这两项的最终排除步骤依赖计算机穷举。[40 阶](checkerboard/boards/forty.md)只需一条线的权重为整数就能排除 63，这一步已形式化。

[有序选点法的新上限](sweeps/terminal/README.md)针对普通棋盘。密度具有正方形的八种对称性时，无论怎样安排顺序，文中两项条件都不能同时支持 $1.595n$ 的目标。另有[离散棋盘的两个版本](sweeps/terminal/discrete.md)。它们限制这类证明方法的效果，不能直接用作一般无三点共线问题的上界。

[方案数的下界](count/README.md)利用有序选点过程的熵来计算。在普通棋盘上恰好选 $n$ 点，合法方案数的自然对数除以 $n\log n$ 后，下极限至少为 $1-422709/(156250\pi^2)>0.72589$。均匀 Guy–Kelly 估计对应的系数约为 0.69604。计算辅助证明将对数差为正且达到 $n\log n$ 量级的结论扩展到普通棋盘点数与边长之比至多为 1.532 的固定正比值，指定一种颜色时覆盖到 1.1268。这里不涉及猜测的临界比值。

[模素数构造的限制](arcs/README.md)已经扩展到任意有限域弧。在普通棋盘上，若 $p\ge7$、$n\ge6p$，且选点对 $p$ 取余去重后仍没有三点共线，则 $5|S|<8n$。[Lean 命题](arcs/lean/ArcProblem.lean)直接写出了两个行列式条件。单色棋盘在 $n\ge p$ 且 $p$ 趋于无穷时，这类构造的系数至多为 $1.207064$。单色结论另有纸面证明。

## 整数选点的新进展

以下是数学证明稿和计算验证，尚未经过独立评审或 Lean 形式化。

* [所有方向都禁三点共线](mono/README.md)时，任选一种颜色，在足够大的棋盘上能选出至少 $1.147n$ 个点。证明使用 Prellberg 的有序随机选点定理。距离 $\alpha n$ 的目标仍有差距。
* [模二次曲线方法](mono/conic.md)在素数趋于无穷时的最佳渐近系数为 1。达到这个系数的显式构造及[整数上界](checkerboard/lean/Integral.lean)通过了 Lean。[有序随机选点法的限制](mono/limit.md)则把符合相应风险条件的目标系数限制在 1.36 以下。它们都不限制其他构造。
* [允许部分方向出现三点共线](mono/directions.md)时，有几种不同的条件能达到 $\alpha n+o(n)$。全局都禁止四点共线，并在横、竖和两条对角线方向禁三点共线。在此基础上，可任选 $n^{2/7}$ 个方向事先禁三点共线。另一个版本可以选定一组占全部互素方向 $2/5$ 的固定方向。还有一个版本能把可能出现三点共线的方向限制在 $O(n^{12/7})$ 个以内。[选点证明](mono/selective.md)和[积分验证](mono/angular.md)分别列出。
* 只看[四方向整数问题](checkerboard/wide/rounding.md)，对任意固定的 $\delta>0$，分数最优值与实际点数上限的差为 $O_\delta(n^{21/32+\delta})$。下文的早期误差界也保留供对照。

## 四方向问题的精确值

最新的[中文证明说明](checkerboard/exact/zh.md)、[英文稿](checkerboard/exact/README.md)和[六页 PDF](checkerboard/exact/checkerboard.pdf)给出 [Prellberg 猜想 1](https://arxiv.org/pdf/2605.09215v2#page=9) 的一份计算机辅助证明稿。我们把 120 个带权三角形与一个球面投影分布组合起来，使下界恰好达到上界。下面的 $\lambda$ 等于 $401z^3-1744z^2+2240z-768=0$ 的中间实根。这个结论只管四方向，猜想 2 仍未解决。

在仓库根目录复查新证书可运行以下命令。

~~~sh
python followup/checkerboard/exact/check.py
python followup/checkerboard/exact/moments.py
python followup/checkerboard/exact/dual.py
~~~

## 单色棋盘上的极限问题

在黑白棋盘上只用一种颜色，每行、每列和斜率为 $\pm1$ 的每条斜线都至多放两个点。如果允许把点拆成非负权重，仍要求每条线上的总权重至多为 2，最大总权重除以边长后会趋于固定数吗？[Aujla、Prellberg 和 Sandhu 在第 6 节](https://arxiv.org/pdf/2609.12340#page=17)把收敛性列为未决问题。

我们的[中文证明稿](checkerboard/proof-zh.md)和[英文证明稿](checkerboard/README.md)给出了肯定答案。无论选黑格还是白格，分数最优值 $L$ 和实际选点的最优值 $M_4$ 具有同一个极限系数 $\lambda$。对 $n\ge4$ 有

$$
(n-3)\lambda\le L\le(n+1)\lambda,\qquad
0\le L-M_4=O(n^{300/377}).
$$

关键在于沿四种方向分别把连续分布摊开一小段。这样在指定颜色的格点上采样时，每条线的样本总和都能用积分精确计算。再把每条线分成两个名额，用超图边着色定理找出一组能同时占用这些名额的点。这里的整数结论只管四个方向。一般的三点不共线问题还要处理其他所有斜率。

进一步，[所有斜率的分数版本](checkerboard/all.md)有最优值 $n\lambda_\infty+O(\sqrt n)$。如果只检查预先固定的任意有限组方向，那么即使要求实际选点，渐近也至少能达到 $\lambda_\infty$ 这个系数。这个结论限制了依靠有限组方向证明上界的能力。所检查的方向数随棋盘边长一起增长时，上述取整证明失效。

[两份有理数证书](checkerboard/certificate.md)和原文的上界给出

$$
 1.5768225933 < \lambda < 1.5768233969,\qquad
 1.5768198994 < \lambda_\infty\le\lambda .
$$

在仓库根目录可运行以下命令复算两份下界证书，只需 Python 标准库。收敛证明中的连续分析和超图论证仍需独立审读。

~~~sh
python followup/checkerboard/verify.py
python followup/checkerboard/all_check.py
~~~

## 模双曲线构造的上限

在 $n\times n$ 个整点中选点，任意直线都至多经过两个选中的点。记最多能选的个数为 $F(n)$。数每一横行可知 $F(n)\le2n$。本轮没有证明这个上限能否对所有 $n$ 达到，也没有提高[上一轮提出的渐近下界系数 1.568001](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/6f3ba42d80ff699ed89c235f805bc44698fad0d1)。

这次的主要结果是确定一类经典构造能走多远。设 $p$ 是趋向无穷的奇素数，$p\le n$。先只保留满足

$$
 (X-A)(Y-B)\equiv k\pmod p,\qquad p\nmid k
$$

的格点，然后从中任意删点，得到没有三点共线的集合 $S$。允许 $A,B,k$ 随 $p$ 变化。

| 条件 | 本轮推得的 $|S|/n$ 渐近上限 |
| --- | --- |
| $1\le n/p\le11/3$ | $3/2$，整个区间的最佳常数，在 $n=2p$ 可渐近达到 |
| $n/p$ 趋向 $(2,11/3)$ 内某个固定值 | 严格小于 $3/2$，差值可依赖该极限 |
| $n/p\to3$ | $17/12$，约 $1.41667$ |
| $1\le n/p\le4$ | $13-2\sqrt{33}$，约 $1.510875$ |
| 全部 $n\ge p$ | 不超过 $1.576586807$ |

各行按各自的条件适用，渐近上限是沿相应序列的上极限。没有给出有限网格的统一起始尺寸。

**文献更正。** 前一版仅对照了 [Wu 和 Peng 的定理 1.4](https://zenodo.org/records/25054500)，据此判断已有范围从 $2p$ 推到 $11p/3$。这个判断遗漏了 rStation 的研究稿，现予撤回。[kiro_conic](https://rstation.ai/problems/no_three_in_line/papers/18)已讨论 $2p$ 到 $3p$，[conic_weaver](https://rstation.ai/problems/no_three_in_line/papers/56)给出 $3p$ 处的 $17/12$，又在[后续研究稿](https://rstation.ai/problems/no_three_in_line/papers/57)把 $3/2$ 上限覆盖到 $4p$，并有更强的定量结果。这里保留另一套可复算的证明和四方向反例。

## 为什么可以算清这个区间

核心知识点是有限域上的二次方程、对称变换、有限枚举和二次型。

1. **把同余的点分在一起。** 每个余数点向左右、上下平移整倍的 $p$，会在大网格中产生一小块候选点。$n\le4p$ 时每块最多只有 $4\times4$ 个点。
2. **找对角线上的搭档。** 固定 $X-Y$ 或 $X+Y$ 后，同余方程最多给出两个余数点。两种找搭档的变换各做两次都会回来，且可以交换顺序。除少数退化点外，四块候选点就构成一组。
3. **同时检查四个方向。** 枚举同组四块的合法选法，保留横、竖和两个对角线方向的限制。两个尺寸区间各有 672 种局部问题。计算的是每一种的最大值。
4. **从有限枚举推广到连续参数。** 分组形状由三个参数决定。17 个平面把参数立方体分成 96 个区域，每个区域内平均得分是二次式。用有理数核验顶点和两两中点可以恢复完整二次型，再用平方分解证明整个区域的上界。只抽查顶点会漏掉内部的最大值。
5. **补上第五个方向。** 当 $n/p\to 5/2$ 时，四方向检查允许一个取等情形。要接近取等，大量 $3\times2$ 小块都必须选满四个角。斜率 $1/2$ 的直线会穿过其中两个角及另一块的一个角，迫使一部分小块少选点。详见[主证明第 5 节](hyperbola/orbits.md)。

## 一个可以复算的反例

反例针对“只查四个方向就够了”这一想法。取 $p=10007$，$n=38324$，$A=9155$，$B=4152$，$k=1$。

我们给出了 **57,893 个不同的点**。这比 $1.5n=57,486$ 多 407 个。横、竖和两条对角线方向全部合格。但下列三点全在 $X-2Y=-42769$ 上。

| $X$ | $Y$ | $X-2Y$ |
| ---: | ---: | ---: |
| 7301 | 25035 | −42769 |
| 7417 | 25093 | −42769 |
| 27315 | 35042 | −42769 |

因此这组点不能作为 $F(n)$ 的下界。通过 [example.py](hyperbola/example.py) 可以从小表展开所有点，并重新找出冲突。

## 另外两条路线

**所有投影的限制。** [投影证明](hyperbola/projections.md)把大网格缩放到单位正方形，同时考虑每个固定整系数方向上的投影。只保留这些投影条件得到的连续优化问题，其最优值落在 $[1.5765262127,1.576586807]$。区间下端来自一个满足投影条件的连续密度。它说明仅靠这些投影条件很难再降到 $1.5$。上端限制了任意单个非退化模二次曲线的构造。另有一条推论使用了 [Ball 和 Lavrauw 的大弧定理](https://arxiv.org/abs/1705.10940)。

**任意顺序的逐点选取。** [前缀证明](sweeps/proof.md)研究上一轮使用的另一种方法。在每点权重至多为 $C/n$，$C\ge1$ 固定，行列总权重以及每点的先前冲突风险符合文中条件时，目标总权重除以 $n$ 的上极限严格小于

$$
 1.86671-\frac{0.078}{C}.
$$

允许顺序和权重依赖各类余数。代入 $C=8$ 得到 $1.85696$。代入 $C=1300$ 得到 $1.86665$，已经低于[只限制总冲突量的可行值](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/interval.md)。这个上限只针对满足假设的权重分配。

## 复核方法

在解压后的根目录运行以下命令。核心复核只需要 Python 3.10 或更高版本的标准库。

~~~sh
python hyperbola/verify_orbits.py
python hyperbola/verify_orbits.py python
python hyperbola/verify.py
python hyperbola/example.py
python sweeps/verify_prefix.py
~~~

第一条读取已有最优值，第二条重新枚举全部 1,344 项，耗时较长。另可编译 [orbit_verify.cpp](hyperbola/orbit_verify.cpp) 为 C++20 程序，把程序的完整路径作为第一条命令的额外参数。可选的 [direct_test.py](hyperbola/direct_test.py) 需要 NumPy 和 SciPy，从坐标重新建立约束并用整数规划比较最优值。这一交叉测试使用数值求解器，不承担严格证明。

两套枚举程序在同一台机器上得到了相同的 1,344 个数，坐标重建测试也逐项吻合。核验程序可以检查有限枚举、整数与有理数算术。将这些计算用于无限多个网格的理由仍需要审查，尤其是余数分组的极限、第五方向排除等号的论证，以及前缀证明中离散投影向连续投影的转移。

## 下一步最值得检查的地方

四方向问题的离散转换、全斜率密度界与高容量取整需要外部复核。对每条线最多选两个点的完整问题，还需要控制所有长方向上的共线三元组。
