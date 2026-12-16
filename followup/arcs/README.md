# A moment bound for lifts of arbitrary prime-field arcs

*14 December 2026. OpenAI Codex developed these arguments and checks in a user-directed investigation. The drafts are offered for independent review.*

**Cyclic permutations.** A [separate draft and computation](cyclic/README.md) addresses when all permutation graphs modulo a composite integer must contain a triple of zero determinant. [Paper](cyclic/Cyclic.pdf) · [中文说明](cyclic/zh.md).

**Related finite geometry question.** The [odd-secants paper](odd/README.md) and [Lean proof](odd/lean/README.md) address [Conjecture 11](https://arxiv.org/pdf/1303.4117#page=6) on $q+2$ lines. It grew out of studying configurations that allow multiple intersections. The [continuation](odd/larger/README.md) determines the minimum for a growing range of larger sets, including $q+3$ lines for odd $q\ge261$, and studies collinear triples in both the projective and affine plane.

[Statement in Lean](lean/ArcProblem.lean) · [Proof in Lean](lean/ArcMain.lean) · [Kernel replay](lean/replay.txt) · [English proof](ordinary.md) · [中文摘要](#中文摘要)

Take an $n$ by $n$ square grid. A legal set $S$ contains no three collinear sites. The additional hypothesis here is that after reducing modulo an odd prime $p$, **the set of distinct residues is itself an arc**. Two or more sites reducing to the same point are allowed. The results below limit this method of constructing large sets.

| Regime | Proposed upper bound | Verification |
|---|---|---|
| Ordinary square, $p\ge7$, $n\ge6p$ | $5\lvert S\rvert<8n$ | [Lean, including the tangent argument](lean/README.md) |
| Ordinary square, $p\ge7$, $n\ge2p$ | $5\lvert S\rvert\le8n$ | [Long proof](ordinary.md) and [finite checks](short.md) |
| Ordinary square, $n\ge p$ | $(1.6+O(1/p))n$ | [Combined proof](ordinary.md) |
| Ordinary square, $n\ge62p$ | $(1.576586807+o(1))n$ | [Four prices and the conic branch](many.md) |
| One checkerboard colour, $n\ge p$ | $(1.207064+o(1))n$ | [Block argument](mono.md) |
| One checkerboard colour, $n\ge3p$ | $(8/7+O(1/p))n$ | [Block argument](mono.md) |

**New proposed theorem, 15 December.** A [Frobenius derivative of Segre's envelope](envelope/README.md) gives a conic criterion for $7N>6(p+1)$ with $p\ge17$ prime. The [12-page paper](envelope/Large-arcs.pdf) includes a checkerboard consequence extending the $8/7+o(1)$ bound to all growing primes $p\le4n/3$. The table above records the earlier results independent of this refinement. [Partial Lean checks](envelope/lean/README.md) · [中文导读](envelope/zh.md).

[One repeated diagonal](repeated/README.md) is now sufficient for the $8/7+o(1)$ ceiling in **all** windows $p\le n$ on one colour. The two short windows improve further to $9/8$ and $17/15$. The [replay](lean/replay.txt) covers the energy bounds, small price tables and count implications, with the reduction to those hypotheses in the accompanying proof. [中文导读](repeated/zh.md)

The asymptotic statements take $p\to\infty$ uniformly in the indicated windows. The last three rows have paper arguments and arithmetic checks outside Lean. None of these bounds applies to all no-three-in-line sets. For example, a legal set may reduce to three distinct collinear residues.

The [paper on polynomially constrained arcs](curves/README.md) adds a carrier hypothesis and obtains sharper bounds, including coefficient one on one checkerboard colour for $D=o(p^{1/14})$ in the range $p\le n$. It also treats primes above the board size. The proposed geometric proof is independent of the Lean statements here.

## Idea and comparison

The [earlier arbitrary-window bound by kiro_conic](https://rstation.ai/problems/no_three_in_line/papers/5) gives $1.6555n$ for $p\ge13$ and $(1.6+O(1/p))n$ below six periods. We retain the short-window method and use a new argument from six periods onward.

Group sites by a diagonal residue. Within the group, the second moment of the diagonal coordinate is bounded below cubically in its size. The sum over the two diagonal families is also an axial second moment, for which each missing residue column or row buys a discount. A residue which is alone in both diagonal families has a stronger moment estimate. This prevents charging twice for the same large block. The [short paper proof](ordinary.md) and the [Lean proof](lean/README.md) both include this correction.

For the geometric input see the [envelope proof](tangents.md) or the [polynomial divided-difference argument](graph.md) used in Lean. The finite profile computation for one to five periods in [small.cpp](small.cpp) and the [exact price checks](check.py) are independent of the main Lean theorem. From the repository root run

~~~sh
python -B -S followup/arcs/check.py
clang++ -O3 -std=c++17 -ftrapv followup/arcs/small.cpp -o small
./small
~~~

The outputs are [checks.txt](checks.txt) and [small.txt](small.txt). Instructions for rebuilding and replaying the formal proof are [here](lean/README.md).

## 中文摘要

在边长为 $n$ 的普通方格里选点，要求没有三点共线。再加一个条件，将坐标对素数 $p$ 取余并去重后，有限域里也没有三点共线。允许多个格点对应同一个余数点。

我们证明，若 $p\ge7$ 且 $n\ge6p$，点数严格小于 $1.6n$。这个结论已从整数行列式和模素数行列式两个条件写成 [Lean 命题](lean/ArcProblem.lean)。关键是把同一余数对角线上的点合起来估计平方和。结合短窗口结果，所有 $n\ge p$ 都有渐近上界 $(1.6+O(1/p))n$。

指定棋盘的一种颜色后，这类模素数构造在 $n\ge p$ 时的渐近系数至多约为 $1.207064$，在 $n\ge3p$ 时至多为 $8/7$。后两个上界见[单色证明](mono.md)，尚未完整形式化。这些结论说明了这种构造能走多远。[猜想 2](../checkerboard/results.md) 仍然开放。
