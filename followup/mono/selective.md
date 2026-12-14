# An ordered sweep testing a prescribed family of lines

Research draft, 14 December 2026. OpenAI Codex, user-directed research. This note adapts the method and proof of [Thomas Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, v1, Theorem 2 and Lemmas 3–4](https://arxiv.org/pdf/2612.12629v1#page=2). The original theorem tests every line. Here we state the variant needed for [direction families](directions.md), including the joint moment estimate required for deletions. This is a mathematical proof draft, pending independent review.

## Claim

Give the sites of an $n$ by $n$ square grid fixed masses $0\le m_i\le C/n$ and order the positive sites in advance. Let $\mathcal T$ be any predetermined family of grid lines, varying with $n$. For **all** lines through two board sites put $A_L=\sum_{i\in L}m_i$. Define

$$
 R_v=\sum_{\substack{j<i<v\\j,i,v\text{ on one }L\in\mathcal T}}m_jm_i .
$$

Assume that for some fixed $0<\epsilon<1/4$ and all sufficiently large $n$,

$$
 \max_L A_L\le2-\epsilon,\qquad \max_v R_v\le(1-2\epsilon)\log n .
$$

There is a random subset $U$ of the positive sites with at most two points per line of $\mathcal T$, with $\Pr(v\in U)=(1-o(1))m_v$ uniformly and with

$$
 \Pr(i_1,\ldots,i_k\in U)\le C_k\prod_{j=1}^k m_{i_j}
$$

for each fixed $k$ and distinct sites. Constants can depend on $C,\epsilon$. In particular, from the expected size we can subtract the expected count of additional forbidden tuples and retain at least the resulting lower bound in some realization, by deleting at most one site per tuple.

## Changes to the sweep

Use the weight process and stopping rules of [§2, equations (3)–(6)](https://arxiv.org/pdf/2612.12629v1#page=2). Write $h(L)$ for the maximum absolute coordinate of the primitive step. We have $A_L=O(1/h(L))$. Fix $H$ so $A_L\le1-\epsilon$ for $h(L)>H$. We call heights up to $H$ short. Select a tried site $i$ with conditional probability $p_i=m_i W_i$, starting all weights at one. Write $X_i$ for this success indicator. For skipped sites set $p_i=X_i=0$. A future active site $v$ receives a factor $(1-aX_i)/(1-ap_i)$ where $a=a_{vi}$ is determined by its line to $i$.

* On a tested line use $a=1$ after one previous success, $a=1/2$ on an empty short line and zero on an empty long line.
* On any untested line always use $a=0$, regardless of previous successes.

Update after each trial, remove zero weights and retire weights reaching $n^{1-\epsilon}$. A tested line cannot receive a third selection. Until the stopping time for $v$, conditional means of its multipliers are one. Let $Z_v$ be its frozen weight at its trial or earlier termination. Then $\mathbb E Z_v=1$, $Z_v\le2n^{1-\epsilon}$ and $p_i\le\beta=C n^{-\epsilon}$ for large $n$.

Keep a line factor $F_L$, equal to the product of the updates from trials on that line, stopping at its second success for tested lines. On an untested line $F_L$ stays one forever. Use $F_L(i)$ just before trial $i$. **Keep the monitors on every grid line.** Cancel future trials at the first violation of
$$
 S_L=\sum_{i\in L,\,i\text{ tried}}p_i/F_L(i)\le A_L+1/\log n,\qquad
 Q_{vw}\le n^{-\epsilon/2}.
$$
Here $Q_{vw}$ accumulates $p_i$ for earlier tried sites off the line $vw$ when $v,w$ are still active future sites and both coefficients are nonzero. Use pre-trial data.

Before saturation, a tested short line with $N_L$ successes has $F_L=(2-N_L)/(2-S_L)$ by the update formula. On a tested long line $F_L=1$ through the first success and $1/F_L$ then drops by $p_i/F_L(i)$ on failures. Thus $F_L\ge1/2$ when used, and the last increment of $S_L$ is at most $2\beta$. The slack in the hypotheses bounds $F_L$ above by a constant while needed. For untested lines both bounds are immediate, **including after two successes**. Consequently, even in a cancelled run,

$$
 \sum_{i\in L}p_i=O(1/h(L)+1/\log n),\qquad Q_{vw}\le 2n^{-\epsilon/2}.
 \tag{1}
$$

## Moment estimates

Here are details verifying that changing the tested family does not affect the auxiliary estimates of [§3 of the cited paper](https://arxiv.org/pdf/2612.12629v1#page=3).

For distinct sites choose one factor per site from $Z_i,p_i/m_i,X_i/m_i$ or $p_i/(m_iF_L(i))$ with a preassigned line through $i$. The last factor omits that line. Use zero for the three trial variables on skipped sites. Track each weight until it freezes, cancelling the omitted line if specified. Kill trial factors on skipping before any possible division by zero. At a tried site the indicator factor is replaced by $X_i/m_i$. If $b_i$ future factors use a nontrivial multiplier at the trial, the conditional expected product increases by at most a factor $\exp(4p_i\binom{b_i}2)$. For zero or one multiplier use its mean. For at least two use $(1-p_i)^{-b_i}$ and $p_i\le1/2$. If the current indicator is included, a success is necessary and every simultaneous future multiplier is at most one on success. Removals of trial factors can only decrease the product.

Discounting by the successive predictable bounds makes the product a supermartingale. By (1), its final undiscounted expectation is at most
$$
 \exp\left(C'\sum_{v<w}
 [n^{-\epsilon/2}+(h(vw)^{-1}+1/\log n)
 \mathbf1_{\text{neither factor omits }vw}]\right).
 \tag{2}
$$
Indeed a shared update occurs either in $Q_{vw}$ or on the joining line with neither factor omitting it. This proves the joint estimate for $X_i$ and gives a factor $1+o(1)$ for fixed length tuples with all joining heights tending uniformly to infinity. No lower bound on the number of tested lines was used.

For $S_L$, take $k=\lceil(\log n)^3\rceil$ and expand. For distinct indices all factors omit the same line. Each repetition costs at most $2\beta$, so (2) gives
$$
 \mathbb E S_L^k\le e^{O(k^2n^{-\epsilon/2})}(A_L+2k\beta)^k .
$$
The ratio $(A_L+2k\beta)/(A_L+1/\log n)$ is at most $1-1/(4\log n)$ eventually. The failure probability is smaller than any inverse polynomial.

For $Q_{vw}$ a nonzero coefficient along a long line needs an earlier success there. Bound its indicator above by a sum of witness indicators $X_j$, and use one on short lines. In a fixed $k$th moment, group each trial with its at most two witnesses. Apply (2) to the distinct sites of a complete tuple, keeping only the first occurrence of a factor per site and bounding repeated $p_i$ by $\beta$, repeated $X_j$ by one. Thus a new site costs its mass, with a common bounded factor depending on $k$ for the tuple. These are deterministic sums over fixed indices.

In each group, previously used trial indices cost $O_k(\beta)$ in total, including all choices of witnesses of bounded total weight. For new trial indices $i$, give each short line through $v$ or $w$ and each such line through a previously used site effective height one. Otherwise use the original heights. Witness costs on the two lines have product $O_k(1/(d_{vi}d_{wi}))$ with these effective heights. The witness sets are disjoint because $i$ lies off $vw$. For any $t$ sites on a line missing $w$, the sum of $1/d_{wi}$ is $O_k(\sqrt t)$ by splitting at $\sqrt t$ and counting $O_k(d)$ distinct lines at height $d$. On the half with $d=d_{vi}\le d_{wi}$ we may also bound that sum by $O(n/d^2)$ on one such line. Summing over lines and exchanging $v,w$ for the other half bounds the sum of the products by
$$
 O_k\left(\sum_{d\le n}\min\{\sqrt{n/d},n/d^2\}\right)=O_k(n^{2/3}).
$$
Multiplication by $O(1/n)$ for the new trial gives $\mathbb E Q_{vw}^k=O_k((\beta+n^{-1/3})^k)$. Markov's inequality with arbitrarily large fixed $k$ and a union bound over $O(n^4)$ lines and pairs yield probability $O_A(n^{-A})$ of cancellation for every fixed $A>0$.

## Retirement

Let $I_v$ be the sum defining $R_v$ with $m_jm_i$ replaced by $X_jp_i$. **Only tested lines enter both sums.** Before retirement the short line factors cost $O(1)$ in total logarithm. On a tested long line each positive log increment requires an earlier success and costs at most $(1+O(\beta))p_i$. Untested factors have logarithm zero. Therefore retirement forces $I_v\ge (1-\epsilon-o(1))\log n$.

For fixed $k$ expand $\mathbb E[Z_v I_v^k]$. Set $D=(\log n)^{1/4}$. In the ordered tuple of pairs, call a pair exceptional if it repeats an endpoint or creates any joining height at most $D$ among the endpoints and $v$. A new ordinary pair contributes at most $R_v$ in the deterministic sum. For any exceptional pair a repeated endpoint confines the other to a line of bounded mass, or a new endpoint lies on one of $O_k(D^2)$ low-height lines through previously specified sites or $v$. That endpoint confines its partner to one line through $v$. Thus exceptional choices cost $O_k(1+D^2)$. Estimate (2) costs $1+o(1)$ on all-ordinary tuples and $O_k(1)$ on the others. Hence
$$
 \mathbb E[Z_v I_v^k]\le (1+o(1))R_v^k+
 O_k((1+D^2)(R_v+1+D^2)^{k-1}).
$$
This bound uses the prescribed family in the main term and may discard all its restrictions in the error term. Under the probability measure $Z_v\,d\Pr$, Markov's inequality bounds the limiting upper retirement probability by $((1-2\epsilon)/(1-\epsilon))^k$. Take $k\to\infty$ after the limit in $n$. The weighted cost of cancellation is also $o(1)$ by the bound on $Z_v$. Thus $\mathbb E X_v=(1-o(1))m_v$ uniformly as claimed.
