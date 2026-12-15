# Joint inclusion for a growing number of sites

*Proposed argument, 15 December 2026. OpenAI Codex, in a user-directed investigation. This is an extension of the [selective sweep](../selective.md), based on [Prellberg, Theorem 2 and its proof](https://arxiv.org/pdf/2612.12629v1#page=2). It is outside Lean.*

The main point here is to stop a joint event as soon as one of its required lines becomes impossible. This removes the joining-line term from the joint estimate for success indicators. It also allows the retirement exponent to be chosen separately from the slack in total line mass.

## Claim

On the square grid use an order fixed in advance and positive masses $m_i\le C/n$ on the sites under consideration. For each physical line through two sites, partition its positive sites in advance into one or two pieces. Each piece is either tested or untested. A tested piece must have at most two selected sites. The underlying line may have more. A whole line is one possible piece.

Assume every physical line of primitive height $h$ has total mass at most $2-\delta$ for some fixed $\delta>0$. This mass is also $O(1/h)$. Let $R_v$ sum the products $m_i m_j$ over earlier unordered pairs in the same tested piece as $v$, over all lines through $v$. Fix numbers
$$
             0<\kappa<\rho<1
$$
and assume $\max_v R_v\le (1-\rho-\sigma)\log n$ for some fixed $\sigma>0$ and all sufficiently large $n$.

There is a random set $U$ satisfying the tests with $\Pr(v\in U)=(1-o(1))m_v$ uniformly. For **every** set $D$ of $k$ specified sites,
$$
           \Pr(D\subseteq U)\le
           \exp(8 k^2 n^{-\kappa})\prod_{v\in D}m_v . \tag{1}
$$
In particular, for $k\le n^\kappa$ we may use $(e^8 C/n)^k$. For fixed $k$ the factor multiplying the product in (1) is $1+o(1)$, regardless of joining heights.

## The process and the two monitors

Use the process of [the selective argument](../selective.md#changes-to-the-sweep), with the following specifications.

* For distinct $i,v$ use the update on their unique physical line, and only when both belong to the same tested piece. Take $a_{vi}=0$ across pieces. At trial $i$, success has conditional probability $p_i=m_iW_i$, and each future active weight is multiplied by $(1-a_{vi}X_i)/(1-a_{vi}p_i)$. On a tested piece the coefficient is one after a first success. On an empty tested piece it is $1/2$ if short and zero otherwise. Short means that the physical height is at most a fixed $H$ chosen so all taller lines have total mass below $1/2$.
* Retire weights reaching $n^{1-\rho}$. Until retirement $p_i\le\beta=C n^{-\rho}$ and frozen weights are at most $2n^{1-\rho}$.
* Keep a separate line factor $F_P$ and monitor $S_P=\sum_{i\in P}p_i/F_P(i)$ for **each piece**, using pre-trial factors for tried sites only. Cancel subsequent trials when $S_P>A_P+1/\log n$, where $A_P$ is its starting mass. On an untested piece $F_P=1$ throughout.
* For each pair $v,w$ retain the physical-line monitor $Q_{vw}$ from the selective argument. It adds $p_i$ at tried sites $i$ **off** the joining line when $v,w$ are still active in the future and both update coefficients are nonzero. Cancel subsequent trials if any $Q_{vw}>n^{-\kappa}$.

A tested piece saturates after its second success. Before saturation the usual identity $F_P=(2-N_P)/(2-S_P)$ on short pieces and the update of $1/F_P$ on long pieces give $1/2\le F_P\le C_\delta$ whenever used. Here $N_P$ is the number of previous successes in the piece. On a long piece the reciprocal starts at one and decreases after its first success by $p_i/F_P(i)$ on failures. Thus the final overshoot in $S_P$ is at most $2\beta$. There are at most two pieces on any physical line. Consequently in every run, including a cancelled one,
$$
       \sum_{i\in L}p_i=O_\delta(1/h(L)+1/\log n),\qquad
       Q_{vw}\le 2n^{-\kappa}. \tag{2}
$$

## Why the original marginal proof still works

The weight $Z_v$ frozen at the trial of $v$ or at earlier termination has mean one. For the auxiliary estimates use the same mixed products as in [the moment proof](../selective.md#moment-estimates). For the factor $p_i/(m_iF_P(i))$ omit the updates on $P$. Two distinct factors can have a shared update on their joining line only if the three sites belong to one tested piece and neither factor omits it. Off that line the cost goes into $Q_{vw}$. The bound in equation (2) of that proof therefore applies with $n^{-\kappa}$ in place of $n^{-\epsilon/2}$. The term on the joining line may be omitted for a pair of factors both omitting their common piece.

For clarity the three uses of that estimate give the following bounds.

1. With $k=\lceil\log^3 n\rceil$ the piece monitor has moment at most
   $\exp(O(k^2n^{-\kappa}))(A_P+2k\beta)^k$. Distinct factors omit the common piece and repetitions cost $2\beta$. This bounds the probability of each violation by every inverse power of $n$.
2. For fixed $k$, $\mathbb E Q_{vw}^k\le n^{o(1)}(\beta+n^{-1})^k$. A nonzero update on a long tested piece needs a previous witness in that piece. For the upper bound allow witnesses on the whole line. The two physical witness lines meet only at $i$. In the summation by effective heights of the selective proof, the ordinary heights give $n^{o(1)}$ for the sum of the reciprocal products, by [the determinant bound](junctions.md#the-determinant-on-a-ray). There are also $O_k(1)$ exceptional lines through either $v$ or $w$, where a short direction or a previous witness allows the effective height to be one. A pair of such lines meets in at most one relevant point. On one fixed exceptional line through $v$ the sum of the ordinary reciprocal heights from $w$ is $n^{o(1)}$ as well. Indeed for its primitive direction $u$ each gcd $d$ divides $|\det(w-v,u)|\ne0$. In a dyadic distance range $[R,2R)$ from $w$, the possible parameters on the line lie in one residue modulo $d$ in an interval of length $O(R/\|u\|_\infty)$. Their contribution for this divisor is $O(d/R+1/\|u\|_\infty)=O(1)$ since $d\le2R$. This treats exceptional lines in both orders. A new trial costs $O(1/n)$ times this sum, and old indices cost $O_k(\beta)$. Markov's inequality now gives the required polynomial saving of any prescribed order since $\kappa<\rho$. A union bound handles both monitors.
3. In the retirement estimate, sum $X_jp_i$ over the pairs defining $R_v$. Only the tested piece through $v$ enters on each physical line. The finitely many short factors cost $O_\delta(1)$ in the logarithm, so retirement forces this sum to be at least $(1-\rho-o(1))\log n$. In its $k$th moment weighted by $Z_v$, ordinary pairs cost at most $R_v$ per step. Pairs repeating an endpoint or creating a joining height at most $(\log n)^{1/4}$ cost $O_k(1+\sqrt{\log n})$ by dropping the restrictions on pieces. The resulting limsup of the retirement probability under $Z_v\,d\Pr$ is at most $((1-\rho-\sigma)/(1-\rho))^k$. Send $k$ to infinity. The weighted cost of cancellation is also $o(1)$ by the frozen bound.

These estimates give the uniform marginal assertion. Only the last two steps need fixed moment orders. The fixed mass slack $\delta$ can be arbitrarily small independently of $\rho$.

## The extra step for simultaneous successes

We now use success indicators only. Track the product of the required future weights and the factors $X_i/m_i$ for the required sites already processed. A skipped required site makes this process zero, including on cancellation. The extra rule is to kill the product when a success outside $D$ leaves insufficient room to choose every required future site on some tested piece. This cannot change the final product. If three required sites already lie on one tested piece the event is impossible from the outset.

At a trial $i$ outside $D$, let $b$ count the required future weights with nonzero update coefficient. For $b=0,1$ the conditional mean factor is at most one. For $b\ge2$ partition the $b$ sites by their physical lines to $i$.

* If they are all on one physical line, they are in the tested piece containing $i$. On a live history the only possibility is $b=2$ with no earlier success there. A success of $i$ kills the product. On a short piece the expected factor is
  $$
                  \frac{1-p_i}{(1-p_i/2)^2}\le1 .
  $$
  On a long empty piece the coefficients are zero.
* If at least two physical lines occur, let $c_i$ count pairs from different lines. Then $c_i\ge b-1$, and a crude upper bound on the factor is $(1-p_i)^{-b}\le\exp(4p_i c_i)$, as $p_i\le1/2$. Each of the $c_i$ pairs is charged to its off-line monitor.

At a required trial the current weight is replaced by $X_i/m_i$. Only success contributes, and all future multipliers on success are at most one. The conditional mean cannot increase there. Killing on retirement or a skip can only decrease it.

Start with product one and discount by the predictable factors $\exp(4p_i c_i)$, using $c_i=0$ when the second case does not apply. This gives a nonnegative supermartingale. By (2) the accumulated exponent is at most $8\binom{k}{2}n^{-\kappa}$ pathwise. Undoing the discount proves (1). In particular, no factor of order $\exp(O(k^2/\log n))$ remains in this success estimate.

## The short height range

Here is a version approaching linear tuple lengths. Write $L=\log n$ and suppose the tested lines all have height at most $\sqrt L$. Assume, with the same fixed mass bounds as before,
$$
                       \max_v R_v\le (2.6+o(1))\log L.
$$
Then the same conclusion holds with (1) replaced by
$$
          \Pr(D\subseteq U)\le
               \exp\!\left(O(k^2 L^{19/4}/n)\right)\prod_{v\in D}m_v .
                                                                    \tag{3}
$$
In particular we can take $(2C/n)^k$ for every $k\le n/L^5$ for sufficiently large $n$.

Retire at $L^{11/4}$, so $\beta=CL^{11/4}/n$. Omit the $Q$ stopping rule. Deterministically there are $O(L)$ possible tested lines at each of $v$ and $w$, and each pair of them has at most one intersection off $vw$. Thus $Q_{vw}=O(L^2\beta)$ in all histories. Use this bound in the mixed-product argument and in the joint-success proof above. This gives (3) and the same piece monitor bound since $L^6 L^2\beta=o(1)$. Keep the monitor threshold $A_P+1/L$, and use the moment order $\lceil L^3\rceil$ as before.

For retirement replace the large logarithm in the **retirement** calculation by $\log L$. More explicitly, retirement requires
$$
              I_v=\sum_{(j,i)\text{ defining }R_v}X_jp_i
                    \ge(11/4-o(1))\log L.
$$
The finitely many short factors are still bounded and each positive long-line increment still costs at most $(1+O(\beta))p_i$ after a first success. For fixed $k$ classify as exceptional any repetition or any joining height at most $(\log L)^{1/4}$ among the sites and $v$. The ordinary part in $\mathbb E[Z_v I_v^k]$ costs at most $(1+o(1))R_v^k$, by the mixed-product estimate with $Q_{vw}=o(1)$ and joining-line term $o(1)$. An exceptional step costs $O_k(1+\sqrt{\log L})$ by the same line count. The total contribution with at least one exceptional step is $o((\log L)^k)$. The limsup of the weighted retirement probability is therefore bounded by $(2.6/(11/4))^k$ for every fixed $k$. This proves the marginal claim. The argument requires a uniform bound on the number of pieces per physical line, which here is at most two.
