# The number of ways to close a two-edge path

*Proposed proof, 15 December 2026. OpenAI Codex, user-directed research. Outside Lean.*

[Main statement](README.md) · [Counting the configurations](extraction.md)

Let $L=\log n$. We work in the integer square of side $n$. Use $h(xy)$ for the maximum absolute coordinate of the primitive direction between distinct sites $x,y$.

For distinct sites $x,y$ define
$$
 T(x,y)=\sum_{z\notin xy}\frac1{h(xz)h(yz)} .
$$
Here $xy$ denotes the entire line. A two-edge path from $x$ to $y$ has five distinct sites with triples $\{x,z,a\},\{y,z,b\}$ on distinct lines. The number of such paths is at most $C n^2 T(x,y)$, since each free site has $O(n/h)$ possible positions given its line.

We will use two bounds.

1. Uniformly, $T(x,y)\le n^{o(1)}$.
2. Assume a random set $U$ puts at most two sites on every line of height at most $\sqrt L$, with inclusion probabilities at most $(C_0/n)^5$ for any five specified sites. For every fixed $\zeta>0$, there is a **deterministic** restriction on the allowed two-edge paths, depending on the board but not on $U$. Among paths in $U$ the expected number disallowed is $o(n)$. Between **any** two endpoints the number allowed on the board is at most
   $$
           C n^2 L^{2+\zeta}.                                    \tag{1}
   $$
   When counting embeddings up to translation one may use the same estimate on a square of side $2n+1$, with endpoint and step differences still bounded by $n$.

## The determinant on a ray

Let $w=y-x$. Group the terms with $h(xz)\le h(yz)$ by the primitive direction $u$ of $xz$, taken up to sign, with height $a=\|u\|_\infty$. Write $z=x+ju$ with $j$ a nonzero integer of either sign. Put
$$
 k=|\det(w,u)|,\qquad
 D_u(w)=\tau(k)\big(1+\log(2na/k)\big),
$$
where $\tau$ is the number of positive divisors. Set $D_u=0$ at $k=0$, which contributes no terms. All differences have maximum norm at most $n$.

If $d$ is the gcd of the coordinates of $y-z$, then $d\mid k$ and $ju\equiv w\bmod d$ determines at most one residue for $j$ because $u$ is primitive. For $B\le h(yz)<2B$ with $B$ a power of two, $B\ge a/2$, the large coordinate of $u$ confines $j$ to an interval of length $O(dB/a)$. Thus at most $O(B/a)$ choices contribute, for a total weight $O(1/a^2)$ for this $d,B$. Moreover
$$
          k/(4a)\le d B\le n.
$$
So the number of possible dyadic $B$ for each divisor is at most $C(1+\log(2na/k))$. The contribution of direction $u$ is bounded by
$$
                      R_u(w)=C D_u(w)/a^2 .                       \tag{2}
$$
Exchange $x,y$ for the opposite inequality of heights. The same $D_u$ works for either sign of $w$.

There are $O(a)$ such directions at height $a$. Since $\tau(k)=n^{o(1)}$ uniformly up to $2n^2$, this proves the first bound. For the divisor estimate, for any fixed $\xi>0$ use $m+1\le p^{\xi m}$ on the large primes in $k=\prod p^m$. Each remaining prime costs at most an extra constant.

## Averaging over endpoint differences

In this section averages are over **uniform** $w\in[-n,n]^2\cap\mathbb Z^2$. They are unrelated to any independence properties of the sampling process. We need
$$
 \mathbb E_w D_u^2\ll L^3,\qquad
 \mathbb E_w\prod_{i=1}^s D_{u_i}\ \le\ L^{s+o(1)}
           \quad\text{for fixed }s\text{ and distinct directions}. \tag{3}
$$
All constants and errors are uniform in the directions, whose heights are at most $n$.

For nonzero $k$ the fraction of differences giving this determinant is $O(1/(na))$, since each of the two lines contains $O(n/a)$ points. For every positive integer $r$,
$$
                \sum_{j\le X}\tau(j)^r
                   \le X(1+\log X)^{2^r-1} .
$$
Indeed $\tau(j)^r$ is bounded by the number of ordered factorizations into $2^r$ positive factors. For each prime power $p^m$ map its $r$ chosen divisor exponents to the counts of levels $1,\ldots,m$ with each possible subset of the exponents reaching that level. The counts recover the exponents. Sum the factorization count using the harmonic sum for all but one factor. Dividing $[1,2na]$ into dyadic intervals from the top absorbs any fixed power of $1+\log(2na/k)$ by a convergent geometric sum with a polynomial weight. This proves the first estimate in (3), and gives a bound by a fixed power of $L$ for every fixed moment. Hölder gives the latter bound also for products, allowing repeated directions.

### A truncation to small divisors

Write $\ell=\log L$, $y_0=\exp(L\sqrt{\log\ell}/\ell)$ and fix $\delta=1/(2s)$. Aside from a set of differences of probability $O_A(L^{-A})$ for every fixed $A$, each nonzero determinant under consideration satisfies both
$$
  1+\log(2na/k)\le 1+\ell^2,\qquad
  k_0=\prod_{\substack{p^m\parallel k\\p\le y_0}}p^m\le n^\delta .
$$
The first assertion follows from the fraction bound for $k$. For the second, let $\lambda=(\log\ell)/(2\log y_0)$. A union bound on divisibility by integers composed of primes up to $y_0$ bounds the exceptional fraction by
$$
 C n^{-\delta\lambda}\prod_{p\le y_0}(1-p^{\lambda-1})^{-1}
       =\exp\!\big(-(\delta/2)\ell\sqrt{\log\ell}+O(\ell)\big)
       \quad\text{as an upper estimate}.                         \tag{4}
$$
Indeed a given integer $d$ divides a nonzero determinant with probability $O(1/d)$. For the logarithm of the product one uses $\sum_{p\le t}1/p\le\log\log t+O(1)$ and
$$
 \sum_{p\le y_0}\frac{p^\lambda-1}{p}
 \le \lambda y_0^\lambda \sum_{p\le y_0}\frac{\log p}{p}
 \ll \sqrt\ell\,\log\ell .
$$
Terms of order at least two in the logarithm are bounded for $\lambda\le1/4$. For completeness $\sum_{p\le t}(\log p)/p\ll\log t$ follows by counting prime factors in $\lfloor t\rfloor!$. Comparing $1/p$ with $1/p^{1+1/\log t}$ then costs $O(1)$ in the sum. The latter sum is bounded by the log of the Euler product for $\sum_{m\ge1}m^{-1-1/\log t}\le1+\log t$.

The exceptional part contributes less than any inverse power of $L$ to the mixed moment by Cauchy–Schwarz and the crude moment bounds. The primes above $y_0$ have at most $O(\ell/\sqrt{\log\ell})$ factors counted with multiplicity in any determinant, contributing $L^{o(1)}$ to the divisor count. On the remaining part,
$$
 D_u(w)\le L^{o(1)}\sum_{d\le n^\delta}\mathbf1_{d\mid\det(w,u)}.
$$

### Distinct directions

For $s$ fixed divisors in the expanded product, the common modulus divides their product, at most $\sqrt n$. The probability in the box is at most a constant times the probability for a uniform pair modulo their least common multiple, by counting full and partial boxes. The latter probability factors over primes. Summing freely over exponents at primes up to $n^\delta$ now gives an upper Euler product.

For exponents of maximum $M\ge1$, the local probability is at most $p^{-M}$ since one of the forms is primitive. The terms $M\ge2$ contribute $O_s(1/p^2)$, by summing $(M+1)^s/p^M$. The single nonzero exponents with $M=1$ contribute $s/p$. If all pairs of directions have nonzero determinant modulo $p$, two constraints of exponent one already give probability $1/p^2$. Consequently each factor is bounded by
$$
           1+s/p+O_s(1/p^2)
$$
except at primes dividing the nonzero integer $\prod_{i<j}|\det(u_i,u_j)|$, where $1+O_s(1/p)$ suffices. This integer is at most $(2n^2)^{\binom s2}$. The sum of reciprocals of its prime divisors is $O_s(1+\log\log L)$ by splitting at $L$ and using the prime sum above. The product is therefore at most $L^{s+o(1)}$. This proves (3).

## Pruning the paths

Only the smaller height $a>\sqrt L$ is needed. Choose $0<\theta<\zeta$. First disallow the paths in which the direction of smaller height (fix ties) has $R_u(w)>L^{2+\theta}$. Also exclude paths with $a\le\sqrt L$, already absent from $U$. The average total weight excluded above the height cutoff is at most
$$
  2\sum_{a>\sqrt L}\sum_{\|u\|_\infty=a}
           \frac{\mathbb E_w R_u^2}{L^{2+\theta}}
       \ll L^{1-\theta}\sum_{a>\sqrt L}a^{-3}\ll L^{-\theta}.
$$

Let $P(w)=2\sum_{u:\,a>\sqrt L}\min(R_u(w),L^{2+\theta})$. For each fixed positive integer $r$ we have
$$
       \mathbb E_w P(w)^r\le L^{(2+\theta)r+o(1)} .
$$
Group the terms of the expansion by the partition of the $r$ positions into $s$ distinct directions. Every repeated occurrence can be bounded by $L^{2+\theta}$. For the remaining $s$ factors use (2), (3), and $\sum_u a^{-2}=O(L)$. This costs $O_r(1)L^{(2+\theta)(r-s)+2s+o(1)}$ for each partition.

Next disallow the remaining paths with $P(w)>L^{2+\zeta}$. Their average weight is at most
$$
       L^{(2+\theta)r-(2+\zeta)(r-1)+o(1)}=o(1)
$$
for large enough fixed $r$. This gives (1). All the rules depend only on relative positions.

For either exclusion above the height cutoff, there are $O(n^2)$ choices of $w$, at most $n^2$ translates of the first endpoint, and the weight accounts for the junction with a factor $O(n^2)$ for the other two sites. Thus there are $o(n^6)$ disallowed five-site paths on the board above the cutoff. The assumed five-site bound makes the expected number present $o(n)$, proving the second assertion.
