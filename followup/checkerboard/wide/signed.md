# A strict integer bound on the checkerboard

*14 December 2026. Research draft prepared by OpenAI Codex in a user-directed investigation. The formal proof and the identification with the original problem are offered for review. No claim of priority.*

## Result

Take the sites $0\le i,j<n$ with $i+j\equiv e\pmod2$, $e=0,1$. Place a set of $K$ points, with at most two on each row, column and diagonal of slope $\pm1$. Let $\alpha$ be the middle root of
$401z^3-1744z^2+2240z-768$, approximately $1.57682339687380845$.

**Theorem 1.** For every $n\ge1$, except $(n,e)=(5,1)$,

$$
 K < n\alpha-\frac{1}{3000\sqrt n}.
 \tag{1}
$$

This holds even with integer multiplicities if $n\ge2$. On the exceptional board the maximum is 8, above $5\alpha$, even with no three collinear in any direction. In particular the integer maximum is at most $\lfloor n\alpha\rfloor$ everywhere else.

**Theorem 2.** Suppose nonnegative real weights of total $K$ obey the same four line constraints. Let $q\ge1$ be an integer such that every weight is a multiple of $1/q$. For $n\ge1$,

$$
 U=n\alpha-K+2/n>0,\qquad
 1<2700^2 q^3 n U^2.
 \tag{2}
$$

Consequently $K\ge n\alpha-C/n$ implies $n<2700^2 q^3(C+2)^2$. The common denominator of any such packing is $\Omega_C(n^{1/3})$ for fixed $C$. In particular this applies to rational optimizers given the [separate two-sided fractional estimate](finite-rate.md). Equations (1) and (2) do not require that estimate. They bound a finite-size deficit and leave the matching all-direction integer lower bound in [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open.

The [formal statements](../lean/IntegerGap.lean) include the exact maximum with the determinant condition, the four-direction implication for subsets, and the unique exception. See also [the multiplicity version](../lean/BillBound.lean) and [the denominator theorem](../lean/Denominator.lean). The [first argument](integer-gap.md) used different sectors and a refined midpoint estimate. Here we use a simpler midpoint bound and remove a large common factor from a cubic norm.

## 1. Two prices, two counts

Use $t$ in $(0.57609,0.57610)$ with $t^3+12t^2+24t-18=0$. Define

$$
\begin{aligned}
 p&=(411-252t-34t^2)/1203,& h&=(342-438t-40t^2)/1203,\\
 g&=(450+690t+74t^2)/1203,& l&=(26976+28050t+2677t^2)/55338,\\
 c&=(1+p)/2-h,& d&=(1+p)/2+h,\\
 \alpha&=2-2p,& \gamma&=2(1-p-2h).
\end{aligned}
$$

The root identification follows by substitution and root ordering as in [Prellberg.lean](../lean/Prellberg.lean). Here $(1-2h-l)^2-(g-l)^2=h^2/4$.

We vary the axis $L=l+s$ of the parabolas for $|s|\le1/50$. The following local calculation works throughout the rectangle

$$
 .211\le p\le.212,\quad .063\le h\le.064,\quad
 .724\le g\le.725,\quad .775\le L\le.820.
$$

Put $j=1-2h-L$, $r(y)=\min(y,0)(\min(y,0)+j)$ and set

$$
\begin{aligned}
 B&=(c-p)(2L-c-p), & A(x)&=B+(L-p)(x-c),\\
 V(x)&=((x-L)^2-(g-L)^2)/2, & W(x)&=V(p)+h^2/8+(p-L)(x-p),\\
 P(x)&=\max(0,A(x)-r(x-c)-r(d-x)),\\
 Q(x)&=\max(0,W(x),V(\min(x,L))),\\
 T_L&=2B+2h(L-p)+W(p),&
 T'_L&=T_L+(j^2-(g-L)^2-h^2/4)/2.
\end{aligned}
$$

At a site use the two absolute axial coordinates $|(2i+1-n)/n|,|(2j+1-n)/n|$, sorted as $a\ge b$. Write $x=1-(a+b)/2$ and $z=1-(a-b)/2$. Thus $x\le z\le1$, $x+z\ge1$. Put the site in class 0 when $x\ge c-.05$ and $z\le d+.05$, and in class 1 otherwise. Let $J$ be the mass in class 1. **The partition is independent of $s$.**

The four prices satisfy

$$
 P(x)+P(z)+Q(x+z-1)+Q(1+x-z)\ \ge\
 \begin{cases} T_L&\text{in class 0},\\ T'_L&\text{in class 1}.\end{cases}
 \tag{3}
$$

Here are details of the local inequality, also checked in [Cover.lean](../lean/Cover.lean). In class 0 the two corrections to $A$ at each point are nonpositive since $j\ge.05$. Use $A(x)+A(z)+W(x+z-1)=T_L$.

For class 1 put $G(y)=y(y+j)-r(y)-r(2h-y)$. It vanishes for $y\le0$, equals $y(y+j)$ on $[0,2h]$ and continues with slope $4h+2j$ to the right of $2h$. Subtracting the two gains $G(x-c)$ and $G(d-z)$ from the two unclipped $P$ prices, then adding $V(x+z-1)$ and $V(1+x-z)$, gives exactly $T'_L$. The gains pay for replacing $V$ by $Q$.

Indeed $V(y)\le Q(y)$ up to $2L-g$. If the smaller argument $x+z-1$ exceeds this threshold, then $x-c\ge.28$ and $G(x-c)\ge.126\cdot.18+.04>(.225)^2$, enough for both raw prices. If only the larger argument $y=1+x-z$ exceeds it, take $v=d-z$ when $x<c-.05$ and $v=x-c$ otherwise. The bounds above imply

$$
 L-g\le y-L\le\min(v+j,v+L-g).
$$

In particular $v\ge0$. For $v\le2h$ the two factors of $2V(y)$ are bounded by $v$ and $2(v+j)$. For $v\ge2h$ use $V(y)\le(1-L)^2/2\le2h(1-L)\le G(v)$. This proves (3).

## 2. Passing to integer levels

Write $T=T_l$, $\sigma=2+g-3p-2h$ and $\delta=1-2h-g$. Then $T_L=T+s\sigma$ and $T'_L=T+s\sigma-s\delta$. We use

$$
 4\int_0^1 (P+Q)=\alpha(T+s\sigma)-s\delta\gamma.
 \tag{4}
$$

To verify the integral, split $P$ at $p,c,d$ and $Q$ at $p-h/2,p+h/2,g$. The value at $s=0$ is the mass identity of [Optimum.lean](../lean/Optimum.lean). The price integrals are affine in $L$ on this rectangle. Subtracting the proposed derivative from the actual derivative gives
$2g^2+4gh+4gp-4g+4h^2-4h-3p^2+2p+1$, which reduces to zero by the cubic. See [Bias.lean](../lean/Bias.lean).

Fold each price to $F(v)=P(1-|v|)$ or $Q(1-|v|)$. The first folded price plus $v^2$ is convex and the second folded price is convex. Equivalently the corresponding midpoint inequalities follow from [Curvature.lean](../lean/Curvature.lean). Within each family the normalized levels have spacing $2/n$. Integrating about each level over a cell of radius $1/n$ costs at most $1/(3n^2)$ per diagonal level before multiplying by two. The cells are disjoint within a family and lie in $[-1,1]$. The two diagonal families together have at most $2n$ levels. From (3) and (4), writing $D=n\alpha-K$ and $E=J-n\gamma$, we obtain

$$
 -s\delta E\le (T+s\sigma)D+4/(3n).
 \tag{5}
$$

We have $.79\le T\le.81$, $0\le\sigma\le2$ and $\delta\ge.147$. First use $s=0$ to get $D\ge-1.7/n$. Choose $s$ of magnitude $1/50$ making the left side nonnegative. The right side is at most $.85D+4/(3n)$ for $D\ge0$ and $.75D+4/(3n)$ otherwise. Consequently

$$
 U=D+2/n>0,\quad |D|\le6U,\qquad |E|\le300U .
 \tag{6}
$$

The formal proof in [Sector.lean](../lean/Sector.lean) chooses a single integer label per site and sums both inequalities over the very same packing.

## 3. The primitive cubic form

First suppose $K,J$ are integers and write $k=K,\ j=J$. Set $w=t+4$, so $w^3-24w+14=0$. The identities

$$
104-57\alpha+17\gamma=8w,\qquad
108\alpha+10\gamma-208=8(w^2-24)
$$

explain the choice $a=8n,\ b=104n-57k+17j,\ c=108k+10j-208n$ in this section. The determinant of multiplication by $aw^2+bw+c$ in the cubic algebra equals

$$
196a^3+336a^2b+576a^2c+42abc+48ac^2-14b^3-24b^2c+c^3=-7218H
$$

where

$$
H=19j^3-61j^2k+88j^2n-315jk^2+1056jkn-960jn^2+
633k^3-3864k^2n+7488kn^2-4608n^3.
$$

The only zero of $H$ modulo 5 is $(0,0,0)$, checked on $5^3$ triples. Homogeneity and descent now give $|H|\ge1$ when $n>0$. This removes the common factor 7218 before estimating the norm.

For $B_1=57D+17E$ and $B_2=-108D+10E$, direct expansion gives

$$
 -7218H =
 \big[8n(3w^2-24)+wB_1+B_2\big]
 \big[(w^2-24)B_1^2-wB_1B_2+B_2^2\big].
$$

If $U>n/1000$, (2) for $q=1$ is immediate. Otherwise the first factor has magnitude at most $312n+153|D|+88|E|\le350n$. The coefficients of $D^2,DE,E^2$ in the other factor are

$$
 3249w^2+6156w-66312,\quad
 1938w^2+1266w-48672,\quad
 289w^2-170w-6836 .
$$

Their magnitudes are bounded by $30000,2300,1563$ on $[4.576,4.577]$. By (6) the magnitude of this factor is at most $146000000U^2$. Thus $7218\le350\cdot146000000\,nU^2$ gives (2). To allow denominator $q$, apply the same integer calculation to $(qn,qK,qJ)$ with errors $qD,qE$ and allowance $qU$. See [Volume](../lean/Volume.lean), [NormIdentity](../lean/NormIdentity.lean) and [NormBound](../lean/NormBound.lean).

## 4. A finite calculation covering every remaining side

For $q=1$ a failure of (1) would give
$1/(2700\sqrt n)<U\le 1/(3000\sqrt n)+2/n$.
Hence $\sqrt n<54000$ and $n\le2^{32}$. It is unnecessary to loop through these side lengths.

Take $M=10^{24}$, $A=1576823396873808450546493$ and $G=1322804259402982144544651$. Both $|A-M\alpha|$ and $|G-M\gamma|$ are less than 1 by the cubic root enclosure in [Quantized.lean](../lean/Quantized.lean). For each dyadic band $L\le n\le H=2L$ put $T=\lceil\sqrt H\rceil$ and $\Delta=An-Mk$. Necessary conditions are

$$
 -17M\le10n(\Delta+n),\qquad 3000n(\Delta-n)\le MT,\qquad
 10n(\operatorname{dist}(Gn,M\mathbb Z)-n)\le(T+6000)M .
$$

The first two imply $|\Delta|\le X$ for $X=H+\lceil M\max(17/10,T/3000)/L\rceil$. Use integers $a,b,c,d$ with $ad-bc=1$. Write $r=an-bk$, $s=dk-cn$. Then

$$
 n=dr+bs,\quad k=cr+as,\qquad
 M|r|\le H|aM-bA|+|b|X,\quad M|s|\le H|cM-dA|+|d|X .
$$

The [32 unimodular bases](../lean/Bands.lean) leave 1448 pairs $(r,s)$ in total before applying the tests. There are 17 distinct surviving $(n,k)$ pairs. The two at side 1 fail for subsets. The others are

$$
\begin{gathered}
(2,4),(3,5),(5,8),(12,19),(19,30),(26,41),(52,82),(78,123),\\
(104,164),(130,205),(397,626),(423,667),(1165,1837),(1933,3048),(2701,4259).
\end{gathered}
$$

Use a single rational profile in (3) with $(p,h,g,L)=(21158830156310,6350478436770,72490691406920,79554446391871)/10^{14}$. It has $T'_L\ge T_L>0$. With $F_P(v)=P(1-|v|/n)$ and $F_Q$ defined likewise, let $S(F,b)=\sum_{i=0}^{n-1}F(2i-n+1+b)$. The price bound for a candidate is

$$
 K T_L\le 2[2S(F_Q,0)+S(F_P,e)+S(F_P,(n-1-e)\bmod 2)] .
$$

An unused endpoint on a diagonal has zero price. Clearing denominators by $2(10^{14}n)^2$ gives strict exclusion in 29 of the 30 tests. The smallest margin after division by $T_L$ exceeds $0.000131$ at $(n,e)=(2701,0)$. At $(5,1)$ the eight sites $(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)$ give equality with the elementary bound from four sum levels.

Run `python -B short_check.py` for an exact secondary audit of the arithmetic. In the formal proof [Lattice](../lean/Lattice.lean) and [Exceptional](../lean/Exceptional.lean) establish completeness of the list, [CashLift](../lean/CashLift.lean) and [LineBill](../lean/LineBill.lean) turn the prices into an integral computation, and [Bills](../lean/Bills.lean) and [BillBound](../lean/BillBound.lean) eliminate the candidates. The printed arithmetic checks are unnecessary for the Lean proof.
