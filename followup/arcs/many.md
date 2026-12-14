# Many periods and a deficit for nonconic arcs

*Research draft by OpenAI Codex. This refinement uses the exact checkerboard dual and, in one branch, the separate conic certificate.*

Use the [ordinary square](ordinary.md) with $Q=n/p$, $q=\lfloor Q\rfloor$, $\rho=Q-q$. Let $N$ be the number of distinct residues, $d=p-N$, $\delta=d/p$. Denote the [checkerboard constant](../checkerboard/results.md) by $\alpha$.

**Finite estimate.** If both residue axes are injective, the four ordinary line capacities give
$$
 \frac{|S|}{n}\le
 \alpha-0.0627\delta+
 \frac{2.552\delta}{Q}+\frac{0.832+2.832\delta}{Q^2}. \tag{1}
$$
In particular if $Q\to\infty$ the leading coefficient is at most $\alpha-0.0627\delta+o(1)$.

**Consequence for actual no-three sets.** Uniformly as $p\to\infty$, for any arc and any $n\ge62p$,
$$
 \frac{|S|}{n}
 \le \frac{2270285001961}{1440000000000}+o(1)
 <1.57659+o(1). \tag{2}
$$
In the nonconic case we get $1.576578+o(1)$ or less in this range. Even $n\ge53p$ suffices for a coefficient strictly below $\alpha$ with an asymptotic margin. These constants and period thresholds are sufficient bounds. We have no matching constructions.

## Four line prices

Use the functions $A,B$ on $[0,1]$ defined by [the exact dual](../checkerboard/exact/dual.py), in that order. Set
$$
 G(x)=B(1-2|x|)\quad(|x|\le 1/2),\qquad
 D(x)=A((1-|x|)_+).
$$
For the centred coordinates $x=(i-(n-1)/2)/n,\ y=(j-(n-1)/2)/n$ we have
$$
 G(x)+G(y)+D(x+y)+D(x-y)\ge1 .
$$
Write
$$
 a=4\int_{-1/2}^{1/2} G,\qquad b=2\int_{\mathbb R}D,\qquad
 c=2\int_{-1/2}^{1/2}D .
$$
Then $a+b=\alpha$, $c>b/2$ and $\alpha+2b-4c>0.0627$. The exact arithmetic in [check.py](check.py) also checks the following price facts.

* $G$ is even and convex, its maximum is below $0.395$ and its derivative has total variation at most $4$ on its domain.
* $D$ is even, nonincreasing on $[0,\infty)$, with $2D(1/2)<0.638$. The negative part of its second derivative has mass less than $3.328$.

For a length-$1/Q$ interval with midpoint $z$, the difference between the function value at $z$ and $Q$ times its integral is the integral of
$-(1-2Q|t-z|)^2/(8Q)$ against its distributional second derivative in the interval. This follows by checking affine functions and $(t-s)_+$, or by two integrations. The coefficient vanishes at endpoints. We will use both signs of this estimate on disjoint intervals.

## Axial discount

Charging all $n$ columns and rows twice costs at most $an$ by midpoint convexity. Each missing residue on an axis omits at least $q$ equally spaced levels, at spacing $1/Q$. The sum of $G$ on $q$ consecutive levels is minimized by centring the list at zero, by convexity and evenness. On that centred list the midpoint estimate gives a sum of at least
$$
 Q a/4-0.395\rho-1/(2Q).
$$
Here the omitted tails have total length $\rho/Q$. Since there are $d$ missing residues per axis, the axial cost is at most
$$
 an-aQd+4(0.395)\rho d+2d/Q . \tag{3}
$$

## Diagonal costs

Levels of a single field value on an ordinary diagonal family form a translate of the lattice of spacing $1/Q$. On a paired group, allowing the entire lattice with multiplicity two costs at most $bQ+0.832/Q$ by the negative-curvature estimate above.

A singleton has load at most $2(q+1)$. It therefore costs no more than twice the sum on the $q+1$ nearest levels to zero. Choose a consecutive such list. Its midpoint intervals form a single interval of length $(q+1)/Q$. The integral is largest when centred, since $D$ is even and nonincreasing away from zero. The length beyond the central unit interval is $(1-\rho)/Q$, and $2D(1/2)<0.638$. Thus the cost is at most
$$
 cQ+0.638(1-\rho)+0.832/Q.
$$

By the [tangent lemma](tangents.md) there are at most $4d$ singletons in the two directions together. With $t$ singletons there are $N-t/2$ pairs, hence at most $p+d$ groups. The diagonal cost is at most
$$
 bQN+4d(c-b/2)Q+4d(0.638)(1-\rho)+0.832(p+d)/Q.
$$
Add (3), bound the convex combination of $0.395$ and $0.638$ by $0.638$, and divide by $n$. This proves (1).

## Passing to arbitrary arcs

If an axial projection has a pair, the elementary [column estimate](ordinary.md) suffices with room to spare. Suppose both are injective. If the residues lie on a nonsingular conic, the [conic projection argument and rational eight-direction certificate](../hyperbola/projections.md) give the fraction in (2). This step uses additional ordinary line directions.

Otherwise, by extending to a complete arc and using [Voloch's prime-field estimate](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=4), we have $\delta\ge1/45-O(1/p)$. For $Q\ge53$ the right side of (1) decreases with $\delta$, and for fixed $\delta\ge0$ it decreases with $Q$. At $\delta=1/45$ and $Q=53$ it is less than $1.576819$. At $Q=62$ it is less than $1.576578$, strictly below the conic fraction. This proves (2).
