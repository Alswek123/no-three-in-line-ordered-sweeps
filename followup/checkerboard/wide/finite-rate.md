# The optimal error scale in the checkerboard LP

Research draft, 14 December 2026. OpenAI Codex, user-directed research. This is a proposed sharpening of [the formalized linear-program limit](../lean/README.md). The present refinement uses mathematical arguments and exact computation and awaits independent review.

## 1. Statements

On the colour class $i+j\equiv e\bmod2$ in $\{0,\ldots,n-1\}^2$ put arbitrary nonnegative real weights. The maximum total under line capacity two is $L(n,e)$ for the four basic directions (axes and diagonals) and $P(n,e)$ for all directions. Write $\alpha$ for the middle root of $401z^3-1744z^2+2240z-768$. Both colours satisfy

$$
  \alpha n-O(1/n)\ \le\ P(n,e)\ \le\ L(n,e)\ \le\ \alpha n+\frac{3}{5n}.
  \tag{1}
$$

The lower bound admits weights $O(1/n)$ at each site. More precisely the following upper bounds hold for every $n\ge1$.

| Board | Upper bound for $n(L(n,e)-\alpha n)$ |
| --- | ---: |
| Even, either colour | $-1/3$ |
| Odd, $e=0$ | $9/20$ |
| Odd, $e=1$ | $3/5$ |

All three displayed upper bounds are strict. In particular **on even boards the deficit from $\alpha n$ is of order $1/n$** for both fractional problems. The normalized error is of order $1/n^2$ along this subsequence. The sign can change on odd boards. On the $5$ by $5$ board the eight points $(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)$ have no three collinear. The four sum levels give the matching upper bound $8>5\alpha$.

The upper bounds apply to actual point sets. In particular the checkerboard no-three-in-line maximum is at most $\lfloor n\alpha\rfloor$ for every even $n$ and for a density-one set of all $n$. The [two-sector integrality argument](integer-gap.md) strengthens this floor bound to every board except the indicated colour at side 5. The lower bound in (1) uses fractional weights. The all-slope integer asymptotic of [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) remains open in this work.

## 2. Quantitative upper bound

Use the [piecewise quadratic cover of Prellberg](https://arxiv.org/pdf/2605.09215v2#page=10), also verified in [Lean](../lean/Optimum.lean) and by [exact polynomial tests](../exact/dual.py). For this section use $A,B$ for the diagonal and axial prices on $[0,1]$ as in [the exact check](../exact/README.md#7-upper-cover-and-exact-arithmetic). Put $D(t)=A(1-|t|)$ on $[-1,1]$ and extend it by zero. Put $F(t)=B(1-|t|)$ on $[-1,1]$. The functions are nonnegative, continuous, and

$$
 F(u)+F(v)+D((u+v)/2)+D((u-v)/2)\ge1,\qquad
 2\int_{-1}^1(F+D)=\alpha .
$$

Use $u=(2i+1-n)/n$, $v=(2j+1-n)/n$. The two axial families are sampled at midpoints with numerator parity $1-n$, the diagonal families with parities $e$ and $e+1-n$. Charge twice the sum of all sampled prices, including unused levels. This gives an upper bound by summing the cover against any feasible weights. On the diagonals we can use the entire grid of the specified parity since $D$ vanishes near both ends. Denote this upper bound by $B_{n,e}$.

### 2.1 The sampling error

For residue $r$ let $\eta_r(t)=(1-\operatorname{dist}(t,r+2\mathbb Z))^2$. If $G$ denotes one price and $\mathcal I$ its cells of length $2/n$ centred at $(r+2j)/n$, then

$$
 n\left(2\sum_{I\in\mathcal I}G(\operatorname{mid} I)-n\int G\right)
    =-\tfrac12\int\eta_r(nt)\,dG''(t).
 \tag{2}
$$

For $F$ the cells tile $[-1,1]$, with second derivative taken on its interior. For $D$ they tile the line. The second derivative includes an atom at each upward slope jump, with mass the jump size. To verify (2), on one cell the formula holds for affine functions and for each hinge $(t-a)_+$ by integration. Integrating the hinges against the second derivative recovers the function up to an affine summand. At an endpoint the kernel vanishes, so no atom is counted twice.

Use the earlier parameters $p,m,h,c,d,g$ and write $e_0=p-h/2,\ f_0=p+h/2$ for the two inner axial knots. Write $\kappa$ for minus the quadratic coefficient of the first nonzero piece of $A$, and $-\kappa\ell$ for the linear coefficient of the first piece of $B$. Set $j_0=1-2h-\ell$. The following data are checked in [quadrature.py](quadrature.py).

* The ordinary curvature of $D$ is $-2\kappa$ on three intervals of total length $4m$ and zero elsewhere. Its jumps, at the positive knots $1-p,1-c,1-d$ and their negatives, are $\kappa$ times $2(\ell-p),j_0,j_0$, respectively.
* The ordinary curvature of $F$ is $\kappa$ on four intervals of total length $2(g-h)=4m$ and zero elsewhere. Its jumps at $1-e_0,1-f_0,1-g$ and their negatives are $\kappa$ times $h/2,h/2,\ell-g$, respectively. Both folded prices have zero slope at the centre.

The mean of $\eta_r$ is $1/3$. A periodic primitive of $\eta_r-1/3$ has oscillation $4/(9\sqrt3)<0.26$, by integrating the quadratic on each half-period. Thus replacing each kernel integral over an interval by a third of its length costs less than $0.26/n$. The ordinary curvatures in (2), summed for the four families, contribute at most

$$
 \frac{4m\kappa}3+\frac{10(0.26)\kappa}n <0.554+\frac{3.27}n .
 \tag{3}
$$

### 2.2 The effect of the jumps

Write $T=n(1-p)$, $H=nh$, $d_2(t)=\operatorname{dist}(t,2\mathbb Z)^2$, and $\nu=n\bmod2$. Since $\eta_r(t)=d_2(t-r-1)$, the positive quantity to subtract from (3) is

$$
 \begin{aligned}
 J_{\nu,e}(T,H)/\kappa
  ={}& h\big[d_2(T+H/2+\nu)+d_2(T-H/2+\nu)\big]
          +2(\ell-g)d_2(T-H)\\
     &+\sum_{r=e,\,e+1-\nu}\big[
      2(\ell-p)d_2(T-r-1)
      +j_0d_2(T/2+H-r-1)+j_0d_2(T/2-H-r-1)\big].
 \end{aligned}
$$

The sum has two terms even for identical residues. This follows from $1-g=p+h$, $1-c=(1-p)/2+h$ and $1-d=(1-p)/2-h$. For even boards the two residues have opposite parity. This forces a definite loss regardless of where the knots fall.

Here are the finite checks proving the uniform estimates $J_{0,e}\ge0.8985$ and $J_{1,0}\ge0.130$. The expression has period 4 in each variable. On each unit square of $[0,4]^2$, write each term as $w\,d_2((aT+bH+c)/2)$. Round each positive weight down to a multiple of $10^{-7}$. If $[l,u]$ is the range of $aT+bH+c$, a nearest multiple $4q$ belongs to $[l-2,u+2]$. For each simultaneous choice replace that term by $w(aT+bH+c-4q)^2/4$. Its sum over the terms is a positive definite quadratic plus affine terms. Find its minimum over the entire plane by completing the square. This relaxes the restriction to the unit square and to the choices of nearest multiples. The computation considers 10,240 combinations for each parity type tested. The even case is independent of $e$. For $J_{1,1}$ use nonnegativity.

Substitution in (3) gives the stated strict estimates for $n>320$. For $1\le n\le320$ the program sums the prices directly in the ordered cubic field. At $(n,e)=(1,0)$ it uses the one-row bound and at $(5,1)$ the four sum levels. The two costs for an even board coincide. In total this is 480 tests. See [the captured output](../verification/quadrature.txt). As a consistency check, [crosscheck.py](crosscheck.py) also evaluates (2) by integrating the curvature against the periodic kernel and compares the result to exact summation for 90 size and colour choices.


## 3. Infinite-lattice sampling

We give the lower bound for all directions. This step uses the [bounded piecewise affine optimizer](solid.md) $f$ of mass $\alpha$. The new finite-grid feature is the treatment of the boundary, where shrinking the whole board by a constant would lose constant mass.

Use the physical square $[0,n]^2$ and centres $z_{ij}=(i+1/2,j+1/2)$. Set $f_n(x,y)=n^{-1}f(x/n,y/n)$, extended by zero. Write $U_v$ for the law of a uniform point on $[-v/2,v/2]$. Form

$$
 G=f_n*U_{(1,1)}*U_{(1,-1)}*U_{(2,0)}*U_{(0,2)} .
$$

On the entire integer lattice put $W_{ij}=2G(z_{ij})$, using **only** entries of colour $e$ in all sums of weights. We retain the formula for the other entries for estimates. The support is in $[-2,n+2]^2$. The height is $O(1/n)$ and the total variation on any line is $O(1/n)$ uniformly, since variation is subadditive under averaging translates. The constants throughout depend only on the fixed density and the finite constructions below. The density $G$ is continuous because convolution of the first two segments gives a bounded, compactly supported density and the input is bounded.

The total of these weights on either infinite colour class is exactly $n\alpha$. The first two segments give the uniform law on a fundamental parallelogram of area 2 for the colour sublattice. Its translates by the centres of one colour tile the plane up to null sets, so the sum follows by integrating the other factors. These convolution identities hold pointwise with continuous representatives.

For a primitive normal $(a,b)$ set $C=1+((a+b)\bmod 2)$. The lattice step on a line in this colour is $C(-b,a)$, up to sign. For the four basic directions the corresponding segment is one of the convolution factors. Its translates tile this line, giving total weight $2/C$ times the projection density of $G$ at that level. To see the factor, the spacing along the line is $C\|(a,b)\|_2$ and the projection density is the line integral divided by $\|(a,b)\|_2$. The density before convolution by the parallel segment is continuous as well, since two remaining segments are independent. All projection bounds survive scaling and convolution. Hence basic lines have weight at most 2. On axial levels strictly inside the central band and at distance more than 2 from either interface the weight is at most $1.422$.

For all other directions the weight is bounded by

$$
  2\cdot 0.999281+O(1/n)
$$

uniformly. Indeed, on a one-dimensional lattice of arbitrary spacing the error between the sum of a compactly supported function and the integral divided by the spacing is at most its total variation, by comparing on each interval. Apply this to the line restriction of $G$. Its continuous projection densities satisfy the margin in [solid.md](solid.md) pointwise. An empty colour line has weight zero.

## 4. Folding the boundary

The active parts of either coordinate in the unit square are the two outer intervals

$$
 \mathcal A=(0,g/2)\cup(1-g/2,1).
$$

The remaining open interval is called the central interval. At a fixed bounded number of indices within distance $O(1)$ in physical coordinates of an endpoint of these intervals we will tolerate $O(1/n)$ excess per axial line. Everywhere else in the active part we will reduce the excess to $O(1/n^2)$ per line. All modifications have total effect $O(1/n)$ in the sum of absolute changes in either family of diagonal loads. This last assertion refers to the change in the load vector, without taking absolute values of the individual site changes first.

For an outside index $i<0$ let $\bar i=-1-i$, and for $i\ge n$ let $\bar i=2n-1-i$. Move the weight at $(i,j)$ to $(\bar i,j+1)$ if $i$ is outside. Move it to $(i+1,\bar j)$ if $j$ is outside. For large $n$ the support avoids all four corners by a distance proportional to $n$, so these operations are disjoint and land on the correct colour inside the board. Only four indices, $-2,-1,n,n+1$, can be outside in each coordinate.

Consider the load on a fixed first-coordinate level. When accounting only for the first-coordinate folds, addition of the reflected load keeps this load at most two. In fact the original level loads are the convolution of an axial density bounded by $2\,\mathbf1_{[0,n]}$ with an even probability kernel supported in $[-2,2]$. For the pair of centres $x,-x$ the corresponding convolutions of this upper bound add to at most 2, by reflecting the support to $[-n,0]$. Use reflection about $n$ at the other edge. The same proof applies with the roles reversed.

A fold across the other axis changes this level by an alternating error. Use the signs

$$
 \sigma_i=(-1)^i,\qquad \tau_j=(-1)^{j+e}.
$$

They agree on the specified colour. The changes in the first-coordinate and second-coordinate loads due to the folds across the other axis have the respective forms

$$
 \frac{\sigma_i}{n}a_i+r_i,\qquad
 \frac{\tau_j}{n}b_j+s_j,
 \tag{4}
$$

where the sequences $a,b$ have uniformly bounded supremum and total variation, and $\sum |r_i|+\sum|s_j|=O(1/n)$. For example an outside index $j$ subtracts $W_{ij}$ when $\sigma_i=\tau_j$ and adds $W_{i-1,j}$ otherwise. Replace the latter by $W_{ij}$ at total cost $O(1/n)$ by variation of that row. Its contribution to $a_i$ is then $-n\tau_j W_{ij}$. Sum over the four outside indices. The other formula follows by exchanging indices and signs. These changes are all $O(1/n)$ individually.

For either diagonal family each outside row or column is translated by a bounded even number of levels. Its old profile on levels spaced by two is a subsequence, in forward or reverse order, of a line slice of $W$. The sum of absolute changes is $O(1/n)$ by the same variation bound and telescoping. An extra line, having neither axial direction, meets each of the boundedly many affected rows or columns in at most one site. It changes by $O(1/n)$.

## 5. Removing the alternating errors

The following argument uses two operations, a small alternating perturbation in a rectangle and an exchange between two adjacent groups of rows. It does not require $n$ to be even. All intervals below are fixed in the unit square. Membership of an index means membership of its scaled centre $(i+1/2)/n$ or $(j+1/2)/n$.

### 5.1 Rectangles of positive density

Partition each active interval on the first coordinate into finitely many consecutive open intervals $I$, with endpoints ignored. For each choose a fixed open interval $J_I$ with closure either in one active interval of the second coordinate or in its central interval. On $I\times J_I$ the density is bounded below almost everywhere by a positive constant. In each of the two chains of consecutive intervals, arrange that at least one $J_I$ lies in the central interval. Make a partition with the analogous properties for the other coordinate as well.

Here is a justification of existence. At any point of the closure of an active interval, approach from a side inside the interval along a sequence of slices of total density 2. Some one triangle contributes an amount bounded below along a subsequence, by finiteness. The endpoints of its intersected slice are piecewise affine with one-sided limits. Its density is bounded and affine on the triangle, so the limiting slice has positive length and the limiting affine function is strictly positive on a subinterval. Shrinking this subinterval gives a common positive lower bound on a one-sided rectangle reaching the point. Avoid the finitely many band endpoints when choosing the subinterval. Apply the argument on both available sides. These neighbourhoods have a finite subcover by compactness. Cutting at the selected centres and neighbourhood endpoints gives the desired partition. Insert an additional subinterval from the positive rectangle meeting the central band furnished by [solid.md](solid.md) in each chain. Subdividing the other intervals preserves their bounds.

We trim the index ranges of all donor rectangles by a fixed number of grid steps at each edge, say four, so that the convolution defining $G$ stays within the positive rectangle. Thus all donor sites have weights at least $c_0/n$ for a fixed $c_0>0$. Ignore a further bounded number of indices near the board boundary to avoid the folds. A fixed number of omissions has total effect $O(1/n)$ for the errors in (4). Write $I_n,J_n$ for trimmed intervals of indices. In particular $|I_n|=n|I|+O(1)$ and either parity occupies $n|I|/2+O(1)$ indices. We use $|I|$ for continuous length.

### 5.2 First operation

To cancel an error $\tau_j b_j/n$ on a second-coordinate interval $J$ with positive rectangle $I\times J$, add the following signed amount at sites of the requested colour in $I_n\times J_n$:

$$
 -\frac{2\tau_j b_j}{n^2 |I|}.
 \tag{5}
$$

The effect at a level $j$ is $-\tau_j b_j/n+O(n^{-2})$. At a level $i\in I_n$ it is

$$
 -\frac{\sigma_i}{n|I|}\left(\frac1n\sum_{j\in J_n} b_j\right)+O(n^{-2}).
$$

Indeed the sums of a bounded sequence of bounded variation over alternate indices differ by $O(1)$, by pairing adjacent terms. Hence the new first-coordinate error still has the form (4) with bounded coefficients of bounded variation. On any one diagonal, the participating $j$ form a consecutive interval, and (5) sums to $O(n^{-2})$ by the same alternating-sum bound. There are $O(n)$ diagonals. The signed total mass change is $O(1/n)$ as well.

Apply (5) to all active second-coordinate intervals. Next use the transposed operation to cancel all resulting first-coordinate errors on the active first-coordinate intervals, including their original errors in (4). Only finitely many rectangles are used. Every single-site change here is $O(n^{-2})$ and positivity is preserved for large $n$. The only second-coordinate errors left to consider, up to total absolute error $O(1/n)$ and harmless changes in the central interval, are a finite sum of the profiles

$$
 \frac{\tau_j}{n}\,c_I\,\frac{\mathbf1_{j\in (J_I)_n}}{|J_I|},
 \tag{6}
$$

one per interval $I$ in the first-coordinate partition, with uniformly bounded real $c_I$ possibly depending on $n$. Changes per axial level remain $O(1/n)$, and changes on any extra line are $O(1/n)$ since it contains at most $n$ sites.


### 5.3 Second operation

Fix consecutive intervals $I,I'$ in one chain. Any bounded coefficient in (6) can be moved from the profile of $J=J_I$ to that of $J'=J_{I'}$. Choose first-coordinate indices $i\in I_n$ and $i'\in I'_n$ of opposite parity within boundedly many grid steps of their common endpoint, say $\sigma_i=1$ and $\sigma_{i'}=-1$.

Take a total amount $q>0$ uniformly from the allowed sites $(i,j)$ with $j\in J_n$ and move it to $(i',j+1)$. Take the same total $q$ uniformly from the allowed sites $(i',j)$ with $j\in J'_n$ and move it to $(i,j+1)$. The second coordinates stay on the board and the colours are correct. The two first-coordinate loads are unchanged. The effect on the second-coordinate loads, up to a total absolute error $O(1/n)$, is

$$
 \frac{\tau_j}{n}\left(-2q\frac{\mathbf1_{j\in J_n}}{|J|}
                  +2q\frac{\mathbf1_{j\in J'_n}}{|J'|}\right).
$$

Indeed each donor site of the first packet supplies $2q/(n|J|)+O(n^{-2})$. The shifted packet goes to the opposite parity of second-coordinate indices and misses or adds only a bounded number of endpoints. The second packet has the reverse signs. Interchange the parities of $i,i'$ to reverse the transfer. This works even when $J,J'$ overlap.

For sufficiently small fixed $q$ the donor lower bound from §5.1 suffices. To handle any uniformly bounded coefficient, split the transfer into a bounded number of small packets using distinct donor indices. There are arbitrarily many indices of either parity within a sufficiently large **fixed** number of steps of the endpoint for all sufficiently large $n$. Use disjoint first-coordinate indices across all these exchanges. Each packet is a translation by a bounded vector, and on each diagonal family it translates a constant profile on consecutive levels of step two by a bounded even offset. The absolute change summed over that family is $O(1/n)$, since only the ends of the profile contribute. As before an extra line changes by at most $O(1/n)$ in total.

Move all coefficients in each finite chain towards one interval whose $J_I$ lies in the central band. For example process the intervals successively from both ends. Each transferred amount is bounded by a constant times the sum of the original absolute coefficients, which is uniformly bounded. The residual changes inside the central band cost no capacity for large $n$, because they are $O(1/n)$ per level and there is fixed slack. The $O(1)$ exceptional axial indices near endpoints have at most $O(1/n)$ excess each.

### 5.4 Conclusion

The resulting weights are nonnegative, individually $O(1/n)$, and have total $n\alpha+O(1/n)$. The sum of all positive excesses over the four basic families is $O(1/n)$. All other lines have strict slack uniformly once $n$ is large. On each overfull basic line remove just its current excess, skipping lines no longer overfull. All other loads only decrease. This proves (1) for every sufficiently large size, with constants independent of the colour, and thus the asserted asymptotic.

## 6. Integer consequence and exceptional sizes

Any distinct same-colour set with no three collinear is a feasible weighting. An integer size larger than $\lfloor\alpha n\rfloor$ would require

$$
 0<k/n-\alpha<\frac{3}{5n^2},\qquad k=\lceil\alpha n\rceil .
$$

Here $\alpha$ is irrational. Its cubic takes residues $2,4,4,3,2$ at $0,1,2,3,4$ modulo 5 and its leading coefficient is prime to 5, excluding a rational root. In a dyadic range $N\le n<2N$ any two different reduced fractions of this kind differ by more than $1/(4N^2)$. There are at most three such fractions. If $a/b$ is one of them in lowest terms, evaluation of the integer cubic at $a/b$ has absolute value at least $b^{-3}$. Its derivative is bounded on $[1,3]$, so $b\gg N^{2/3}$. Each fraction accounts for at most $O(N^{1/3})$ multiples. Summing dyadically, at most $O(X^{1/3})$ side lengths through $X$ can evade the floor upper bound. This elementary observation needs no irrationality-measure theorem.

## 7. Reproduction and scope

Use **python -B -S solid.py** and **python -B -S quadrature.py** here. The first certifies the bounded continuous-domain witness and the second checks the dual, arithmetic of the jump penalties and the finite exceptions. See [verification records](../verification/README.md). The passage from these calculations to (1), including the boundary exchanges and quadrature formula, is a mathematical proof for review. The [Lean theorem](../lean/Prellberg.lean) proves the original limits and the earlier uniform bounds.
