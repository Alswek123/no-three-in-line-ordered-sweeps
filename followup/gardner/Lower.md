# How the lattice proof works

All degrees below are total degrees. The ground field for irreducibility is $\mathbb Q$. Write $S$ for a cap of $k$ integer sites in $[0,N)^2$, and $A_S(H)$ for the number of ordered distinct pairs with primitive height at most the positive integer $H$. For $x\ne y$ put $g(x,y)=\gcd(|y_1-x_1|,|y_2-x_2|)$. The primitive step is $(y-x)/g(x,y)$ and its maximum norm is the height.

## 1. Scales and the goal of each reduction

Choose $R$ with $k\le R^4\le16k$. Work with $R\le N\le R^B$ for a fixed integer $B\ge10$. For a maximal cap a preliminary covering estimate gives $N\le k+2k^2$, so $B=10$ works for large $N$. For $N\le k^b$ one can use $B=4b+10$.

The proof chooses $m\ge8$ and $h=2^{4^m}$ so that $h^m\le N\le h^{8m}$. The windows overlap and $m$ tends to infinity with $N$. The loss allowed below is a fixed power of $h$. Indeed `Window.rate_bound` gives

$$
\log h\le4\log N/\log\log N.
$$

There is also a bound in terms of $k$ in `Window.rate_card`. Set $U=h^3 R^2$, $J=2B$. A curve of degree $d$ is rich in a current set if it contains more than $dU$ sites of that set. Such a curve necessarily has $d<R^2$. Sections 2 and 3 show that a rich irreducible curve has $d\le J$. Section 4 handles the set that remains when there are no rich curves. Section 5 handles the removal of each rich curve. A single $L=h^{O_B(1)}$ absorbs the estimates in both arguments. The finite target in `merge_normalized` is

$$
 A_S(H)\le4644 L^2 R^5 H .
$$

The constants in this proof can be very large. They serve to prove eventual estimates.

## 2. A point count in the required degree range

In [GridPointCount.lean](supplement/lean/GridPointCount.lean), `Fifths.Jet.point_count` proves that if $J<d<R^2$ then an irreducible curve $F=0$ of degree $d$ contains at most $dR^2h^3$ sites of the **whole board**. Here $h\ge\log R$ and $h,R,N$ exceed fixed thresholds depending on $B$. The argument works without the cap condition. Write $w(t)=(t+1)(t+2)/2$ and $r=w(J)$.

### A small equation in which the curve occurs once

We need a polynomial $G$ with integer coefficients, divisible by $F$ over $\mathbb Q$ but with $F^2\nmid G$. The issue is that $d$ varies, so the bound on the logarithm of the coefficients must grow at most linearly in $d$ times $\log N$.

If there are at most $4d^2$ sites we already have the required estimate. Otherwise fix $4d^2+1$ of them. In degree at most $4d$, the space of multiples of $F^2$ has dimension at most $w(2d)$. Select at most $w(2d)$ coefficient positions whose restriction separates that subspace. In [GridHeight.lean](supplement/lean/GridHeight.lean), `square_detect` does this by finite-dimensional linear algebra.

Consider all coefficient vectors in $[0,N^{100d})^{w(4d)}$ with integer entries. Record their evaluations on the selected sites, each in $[0,N^{106d})$, and their entries at the selected coefficient positions. For $d>20$,

$$
 106(4d^2+1)+100w(2d)<100w(4d).
$$

Two vectors have the same record. The difference $G$ is nonzero, has degree at most $4d$, and its coefficients have absolute value at most $N^{100d}$. By `Curve.bezout`, $F\mid G$. The selected positions exclude $F^2\mid G$. This proves `Fifths.Small.low_model`.

### A polynomial test for independence of jets

Choose $j$ with $\partial_jF\ne0$, and let $i$ be the other coordinate. Writing $G=FQ$ shows that $F\nmid\partial_jG$. Use the derivation

$$
 D=(\partial_jG)\partial_i-(\partial_iG)\partial_j .
$$

For a list $f$ of polynomials define $W(\varnothing)=1$ and

$$
 W(f_0,\ldots,f_{a-1})=f_0\, W((f_0 D f_s-f_s D f_0)_{1\le s<a}).
$$

The list of interest consists of all $r$ monomials of degree at most $J$. The obstruction polynomial is $T=(\partial_jG) W(f)$. The source names are `test` and `checkPoly`.

Here is the characteristic-zero argument in [GridJets.lean](supplement/lean/GridJets.lean). Whenever $F\nmid H$ and $\deg H\le 4^r(4d)$, we can find a site $x$ of the curve with $H(x)\partial_jG(x)\ne0$, provided there are more than $(4+4\cdot4^r)d^2$ sites. This follows by Bézout. At this site all iterated $D$-derivatives of $F$ vanish, by $DG=0$ and $Q(x)\ne0$.

If all iterated derivatives of another polynomial $P$ vanish there too, then $F\mid P$. To see this, suppose the contrary and take $t=d\deg P+1$. In a sufficiently high degree space the multiples of $F$ and $P$ together span a subspace of codimension at most $d\deg P$, by the dimension argument for Bézout in `Curve.relation_rank`. All first $t$ jets, starting with order zero, annihilate this subspace. They are independent, as seen on $(X_i-x_i)^a$ for $0\le a<t$, with diagonal $a!(\partial_jG(x))^a$. This contradiction proves `high_contact`.

Now $F\mid H D V-V D H$ implies $F\mid V-cH$ for $c=V(x)/H(x)$. The product rule inductively gives vanishing of every jet of $V-cH$ at $x$, and `high_contact` applies. This is `constant_ratio`. Consequently the bracket list in the recursion preserves linear independence modulo $F$ by taking $H=f_0$ and $V$ a linear combination of the tail. The original list is independent because $J<d$. The bound $4^a s$ for the degree of the test on $a$ entries of degree at most $s\ge\deg G$ suffices at every stage. This gives `test_ok` and $F\nmid T$.

By another use of Bézout there are at most $(4+4\cdot4^r)d^2$ sites with $T(x)=0$. The same allowance handles curves too small to supply the required sites for the argument. A coefficient majorant stable under addition, multiplication and differentiation gives $|T(x)|\le N^{c_Jd}$ on the board, with $c_J$ depending only on $J$ (`Small.check_size`).

## 3. Reduction at many primes

Fix a prime $p>R^2$ and consider only sites with $p\nmid T(x)$. In a residue class modulo $p$ the following two facts interact.

- If an integral polynomial $P$ vanishes at $a$ distinct sites of the class, its first $a$ tangential jets at one of them vanish modulo $p$. For the induction in `cluster_van`, use divided differences about the first site $x$ to write $B_0P=(X_i-x_i)W_0+V_0G$ with $B_0(x)=\partial_jG(x)$. The same divided differences show that no other site in the class has the same $i$-coordinate as $x$. Thus $W_0$ vanishes at the other sites. Move their congruences back to $x$, use the product rule, and cancel $B_0$ in the jet conditions.
- If the first $r$ jets of a linear combination of the monomials vanish modulo $p$, all coefficients are divisible by $p$. In `test_unit` taking the bracket with the head kills its coefficient and leaves $r-1$ vanishing jets. Apply the recursive test to the tail and then use the value at order zero.

On any $r$ samples from the class the determinant of the monomial evaluations is divisible by $p^{\binom r2}$, by the smooth-class determinant lemma in the included curve development. Its absolute value is at most $r!N^{Jr}$. Since $r!\le R$ and $1+BJr<r(r-1)$, the determinant is zero. A class of more than $r$ sites would give a nonzero integral relation, which can be divided by powers of $p$ until some coefficient is a unit modulo $p$. The two facts above contradict this. There are at most $p\deg G$ relevant residue classes by counting simple roots in each fibre. Thus `Jet.per_prime` bounds the number of sites with $p\nmid T(x)$ by $4pdr$.

The prime divisors of a central binomial coefficient supply at least $C_B R^2$ distinct primes with $R^2<p\le 2R^2h^2$ for the fixed constant required in `Pool.large_pool`. Every nonzero $T(x)$ loses at most $O_B(d)$ such primes by its size. Taking $C_B$ large and using $d\le R^2$, each such site survives at least half of the primes. Averaging and adding the zero sites gives

$$
 \#\{x:F(x)=0\}\le (4+4\cdot4^r)d^2+16r dR^2 h^2\le dR^2 h^3
$$

once $h$ is large enough. This is the only variable-degree point estimate needed.

## 4. When no curve is rich

### Interpolation

Suppose the remaining set $Y$ has at most $U^2$ sites and every irreducible curve of degree $j$ contains at most $jU$ of them. In [GridInterpolation.lean](supplement/lean/GridInterpolation.lean), `interpolate` proves that evaluation on $Y$ in degree at most $6U$ is surjective.

Suppose there is a nonzero relation with weights $w_y$ on these evaluations. Choose a nonzero polynomial of least degree vanishing on its support. The degree is at most $2U$ by dimension. Factor the polynomial as $Q P$, where $Q$ is irreducible of degree $j$. The set $Z$ where $w_yP(y)\ne0$ is nonempty and lies on $Q=0$. For $t\le2U$, degree-$\le t$ evaluations on $Z$ are self-orthogonal for the nondegenerate diagonal pairing with entries $w_yP(y)$. Indeed, after multiplication by $P$ the products of two test polynomials have degree at most $6U$. The rank $a_t$ therefore satisfies $2a_t\le |Z|$.

In degrees $\le j-1$, every polynomial vanishing on $Z$ is zero by the minimality argument after multiplying by $P$. At any $t\ge j-1$ where all vanishing polynomials are multiples of $Q$, counting dimensions gives

$$
 2a_t\ge j(2(t+1)+1)-j^2>j(t+1).
$$

Bézout now excludes a vanishing nonmultiple in degree $t+1$. Iteration to $2U$ contradicts $|Z|\le jU$. This is `relation_zero`. Selecting independent monomial rows gives the initial determinant weight $T_1\le6U|Y|$ in `light_weight`.

### The first divisor sieve

For modulus $d$ take rows of the form

$$
 1_{y\bmod d=c}\,\lfloor y_1/d\rfloor^{a_1}\lfloor y_2/d\rfloor^{a_2}.
$$

Define $T_d$ as the least sum of row degrees $a_1+a_2$ among nonsingular square matrices on the sites. A nonzero term of the determinant matches rows to sites in their respective residue classes. Within each class the exponents must be distinct. Counting monomials therefore gives, for class sizes $t_c$,

$$
 M_d=\sum_{c:t_c\ge2}t_c\lfloor\sqrt{t_c}\rfloor\le4T_d.
$$

In [GridWeight.lean](supplement/lean/GridWeight.lean), `det_size` bounds the determinant for a minimizing choice by $N^{9T_d}$ using the row sums of absolute values, with the cost of the class sizes paid by $M_d$. Expand each row over the residue classes modulo $dp$ by the binomial theorem. A refined monomial of degree $e$ contributes a factor $p^e$ and $e$ is at most the old degree. Multilinearity gives $T_{dp}\le T_d$ and divisibility of the original determinant by $p^{T_{dp}}$ (`refine_weight` and `det_weight_dvd`). In particular

$$
 \sum_{p\le N,\ p\ \mathrm{prime}}(\log p) T_{dp}\le9(\log N)T_d.
$$

In [GridDivisors.lean](supplement/lean/GridDivisors.lean) let $S_j$ be the sum of $T_d$ for $d\le N$ having exactly $j$ prime factors $\ge P$, with multiplicity. Removing such a prime $p$ from $d=ap$ transfers multiplicity $1+v_p(a)$ to the parent $a$. The first unit is paid by the determinant bound. The rest costs at most $(\log a)T_a$ after weighting by $\log p$, by monotonicity and prime factorization. Thus `layers_rec` gives

$$
 (j+1)S_{j+1}\le\frac{10\log N}{\log P}S_j .
$$

When $N\le2^\ell$ the zero layer has at most $(\ell+1)^P$ possible exponent vectors. Summing the factorial series yields

$$
 \sum_{d\le N}M_d\le4T_1\exp(10\log N/\log P)(\ell+1)^P.
$$

The same argument applied to the weight $1_{d\mid n}$ bounds the divisor count of $n$. We use $P=2^m$ and $\ell=Dm4^m$ for fixed $D$, enlarging it for the bounded powers of $N$ used below. The two loss factors are bounded by a fixed power of $h$ in `over_small`. Hence $\sum M_d\le L^2R^6$, and all required divisor counts are at most $L$.

### A second congruence at one scale

For a cap $Y$, a fixed starting site has at most one endpoint for any given primitive step. Thus $A_Y(H)\le9|Y|H^2$, sufficient for $H\le R$. For $H\ge R$, set $b_0=\lfloor H/R\rfloor$. For each $g\le N$ partition by residue modulo $g$ and then by squares of side $2gH$, with four choices of shifts by $gH$ in the two directions. Every short pair occurs together in some such square for its actual gcd. Call a part $C$ and let $t=|C|$.

When $2\le t\le8b_0^2$, charge its ordered pairs to $8b_0 t\lfloor\sqrt t\rfloor$. The sum of these masses for fixed $g$ and shift is at most $M_g$. For $t\ge8b_0^2$, every integer $b_0\le b<2b_0$ gives at most $b^2$ residue labels after dividing out $g$ and reducing modulo $b$. By Cauchy–Schwarz at least $t^2/(8b_0^2)$ ordered **distinct** pairs collide. Sum over $b$ to pay $t^2$ by $8b_0$ times that collision count.

Each collision has $gb\mid g(x,y)$, and its height is at most $2H/b\le4R$. A pair repeats for at most $L^2$ choices of $(g,b)$ per shift. Applying the direction bound at $4R$ proves `survivor` in [GridPackets.lean](supplement/lean/GridPackets.lean),

$$
 R A_Y(H)\le32H\left(\sum_{g\le N}M_g+144|Y|R^2L^2\right).
$$

## 5. Removing and restoring rich curves

Let $V$ be the full trace of a rich irreducible curve on the current set, and let $X$ be the other sites. Sections 2 and 3 guarantee degree $d\le J$. There are at most $R^2$ removals because each removes more than $U\ge R^2$ sites. Two estimates are required.

1. For each $x\in X$ the gcds $g(x,y)$ for $y\in V$ belong to a set of at most $L$ values. A small nonzero integral equation of degree at most $d$ vanishes on $V$ by the bounded kernel lemma. As $|V|>d^2$, Bézout forces this equation to be proportional to the curve equation. Its value at $x$ is nonzero and divisible by every such gcd. Use the divisor bound (`curve_bridges`).
2. The internal estimate $A_V(H)\le L|V|H$ holds uniformly in $H$. A line is too small to be rich. For a conic, center the equation at a site $x$ as $Q(u,v)+a u+b v=0$ with $Q$ a binary quadratic form. The value $Q(-b,a)$ is nonzero since degeneracy here gives at most four sites in a cap. At any primitive step $(u,v)$ to another site, $Q(u,v)$ divides $Q(-b,a)$ by primitivity and the conic equation. Fixing the signed divisor and a suitable coordinate of the step leaves at most two possible other coordinates. The divisor bound proves `conic_bound`. For $3\le d\le J$ use `Curve.finite_energy` from the three included curve modules. That proof uses projection from a smooth point, a congruence-class determinant, and Bézout. The finite threshold `Curve.sufficient d (8*m)` is at most $h$ for large $m$, uniformly for this finite range of degrees, by `uniform_sufficient`. The resulting energy bound $|V|h^3$ yields the desired internal count.

For $H\ge R$ group endpoints in $V$ from the same $x\in X$ by exact gcd. A group of size $t$ costs $HRt\le 2H^2+R^2 t(t-1)$. Two distinct endpoints form an internal pair of height at most $2H$. Their gcd has at most $L$ divisors, and for each possible common divisor there are at most $6H$ possible pivots, by counting first coordinates and using the cap condition on $X$. Thus `mixed` in [GridCover.lean](supplement/lean/GridCover.lean) gives

$$
 R\#\{(x,y)\in X\times V:h(x,y)\le H\}
 \le 2H|X| L+6R^2L A_V(2H),
$$

where $h(x,y)$ denotes primitive height. Summing the two orientations and the internal pairs over the removals, and using `survivor` for the final remainder, gives the estimate in Section 1. The small-$H$ case follows directly from the direction bound.

## 6. The two conclusions

In [GridCover.lean](supplement/lean/GridCover.lean) every site outside a maximal cap lies on a secant. Bézout's identity for the coordinate gcd shows that every lattice site on that line is an integral number of primitive steps from the starting site. The sign and the absolute number of steps give the covering bound

$$
 N^2\le k+2\sum_{i=1}^N A_S(\lfloor N/i\rfloor).
$$

The trivial bound $A_S(H)\le k^2$ first supplies $N\le k+2k^2$. Inserting the proved linear bound in $H$ and summing over dyadic blocks now gives $N\le k+9288 L^2R^5(\ell+1)$ for $N\le2^\ell$. The extra factor $\ell+1$ is absorbed in $h$. Using $R^4\le16k$ gives $N^4\le h^{O(1)}k^5$ (`grid_power`). Taking logarithms and using Section 1 gives `lattice_four_fifths`. Existence of a minimizing maximal cap in the finite board gives `gardner`.

Independently, for arbitrary caps of polynomial board size, [Lattice.lean](supplement/lean/Lattice.lean) sums the linear count over dyadic height shells, paying one factor of $\ell+1$ for reciprocal-height energy. It converts the loss using $N\le k^b$ and $k\le N^2$ to prove `integer_estimates`. Neither conclusion assumes the point estimate, the sieve, interpolation, or an asymptotic hypothesis from outside the included proof.

### Real height cutoffs and small caps

The unordered count `shortPairs` fixes the lexicographically smaller endpoint first. The resulting pairs form a subset of `arcs` at cutoff $\lfloor H\rfloor$, proving `lattice_estimates` for real $H\ge1$.

For a cap of any size let $Z$ consist of its occupied sites and all sites in the board lying on a secant. The same integral covering argument used above applies to $Z$ without maximality. To use the polynomial-side estimates even for tiny $k$, choose the radius using $k'=\max(k,\lfloor\sqrt N\rfloor)$, so that $k'\le R^4\le16k'$ and $N\le R^{10}$. This change only enlarges the permitted cardinality in the estimates. It adds no points to the cap. The finite conclusion in `shadow_power` is

$$
 |Z|^4\le h^E (k')^5 N^4
$$

for a fixed $E$. Suppose $k\le N^{4/5-\varepsilon}$ and set $e=\min(\varepsilon,1/4)>0$, so $k'\le N^{4/5-e}$. For large $N$, $em\ge E+4$ and $N\ge h^m$. Hence $h^{E+4}\le N^e$ and $h|Z|\le N^{2-e}$. Since $h$ eventually exceeds $1/\delta$ for any $\delta>0$, `shadow_decay` gives $|Z|\le \delta N^{2-e}$ and `sparse_shadow` gives the stated $o(N^2)$ conclusion.

## Appendix. The curve lemmas used twice

The three `Curve` files are included so that both uses of the determinant method can be checked in the same build. Here are details of the shared ingredients and the fixed-degree argument.

**Bézout for distinct rational sites.** For an irreducible $F$ of degree $d$ and a nonmultiple $P$ of degree $e$, consider the map

$$
 (A,B)\longmapsto AF+BP
$$

on the spaces of degrees at most $e+t$ and $d+t$. Every relation comes from a multiple of $(P,-F)$ of degree in the multiplier at most $t$, by primality and degree additivity. Thus the image has codimension at most $de$ in degree $\le d+e+t$, by the formula for $w$. On any $t$ distinct sites evaluation in that degree is onto, using products of affine linear forms to separate one site at a time. If these are common zeros, evaluation kills the image, hence $t\le de$. The same codimension argument with jets replaces the evaluation step in Section 2.

**Smooth congruence classes.** Take $s$ sites on an integral equation in one class modulo $q=p^a$, $a\ge1$, with one partial derivative a unit modulo $p$. In the determinant of evaluations of $s$ integral polynomials, apply divided differences about the first site as in Section 3, now to each polynomial minus its value there. There is a common denominator polynomial that is a unit at the sites modulo $p$. After scaling rows by units and eliminating the first row's contribution, each later row has a factor equal to the difference in the free coordinate, a multiple of $q$. The remaining entries are again evaluations of integral polynomials. Expansion along the first row and induction give $q^{\binom{s}{2}}$ as a divisor of the determinant. See `Curve.peel` and `Curve.smooth_class_det`.

**The internal estimate for degrees at least three.** Work at a smooth pivot $x$ on the rational equation $F=0$ of fixed degree $d\ge3$. Put $t=8m$, $D=t+2$, $s=2(D+1)$. The columns on other sites $y$ are

$$
 u^{D-j}v^j (y_1-x_1)^a,\qquad
 0\le j\le D,\quad a\in\{0,1\},
$$

where $(u,v)$ is the primitive step. Multiplying each row by $g(x,y)^D$ gives ordinary monomials centered at $x$ in the two layers of degrees $D,D+1$. They are independent modulo $F$. Indeed a nonzero combination has order at least $D$ at $x$, while a multiple of $F$ of degree $\le D+1$ has order at most $1+(D+1-d)<D$. The proof of `Curve.project_independent` uses the substitution $x+T X$ to measure the order.

The small integral equation of `Curve.model` supplies a partial derivative nonzero outside at most $d^2$ sites. For nearby sites of primitive height at most $H$, take $p>hH$ and retain the sites where this partial and $g(x,y)$ are units modulo $p$. In one residue class the determinant is divisible by $p^{\binom s2}$, since the row factors are units. It has absolute value at most $s!(H^D h^{t+1})^s$, which is strictly smaller for $s!\le h$. A class therefore satisfies a nontrivial relation or has fewer than $s$ sites. By the independence above and Bézout it has at most $d(D+1)$ sites. The calculation with simple roots again gives at most $pd$ classes.

Finally `Curve.avoid` uses Bertrand's postulate successively. On the sites discarded at a prime, divide the positive product of the gcd and absolute partial by that prime. This decreases its size bound by a factor of at least $h$ at each step. The resulting estimate at a smooth pivot is `Curve.nearby_card`. Summing over shells of heights up to successive powers of $h$ and using the trivial row bound at the at most $d^2$ singular pivots gives `Curve.finite_energy`. The dependence on $t$ in its threshold is controlled in [GridScale.lean](supplement/lean/GridScale.lean) by $2^{O_d(m^2)}$, eventually smaller than $h=2^{4^m}$.

[Main theorem and reproduction instructions](README.md)
