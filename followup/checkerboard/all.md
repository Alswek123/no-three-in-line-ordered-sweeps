# All slopes in the fractional checkerboard problem and fixed finite lists for actual sets

**Update, 14 December 2026.** The [new construction](wide/README.md) gives $\lambda_\infty=\alpha$ and sharpens the error below to $O(1)$ by using the decay of the particular witness. The general transfer below works without such a decay assumption.

This note extends the [four-direction argument](README.md) to a line constraint in **every** direction, retaining a quantitative error for fractional weights. The rounding result for four directions does not follow through this step.

For one colour $\varepsilon$ let $P(n,\varepsilon)$ maximize the total nonnegative weight on the $n$ by $n$ checkerboard with total weight at most 2 on any real line. One may optionally require each weight to be at most 1. The result below holds with either convention.

For each primitive integer normal $(a,b)$ write $\ell=ax+by$ and

$$
 d=\gcd(|a+b|,|a-b|)
 =\begin{cases}2& a,b\text{ both odd},\\1&\text{otherwise}.\end{cases}
$$

Let $\lambda_\infty$ be the supremum of the masses of finite nonnegative measures on $[0,1]^2$ with $\ell_*\mu\le (2/d)\,dt$ for every such normal. The two axis densities are at most 2. Clearly $1\le\lambda_\infty\le\lambda$.

**Theorem.** For all sufficiently large $n$, for either colour,

$$
 n\lambda_\infty-O(\sqrt n)\le P(n,\varepsilon)
 \le(n+1)\lambda_\infty .
$$

We also show in §6 that $\lambda_\infty$ equals the limit obtained by first fixing a slope cutoff, letting the board grow with integral weights, then sending the cutoff to infinity. The [rational witness](certificate.md) gives $\lambda_\infty>1.5768198994$.

## 1. Smearing gives the upper bound

All sites of one colour have $\ell$-values in a translate of $d\mathbb Z$. The displacement $(U+V,U-V)$ of [§2](README.md) projects to $(a+b)U+(a-b)V$. At least one summand is uniform on an interval whose length is a positive integer multiple of $d$. Its density periodized with period $d$ is $1/d$ almost everywhere. Convolution with the law of the other summand preserves this property. Thus a weight cap of 2 per line becomes the continuum cap $2/d$ simultaneously for all primitive normals. Rescaling from $[-1,n]^2$ proves the upper bound.

## 2. A smoothing kernel and its sampling identity

Use the Fourier convention with exponential $e^{-2\pi i t\xi}$. Put

$$
 k(t)=\frac32\left(\frac{\sin(\pi t)}{\pi t}\right)^4,\qquad
 K_R(x,y)=R^{-2}k(x/R)k(y/R),
$$

using the continuous value at zero. The Fourier transform of $k$ is $3/2$ times the fourfold convolution of the interval indicator on $[-1/2,1/2]$. Indeed that indicator has inverse transform $\sin(\pi t)/(\pi t)$, and the convolution identity follows by multiplying four integrals. At zero the fourfold convolution equals the integral of the square of the triangular hat, namely $2/3$. Hence $k$ is a probability density with transform supported in $[-2,2]$. It has finite first absolute moment $c$ by its fourth-power decay, and $\sup k=3/2$.

Take a feasible square measure of mass $m$. Scale space and mass by $n$ to obtain $\nu$ on $[0,n]^2$ and put $f=\nu*K_R$. All projection bounds survive. Using the $x$ marginal bound and the supremum of the second kernel factor gives $\sup f\le3/R$.

For $v\ne0$ and $4\|v\|_\infty<R$, the following holds for **every** $q\in\mathbb R^2$.

$$
 \sum_{j\in\mathbb Z} f(q+jv)=\int_{\mathbb R}f(q+tv)\,dt .
 \tag{3}
$$

To see this, write $h(t)=f(q+tv)$. Inserting the two inverse Fourier integrals for the kernel expresses $h$ as a superposition of exponentials with frequencies $\xi\cdot v$ for $|\xi_i|\le2/R$. The frequency measure is finite because $\nu$ is finite and the two kernel transforms are integrable. It is supported in $[-4\|v\|_\infty/R,4\|v\|_\infty/R]$. The function $h$ is integrable and decays as $O_{q,v,n,R}((1+|t|)^{-4})$ since at least one coordinate varies and $\nu$ has compact support. By uniqueness of Fourier transforms, its ordinary continuous Fourier transform vanishes outside that interval. Equivalently, test the superposition against inverse transforms of smooth functions supported off the interval and use Fubini. The periodization $\sum_j h(u+j)$ is continuous by uniform convergence on $[0,1]$, with Fourier coefficients $\widehat h(l)$ at integers $l$. All nonconstant coefficients vanish. Uniqueness of Fourier series for continuous functions gives (3).

## 3. Every shift works for the line bounds

Take $R=6\sqrt n$. Choose a common shift $w$ anywhere in the fundamental parallelogram spanned by $(1,1),(1,-1)$ and centred at zero. Give each site of the chosen colour on the board weight $2 f(p+w)$. The largest weight is at most $6/R$.

A line containing two sites of this colour has a primitive integer normal $(a,b)$. Its sites of the same colour on the infinite lattice have step

$$
 v=(2/d)(b,-a).
$$

Indeed the primitive integer step $(b,-a)$ preserves colour exactly when both coefficients are odd. Write $H=\|v\|_\infty$.

* If $4H<R$, apply (3) on the shifted line. The weight sum on the board is at most the infinite sum. The latter equals twice the line integral in parameter $t$, which is at most $2(\|\nabla\ell\|/\|v\|)(2/d)=2$ by the projection bound. The projected density is continuous because it is a convolution with a projected continuous kernel of integrable decay.
* If $4H\ge R$, the board contains at most $1+n/H$ such sites by considering the coordinate of largest step. Their weight sum is at most $(6/R)(1+4n/R)=1/\sqrt n+2/3\le2$.

Lines containing at most one site obey the cap as well.

## 4. Some shift keeps almost all the mass

Average over uniform $w$ in the parallelogram of area 2. The average mass is the integral of $f$ over the union of the tiles centred at sites of the chosen colour on the board. Up to null sets this union contains $[0,n-1]^2$. Indeed tiles centred at integer sites outside the board change either coordinate by at most 1 and cannot meet the interior of that square. The full colour coset tiles the plane.

For a fixed displacement $(u,v)$, the part of $[0,n]^2$ translated outside $[0,n-1]^2$ lies in boundary strips of total width at most $2+|u|+|v|$, summing the widths in the two coordinates. The marginal caps bound its $\nu$-mass by $4+2|u|+2|v|$. Averaging against $K_R$ bounds the missing mass by $4+4Rc$. Some shift therefore keeps at least $nm-4-4Rc$. Taking the supremum over $m$ proves the result.

## 5. A consequence for finite sets of directions

Let $\lambda_T$ impose just the primitive normals of maximum absolute coefficient at most $T$, for integer $T\ge1$. Then

$$
 \lambda_T-8/T\le \lambda_\infty\le\lambda_T .
$$

Indeed smooth a feasible measure for $\lambda_T$ by the uniform probability on $[-1/T,1/T]^2$ and discard mass outside the unit square. The original marginal caps give density at most $T$ after smoothing, and the discarded amount is at most $8/T$ by the four boundary strips. All previous constraints survive. For a new normal of maximum absolute coefficient $A>T$, integrate over the coordinate of smaller coefficient, solving for the other coordinate. The projected density is at most $T/A<1$.

## 6. What can be achieved with actual points in finitely many directions?

Let $M_T^{\rm cut}(n,\varepsilon)$ count the maximum number of distinct same-colour sites with at most two on each line whose primitive normal has maximum absolute coefficient at most $T$. Identify opposite normals, and let $k$ be the number of remaining directions. For each **fixed** integer $T\ge1$,

$$
 M_T^{\rm cut}(n,\varepsilon)=n\lambda_T+O_T(n^{k/(k+1)}).
$$

Here are the details needed to extend [the four-direction proof](README.md). The upper bound $(n+1)\lambda_T$ follows from §1, keeping just the indicated normals. For each normal use one segment in direction $v=(2/d)(b,-a)$, as in §3. The two diagonal steps still span a fundamental parallelogram of the colour lattice. Put $C_T=\lceil\frac12\sum_v\|v\|_\infty\rceil$. Start with a feasible square measure of mass $m$, dilate lengths and mass by $s=n-1-2C_T-8D$ and translate to $[C_T+4D,n-1-C_T-4D]^2$. Apply the preliminary smoothing from [§3 of that proof](README.md) with $r=4D$, then all $k$ segments. The support stays inside the board. The same tile integral gives exact total weight $sm$ and the largest individual weight is at most $1/D$. Each line sum is at most $2(\|\nabla\ell\|/\|v\|)(2/d)=2$.

After multiplying by $D$, preserve line sums on lines containing at least $k+1$ floating variables. There are at most $kq/(k+1)$ such lines for $q$ floating variables. The same rounding keeps total weight at least $Dsm$ and each line count at most $2D+k$. Splitting each line into two vertices now gives a linear $k$-uniform hypergraph of maximum degree at most $B=D+\lceil k/2\rceil$. Its number of vertices is $\Theta_T(n)$ since the normals are fixed and the two axes are present. With $D=\lfloor n^{k/(k+1)}\rfloor$ use [Corollary 1.6](https://arxiv.org/pdf/2010.04183#page=3) again with codegree bound 1, both auxiliary parameters $1/2$, and any fixed positive $\eta<(k-2)/(k(k^3+k^2-2k+2))$. Its size and degree hypotheses hold eventually. At most $B+B^{1-1/k}$ colours suffice. The largest matching has size at least $Dsm/(B+B^{1-1/k})$. Taking the supremum gives the claim since the loss is $O_T(D+nD^{-1/k})$.

Consequently

$$
 \lim_{T\to\infty}\lim_{n\to\infty}
 \frac{M_T^{\rm cut}(n,\varepsilon)}n
 =\lambda_\infty
 =\lim_{n\to\infty}\frac{P(n,\varepsilon)}n .
$$

Any fixed finite list of rational slopes lies inside some such cutoff. Thus a bound based only on those line constraints cannot push the asymptotic coefficient below the [certified lower bound for $\lambda_\infty$](certificate.md), even for actual subsets. Irrational slopes contain at most one lattice site per line.

The order of limits matters. The proof gives no uniform estimate as $k$ grows. It does not establish an integer lower bound of $(\lambda_\infty-o(1))n$ when every slope is tested on each board.
