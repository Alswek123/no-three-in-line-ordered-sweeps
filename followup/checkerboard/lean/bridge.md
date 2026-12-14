# From the verified continuous minimum to the finite LP

This is a guide to the Lean proof of the discrete step. See [GridLower](GridLower.lean), [GridUpper](GridUpper.lean) and the [original LP and final theorems](Prellberg.lean). Its only continuum input is [Board.square_optimum](Full.lean). It gives a second route to [the bounds for the four-direction LP](../README.md) that does not require identifying an optimizer among Borel measures.

Write $b=(n-1)/2$ and fix a colour $\varepsilon\in\{0,1\}$. For the finite **dual**, charge nonnegative prices $a_i,b_j,c_k,d_l$ on the levels

$$
 X=i,\quad Y=j,\quad (X+Y-\varepsilon)/2=k,\quad (X-Y-\varepsilon)/2=l.
$$

At each site $(X,Y)$ of this colour the four incident prices must sum to at least one. The objective is twice the sum of all prices. This finite dual is feasible and the packing LP is feasible and bounded, so the minimum equals the packing maximum $L$ by finite linear programming duality.

The Lean proof only needs a threshold form of this fact. For a positive target $M$, consider the line loads of all nonnegative weight vectors of total mass $M$. They form a compact convex set. If it misses the region of loads at most 2, strict separation gives a functional larger on the compact set. Its coefficients on the active lines are nonnegative, since the other region extends arbitrarily far down each coordinate. Evaluate it on the vector of twos and on each placement of mass $M$ at a single site. After rescaling by the separating threshold this gives a cover of cost less than $M$. [Separation.lean](Separation.lean) uses this argument, and weak duality gives the converse.

On the continuous square $[-1,1]^2$, the Lean theorem gives the minimum $\alpha$ of the sum of integrals over $[-1,1]$ of four nonnegative continuous prices satisfying

$$
 A(u)+B(v)+C((u+v)/2)+D((u-v)/2)\ge1 .
$$

## Lower bound by coupled rounding

Assume $n\ge4$ and put $s=n-3$. For $(u,v)$ in the continuous square put $x=b+su/2,\ y=b+sv/2$, both in $[1,n-2]$. Set $r=(x+y-\varepsilon)/2$ and $t=(x-y-\varepsilon)/2$. For independent uniforms $U,V$ on $[-1/2,1/2]$, round to nearest integers by

$$
 I=\lfloor r+U+V+1/2\rfloor,\qquad J=\lfloor t+U-V+1/2\rfloor .
$$

Take $X=I+J+\varepsilon$ and $Y=I-J$. The colour is automatic. Almost surely $|X-x|<2$ and $|Y-y|<2$, so these integers are on the board.

Here is why each expected price depends only on the corresponding form. Let $H(w)=(1-|w|)_+$. If two reals sum to $z$ and the fractional part of the first is uniform, the sum of their nearest integers equals $i$ with probability $H(z-i)$. Indeed the sum lies in $\{\lfloor z\rfloor,\lceil z\rceil\}$ almost surely, and each rounding error has mean zero as both fractional parts are uniform. Equivalently, count the lengths of the two subintervals split at the fractional part of $z$. This also works for differences by negating the second real.

Conditional on $U$, the two rounding arguments before adding $1/2$ have a fixed sum and uniform fractional parts as $V$ varies. Conditional on $V$, the difference is fixed and the fractional parts are uniform as $U$ varies. For an individual rounding integrate out $V$ first. It follows that

$$
 \Pr(X=i)=F(x-i),\quad \Pr(Y=j)=F(y-j),\qquad
 \Pr(I=k)=G(r-k),\quad \Pr(J=l)=G(t-l),
$$

where

$$
 F(w)=\tfrac12\int_{-1}^1 H(w+z)\,dz,\qquad
 G(w)=\int_{-1/2}^{1/2} H(w+z)\,dz .
$$

Both kernels are nonnegative, continuous and have integral one on the real line. Extend the finite prices by zero elsewhere. Their expected values define four continuous prices, for instance

$$
 A(u)=\sum_i a_i F(b+su/2-i),\qquad
 C(q)=\sum_k c_k G(b-\varepsilon/2+sq/2-k).
$$

For $B$ replace $u,i,a_i$ by $v,j,b_j$. For $D$ replace the constant $b-\varepsilon/2$ by $-\varepsilon/2$ and use $d_l$. Taking the expectation of the finite cover proves the square cover pointwise. The slope of each substitution is $s/2$. Each integral costs at most $2/s$ times the corresponding sum of prices, since each kernel has integral one. Thus $\alpha\le L/s$.

## Upper bound by averaging the continuous cover

Now take $s=n+1$ and an optimal continuous cover. Given a finite site, evaluate the continuous inequality at

$$
 u=2(X-b+U+V)/s,\qquad v=2(Y-b+U-V)/s .
$$

Both coordinates lie in $[-1,1]$. The four expectations define finite prices on the indicated levels. For the first two forms the displacements before scaling have density $H$, whose integer translates sum to one. Thus the sum of expected prices over a family of axial levels is at most $s/2$ times its continuous integral. For the third form the argument is $2(k+\varepsilon/2-b+U)/s$. The fourth is $2(l+\varepsilon/2+V)/s$. The translated unit intervals tile the line, giving the same integral bound. Nonnegativity allows omitting missing levels. The resulting finite cost is at most $s\alpha$.

Combining the two bounds gives $(n-3)\alpha\le L(n,\varepsilon)\le(n+1)\alpha$. This holds for both colours, so it gives all three limits in [Prellberg's Conjecture 1](https://arxiv.org/pdf/2605.09215v2#page=9). The rounding above is applied to a **single location when averaging prices**. It provides no simultaneous rounding of a packing to a set of distinct points.
