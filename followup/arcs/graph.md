# An elementary graph proof of the tangent estimate

[Lean proof](lean/ArcTangents.lean) · [Geometric formulation](tangents.md)

Let $K$ be a finite field of size $p$. Here $p$ can also be a prime power. On a set $I\subseteq K$ let $y$ be injective, with no three points $(i,y_i)$ collinear. Put $k=p-|I|$. For a fixed slope $s\ne0$ at most $2k$ points have no partner of slope $s$.

## Divided differences

Write $w_i(T)=iT-y_i$ and $s_{ij}=(y_i-y_j)/(i-j)$. Suppose polynomials $F_i(T)$ of degree at most $m$ satisfy
$$
 F_i(s_{ij})=F_j(s_{ij}),\qquad [T^m]F_i(T)=H(i)
$$
for a monic polynomial $H$ of degree $m$. On any subset $J$ with the $w_i(s)$ distinct and all $F_i(s)=0$, we claim $|J|\le m$.

At $m=0$ all $F_i$ are identically one. Otherwise take $a\in J$, if nonempty, and replace the data on $J\setminus\{a\}$ by
$$
 F'_i(T)=\frac{F_i(T)-F_a(T)}{(i-a)(T-s_{ia})},
 \qquad H'(X)=\frac{H(X)-H(a)}{X-a}.
$$
The quotients are polynomials of degrees at most $m-1$, with the same leading-coefficient relation and $H'$ monic. At $s_{ij}$ the two denominators coincide, since they are $w_i-w_a$ and $w_j-w_a$. They are nonzero by the arc property. The new data therefore agree at the pairwise intersections. The zeros at $s$ persist since $w_i(s)\ne w_a(s)$. Induction proves the claim. Primes on $F,H$ denote the new polynomials.

## Secant product

Put
$$
 g(X)=\prod_{u\in K\setminus I}(X-u),\qquad
 M_i=K^\times\setminus\{s_{ij}:j\in I,\ j\ne i\},\qquad
 f_i(T)=g(i)\prod_{t\in M_i}(T-t).
$$
All slopes from $i$ are distinct and nonzero. Thus $|M_i|=k$. For a pair $i,j$ put $b=s_{ij}$. The product
$$
 f_i(b)(i-j)\prod_{a\in I\setminus\{i,j\}}
 (b-s_{ia})(i-a)
 =
 \left(\prod_{t\in K^\times\setminus\{b\}}(b-t)\right)
 \prod_{v\in K^\times}v
$$
completes the factors in both coordinates. Interchanging $i,j$ leaves every factor inside the product over $a$ unchanged, because the factor is $w_i(b)-w_a(b)$. All are nonzero. Thus $f_i(b)=-f_j(b)$. Apply the claim to $F_i=f_i^2$, $H=g^2$, $m=2k$, and the points having no partner of slope $s$. This proves the tangent estimate.

## If an axis has a pair

Suppose $A=(x_0,b)$ and $B=(x_0,c)$ are arc points, $b\ne c$. Discard them and map each remaining point $(x,y)$ to
$$
 (u,v)=\left(\frac{y-b}{x-x_0},\frac{y-c}{x-x_0}\right).
$$
All denominators are nonzero. Each new axis is injective, since equality would give a secant through $A$ or $B$ with a third point. The new determinant is the old one multiplied by $(b-c)/\prod_i(x_i-x_0)$, so the new set is an arc. Its slope-one lines are precisely the old columns, as $v-u=(b-c)/(x-x_0)$.

If $N'$ points remain, the number of their occupied columns is at most both $N'$ and $(N'+2(p-N'))/2$ by the tangent estimate. Thus it is at most $2p/3$. Adding the original column proves $h\le(2p+3)/3$, the column estimate needed for the [ordinary window](ordinary.md).
