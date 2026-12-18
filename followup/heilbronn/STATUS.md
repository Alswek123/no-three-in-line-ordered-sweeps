# Discrete Heilbronn proof interfaces

18 December 2026. [Lattice.pdf](Lattice.pdf) is a standalone, unrefereed draft. This file describes the mathematical statements that a separate formalization could target. No Lean result is inferred from this file or from [check.py](check.py).

## Statement and units

For $n\ge 3$ let $B_n=\{0,\ldots,n-1\}^2$. On every subset of cardinality exactly $n$ take the minimum of $|D(v,i,j)|=|\det(i-v,j-v)|$ over pairwise distinct triples, including collinear triples. The maximum of those minima is $a(n)$. In these units $|D|=2\,\mathrm{area}$. The short result is eventually $a(n)>(\log n)/8$. The sharper results are

$$
\liminf_{n\to\infty}a(n)/\log n
\ \ge\ 245/374-3/\pi^2\ >\ 7/20,\qquad
125/194-3/\pi^2\ >\ 17/50.
$$

The second constant follows from a separate profile in the paper. The immediate consequence that each fixed integer occurs only finitely often already follows from the short result.

## Selection lemma, pages 4–9

Inputs are a deterministic linear order, positive masses $m_i\le19/(10n)$ and an integer cutoff $0\le T=O(\log n)$. Fix $0<\eta<1/20$. At each pivot $v$ require the mass sum over distinct pairs of earlier sites $j<i<v$ with $|D(v,i,j)|\le T$ to be at most $(1-2\eta)\log n$. A legal set then exists in a probability distribution with all selection marginals at least $(1-o(1))m_v$, uniformly in $v$. Every selected pair has maximum-norm distance at least $d=n^{1/3}$.

The final paper uses **two capacity-one parts** on each line of primitive height at most 64. Assign sites to the lighter part at each step. The final difference is at most the largest site mass. Thus each part has mass at most $0.95+0.95/n\le0.96$ for large $n$. Its load cutoff is $39/40$. Higher lines have a single part of capacity two with cutoff $8/h+n^{-\eta/2}$. All trial multipliers are either one or $(1-X_i)/(1-p_i)$. This replaces the earlier half-multiplier implementation.

Maintain $F_B$ for a part $B$ by applying the second multiplier precisely when one place remains before the trial. In $S_B$ add $p_i/F_B(i)$ at each active trial in $B$, using its pretrial factor even before that part becomes restrictive. Up to saturation $1\le F_B\le(1-S_B)^{-1}$. A saturated part has zero factor and no later active trials. The global off-line cutoff is $n^{-\eta/2}$. Upper retirement occurs at normalized weight $n^{1-\eta}$, so $p_i\le 2n^{-\eta}$. All stopping rules include the complete triggering trial.

The principal proof obligations are the product bound (8), the line moments (9), the common-witness count on page 8, and the weighted fixed moments (11). In (8), omitting a part still leaves updates triggered solely by nonzero determinants. Those have joining height at least $n^{1/3}/T$ for $T>0$.

## Counting and profiles

For the short result use lexicographic order, $m=1001/(1000n)$ and $T=\lfloor(\log n)/8\rfloor$. The risk coefficient is bounded by $(1001/1000)^2(6/\pi^2+3/8)<99/100$. Equation (3) supplies the harmonic divisor asymptotic. The bound leaves fixed slack for $\eta=1/200$.

For the stronger bounds use masses $m_v=s f(r/n)/n$ in column $r$, with $s>1$ sufficiently close to one and $s\max f<19/10$. Both profiles integrate to one. For $z=1-x$ let

$$
 K_f(x)=\int_0^x f(x-t)\left(\int_0^1 f(x-tu)\,du\right)dt.
$$

- $f=(3+6z^2)/5$ gives $K_f=(97-15z+50z^2-85z^3-47z^5)/125\le97/125$. Use $85z^2-50z+15=85(z-5/17)^2+130/17$.
- $f=(4+9z^2)/7$ gives $K_f=(748-65z+420z^2-680z^3-423z^5)/980\le187/245$. Use $34(680z^2-420z+65)=5(68z-21)^2+5$.

The required uniform risk estimate (12) for $T=\lfloor c\log n\rfloor$ is $s^2(6/\pi^2+2c)K_f(x)\log n+o(\log n)$ as an upper bound. It uses the weighted gcd sum (13) and the finite Fourier estimate (14), with the positive part before restricting to invertible residues. Take any fixed $0<c<1/(2\max K_f)-3/\pi^2$ before choosing $s,\eta$. This order of limits is essential.
