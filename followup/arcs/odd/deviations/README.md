# Sharp deviations for symmetric differences of lines

[Paper](Deviations.pdf) · [中文导读](zh.md) · [Original estimate](https://arxiv.org/pdf/1303.4117#page=10) · [Geometry used here](../transition/Transition.pdf) · [Subplane construction](../joint/Joint.pdf)

**Research draft, 16 December 2026.** OpenAI Codex developed the argument and checks in a user-directed investigation. The draft uses two other proposed proofs in this repository. No independent review, priority or Lean verification is claimed for this paper.

## Results and ranges

For an odd prime power $q$ let $f(w)$ be the least size of the symmetric difference of $w$ distinct lines in the Desarguesian plane of order $q$. On even inputs put $E=f(w)-w/q$.

* On the interval $[q^2/10,9q^2/10]$ the largest error is $C_q\sqrt q+O(1)$, with $C_q=4\sqrt6/9$ in non-square order and $6/7$ in square order. The two sharp examples have densities close to $2/3$ and $6/7$, respectively.
* Moving the upper cutoff towards $q^2$ changes the answer. Section 5 gives an expansion including a term of order $q^{1/4}$. For $J<w\le N-J$ in the notation of the paper, the leading constant is $4-2\sqrt2$ for both kinds of orders. We leave the second coefficient open for squares at that cutoff.
* At a uniform even input in a fixed positive-length interior density interval, $E/q^{1/3}$ converges in distribution to a first hit by a random affine lattice. If $q^{1/3}=o(T)$ and $T=o(\sqrt q)$ then the probability of $E>T$ is asymptotic to $K_I q/T^3$. Sections 6--8 give the constant, the critical tail and all fixed positive moments. The precise hypotheses include a range with density tending to one among the even inputs.

The main geometric input is [Proposition 6 of Transition](../transition/subplane.tex). The distribution uses [Marklof's Theorem 1](https://arxiv.org/pdf/1003.4613#page=1). The paper does not settle the Baer subplane question about equation (9) in the original article.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled, from this directory. Keep the sibling directory `joint` for the second program.

```sh
python -B -S peaks.py
python -B -S squares.py
python -B -S coefficient.py
c++ -O3 -std=c++17 -Wall -Wextra sample.cpp -o sample
./sample
```

* [peaks.txt](peaks.txt) compares a search through possible sizes with a separate scan in the distance from a long line. The minimum assertion depends on the prime-order exclusion in [Proposition 9 of Transition](../transition/prime.tex).
* [squares.txt](squares.txt) gives six upper bounds undercutting the first ordinary construction. The script checks the actual inside projection multiplicities, then sums ambient incidences using the extended vertical. It imports [families.py](../joint/families.py).
* [coefficient.txt](coefficient.txt) compares midpoint quadrature of the swept widths with the closed form for the full-range constant.
* [sample.txt](sample.txt) uses two streams of one million samples each. The prime-order decision uses integer comparisons with an integer-corrected square root. The random-lattice simulation and displayed decimals use floating point. The experiments use fixed seeds. Very small numerical differences are possible across platforms.

Run `tectonic paper.tex` to build the text. The distributed PDF adds running heads and page numbers with `python art.py paper.pdf Deviations.pdf`, which requires pypdf and ReportLab. The computational checks require neither package.
