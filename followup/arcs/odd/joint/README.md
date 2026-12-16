# Prescribed odd-line counts and a fourth-power correction

[Paper](Joint.pdf) · [中文导读](zh.md) · [Companion paper on the transition](../transition/Transition.pdf)

For a point set in the Desarguesian projective plane of odd order $q$, write $n$ for the number of points and $W$ for the number of lines meeting it oddly. Put $N=q^2+q+1$.

## Results

**Prescribed pairs.** Let $F=2q^{3/2}+\sqrt2\,q^{5/4}+100q$. For all sufficiently large odd prime powers, every pair of integers in $F\le n,W\le N-F$ with $W\equiv qn+(n\bmod2)\pmod4$ is attainable. The construction places a family of lines and a family of points together so that all their mutual incidences form a matching. The two families control the two desired cardinalities separately after accounting for that matching.

**A second term depending on the extension degree.** Let $B(q)$ count the even inputs through $2q^{3/2}$ for which the least symmetric difference of the chosen lines has size at most $q/2$. The leading term is $q^{3/2}/3$. The coefficient of $q^{5/4}$ is

| Order | Coefficient |
| --- | --- |
| $q$ not a fourth power | $-2^{5/2}/15$ |
| $q$ a fourth power | $-2^{5/2}/15+7/192-3\sqrt6/320$ |

The mechanism is a subplane of order $q^{1/4}$. The [concentration argument](../transition/subplane.tex) controls which gaps it could fill. An explicit construction both inside and outside the subplane attains the interior of the limiting region. The exact correction follows by integration. This concerns the range highlighted by Balister, Bollobás, Füredi and Thompson on [page 15](https://arxiv.org/pdf/1303.4117#page=15).

The manuscript is an AI-assisted proof for independent review. Its conclusions have no Lean verification attached. The results leave the exact minimum undetermined at many individual inputs.

## Reproduction

Run these commands using Python 3.10 or later, with assertions enabled. No third-party Python packages are needed for the checks.

~~~sh
python -B -S pairs.py
python -B -S fourth.py
python -B -S extension.py
python -B -S volume.py
~~~

* [pairs.py](pairs.py) checks 24 prescribed pairs in two prime orders, using the actual products of the chosen parameters. It also counts every line of six smaller configurations directly. [Output](pairs.txt)
* [fourth.py](fourth.py) checks two gap entries for $q=65537^4$, including a case with 7,864 outside points on specified verticals. It constructs the inside families and counts the changed verticals and pairs. The finite examples use an adjusted rounding choice, with the capacity inequalities checked explicitly. The ambient plane is too large for full enumeration. [Output](fourth.txt)
* [extension.py](extension.py) separately checks the outside configuration over nine quartic extensions by arithmetic in a polynomial basis. Line ranks test intersections with the subplane. Every outside triple is checked. [Output](extension.txt)
* [volume.py](volume.py) evaluates the antiderivatives and compares the constant with midpoint sums of the overlap of the two intervals. The largest grid has spacing $1/2048$. [Output](volume.txt)

These are consistency checks of the constructions and arithmetic. The paper proves the limit separately. The [source](articlebody.tex) can be typeset with Tectonic, or use [paper.tex](paper.tex) followed by [art.py](art.py) to add the running heads.
