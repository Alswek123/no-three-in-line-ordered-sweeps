# Checks for the standalone discrete Heilbronn draft

18 December 2026. The [paper](Lattice.pdf) is an unrefereed research draft. These are Codex checks. No independent human verification or full formalization is claimed.

## Statement and reference check

The [ordinary OEIS entry](https://oeis.org/A248866) and [internal record](https://oeis.org/A248866/internal) give the doubled minimum area on a square lattice with $n$ sites on a side. The conjectural comment concerns the number of integers occurring infinitely often. The draft quotes that comment on page 1. It does not specify a conjectured pair of values or attribute the conjecture to a named person. We use the absolute value of the determinant, so a collinear triple has value zero.

The ordered selection argument builds on [Prellberg, Theorem 2 and proof](https://arxiv.org/pdf/2612.12629v1#page=2). The proof for the present determinant condition appears in full on pages 4–9. No priority search or resolution of the continuous Heilbronn problem is claimed.

## Exact arithmetic replay

The [standard-library script](check.py) ran with assertions enabled on Python 3.12.0 and Python 3.12.16. Both runs exited with code zero and produced the following output.

~~~text
Uniform risk coefficient is below 194335087947/197192000000 < 99/100
Integral numerators [97, -15, 50, -85, 0, -47] over 125 max 97/125 threshold 125/194 - 3/pi^2 > 17/50
Integral numerators [748, -65, 420, -680, 0, -423] over 980 max 187/245 threshold 245/374 - 3/pi^2 > 7/20
Divisor sums through a=100 and weighted inner sums through n=25 passed
29848 positive-gap row counts and all tested column ties passed
Local multiplier identities and 512 binary histories passed
~~~

The printed risk fraction uses the weaker lower bound $157/50$ for $\pi$. The two integral polynomials are calculated by multiplying monomials and integrating them in rational arithmetic. Negativity of each quadratic discriminant gives an exact maximum at $z=0$. The arithmetic checks use no floating-point tolerance.

The script also checks the divisor identity for $1\le a\le100$ and the weighted inner sums of (13) for all $2\le n\le25$ and $0\le r<n$. For $2\le n\le13$, every pivot row, $1\le b\le a<n$ and $0\le T\le7$, it compares direct point counts with the upper count from the row congruence after dropping the restriction on the other row. It verifies the complete periods plus cyclic remainder count exactly, including modulus one. The $b=0<a$ bound is checked separately.

The local trial checks cover 49 rational trial probabilities and products of one through eight active multipliers. For an isolated part of capacity one or two the script tests all 256 length-eight binary sequences per capacity. The trial probabilities vary with the position and number of successes. These tests stop at saturation. They do not simulate the full coupled board process.

## Proof review notes

- **Selection and stopping, pages 4–5.** Every selected triple is separated. A small nonzero determinant then forces each joining direction to have height at least $n^{1/3}/T$ when $T>0$. A low line has two preassigned parts, each of capacity one. Every part load uses the pretrial factor. The last trial before cancellation contributes its whole increment. Frozen zero weights, positive retired weights and skipped trials are distinguished.
- **Dependent products, page 6.** A trial with both a capacity witness and an area witness still receives only one update. Omitting a part removes that update if the part itself supplies it. Any remaining area-only update on the omitted line is confined to high directions. Discounting the product uses a quantity fixed before each draw. A test for an actual selected site uses the success branch, on which none of the later multipliers increases.
- **Multiple witnesses, pages 7–8.** The expansion applies the product bound once per tuple. A repeated site has a deterministic cost bound, including when its role changes. Two pivots sharing one fresh actual witness are counted separately with the difference vector between that witness and the common trial. The argument multiplies their two masses only once apiece.
- **Limits, page 9.** The moment order for the line loads grows with $n$. For the off-line guard it is fixed after choosing a polynomial tail exponent. For the weighted retirement estimate it is fixed while taking the limsup in $n$, and only then sent to infinity. This distinction avoids an unsupported uniform bound for growing moments.
- **Refinement, pages 10–13.** The gcd expansion handles zero determinants. The Fourier estimate is over all residues with a positive part before restricting to units. It uses a cyclic interval, so its error is uniform in the pivot row. Small moduli, including modulus one, use the elementary counting bound. The paper needs no numerical search or table for either profile.

The preceding finite examples in the README are from [Yassir Essai’s repository](https://github.com/axiom-archivist/heilbronn-a248866). Its public page links the Palomar record. The finite witnesses and their Lean proofs were not replayed as part of this work.

## Typesetting and output

The source was compiled with Tectonic 0.17.0+20260731 using cached TeX files. The build emitted a local Fontconfig diagnostic about its default configuration. It exited successfully. The final TeX log contained no overfull or underfull boxes, missing characters or unresolved references. Poppler rendered all 13 A4 pages. The pages were visually inspected and the PDF text bounds, 13 bookmarks and external link destinations were checked with pdfplumber and pypdf. A checksum comparison confirmed that the delivered PDF matches the inspected build. The output contains a creation date so rebuilding need not reproduce its bytes.

All fonts are embedded. Some text extraction tools return glyph identifiers for mathematical symbols in the Computer Modern symbol and extension fonts. For exact formula reuse, consult the supplied [LaTeX source](Lattice.tex). The symbols render correctly in the inspected pages.

These checks support reproducibility of the arithmetic and typesetting. The global estimates, finite Fourier proof, and selection law still depend on the mathematical arguments in the draft.
