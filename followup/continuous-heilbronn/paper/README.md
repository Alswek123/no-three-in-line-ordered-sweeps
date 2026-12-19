# A two-coordinate lower bound for the Heilbronn triangle problem

Research manuscript, 18 December 2026. The result concerns arbitrary real points in the closed unit square.

For all sufficiently large n the minimum area in some n-point set is bounded below by a positive constant times n^(-2+17/1494) (log n)^(-19/1494). In particular a fixed saving of 1/88 is admissible. The optimal saving remains open. No full Lean verification or independent human review is claimed here.

## Files

- HeilbronnCoordinates.pdf is the typeset manuscript. HeilbronnCoordinates.tex is the source for XeLaTeX or Tectonic. Abstract.md and Manuscript.md hold the abstract and text separately.
- Sections 2–4 construct the columns. Sections 5–8 count triples and distinguish the exceptional residue case. Section 9 gives the area bound for all sufficiently large n.
- The proof uses the lattice estimates in reference [1]. Proposition 7 in this paper gives the bound for nonzero determinants with unequal column limits.

## Auxiliary checks

The paper contains the complete asymptotic argument. This supplement illustrates the exact algebra, a small instance and the exponent calculations.

## Reproduction

From the extracted directory, use stock Python 3.10 or later with assertions enabled.

```text
python -I -B -S check.py
```

No third-party packages, network access or input files are used. The script runs on a single CPU. It uses seed 20261218 for the example transformations and digit choices. The identities and case counts do not depend on the particular choices.

## What is checked

- Section 2. Compare the 216 signed products with the four weighted Laurent determinants. Check the 30 nonzero ordered coefficients, including all signs.
- Section 3. At r = 43, use the noncube 3 and certify m = 38 by rational bounds on log 43. Take seven values per coordinate, two source columns for each label, and seven primes drawn deterministically from disjoint intervals. Test the pivot for the square-divisibility condition on all 42 ordered pairs of distinct values. Check the Chinese remainder construction, the small-determinant window and (11) on all 161700 unordered triples of the 98 sources with repetition allowed.
- Sections 4–9. Check selected powers of r and log r, including the population scale, the conversion to area and the margins in several error estimates, with rational arithmetic.

The small instance does not sample the final real point set. In particular it does not check the asymptotic probability bounds, which are proved in the paper.

## Expected console output

```text
Wedges: 216 signed products, 30 nonzero ordered coefficients, OK
Square divisibility: injective digit changes for 42 ordered pairs
Field: r=43, noncube=3, m=38, coordinates=7, sources=98
CRT primes: 640789463 1922368333 1047049944971 5767104971 17301314881 3141149834939 9423449504669
Triples (unordered with replacement): 161700 repeat 14308 corner 14112 other 133280
Population: r^(1494/17) times (log r)^(19/17)
Saving exponent 17/1494, logarithmic loss exponent 19/1494
All exact checks passed.
```

## License and credits

Verification license for check.py. Readers may download, copy, run and locally modify this program free of charge to reproduce, test or independently assess the results. There are no bundled external data or libraries. Alswek directed and organized the work. OpenAI Codex developed the argument, program and text.

SHA256SUMS gives the SHA-256 digests of the other files in this archive.
