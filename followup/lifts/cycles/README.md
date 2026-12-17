# A 144-point obstruction for no three in line

[Paper · 18 pages](Cycles.pdf) · [TeX](Cycles.tex) · [中文导读](zh.md) · [Coordinates](points.tsv) · [All collinear triples](triples.tsv) · [Lean theorem](lean/CutGap.lean)

17 December 2026. Research draft for review. Alswek directed the project. OpenAI Codex developed the construction, arguments, programs, Lean proofs and text. No claim of priority or external review is made.

## How many can we keep?

Choose among exactly 144 specified sites on the even colour of the $485$ by $485$ grid. No line may contain more than two selected points. The optimum is **107**. The linear program permits **108**, even if one also imposes all the degree-four moment tests described below. Degree five detects the obstruction.

| Model on these 144 sites | Objective bound | Where to check |
| --- | ---: | --- |
| Integer | Exactly 107 | [Proof](Cycles.pdf#page=7) and [Lean](lean/README.md) |
| Fractional with line capacities | Exactly 108 | [Proof](Cycles.pdf#page=7) and [Lean](lean/README.md) |
| Full preordering of total degree four | Exactly 108, including feasibility with the size equation | [Signed moments](Cycles.pdf#page=8) and [integer calculations](checks.txt) |
| Full preordering of total degree five | At most $108-\frac{28}{5}\sin^2(\pi/14)<107.723$ | [Analytic proof](Cycles.pdf#page=12) with finite support checks |

The degree count includes every factor. Start with Boolean equations, zero products on collinear triples, both site bounds and all line capacities. Test each equation times every allowed multiplier and each product of affine inequalities times a square within the degree limit. See [page 2](Cycles.pdf#page=2). Five is the first total degree at which the size equation 108 fails. The exact degree-five optimum is not asserted.

## The geometry

The [quadrilateral on page 4](Cycles.pdf#page=4) encodes four forbidden assignments of one parity equation as four lines. There are 12 copies. Opposite signs of an edge are joined through a blocker. This gives 18 disjoint blocks of eight with a capacity of six per block. If every block fills, the chosen signs solve 12 equations whose product gives a contradiction. A single deletion suffices to repair the all-positive choice.

There are exactly 120 collinear triples, with no four sites on a line. Each literal occurs in four triples, each blocker in one. Site 28, if reinserted into the 107-point witness, completes three triples. This local observation alone would prove only maximality. The upper bound covers all possible selections.

## Reproduction

* Read the rule on page 6 or load [points.tsv](points.tsv). Coordinates and IDs start at zero. The final two columns give twice the fractional weights and membership in a legal 107-site set.
* Run `python -B -S check.py` from this directory with Python 3.10 or later, assertions enabled. The [script](check.py) reconstructs the coordinates, compares the tables, evaluates all 487344 determinants and checks the cuts and moment calculations. It verifies 3655 localising matrices by integer elimination and 2331890 products. The degree-five checks cover the four choices per edge, the cut sequence and the support sizes. The angle argument is given on page 14. Compare [expected output](checks.txt).
* Follow the [Lean guide](lean/README.md). The theorem `CutBoard.exact_gap` proves the two integer and the two real LP bounds from actual coordinates. The moment arguments are separate. [Kernel audit](lean/audit.txt)
* To rebuild the PDF use `tectonic Cycles.tex`. The drawings are included in the source. [SHA-256 manifest](SHA256SUMS)

This is a restricted input. It gives no upper bound for the whole colour in [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9). For asymptotic lower bounds on the strength required of moment relaxations see the [earlier paper](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/174d16adde361df4ed60e05f25339407482f8395/followup/lifts/windows/Windows.pdf).
