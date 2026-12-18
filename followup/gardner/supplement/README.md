# Supplement to *Small maximal lattice caps and the cost of prescribed points*

The manuscript gives the proofs. The Lean sources check a subset of the theorems. The small Python calculations illustrate the construction or test finite identities used in the arguments. They do not supply any asymptotic assumption.

## Lean coverage

* [GardnerBounds.both_bounds](lean/GardnerBounds.lean) gives the lower bound of Theorem A and an upper bound of $N\exp(-u(N)/2000)$ for the same minimum. See [LeanUpper.md](LeanUpper.md) for that construction, a variant of reference [9]. The improved upper estimate in (1) and the extra coverage guarantees are outside this formal proof.
* [Fifths.lattice_estimates](lean/Lattice.lean) includes the two estimates in Theorem C with unordered pairs, on boards of polynomial side. Passing to ordered pairs changes an absolute factor.
* [Planting.prescribed](lean/Planting.lean) gives the finite-law transfer in Theorem D. Its application to the ordered sweep and the numerical inputs of Section 16 are not part of the Lean proof.
* Theorems B, E and F have no Lean proofs in this archive.

## Reproduce the proof

Use Python 3.10 or later and a built Mathlib v4.19.0 project with Lean 4.19.0. From that project, run the following with the path to this directory.

~~~sh
lake env python -B -X utf8 /absolute/path/to/gardner/lean/verify.py
~~~

Alternatively, set `GARDNER_LEAN` to the absolute path of the executable and `LEAN_PATH` to the built library directories for Mathlib and its dependencies, separated by your platform's path separator. Run `python -B -X utf8 lean/verify.py` here. The script writes only into a fresh temporary directory inside `lean/` and needs no network access or precompiled project proofs.

1. [verify.py](lean/verify.py) rebuilds the import closure of [GardnerBounds.lean](lean/GardnerBounds.lean) and [Planting.lean](lean/Planting.lean) from source, with one Lean thread. It checks the compiler version and rejects warnings and common proof escapes.
2. [Audit](lean/Audit.lean) prints the definitions, selected statements and axiom lists for all 676 named results in the audit.
3. [Replay](lean/Replay.lean) starts from the library dependencies alone. It rejects local axioms, replays the safe local declarations using `Lean.Environment.replay` and checks all 676 names in the replayed environment. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. The proof modules do not import either audit program.

The [recorded run](lean/audit.txt) checked 52 proof modules, 1,833 safe declarations and 676 named results. It excluded 898 unsafe or partial compiler auxiliaries from kernel replay. The final line is `PASS clean verification 52 modules`. The compiler, kernel and library installation remain trusted dependencies. [SHA256SUMS](SHA256SUMS) lists all other files in this directory.

## Figure and exact checks

In the extracted directory use ordinary Python 3.10 or later with assertions enabled. These checks use only the standard library.

~~~sh
python -I -B -S figure-1.py
python -I -B -S checks/conic_pivot_check.py
python -I -B -S checks/identities.py
python -I -B -S checks/mask_check.py
~~~

[Figure 1](figure-1.png) compares lines from the origin on the stretched parabola and the reciprocal heights of the chords. The first command prints every plotted endpoint and the exact counts. To draw it again, install ReportLab and put Poppler's pdftoppm on PATH, then run `python -B figure-1.py --draw` in a working copy. This updates the image and writes a PDF. Raster fonts may vary by system. The other programs test small instances of the conic, determinant, scaling, congruence and conditional-probability calculations. [Expected output](expected.txt) records all four runs.

## Rights and credits

Verification license for the included proof sources, programs, illustration and check data. Readers may download, copy, run and locally modify these materials free of charge to reproduce, test or independently assess the results. No external library or third-party dataset is bundled. Alswek directed and organized the research. OpenAI Codex developed the arguments, proofs, checks and exposition.
