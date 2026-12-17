# Lean replay of finite lemmas

[42-page manuscript](../Windows.pdf) · [Recorded checks](audit.txt) · [Rebuild driver](verify.py) · [Kernel replay](Replay.lean)

Use Lean 4.19.0 and Mathlib v4.19.0. With Lean and the Mathlib dependencies already built and on LEAN_PATH, run `python -B -S verify.py` from this directory. Alternatively use the supplied Lake configuration.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The driver copies source files to a temporary directory, recompiles the 20 local modules, imports only their library dependencies in the base environment and replays the safe local declarations through the kernel. In the recorded run this covers 255 declarations. It skips 229 unsafe or partial compiler auxiliaries and checks the axioms of 106 named theorems against propext, Classical.choice and Quot.sound. The driver rejects warnings, errors and panic messages as well as missing targets.

## What to inspect

* **Pages 6–8.** [WinParity](WinParity.lean) and [WinExpand](WinExpand.lean) derive boundary growth and uniqueness from the finite sparsity assumption. [WinMom](WinMom.lean) and [WinKernel](WinKernel.lean) construct the signed character blocks and prove positivity. [WinOK](WinOK.lean), [WinHit](WinHit.lean) and [WinClause](WinClause.lean) prove positivity and identities for finite tests with indicators and clauses.
* **Pages 9–10.** [WinVolume](WinVolume.lean) and [WinPivot](WinPivot.lean) use Cramer's rule with integer columns. [WinPrune](WinPrune.lean) proves the simultaneous pruning step with a given round bound. [WinProtect](WinProtect.lean) controls losses on exceptional events. [WinFactors](WinFactors.lean), [WinProduct](WinProduct.lean), [WinAffine](WinAffine.lean) and [WinTransfer](WinTransfer.lean) prove product estimates for the specified finite inputs. The base readout, probability bounds and numerical slack are hypotheses where used.
* **Pages 13, 25, 27, 30 and 35.** [WinLines](WinLines.lean) and [WinLift](WinLift.lean) give integer alignment identities for lifted differences. [WinEar](WinEar.lean) proves the alternative between the two reductions. [WinCentre](WinCentre.lean) compares linear scores under pointwise perturbations. [WinBand](WinBand.lean) checks pair and covariance inequalities and several numerical implications in the counting argument.

The files prove parts of the finite arguments. They do not fix a board and construct all required moments, prove the probability estimates or the asymptotic theorems, certify the stated size bounds from first principles, or solve the integer conjecture. See [page 40](../Windows.pdf#page=40).
