# Lean 4 proof checks for balanced rounding

The code uses Lean 4.19.0 and Mathlib v4.19.0. In this folder run

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

If the dependencies have already been built and are on `LEAN_PATH`,
use `python -B -S verify.py`. No previous object files for the local
modules are required. [verify.py](verify.py) compiles in a clean
temporary directory and invokes the separate [Replay.lean](Replay.lean)
executable to replay the local safe declarations into an environment
built from the library imports. The replay inspects named theorems
and permits only `propext`, `Classical.choice` and `Quot.sound` among
their axioms. See [audit.txt](audit.txt). Two fresh runs produced
identical logs, including the counts of thirteen modules, 122 kernel
declarations and 105 skipped unsafe or partial compiler auxiliaries.
The 63 targets are listed by name in both scripts.

## Entry points in the Balance namespace

* [Example.exact_example](BalanceExample.lean) proves the exact distribution
  on the ten sites shown on [page 32](../Balance.pdf#page=32).
  It uses [count_law](BalanceFinite.lean), the displayed rows with a common
  denominator, and kernel reduction for concrete arithmetic. The coordinate
  and injectivity checks are separate named results. The example makes no
  optimality claim and has no pricing assumption.
* [balanced_of_prices](BalanceSets.lean) takes a family of admissible
  floor and next-size pairs and a price-response guarantee for the
  perturbed vectors. Its conclusion is a set-valued distribution with
  exact marginals and probabilities of the two sizes. The greedy norm
  bound is in [BalanceGreedy](BalanceGreedy.lean), the positive rational
  correction in [BalanceSimplex](BalanceSimplex.lean), and the finite
  implication in [BalanceLaw](BalanceLaw.lean).
* [restore](BalanceRestore.lean) combines reserved distributions with
  the normalized remainder.

## Local inequalities

| Module | Selected checks |
|---|---|
| [BalanceTrial](BalanceTrial.lean) | One-trial means, products, discounts, marked coin, deterministic choice |
| [BalanceCap](BalanceCap.lean) | Line recurrences, pre-saturation bounds, rounding and product estimates |
| [BalanceGeometry](BalanceGeometry.lean) | Divisor and spacing identities, shell bound, new trial and deletion lemma |
| [BalanceTriple](BalanceTriple.lean) | Ordered distinct triples and monotonicity |
| [BalanceCost](BalanceCost.lean) | Signed second moment, triggers, loss and high-direction terms |
| [BalancePrice](BalancePrice.lean) | Penalty, trimming and signed price identity |

The price-response hypothesis in the general theorem is substantive.
The global sweep argument, estimates for whole families of products,
asymptotics and bit complexity are written proofs. No end-to-end Lean
claim is made for the asymptotic result or its geometric applications.
