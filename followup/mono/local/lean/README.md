# The finite colouring step in Lean

**Scope.** For a finite set $U$ of integer pairs, let $t(A)$ count unordered triples of distinct points of $A$ with zero integer determinant. Assume $9t(A)<5|A|$ for **every nonempty** $A\subseteq U$. Then one can colour $U$ with three colours so that deleting any one colour leaves a set with no three collinear. Some such deletion leaves at least $2|U|/3$ points. The proof uses no height or parity assumption.

The [asymptotic construction](../README.md) obtains this hypothesis simultaneously for all sufficiently small subsets by a probabilistic argument and a numerical certificate. Those parts are outside Lean. No assertion here gives a large no-three-in-line subset of the entire checkerboard from a density bound valid only on small subsets.

| File | Statement |
|---|---|
| [SparseTriples.lean](SparseTriples.lean) | For a finite family of triples, assume $9|F|<5|\bigcup F|$ for every nonempty subfamily. In every nonempty vertex subset the graph joining pairs within triples has a vertex with at most two neighbours in that subset. |
| [Ear.lean](Ear.lean) | Under the same hypothesis on every subfamily, there is an edge with two private vertices or a vertex of degree two incident to two edges each with one private vertex. This is the reduction used to count embeddings. |
| [TripleColour.lean](TripleColour.lean) | Give each vertex an arbitrary list of at least three labels. One can choose one label per vertex with no equal labels on the constrained pairs. |
| [NoThreeLocal.lean](NoThreeLocal.lean) | The actual integer determinant, the counting hypothesis, the colouring with three labels and extraction of a subset of size at least two thirds. |

For the two integer statements see `SparseTriples.delete_colour` and `SparseTriples.two_thirds`.

Run in this directory with Lean 4.19.0 and a built matching Mathlib environment, for example by passing the absolute path of [verify.py](verify.py) to the following command from the Mathlib project.

~~~sh
lake env python -B -S /path/to/verify.py
~~~

The driver builds all four modules in a fresh directory, then runs [KernelReview.lean](KernelReview.lean). That executable imports only the library dependencies, replays the project declarations using Lean's kernel and checks the dependencies of seven results against the standard axioms. See [the replay output](replay.txt). This is a second pass using the same kernel.
