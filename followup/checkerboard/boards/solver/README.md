# Exhaustion of the 34-point case on the 22 by 22 checkerboard

*14 December 2026. Computation and proof draft by OpenAI Codex in a user-directed investigation. Open for independent reproduction.*

On one fixed colour, no 34-point configuration survives either of the two complete searches described below. Together with [Grisha Pochuev's 33-point example](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22/config_33.json) this gives **33 on both colours at side 22**, subject to the correctness of the exhaustive computation. Reflection of the first coordinate swaps the two colours on every even board. If a larger set existed, any 34 of its sites would give a witness.

For comparison, the [earlier public project](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/tree/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22) recorded the range 33 through 34. The [October search archive](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/commit/03bbd2e3f070474768342c29110991a97f583bec) describes outstanding cases. Our calculations begin with the complete board. They do not import branch decisions, solver statuses or closed subproblems from that project. The same four-direction prices appear in [its certificate](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22/upper_certificate_34_four_direction.json).

## What can be verified

* [Board22.lean](../../lean/Board22.lean) proves the all-direction range 33 through 34. [FourTables.lean](../../lean/FourTables.lean) proves a maximum of 34 with just the four basic line families. [A direct test](../check.py) finds 41 collinear triples of other slopes in the displayed 34-point example.
* The exclusion of 34 in all directions is **a C++ computation outside Lean**. Two implementations enumerate the populations and run separate recursive searches. Their two lists of orbits are compared by sorting and checking full tuples. Both methods use the same necessary price and moment identities. They can share a mathematical error.
* The text records give a deterministic partition, counts and fingerprints. They allow staged comparison to another machine. The upper bound requires reproducing the searches or otherwise checking the traversal. Verifying the text alone cannot prove that each branch was visited.

## 1. Marginal populations

Coordinates are integers from 0 through $n-1$. A site has colour $e=(x+y)\bmod2$. Denote the target count by $k$. Each level of a primary form has population from $\{0,1,2\}$. For each of the four families the sum of the populations is exactly $k$. Write $w_L$ for the nonnegative integer price of level $L$ and $t$ for the minimum bill of a site. With $A_L$ its population and $c(p)=\sum_{L\ni p}w_L-t$ we have
$$
  \sum_L (2-A_L)w_L+\sum_{p\text{ selected}}c(p)
     =2\sum_L w_L-kt .
$$
Every term on the left is nonnegative. Thus the right side pays for all vacant slots and selected sites together. Prices are verified at every site. No assertion of LP optimality is needed. The separate [rational certificates](../fractional/README.md) also check the optimum.

Use $u=(x+y-e)/2$ with $U=n-e$ levels and $v=(y-x+V-1)/2$ with $V=n-((n-1-e)\bmod2)$ levels. Centre each form by replacing an index $i$ among $m$ levels by $2i+1-m$. Denote the four results by $X,Y,A,B$. Then
$$
 X=A-B,\qquad Y=A+B,\qquad X^2+Y^2=2A^2+2B^2.
$$
After summing over sites all quantities are determined by the four marginal lists. The even populations $x_0,y_0$ are equal if $e=0$ and sum to $k$ if $e=1$. Given two diagonal lists and an $x$ list we look up all $y$ lists by these three necessary statistics (sum, sum of squares and even population). Sorted price lists permit stopping as soon as the budget is exceeded.

Transposing $x,y$ reverses just $B$. Reflecting in the other diagonal reverses just $A$. Both preserve the colour, for any $n$. These symmetries justify choosing one orientation of each diagonal population, with ties treated below. The implied transformations of the axial lists must also be respected.

## 2. Primary search, side 22

[profiles.hpp](profiles.hpp) uses the opposite sign for $B$, indexing the difference by $10+(x-y)/2$. The arrays are $P$ on rows and columns, $Q$ on sums and $R$ on differences. The final padding zero of $R$ is unused. Here $t=187$ and the available budget is $6470-34\cdot187=112$.

The generator tries population 0, 1 and 2 at each successive level, bounding the remaining count by twice the number of levels left. It encodes the list in base four. For the two diagonal lists it keeps the lesser of the code and its reversal. There are 3,604,829 axial lists before pairing, and 3,900 and 332 oriented diagonal lists. In this convention $x=u+v-10$, so $x$ is even just when $u,v$ have the same parity. Thus the number of selected sites with both $u,v$ even must be
$$
 z=(u_0+v_0+x_0-k)/2.
$$
It must be an integer in the range from 0 through $\min(u_0,v_0,x_0)$. The lookup in [allpairs.hpp](allpairs.hpp) enforces these tests. If one or both diagonal codes are palindromic, the stabilizer may swap $x$ and $y$, swap and reverse them, or reverse both. The first axial code is required to be minimal among these images. Ties can cause duplicates, which are harmless.

[choose.hpp](choose.hpp) computes forbidden third sites directly by the integer determinant for every pair not on the primary directions. It keeps a residual population on each of the 87 levels. A level requiring $q>0$ sites and having $m$ available positions fails if $m<q$. Otherwise choose the level minimizing the indicated table score, which affects order only. Branch on the first selected site in its available list. Each branch excludes all skipped positions on that level and retains every still-possible later position. Stop the loop when there are fewer than $q$ positions left. This partitions all completions by their first selected site. On insertion, remove all levels just filled and all positions collinear with the new site and any earlier one. Primary-direction triples are already prevented by the quotas. Quotas are restored on return. There is no additional site-price pruning in this first search.

The runner [full.cpp](full.cpp) processes 3,727,980 tuples coming from 1,066 pairs of diagonal lists. It sets the per-tuple node limit to the largest unsigned 64-bit value and checks that no traversal aborted. The whole run is far below that value. An actual solution terminates with code 3.

## 3. Second search and additional boards

[deficits.hpp](deficits.hpp) uses base-three **vacancies** with the first level in the least significant position. It processes the most expensive lines first, charging the cheapest residual choices as a lower bound on the additional bill. It imposes nonnegative total $A,B$ instead of comparing reversed codes. The [tight search](tight.hpp) at 22 and 28 takes the least full tuple among sign changes which keep these two totals nonnegative. A sign can still change exactly when its total is zero. At 22 there are 3,980 and 340 diagonal lists, 1,143 contributing pairs and 7,810,053 tuples before this final reduction. [cross.cpp](cross.cpp) converts the primary lists, including the change of sign of the difference coordinate. After normalization under all four symmetries the two sets are **exactly equal**, with 3,721,089 tuples. This comparison uses no probabilistic hash.

[independent.hpp](independent.hpp) generates maximal lines in the coloured lattice by primitive directions, doubling the primitive step when its coordinate sum is odd. A line starts exactly when its predecessor lies outside the board. Lines with fewer than three sites impose no extra condition. For each non-primary pair and every distinct third site the resulting conflict mask is compared with direct collinearity by cross multiplication.

Two further population identities aid the search.

* The number of sites with equal $u,v$ parity is the count for which $y+(V-1-e)/2$ is even. Calling it $b$, the four populations in order $(00,01,10,11)$ are $z,u_0-z,v_0-z,b-z$ with $z=(u_0+v_0+b-k)/2$.
* For a fixed $(x,y)\bmod3$, read the populations of its four corresponding residues from the marginal lists. On the plane over $\mathbb F_3$ the four lines through this point have different directions. Every other residue lies on exactly one of them. Consequently the sum of the four populations is $k$ plus three times the desired cell population. Division by two in the diagonal indices is multiplication by two in this field.

A negative or nonintegral count is impossible. The search tracks these thirteen additional quotas, the remaining site-price budget and the primary quotas. Any possible site exceeding the remaining budget can be removed. A new selection fills one or two positions on the chosen level. For a pair, the second point must follow the first, and both updates are applied in order. Every completion selects exactly one of the enumerated singletons or unordered pairs. The regular search minimizes $\binom m q$ and the tight search minimizes $m-q$. Both reject shortages. Delaying a shortage test for a supplementary quota only enlarges the tree. At zero residual size a completion has passed all line tests. [positive.cpp](positive.cpp) demonstrates successful searches on four known configurations, validating every returned set, including the full 33-point traversal with both 22-board implementations.

## 4. Results and scope

| Check | Target | Budget | Tuples searched | Nodes |
|---|---:|---:|---:|---:|
| [Primary 22](records/primary22.txt) | 34 | 112 | 3,727,980 | 337,835,322,441 |
| [Audit 22](records/audit22.txt) | 34 | 112 | 3,721,089 | 211,074,932,241 |
| [23 colour 0](records/even23.txt) | 36 | 32 | 9,444 | 6,235,657,941 |
| [23 colour 1](records/odd23.txt) | 36 | 4 | 50,159 | 21,606,524,400 |
| [28 colour 0](records/even28.txt) | 44 | 34 | 11,128 | 14,435,632,049 |
| [33 colour 1](records/odd33.txt) | 52 | 8 | 34,503 | 631,145,992 |
| [40 colour 0](records/even40.txt) | 63 | 6 | 19,207 | 230,038 |

All seven runs found no witness. At 23 this reproduces [Max Cohen's exclusion](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23). At 28 the present all-direction range is 42 through 43. At 33 the other colour already has four-direction fractional maximum $39436/759<52$, so both colours have at most 51 points. At 40 there is a [shorter formal proof](../forty.md) with fewer hypotheses than the exhaustive search.

All counts fit in the prescribed integers. The largest trit code is below $3^{40}<2^{64}$, base-four codes use at most 44 bits, the largest individual centred coordinate is 39, all prices in [scores.inc](scores.inc) are at most 204 and populations are at most 80. Signed arithmetic for the moment, price and determinant calculations fits in 32 bits. Profile and traversal fingerprints use unsigned wraparound only for comparison. Each search thread owns its recursive state. Output order between blocks can vary.

## 5. Reproduction

In this directory use Python 3.10 or later with its standard library and a C++20 compiler. The verification environment used Zig 0.14.1 as the C++ driver. A portable build uses the following commands with GCC or Clang.

~~~sh
for f in full second audit positive cross
do
  c++ -std=c++20 -O3 -pthread -ftrapv "$f.cpp" -o "$f"
done
python -B -S verify_records.py
python -B -S sanity.py
./cross > comparison.txt
./positive replay > witnesses.txt
diff -w records/cross.txt comparison.txt
diff -w records/controls.txt witnesses.txt
~~~

The controls include Pochuev's 33 points and Cohen's [35](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23/blob/main/construction_p0_35.json) and [34](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23) examples, plus the new odd-colour 35. The supplementary Python checks recompute the covers, verify every control determinant and detect omitted and duplicated groups, a changed fingerprint, a wrong target and overlapping file lists.

For a short test, use a small count of groups. Here the last three arguments mean first group, stride and count. Capture standard output separately from timing information on standard error.

~~~sh
./full 4 73 137 8 > sample1.txt
./audit 22 0 4 8192 53 130 10 > sample2.txt
python -B -S verify_records.py primary22 sample1.txt --partial
python -B -S verify_records.py audit22 sample2.txt --partial
~~~

The complete commands use eight threads, which can be changed. The group counts in these commands fix the deterministic partition. The side 22 searches are long. Allow several CPU hours.

~~~sh
./full 8 > a22.txt
./audit 22 0 8 8192 > b22.txt
./second 23 0 8 256 > a23.txt
./second 23 1 8 1024 > b23.txt
./audit 28 0 8 512 > a28.txt
./second 33 1 8 256 > b33.txt
./second 40 0 8 64 > a40.txt
python -B -S verify_records.py primary22 a22.txt
python -B -S verify_records.py audit22 b22.txt
python -B -S verify_records.py even23 a23.txt
python -B -S verify_records.py odd23 b23.txt
python -B -S verify_records.py even28 a28.txt
python -B -S verify_records.py odd33 b33.txt
python -B -S verify_records.py even40 a40.txt
~~~

For separate machines, pass starts $0,\ldots,s-1$ and stride $s$ after the thread count for the primary program or after the group count for the other programs. Omit the count to exhaust each shard. Provide all outputs of one case to the verifier together. Tuple index $j$ belongs to group $j\bmod G$ where $G$ is the number of groups. Each group must occur exactly once. The primary calculation used five such shards. The reference records are sorted into group order.

The checks above were run locally on the full records. A fresh build without native tuning repeated the positive controls, full tuple comparison, all groups at side 40 and selected groups of each larger traversal. See the [verification output](../../verification/searches.txt).
