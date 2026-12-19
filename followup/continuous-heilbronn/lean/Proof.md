# Guide to the two-label statements

All declarations below are in Heal.Split. Rows, the alternating determinant and the Vandermonde polynomial are defined in Heal.

## The algebra

The function A gives the first entry at each of four positions. B and C give the second and third entries. At position 1 (the manuscript's B) the second entry is −15z and the weight is 1. In the intermediate wedge expansion the term is −e a₃ b₃. The sign follows from `sign`, which computes e a₃ b₃ = 15[234]. The identities `five`, `first_expansion`, `second_expansion` and `normalized` give the five terms, both regroupings, and the identity after division of each column by z³. The row changes do not introduce a constant factor. The test `score_zero` uses a noncube and the nonzero coordinates. The two pair coincidences are classified in `score_iff`.

The alphabet uses successive selections with fibre bounds 3, 5, 6 for the first ratio, fifth powers and sixth powers. The two other nonlinear ratios reduce to fifth powers or their inverses. The theorem `ratio_sep` uses a cross product, so no nonzero denominator is implicit. We take both coordinate alphabets equal to the same S. A coordinate and its other copy are still sampled independently.

## Parameters

The ordinary sites in order 0 through 6 are Ax, Bx, Cx, Ay, By, Cy, Dy. Dx is evaluated at r with reversed weight. A digit block is an element of Fin(slots) × Fin(m) × Fin(m) with slots 1 at the four flat sites and m elsewhere. This gives 17 free entries.

`Params` allows arbitrary positive digit sides, with distinct primes greater than r and 180(rm)ᵈ at sites of dimension d. The additional hypothesis `Bounded` is Pⱼ ≤ 23040(rm)ᵈ. Theorem `choose_params` uses Bertrand's theorem seven times per site and finite selection to obtain such primes. It gives no assertion about their distribution. The bounds on the means hold for every choice in the specified ranges. The elementary lemma `large_prime` proves that arbitrarily large r occur in the required class.

`Uniform` requires the same m at each site with r¹⁶ ≤ m¹⁷ and m ≤ r. `width_bounds` verifies these conditions for the logarithmic choice in the draft. `Uniform.modulus` bounds h between 180⁷ r(rm)¹⁷ and 23040⁷ r(rm)¹⁷. The general proofs also contain an earlier schedule using two widths. Only `Uniform` is used in the main theorem.

The transformations in `Code` preserve the determinant on every triple and fix the top entry at flat sites. The definition `mixed` instantiates these rules with special affine actions and determinant-one 3 × 3 matrices. Existence of a noncube and the identity transformations are proved. The weight divided by the cofactor multiplies the last coordinate before these transformations.

## Lemma 3

The local integer lift before multiplying the last entry by the cofactor is `Params.raw`. The function `parallel` asserts that all three second minors of two columns vanish. The property `Prim` is an integer Bézout identity for the three entries. Proportional nonnegative primitive vectors agree. The size bound on the minors lifts local proportionality to the integers. For unrestricted sources, equality already suffices to recover the digits and labels. See `Params.recover`, `Params.admissible_pair`, `Params.injective` and `Params.card_sources`. Ordinary columns are nonzero by `Params.ordinary_ne`. The reserved column has nonzero top entry by `A_ne`, and `special_iff` gives separation there.

For the density proof at a three-dimensional site, insist on a positive first digit, so the first entry n is positive and less than rm. The prime r cannot divide all entries. At a prime p other than r, divisibility cuts a digit interval down to at most ⌊m/p⌋+1 choices. For primes up to m, summing the squares of these bounds over all integers from 2 to m costs at most 18m²/20 once m ≥ 400. See `rounded`, `decay` and `tail` for the telescoping proof. A prime divisor p > m of n has quotient n/p below r and fixes at most one pair of other digits. The remaining loss is at most r, which is at most m²/20 here. Theorems `fraction` and `Params.fraction_local` retain at least 1/40 of the triples. All flat sites have first entry one. Multiplying the seven bounds gives `Uniform.density`. The set `Params.safe` also requires a positive first entry at each site. Every such choice is admissible by `Params.safe_admissible`. The estimates below use the full admissibility event from the draft.

## Lemma 4 and the orbit restriction

`Params.combine` supplies simultaneous integer CRT representatives. `Params.J` gives the determinant at one ordinary site with the final cofactor removed. The sum `Params.signed` uses the seven cofactors. Its absolute value is less than L/4. The window requires an integer v with 2|v| ≤ L and h dividing det X − v, including v = 0. Theorems `Params.unique_signed` and `Params.window_score` prove uniqueness in the window and both implications by comparison at r.

`Params.Orbit` uses a representative integer matrix whose determinant is one modulo h. `Params.actual` recovers t_S for any small determinant in this orbit. When x is constant the three columns agree modulo r. Subtracting two columns gives the extra square divisibility in `equal_square`. Theorem `Params.necessary` gives precisely the condition `Params.refined`. The window alone is only identified with the unrefined repetition event.

OneRank compares columns 1 and 2 with column 0. At the sources this tests rank one because column 0 is nonzero in each field. Theorems `Params.Realizes.rank_r` and `Params.Realizes.rank_p` identify the factors of D₂. The function `Params.charge` sets the product to zero for inadmissible triples. At a constant coordinate the mean factor at site j is at most 1+Pⱼ/Fⱼ². At a changed coordinate the rank-one factor is absent.

If x is constant and y varies, `Params.direction` chooses one of four digits at Ay by a nonvanishing minor of the other two columns modulo r. This choice depends only on the labels and shared data. The change in t_S is linear in the edited digit, with coefficient r times a unit modulo r. The extra congruence fixes that digit uniquely by `Params.force_digit`. The bound `Params.gain` is a weighted injection on the full digit space and saves a factor m. No distribution theorem for the randomly shared transformations is needed.

Theorem `uniform_rank` is the first part of (10). The stronger bound `constant_rank` gains r¹⁶/F on the event of at least one constant coordinate, giving the second part by `log_rank`. The sums use three independent draws from each coordinate alphabet and three independent digit blocks at each site. Thus the common denominator is (|S|²F)³ including all repeated triples. The constants are deliberately loose.

## Lemma 6

The namespace Shell uses exactly 20 real coordinates. The digit index is the dependent sum of the local coordinate indices, omitting the fixed top entries. The function `digits` lists the two lower digits and then the first digit when it is present. This common order is used in the test and the affine equations. The energy is the squared Euclidean norm plus the linear term. `passes` requires a floor color with interval width 1/(4m²) and rejects all the offsets of (13), using their squared lengths.

Distinct digit vectors give squared separation at least 1/m². For identical digit vectors and a common key, the source columns are equal. The common determinant-one action gives equality modulo h for the integer columns. Equality of their other residues gives a difference divisible by hq by coprimality. The proof only uses that h and q are coprime. If two such columns were too close, their difference would give a forbidden offset. Hence in each ordered pair the energy difference is strictly below the squared distance.

For a fixed column j the squared distance from j minus the energy difference from j is an affine function of the other point. The corresponding three by three matrix has zero diagonal and strictly positive off-diagonal entries. Its determinant is the sum of two positive products. Theorems `Shell.system` and `Shell.no_relation` implement this argument. The special case `Shell.lemma6` takes distinct integer columns, a common label, common q-residue, a compatible common transformation, any one color and all three equations (15). It concludes that the coefficient vector is zero. There is no assertion about the probability of passing.

## Equation (17)

In Action, a frame is a triple of columns. SL consists of frames of determinant one, allowing any finite commutative ring. The proof uses the adjugate to show injectivity of left multiplication. Finiteness turns this into a permutation of SL. All fibres above the orbit have the same size by `same_count`. The function `scoreAt` assigns the supplied final-test weight to the unique compatible admissible source triple and zero if none exists. `unique_score` proves the sum representation from injectivity, and `equation17` averages it.

The specialization `source_law` uses the CRT source and the full sampling space. Its argument C stands for the conditional probability of the cap event, f for the conditional last-test probability for each fixed assignment, and M for the color count K of the manuscript. In the expression `Law`, W is q³C and U_* is M³f. The averaging identity is algebraic and permits arbitrary real weights with nonzero q and M. The size of the sampling space agrees with the count of distinct sources by injectivity.

## Equation (18)

The determinant-one matrices on the residue ring and the representatives in `Params.Orbit` give the same membership condition by `orbit_iff`. At a prime p the orbit has size at least p³/2 if the first column is nonzero, p⁶/4 if some other column is independent of it, and p⁸/4 if the determinant is nonzero. These bounds use explicit target columns and completion of independent pairs to determinant-one frames. CRT gluing realizes every tuple of the eight local orbit elements. The bound for the full orbit follows by multiplying the local bounds with a uniform loss of at most 4 per prime.

`spanRows` is the additive subgroup of linear combinations of the rows. `lattice` is its preimage under reduction of integer triples. `repr_full`, `repr_pair` and `repr_single` supply complete sets of representatives locally with one, p and p² elements. The local membership criterion `in_lattice` and the lift `glue_row` give an equivalence between the product of these representative sets and the actual quotient of ℤ³ by the lattice. Consequently its additive subgroup index is D₂D₃. All three claims are combined in `Action.equation18`.

## Projection and scale

The namespace Project uses the primitive integer box with first two coordinates in [0,N) and third in [N,2N). The projection is injective on the box by integer primitivity. The triangle area is defined by the unsigned planar determinant divided by two. If the absolute integer determinant is at least τ = ⌊L/2⌋, the area is at least τ/(16N³). For the exact floor in (2), this is at least r/(16P²). The population identity P¹⁷ = r¹¹⁹⁰ F¹⁹ and the ceiling bounds for F give

    r^1494 (log r)^19 ≤ P^17 ≤ 2^323 r^1494 (log r)^19.

These are implications for individual triangles and arithmetic bounds for the prescribed scales. The argument that sufficiently many simultaneously eligible columns exist is outside this verification.

## Proposition 7

All new results here and below are in the namespace Count. The max norm of an integer triple is `ht`. Primitivity is an integer Bézout identity. Thus every integral vector parallel to a primitive x is an integral multiple of x, and only x and −x are primitive multiples. The signed vector `unitVec` and the positive factor `content` realize the gcd decomposition of a nonzero vector.

The one-dimensional packing bound `line` projects onto a coordinate of maximal absolute value in the common direction. It gives |S|d ≤ 2R+d for height at most R and separation d. The abstract plane estimate `plane` uses a collection of allowed differences in a fixed plane, two independent witnesses of height at most R, and a lower bound D for the height of the cross product of any independent pair of allowed directions. Pick a shortest nonzero direction a. The images a × x among x in S are collinear with image height at most 2‖a‖R and separation D. At least one witness is independent of a, giving D ≤ 2‖a‖R. Each fibre has separation ‖a‖. Two applications of the line estimate give |S|D ≤ 18R². This proves `affine` with D equal to the height of the primitive normal and no covolume formula.

For any finite set of primitive vectors w perpendicular to a fixed primitive v and of height at most R, `normals` proves

    ∑ 1/‖w‖ ≤ 2 + 72 R/‖v‖.

If all are parallel the pair bound applies. Otherwise there are two witnesses and the outer half of the ball contributes at most 36 R/‖v‖. Strong induction at ⌊R/2⌋ proves the claim. In the ambient three-dimensional box `ambient` similarly gives 72 R² using the cardinal bound 27 R³ for positive R.

Write the third column as g v and the cross product of the second with v as c w with positive g,c. At fixed v,g,c,w the second column is on a line of step v and the first lies in the plane with normal w. The second column and v witness the plane estimate. For max-norm radii A ≥ B ≥ C, `fixed` proves

    |T| ‖v‖ ‖w‖ ≤ 54 A² B.

The height bound c ‖w‖ ≤ 2 B ‖v‖ and c ≤ |t| ≤ B give the factor 146 B/c from `normal_cost`. Summation over c uses only c dividing |t|. Summation over v uses the ambient estimate at ⌊C/g⌋. Finally `inv_squares` telescopes the g-sum at cost at most two. Thus `det_count` has constant 54 · 146 · 72 · 2 = 1135296. Taking floors and using `ht_len` gives the stated real Euclidean bound. The determinant t is signed throughout.

## Lattice reduction

The group L is an additive subgroup of ℤ³, encoded by triples indexed by Fin 3. For a finite positive index I the condition `Regular L h` requires positive h, containment of hℤ³ and divisibility by I of the determinant of every three rows in L. For the CRT lattice, `local_rows` expresses a reduced matrix as a left multiple of the reduced source. At a rank-one prime its last two columns are multiples of the first source column after the same left action. Subtracting the corresponding multiples of the first output column gives divisibility by p². At rank two one factor p follows from the determinant. The product over distinct primes gives the required I by (18). No global basis theorem is assumed.

Take shortest successive independent vectors x,y,z with max norms a,b,c. The theorem `minima` constructs them and gives c ≤ h. To bound the product, consider the c³ points of [0,c)³ by cosets of L. Within each coset every difference has height strictly below c and lies in the plane spanned by x,y. For a lattice vector u independent of x, reduce it by an integer multiple of x chosen by rounding at a coordinate of maximal absolute value of x. The reduced height is at least b. The coordinate inequalities in `reduced` imply 2‖x × u‖ ≥ ab. The images 2x × u within a coset lie on a line with height at most 4ac. They have separation ab. Their fibres have separation a, hence each coset has at most 27 c²/(ab) points. Summing gives abc ≤ 27I.

Let W have columns y × z, z × x, x × y. The change `convertMat` sends Y to YW/I. All entries divide exactly by the determinant divisibility just proved. The map is injective because det W = det[x,y,z]² is nonzero. For j = |det[x,y,z]|/I we have 1 ≤ j ≤ 162 and the new absolute determinant is j² |t|/I. The new column heights are at most 162R/a, 162R/b, 162R/c. We enlarge 162 to 26244 = 162² in the integer radii to make |t|h ≤ R sufficient for the transformed determinant cap. The lower bound I ≤ 6abc controls their product. The elementary bound `sigma_mul` maps each divisor of the transformed determinant to a pair consisting of a divisor of |t| and an integer in [1,j²]. This yields a factor of at most 26244. The proof of `lattice_count` combines the estimates.

For the integer box the row bound is 2N. The hypothesis Lh ≤ 4N with the manuscript's L and 2|det Y| ≤ L gives |det Y|h ≤ 2N. The exact finite nonzero result is `nonzero_branch`. Writing O for the cardinality of the source orbit and C₀ for `latticeConstant`, the combined estimate `nonzero_normalized` reads

    |T| h⁸ ≤ 4⁸ D₂ C₀ (2N)⁶ σ₋₁(|t_S|) O.

The refined event and nonvanishing of t_S follow whenever T is nonempty. The averaging over sources and test weights required for (20) is separate.

## Singular branch

Theorems `rank_two`, `kernel_vector` and `support` use distinctness, positivity and primitivity. For determinant zero a cross product of two independent rows gives a primitive kernel direction after gcd division. Independence and the integer Bézout identity give uniqueness up to sign. Any zero coordinate would force dependence between two columns. The determinant-one action gives Sn = 0 modulo h and D₃ = h in `equation21`.

For a fixed primitive n and rows in its plane, write a × b = k n. When the lattice index equals D₂ h, evaluating the triple product at h times an integer Bézout witness for n shows D₂ divides k. A further condition w · a = 0 modulo a prime q coprime to h imposes an additional factor q on k if w and n are independent modulo q. Indeed if k is nonzero modulo q, their reductions are parallel since both are normal to the reduced row pair. See `area_separation`. The choice q = 1 encodes the absence of this condition.

The row set has two independent witnesses whenever the matrix family is nonempty. Applying the plane estimate to its union of rows, then cubing, gives

    |T| (q D₂ ‖n‖)³ ≤ (72 N²)³.

Using (18) with D₃ = h gives the count in `equation22_count`

    |T| h⁶ (q ‖n‖)³ ≤ 4⁸ (72 N²)³ O.

This is the geometric factor in (22) before applying W and U_* and the external density factor. For w = eᵢ − eⱼ, `cut_columns` identifies the congruence exactly with equality of the two reduced columns. If all three agree, at least one of the pairs (0,1), (0,2) is transverse by primitivity. Otherwise the exceptional parallel case forces the coordinate sum and the outside coordinate to be divisible by q. In particular ‖n‖ ≥ q since that outside coordinate is nonzero. All these norms are max norms.

## The actual box size

The two results in the Threshold section of SplitProof.lean are in Count. Uniformity gives L ≤ 23040⁷(rm)¹⁷ and h = rL. Since m ≤ r and F = m¹⁷, we obtain

    Lh ≤ 23040¹⁴ r³⁵ m³⁴ ≤ r⁵² F m

as soon as r ≥ 23040¹⁴. The right side is an integer and m ≤ m^(4/3), so it is at most N. The stated bound Lh ≤ 4N is enough for the nonzero branch.

## Finite coloring and exact deletion

The next two sections concern Select. Let B be any finite set of ordered triples of distinct members of a finite type α, and d a positive integer. Use all colorings f into d colors. For a given color i and triple Y, the number of colorings assigning all of Y color i, multiplied by d³, is at most the number of colorings. Indeed the map that overwrites those three entries with three freely chosen colors is injective on this domain. See `paint_count`.

From any color class remove the first vertex of every monochromatic triple of that color. Repeated deletions only reduce the loss. Summation over colors and colorings proves that if

    n d³ + |B| ≤ |α| d²,

then at least n vertices survive for some coloring and one of its classes. This is `prune`. It also guarantees that no forbidden ordered triple remains. For a set S of integer columns, `bad S τ` uses the type of members of S and the actual signed determinant. Theorem `extract` takes a subset of exactly n survivors, projects it injectively and checks the area condition on every injective ordered triple of real points. The target predicate `Config` includes cardinality and the half-open unit square.

## From (16) to the prescribed exponent

Theorem `outcome` extracts a deterministic passing set from the expectation of the displayed inequality. More explicitly, if E|S| ≥ cP and E|B| ≤ CP, then it suffices that 2C ≤ cd² and 2nd ≤ cP. Theorem `moments` combines this with `Project.projected_scale` to obtain area at least r/(16P²). The probability mass is allowed to vanish at some outcomes. Its nonnegativity and unit sum are used explicitly.

For the choice of r let

    x = n^(17/1494)/(log n)^(19/1494).

The identity x^1494 (log n)^19 = n^17 is proved by `scale_pow`. Once n ≥ 4 we have x² ≤ n. The elementary inequality log n ≤ 10 n^(1/10) also gives n^15 ≤ (10x)^1494. Consequently r ≥ 10x implies n ≤ r^100 and log n ≤ 100 log r.

The theorem `constants` chooses d ≥ 1 with 2C ≤ cd² and a fixed B ≥ 1 with 2d ≤ cB. For sufficiently large n the interval [100Bx,200Bx] has upper endpoint ≤ n and its lower endpoint exceeds both fixed thresholds. For any suitable r in this interval the bounds on P^17 in `Project.log_powers` give

    Bn ≤ P ≤ M n,     M = 2^323 (200B)^1494.

This is `interval_pop`. The upper estimate uses log r ≤ log n, and the lower one uses log n ≤ 100 log r. Thus the selection conditions hold. For n ≤ P and r ≤ n we have x ≤ 2r by `scale_upper`. It follows that r/(16P²) ≥ x/(32M²n²). Theorem `target_eq` expresses x/n² with the exponent −2 + 17/1494. The result `from_moments` quantifies a single positive constant and a threshold for all n, with `PrimeSupply` and `MomentSupply` as explicit propositions in its type.

## A sufficient prime interval proved by finite sums

The extension in Progression replaces the interval hypothesis. Let χ be the real character modulo three, equal to 1 on the class 1 and −1 on the class 2. Its partial sum A(n) is exactly the indicator of n ≡ 1. Put H(n) = ∑_{1≤i≤n} χ(i)/i. The two quantities H(n) + (v−A(n))/(n+1) for v = 0 and 1 are monotone increasing and decreasing, respectively. They enclose H(n). This gives 1/2 ≤ H(n) ≤ 1 for n ≥ 1 and |H(k)−H(n)| ≤ 1/(k+1) for 0 ≤ k ≤ n.

Write f(i) = log(i)/i. Summation of the differences of f with multiplier A gives |∑ χ(i)f(i)| ≤ 2. The elementary inequality log(n+1)−log n ≤ 1/n also gives

    n(log n−1) ≤ ∑_{1≤i≤n} log i ≤ n log n,
    ∑_{p≤n} log p / (p(p−1)) ≤ 2.

In the latter sum p runs over primes. The proof uses the larger sum over all integers ≥ 2 and telescopes with f(i)−f(i+1)+2/(i(i+1)). We also have ∑_{p≤n} log p ≤ 3n by the elementary primorial bound from the Bertrand import.

The identity `decompose` expands log i as a sum of log p over prime powers dividing i. For either weight w(i) = 1/n or w(i) = χ(i)/i the sum over multiples of d up to n has absolute value at most 1/d. Its distance from 1/d in the first case and χ(d)H(n)/d in the second case is at most 1/n. For each prime retain only the first power and use the stated approximations there. The total error is at most 3 + 2 by the preceding two prime estimates. Consequently

    log n−6 ≤ ∑_{p≤n} f(p) ≤ log n+5,
    |∑_{p≤n} χ(p)f(p)| ≤ 14.

Adding gives `pair_estimate`. Beyond 3 the combined sum changes only at primes congruent to 1. Thus a gap in which log n increases by more than 39 must contain such a prime. For real X ≥ 3 take k = floor(X) and n = ceil(exp(40) k). This proves `interval` with ratio ρ = exp(40)+1. In `across` the parameter B in the earlier dyadic calculation is replaced by r/(100x) ∈ [B,ρB], where x is the scale of n. The factor M is bounded using ρB. Consequently the exponent transfer now follows from the moment hypothesis alone.

## Explicit finite sampling

The rest of the extension is in Sample. The basic average is the sum divided by the finite cardinality. For a uniform random function, overwriting one entry and returning the old value is an involution on the product with one additional value. This proves all independence identities used for shared keys and slope coordinates.

The test uses K = 800m², ω = 1/(4m²) and slopes j/K with 0 ≤ j < K. Each key receives 20 independent slopes and a separate independent uniform color. If two input vectors differ by at least D > 0 in some coordinate, varying that slope alone gives the probability bound 2ω/D + 1/K for an energy difference of at most ω. The reciprocal height estimate for integer offsets gives the rejection probability at most 54T³/m⁴ with T=N/(hq). The actual side and q ≥ r³⁴ imply 108T³ ≤ m⁴. All input coordinates lie in [0,2] so the matching color exists and is unique. This proves the individual lower bound 1/(2K).

Let U be K³ times the joint last-test probability. Independence at distinct keys gives the bounds 1, K, K² in order of decreasing number of keys. For a shared pair with a coordinate gap D, the bounds for two keys and one key become K(2ω/D+1/K) and K²(2ω/D+1/K). For different words the gap can be taken to be 1/m and these bounds are at most 401m and 401mK. The test includes every prescribed short offset, so the earlier deterministic common-key exclusion applies.

For the auxiliary graph choose ν a nonsquare in the odd field of size q. Such an element exists because squaring is not injective. A putative third point at parameter b on a secant of the graph of x²−νy² gives b(b−1) times the norm of the horizontal difference equal to zero. This proves `graph_free`. Test the image under a uniform determinant-one matrix and independent uniform translation for membership in that graph. The one-point probability is exactly 1/q. Matching a prescribed triple of targets forces a unique translation at fixed matrix and an orbit constraint on its two difference vectors. If the source residues are distinct, a successful triple must be affinely independent. Its orbit of differences has size at least q⁶/4. Summing over q⁶ possible graph triples gives probability at most 4/q³. For just two different residues, one nonzero difference has orbit size at least q³/2, and there are q⁴ possible target pairs. Thus W, defined as q³ times the auxiliary probability, satisfies the three indicated bounds.

The primitive column set has size at least N³/16, proved by a coprime-pair count. For a fixed admissible source key and a fixed primitive column, transitivity at each CRT place gives a match with probability at least 1/h³. The assignments for different source keys are disjoint. Summing and using the admissibility count and both independent later tests gives `first_moment` with

    debit = 180² · (23040⁷)³ · 2 · 800 · 8 · 16 · 40⁷ · 2.

The floor estimate is 8N³ ≥ r¹⁵⁶ F³ m⁴. For the auxiliary prime use Bertrand above r³⁴. For r beyond the explicit threshold `start`, `L_small` gives L < r³⁴ and hence q is coprime to h. `ready` constructs the complete data. In `Scheme.moments16` even the tests used in defining the lower bound are the same ones used for the exact triple identity.

## Bad triples and the two required estimates

The theorem `triple_total` first sums over ordered matrices Y on distinct eligible columns with |det Y| ≤ floor(L/2). For each such matrix its success probability is exactly a sum over ordered source triples x. At fixed determinant-one action there is at most one compatible x. The chart and key table are independent of that action. Uniform orbit averaging then gives `Scheme.normalized`,

    q³ K³ E Z = ∑ₓ ∑ᵧ 1_{admissible, compatible} W(Y) U(x,Y) / |orbit(x)|.

The support and mass in `to_moments` push this explicit probability law forward to finite sets of primitive columns. No independence of overlapping triples is used.

For each x, split the inner sum into firstPart and secondPart for nonzero and zero determinant. The former has W ≤ 4 and U ≤ 1, because the nonzero determinant has absolute value less than q. The orbital count `Count.at_scale` together with the refined determinant condition then gives `Scheme.nonzero_cost`,

    h⁸ firstPart(x) ≤ 4⁹ · 2⁶ · C₀ N⁶ fee(x),
    C₀ = 1135296 · 6² · 26244⁷.

The definitions of fee and secondPart are printed in the audit. With A = (|S|² F)³, `Scheme.scale_upper` proves N⁶ A ≤ P q³ K³ h⁸ r². Thus the two estimates DivisorCost and SingularCost would give E Z ≤ (4⁹ · 2⁶ · C₀ B + C) P. This implication is `Scheme.transfer`. The intermediate theorem `Sample.from_estimates` combines it with the proved first moment, selection and the proved progression interval. Its argument `Sample.Remaining` is a conjunction of the two estimates for one common scheme. The divisor estimate is discharged next, and Closing.estimates supplies both bounds together.

## Two digits and the divisor average

All results in this section are in DivMean. Fix the labels, all source data and all digits except two at the flat position numbered 3, the manuscript's A_y. Change the second row in column 2 by choosing digit i, and the third row in column 1 by choosing digit j. Columns are numbered 0, 1, 2. Let T(i,j) denote the signed integer determinant representative after these changes. The first entry in each column of this block is 1. The earlier change-of-digit formulas give

    T(i,j) − T(i,k) = B(i)(j−k),
    B(i) − B(l) = −r² co(3)(i−l).

Theorem `diff` verifies the mixed coefficient exactly. Its absolute value is coprime to every positive d < m. The reason is m ≤ r, and all prime factors of co(3) exceed r. The two coordinate replacements preserve the uniform product law, by `two_edits`.

For d < m split the outer digits according to g = gcd(d,|B(i)|). All i in one class are congruent modulo g, so there are at most 2m/g of them. For such an i all solutions j are congruent modulo d/g, giving at most 2mg/d choices. Multiplication and summation over g dividing d give

    d · #{(i,j) : d divides T(i,j)} ≤ 4m² τ(d),

where τ counts positive divisors. The lemmas `mixed_count` and `tau_square` then bound the contribution of all d < m to the mean of σ₋₁ by 16. The latter lemma reindexes the sum of τ(d)/d² by pairs of factors, using the earlier bound 2 for the partial sum of inverse squares.

For the tail, `tau_bound` proves for any integer k ≥ 1 that

    τ(n)^k ≤ (k^(2^k))^k n.

Indeed for each prime power p^a we have (a+1)^k ≤ p^a if p ≥ 2^k. For smaller primes use a+1 ≤ k·2^floor(a/k), losing at most k^k per prime. The number of small primes is at most 2^k. The bound |T| ≤ m^68 follows from L < r³⁴ and r ≤ m². Consequently divisors d ≥ m contribute at most 68^(2^68). The use of a large constant simplifies the formal argument. At T = 0 the formal divisor sum vanishes. The estimate in `site_mean` holds for every fixed triple of labels.

When both coordinates change the rank factor is at most 1 on admissible sources. On this branch use the site mean and the two label repetition counts. If some coordinate is constant, use σ₋₁(|T|) ≤ 35 log r and the earlier `log_rank` bound. Theorem `divisor_estimate` reindexes all source keys by two label rows and independent site digits, and proves the required weighted average. Thus the first term in `Sample.Scheme.split_bound` is bounded unconditionally.

## Singular rank average

The same mixed coefficient is a nonzero integer. At most one i can give B(i)=0, and for every other i there is at most one j with T(i,j)=0. Hence the probability of T=0 is at most 2/m for every fixed label triple and fixed shared code. Since log r ≤ 2m, the two-changing-coordinate case absorbs the logarithm. For a constant coordinate the earlier `log_rank` estimate again suffices. Theorem `singular_rank` gives

    r² log r ∑ₓ rankCost(x) ≤ (4·8554² + 23041⁷·8554²) (|S|² F)³,

with rankCost equal to D₂ on admissible, refined triples with T=0 and zero otherwise. This is the condition needed for compatible singular integer lifts. It does not bound the full number of primitive kernel vectors.

## The seven ordinary primes

Return to Progression. In the estimate of the unweighted prime sum, use that the terms from proper prime powers are nonnegative and the first-power count is a floor. The resulting one-sided bounds are

    log n−3 ≤ ∑_{p≤n} log(p)/p ≤ log n+log 4.

The upper bound here uses the primorial estimate with its full constant. Since 5 log 2 − 3 ≥ 1/10, the pool n < p ≤ 128n has at least n/(10 log(128n)) members. It has at least seven members by iterated Bertrand. An injection partitions a subset of this pool into seven disjoint bags of equal size, each containing at least 1/14 of the pool.

At position j take n = 180·scale(r,j,m), with scale equal to (rm)² or (rm)³. Use bag j in this pool. Positions of different dimensions have disjoint ranges for r ≥ 23040. Positions of the same dimension use distinct bags. This construction provides Cartesian product choices of distinct primes with the original upper and lower bounds. A nonzero integer with absolute value at most r^k has at most k distinct prime divisors of size at least r. The resulting probability for the uniform draw at a specified position is at most 6k log(r)/scale. The menus replace the draft's dyadic intervals. No prime number theorem is assumed.


## Large normals with ordinary residue patterns

The extension is in Heal.Split.Large. Write X for the source matrix of the ordered triple x. In this section n is an integer normal vector, distinct from the population variable of the final theorem. The weight paid for Y is

    paid(x,Y) = h⁸ W(Y) U(x,Y) / |orbit(X)|

on the compatible admissible triples, and zero otherwise. Equation (21) supplies a primitive n of height |n| ≤ 8N² killing Y. All three entries of n are nonzero, and Xn = 0 modulo h. These last congruences are called `fits`.

At a prime p dividing h, one nonzero column allows an injective projection of the kernel onto two coordinates. If two columns are independent, a single coordinate suffices. Thus there are at most p times the rank weight classes, by `local_size`. The CRT gives at most h D₂(X) classes altogether. Coding each coordinate by its residue and its quotient after shifting by R gives the bound `any_cube` for vectors of height ≤ R. On the outer half of the cube with 4|n| ≥ h, this gives O(R³ D₂(X)/h²). The proof of `wide_sum` iterates the estimate on halved integer radii. The resulting bound for the sum of h²/|n|³ up to 8N² is 8192·144·D₂(X) log r.

There are ten possible indices for `checkMode`. The empty option asks for distinct residues modulo q. Each other index gives a pair of distinct coordinates that agree modulo q, with n outside their difference line. Use index d = 1 in the former case and d = q in the latter. The fixed-normal matrix count after dividing by the orbit size is at most 4⁸(72N²)³/(h⁶ d³|n|³). In either mode WU ≤ 4d³, using K² ≤ q. Taking unions and using the singular rank average proves `covered_total`, an O(N⁶ (|S|² F)³ / r²) bound for the sum of paid over the covered triples. The remaining triples necessarily have 4|n| < h or an exceptional equal pair.

## Short normals and prices

For any normal write σ for the sum of the three entries. If σ = 0 and the cap accepts with positive probability, a regular mode forces all residues equal. Indeed the primitive relation reduces to a nontrivial affine relation modulo q. Distinct residues would contradict the cap property. For a transverse equal pair the outside coefficient is nonzero modulo q, forcing the third residue equal.

At every fixed-coordinate position the nonvanishing last-row multiplier cancels. The residue part common to the three lifts cancels as well since σ = 0. Thus each digit sum α = ∑ nᵢ dᵢ at the position is divisible by the prime there. This is `equation29`. If both labels are constant, applying `Shell.lemma6` to the common key gives a nonzero α. Since |α| ≤ 3m|n|, this gives |n| > 60r²m. Also two digit words differ, giving U ≤ 401mK.

If some label varies, then U ≤ K. At height ≤ 180(rm)² a repeated label cannot have identical digits in both columns. At a changed site their equality would imply divisibility of the outside coefficient by a prime larger than that height. Thus U ≤ 401m in this range. At heights ≤ 60rm, the entire row congruence for the raw lifts is an equality, and reduction modulo r gives r dividing the singleton entry at a changed coordinate. For a changed x coordinate, this divisibility follows from the special position at r for all heights. These implications are proved in `singleton_x`, `singleton_small` and `variable_labels`.

Define ticket(x,n) by 401m or K for varying labels with the cutoff 180(rm)². For constant labels use 401mK for |n| > 60r²m and zero otherwise. For 4|n| < h let feeA be 1 when σ ≠ 0 and ticket/q when σ = 0. Set feeA to zero at larger heights. The proof of `weightA` uses W ≤ q² and the index-q row count in the zero-sum case. The total paid for the regular short modes at a fixed normal is bounded by

    B N⁶ (h²/|n|³) 10 feeA,     B = 4⁹ · 72³.

An exceptional pair forces q to divide σ and some outside entry. Unless all three sources coincide and σ = 0, let feeB = qK on vectors satisfying those two divisibility conditions. In all other cases let feeB = 0. The inequality `weightB` uses W ≤ 2q and U ≤ K. The corresponding bound for these exceptional triples is B N⁶ (h²/|n|³) feeB.

## The remaining identical-source exception

Suppose X is a triple from a single repeated key of the source alphabet, σ = 0 and the pair i,j is exceptional, with k the remaining index. Put a = nᵢ and c = nₖ. Then q divides c ≠ 0. Since n is primitive and σ = 0, Bézout's identity holds for a,c. All columns of Y agree modulo h. The identity `equation33` gives an integral vector z with

    Yᵢ − Yⱼ = hc z,      Yₖ − Yⱼ = −ha z.

This vector is nonzero, with height ≤ 8N/(h|n|). The base point Yⱼ and vector z determine Y. A coordinate with absolute difference h|c|·|z| between i and j gives U ≤ 404N/(h|c|·|z|) by the shared-key estimate. The argument includes the additive mesh term because the difference is at most 4N. We use W ≤ 2q, h⁸/|orbit(X)| ≤ 4⁸h⁵ and the three-dimensional reciprocal-height sum at radius 8N/(h|n|). For each ordering and normal, `vector_total` gives the bound

    216·808·4⁸·72·8² N⁶ h² q / (|n|² |c|).

The summation `reciprocal` uses the injective encoding by |c|/q−1, |a| and two signs. For fixed |c|, use |n| ≥ (|a|+|c|)/2. The one-dimensional bound ∑_{i<L} (i+d)⁻² ≤ 2/d for d ≥ 1 follows by telescoping. Applying it first with d = |c| and then with d = 1 bounds the sum of 1/(|n|²|c|) by 64/q². Allowing all 27 choices of three indices gives the estimate `direct` for one source assignment.

There are at most M = |S|²F identical-source triples. Since r²h² ≤ 23040¹⁴·180⁴ q M², their entire normalized cost is ≤ exactConstant · N⁶ M³ / r², by `aligned_bound`. This includes the smallest admissible heights at q with no logarithmic loss.

## The earlier normal-sum input

The set `candidates D x` consists of primitive integer vectors with no zero entry, height ≤ 8N² and Xn = 0 modulo h. It is empty unless x is admissible and refined with signed determinant zero. The definition `incidence D` sums (h²/|n|³)(10 feeA + feeB) over x and these n. The bounds above combine in `Large.singular`. For a scheme with r² incidence ≤ A M³ they give

    r² h⁸ ∑ₓ secondPart(x) ≤ (fullConstant + B A + exactConstant) N⁶ M³.

Thus `Large.from_normals` asks for a uniform A > 0 and one such scheme at each sufficiently large admissible r. In particular it no longer asks for the direct matrix sum in the last subsection. Proving `Large.NormalSupply` would require additional estimates of the short and exceptional kernel vectors over the source distribution. In this file `NormalSupply` is a definition of a proposition and is passed explicitly as an argument. The new extension below bounds its feeB term.


## The exceptional residue calculation

All new statements are under Heal.Split.Ex. We work directly with the enlarged conditions of feeB. At a fixed outside index k these require q | σ and q | nₖ. Choose i and j to complete the three indices. The coefficient nₖ is nonzero. Every local source column is nonzero.

At a prime p dividing h, let the index be forced when Xᵢ and Xⱼ are parallel but Xᵢ and Xₖ are independent. A linear functional vanishing on the first pair shows that p | nₖ. Write d for the product of forced primes and e for the product over all places where the first pair is parallel. At a parallel but unforced place all three columns are parallel, so e ≤ d D₂.

The local equation and nₖ prescribe both other entries modulo p if Xᵢ and Xⱼ are independent. In the parallel case, additionally knowing nⱼ modulo p suffices. Thus nₖ and the single residue nⱼ modulo e determine both nᵢ and σ modulo h. Since q | σ, the sum is determined modulo qh. The nonzero coefficient nₖ is divisible by qd. Counting its two possible signs, the residue modulo e and the two quotient intervals proves `ex_count`,

    q · #T ≤ 2R D₂ (⌊2R/h⌋+1)(⌊6R/(qh)⌋+1),

for any such vectors in a cube of radius R. This argument allows proportional but unequal columns.

For the outer half of that cube, take a weight d′ between 1 and q and a real G ≥ 1 such that d′h ≤ G|n|. Then `equation32` gives

    q d′ ∑_{n∈T} h²/|n|³ ≤ 336 D₂ G².

When σ ≠ 0 the first flat site gives P₀ | σ. Since q and P₀ are coprime, |n| ≥ qP₀/3 ≥ Kh. This stronger lower bound allows d′ = K, G = 1. After summing over bands, the previously proved singular rank estimate pays for the entire nonzero-sum contribution. For σ = 0 take d′ = 1 and G = cut log r, where cut = 23040⁷·2¹⁷. The remaining rank sum is multiplied by K G² log r.

## Zero-sum source count

In this case feeB excludes three identical sources. Reduce the primitive relation modulo each ordinary prime, removing the last-row scaling. Its coefficient sum is zero and at least one coefficient is nonzero. The differences of the columns are therefore parallel modulo the prime. In the last two rows, each lift is in [0,rm) and the integer minor of their differences has absolute value less than the prime. Consequently the projected lifts are collinear over the integers at every ordinary site. This is `digits_on_line`.

For a fixed label triple and site, write the two projected coordinates as aᵢ,bᵢ. Each has m possible values and depends injectively on one digit. Count solutions of

    (a₁−a₀)(b₂−b₀) = (a₂−a₀)(b₁−b₀).

When the product vanishes there are at most 4m⁴ choices, by separately specifying one vanishing factor on each side. Otherwise fix a₀,b₀,a₁,b₂. The absolute value of a₂−a₀ divides the absolute value of the product, at most r⁴. Its divisor index and sign determine the two remaining digits. Thus at most Bm⁴ choices occur, with B = 4+2 max_{n≤r⁴} τ(n). The proof of `factor_count` implements this injection. At a site with local alphabet size Fⱼ, leaving the unused digits free now gives

    m² · #{straight triples} ≤ B Fⱼ³.

No distribution hypothesis on the common transformation occurs here.

If some label varies, mark two flat sites for one changing coordinate. At both sites the local rank weight is 1. The projection bound saves a factor m²/B per site in the product of local prices. If both labels are constant, mark one site where the digit vectors vary. The local rank weight is again 1, and the stronger comparison to the constant-coordinate price saves r²/B. Such a site exists because identical sources were excluded. Summing over possible marked sets and using r²m ≤ m⁴ gives the estimate for `lowRank`,

    r⁴ ∑ₓ lowRank(x) ≤ 2⁷ B² 23041⁷ 8554² (|S|² F)³.

The earlier elementary divisor estimate gives B¹³⁶ ≤ (6 multiplier(136))¹³⁶ r⁴. Together with m¹⁷ ≤ 2¹⁷ r¹⁶ log r, this implies m² B² log³ r ≤ C r². The proof raises the inequality to the power 68 and uses (log r)²¹² ≤ 212²¹² r. This absorbs the K G² log r factor in the zero-sum case.

## Remaining normal sum

The theorem `Ex.exceptional_bound` proves r² exPart ≤ exConstant (|S|² F)³ for each scheme, with exPart the entire feeB contribution. Together with `Large.aligned_bound` this disposes of the exceptional cases. The remaining input `Ex.ShortSupply` asks for an absolute A > 0 and one scheme at each sufficiently large prime r ≡ 1 modulo 3 with

    r² ∑ₓ ∑_{n∈candidates(x)} 10 (h²/|n|³) feeA(x,n) ≤ A (|S|² F)³.

The summand vanishes at 4|n| ≥ h. The subsequent sections prove the two upper bounds according to whether σ is zero. The conclusion `Ex.from_short` takes this proposition explicitly.

## Nonzero sums of short normals

The Act and Random sections treat the second branch of Section 6. Use the same h, D₂, source x, short-normal weight and integer max-height convention as before. At a place call its source matrix hot if some null vector has nonzero coordinate sum. A functional taking value one on all three columns rules this out. The four flat places have such a functional, and the special place does too when labels repeat. Admissibility turns parallel columns into equal columns, so a hot place has rank at least two. Thus a prescribed coordinate sum fixes the entire null vector at a hot place.

Let B be the product of the hot primes, A the product of the others. Define M as the product of primes that are hot or where columns zero and one are parallel but column two is independent of them. Define L' as the product of primes that are hot or where columns zero and one are independent. Then A B = h and M L' D₂ = h B. The coordinate sum is a multiple of A. Once it is fixed, the last coordinate is fixed modulo M. After fixing the last coordinate the middle one is fixed modulo L'. For height at most R and nonzero sum the total is at most

    2 floor(3R/A) (1 + floor(2R/M)) (1 + floor(2R/L')).

The estimate includes both signs. Act.equation26 gives the polynomial upper bound after multiplying by h². Nonemptiness forces A ≤ 3R. The three possible hot primes have B² ≤ 23040⁶ m h. This yields the bound by a constant times R³(D₂ + m B) / h². Dyadic summation gives Act.nonzero_price. The D₂ part was already treated by DivMean.singular_rank.

## A smaller family of random determinant-one matrices

The code at each place uses a fresh block (s,t,v,u,a,b) over the prime field with s and v nonzero. Its rows are

    (s,  t,     0)
    (us, ut+v,  0)
    (a,  b,     1/(sv)).

For a flat place replace s,t by 1,0 without changing the sample space. The determinant is one. Two inputs independent in the first two entries allow recovery of every parameter from the outputs, except for the two unused parameters at a flat place. At a nonflat place with constant input it suffices to append the image of (0,1,0). Distinct labels give the required two-dimensional independence by ratio_sep. The proof works conditionally on the entire tuple of primes.

For an admissible source with zero signed determinant every ordinary integer determinant vanishes by reduction and the strict determinant size bound. At a hot place the two differences from the first column are independent, since otherwise one can interpolate a functional of value one. For a constant input write the lifts as U,U+rD,U+rE. The independent pair D,E of height ≤ m and the vector U of height ≤ rm are perpendicular to a common primitive normal of height ≤ 2m². For a changing input write the lifts in repeated-first order as U,U+rD,V. Here D is nonzero, U,V are independent by reduction, and the normal of height ≤ 2(rm)² is perpendicular to D.

Random.plane_size counts points of height ≤ N in a plane containing an independent pair at this scale. It gives at most 18N² divided by the height of the primitive normal. For the constant case the normal count up to height R is at most 27R³. For the changing case, fixing D reduces it to at most 9R² by deleting a coordinate. Summing over dyadic scales gives threeOn_bound and twoOn_bound. Using the block recovery and digit injectivity, local_active counts at most 10⁸ r⁵m⁶ log r favorable block and digit triples among at least r⁶m⁹/4 possibilities at each nonflat place.

Thus each nonflat prime multiplier costs at most a constant times r² log r on average. The flat places must be straight and cost at most priceFactor(r)/m² each by the preceding deterministic divisor estimate. The product of the seven bounds times m log r is bounded by an absolute constant. Raise to the seventeenth power, use the 68th moments of priceFactor and log r, and apply r¹⁶ ≤ m¹⁷. Finally sum over labels with DivMean.units. Random.joint_active is uniform in the initial scheme, including the choice of the primes.

Random.choose_turn uses a single realization for both terms, by minimizing the sum of two nonnegative costs over blocks. The input in Random.from_zero is ZeroSupply, the average of the remaining weighted zero-sum short-normal cost over that same family of blocks for some choice of the initial scheme at each large progression prime.

## Constant and changing coordinates in Section 7

The final extension Closing discharges ZeroSupply. Restrict to primitive integer vectors n of coordinate sum zero with no vanishing entry. A positive ticket forces r ≤ H = ht n. The candidate box gives H ≤ r^143. All bounds use the original counting probability on the finite sample spaces.

At a site of dimension d write m for the width. A digit takes m^d values. When the labels there are constant, equation29 implies the prime divides each component of the weighted sum of the digits. If these sums are all exactly zero, use equation33 with modulus one to write the two differences from the initial digit as n₂ z and −n₁ z, with z integral. Since H ≤ |n₁| + |n₂| and H ≥ m, the height of z is at most 4. This gives at most 729 m^d digit triples. Otherwise take any nonzero component. Its absolute value is at most 3Hm ≤ r^145. The prime menu probability is at most 870 log r/(rm)^d by equation7. The combined upper bound is 4096 log r / m^(2d).

At a changing coordinate place the repeated label first and let k be the singleton. When the local prime does not divide nₖ, the two repeated-label digits and the image of the repeated label determine both lifts. The kernel relation fixes the singleton lift modulo the local prime. Its integer entries lie in a box smaller than half that modulus. The lifts and the unused parameters at flat sites now recover the entire seed. For each digit pair the number of possible data is at most r³ if d=3 and r⁴ if d=2, including the unused parameters. Compare to at least r⁶ m^(3d)/4 possible seeds. The conditional probability is at most 4/(rm)^d plus indicators of divisibility of one of the three nonzero coefficients by the local prime. Each indicator averages to at most 858 log r/(rm)^d. This gives the upper bound 4096 log r / (rm)^d.

For every fixed tuple of primes first average over the blocks and digits. These are independent between sites. The resulting majorants depend only on their own primes. Now average over the independent prime menus. If γ(x) is 1 for a constant x-label triple and m/r otherwise, the joint mean of the seven kernel tests is at most

    (4096 log r)^7 m^(-34) γ(x)^7 γ(y)^10.

## The short-normal sum and the moment theorem

Set W(n)=r if r divides any entry of n and W(n)=1 otherwise. When x changes, r divides the singleton coefficient. When at least one coordinate changes and H ≤ 60rm, the small-lift argument forces W(n)=r. For a constant pair of label triples, a positive ticket requires H > 60r²m. From the previously proved ticket formula, ticket/H is bounded by 400000 W(n) times the following quantity t.

| Labels | t |
| --- | --- |
| Both constant | m/r |
| Exactly one constant | 1/r |
| Both changing | m/r² |

The deterministic modulus bound is h ≤ 23040⁷ r (rm)^17 and q ≥ r^34. Thus after the local kernel average and the ticket estimate, it suffices to bound r² t γ(x)^7 γ(y)^10 relative to the two label premiums. A premium is r for a constant label triple and 1 otherwise. Dividing by both premiums, the bound in the constant case is m/r and in the mixed cases is at most m/r. The both-changing case is r(m/r)^18, at most 2^17 (log r) m/r by the upper width bound. Finally (m/r)(log r)^9 is bounded absolutely by raising to the seventeenth power and applying log_pow with exponent 154.

This leaves W(n)/(H² log r). For H ≤ R, prescribing a nonzero entry divisible by h and one other nonzero entry gives at most 4R²/h vectors. The third entry follows from the zero sum. Use this with h=1 and with h=r at each possible index. The sum of W over such vectors is at most 16R². The dyadic lemma gives a sum of W(n)/H² up to r^143 of at most 18432 log r. The label premiums on the repeated-label event sum by DivMean.units.

The resulting zero_total first gives a prime tuple by averaging. The combined nonnegative costs then give a single choice of blocks. This proves zero_supply and, via the earlier reductions, the desired unit-square theorem. A separate path through estimates, equation16 and moment_supply exposes both expectation inequalities on the same sampler. unit_square expands all the construction-specific terms in the conclusion.
