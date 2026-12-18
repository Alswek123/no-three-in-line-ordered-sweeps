# Heilbronn grid risk estimates in Lean 4

The checked arithmetic lemmas have no stochastic hypotheses. The loss statement uses an explicit positive expectation functional, mixed joint moment bounds and the stated pointwise implication. These files do not by themselves prove existence of a grid configuration.

All results use namespace Heil, with auxiliary estimates in Heil.Risk.

## Number of earlier pairs

* RiskDivisors.lean adapts the local plane26 colourings files ArcTotient.lean and ArcDivisors.lean. The lower sum for the zeta factor uses Lean kernel computation on natural numbers. It proves \(\sum_{d\le n}\varphi(d)/d^2\le 0.61(\log n+1+\log 200)\).
* RiskColumn.lean extends the ArcColumn.lean bucket argument to a signed determinant window. For gaps \(a>0,0\le b\le a\), a pair maps injectively to its determinant divided by \(g=\gcd(a,b)\) and the first row divided down by \(a/g\). There are at most \((2\lfloor B/g\rfloor+1)(\lfloor n/(a/g)\rfloor+1)\) choices. Vertical triples are bounded separately.
* RiskSum.lean splits the layers, preserving both boundary gaps \(b=0,a\). Theorem total_bound bounds the total number by \(n^2(\sum_{d\le n}\varphi(d)/d^2+4+6B)\).
* Risk.lean gives badPairs_bound with the looser constant \(8B\) and eventually_badPairs. The latter gives \(m^2\#\mathrm{badPairs}(B,v)\le0.7\log n\) uniformly over the pivot for all sufficiently large \(n\) at fixed \(B\), with \(m=1001/(1000n)\).

## Weight retirement

RiskFibre.lean bounds the number of possible partners of a prescribed endpoint by \((2B+1)n\). RiskException.lean combines this with GeoPencil.lean. For a list of old sites \(S\) of length at most \(2K\), each exceptional pair in the moment expansion touches a line of height at most \(H\) through an old site or the pivot, or one of the sites themselves. Each new site costs \(m\), each old site costs at most one. Theorem exceptional gives a bound allowance B H K independent of \(n\), provided \(mn\le2\). The pairs used must lie in badPairs and have determinant zero or mutual joining height above \(H\).

RiskLoss.lean imports MomRisk.lean. Apply eventually_ample B H C for any fixed \(B,H,C\) and then use loss. The latter accepts

~~~lean
Risk.loss sz hC hm P hZ T hβ hu hh joint sharp hw cut
~~~

Here sz is ample B H C n, hC is \(0\le C\), hm specifies \(m=1001/(1000n)\), P is Mom.Positive E, hZ is nonnegativity of the density Z, T is Mom.Trials X Y m β and hβ asserts \(\beta\le 1\). The two pair assumptions hu and hh are as above. The mixed moment estimates joint and sharp match Mom.risk_moment at \(K=200,D=2\), using the crude multiplier C and the separated multiplier 2. Finally \(W\le Z\) and \(W>0\) implies \(\sum_{(r,i)\in U} X_rY_i\ge0.78\log n\). The conclusion is \(E(W)\le1/10000\). The proof compares the leading contribution to \(2(12/13)^{200}\) and absorbs the first exceptional contribution using the lower bound on \(\log n\) in ample.

## Paired witness terms

RiskWitness.lean proves common_card. A common witness has a difference vector with bounded determinant against the pivot difference. Two signed determinant coordinates and one selected difference coordinate reduce each fibre to a single lattice line, giving at most \((4B+1)(2n+1)(2B+1)(1+\lfloor n/R\rfloor)\) pairs at joining height above \(R>0\).

RiskVolume.lean defines wit, vol and vCap. For a fixed trial site distinct from its pivot, vol_le bounds the one-sided witness budget. The lemma vol_charge improves the bound by a factor pCharge away from the union of shifted lines contributed by previously named nonzero witnesses. The cardinality of this exceptional union is controlled by bonus_card.

RiskDual.lean combines vol_charge with GeoDual.pCharge_dual (in namespace Heil) and the exceptional union bound. The checked vol_dual upper bound is
\[
  {\rm vCap}(B,H,K)^2
  \left(\big((2L+1)^2+3K\big)^2+
       \frac{2(3Kn+24n(1+\log n))}{L}+12KB(n/R+1)\right)
\]
for \(L,R>0\), \(m\ge0\), \(mn\le2\), \(|S|\le3K\), and distinct pivots. This covers distinct or independently summed witness choices. The one-price correction for a shared witness is counted separately using common_card.

## From a cutoff to its loss

RiskCut.lean proves eventually_cutRoom H. Under this size condition, Risk.cut applies to any reachable completed plan. Its only additional geometric inputs are a fee bound of 3 for every low bucket at the pivot and a witness for each non-bucket update in the prescribed pair set. If \(q_v>n^{-1/10}\), the output is the deterministic \(0.78\log n\) threshold used in Risk.loss. This follows by bounding \(\log(q_v/m)\) by accumulated fees and using the bound of \(1.1p_i\) for each witnessed update.

RiskNear.lean proves eventually_nearRoom B C for a fixed constant C. For \(R\le n^{1/4}\), near_loss bounds the expectation of W by \(1/10000\) if each distinct pair satisfies \(E(Z X_r)\le mC\) and positive W is covered by \(ZX_r\) for some distinct r at distance at most \(BR\). The grid neighborhood contains at most \((2BR+1)^2\) points, using max-norm distance.

## Existence given all four loss bounds

RiskFinish.lean uses Plan.Reach.shortfall, Average.fair and Average.paid for the scan. Risk.finish P hn hm growth near lines cross concludes existence of a completed scan with at least n successes if the tilted losses, for each pivot, are at most \(1/10000,1/10000,2/10000,1/10000\), respectively. Here P is the actual Average property for a plan on the grid, hn is positivity of n and hm prescribes its starting mass. These loss assumptions still need their own proofs in the combined theorem.

## Board specialization

RiskBoardMixed.lean takes the tilted expectation of mixed observations of distinct sites outside the pivot by applying Plan.tilted with 401 slots including the pivot. Risk.crudeFactor is \(\exp(401^2\cdot5)\). The separated case uses \(\exp(401^2\cdot4\delta)\le2\).

RiskBoard.lean imports RiskFinish.lean as well. The intended assembly is

~~~lean
Risk.finish P hn hm
  (Risk.board_growth P hm hb hr ha hs)
  (Risk.board_near P hm hu ht)
  lines cross
~~~

* P is the average for c.scan, hn states positivity of n, hm and hb prescribe the mass and beta of c.
* hr is c.H ≤ c.R. For ha and hs use Risk.eventually_ample B H Risk.crudeFactor and Risk.eventually_cutRoom H.
* hu is (c.R : ℝ) ≤ (n : ℝ)^(1/4 : ℝ). For ht use Risk.eventually_nearRoom B Risk.crudeFactor.
* lines and cross are the two remaining losses in Risk.finish.

## Combined interface, checked

Import RiskAssembly to use **Risk.eventually_room B H** and **Risk.board_finish P hn hm hb hr hu hs lines cross**. The latter uses hs of type Risk.room c.B c.H n. It discharges growth and near by the preceding arguments and yields a terminal state with at least n successes. Only the bounds for lines and cross remain as probabilistic hypotheses in this interface.

An imported `#print axioms` audit of 22 results including board_finish, board_near, board_growth, eventually_room, vol_dual, common_card, loss and eventually_badPairs returned only propext, Classical.choice and Quot.sound.
