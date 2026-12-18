# Logarithmic scan. Uniform deterministic estimates

All three new modules use namespace Heil.RateRisk. They were compiled in the sibling directory heilbronn_rate against the copied local dependencies. The imported axiom reports for 11 named results, including all three entry points below, listed only propext, Classical.choice and Quot.sound.

## Uniform risk

RateRisk.lean imports RiskSum. The entry point is

~~~lean
Heil.RateRisk.eventually_badPairs :
  ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, (B:ℝ) ≤ Real.log n / 8 → ∀ v : Site n,
    (1001 / (1000 * (n:ℝ)))^2 * ((badPairs B v).card : ℝ) ≤ 9875/10000 * Real.log n
~~~

The quantifier over B is inside the eventual statement. This allows B to grow with n. The bound applies to all earlier pairs, including vertical triples and both equal-column cases.

The lemma harmonic_bound bounds the count by
\[
 n^2\left(\sum_{d=1}^n\frac{\varphi(d)}{d^2}+4+3B\right)+2Bn(1+H_n).
\]
Retaining the \(2Ba\) term in gap row \(a\) and summing \(2a\) exactly gives one copy of \(Bn^2\). The term \(2Bn\) per row contributes two more. Under \(8B\le\log n\) the inequality \(\log n+2\le2\sqrt n\) absorbs the final harmonic term into \(n^2\). The lemma badPairs_bound then gives
\[
 n^2\left(0.985\log n+5+0.61(1+\log 200)\right).
\]
The mass factor \(1.001^2\) leaves a coefficient strictly below \(0.9875\).

## Degree at fixed endpoints

RateRiskFibre.lean imports RiskFibre.

~~~lean
Heil.RateRisk.touches_card (S : Finset (Site n)) (hBR : B ≤ R)
  (hu : U ⊆ badPairs B v)
  (hh : ∀ p ∈ U, area p.1 p.2 v = 0 ∨ R < height v p.1 ∧ R < height v p.2)
  (ht : ∀ p ∈ U, p.1 ∈ S ∨ p.2 ∈ S) :
  U.card ≤ S.card * (2 * (5*n))
~~~

For a fixed endpoint at joining height \(h>R\), the nonzero partners cost at most \(2B(\lfloor n/h\rfloor+1)\le4n\). The zero determinant partners add at most n. At height at most R only collinear partners occur. A union over both endpoint roles gives the displayed estimate.

RateRiskDegree.lean imports RateRiskFibre and RateDegree. Apply **Heil.RateRisk.degree_of hBR hu hh** to obtain **Heil.Rate.degree U** directly. The two hypotheses on U are precisely those of touches_card above.

