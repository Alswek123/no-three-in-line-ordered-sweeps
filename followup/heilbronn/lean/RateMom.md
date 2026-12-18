# Global stop loss for a logarithmic determinant threshold

All four new modules were compiled in this directory with Lean 4.19.0 using the prebuilt local dependencies. The main entry point is Heil.Mom.eventually_board_cross_rate in RateMomCross.lean.

For every fixed H, the bound applies for all sufficiently large n to Board.scan with m = 1001/(1000n), β = n^(−1/200), R = floor(n^(1/6)), B = floor(log(n)/8) and the board's fixed δ = 10^(−10). For every pivot v, the expectation of its tilted weight on the global stop event is at most 1/10000. The result supplies the global stop term of the full scan proof.

## Estimate

1. RateMomCoeff checks the dependence on B. For t ≥ 1 and B ≤ C t, the fixed-moment coefficient qCoeff(B,H,K) is at most t³ qCoeff(C,H,K).
2. RateMomBound rescales the finite budget. Only repeated centres incur the β term. The old estimate with β₀ = n^(−1/10) implies qBudget(β) n^(1/200) ≤ qCoeff(B,H,K). With t = n^(1/4200) the logarithm inequality gives B ≤ 525t. It follows that qBudget(β) n^(3/700) ≤ qCoeff(525,H,K).
3. RateMomSize uses K = 1400. Raising n^(3/700) to this power gives n⁶. Four powers cover the union over pivots, leaving the finite bound rateRequired(H,δ)/(10000 n²). Once n ≥ rateRequired(H,δ), this is at most 1/(10000 n).
4. RateMomCross applies the actual scan and divides by m after weighting the stop event by q_v ≤ 1. The eventual version removes the fixed size threshold.

## Integration

Import RateMomCross. After using the eventual statement with fixed H and obtaining hcross at n, the expression hcross c E P hm hb hr hB hH supplies the bound for every pivot. Here P is the scan average, and hm, hb, hr, hB, hH are the five parameter equalities in the order given above. The finite theorem board_cross_rate also supports any natural B ≤ log(n)/8 under the stated size inequality.

## Local checks

The local axiom reports for qCoeff_growth, rate_rescale, qBudget_rate, haltCost_rate, eventually_rateRequired, board_cross_rate and eventually_board_cross_rate each listed only propext, Classical.choice and Quot.sound. The full-project replay governs the final theorem. No original qualitative source was modified.
