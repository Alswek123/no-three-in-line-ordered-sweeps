# Fixed moment arguments

Compiled with Lean 4.19.0 and existing Mathlib modules via check.py.

* MomBase, MomExpansion and MomBound give general fixed moment inequalities. Positive E requires a monotone linear expectation. Each observation has a site, price when first seen and cap on all subsequent appearances. Only the first observation of each site is retained for the terminal joint product. Mom.refined bounds the contribution of histories with an exceptional group by k*C*b*A^(k−1) if their price per step is at most b out of total A and the coarse joint constant is C.
* MomLine gives line_moment and line_retirement with a fixed nonnegative tilt Z. MomRegular, MomMixed, MomPair and MomRisk give the tilted pair growth moment on the actual grid under coarse and sharp joint product bounds. RiskLoss uses these results.
* MomTicket, MomAccount, MomCharge and MomGuard prove guard_moment under a joint product bound. A short-line option is represented by a dummy witness at the centre, and coincident witnesses are merged. The deterministic estimate includes Risk.vol_dual for separate witnesses, Risk.common_card for common witnesses and a bounded charge times β for repeated centres.

## Global stop

MomProcess derives the distinct-site joint bound from Average.joint and compares the off-line fees with the two-witness account. MomStop.stop_finite then bounds the expectation of any W ≤ 1 supported on the global stop event. Its bound for moment order K is

    n^4 * exp((3*K)^2 * 5) * (qBudget / (δ/2))^K.

MomScale and MomSize use x = n^(1/30) so that n = x^30, β = x^(-3), R = floor(x^5). They prove qBudget*x^3 bounded by an explicit coefficient for m*n ≤ 2. At K = 60 the finite stop estimate is ≤ 1/(10000*n) as soon as n exceeds required B H δ, a constant independent of n. Mom.eventually_required is the corresponding eventually statement.

MomCross.board_cross specializes the estimate to Board.scan. The off-line condition is definitional, Board.targeted supplies the witnesses, and Board.joint_coarse gives the joint fee bound. Taking W to be q_v on the stop event and zero elsewhere proves the bound 1/10000 on the loss under the tilt by q_v/m, for every pivot v. Its hypotheses are the actual scan's Average law P, the parameter equalities for m, β and R, and the size inequality. This is the cross argument expected by Risk.board_finish.

Each of line_retirement, expand, refined, risk_moment, guard_moment, scan_joint, stop_finite, natural_scale, eventually_required and board_cross returned the axiom list [propext, Classical.choice, Quot.sound] on the local build. The separate full-project verification is authoritative for the final theorem.
