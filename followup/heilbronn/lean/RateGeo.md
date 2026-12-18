# Logarithmic scan geometry and line losses

The new modules in this directory are RateGeoHigh, RateGeoLoss, RateGeoGuard, RateGeoBoard and RateGeoNear. All five compiled using the local check.py and existing Mathlib cache. They do not require edits to the fixed-cutoff proof.

## Line losses

Import RateGeoBoard and open Heil.

* Board.eventually_rateLineRoom proves ∀ᶠ n : ℕ in atTop, Board.rateLineRoom n.
* Board.rate_line_loss (c:=c) room hH hm hb P v gives the expected pivot-weight loss from all line guards combined, at most 2/10000. The hypotheses are room : Board.rateLineRoom n, hH : c.H = 10^60, hm : c.m = 1001/(1000*(n:ℝ)), hb : c.β = (n:ℝ)^(-1/200:ℝ), and P : Average c.scan.Reach c.scan.m zeroBook E. The board definition enforces δ = 10^(-10).

Both low and high lines use moment order 2000. Deleted-line estimation still uses at most 2001 roots. On high lines the geometric part of the sum uses the fourth-power bound with coefficient 2(10^11)^4. The second part is at most 2(10^15)^2000 n^(-8), since n² β^2000 = n^(-8).

## Cutoff and near-pair costs

Import RateGeoNear and open Heil.

* Risk.rate_B_le_R hn proves ⌊Real.log n / 8⌋₊ ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ whenever hn : 0 < n. This follows by applying log x ≤ x−1 at x = n^(1/6).
* Risk.eventually_rate_B_le_R gives the same bound in eventual form.
* Risk.eventually_rate_nearRoom_all C proves that eventually Risk.nearRoom B C n holds for every B at most the radius. The proof bounds 2B+1 by 3 n^(1/6).
* Risk.eventually_rate_nearRoom C specializes this to B = ⌊Real.log n / 8⌋₊ for any fixed real C.

The results concern only the indicated rejection events. The full scan also needs the risk estimate, global stop control and final expectation argument.

An imported audit via Lean 4.19.0 (commit 6caaee842e94) ran #print axioms on 11 declarations including all entry points above. Every report listed exactly propext, Classical.choice and Quot.sound. The audit used the compiled modules in this directory.
