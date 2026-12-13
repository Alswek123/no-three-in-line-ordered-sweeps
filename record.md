# Verification record for the 60 by 60 sweep

Checks on 13 December 2026 in the same research session. All mathematical claims here remain unrefereed. An outside implementation or review would be especially valuable for the angular enclosure, the use of the ordered-sweep theorem and the normalization in the two-part projection bound.

## Grid lower bound

The full verifier returned success, with zero unresolved triangles. The table is identical as integers to the input of the original run. Newlines in this repository are normalized to LF. The recorded SHA-256 for `v60.dat` is `556faafbde01fd86f0000b02070cba5ac26b8208ed6979440208c42a813afc9b` after normalization.

Original Windows x86-64 build with Zig 0.14.1 (Clang driver) and invocation

```sh
zig c++ -std=c++20 -O3 -g0 -DNDEBUG -march=native -fno-exceptions -fno-rtti -Wno-unqualified-std-cast-call fast.cpp -ftrapv -o fast.exe
./fast.exe v60.dat 10 16 2304 8192
```

| D | N | Visited | Accepted | To subdivide |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 2,304 | 921,600 | 739,634 | 181,966 |
| 32 | 4,608 | 727,864 | 621,960 | 105,904 |
| 64 | 9,216 | 423,616 | 373,668 | 49,948 |
| 128 | 16,384 | 199,792 | 193,935 | 5,857 |
| 256 | 16,384 | 23,428 | 22,757 | 671 |
| 512 | 16,384 | 2,684 | 2,684 | 0 |

Total 2,298,984 triangles, 1,954,638 accepted leaves. The first run took about 3,647 seconds alongside other computations. Timings depend strongly on the machine. See [angular.txt](angular.txt) for integer maxima, digests and locations of worst unresolved triangles. Only elapsed times were stripped. Additional digits in the lower bound use [the scaling calculation](construction.md) and `margin.py`.

I rebuilt the LF-normalized source with `zig c++ -std=c++20 -O3 -g0 -ftrapv -pthread` and ran `python verify.py ./repeated.exe 16`. This second full pass took about 2,061 seconds and matched every recorded integer at all six levels. It is a same-source replay on the same machine. The historical full replay command is in [README.md](README.md). It checks the stored counters against the computed values. The site-to-site lifting proof and the geometric justification of the envelopes require mathematical review in addition to replay.

## Cross-checks and scope

* `capacity.py` returned unscaled mass $46980007/30000000$ and unscaled load at most $11987623/6000000$.
* `spot.py` and `points.cpp` agreed on the five [listed examples](spots.txt). An exploratory test also matched 840 pivot triangles in small random fields and 30 on the witness. This auxiliary random test is not used in the argument.
* `ceiling.py` and `second.py` each checked the 1.8668 separation by distinct arithmetic methods. Both use `upper.dat`.
* `ordered.py` verified the 1.86 bound with a final contradiction gap greater than 0.00330. `order_again.py` repeated the arithmetic with a different mesh and lower chords in place of Bernstein controls for the marginal estimate. The second program shifts $q$ down by its interpolation error bound at the endpoints. The negative quadratics are concave, so each resulting affine interpolant is a lower bound. The pointwise minimum dominates the chord of the endpoint minima. It uses the same proof, data and normalization.
* `relax.py` checked 324 slope bands, yielding global mass $477704959/256000000$ with capacity at most $31999361/16000000$ and cubic integral at most $18.41502280206859$.

The programs check only the specified witnesses and claims. In particular they do not build optimal finite grid configurations, check every mathematical detail of the cited papers, or establish the novelty of any result.
