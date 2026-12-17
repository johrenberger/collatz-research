# R11 frozen ranking grammar and bounded campaign

## Grammar and provenance

The target is strict decrease **on every R10 macro transition** from every odd
`n > 1`: write `n + 1 = 2^a u`, with `a >= 1` and `u` odd, and take
`m = trajectory n a`. The two states are `n mod 4 = 1` and `n mod 4 = 3`.
The frozen grammar consists of all 36 functions
`R(n) = c[n mod 4] * n + d[n mod 4]`, with each `c` in `{0,1,2}` and each
`d` in `{0,1}`. Candidate order is lexicographic on `(c1,d1,c3,d3)`.
All components are natural-valued on positive inputs, so `<` on naturals is
well-founded. The intended universal obligation is `R(m) < R(n)` for all
odd `n > 1`; transitions landing at 1 are included. A successful universal
claim would also require positivity, odd-domain preservation, macro termination
and coverage of every nonterminal odd input; R10 establishes the macro
representation and exact finite transition, but a finite search proves none of
these universal ranking claims. No lexicographic or negative-coefficient
expressions are included. This is a deliberately small grammar, not a claim
about all finite-state ranking arguments.

The frozen input suite, in order, is: every residual residue in the R09 replay manifest used by the original
R11 run (now preserved as `experiments/r11/r09-replay-input.json`, SHA-256
`bad78fcaf47b880c5059c05b2af240d323110bcbdb39a9967d1f4f6132345a17`) with representative `r` and `r+256` (excluding 1);
`2^a-1` for `a=2..32` (high-a ascent); boundary inputs 3, 5, 7, 9; and
held-out odd inputs 513 through 767 inclusive. The held-out inputs are disjoint
from all earlier categories; duplicates within the earlier categories remain labeled.
The initial run mistakenly used 257 through 511, of which 55 overlapped earlier
inputs; the revised held-out set was chosen after those initial results, so it is
not a prospectively frozen validation set. It is an additional disjoint check,
not independent evidence against selection bias.
For each candidate the entire suite is evaluated, and the first failure in
suite order is emitted with every accelerated step, numerator and valuation.
Inputs are exact arbitrary-precision integers. This finite held-out set is not
statistically independent evidence or a proof. A failed inequality is a
numerical rejection, independently replayable from its trace. No SMT or Lean
proof is used. If any candidate survives, it is only a shortlist entry with
the universal obligation above, never a proof. If interrupted or resource-limited,
missing results are unknown, not rejected. The single-process campaign is
limited to 36,000 CPU seconds; no bounds or grammar are expanded automatically.
The committed run is deterministic; CPU usage is measured separately.

The session record shows the grammar specification was written before the first
campaign invocation. However, the specification and results were first committed
together in `499337d`; there is no independently verifiable pre-run timestamped
freeze artifact. Thus prospective freeze provenance is not established by the
repository. The original grammar and candidate ordering are unchanged by this
correction; the held-out input correction is explicitly post hoc.

## Result

The complete run evaluated 36 candidates against 273 labeled inputs; all 36
were rejected numerically, leaving no shortlist. Their first counterexamples
are 7 → 13 (24 candidates), 27 → 31 (11), and 271 → 43 (one); each is
recorded with exact transition arithmetic in `experiments/r11/results.json`.
The regenerated file is byte-identical to the initial report because every
first counterexample precedes the held-out category; all revised inputs were
still evaluated. Its SHA-256 is
`cf169399401d8d69cf70142a26ab2ab2e34d93601872fef500726271291204e2`.
This exhausts **only the frozen grammar** for the stated per-macro universal
strict-decrease proposition, not other ranks, multi-block decrease, or Collatz.
The report and independent replay tests run with `python3 scripts/r11_campaign.py`
and `python3 -m pytest tests/test_r11_campaign.py`. The initial run consumed 0.043 CPU seconds (0.029 user + 0.014 system),
wall 0.048 seconds; the corrected run used 0.041 CPU seconds (0.029 user +
0.012 system), wall 0.041 seconds. These are measurements, not portable benchmarks. The RLIMIT_CPU cap applies to
the single campaign process; an externally killed or resource-exhausted run can
leave incomplete output, which must not be interpreted as a complete report.
No automatic restart, expansion, or conclusion from a timeout is authorized.

## Independent finite obstruction and provenance limitation

There is a single exact counterexample to **every** candidate in the frozen
grammar, independent of corpus ordering and the held-out input selection:
`27 + 1 = 2²·7`, so R10's macro has two steps. The equations
`3·27 + 1 = 2·41` and `3·41 + 1 = 4·31`, with both successors odd,
give `27 → 41 → 31`. Both endpoints are `3 mod 4`, and every candidate has
`R(31) - R(27) = 4c3 ≥ 0`. Therefore none satisfies strict decrease at this
one input. This is an elementary, exact arithmetic obstruction for the
previously specified 36-candidate grammar, not a Lean theorem and not a
prospective validation of how that grammar was selected. The independent test
`python3 -m pytest tests/test_r11_obstruction.py` checks the arithmetic and
exhaustively checks the 36 coefficient tuples without importing the campaign.
No grammar or campaign was expanded to obtain it.

The available Git evidence establishes that commit `499337d` contains both
the specification and initial results, not their order of creation. Attempts to
search the supported session records returned `Session search scope changed while
reading`; no independently verifiable pre-run record was obtained from that
search. The session sequence previously described is not a substitute for an
independently accessible timestamped commitment. The subsequent shared witness
strengthens the mathematical negative result, but cannot repair retrospective
selection provenance. A future prospective study would require committing or
independently timestamping its full specification before collecting outcomes;
replaying this already-known grammar cannot retroactively supply such evidence.

## R09 input snapshot

The R11 suite originally read R09's live replay manifest. Later family
promotions change that manifest's residual set, so the input bytes used by
R11 were preserved from the pre-promotion `main` commit `3801c22` and the
suite now reads that snapshot. Its digest is regression-tested and the R11
results remain byte-identical. This preservation was performed after the
original campaign and does not establish a prospective freeze.
