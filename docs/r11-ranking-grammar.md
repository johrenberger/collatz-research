# R11 frozen ranking grammar and bounded campaign

## Freeze (before execution)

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

The frozen input suite, in order, is: every residual residue in the committed
R09 replay manifest with representative `r` and `r+256` (excluding 1);
`2^a-1` for `a=2..32` (high-a ascent); boundary inputs 3, 5, 7, 9; and
held-out odd inputs 257 through 511 inclusive. Duplicate cases remain labeled.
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

## Result

The complete run evaluated 36 candidates against 273 labeled inputs; all 36
were rejected numerically, leaving no shortlist. Their first counterexamples
are 7 → 13 (24 candidates), 27 → 31 (11), and 271 → 43 (one); each is
recorded with exact transition arithmetic in `experiments/r11/results.json`.
This exhausts **only the frozen grammar** for the stated per-macro universal
strict-decrease proposition, not other ranks, multi-block decrease, or Collatz.
The report and independent replay tests run with `python3 scripts/r11_campaign.py`
and `python3 -m pytest tests/test_r11_campaign.py`. A single observed campaign
run consumed 0.043 CPU seconds (0.029 user + 0.014 system), wall 0.048 seconds;
these are measurements, not portable benchmarks. The RLIMIT_CPU cap applies to
the single campaign process; an externally killed or resource-exhausted run can
leave incomplete output, which must not be interpreted as a complete report.
No automatic restart, expansion, or conclusion from a timeout is authorized.
