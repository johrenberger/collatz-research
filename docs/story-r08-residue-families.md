# R08 — baseline residue-family descent

These are baseline formal results, not a claim of novelty or global
convergence. All inputs in the residual statement are odd naturals above one.

## Mandatory family

For `n % 4 = 1`, the numerator `3*n+1` is divisible by four; this gives a
valuation **lower bound** of two, not a fixed exact valuation. Lean proves
that every such `n > 1` strictly descends in one accelerated step. The
separate boundary `n = 1` is fixed and cannot strictly descend. For example,
the class `1 mod 8` has exact valuation two, while `5 mod 8` has valuation
at least three. Neither statement assumes one branch word applies to the
entire `1 mod 4` family.

## Searched multi-step family

Run `python3 scripts/search_r08.py`. The deterministic first candidate from
moduli `2^3..2^8`, residues `3 mod 4`, and depth `2..6` is:

- modulus 32, residue 19, lower bound 1;
- exact branch word `[1, 3]`, with successor classes `13 mod 16`, `1 mod 2`;
- no lower-bound prefix exceptions (no positive number is below 1).

The first two steps send `n` to `(9n+5)/16`; Lean's R07 checker proves the
word applies and strictly descends for every member, not only sampled inputs.
The search is discovery evidence; the Lean theorem is the certificate.

## Exact residual domain

On odd `n > 1`, the complement of the two covered families at modulus 32 is
exactly the residues `[3, 7, 11, 15, 23, 27, 31]`. `residual_exact` proves
both directions, not just inclusion. At the positive-odd boundary the only
separately excluded lower-bound input is `n = 1`; it is a fixed point. There
are no outside-family exceptions below its bound of 1. Even and zero inputs
are outside the stated domain, not silently included in the complement.

The family theorems are unconditional on their declared domains; they do not
prove that residual inputs converge or that a global family cover exists.
