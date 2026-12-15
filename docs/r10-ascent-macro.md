# R10: unbounded ascent macro

For `a ≥ 1` and positive odd `u`, let `n = 2^a*u - 1`. The kernel-checked
`macro_prefix` gives `trajectory n j + 1 = 3^j * 2^(a-j)*u` for all `j < a`;
`macro_prefix_valuation` gives valuation exactly one for each of the first
`a-1` transitions. In particular `macro_endpoint` is the requested formula.
The `+1` formulation and positive products explicitly avoid truncated-subtraction
errors. The first `a-1` transitions are empty for `a=1`.

Every odd `n` (including 1) has this representation with `a = v₂(n+1)` and
positive odd `u` (`macro_representation_exact`). At the endpoint the next
numerator is `2*(3^a*u-1)`. The universally quantified
`macro_contracted_transition_exact` states there are positive `b` and positive
odd `v` such that `b=v₂(3^a*u-1)`, `3^a*u-1=2^b*v`, the next numerator's
valuation is exactly `b+1 ≥ 2`, and `trajectory n a=v`. This equality can be
substituted into the trajectory and family-descent APIs without a fixed cutoff.

The exact remaining strict-descent condition is, by `macro_descent_iff`,

    3^a*u - 1 < 2^b * (2^a*u - 1).

`macro_eventually_descends` packages that inequality into R03’s `EventuallyDescends` predicate for downstream composition.

It is not automatic: `a=3, u=1, b=1` gives `7 → 11 → 17 → 13`, so one
block rises. The boundary `a=1, u=1` is the fixed point 1; `a=1, u=3` gives
`5 → 1`. These are kernel-checked regressions, not evidence of universal
coverage or convergence. R03's universal odd descent remains OPEN. This
result is a compression lemma, not a ranking function or convergence proof.

The release manifest audits all listed exported R10 theorems; `#print axioms`
reports only `propext`, `Classical.choice`, and `Quot.sound` for each on the
pinned toolchain. Tests cover a symbolic generic invocation, `a=1`, exact
valuation, input representation, concrete ascent and descent, and the strict
inequality boundary. Run `lake build` and `python3 scripts/check_theorem_axioms.py`.
