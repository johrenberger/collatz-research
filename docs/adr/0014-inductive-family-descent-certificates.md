# ADR 0014 — Inductive family-descent certificates

- **Status:** Proposed implementation policy (R07)
- **Related:** ADR 0009 (finite terminal-one reachability), ADR 0013 (transitive axiom tiers)

## Decision

A residue-family descent certificate is a different claim from a finite
terminal-one reachability certificate. Its denotation includes only positive
odd naturals satisfying an explicit lower bound and congruence. A checked
family descent concludes a positive-length trajectory reaches a positive value
strictly below its start; it does not assert that the endpoint is one or that
all odd inputs are covered. ADR 0009's terminal-one policy is unchanged and
legacy `.interval` reachability claims are not reinterpreted.

For the finite single-step checker, the family modulus must be divisible by
`2^(k+1)` and its residue must give `3r+1 ≡ 2^k (mod 2^(k+1))`.
This proves exact valuation, not merely a lower bound. The checked affine
slope and strict inequality at the lower bound prove strict descent for the
entire tail. A finite exceptional prefix is valid only when every family member
below the threshold is enumerated and each entry carries a checked positive
step count and positive, strictly smaller endpoint. Duplicates are harmless.
Families can overlap; overlap does not establish a cover. Composition with R03
requires a separately proved cover of all odd inputs greater than one.

The finite word checker accepts a branch word together with one successor
residue class per step. Each transition checks the exact valuation and a
congruence strong enough to preserve the successor residue after division;
the final affine inequality is checked for the whole word. The separately
checked prefix also composes with the multi-step tail. The checker is
conservative: rejection does not prove lack of descent. Proof-carrying
`FamilyDescentEvidence` remains available for cases outside this checker;
finite samples never substitute for universal applicability. Nonempty positive-modulus families are
proved unbounded, while empty or zero-modulus descriptions are not advertised
as infinite. No universal cover or convergence is established here.

## Trust policy

All soundness implications are kernel-checked Lean proofs. Untrusted producers
may propose finite data but cannot supply an axiom or replace a proof with
sampling. `native_decide` is not used to discharge descent or coverage.
The ADR 0013 transitive-axiom audit remains mandatory and its approved axiom
set is unchanged. The new descent tier does not relax ADR 0009. Any future
change to native evaluation or external trust requires a separate decision.
