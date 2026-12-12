# R07 family descent — implementation scope

`FamilyDescent.lean` defines residue-family semantics, proves nonempty
positive-modulus families unbounded, checks exact valuation with the extra
power-of-two bit, checks arbitrary-length branch-word applicability via
finite residue-transition chains and whole-word affine descent, checks all
exceptional prefix entries and coverage, and conditionally composes a family cover into
R03's premise. `FamilyDescentTests.lean` exercises successful certificate
use and rejection cases. Policy is in ADR 0014.

The executable checker takes one successor residue family per word step and
is conservative: rejection is not a proof of failure. The cover is an
assumption and no global convergence is claimed. No new trusted axiom is
intended.
