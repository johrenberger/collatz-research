# R12 theorem statement freeze

Frozen before implementation. Base: main `3b457857ed4af98e399a201a90751c91ec182299`.

## Selected obstruction

For every natural coefficients `c1 d1 c3 d3`, define the rank on natural inputs by `R(n) = c1*n+d1` when `n % 4 = 1`, and `R(n) = c3*n+d3` otherwise. The intended domain is all odd natural `n > 1`; the transition is the R10 macro `trajectory n (twoAdicValuation (n+1))`. The claim to prove is that the universal strict-decrease condition `R(macro(n)) < R(n)` fails: the explicit domain member 27 has exact macro endpoint 31 and `R(27) ≤ R(31)`. This includes the 36 R11 candidates, and more natural-coefficient candidates; it does not exclude other rankings, different state partitions, or multi-macro decrease.

This is the obstruction branch of R12, not an asserted successful invariant, subset cover, or convergence result. It remains to check the Lean definitions and the literature and to report dependencies and axioms. The original R11 pre-run freeze remains unverified.
