# R09 bounded campaign: partial result

The deterministic replay campaign uses modulus 256 and depth at most 12,
starting from the R08 residual. It uses no random seed or randomized ordering.
Python uses arbitrary-precision integers and
is discovery only. The promoted class is `n = 3 mod 256`, lower bound 1,
with exact word `[1,4]`, successor classes `5 mod 128` and `1 mod 8`, and
no finite exceptions. `CollatzResearch.r09_residue_three_descends` applies
R07 `checkWord_sound` to every family member. Its transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound` (no native evaluation).
This proves strict descent for that infinite family, not convergence globally.

At modulus 256 the R08 families cover 72 of 128 odd residues; the new class
adds one, giving asymptotic density 73/128 among odd naturals (73/256 among
all naturals). The separately excluded point 1 is fixed; deleting it does
not change density. The remaining 55 classes are the `residual` in
`replay-manifest.json`: 32 stop for insufficient modulus and 23 have an
unreplayed candidate, all explicitly unknown. The latter are not promoted. The longest verified prefix in this residual
manifest is seven valuation-one steps for residue 255, after which the
modulus is insufficient; this is a representation-specific difficulty, not
a claim that this class is intrinsically hardest.
The small modulus-32/depth-4 run also remains available: residue 31 reaches
its depth cutoff, and the other six residual classes stop for insufficient
modulus. Neither cutoff establishes absence of descent. The reusable corpus
and tests cover R05 ascent prefixes, including numerical checks through L=12.

`make reproduce` recomputes and compares all three manifests byte-for-byte. The
replay manifest is 14035 bytes, SHA-256
`bad78fcaf47b880c5059c05b2af240d323110bcbdb39a9967d1f4f6132345a17`.
The small manifest is 1191 bytes, SHA-256
`a4b3f23a48ac09af056715289bcc505b604ec349476a90c8a287454bea7030e3`.
The committed `range-manifest.json` independently searches the R08 residual
for every requested exponent 4 through 12 at depth 12, in deterministic
order. Exponent 4 is refined to modulus 32 so that the R08 complement is
representable. These overlapping runs are discovery-only and mark all their
classes unknown, including refinements of the separately replayed family;
only `replay-manifest.json` records the one promotion. The range artifact
is 645321 bytes, SHA-256
`9fd764855a4c32a1afc161580a3fc9ca3eb5457a0569a1dd1454fd5997787c13`.
At exponent 12 there are 896 R08-residual classes: 615 numerical candidates
and 281 insufficient-modulus cutoffs, all unknown in this discovery artifact.

The R05 corpus is 375 bytes. A standalone initial small run used 0.1141 s
wall, 0.0495 s child CPU and 17152 KiB peak RSS. A full exponent 4–12 campaign
run through the supervisor used 0.1271 s wall, 0.1202 s aggregate child CPU
and 20096 KiB peak child RSS. An independently compiled
Lean replay took 3.528 s wall, 3.518 s CPU and 1767072 KiB peak RSS. These
are single observations, not portable benchmarks. The campaign runs in a
worker capped at 1800 CPU seconds and 2 GiB address space. Requested caps
are reduced to inherited soft and hard limits; neither is raised. The worker
never sets a CPU hard limit above the requested budget. When its soft and hard
CPU limits coincide, the kernel may kill it without a catchable warning,
reported conservatively as `worker_terminated_unknown`. No budget is automatically
increased and no parallel workers are added. A supervising
process writes all 56 original R08 residual classes as `unknown` if the
worker exhausts its budget; a worker killed for an indeterminate reason is
labeled `worker_terminated_unknown` rather than falsely attributed to a
budget. The default failure artifact is `experiments/r09/budget-exhausted.json`;
`--output PATH` selects another path. Exhaustion and indeterminate termination
exit nonzero, including when `--output` is supplied. The parent itself, its output storage,
and external system failure cannot be protected by the worker's limits.
Exponent 4 uses the R08 common refinement modulus 32.

The Lean replay source is deterministically generated from the promoted
manifest's modulus, residue, threshold, word and successor chain. Both its
bytes and the manifests are checked by `make reproduce`, and mutation tests
exercise that linkage. An exhaustive independent test checks the augmented
complement across every odd residue modulo 256; because all participating
moduli divide 256, this covers every odd input by periodicity. This is a
finite arithmetic test, not a new Lean theorem of exact complement.

The remaining 23 numerical candidates in the modulus-256 replay run,
and the other numerical candidates in the range search, have not been
replayed and remain unknown. Do not increase bounds absent a specific hypothesis, and do not
claim global convergence.
