# R09 bounded campaign: partial result

The deterministic replay campaign uses modulus 256 and depth at most 12,
starting from the R08 residual. It uses no random seed or randomized ordering.
Python uses arbitrary-precision integers and is discovery only. Four residue
families are promoted by named Lean theorems using R07 `checkWord_sound`:

| residue | exact word | affine threshold | Lean theorem suffix |
|---|---|---|---|
| 3 | `[1,4]` | 1 | `three` |
| 7 | `[1,1,2,3]` | 2 | `seven` |
| 11 | `[1,2,3]` | 1 | `eleven` |
| 43 | `[1,2,2]` | 5 | `forty_three` |

Each generated theorem covers the **full** positive odd residue family with
lower bound 1. For residues 7 and 43 the checked affine tail threshold is
larger than 1, but the congruence implies `n ≥ residue ≥ threshold`, proved in
Lean; no members require exception witnesses. These are infinite-family
strict-descent results, not global convergence.

At modulus 256 R08 covers 72 of 128 odd residues; the four disjoint families
bring coverage to 76/128 among odd naturals (76/256 among all naturals).
The separately excluded fixed point 1 has density zero. The remaining 52
classes in `replay-manifest.json` are unknown: 32 stop for insufficient
modulus and 20 have unreplayed candidates. The latter are not promoted.
The longest verified prefix in the residual is seven valuation-one steps
for residue 255, after which the modulus is insufficient. All 16 refinements
of that class at modulus 4096 remain `insufficient_modulus` in the existing
range artifact. This is a representation-specific result, not a proof of
impossibility. The R05 corpus includes numerical checks through L=12.

`make reproduce` recomputes and compares all three manifests byte-for-byte. The
replay manifest has SHA-256
`8a8ddce514bcba0c7e0f792d1ba2c530bcd0e2acdfbe06ffb9e68dcc7401f4e8`.
The small manifest is 1191 bytes, SHA-256
`a4b3f23a48ac09af056715289bcc505b604ec349476a90c8a287454bea7030e3`.
The committed `range-manifest.json` independently searches the R08 residual
for every requested exponent 4 through 12 at depth 12, in deterministic
order. Exponent 4 is refined to modulus 32 so that the R08 complement is
representable. These overlapping runs are discovery-only and mark all their
classes unknown, including refinements of separately replayed families;
only `replay-manifest.json` records the four promotions. The range artifact
is 645321 bytes, SHA-256
`9fd764855a4c32a1afc161580a3fc9ca3eb5457a0569a1dd1454fd5997787c13`.
At exponent 12 there are 896 R08-residual classes: 615 numerical candidates
and 281 insufficient-modulus cutoffs, all unknown in this discovery artifact.

The R05 corpus is 375 bytes. A standalone initial small run used 0.1141 s
wall, 0.0495 s child CPU and 17152 KiB peak RSS. A full exponent 4–12 campaign
run through the supervisor used 0.1271 s wall, 0.1202 s aggregate child CPU
and 20096 KiB peak child RSS. An independently compiled
Lean replay took 3.528 s wall, 3.518 s CPU and 1767072 KiB peak RSS. These
are historical single observations from the original one-family run, not
measurements of the four-family replay or portable benchmarks. The campaign runs in a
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

The remaining 20 numerical candidates in the modulus-256 replay run,
and the other numerical candidates in the range search, have not been
replayed and remain unknown. Do not increase bounds absent a specific hypothesis, and do not
claim global convergence.

## Residue 255: a targeted obstruction to fixed-depth coverage

For any proposed fixed depth `L`, choose `k = max(8, L + 1)` and
`n = 2^k - 1`. Then `n ≡ 255 (mod 256)`, and R05's
`ascent_no_descent_within (k - 1)` shows that no descent occurs within
`L` accelerated steps. This is a mathematical consequence of the existing
R05 theorem, not a claim that the full residue-255 family never descends.
It explains why a single fixed-depth descent word cannot cover this whole
family. A possible next route is the parameterized R10 macro with `a ≥ 8`,
followed by a new, explicit post-macro descent hypothesis; R10 alone does not
supply that hypothesis. No search bounds were increased for this observation.
