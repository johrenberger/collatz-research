# Convergence frontier

**Status:** Approved and merged - PR #105 (squash commit `515a8d52`,
2026-11-03). This document changes no theorem, no claim level, and no trust
boundary.
**Base commit:** `3f28799` (`main`) - the repository state this document
describes. `3f28799` is the state described, **not** the commit that introduced
this document: the document was introduced by PR #105, whose squash commit is
`515a8d52` and whose parent is `3f28799`.
**Reconciled against `main` at `52e5654` (2026-11-08).** Every section was
re-read against that state. The sections whose claims changed are 1, 2, 3, 5, 7,
8, 10 and 11; sections 4, 6 and 9 were re-read and stand unchanged. The
reducibility measurements in section 4 were taken at `3f28799`, and the
definitions they measure are unchanged at `52e5654`, so they still hold. What
changed is the *reachability* picture: WP-CF-1 (PR #110) and WP-CF-3 (PR #112)
landed the ADR 0009 terminal-value-one tier, which discharges the reachability
premise by evidence tier instead of assuming it. Layer 2' records that; section 3
records what is still missing.

**Reconciled against `main` at `3001c25` (2026-11-23).** Sections 1, 6, 8 and
11 were re-read against that state. R02 (PR #128) and R03 (PR #130) changed
the *shape* of the residual obligation without changing the trust boundary:
R02 made the standard-map boundary explicit, and R03 reduced the remaining
obligation to one strict-descent proposition, `UniversalOddDescent`, which is
still OPEN. Section 1 states the frontier in those terms, section 6 names the
precise formulation of the open mathematics, and section 11 records how each
new claim was checked. The reducibility measurements in section 4 were taken
at `3f28799` on definitions that are unchanged at `3001c25`, so they still
hold.

It states precisely where the formalization stops, separates what is
mechanically closable from what is open mathematics, and proposes the bounded
work packets that close the closable part.

This document does **not** assert global convergence, does not change any entry
in [`docs/theorem-status.md`](theorem-status.md), and does not change the trust
boundary described in [`docs/trust-model.md`](trust-model.md).

---

## 1. The frontier, stated

[`docs/theorem-status.md`](theorem-status.md) records exactly two rows as
unclaimed (lines 84-85):

| Identifier | Status | Lean location | Claim scope |
| --- | --- | --- | --- |
| `Global convergence` | Not started | - | No claim |
| `Nontrivial cycle exclusion` | Not started | - | No claim |

Every other row is `Checked` or one of the `Defined (...)` forms (predicate,
function, structure, or inductive type); no row is `Admitted`. Those two
unclaimed rows are the *stated* frontier. This
document explains what they actually require, and what sits between them and
the current results.

Since R03, that frontier is stated as **one precise strict-descent
proposition**. `UniversalOddDescent` (`DescentToConvergence.lean:96`) is
`∀ n, Odd n → 1 < n → EventuallyDescends n`, where `EventuallyDescends n`
(`DescentToConvergence.lean:78`) is
`∃ k, 0 < k ∧ 0 < trajectory n k ∧ trajectory n k < n`. R03 proves the
reduction from that premise to universal standard convergence by strong
induction (`odd_reaches_one_of_universal_descent`, `:142`, composed with R02
as `universal_standard_convergence_of_universal_odd_descent`, `:168`) and
proves the converse on the odd domain (`eventually_descends_of_reaches_one`,
`:194`). The premise is a `def`, not an `axiom`: it contributes no trusted
assumption, every dependent theorem takes it as an explicit hypothesis, and
**nothing in this repository discharges it**.

## 2. The structural pattern: routing is proven, reachability is assumed -
except at the ADR 0009 tier

Every reachability-flavored theorem in `main` has the same two-layer shape.

**Layer 1 - routing and completeness: proven unconditionally.**

- `coverage_tree_soundness` (`CoverageTree.lean:758`) - for a valid, complete
  tree, every `x > 0` descends to a verified leaf:
  `∃ l, l ∈ t.leaves ∧ verified t l ∧ descend t x = some l`.
- `descend_orbit_complete` (`CoverageTree.lean:889`) - the orbit-aware analogue.
- `orbit_predecessor_reaches_one` (`CoverageTree.lean:193`) - transport: if a
  later orbit state reaches 1, so does the earlier one.

**Layer 2 - reachability: carried as a hypothesis.**

| Theorem | Location | Reachability premise |
| --- | --- | --- |
| `coverage_tree_soundness_full` | `CoverageTree.lean:819` | `hLeaf : ∀ l ∈ t.leaves, verified t l → LeafReachesOne t l` |
| `coverage_tree_soundness_cert` | `CoverageTree.lean:861` | `hCert : ∀ l ∈ t.leaves, verified t l → LeafCertificate t l` |
| `coverage_tree_soundness_orbit_cert` | `CoverageTree.lean:986` | `hCert : ∀ l ∈ t.leaves, verified t l → BoundedOrbitCertificate t l` |
| `coverage_tree_soundness_orbit_cert_bounded` | `Q5Integration.lean:217` | `hCert : ... → BoundedInputOrbitCertificate t l N` |
| `RoutingPartitionCertificate_sound` | `Q5RoutingPartition.lean:318` | `hClaimReachesOne` per registry entry |
| `checkBoundedCertificateTree_sound` | `BoundedInputCertificateTree.lean:117` | same, by delegation |
| `routing_trajectory_reaches_one` | `Q5RoutingPartition.lean:105` | `hAnchor`, `hTrans`, `hLast`, `hClaimReachesOne` |
| `routing_partition_witness_reaches_one` | `Q5RoutingPartition.lean:166` | `hClaimReachesOne` |
| `routing_partition_certificate_slot_reaches_one` | `Q5RoutingPartition.lean:242` | `hClaimReachesOne` |

Outside the ADR 0009 terminal-value-one tier these premises are not discharged
inside the repository. They are *supplied by the caller*.
`docs/lessons-learned-meta.md` section 2.11 states this as the
governing pattern: per-leaf certificate construction is "**external** - supplied
by the caller at certificate construction time (Python oracle, finite-trajectory
checker, manual construction)", and the companion theorem "doesn't prove any new
global Collatz result; it only transports the per-leaf certificate".

**Layer 2' - the ADR 0009 terminal-value-one tier: the premise is discharged,
not assumed.** Two work packets landed on this seam after `3f28799` and changed
what the frontier is:

- **WP-CF-1** (PR #110) - `checkCertWitness_terminal_value_one_reaches_one`
  (`Q5BoundedInputBridge.lean:201`) and its canonical instance
  `checkCertWitness_singleton_one_reaches_one`
  (`Q5BoundedInputBridge.lean:263`): a `checkCertWitness`-accepted witness whose
  claim shape reduces to `y = 1` yields `ReachesOne x` with **no reachability
  hypothesis** and no `native_decide`.
- **WP-CF-3** (PR #112) - the discharge generalises to whole registries and to
  the routing-partition path. `terminal_value_one_claim_obligation`
  (`Q5RoutingPartition.lean:227`) proves
  `∀ entry ∈ registry, ∀ y, entry.claim.Holds y → ReachesOne y` for **any**
  registry whose entries carry `FiniteOrbitClaim.singleton 1` - it holds for any
  such registry, not only the canonical two-leaf fixture.
  `checkTerminalValueOneClaims` (`Q5RoutingPartition.lean:271`) and
  `checkTerminalValueOneClaims_sound` (`Q5RoutingPartition.lean:278`) are the
  data-side registry check and its soundness.
  `routing_partition_certificate_slot_reaches_one_terminal_value_one`
  (`Q5RoutingPartition.lean:303`) and
  `RoutingPartitionCertificate_sound_terminal_value_one`
  (`Q5RoutingPartition.lean:346`) are the global routing-partition forms, in
  which the general reachability hypothesis is **replaced** by the claim-shape
  hypothesis rather than assumed.
  `per_leaf_available_bounded_of_check_terminal_value_one`
  (`BoundedInputCertificateTree.lean:417`) is the per-leaf form and
  `twoLeafRoutingPartition_sound_terminal_value_one`
  (`Q5Stage4Tests.lean:434`) its concrete-tree instance.

**Consequence.** The formalization proves *routing* and proves *transport*. For
a claim whose terminal value is not 1 it still does not prove *reachability for
any general input*: that premise remains a hypothesis supplied by the caller. At
the ADR 0009 terminal-value-one tier the premise is instead **discharged by
checked evidence**, and that discharge is not fixture-local - it holds for any
registry of terminal-value-one claims:

- `twoLeafRoutingPartition_claim_reaches_one` (`Q5Stage4Tests.lean:257`) - the
  canonical fixture instance: both registry entries carry
  `FiniteOrbitClaim.singleton 1`, whose `Holds` reduces to `y = 1`, and
  `ReachesOne 1` is witnessed by `k := 0` (`accelerated_orbit_zero 1`).
- `twoLeafRoutingPartition_reaches_one_two` (`Q5Stage4Tests.lean:386`) -
  `ReachesOne 2` from the even witness `[2, 7, 11, 17, 13, 5, 1]`.

That is the frontier in one sentence: **the repository can check that a
trajectory is an `acceleratedStep` chain and route it to a leaf; at the ADR 0009
terminal-value-one tier it can also check that the chain reaches 1, for any
registry of terminal-value-one claims; for every other terminal value it still
cannot.**

## 3. What is missing: a Lean-side verifier soundness theorem outside the ADR
0009 tier

`docs/lessons-learned-meta.md` section 3.1 prescribes the architecture:

> Python search/generator → serialized proof artifact → small Lean verifier →
> verifier soundness theorem → `BoundedOrbitCertificate` → existing companion theorem

The first, second and fifth stages exist, and a **verifier soundness theorem
now exists at the ADR 0009 terminal-value-one tier** - the tier theorems listed
in Layer 2'. What does **not** exist is a verifier soundness theorem for a
claim whose terminal value is not 1. Verified: `git grep -E
'checkTrajectory|verifier_sound|checkReachability'` over `Lean/` returns nothing,
and the `FiniteOrbitClaim` docstring (`CoverageTree.lean:455-468`) records that
shapes not reducing to `y = 1` carry no unconditional reachability witness under
this tier.

What exists on the Lean side today:

- a **parser** - `BoundedInputCertificateParser.lean`, hand-rolled, kernel-clean,
  root-imported (PR #104).
- **Boolean checkers** - `checkCertWitness`
  (`BoundedInputCertificateData.lean:248`), `checkBoundedCertificate` (`:273`),
  `checkRoutingPartitionCertificate` (`:407`), `checkBoundedCertificateTree`
  (`BoundedInputCertificateTree.lean:97`).
- **decomposition lemmas** - `checkCertWitness_decompose`
  (`Q5Integration.lean:453`) rewrites the checker into `anchorOk ∧ leafMatchOk ∧
  routingOk ∧ terminalClaimOk ∧ transitionOk`; `transitionOk_implies_step` and
  `transitionOk_implies_step_forall` (`Q5BoundedInputBridge.lean:114`, `:160`)
  turn the transition fold into a per-index `acceleratedStep` equation;
  `trajectory_index` (`Q5Integration.lean:570`) and
  `trajectory_anchor_orbit_step` (`Q5Stage4Subproofs.lean:274`) index the
  trajectory against the orbit; `terminal_claim_transport`
  (`Q5Integration.lean:650`) carries the terminal claim onto the orbit.

What is missing is the final step **outside the terminal-value-one tier**:
**from "this trajectory is a valid `acceleratedStep` chain out of `x`" to
"`x` reaches 1"** for a claim whose terminal value is not 1.

## 4. The decisive measurement: which evidence can be kernel-checked

The gap above is not a single missing lemma. Its shape is determined by what
the Lean kernel can actually reduce, so that was measured directly against the
pinned toolchain (Lean 4.33.0, `lean-toolchain`). Each row below was compiled
as a standalone file with `lake env lean`; the reported result is the compiler
exit code.

| Proposition | Tactic | Result |
| --- | --- | --- |
| `accelerated_orbit 2 1 = 7` | `rfl` | **FAILED** - not reducible |
| `accelerated_orbit 2 1 = 7` | `decide` | **FAILED** - reduction got stuck at the `Decidable` instance |
| `accelerated_orbit 2 1 = 7` | `native_decide` | **PROVED** - compiler-evaluated |
| `accelerated_orbit 2 6 = 1` | `rfl` | **FAILED** |
| `accelerated_orbit 2 6 = 1` | `native_decide` | **PROVED** |
| `Nat.factorization 7 2 = 0` | `decide` | **FAILED** |
| `twoAdicValuation 7 = 0` | `rfl` | **FAILED** |
| `twoAdicValuation 7 = 0` | `simp [twoAdicValuation, Nat.factorization]` | **PROVED** - kernel-checked |
| `ReachesOne 1` (`⟨0, accelerated_orbit_zero 1⟩`) | direct term | **PROVED** - kernel-checked |
| `accelerated_orbit 2 1 = 7` | `rw` + `simp` + `norm_num` | **FAILED** - unsolved goals |

This is the repo's own known limitation, recorded in
`docs/lessons-learned-meta.md` section 3.5: `acceleratedStep` routes through
`twoAdicValuation` → `Nat.factorization`, which is "opaque to kernel
reduction". The measurement above pins the consequence precisely.

**The frontier is therefore a tier boundary, not a single missing lemma:**

- `ReachesOne 1` and any reachability whose witness is `k := 0` **is**
  kernel-checkable. So is a claim whose terminal value is 1.
- A reachability witness at `k ≥ 1` was **not** kernel-reducible by the
  direct reductions measured above, and not provable by `decide` or by
  `rw`/`simp`/`norm_num` in the direct form. That is the measured
  fact, and it is narrower than "no kernel proof is available": those
  reductions failed **on that implementation and on that toolchain**. A
  different representation with a proved equivalence — for example a generic
  uniqueness-of-valuation lemma that establishes `acceleratedStep n = m` from
  `3*n + 1 = 2^k*m` — is not excluded by this measurement. Until such a
  representation is built and checked, the orbit equation at `k ≥ 1` is
  obtainable only via `native_decide`, which the repository already flags as
  "compiler-evaluated ... rests on the core native-decide axiom, **not
  kernel-checked**" (`docs/lessons-learned-meta.md` section 3.5, and
  `BoundedInputCertificateParserTests.lean:19-21`).

So the composition *from an accepted trajectory to `ReachesOne x`* is
kernel-checkable in exactly the case the two-leaf fixture already covers
(terminal value 1), and for every other terminal value it requires accepting
compiler-evaluated evidence for the orbit equation. That is a trust-boundary
question about evidence, not a proof-effort question, and it is the substantive
content of this frontier.

**One distinction this section does not make, and ADR 0013 now does.** A
result whose *reachability conclusion* is derived symbolically can still rest
on compiler-evaluated evidence elsewhere in its transitive dependencies. The
generic tier theorems are kernel-clean: measured with `#print axioms`, they
depend on `propext`, `Classical.choice`, and `Quot.sound` only. The concrete
two-leaf instances do not: they depend on the fixture
`twoLeafRoutingPartition`, whose own well-formedness fields are discharged by
`native_decide`, so they inherit that dependency even where their proof body
is kernel-only. The trusted base of every exported reachability result is now
recorded per result in `docs/theorem-axiom-manifest.json` and gated by
`scripts/check_theorem_axioms.py` (decision record:
`docs/adr/0013-transitive-axiom-tiers.md`).

## 5. The claim shape decides what is closable

The reachability obligation is carried by `claim_reaches_one` in the
certificate structures (`CoverageTree.lean:639` for `LeafCertificate`,
`CoverageTree.lean:700` for `BoundedOrbitCertificate`,
`Q5Integration.lean:181` for `BoundedInputOrbitCertificate`). Its difficulty
is decided by the claim's shape, because `ReachesOne n` is the unbounded
existential `∃ k, accelerated_orbit n k = 1`
(`CoverageTree.lean:170`) and has **no** `Decidable` instance.

| Claim shape | `Holds` | Obligation | Closable? |
| --- | --- | --- | --- |
| `.empty` | `False` (`:490`) | vacuous | yes, trivially and kernel-checkably |
| `.singleton 1` | `y = 1` | `ReachesOne 1` | yes, kernel-checkably: `⟨0, accelerated_orbit_zero 1⟩` |
| `.singleton n`, `n ≠ 1` | `y = n` | `ReachesOne n` at some `k ≥ 1` | only with compiler-evaluated evidence, or a hand-proved orbit equation |
| `.bounded K` | `y ≤ K` | `∀ y ≤ K, ReachesOne y` | as above, per `y`; each `y ≠ 1` inherits the same issue |
| `.interval period lo hi` | `lo ≤ y % period ∧ y % period ≤ hi` | reachability of an **infinite** residue class | **no** - finitely many witnesses cannot discharge it |

Two structural facts make this the right seam to work along:

1. **`FiniteOrbitClaim` already excludes `.interval` by construction**
   (`CoverageTree.lean:471`; its docstring at `:449-452` records that `FiniteOrbitClaim` and
   `LeafClaim` "are independent - `FiniteOrbitClaim` excludes `.interval` by
   construction; `LeafClaim` retains `.interval` for residue-only routing").
   The repository has already drawn the tractable/open boundary in its types.
2. **`LeafClaim`'s `.interval` obligation is acknowledged as unfunded**:
   `CoverageTree.lean:353` records that "No `routed_implies_claim` proof exists
   for any claim shape yet - the structural `descend t x = some l → claim.Holds x`
   obligation requires an alignment invariant that is not yet formalized".
   NT-5 decision 4 records that state as the disposition rather than an open
   question (ADR 0012): the shape is retained, and no `.interval` obligation
   is funded.

The open mathematics is therefore concentrated in exactly one shape.

## 6. Where the open mathematics actually is

Two things are genuinely open, and neither is a work item this project can
schedule:

1. **Global convergence** - `∀ x > 0, ReachesOne x` on the accelerated map.
   This is the Collatz conjecture. `README.md` states the project "does **not**
   claim a proof of the Collatz conjecture"; `docs/mathematical-model.md`
   states it "asserts no global convergence result".
   R03 fixed the *statement* of this obligation without discharging it: on the
   odd domain universal strict descent is **equivalent** to universal
   convergence (`eventually_descends_of_reaches_one` for the converse,
   `odd_reaches_one_of_universal_descent` for the forward direction), and R02
   transports the result to the standard map
   (`universal_standard_convergence_of_universal_odd_descent`). The residual
   obligation is therefore exactly the classical statement written as a strict
   descent, `UniversalOddDescent` - **OPEN**, and assumed by no certificate.
2. **Nontrivial cycle exclusion** - excluding cycles other than the trivial one.

A third item is a claim shape whose obligation is restricted but still
infinite, and it is unfunded: the `.interval` claim shape (section 5). NT-5
decision 4 records that state explicitly rather than leaving it implicit: the
shape is retained, no `.interval` obligation is funded, and removing the
constructor is not proposed
([ADR 0012](adr/0012-record-interval-claim-as-unfunded.md)). For a well-formed
interval the obligation is `∀ x, claim.Holds x → ReachesOne x` over a non-empty
infinite residue class, so no finite set of witnesses discharges it. A single
concrete *input* is a different proposition - `ReachesOne x` for one `x` is an
existential over `k` - but a concrete residue-*class* claim stays universally
quantified over infinitely many inputs. That is why no `.interval` obligation is
funded in this repository, and why the shape belongs on the open side of the
seam rather than in a work packet.

## 7. Admitted-sorry ledger, and one finding that changes the plan

[`docs/lean-sorry-budget.json`](lean-sorry-budget.json) records an exact
per-file baseline of admitted *declarations* (schema 3: counted from Lean's own
`hasSorry` diagnostics, plus lexical `axiom`/`opaque`; three holes inside one
declaration count as one). Current state:

| File | Baseline | Admitted declaration |
| --- | --- | --- |
| _(none)_ | 0 | The release-relevant Lean modules currently carry **no** admitted declarations. |

The **legacy v1.0 descent-certificate path**
(`Certificate.lean` / `Importer.lean`) is retired (decision 3, taken 2026-11-07):
the current Q5 routing-partition architecture bypasses it, and
`check_certificate_sound` depended on a SHA-256 digest whose Lean module
(`Digest.lean`) **does not exist in `main`**; only the Python side computes it
(`python/collatz_research/canonical.py`). The **proven** witness infrastructure
the retired files carried is not discarded but relocated to
`Lean/CollatzResearch/DescentWitness.lean` (`DescentWitness`,
`DescentWitness.Valid`, and its `ends_at` / `strict_descent` / `start_pos_odd` /
`trajectory_odd` lemmas).

The last remaining admission, `coverage_tree_soundness_orbit`, is also gone
(decision 2, taken 2026-11-07): its conclusion `SatOrbit` had no consumer,
and its documented route to establishing it was refuted rather than merely
open (section 7.1).

### 7.1 The documented promotion path for `coverage_tree_soundness_orbit` is refutable

Its docstring - read at `3f28799`, where the theorem still existed
(`CoverageTree.lean:839` at that commit; the theorem was deleted by ADR 0011,
see below) - names two promotion blockers, the first being "A formal proof of
`OrbitAlignedTree t` from the existing `ValidTree t ∧ IsComplete t` hypotheses -
currently `OrbitAlignedTree` is taken as an explicit hypothesis, and the
implication `ValidTree ∧ IsComplete → OrbitAligned` is open."

On the current definitions that implication is **false**, not open:

- `OrbitAlignedAux.leafA` (`:709`) requires `WellFormed l`, and
  `WellFormed` for a leaf (`:308`) is `False` whenever `leanInterval l`
  (`:272`) fails to parse, and otherwise requires
  `period > 0 ∧ lo ≤ hi ∧ hi < period`.
- `IsCompleteAux.leafC` (`:721`) requires only `verified t l`, and
  `verified` (`:266`) requires merely
  `l ∈ t.leaves ∧ l.leafProperty ≠ "" ∧ l.leafId ≠ ""`.
- `ValidNode` (`:83`) makes every leaf valid unconditionally.

A tree whose single leaf has `leafProperty = "garbage"` therefore satisfies
`ValidTree` and `IsComplete` (the string is non-empty, so `verified` holds;
`leanInterval` returns `none`, so `WellFormed` is `False`), yet fails
`OrbitAlignedTree`. So blocker (1) cannot be closed as written; it needs a
**decision**, not proof effort. Blocker (2) - Mathlib `Nat.factorization` plus
`omega` residue-bounds arithmetic for the `SatOrbit` witness - remains
arithmetic work.

Note also that `coverage_tree_soundness_orbit` concludes `SatOrbit t x l`
(residue-interval membership, `:329`) whereas the checked
`coverage_tree_soundness_orbit_cert` concludes `OrbitLeafReachesOne t l`; they
are **not** interchangeable, and `coverage_tree_soundness_orbit` is referenced by
no other theorem in `main`. The theorem has since been removed (decision 2;
see [ADR 0011](adr/0011-remove-coverage-tree-soundness-orbit.md)).

### 7.2 The budget gate is bidirectional

`scripts/check_sorry_budget.py` rejects a count *below* the recorded baseline
as well as above it. Closing any admission therefore requires lowering the
recorded number in the same change - and the current baseline is exact, so a
change that closes one declaration and forgets the JSON fails CI.

## 8. Work packets

Plan in the controller's `plan:` form. Every packet below is bounded and
kernel-checkable, and none weakens the trust boundary: Python stays an untrusted
producer, and the Lean verifier plus its soundness theorem are the only bridge
into the trusted computing base (per `docs/trust-model.md` and META section 3.5).

Note the constraint from section 4: a packet may only claim a *kernel-checked*
result if every orbit equation it relies on reduces in the kernel. In practice
that means the terminal value is 1 (witness `k := 0`). WP-CF-2 is where that
constraint becomes a maintainer decision rather than an engineering step.

**Status (as of `3001c25`).** R02 (PR #128) and R03 (PR #130) landed after the
packets below were written; neither adds a work packet here, because both are
conditional on an obligation that section 6 keeps open. The packet status
below is otherwise unchanged.

**Status (as of `52e5654`).** WP-CF-1 landed in PR #110 (commit `5854029`); the
WP-CF-2 decision was taken on 2026-11-04 (ADR 0009, PR #107) and recorded in
PR #108; WP-CF-3 landed in PR #112 (commit `79c2550`). WP-CF-4 and WP-CF-5 are
decisions rather than engineering work: they were taken on 2026-11-07 (ADR 0011
and ADR 0010) and are recorded in section 9.

**Closing the critical path closes the bounded terminal-value-one tier, not this
document's open mathematics.** The two unclaimed rows in section 1 and the
`.interval` shape in section 6 remain open, and the tier boundary measured in
section 4 stands: for a claim whose terminal value is not 1, the orbit equation is
did not reduce in the kernel by the reductions measured on that implementation and toolchain (ADR 0013 records what that measurement does and does not establish).

```yaml
plan:
  mathematical_goal: "Derive ReachesOne from certificate-shaped data rather than assuming it, for the claim shapes whose reachability is kernel-checkable."
  computational_evidence_goal: "An untrusted producer emits trajectory witnesses; Lean kernel-checks the step relations and the terminal reachability."
  formalization_goal: "A verifier soundness theorem checkTrajectory_sound : checkTrajectory x claim w = true -> ReachesOne x, proved without native_decide in the terminal-is-1 case."

  work_packets:
    - id: "WP-CF-1"
      objective: "Prove the terminal-is-1 instance: from a checkCertWitness-accepted trajectory whose terminal value is 1, conclude ReachesOne x, using checkCertWitness_decompose, transitionOk_implies_step_forall, trajectory_index and terminal_claim_transport, with no reachability hypothesis and no native_decide. Two witnesses are distinct here: the SOURCE's orbit equality is established at the certificate's witness index (length - 1) by rewriting, never by evaluating the orbit, while the CLAIMED terminal value 1 has its own zero-step reachability witness ReachesOne 1 at k := 0 (accelerated_orbit_zero 1)."
      type: proof
      dependencies: []
      allowed_files:
        - "Lean/CollatzResearch/Q5Integration.lean"
        - "Lean/CollatzResearch/Q5BoundedInputBridge.lean"
        - "Lean/CollatzResearch/CoverageTree.lean"
      validation:
        - "GitHub Lean CI green on the PR head"
        - "No new admitted declaration; admission budget unchanged"
        - "Regression: the new theorem is stated and used by a downstream example"
      risk: low
      trust_boundary_change: false

    - id: "WP-CF-2"
      objective: "Decide the evidence tier for reachability witnesses at k >= 1. The orbit equation is not kernel-reducible (measured: rfl fails, decide fails, native_decide works), so either (a) restrict the certificate contract to claims whose terminal value is 1 and keep every result kernel-checked, (b) accept native_decide for the orbit equation and state explicitly that this evidence is compiler-evaluated and rests on the native-decide axiom, or (c) hand-prove the specific orbit equations with Mathlib lemmas per instance. Record the chosen tier in docs/trust-model.md and in the module docstrings that rely on it."
      type: proof
      dependencies: ["WP-CF-1"]
      allowed_files:
        - "Lean/CollatzResearch/CoverageTree.lean"
        - "docs/trust-model.md"
        - "docs/lessons-learned-meta.md"
      validation:
        - "GitHub Lean CI green on the PR head"
        - "Admission budget unchanged"
        - "Regression covering .empty, .singleton 1, .singleton n (n != 1), .bounded K, and .interval excluded by construction"
        - "Every claim in the affected module docstrings states which tier its evidence uses"
      risk: medium
      trust_boundary_change: true

    - id: "WP-CF-3"
      objective: "Close the composition end: derive per-leaf availability for one concrete generated tree, so that hClaimReachesOne is discharged by checked evidence rather than assumed."
      type: proof
      dependencies: ["WP-CF-2"]
      allowed_files:
        - "Lean/CollatzResearch/BoundedInputCertificateTree.lean"
        - "Lean/CollatzResearch/Q5RoutingPartition.lean"
      validation:
        - "GitHub Lean CI green on the PR head"
        - "Admission budget unchanged"
        - "docs/theorem-status.md updated in the same change if a declaration's status changes"
      risk: medium
      trust_boundary_change: false

    - id: "WP-CF-4"
      objective: "Decide the disposition of coverage_tree_soundness_orbit: delete it (no dependent theorem in main), or redefine the alignment predicate, or add a well-formedness hypothesis. Document the decision and, if deleted, lower the CoverageTree.lean admission baseline from 1 to 0 in the same change."
      type: proof
      dependencies: []
      allowed_files:
        - "Lean/CollatzResearch/CoverageTree.lean"
        - "docs/lean-sorry-budget.json"
        - "docs/theorem-status.md"
      validation:
        - "GitHub Lean CI green on the PR head"
        - "Admission budget baseline lowered in the same change"
      risk: medium
      trust_boundary_change: false

    - id: "WP-CF-5"
      objective: "Decide the disposition of the legacy v1.0 path (Importer.lean parseV1Record / parseJsonl, Certificate.lean check_certificate_sound): retire it as superseded by the Q5 routing-partition architecture, or complete it including a Lean SHA-256 module, which does not exist in main today."
      type: proof
      dependencies: []
      allowed_files:
        - "Lean/CollatzResearch/Importer.lean"
        - "Lean/CollatzResearch/Certificate.lean"
        - "docs/lean-sorry-budget.json"
      validation:
        - "GitHub Lean CI green on the PR head"
        - "Admission budget baseline lowered in the same change if admissions are closed"
      risk: high
      trust_boundary_change: true

  critical_path: ["WP-CF-1", "WP-CF-2", "WP-CF-3"]

  expected_checkpoints:
    - "WP-CF-1: a Checked theorem turning an accepted trajectory into ReachesOne, with no reachability hypothesis and no native_decide"
    - "WP-CF-2: a recorded evidence-tier decision, reflected in the trust model and in the docstrings that depend on it"
    - "WP-CF-3: per-leaf availability for one concrete tree, with the companion theorem's hypothesis discharged rather than assumed"

  known_design_decisions:
    - "WP-CF-1: LANDED 2026-11-07 (PR #110, commit 5854029) - the terminal-value-1 instance: a checkCertWitness-accepted trajectory whose terminal value is 1 yields ReachesOne x with no reachability hypothesis and no native_decide"
    - "WP-CF-3: LANDED 2026-11-07 (PR #112, commit 79c2550) - the routing-partition reachability obligation is discharged by evidence tier: terminal_value_one_claim_obligation holds for ANY registry of terminal-value-one claims, and RoutingPartitionCertificate_sound_terminal_value_one replaces the general reachability hypothesis with the claim-shape hypothesis"
    - "WP-CF-2: DECIDED 2026-11-04 (ADR 0009) - the evidence tier for reachability witnesses at k >= 1 is kernel-checkable, restricted to claims whose terminal value is 1; no reachability theorem evaluates an orbit equation, and native_decide stays admissible for data-side obligations only"
    - "WP-CF-4: DECIDED 2026-11-07 (ADR 0011) - coverage_tree_soundness_orbit is deleted: its conclusion SatOrbit has no consumer and its documented promotion path is refuted on current definitions; the checked companion coverage_tree_soundness_orbit_cert (OrbitLeafReachesOne) is unaffected"
    - "WP-CF-5: DECIDED 2026-11-07 (ADR 0010) - the legacy v1.0 Lean descent-certificate path is retired; the proven witness infrastructure it carried (DescentWitness, DescentWitness.Valid and its ends_at/strict_descent/start_pos_odd/trajectory_odd lemmas) is relocated to Lean/CollatzResearch/DescentWitness.lean rather than deleted, so no proven descent lemma is lost"
    - "NT-5 decision 4: DECIDED 2026-11-08 (ADR 0012) - the .interval claim shape is left unused and recorded as unfunded: the constructor stays in LeafClaim for legacy 2:1-1 property decoding, but no well-formed .interval obligation is funded and the trust model states that no reachability witness is admissible for it"
```

## 9. Decisions for the maintainer

**All four decisions are now made.** Merging this specification
approved the document; it did not resolve any of the questions below. A work
packet that depends on an open decision must not begin until that decision is
made. Decision 1 (the evidence tier for reachability witnesses) was taken on
2026-11-04 and is recorded in
[ADR 0009](adr/0009-reachability-evidence-tier.md): the tier is kernel-checkable,
restricted to claims whose terminal value is 1, and no reachability theorem
evaluates an orbit equation. That decision unblocks WP-CF-2 and, through it,
WP-CF-3. Decision 3 (the legacy v1.0 path) was taken on 2026-11-07 and is recorded in
[ADR 0010](adr/0010-legacy-v1-descent-certificate-path.md): the Lean v1.0
bridge is retired, and the **proven** witness infrastructure it carried is
relocated to `Lean/CollatzResearch/DescentWitness.lean` rather than deleted.
Decision 4 (the `.interval` claim shape) was taken on 2026-11-08 and is recorded in
[ADR 0012](adr/0012-record-interval-claim-as-unfunded.md): the shape is retained
but **not funded**, and the trust model says so. It has no work packet: the
frontier places the `.interval` shape on the open side of the seam (section 6).

These are architectural or mathematical choices, so per the repository's own
review-gate rules they are maintainer decisions rather than autonomous scope:

1. **Evidence tier for reachability witnesses** (WP-CF-2) - the substantive
   question. **DECIDED 2026-11-04 - see
   [ADR 0009](adr/0009-reachability-evidence-tier.md).** The tier is
   kernel-checkable, restricted to claims whose terminal value is 1; no
   reachability theorem evaluates an orbit equation; `native_decide` remains
   admissible for data-side obligations only, unchanged.
2. **`coverage_tree_soundness_orbit`** (WP-CF-4) - the documented route to
   closing its `sorry` does not hold (section 7.1). Delete, redefine, or add a
   hypothesis? **DECIDED 2026-11-07 - delete.** See
   [ADR 0011](adr/0011-remove-coverage-tree-soundness-orbit.md).
3. **The legacy v1.0 path** (WP-CF-5) - retire `Importer.lean` /
   `Certificate.lean` as superseded, or complete them (which requires a Lean
   SHA-256 module that does not exist)? **DECIDED 2026-11-07 - retire, with the
   proven witness infrastructure RELOCATED to
   `Lean/CollatzResearch/DescentWitness.lean` rather than deleted.** See
   [ADR 0010](adr/0010-legacy-v1-descent-certificate-path.md).
4. **`.interval` claims** - fund them per instance, or leave the claim type
   unused, as `FiniteOrbitClaim` already excludes it? **DECIDED 2026-11-08 -
   leave unused and record it.** See
   [ADR 0012](adr/0012-record-interval-claim-as-unfunded.md).

Decision briefs for decisions 2, 3 and 4 - the evidence, the options, and a
recommendation for each - are in
[docs/nt5-open-decision-briefs.md](nt5-open-decision-briefs.md). Each section now
records its outcome: decision 2 in
[ADR 0011](adr/0011-remove-coverage-tree-soundness-orbit.md), decision 3 in
[ADR 0010](adr/0010-legacy-v1-descent-certificate-path.md), and decision 4 in
[ADR 0012](adr/0012-record-interval-claim-as-unfunded.md). The briefs are kept as
the record of what each call was made against.

## 10. Non-goals

- Asserting global convergence or nontrivial cycle exclusion.
- Promoting any entry of `docs/theorem-status.md` beyond what the evidence
  supports.
- Weakening the trust boundary so a Python-supplied witness counts as proof
  without a kernel-checked soundness theorem.
- Adding a Lean `Decidable` instance for `ReachesOne`; it is unbounded.
- Claiming the unconditional form of any companion theorem.
- Claiming that closing the WP-CF critical path completes the Q5 arc, or
  discharges reachability for any claim whose terminal value is not 1.

## 11. How each claim above was checked

Structural claims were read from `main` at `3f28799` and re-read against `main` at
`52e5654` on 2026-11-08, and the sections touched by R02 and R03 were re-read
against `main` at `3001c25` on 2026-11-23; no claim rests on prose alone. The
reducibility claims in
section 4 were measured by compiling one standalone file per proposition with
`lake env lean` against the pinned toolchain and recording the compiler exit code.
toolchain and recording the compiler exit code. Those probe files were written
outside the repository checkout, so the working tree is unmodified; the
repository's own rule that Lean CI is the sole validation gate is unaffected, and
every claim in this document is a statement about `main` as it stands, not a
validation of a change.

| Claim | How verified |
| --- | --- |
| two unclaimed rows | `git show origin/main:docs/theorem-status.md` lines 84-85 |
| the R03 reduction and its converse | `git show origin/main:Lean/CollatzResearch/DescentToConvergence.lean` (`:78`, `:96`, `:114`, `:142`, `:168`, `:194`); each dependent theorem takes the premise as an explicit hypothesis (`H : UniversalOddDescent`) |
| `UniversalOddDescent` is not an assumed axiom | `git grep -n 'UniversalOddDescent' origin/main -- Lean/`; it occurs only as a `def` and as an explicit hypothesis - never as an `axiom`/`opaque` declaration, and never in a certificate or default field |
| the R03 results rest on the approved axiom set only | `#print axioms` on the six R03 declarations -> `[propext, Classical.choice, Quot.sound]`; recorded in `docs/theorem-axiom-manifest.json` as `conditional_generic_theorem` (the two predicates `kernel_proof`) |
| routing proven, reachability assumed outside the tier | `git show` of each theorem statement; `git grep` for `hLeaf`, `hCert`, `hClaimReachesOne` |
| the tier discharge holds for any registry of terminal-value-one claims | enumeration of every `*-reaches_one` / `ReachesOne*` declaration in `Lean/` with its premises, read at `52e5654` |
| claim shapes and their obligations | `CoverageTree.lean:368`, `:378`, `:471`, `:490` |
| `FiniteOrbitClaim` excludes `.interval` | `CoverageTree.lean:449-452` docstring and `:471-475` constructor set |
| no `routed_implies_claim` proof | `CoverageTree.lean:353` |
| verifier soundness theorem absent outside the tier | `git grep -E 'checkTrajectory|verifier_sound|checkReachability'` over `Lean/` (no hits); the tier theorems are listed in Layer 2' |
| reducibility results in section 4 | one standalone file per proposition, compiled with `lake env lean`, exit code recorded |
| admitted-declaration inventory | `docs/lean-sorry-budget.json` (schema 3) plus `git show` of each `sorry` site |
| budget gate is bidirectional | `scripts/check_sorry_budget.py` comparison loop |
| `ValidTree ∧ IsComplete` does not imply `OrbitAlignedTree` | `CoverageTree.lean:83`, `:266`, `:272`, `:308`, `:709`, `:721` |
| `Digest.lean` absent | `git ls-tree` over `Lean/` |
| `coverage_tree_soundness_orbit` has no dependent theorem | `git grep` over `Lean/`; the theorem itself was deleted by ADR 0011 |

### STORY-005: standard and residual equivalences

`universalStandardConvergence_iff_universalOddDescent` proves that every
positive standard orbit reaches one iff `UniversalOddDescent` holds. Its
reverse bridge uses a least standard hit and accounts for the complete odd
accelerated step before inducting on the remaining standard time.
`universalOddDescent_iff_residualDescent` reduces the same open obligation to
odd inputs greater than one excluding 1 mod 4, 19 mod 32, and 3, 7, 11, 43
mod 256. There are 52 remaining residue classes modulo 256. Neither theorem
proves convergence or the residual obligation. The singleton family cover is
a restatement assuming universal descent, not a proof of it.

The converse rests on three new results in `StandardMapBridge.lean`.
`standard_first_hit` gives a standard reaching witness a least hitting
time and reports that no earlier time hits one; it is kernel-clean and
depends on no axioms at all. `standard_no_early_hit` shows that on the odd
domain the intervening halving steps cannot reach one, which is the
hypothesis that the first standard hit cannot precede the next odd state at
a nonterminal odd start. `accelerated_reaches_one_of_standard` combines the
two by strong induction on the remaining standard time.

The oddness hypothesis is essential and is exercised by countertest: the
standard map halves an even input, while the accelerated map is the odd part
of `3n + 1`, so at two the standard map sends two to one in one step and the
accelerated map sends two to seven. Four boundary traces cover the induction
boundary — hitting time zero at one, the smallest odd hitting time at five, the
least-versus-later hit at three (seven is the least hit, ten is a later one,
because the standard map does not fix one), and the even-input domain
separation.

The axiom manifest records all six new exported results. `standard_first_hit`
is the only one whose trusted base is empty; the other five rest on
`propext`, `Classical.choice`, and `Quot.sound`.
