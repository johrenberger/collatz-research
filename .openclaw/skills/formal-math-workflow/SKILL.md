---
name: formal-math-workflow
description: "Route bounded Lean/Python work packets on collatz-research through discovery, validation, finite budgets, and independent review."
---

# Formal Math Engineering Controller

Use for a bounded Lean proof, Python certificate tool, or Lean/Python bridge
work packet in `johrenberger/collatz-research`. Do not use it for ordinary
documentation or repository-administration work.

## Verify runtime capabilities before dispatch

Before entering the formal state machine, identify the installed runtime and
verify that it can route effect-labeled requests with scoped tools and typed
results, enforce per-leaf and aggregate story bounds, and read and recover
durable typed working state. Check the implementation and its available
validation evidence for the installed version. A skill description, SQL
schema, or declared budget describes a contract; it does not establish that
the runtime enforces it.

This checkout contains `scripts/agent_lifecycle.py` for per-turn limits and
review handoffs, and `scripts/dispatch_codex_pr_review.py` for the standalone
PR review protocol. Those capabilities are narrower than this controller's
contract. The checkout does not supply the general effect dispatcher, the
composite story budget checker, or the durable formal-math working-state API.
An installation can supply those components separately if their capabilities
are verified.

At each dispatch, confirm the required capability is available and the leaf
fits its approved bounds. Before yielding on a wait, also verify that the
runtime can persist the handle and deliver the required completion event.
On resume, recover the checkpoint and recheck the capabilities and remaining
bounds relevant to the next action.

If a required capability is missing or cannot be verified, enter
`HUMAN_GATE` before the affected operation. Report the story or packet,
blocked action, missing capability, evidence checked, and last verified
checkpoint if one exists. Use the current session for this handoff if durable
state is unavailable. Read-only inspection to establish capability status is
allowed. Do not bypass the dispatcher with inline execution, start repair or
delivery, or claim a budget, checkpoint, watcher, or review was enforced
without evidence. Resume when the required capabilities are verified. A
separately requested standalone PR review follows its own repository protocol.

## Availability gate (fail closed)

The persisted working-state API, effect dispatcher, and composite-budget
checker described by the companion skills are not implemented in this
repository. Their SQL and pseudocode are specifications, not runnable APIs.
Consequently this controller cannot currently provide its required checkpoint,
recovery, dispatch, or budget-enforcement guarantees. Do not start or resume a
story under this workflow, claim those guarantees, or substitute transcript
memory for persisted state. Report the missing runtime as a blocker. Resume
only after an executable implementation, including a separately supplied one,
and its recovery and enforcement tests have been independently reviewed and
verified for the installed version.
This gate does not prohibit separately authorized work outside this workflow.

## Separately authorized manual fallback

This is a distinct, human-supervised process, not an invocation, resumption,
or implementation of the formal-math controller. The availability gate above
remains fail-closed. The fallback applies only when the owner explicitly authorizes this
fallback for a named story and accepts its limitations. The fallback itself
must be reviewed and merged before it is used. It does not waive repository
review policies or the maintainer's merge authority.

Before edits, record the owner authorization, story, scope, permitted files,
base commit, clean worktree status, finite token and active-time limits, review
round and repair limits, and a stop/escalation condition in a durable handoff.
Record actual usage where available; if it cannot be measured reliably,
disclose that limitation and stop before the declared limit might be exceeded.
Do not silently increase a limit. Stop and ask the owner if the limit is reached,
state is uncertain, scope changes, or an architectural/trust-boundary decision
is required. Reconcile the handoff with git and evidence before resuming; if
it cannot be reconciled, stop. A handoff is not a controller checkpoint.

Preserve the story's exact claim and validation requirements. No new admissions
or unapproved trust-boundary changes; record commands, results, proof dependencies,
base and exact final head. For consequential formal changes require separate
mathematical and formal verification reviews, each independent of the implementer
and blind to the other's initial verdict, under the applicable repository review
protocol. Record role, review evidence and exact head. A new head invalidates
prior approvals. Missing or conflicting reviews, unresolved P0/P1 findings,
failed or missing required CI, or unverified required review provenance block
readiness; escalate rather than represent an unavailable guarantee as satisfied.
Only the maintainer may merge; no automatic merge.

This manual process does not automatically enforce budgets, tool isolation,
review provenance, or recovery. Separate session identifiers alone do not
prove authenticated independence; see issues #161 and #162. Do not claim
controller dispatch, durable typed checkpoints, runtime attestations, or
budget enforcement. Record which checks were performed and their limitations.
This fallback does not resolve #160, #161 or #162.

## Load only what the current state needs

At every state entry, read the story's record through the verified working-state
API. Consult `formal-math-working-state` when you need the schema or recovery
contract. Load only the companion listed for the current state.

| State | Required companion |
|---|---|
| DISCOVERY | `formal-math-discovery` |
| PLAN | `formal-math-plan`, then `formal-math-bounds` |
| BASELINE | `formal-math-baseline` |
| IMPLEMENT | `formal-math-implement` |
| VALIDATE | `formal-math-validate` |
| validation failure | `formal-math-classify-failure`, then `formal-math-budget-check` |
| restore or escalation | `formal-math-restore-green`, `formal-math-diagnostic`, or `formal-math-codex-escalate` |
| DELIVER | no additional companion; use the delivery transition below |
| PR_REVIEW | `formal-math-pr-review` |

Once preflight passes, every workflow primitive is dispatched through `formal-math-effect-dispatch` with one
effect label: `deterministic`, `code_review`, or `op_LLM`. Pass typed results
between states; do not paste raw build logs, diffs, review prose, or whole
source files into the controller context.

## State machine

```
DISCOVERY → PLAN → BASELINE → IMPLEMENT → VALIDATE
                                      │ pass
                                      ├→ CHECKPOINT → next packet or DELIVER → PR_REVIEW
                                      │ fail
                                      └→ CLASSIFY_FAILURE → BUDGET_CHECK
                                              ├→ bounded repair → IMPLEMENT
                                              ├→ reassess / diagnostic / independent review
                                              └→ HUMAN_GATE
PR_REVIEW → HUMAN_MERGE_READY | REVIEW_AGAIN | HUMAN_GATE
```

`VALIDATE` may never return directly to `IMPLEMENT`: classify the failure,
record a falsifiable hypothesis, and let the budget check select the next
transition. A failed strategy may be attempted at most twice. At RCS ≥ 12,
stop editing for structural reassessment; at RCS ≥ 24 or after three distinct
proof strategies, create a diagnostic and request independent review. At RCS
≥ 32, hard-stop unless a reviewer supplies a materially new strategy.

## Finite work only

`formal-math-bounds` is authoritative. A story must have finite token and
wall-clock limits before its first dispatch. Defaults are 40,000 aggregate
tokens, 30 minutes active work, two PR-review rounds by default (three total
rounds maximum), and eight repair cycles.
A larger budget requires explicit human approval in the plan. Refuse a leaf
that exceeds its remaining composite budget, record `bound_violation`, and
route to replan or `HUMAN_GATE`.

## Engineering invariants

- Before editing, confirm branch/status, reread the exact target, and check
  for concurrent modification.
- Preserve unrelated work and checkpoint valid progress before escalation.
- Classify Lean failures causally; do not rotate tactics or retry validation
  without a new hypothesis.
- Python can explore or generate evidence but never substitutes for Lean
  proof. New `sorry`/`admit` is prohibited unless explicitly approved.
- Any FFI, native, external-process, or trust-boundary change requires an
  architecture decision before implementation.
- Keep a packet within its accepted files and claim. A new mathematical or
  architectural decision is a human gate, not an autonomous scope expansion.

## Waiting

Dispatch a long-running deterministic command once and use its completion
event or watch handle. One status probe is allowed. If it has no
decision-relevant result, persist the handle, give one concise update, and
yield; do not repoll, reread the same log, or generate another reasoning turn
until completion/failure arrives.

## Resume events

When waiting for a local validation command, register a one-shot `on-exit`
automation that sends the controller a self-contained completion event and
delete it after delivery. When waiting for GitHub CI or a submitted review,
persist `WAIT_CI` or `WAIT_REVIEW` in `working_state` with the repository, PR
number, exact head SHA, and observed status; register a condition watcher that
fires only when that exact SHA's CI or review status changes. The watcher must
include the story id and observed transition in its event, so the controller
can read the checkpoint and resume without conversation history.

Never wake the controller on a fixed cadence merely to poll. A watcher must
deduplicate observations in its persisted trigger state, make no repository
writes, and fire on actionable completion, failure, or head-SHA drift only.
On resume, verify the stored SHA still matches the PR before continuing; a
different SHA returns to `PR_REVIEW` for a new round.

## Completion

A packet completes only after its narrow validation passes and valid progress
is checkpointed. A feature additionally requires clean/committed work,
required Lean/Python gates, no unapproved proof debt, an unchanged or approved
trust boundary, and `PR_REVIEW` approval of the current SHA.

## Delivery transition

After all required validation is green, transition directly to `DELIVER` unless
the accepted plan explicitly says the packet is local-only. `DELIVER` must:

1. recheck the scoped diff and clean unrelated work;
2. create a feature branch from the approved base, commit only the packet, and
   push it;
3. open a draft PR with the exact head SHA, scope, validation evidence,
   limitations, and trust-boundary status; then
4. enter `PR_REVIEW` automatically.

These publication steps are standing delivery authorization for an accepted,
validated packet; do not ask again between validation and PR creation. Never
merge, enable auto-merge, or override review/CI requirements: `HUMAN_MERGE_READY`
is a handoff, never merge authority.
