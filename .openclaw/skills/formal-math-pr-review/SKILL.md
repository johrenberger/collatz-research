---
name: formal-math-pr-review
description: "Run the bounded independent-review and remediation gate for a collatz-research feature PR."
---

# Formal Math PR Review

Use only after a feature PR has a pushed head. Read
`formal-math-working-state` and `formal-math-bounds` first. Keep all review
context typed: PR number, exact head SHA, validation status, finding severity,
and disposition. Raw diffs, thread dumps, and reviewer prose belong in the
review artifact, not the controller prompt.

## One review round

1. Verify/open the PR and record its exact head SHA, story, acceptance
   criteria, trust-boundary changes, validation evidence, and limitations.
2. Fetch PR comments, CI status, and the last diff in parallel when they are
   independent.
3. Dispatch one isolated read-only `code_review` leaf. Its budget is at most
   12,000 tokens and 600 seconds; its return is a typed verdict and findings.
4. Record the round in `pr_review_round`, checkpoint the working state, and
   compare the reviewed SHA to the current SHA. A review of another SHA is not
   gate evidence.

The reviewer may inspect and comment but must not edit, push, resolve threads,
or merge. Use the route pinned by `scripts/dispatch_codex_pr_review.py` and documented in
`docs/codex-pr-review-gate.md`: `openai/gpt-6.1-terra` at `high` reasoning effort,
independent of the implementation session. Stop at `HUMAN_GATE` if that route
is unavailable or would violate reviewer independence.

## Findings and transitions

- **Approve with no P0/P1:** require green CI for that same SHA, all P2s
  resolved or maintainer-deferred with a linked follow-up, and a valid
  termination check; then transition to `HUMAN_MERGE_READY`.
- **P0, architecture/mathematical decision, dispatch failure, or budget
  violation:** transition to `HUMAN_GATE` without autonomous repair.
- **P1:** confirm a review round remains before editing. Write a falsifiable repair
  hypothesis, make one bounded change, validate it, push it, and start a new
  round for the new SHA.
  Resume the existing reviewer using the prior receipt's continuation handle,
  subject to the exceptions in the repository review protocol.
- **P2:** fix when inexpensive; otherwise only a maintainer may defer it.

Two total review rounds are permitted by default. The repository protocol caps
review at three total rounds, including the initial review and any serial
independent second opinion. Honor any lower finite plan budget. If the allowed
rounds are exhausted with unresolved findings, enter `HUMAN_GATE`; no fourth
round may start. Include reviewed SHAs,
typed findings, hypotheses, validation records, and the last-green commit.

## Validation scope

For P1 remediation run the narrowest meaningful gate first; require the full
CI gate before `HUMAN_MERGE_READY`. A P2-only documentation disposition does
not require a re-review if no code is pushed. Do not report a PR ready when CI
is unknown, a current-head review is absent, or a P0/P1 remains.
