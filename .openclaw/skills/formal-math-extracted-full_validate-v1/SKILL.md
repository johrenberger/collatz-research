---
name: formal-math-extracted-full_validate-v1
description: "Canonical FAOP extracted via L2/L5 from the formal-math skills library. Replaces inlined reconstructions at the call sites listed in `formal-math-extractor`'s catalog."
---

# Formal Math Engineering — Extracted `FULL_VALIDATE.v1`

> L2/L5 auto-extracted by `formal-math-extractor`. The procedure below is the single canonical form. All inlined reconstructions at the listed call sites have been replaced with `call(FULL_VALIDATE.v1)`.

## Procedure

```bash
python3 scripts/full_validate.py --timeout-seconds 1440
```

The helper runs `make ci` once, fails closed on any nonzero result or timeout,
and writes complete output to a log outside stdout. `make ci` includes the full
pytest suite; `cert-test` is covered by the two checker test files collected by
that suite and is not invoked a second time. During repair, use the narrow
checks in `formal-math-validate`; this helper is the final gate.

## Inputs / Outputs

```yaml
inputs:
  - repository root
  - optional log directory
  - helper timeout from this dispatch contract
outputs:
  - exit code
  - concise pass/fail summary
  - path to complete log
```

## Effect Label

`deterministic` (default — override per call site if needed).

## c_max

```yaml
c_max:
  tokens: 0
  wallclock_seconds: 1500
```

The dispatcher reserves 1,500 seconds for the entire leaf. The helper gives
`make ci` 1,440 seconds, leaving 60 seconds for startup, output capture, and
log finalization. The helper's standalone default applies only when invoked
without `--timeout-seconds`. Check the remaining story budget before dispatch.
If a work packet overrides these limits, declare both in the plan and keep
the helper timeout below the leaf bound with time for log finalization.

A helper timeout returns status 124 and logs partial output. Use the helper's
timeout summary to attribute the failure to the inner limit. If the dispatcher
terminates the leaf at its own deadline, attribute the timeout to the leaf
bound and report log availability only if confirmed. Both cases transition
to `CLASSIFY_FAILURE`.

## Call Sites (rewritten)

The following skills previously inlined this procedure; they now reference `FULL_VALIDATE.v1`:

- `formal-math-validate`
