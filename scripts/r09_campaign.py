#!/usr/bin/env python3
"""Small deterministic residual-class campaign; discoveries are not proofs."""

import argparse
import hashlib
import json
import resource
import signal
import subprocess
import sys
from pathlib import Path

MODULUS = 32
DEPTH = 4


def explore(residue, modulus=MODULUS, depth=DEPTH):
    value, period = residue, modulus
    a, b, d = 1, 0, 1
    word, chain = [], []
    for _ in range(depth):
        numerator = 3 * value + 1
        valuation = 0
        while numerator % 2 == 0:
            numerator //= 2
            valuation += 1
        if period % (2 ** (valuation + 1)):
            return {"status": "unknown", "reason": "insufficient_modulus", "word": word}
        period //= 2**valuation
        value = numerator % period
        word.append(valuation)
        chain.append([period, value])
        a, b, d = 3 * a, 3 * b + d, d * 2**valuation
        if d > a:
            return {
                "status": "unknown",
                "reason": "candidate_not_lean_replayed",
                "word": word,
                "chain": chain,
                "threshold": b // (d - a) + 1,
            }
    return {"status": "unknown", "reason": "depth_cutoff", "word": word}


def manifest(exponent=5, depth=DEPTH):
    if not 4 <= exponent <= 12 or not 1 <= depth <= 12:
        raise ValueError("exponent must be 4..12 and depth must be 1..12")
    modulus = 2 ** max(5, exponent)
    # The R08 exact partition needs common modulus 32, including exponent 4.
    # R08 certifies 1 mod 4 above 1 and 19 mod 32; 1 is excluded.
    residual = [r for r in range(1, modulus, 2) if r % 4 != 1 and r % 32 != 19]
    return {
        "schema": "r09-exploratory-v1",
        "modulus": modulus,
        "max_depth": depth,
        "domain": "odd n > 1",
        "promoted": [],
        "residual": [{"residue": r, **explore(r, modulus, depth)} for r in residual],
    }


def encoded():
    return (json.dumps(manifest(), indent=2, sort_keys=True) + "\n").encode()


# Fixed, explicitly selected promotion set: exploration still labels every discovery unknown.
PROMOTIONS = {
    3: ("three", [1, 4], 1, [[128, 5], [8, 1]]),
    7: ("seven", [1, 1, 2, 3], 2, [[128, 11], [64, 17], [16, 13], [2, 1]]),
    11: ("eleven", [1, 2, 3], 1, [[128, 17], [32, 13], [4, 1]]),
    43: ("forty_three", [1, 2, 2], 5, [[128, 65], [32, 17], [8, 5]]),
}


def replay_manifest():
    """Promote only the fixed evidence reproduced and checked by Lean."""
    result = manifest(8, 12)
    for residue, (name, word, threshold, chain) in PROMOTIONS.items():
        row = next(row for row in result["residual"] if row["residue"] == residue)
        if (row["word"], row["threshold"], row["chain"]) != (word, threshold, chain):
            raise ValueError("discovered evidence differs from the promoted replay")
        result["residual"].remove(row)
        row["status"] = "certified"
        del row["reason"]
        row["lean_theorem"] = f"CollatzResearch.r09_residue_{name}_descends"
        row["exceptions"] = []
        result["promoted"].append(row)
    return result


def lean_replay(result):
    """Generate bounded Lean replay and full-family threshold bridges."""
    promoted = result["promoted"]
    if result["modulus"] != 256 or [r["residue"] for r in promoted] != list(PROMOTIONS):
        raise ValueError("unsupported promotion set")
    chunks = [
        """import CollatzResearch.FamilyDescent

/-! Generated from experiments/r09/replay-manifest.json; do not edit. -/
namespace CollatzResearch
"""
    ]
    for row in promoted:
        residue = row["residue"]
        name, _, threshold, _ = PROMOTIONS[residue]
        if (row["threshold"], row["exceptions"], row["lean_theorem"]) != (
            threshold,
            [],
            f"CollatzResearch.r09_residue_{name}_descends",
        ) or threshold > residue:
            raise ValueError("unsupported promotion or exceptions")
        word = ", ".join(str(k) for k in row["word"])
        chain = ", ".join(f"⟨{m}, {r}, 0⟩" for m, r in row["chain"])
        family = "r09Family" if residue == 3 else f"r09Family_{name}"
        cdef = "r09Chain" if residue == 3 else f"r09Chain_{name}"
        chunks.append(f"""
def {family} : ResidueFamily := ⟨256, {residue}, 1⟩
def {cdef} : List ResidueFamily := [{chain}]

theorem r09_residue_{name}_descends (n : Nat) (hn : {family}.Contains n) :
    EventuallyDescends n := by
  have hr : n % 256 = {residue} := hn.2.2.2
  have hbound : {threshold} ≤ n := by
    have hm := Nat.mod_le n 256
    omega
  apply checkWord_sound ⟨256, {residue}, {threshold}⟩ [{word}] {cdef} (by decide)
  exact ⟨hn.1, hn.2.1, hbound, hr⟩

#print axioms r09_residue_{name}_descends
""")
    chunks.append("end CollatzResearch\n")
    return "".join(chunks).encode()


def exhausted_manifest(exponent=8, depth=12, reason="budget_exhausted"):
    """Preserve the complete R08 residual when worker output is unavailable."""
    modulus = 2 ** max(5, exponent)
    return {
        "schema": "r09-exploratory-v1",
        "modulus": modulus,
        "max_depth": depth,
        "domain": "odd n > 1",
        "promoted": [],
        "residual": [
            {"residue": r, "status": "unknown", "reason": reason, "word": []}
            for r in range(1, modulus, 2)
            if r % 4 != 1 and r % 32 != 19
        ],
    }


def worker_output(cpu_seconds, memory_bytes):
    """Compute in a resource-limited worker; the parent owns output files."""

    def expired(_signum, _frame):
        raise TimeoutError("CPU budget exhausted")

    def bounded(limit, requested):
        return requested if limit == resource.RLIM_INFINITY else min(limit, requested)

    cpu_soft, cpu_hard = resource.getrlimit(resource.RLIMIT_CPU)
    memory_soft, memory_hard = resource.getrlimit(resource.RLIMIT_AS)
    # Never increase an inherited limit or exceed the requested budget. If
    # the soft and hard CPU limits coincide, the kernel may kill directly.
    effective_cpu_hard = bounded(cpu_hard, cpu_seconds)
    effective_cpu_soft = bounded(cpu_soft, min(cpu_seconds, effective_cpu_hard))
    effective_memory_hard = bounded(memory_hard, memory_bytes)
    effective_memory_soft = bounded(memory_soft, effective_memory_hard)
    # Reject a limit already below this worker's observed resident footprint.
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024 > effective_memory_soft:
        return json.dumps({"budget_exhausted": True})
    signal.signal(signal.SIGXCPU, expired)
    resource.setrlimit(resource.RLIMIT_CPU, (effective_cpu_soft, effective_cpu_hard))
    resource.setrlimit(resource.RLIMIT_AS, (effective_memory_soft, effective_memory_hard))
    try:
        return json.dumps(
            {
                "small": manifest(),
                "replay": replay_manifest(),
                "range": {str(exponent): manifest(exponent, 12) for exponent in range(4, 13)},
            }
        )
    except (MemoryError, TimeoutError):
        return json.dumps({"budget_exhausted": True})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--output", type=Path, help="write a single campaign manifest")
    parser.add_argument("--cpu-seconds", type=int, default=1800)
    parser.add_argument("--memory-bytes", type=int, default=2 * 1024**3)
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not 1 <= args.cpu_seconds <= 1800 or not 1 <= args.memory_bytes <= 2 * 1024**3:
        parser.error("budgets must be positive and no greater than the campaign caps")
    if args.worker:
        print(worker_output(args.cpu_seconds, args.memory_bytes))
        return
    worker = subprocess.run(
        [
            sys.executable,
            __file__,
            "--worker",
            "--cpu-seconds",
            str(args.cpu_seconds),
            "--memory-bytes",
            str(args.memory_bytes),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if worker.returncode:
        # SIGKILL or an external kill is not reliably attributable to a budget.
        reason = "worker_terminated_unknown"
        outcome = {"budget_exhausted": True}
    else:
        reason = "budget_exhausted"
        try:
            outcome = json.loads(worker.stdout)
        except json.JSONDecodeError:
            reason = "worker_terminated_unknown"
            outcome = {"budget_exhausted": True}
    if outcome.get("budget_exhausted"):
        destination = args.output or Path("experiments/r09/budget-exhausted.json")
        data = (
            json.dumps(exhausted_manifest(reason=reason), indent=2, sort_keys=True) + "\n"
        ).encode()
        destination.write_bytes(data)
        print(f"{destination}: {reason}; all R08 residual classes remain unknown")
        raise SystemExit(1)
    replay = outcome["replay"]
    if args.output is not None:
        if Path("Lean/CollatzResearch/R09Replay.lean").read_bytes() != lean_replay(replay):
            raise SystemExit("Lean replay source differs from the promoted manifest")
        args.output.write_text(json.dumps(replay, indent=2, sort_keys=True) + "\n")
        print(args.output)
        return
    artifacts = {
        Path("experiments/r09/small-manifest.json"): (
            json.dumps(outcome["small"], indent=2, sort_keys=True) + "\n"
        ).encode(),
        Path("experiments/r09/replay-manifest.json"): (
            json.dumps(replay, indent=2, sort_keys=True) + "\n"
        ).encode(),
        Path("experiments/r09/range-manifest.json"): (
            json.dumps(outcome["range"], indent=2, sort_keys=True) + "\n"
        ).encode(),
        Path("Lean/CollatzResearch/R09Replay.lean"): lean_replay(replay),
    }
    for path, data in artifacts.items():
        if args.write:
            path.write_bytes(data)
        elif path.read_bytes() != data:
            raise SystemExit(f"{path} differs; regenerate with --write")
        print(path, "sha256", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
