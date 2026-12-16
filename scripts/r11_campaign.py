#!/usr/bin/env python3
"""Frozen finite R11 experiment; exact integer arithmetic, discovery only."""

import itertools
import json
import resource
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def suite():
    data = json.loads((ROOT / "experiments/r11/r09-replay-input.json").read_text())
    residual = [
        ("residual", row["residue"] + offset)
        for row in data["residual"]
        for offset in (0, 256)
        if row["residue"] + offset > 1
    ]
    return (
        residual
        + [("high_a", 2**a - 1) for a in range(2, 33)]
        + [("boundary", n) for n in (3, 5, 7, 9)]
        + [("held_out", n) for n in range(513, 768, 2)]
    )


def macro(n):
    if n <= 1 or n % 2 != 1:
        raise ValueError("expected odd n > 1")
    x, a = n + 1, 0
    while x % 2 == 0:
        x //= 2
        a += 1
    steps = []
    value = n
    for _ in range(a):
        num = 3 * value + 1
        successor, k = num, 0
        while successor % 2 == 0:
            successor //= 2
            k += 1
        steps.append({"before": value, "numerator": num, "valuation": k, "after": successor})
        value = successor
    return value, steps


def rank(candidate, n):
    c1, d1, c3, d3 = candidate
    c, d = (c1, d1) if n % 4 == 1 else (c3, d3)
    return c * n + d


def campaign():
    inputs = [(label, n, *macro(n)) for label, n in suite()]
    results = []
    for candidate in itertools.product(range(3), range(2), range(3), range(2)):
        failures = [
            (label, n, m, trace)
            for label, n, m, trace in inputs
            if rank(candidate, m) >= rank(candidate, n)
        ]
        row = {"coefficients": list(candidate)}
        if failures:
            label, n, m, trace = failures[0]
            row.update(
                status="rejected_numerical",
                counterexample={
                    "category": label,
                    "start": n,
                    "end": m,
                    "start_rank": rank(candidate, n),
                    "end_rank": rank(candidate, m),
                    "steps": trace,
                },
            )
        else:
            row.update(
                status="survivor_unproved",
                obligation="strict decrease for every odd n > 1 on its R10 macro transition",
            )
        results.append(row)
    return {
        "version": 1,
        "candidate_count": len(results),
        "input_count": len(inputs),
        "results": results,
    }


def main():
    soft, hard = resource.getrlimit(resource.RLIMIT_CPU)
    cap = min([36000] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_CPU, (cap, cap))
    sys.stdout.write(json.dumps(campaign(), indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
