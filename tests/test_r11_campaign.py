"""Independent checks of the frozen finite discovery campaign."""

import hashlib
import importlib.util
import json
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location("r11", Path("scripts/r11_campaign.py"))
r11 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r11)


def test_frozen_r09_input_digest():
    frozen = Path("experiments/r11/r09-replay-input.json").read_bytes()
    assert hashlib.sha256(frozen).hexdigest() == (
        "bad78fcaf47b880c5059c05b2af240d323110bcbdb39a9967d1f4f6132345a17"
    )


def test_exact_reproducibility_and_completeness():
    report = r11.campaign()
    assert (json.dumps(report, indent=2, sort_keys=True) + "\n").encode() == Path(
        "experiments/r11/results.json"
    ).read_bytes()
    assert report["candidate_count"] == 36
    assert report["input_count"] == 273
    assert len({tuple(row["coefficients"]) for row in report["results"]}) == 36
    assert {row["status"] for row in report["results"]} == {"rejected_numerical"}
    assert {label for label, _ in r11.suite()} == {"residual", "high_a", "boundary", "held_out"}


def test_counterexamples_independently_replay():
    for row in r11.campaign()["results"]:
        c1, d1, c3, d3 = row["coefficients"]
        ce = row["counterexample"]
        n = ce["start"]
        a, t = 0, n + 1
        while t % 2 == 0:
            a, t = a + 1, t // 2
        assert len(ce["steps"]) == a
        for step in ce["steps"]:
            assert step["before"] == n
            num = 3 * n + 1
            assert num == step["numerator"] == 2 ** step["valuation"] * step["after"]
            assert step["valuation"] > 0 and step["after"] % 2 == 1
            n = step["after"]
        assert n == ce["end"]

        def rank(v, c1=c1, d1=d1, c3=c3, d3=d3):
            return (c1 * v + d1) if v % 4 == 1 else (c3 * v + d3)

        assert ce["start_rank"] == rank(ce["start"])
        assert ce["end_rank"] == rank(n) >= rank(ce["start"])


def test_macro_boundaries():
    assert r11.macro(5)[0] == 1
    assert r11.macro(7)[0] == 13
    for n in (0, 1, 2, -1):
        with pytest.raises(ValueError):
            r11.macro(n)


def test_held_out_is_disjoint_from_development_inputs():
    suite = r11.suite()
    held_out = {n for label, n in suite if label == "held_out"}
    development = {n for label, n in suite if label != "held_out"}
    assert len(held_out) == 128
    assert held_out.isdisjoint(development)
    assert held_out == set(range(513, 768, 2))
