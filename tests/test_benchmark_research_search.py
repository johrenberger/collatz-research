from __future__ import annotations

import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "benchmark_research_search", ROOT / "scripts/benchmark_research_search.py"
)
assert SPEC and SPEC.loader
benchmark = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(benchmark)


def test_parse_unicode_and_newline_filenames() -> None:
    data = "abc:Lean/Ω\nX.lean\0".encode() + b"42\0line content\n"
    assert benchmark.grep_matches(data, "abc") == [
        {"path": "Lean/Ω\nX.lean", "start_line": 42, "end_line": 42}
    ]


def test_citation_requires_correct_path_and_anchor() -> None:
    target = [{"path": "Lean/X.lean", "start_line": 10, "end_line": 20}]
    assert benchmark.citation_hit([{"path": "Lean/X.lean", "start_line": 11}], target)
    assert not benchmark.citation_hit([{"path": "Lean/X.lean", "start_line": 9}], target)
    assert not benchmark.citation_hit([{"path": "Lean/Y.lean", "start_line": 11}], target)


def test_held_out_citation_judgments_are_well_formed() -> None:
    import json

    data = json.loads((ROOT / "benchmarks/research-search.json").read_text())
    cases = [case for case in data["cases"] if case["split"] == "held_out" and case["relevant"]]
    assert len(cases) == 9
    for case in cases:
        assert case["judged_ranges"]
        for target in case["judged_ranges"]:
            assert target["path"] in case["relevant"]
            assert 1 <= target["start_line"] <= target["end_line"]
