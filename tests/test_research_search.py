from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "research_search", ROOT / "scripts/research_search.py"
)
assert SPEC and SPEC.loader
search = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(search)


def test_allowlist_and_chunk_lines() -> None:
    assert search.allowed("Lean/CollatzResearch/Basic.lean")
    assert search.allowed("docs/theorem-status.md")
    assert not search.allowed(".env")
    assert not search.allowed("docs/private.md")
    assert list(
        search.chunks("Lean/X.lean", "-- header\ntheorem foo : True := by\n  trivial\n")
    ) == [
        (1, 1, "", "-- header"),
        (2, 3, "foo", "theorem foo : True := by\n  trivial"),
    ]


def test_build_query_provenance_and_staleness(
    tmp_path: Path, capsys: pytest.CaptureFixture
) -> None:
    db = tmp_path / "search.sqlite"
    search.build(db, "HEAD")
    built = json.loads(capsys.readouterr().out)
    search.query(db, "ResidualDescent", "HEAD")
    result = json.loads(capsys.readouterr().out)
    assert result["source_sha"] == built["source_sha"]
    assert not result["stale"]
    assert any(r["name"] == "ResidualDescent" and r["start_line"] == 47 for r in result["results"])
    assert any(
        r["manifest_tier"] == "unclassified" and r["manifest_approved_axioms"] is None
        for r in result["results"]
    )
    search.query(db, "ResidualDescent", "HEAD~1")
    assert json.loads(capsys.readouterr().out)["stale"]
    with pytest.raises(ValueError, match="already exists"):
        search.build(db, "HEAD")


def test_index_inside_checkout_rejected() -> None:
    with pytest.raises(ValueError, match="outside"):
        search.build(ROOT / "should-not-exist.sqlite", "HEAD")
