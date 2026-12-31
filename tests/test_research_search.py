from __future__ import annotations

import importlib.util
import json
import sqlite3
import subprocess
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
    # Simulate an older index without relying on parent history in a shallow clone.
    with sqlite3.connect(db) as con:
        con.execute("UPDATE meta SET sha = ?", ("0" * 40,))
    search.query(db, "ResidualDescent", "HEAD")
    stale = json.loads(capsys.readouterr().out)
    assert stale["stale"]
    assert stale["source_sha"] == "0" * 40
    assert stale["comparison_sha"] == built["source_sha"]
    with pytest.raises(ValueError, match="already exists"):
        search.build(db, "HEAD")


def test_index_inside_checkout_rejected() -> None:
    with pytest.raises(ValueError, match="outside"):
        search.build(ROOT / "should-not-exist.sqlite", "HEAD")


def test_existing_file_is_not_overwritten(tmp_path: Path) -> None:
    db = tmp_path / "existing.sqlite"
    db.write_bytes(b"preserve")
    with pytest.raises(ValueError, match="already exists"):
        search.build(db, "HEAD")
    assert db.read_bytes() == b"preserve"


def test_name_match_requires_exact_path_and_line(
    tmp_path: Path, capsys: pytest.CaptureFixture
) -> None:
    db = tmp_path / "index.sqlite"
    search.build(db, "HEAD")
    capsys.readouterr()
    search.query(db, "ResidualDescent", "HEAD")
    result = json.loads(capsys.readouterr().out)
    record = next(r for r in result["results"] if r["name"] == "ResidualDescent")
    assert record["path"] == "Lean/CollatzResearch/ResidualEquivalence.lean"
    assert record["manifest_tier"] != "unclassified"


def test_manifest_mismatch_does_not_assign_metadata(
    tmp_path: Path, capsys: pytest.CaptureFixture, monkeypatch: pytest.MonkeyPatch
) -> None:
    manifest = {
        "results": [{"location": "Lean/X.lean:99", "simple_name": "foo", "tier": "kernel_proof"}]
    }

    def fake_git(*args: str) -> str:
        if args[0] == "rev-parse":
            return "a" * 40
        if args[0] == "ls-tree":
            return "Lean/X.lean\0"
        if args[-1].endswith(search.MANIFEST):
            return json.dumps(manifest)
        return "theorem foo : True := by trivial\n"

    monkeypatch.setattr(search, "git", fake_git)
    db = tmp_path / "index.sqlite"
    search.build(db, "HEAD")
    capsys.readouterr()
    search.query(db, "foo", "HEAD")
    record = json.loads(capsys.readouterr().out)["results"][0]
    assert record["manifest_tier"] == "unclassified"
    assert record["manifest_approved_axioms"] is None


def test_tracked_unicode_lean_filename_is_indexed(
    tmp_path: Path, capsys: pytest.CaptureFixture, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    (repo / "Lean").mkdir()
    (repo / "Lean" / "Ω.lean").write_text("theorem unicodeWitness : True := by trivial\n")
    (repo / "docs").mkdir()
    (repo / "docs" / "theorem-axiom-manifest.json").write_text('{"results": []}')
    subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
    subprocess.run(
        [
            "git",
            "-C",
            str(repo),
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "fixture",
        ],
        check=True,
    )
    monkeypatch.setattr(search, "ROOT", repo)
    db = tmp_path / "unicode.sqlite"
    search.build(db, "HEAD")
    capsys.readouterr()
    search.query(db, "unicodeWitness", "HEAD")
    result = json.loads(capsys.readouterr().out)
    assert result["results"][0]["path"] == "Lean/Ω.lean"
    assert result["results"][0]["start_line"] == 1
