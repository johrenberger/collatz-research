#!/usr/bin/env python3
"""Compare a raw-query git grep baseline with the prototype on a fixed corpus."""

from __future__ import annotations

import argparse
import json
import sqlite3
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def grep_matches(data: bytes, sha: str) -> list[dict]:
    """Parse Git's NUL-delimited filename and line number, retaining the first five hits."""
    matches = []
    while data and len(matches) < 5:
        path, data = data.split(b"\0", 1)
        line, data = data.split(b"\0", 1)
        _, separator, data = data.partition(b"\n")
        if not separator:
            raise ValueError("unterminated git grep match")
        matches.append(
            {
                "path": path.decode("utf-8").removeprefix(sha + ":"),
                "start_line": int(line),
                "end_line": int(line),
            }
        )
    return matches


def citation_hit(results: list[dict], ranges: list[dict]) -> bool:
    # Anchor containment prevents a large unrelated chunk merely overlapping a target.
    return any(
        result["path"] == target["path"]
        and target["start_line"] <= result["start_line"] <= target["end_line"]
        for result in results
        for target in ranges
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("db", type=Path)
    parser.add_argument("--cases", type=Path, default=ROOT / "benchmarks/research-search.json")
    args = parser.parse_args()
    cases = json.loads(args.cases.read_text())
    with sqlite3.connect(args.db.resolve().as_uri() + "?mode=ro", uri=True) as con:
        sha = con.execute("SELECT sha FROM meta").fetchone()[0]
        paths = [r[0] for r in con.execute("SELECT DISTINCT path FROM chunks ORDER BY path")]
    if sha != cases["source_sha"]:
        raise SystemExit("benchmark source SHA does not match index")
    results = []
    for case in cases["cases"]:
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["git", "grep", "-i", "-F", "-n", "-z", "--", case["query"], sha, "--", *paths],
            cwd=ROOT,
            capture_output=True,
            check=False,
        )
        grep_ms = 1000 * (time.perf_counter() - t0)
        if proc.returncode not in (0, 1):
            raise RuntimeError(proc.stderr.decode("utf-8", errors="replace"))
        grep_results = grep_matches(proc.stdout, sha)
        grep_paths = [r["path"] for r in grep_results]
        t0 = time.perf_counter()
        query = subprocess.run(
            [
                "python3",
                str(ROOT / "scripts/research_search.py"),
                "query",
                str(args.db),
                case["query"],
                "--ref",
                sha,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        fts_ms = 1000 * (time.perf_counter() - t0)
        fts = json.loads(query.stdout)["results"]
        fts_paths = [r["path"] for r in fts]
        for item in fts:
            source = subprocess.check_output(
                ["git", "show", f"{sha}:{item['path']}"], cwd=ROOT, text=True
            )
            item["range_valid"] = (
                1 <= item["start_line"] <= item["end_line"] <= len(source.splitlines())
            )
        expected = set(case["relevant"])
        results.append(
            {
                "id": case["id"],
                "split": case["split"],
                "query": case["query"],
                "relevant": case["relevant"],
                "grep_paths": grep_paths,
                "grep_results": grep_results,
                "judged_ranges": case.get("judged_ranges", []),
                "grep_citation_hit": (
                    citation_hit(grep_results, case["judged_ranges"])
                    if case.get("judged_ranges")
                    else None
                ),
                "fts_citation_hit": (
                    citation_hit(fts, case["judged_ranges"]) if case.get("judged_ranges") else None
                ),
                "fts_results": fts,
                "grep_hit": bool(expected.intersection(grep_paths)) if expected else None,
                "fts_hit": bool(expected.intersection(fts_paths)) if expected else None,
                "grep_empty": not grep_paths,
                "fts_empty": not fts,
                "grep_ms": round(grep_ms, 2),
                "fts_ms": round(fts_ms, 2),
            }
        )
    print(
        json.dumps(
            {
                "source_sha": sha,
                "index_bytes": args.db.stat().st_size,
                "method": (
                    "Raw git grep -i -F -n -z versus FTS OR; top five lines/chunks; "
                    "timings include startup. Range validity is not semantic accuracy."
                ),
                "cases": results,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
