#!/usr/bin/env python3
"""Local, revision-pinned research navigation. Results are not proof evidence."""

from __future__ import annotations

import argparse
import json
import os
import re
import sqlite3
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = frozenset(
    {"docs/convergence-frontier.md", "docs/theorem-status.md", "docs/r12-obstruction.md"}
)
MANIFEST = "docs/theorem-axiom-manifest.json"
DECL = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\s+([\w'.]+)"
)


def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True)


def allowed(path: str) -> bool:
    return (path.startswith("Lean/") and path.endswith(".lean")) or path in DOCS


def chunks(path: str, content: str):
    lines = content.splitlines()
    starts = []
    for i, line in enumerate(lines):
        match = DECL.match(line) if path.endswith(".lean") else re.match(r"^#{1,4}\s+(.+)", line)
        if match:
            starts.append((i, match.group(1)))
    if not starts or starts[0][0] != 0:
        starts.insert(0, (0, ""))
    for pos, (start, name) in enumerate(starts):
        end = starts[pos + 1][0] if pos + 1 < len(starts) else len(lines)
        if end > start:
            yield start + 1, end, name, "\n".join(lines[start:end])


def build(db: Path, ref: str) -> None:
    db = db.resolve()
    if db.is_relative_to(ROOT):
        raise ValueError("index must be outside the repository checkout")
    sha = git("rev-parse", "--verify", f"{ref}^{{commit}}").strip()
    paths = git("ls-tree", "-rz", "--name-only", sha).split("\0")
    manifest = json.loads(git("show", f"{sha}:{MANIFEST}"))
    records = {}
    for record in manifest["results"]:
        path, line = record["location"].rsplit(":", 1)
        records[(path, int(line), record["simple_name"])] = record
    db.parent.mkdir(parents=True, exist_ok=True)
    try:
        fd = os.open(db, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    except FileExistsError as exc:
        raise ValueError("index already exists; choose a fresh path") from exc
    os.close(fd)
    try:
        with sqlite3.connect(db) as con:
            con.executescript(
                "CREATE TABLE meta (sha TEXT NOT NULL); "
                "CREATE TABLE chunks (path TEXT, start INTEGER, end INTEGER, name TEXT, "
                "module TEXT, tier TEXT, axioms TEXT, body TEXT); "
                "CREATE VIRTUAL TABLE search USING fts5(name, body, "
                "content='chunks', content_rowid='rowid');"
            )
            con.execute("INSERT INTO meta VALUES (?)", (sha,))
            for path in paths:
                if not allowed(path):
                    continue
                module = (
                    path.removeprefix("Lean/").removesuffix(".lean").replace("/", ".")
                    if path.endswith(".lean")
                    else None
                )
                for start, end, name, body in chunks(path, git("show", f"{sha}:{path}")):
                    rec = records.get((path, start, name))
                    con.execute(
                        "INSERT INTO chunks VALUES (?,?,?,?,?,?,?,?)",
                        (
                            path,
                            start,
                            end,
                            name,
                            module,
                            rec["tier"] if rec else "unclassified",
                            json.dumps(rec.get("approved_axioms", [])) if rec else None,
                            body,
                        ),
                    )
            con.execute("INSERT INTO search(search) VALUES ('rebuild')")
    except Exception:
        db.unlink(missing_ok=True)
        raise
    print(json.dumps({"index": str(db), "source_sha": sha}))


def query(db: Path, terms: str, ref: str) -> None:
    uri = db.resolve().as_uri() + "?mode=ro"
    with sqlite3.connect(uri, uri=True) as con:
        sha = con.execute("SELECT sha FROM meta").fetchone()[0]
        current = git("rev-parse", "--verify", f"{ref}^{{commit}}").strip()
        tokens = re.findall(r"[\w]+", terms, re.UNICODE)
        if not tokens:
            raise ValueError("query must contain words")
        expression = " OR ".join('"' + x + '"' for x in tokens)
        rows = con.execute(
            "SELECT c.path,c.start,c.end,c.name,c.module,c.tier,c.axioms,bm25(search) "
            "FROM search JOIN chunks c ON c.rowid=search.rowid "
            "WHERE search MATCH ? ORDER BY bm25(search) LIMIT 5",
            (expression,),
        ).fetchall()
        print(
            json.dumps(
                {
                    "source_sha": sha,
                    "comparison_sha": current,
                    "stale": sha != current,
                    "notice": "Navigation only; verify source, exact type and axioms.",
                    "results": [
                        dict(
                            zip(
                                (
                                    "path",
                                    "start_line",
                                    "end_line",
                                    "name",
                                    "module",
                                    "manifest_tier",
                                    "manifest_approved_axioms",
                                    "score",
                                ),
                                row,
                                strict=True,
                            )
                        )
                        for row in rows
                    ],
                },
                indent=2,
            )
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build")
    b.add_argument("db", type=Path)
    b.add_argument("--ref", default="HEAD")
    q = sub.add_parser("query")
    q.add_argument("db", type=Path)
    q.add_argument("terms")
    q.add_argument("--ref", default="HEAD")
    args = parser.parse_args()
    if args.action == "build":
        build(args.db, args.ref)
    else:
        query(args.db, args.terms, args.ref)


if __name__ == "__main__":
    main()
