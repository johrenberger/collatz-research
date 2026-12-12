"""Isolated checkpoint building block; not a controller or a dispatch log."""

import ctypes
import errno
import json
import math
import os
import sqlite3
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path


@dataclass(frozen=True)
class WorkingState:
    story_id: str
    current_state: str
    branch: str
    current_head_sha: str
    current_hypothesis: str | None = None
    last_validation: str | None = None
    current_rcs: float = 0.0
    checkpoint_count: int = 0

    def __post_init__(self):
        for name in ("story_id", "current_state", "branch", "current_head_sha"):
            if type(getattr(self, name)) is not str or not getattr(self, name):
                raise ValueError(f"{name} must be a nonempty string")
        for name in ("current_hypothesis", "last_validation"):
            if getattr(self, name) is not None and type(getattr(self, name)) is not str:
                raise ValueError(f"{name} must be a string or None")
        if (
            type(self.current_rcs) not in (int, float)
            or not math.isfinite(self.current_rcs)
            or self.current_rcs < 0
        ):
            raise ValueError("invalid current_rcs")
        if type(self.checkpoint_count) is not int or self.checkpoint_count < 0:
            raise ValueError("invalid checkpoint_count")


class WorkingStateStore:
    """Use a dedicated database in a caller-controlled, trusted directory.

    All path components, the database, and SQLite sidecars must be protected
    from untrusted modification for the lifetime of every connection. Path
    checks do not defend against concurrent namespace or hardlink attacks.
    Initialization requires Linux renameat2(RENAME_NOREPLACE) support by libc,
    kernel and filesystem; unsupported systems fail closed without publishing.
    Existing stores can be opened without that initialization capability.
    """

    def __init__(self, path: str | Path):
        p = Path(path).expanduser().resolve()
        if (
            p.name == "openclaw.sqlite"
            or p == Path("/data/.openclaw/state/openclaw.sqlite").resolve()
        ):
            raise ValueError("OpenClaw database is not a working-state store")
        # Construct privately and atomically publish without replacing a foreign file.
        if not p.exists():
            fd, name = tempfile.mkstemp(prefix=f".{p.name}.init-", dir=p.parent)
            os.close(fd)
            try:
                db = sqlite3.connect(name)
                try:
                    db.execute("BEGIN IMMEDIATE")
                    db.execute("PRAGMA application_id = 1179472723")
                    db.execute(
                        "CREATE TABLE checkpoints "
                        "(story_id TEXT PRIMARY KEY, payload TEXT NOT NULL)"
                    )
                    db.commit()
                finally:
                    db.close()
                libc = ctypes.CDLL(None, use_errno=True)
                try:
                    rename = libc.renameat2
                except AttributeError as exc:
                    raise OSError(
                        errno.ENOSYS, "renameat2 unavailable; store not published"
                    ) from exc
                rename.argtypes = [
                    ctypes.c_int,
                    ctypes.c_char_p,
                    ctypes.c_int,
                    ctypes.c_char_p,
                    ctypes.c_uint,
                ]
                rename.restype = ctypes.c_int
                result = rename(-100, os.fsencode(name), -100, os.fsencode(p), 1)
                if result and ctypes.get_errno() != errno.EEXIST:
                    raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()))
            finally:
                try:
                    os.unlink(name)
                except FileNotFoundError:
                    pass
        self._open_existing(p)

    def _open_existing(self, p):
        if p.stat().st_nlink != 1:
            raise ValueError("hardlinked database is not a dedicated store")
        # Inspect the SQLite header without invoking SQLite recovery. In particular,
        # opening an unrelated database must not replay its hot rollback journal.
        with p.open("rb") as source:
            header = source.read(72)
        if (
            len(header) < 72
            or header[:16] != b"SQLite format 3\x00"
            or int.from_bytes(header[68:72], "big") != 1179472723
        ):
            raise ValueError("not a dedicated working-state store")
        self.db = sqlite3.connect(p)
        try:
            self.db.execute("BEGIN IMMEDIATE")
            if p.stat().st_nlink != 1:
                raise ValueError("hardlinked database is not a dedicated store")
            identity = self.db.execute("PRAGMA application_id").fetchone()[0]
            if identity != 1179472723:
                raise ValueError("not a dedicated working-state store")
            schema = self.db.execute(
                "SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'checkpoints'"
            ).fetchone()
            if schema != (
                "CREATE TABLE checkpoints (story_id TEXT PRIMARY KEY, payload TEXT NOT NULL)",
            ):
                raise ValueError("invalid working-state schema")
            self.db.commit()
        except BaseException:
            self.db.rollback()
            self.db.close()
            raise

    def close(self):
        self.db.close()

    def read(self, story_id: str) -> WorkingState | None:
        row = self.db.execute(
            "SELECT payload FROM checkpoints WHERE story_id = ?", (story_id,)
        ).fetchone()
        if row is None:
            return None
        state = WorkingState(**json.loads(row[0]))
        if state.story_id != story_id:
            raise ValueError("checkpoint identity mismatch")
        return state

    def checkpoint(self, state: WorkingState) -> WorkingState:
        if type(state) is not WorkingState:
            raise TypeError("expected WorkingState")
        # BEGIN IMMEDIATE serializes read-modify-write across connections.
        try:
            self.db.execute("BEGIN IMMEDIATE")
            previous = self.read(state.story_id)
            if state.checkpoint_count != (previous.checkpoint_count if previous else 0):
                raise ValueError("stale checkpoint")
            data = asdict(state)
            data["checkpoint_count"] += 1
            result = WorkingState(**data)
            self.db.execute(
                "INSERT INTO checkpoints VALUES (?, ?) "
                "ON CONFLICT(story_id) DO UPDATE SET payload=excluded.payload",
                (state.story_id, json.dumps(data, allow_nan=False)),
            )
            self.db.commit()
            return result
        except BaseException:
            self.db.rollback()
            raise
