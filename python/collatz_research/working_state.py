"""Isolated checkpoint building block; not a controller or a dispatch log."""
from dataclasses import asdict, dataclass
import json
import math
import sqlite3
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
        for name in ('story_id', 'current_state', 'branch', 'current_head_sha'):
            if type(getattr(self, name)) is not str or not getattr(self, name):
                raise ValueError(f'{name} must be a nonempty string')
        for name in ('current_hypothesis', 'last_validation'):
            if getattr(self, name) is not None and type(getattr(self, name)) is not str:
                raise ValueError(f'{name} must be a string or None')
        if type(self.current_rcs) not in (int, float) or not math.isfinite(self.current_rcs) or self.current_rcs < 0:
            raise ValueError('invalid current_rcs')
        if type(self.checkpoint_count) is not int or self.checkpoint_count < 0:
            raise ValueError('invalid checkpoint_count')


class WorkingStateStore:
    """Use a caller-selected dedicated database, never the OpenClaw database."""
    def __init__(self, path: str | Path):
        p = Path(path).expanduser().resolve()
        if p.name == 'openclaw.sqlite' or p == Path('/data/.openclaw/state/openclaw.sqlite').resolve():
            raise ValueError('OpenClaw database is not a working-state store')
        self.db = sqlite3.connect(p)
        self.db.execute('CREATE TABLE IF NOT EXISTS checkpoints (story_id TEXT PRIMARY KEY, payload TEXT NOT NULL)')
        self.db.commit()

    def close(self):
        self.db.close()

    def read(self, story_id: str) -> WorkingState | None:
        row = self.db.execute('SELECT payload FROM checkpoints WHERE story_id = ?', (story_id,)).fetchone()
        if row is None:
            return None
        state = WorkingState(**json.loads(row[0]))
        if state.story_id != story_id:
            raise ValueError('checkpoint identity mismatch')
        return state

    def checkpoint(self, state: WorkingState) -> WorkingState:
        if type(state) is not WorkingState:
            raise TypeError('expected WorkingState')
        # BEGIN IMMEDIATE serializes read-modify-write across connections.
        try:
            self.db.execute('BEGIN IMMEDIATE')
            previous = self.read(state.story_id)
            if state.checkpoint_count != (previous.checkpoint_count if previous else 0):
                raise ValueError('stale checkpoint')
            data = asdict(state)
            data['checkpoint_count'] += 1
            result = WorkingState(**data)
            self.db.execute('INSERT INTO checkpoints VALUES (?, ?) ON CONFLICT(story_id) DO UPDATE SET payload=excluded.payload',
                            (state.story_id, json.dumps(data, allow_nan=False)))
            self.db.commit()
            return result
        except BaseException:
            self.db.rollback()
            raise
