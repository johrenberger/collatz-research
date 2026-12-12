from dataclasses import replace
import pytest
from collatz_research.working_state import WorkingState, WorkingStateStore


def test_checkpoint_reopen_and_stale_writer(tmp_path):
    path = tmp_path / 'state.sqlite'
    store = WorkingStateStore(path)
    initial = WorkingState('story', 'PLAN', 'branch', 'abc', current_hypothesis='test', current_rcs=2.5)
    saved = store.checkpoint(initial)
    store.close()
    store = WorkingStateStore(path)
    assert store.read('story') == saved
    assert store.read('missing') is None
    with pytest.raises(ValueError, match='stale'):
        store.checkpoint(initial)
    assert store.read('story') == saved
    assert store.checkpoint(replace(saved, current_state='VALIDATE')).checkpoint_count == 2
    store.close()


def test_invalid_and_live_path(tmp_path):
    with pytest.raises(ValueError):
        WorkingState('s', 'PLAN', 'b', 'x', current_rcs=float('nan'))
    with pytest.raises(TypeError):
        WorkingState('s', 'PLAN', 'b', 'x', unexpected=1)
    with pytest.raises(ValueError):
        WorkingStateStore(tmp_path / 'openclaw.sqlite')


def test_existing_databases_and_hardlinks_are_untouched(tmp_path):
    import os
    import sqlite3
    path = tmp_path / 'other.sqlite'
    with sqlite3.connect(path) as db:
        db.execute('CREATE TABLE checkpoints (other TEXT)')
        db.execute("INSERT INTO checkpoints VALUES ('keep')")
    before = path.read_bytes()
    with pytest.raises(ValueError, match='dedicated'):
        WorkingStateStore(path)
    assert path.read_bytes() == before
    alias = tmp_path / 'alias.sqlite'
    os.link(path, alias)
    with pytest.raises(ValueError, match='hardlinked'):
        WorkingStateStore(alias)
    assert path.read_bytes() == before
    store_path = tmp_path / 'store.sqlite'
    WorkingStateStore(store_path).close()
    os.link(store_path, tmp_path / 'store-alias.sqlite')
    with pytest.raises(ValueError, match='hardlinked'):
        WorkingStateStore(store_path)


def test_two_connections_race_checkpoint(tmp_path):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier
    path = tmp_path / 'race.sqlite'
    WorkingStateStore(path).close()
    barrier = Barrier(2)
    initial = WorkingState('story', 'PLAN', 'branch', 'abc')
    def write():
        store = WorkingStateStore(path)
        try:
            barrier.wait(timeout=5)
            try:
                return store.checkpoint(initial)
            except ValueError as exc:
                return str(exc)
        finally:
            store.close()
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(lambda _: write(), range(2)))
    assert sum(isinstance(x, WorkingState) for x in results) == 1
    assert results.count('stale checkpoint') == 1
    store = WorkingStateStore(path)
    assert store.read('story').checkpoint_count == 1
    store.close()
