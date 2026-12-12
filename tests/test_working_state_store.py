from dataclasses import replace

import pytest
from collatz_research.working_state import WorkingState, WorkingStateStore


@pytest.fixture(autouse=True)
def require_atomic_publication(request, tmp_path):
    """Keep unrelated and explicit unsupported-platform tests runnable."""
    if request.node.name in {
        "test_invalid_and_live_path",
        "test_foreign_hot_journal_is_untouched",
        "test_unsupported_atomic_publication_fails_closed",
    }:
        return
    import errno

    try:
        WorkingStateStore(tmp_path / "capability.sqlite").close()
    except OSError as exc:
        if exc.errno in {errno.ENOSYS, errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP}:
            pytest.skip(f"atomic no-replace publication unavailable: {exc}")
        raise


def test_checkpoint_reopen_and_stale_writer(tmp_path):
    path = tmp_path / "state.sqlite"
    store = WorkingStateStore(path)
    initial = WorkingState(
        "story", "PLAN", "branch", "abc", current_hypothesis="test", current_rcs=2.5
    )
    saved = store.checkpoint(initial)
    store.close()
    store = WorkingStateStore(path)
    assert store.read("story") == saved
    assert store.read("missing") is None
    with pytest.raises(ValueError, match="stale"):
        store.checkpoint(initial)
    assert store.read("story") == saved
    assert store.checkpoint(replace(saved, current_state="VALIDATE")).checkpoint_count == 2
    store.close()


def test_invalid_and_live_path(tmp_path):
    with pytest.raises(ValueError):
        WorkingState("s", "PLAN", "b", "x", current_rcs=float("nan"))
    with pytest.raises(TypeError):
        WorkingState("s", "PLAN", "b", "x", unexpected=1)
    with pytest.raises(ValueError):
        WorkingStateStore(tmp_path / "openclaw.sqlite")


def test_existing_databases_and_hardlinks_are_untouched(tmp_path):
    import os
    import sqlite3

    path = tmp_path / "other.sqlite"
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE checkpoints (other TEXT)")
        db.execute("INSERT INTO checkpoints VALUES ('keep')")
    before = path.read_bytes()
    with pytest.raises(ValueError, match="dedicated"):
        WorkingStateStore(path)
    assert path.read_bytes() == before
    alias = tmp_path / "alias.sqlite"
    os.link(path, alias)
    with pytest.raises(ValueError, match="hardlinked"):
        WorkingStateStore(alias)
    assert path.read_bytes() == before
    store_path = tmp_path / "store.sqlite"
    WorkingStateStore(store_path).close()
    os.link(store_path, tmp_path / "store-alias.sqlite")
    with pytest.raises(ValueError, match="hardlinked"):
        WorkingStateStore(store_path)


def test_two_connections_race_checkpoint(tmp_path):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier

    path = tmp_path / "race.sqlite"
    WorkingStateStore(path).close()
    barrier = Barrier(2)
    initial = WorkingState("story", "PLAN", "branch", "abc")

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
    assert results.count("stale checkpoint") == 1
    store = WorkingStateStore(path)
    assert store.read("story").checkpoint_count == 1
    store.close()


def test_concurrent_first_open_waits_for_initializer(tmp_path, monkeypatch):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Event

    import collatz_research.working_state as module

    path = tmp_path / "race.sqlite"
    entered, release = Event(), Event()
    original = module.sqlite3.connect

    def connect(*args, **kwargs):
        if not entered.is_set():
            entered.set()
            assert release.wait(5)
        return original(*args, **kwargs)

    monkeypatch.setattr(module.sqlite3, "connect", connect)

    def open_store():
        store = WorkingStateStore(path)
        store.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(open_store)
        assert entered.wait(5)
        second = pool.submit(open_store)
        release.set()
        first.result(timeout=5)
        second.result(timeout=5)


def test_failed_first_initialization_can_retry(tmp_path, monkeypatch):
    import collatz_research.working_state as module

    path = tmp_path / "state.sqlite"
    original = module.sqlite3.connect

    def fail(*args, **kwargs):
        raise OSError("injected failure")

    monkeypatch.setattr(module.sqlite3, "connect", fail)
    with pytest.raises(OSError, match="injected"):
        WorkingStateStore(path)
    assert not path.exists()
    monkeypatch.setattr(module.sqlite3, "connect", original)
    WorkingStateStore(path).close()


def _process_first_open(path, ready, start, results):
    ready.put(True)
    start.wait(10)
    try:
        WorkingStateStore(path).close()
        results.put("ok")
    except Exception as exc:
        results.put(repr(exc))


def test_first_open_cross_process(tmp_path):
    import multiprocessing as mp

    ctx = mp.get_context("spawn")
    ready, results = ctx.Queue(), ctx.Queue()
    start = ctx.Event()
    path = tmp_path / "race.sqlite"
    processes = [
        ctx.Process(target=_process_first_open, args=(path, ready, start, results))
        for _ in range(4)
    ]
    for process in processes:
        process.start()
    try:
        for _ in processes:
            assert ready.get(timeout=10)
        start.set()
        assert [results.get(timeout=15) for _ in processes] == ["ok"] * len(processes)
        for process in processes:
            process.join(10)
            assert process.exitcode == 0
    finally:
        for process in processes:
            if process.is_alive():
                process.terminate()
            process.join()


def test_exception_after_publication_preserves_database(tmp_path, monkeypatch):
    path = tmp_path / "state.sqlite"
    original = WorkingStateStore._open_existing

    def fail(self, path):
        raise OSError("after publication")

    monkeypatch.setattr(WorkingStateStore, "_open_existing", fail)
    with pytest.raises(OSError, match="after publication"):
        WorkingStateStore(path)
    monkeypatch.setattr(WorkingStateStore, "_open_existing", original)
    WorkingStateStore(path).close()


def test_unsupported_atomic_publication_fails_closed(tmp_path, monkeypatch):
    import errno

    import collatz_research.working_state as module

    class NoRename:
        pass

    monkeypatch.setattr(module.ctypes, "CDLL", lambda *args, **kwargs: NoRename())
    path = tmp_path / "state.sqlite"
    with pytest.raises(OSError) as exc:
        WorkingStateStore(path)
    assert exc.value.errno == errno.ENOSYS
    assert list(tmp_path.iterdir()) == []


def test_delayed_initializer_preserves_winner(tmp_path, monkeypatch):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Event

    import collatz_research.working_state as module

    path = tmp_path / "race-preserve.sqlite"
    entered, release = Event(), Event()
    original = module.sqlite3.connect

    def connect(*args, **kwargs):
        if not entered.is_set():
            entered.set()
            assert release.wait(10)
        return original(*args, **kwargs)

    monkeypatch.setattr(module.sqlite3, "connect", connect)
    with ThreadPoolExecutor(max_workers=1) as pool:

        def open_and_close():
            WorkingStateStore(path).close()

        first = pool.submit(open_and_close)
        assert entered.wait(10)
        winner = WorkingStateStore(path)
        saved = winner.checkpoint(WorkingState("story", "PLAN", "branch", "abc"))
        winner.close()
        release.set()
        first.result(timeout=10)
    reopened = WorkingStateStore(path)
    try:
        assert reopened.read("story") == saved
    finally:
        reopened.close()


def test_foreign_hot_journal_is_untouched(tmp_path):
    import sqlite3
    import subprocess
    import sys

    path = tmp_path / "foreign.sqlite"
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE data (value BLOB)")
        db.executemany("INSERT INTO data VALUES (zeroblob(4000))", [()] * 100)
    script = """
import os, sqlite3, sys
c = sqlite3.connect(sys.argv[1])
c.execute('PRAGMA cache_size=5')
c.execute('BEGIN IMMEDIATE')
c.execute('UPDATE data SET value = randomblob(4000)')
os._exit(0)
"""
    subprocess.run([sys.executable, "-c", script, str(path)], check=True)
    journal = path.with_name(path.name + "-journal")
    assert journal.exists()
    assert journal.read_bytes()[:8] == bytes.fromhex("d9d505f920a163d7")
    before = path.read_bytes(), journal.read_bytes()
    with pytest.raises(ValueError, match="dedicated"):
        WorkingStateStore(path)
    assert (path.read_bytes(), journal.read_bytes()) == before
