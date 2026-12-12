"""Budget arithmetic is a building block, not a dispatcher."""

import pytest
from collatz_research.story_budget import Budget, Usage, check_reservation


@pytest.fixture
def require_publication(tmp_path):
    import errno

    from collatz_research.working_state import WorkingStateStore

    try:
        WorkingStateStore(tmp_path / "probe.sqlite").close()
    except OSError as exc:
        if exc.errno in {errno.ENOSYS, errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP}:
            pytest.skip(f"atomic publication unavailable: {exc}")
        raise


def test_exact_remaining_budget_is_admitted():
    decision = check_reservation(Budget(100, 30, 2, 8), Usage(70, 20, 1, 2), Usage(30, 10, 1, 6))
    assert decision.allowed
    assert decision.exceeded == ()


def test_all_exceeded_bounds_are_reported():
    decision = check_reservation(Budget(100, 30, 2, 8), Usage(90, 29, 2, 8), Usage(11, 2, 1, 1))
    assert not decision.allowed
    assert decision.exceeded == ("tokens", "wallclock_seconds", "review_rounds", "repair_cycles")


@pytest.mark.parametrize("value", [-1, True, 1.5, None])
def test_invalid_counters_are_rejected(value):
    with pytest.raises((TypeError, ValueError)):
        Usage(value, 0, 0, 0)


@pytest.mark.parametrize("value", [0, -1, True, None])
def test_invalid_limits_are_rejected(value):
    with pytest.raises((TypeError, ValueError)):
        Budget(value, 10, 2, 8)


def test_usage_already_over_limit_cannot_admit_zero_request():
    decision = check_reservation(Budget(10, 10, 2, 8), Usage(11, 0, 0, 0), Usage(0, 0, 0, 0))
    assert not decision.allowed
    assert decision.exceeded == ("tokens",)


def test_reservations_are_durable_and_atomic_across_connections(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    path = tmp_path / "ledger.sqlite"
    first = WorkingStateStore(path)
    ledger = BudgetLedger(first)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    assert ledger.reserve("s", "first", Usage(7, 3, 1, 0)).allowed
    second = WorkingStateStore(path)
    other = BudgetLedger(second)
    assert not other.reserve("s", "second", Usage(4, 1, 0, 0)).allowed
    first.close()
    second.close()
    third = WorkingStateStore(path)
    recovered = BudgetLedger(third)
    assert recovered.usage("s") == Usage(7, 3, 1, 0)
    third.close()


def test_reservation_id_cannot_be_reused_or_release_unsettled_budget(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    assert ledger.reserve("s", "r", Usage(10, 0, 0, 0)).allowed
    with pytest.raises(ValueError, match="duplicate"):
        ledger.reserve("s", "r", Usage(0, 0, 0, 0))
    assert not ledger.reserve("s", "other", Usage(1, 0, 0, 0)).allowed
    store.close()


def test_concurrent_reservations_cannot_oversubscribe(tmp_path, require_publication):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier

    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    path = tmp_path / "ledger.sqlite"
    store = WorkingStateStore(path)
    BudgetLedger(store).create_story("s", Budget(10, 10, 2, 8))
    store.close()
    barrier = Barrier(2)

    def reserve(request):
        connection = WorkingStateStore(path)
        try:
            ledger = BudgetLedger(connection)
            barrier.wait(timeout=10)
            return ledger.reserve("s", request, Usage(6, 0, 0, 0)).allowed
        finally:
            connection.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        assert sorted(pool.map(reserve, ["a", "b"])) == [False, True]
    store = WorkingStateStore(path)
    assert BudgetLedger(store).usage("s") == Usage(6, 0, 0, 0)
    store.close()


def test_settlement_survives_reopen_and_releases_only_unused_budget(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    path = tmp_path / "ledger.sqlite"
    store = WorkingStateStore(path)
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    ledger.reserve("s", "r", Usage(8, 8, 1, 0))
    ledger.settle("s", "r", Usage(3, 5, 1, 0))
    store.close()
    store = WorkingStateStore(path)
    ledger = BudgetLedger(store)
    assert ledger.usage("s") == Usage(3, 5, 1, 0)
    assert ledger.reserve("s", "next", Usage(7, 5, 1, 0)).allowed
    store.close()


def test_settlement_is_idempotent_and_conflicts_are_rejected(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    ledger.reserve("s", "r", Usage(8, 8, 1, 0))
    ledger.settle("s", "r", Usage(3, 5, 1, 0))
    ledger.settle("s", "r", Usage(3, 5, 1, 0))
    with pytest.raises(ValueError, match="conflict"):
        ledger.settle("s", "r", Usage(0, 0, 0, 0))
    with pytest.raises(ValueError, match="unknown"):
        ledger.settle("s", "missing", Usage(0, 0, 0, 0))
    assert ledger.usage("s") == Usage(3, 5, 1, 0)
    store.close()


def test_overrun_is_recorded_and_blocks_future_reservation(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    ledger.reserve("s", "r", Usage(8, 1, 0, 0))
    ledger.settle("s", "r", Usage(11, 1, 0, 0))
    assert ledger.usage("s") == Usage(11, 1, 0, 0)
    with pytest.raises(ValueError, match="overrun"):
        ledger.reserve("s", "next", Usage(0, 0, 0, 0))
    store.close()


def test_leaf_overrun_blocks_even_when_story_has_capacity(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(100, 100, 2, 8))
    ledger.reserve("s", "r", Usage(2, 1, 0, 0))
    ledger.settle("s", "r", Usage(3, 1, 0, 0))
    with pytest.raises(ValueError, match="overrun"):
        ledger.reserve("s", "next", Usage(1, 0, 0, 0))
    store.close()


def test_settlement_does_not_refund_reserved_rounds_or_cycles(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(100, 100, 2, 8))
    ledger.reserve("s", "r", Usage(2, 2, 1, 1))
    ledger.settle("s", "r", Usage(1, 1, 0, 0))
    assert ledger.usage("s") == Usage(1, 1, 1, 1)
    store.close()


def test_failed_settlement_keeps_full_reservation_after_reopen(tmp_path, require_publication):
    import sqlite3

    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    path = tmp_path / "ledger.sqlite"
    store = WorkingStateStore(path)
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    ledger.reserve("s", "r", Usage(8, 8, 1, 0))
    store.db.execute(
        "CREATE TRIGGER reject_settlement BEFORE INSERT ON budget_settlements_v1 "
        "BEGIN SELECT RAISE(ABORT, 'injected'); END"
    )
    with pytest.raises(sqlite3.IntegrityError, match="injected"):
        ledger.settle("s", "r", Usage(1, 1, 1, 0))
    store.close()
    store = WorkingStateStore(path)
    assert BudgetLedger(store).usage("s") == Usage(8, 8, 1, 0)
    store.close()


def test_large_overrun_keeps_usage_exact_and_blocks_dispatch(tmp_path, require_publication):
    from collatz_research.story_budget import BudgetLedger
    from collatz_research.working_state import WorkingStateStore

    store = WorkingStateStore(tmp_path / "ledger.sqlite")
    ledger = BudgetLedger(store)
    ledger.create_story("s", Budget(10, 10, 2, 8))
    ledger.reserve("s", "first", Usage(1, 0, 0, 0))
    ledger.reserve("s", "second", Usage(1, 0, 0, 0))
    ledger.settle("s", "first", Usage(2**63 - 1, 0, 0, 0))
    assert ledger.usage("s") == Usage(2**63, 0, 0, 0)
    with pytest.raises(ValueError, match="overrun"):
        ledger.reserve("s", "third", Usage(0, 0, 0, 0))
    store.close()
