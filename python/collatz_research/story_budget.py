"""Budget arithmetic and a durable reservation ledger, not a dispatcher.

The ledger serializes reservations and persists caller-reported usage; it cannot
measure or enforce resource consumption. A successful calculation or ledger
reservation alone never authorizes a controller dispatch.
"""

from dataclasses import dataclass, fields


@dataclass(frozen=True)
class Usage:
    tokens: int
    wallclock_seconds: int
    review_rounds: int
    repair_cycles: int

    def __post_init__(self):
        for field in fields(self):
            value = getattr(self, field.name)
            if type(value) is not int:
                raise TypeError(f"{field.name} must be an integer")
            if value < 0:
                raise ValueError(f"{field.name} must be nonnegative")


@dataclass(frozen=True)
class Budget:
    tokens: int
    wallclock_seconds: int
    review_rounds: int
    repair_cycles: int

    def __post_init__(self):
        for field in fields(self):
            value = getattr(self, field.name)
            if type(value) is not int:
                raise TypeError(f"{field.name} must be an integer")
            if value <= 0:
                raise ValueError(f"{field.name} must be positive")


@dataclass(frozen=True)
class Decision:
    allowed: bool
    exceeded: tuple[str, ...]


def check_reservation(budget: Budget, used: Usage, requested: Usage) -> Decision:
    """Evaluate a single proposed reservation against caller-supplied totals.

    ``used`` must include active reservations as well as settled usage. This
    function cannot establish that the provided totals are current or accurate.
    """
    if type(budget) is not Budget or type(used) is not Usage or type(requested) is not Usage:
        raise TypeError("expected Budget, Usage, Usage")
    exceeded = tuple(
        field.name
        for field in fields(budget)
        if getattr(used, field.name) + getattr(requested, field.name) > getattr(budget, field.name)
    )
    return Decision(allowed=not exceeded, exceeded=exceeded)


class BudgetLedger:
    """Durable, conservative reservations using an already-validated store.

    This is not a dispatcher and does not limit actual resource use. Reserved
    amounts are retained after process death until explicitly settled.
    Settlement accepts caller-reported usage; it cannot verify that usage.
    All concurrent clients must use this version: older ledgers cannot see
    settlements or block reservations after an actual-usage overrun.
    """

    def __init__(self, store):
        from collatz_research.working_state import WorkingStateStore

        if type(store) is not WorkingStateStore:
            raise TypeError("expected a dedicated WorkingStateStore")
        self.db = store.db
        with self.db:
            self.db.execute(
                "CREATE TABLE IF NOT EXISTS budget_limits_v1 "
                "(story TEXT PRIMARY KEY, tokens INTEGER NOT NULL, wall INTEGER NOT NULL, "
                "rounds INTEGER NOT NULL, cycles INTEGER NOT NULL)"
            )
            self.db.execute(
                "CREATE TABLE IF NOT EXISTS budget_reservations_v1 "
                "(story TEXT NOT NULL, request TEXT NOT NULL, tokens INTEGER NOT NULL, "
                "wall INTEGER NOT NULL, rounds INTEGER NOT NULL, cycles INTEGER NOT NULL, "
                "PRIMARY KEY (story, request))"
            )

            self.db.execute(
                "CREATE TABLE IF NOT EXISTS budget_settlements_v1 "
                "(story TEXT NOT NULL, request TEXT NOT NULL, tokens INTEGER NOT NULL, "
                "wall INTEGER NOT NULL, rounds INTEGER NOT NULL, cycles INTEGER NOT NULL, "
                "PRIMARY KEY (story, request))"
            )

    def create_story(self, story: str, budget: Budget):
        if type(story) is not str or not story or type(budget) is not Budget:
            raise ValueError("expected a nonempty story and Budget")
        with self.db:
            self.db.execute(
                "INSERT INTO budget_limits_v1 VALUES (?, ?, ?, ?, ?)",
                (
                    story,
                    budget.tokens,
                    budget.wallclock_seconds,
                    budget.review_rounds,
                    budget.repair_cycles,
                ),
            )

    def usage(self, story: str) -> Usage:
        # SQLite SUM can overflow even when each stored INTEGER is valid.
        # Accumulate row values as exact, unbounded Python integers instead.
        rows = self.db.execute(
            "SELECT COALESCE(s.tokens, r.tokens), COALESCE(s.wall, r.wall), "
            "MAX(COALESCE(s.rounds, r.rounds), r.rounds), "
            "MAX(COALESCE(s.cycles, r.cycles), r.cycles) "
            "FROM budget_reservations_v1 r LEFT JOIN budget_settlements_v1 s "
            "ON r.story = s.story AND r.request = s.request WHERE r.story = ?",
            (story,),
        )
        tokens = wall = rounds = cycles = 0
        for row in rows:
            tokens += row[0]
            wall += row[1]
            rounds += row[2]
            cycles += row[3]
        return Usage(tokens, wall, rounds, cycles)

    def reserve(self, story: str, request: str, requested: Usage) -> Decision:
        if type(story) is not str or not story or type(request) is not str or not request:
            raise ValueError("story and request must be nonempty strings")
        if type(requested) is not Usage:
            raise TypeError("expected Usage")
        try:
            self.db.execute("BEGIN IMMEDIATE")
            row = self.db.execute(
                "SELECT tokens, wall, rounds, cycles FROM budget_limits_v1 WHERE story = ?",
                (story,),
            ).fetchone()
            if row is None:
                raise ValueError("unknown story")
            if self.db.execute(
                "SELECT 1 FROM budget_reservations_v1 WHERE story = ? AND request = ?",
                (story, request),
            ).fetchone():
                raise ValueError("duplicate request")
            if self.db.execute(
                "SELECT 1 FROM budget_reservations_v1 r JOIN budget_settlements_v1 s "
                "ON r.story=s.story AND r.request=s.request WHERE r.story=? AND "
                "(s.tokens>r.tokens OR s.wall>r.wall OR s.rounds>r.rounds OR s.cycles>r.cycles) "
                "LIMIT 1",
                (story,),
            ).fetchone():
                raise ValueError("prior leaf overrun")
            result = check_reservation(Budget(*row), self.usage(story), requested)
            if result.allowed:
                self.db.execute(
                    "INSERT INTO budget_reservations_v1 VALUES (?, ?, ?, ?, ?, ?)",
                    (
                        story,
                        request,
                        requested.tokens,
                        requested.wallclock_seconds,
                        requested.review_rounds,
                        requested.repair_cycles,
                    ),
                )
            self.db.commit()
            return result
        except BaseException:
            self.db.rollback()
            raise

    def settle(self, story: str, request: str, actual: Usage) -> None:
        """Record final caller-reported usage exactly once, with idempotent retry.

        Only call after confirmed termination and reliable measurement. This
        building block cannot verify either property. Unsettled reservations
        remain fully charged; overruns permanently block further reservations.
        """
        if type(story) is not str or not story or type(request) is not str or not request:
            raise ValueError("story and request must be nonempty strings")
        if type(actual) is not Usage:
            raise TypeError("expected Usage")
        values = (
            actual.tokens,
            actual.wallclock_seconds,
            actual.review_rounds,
            actual.repair_cycles,
        )
        try:
            self.db.execute("BEGIN IMMEDIATE")
            if not self.db.execute(
                "SELECT 1 FROM budget_reservations_v1 WHERE story=? AND request=?", (story, request)
            ).fetchone():
                raise ValueError("unknown reservation")
            old = self.db.execute(
                "SELECT tokens, wall, rounds, cycles FROM budget_settlements_v1 "
                "WHERE story=? AND request=?",
                (story, request),
            ).fetchone()
            if old is not None and old != values:
                raise ValueError("conflicting settlement")
            if old is None:
                self.db.execute(
                    "INSERT INTO budget_settlements_v1 VALUES (?, ?, ?, ?, ?, ?)",
                    (story, request, *values),
                )
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
