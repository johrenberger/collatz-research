"""Pure budget arithmetic; this module does not enforce or persist budgets.

A caller must serialize reservations, persist usage and enforce per-leaf limits.
A successful calculation alone never authorizes a controller dispatch.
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
    amounts are never automatically released, including after process death.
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
        row = self.db.execute(
            "SELECT COALESCE(SUM(tokens), 0), COALESCE(SUM(wall), 0), "
            "COALESCE(SUM(rounds), 0), COALESCE(SUM(cycles), 0) "
            "FROM budget_reservations_v1 WHERE story = ?",
            (story,),
        ).fetchone()
        return Usage(*row)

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
