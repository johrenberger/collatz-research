"""The R08 finite search is reproducible; it is not a proof of descent."""

import importlib.util
from pathlib import Path

SCRIPT = Path(__file__).parents[1] / "scripts" / "search_r08.py"


def test_first_candidate():
    spec = importlib.util.spec_from_file_location("r08_search", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module.first_candidate() == (32, 19, [1, 3], [(16, 13), (2, 1)], 1)
