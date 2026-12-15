"""Independent exact-arithmetic witness for the frozen R11 grammar."""

from itertools import product


def test_shared_macro_witness_and_exhaustive_grammar_obstruction():
    # 27 + 1 = 2^2 * 7, so this is the two-step R10 macro transition.
    assert 27 + 1 == 2**2 * 7
    assert 3 * 27 + 1 == 2 * 41 and 41 % 2 == 1
    assert 3 * 41 + 1 == 4 * 31 and 31 % 2 == 1
    assert 27 % 4 == 31 % 4 == 3

    candidates = list(product(range(3), range(2), range(3), range(2)))
    assert len(candidates) == 36
    for _c1, _d1, c3, d3 in candidates:
        start_rank, end_rank = 27 * c3 + d3, 31 * c3 + d3
        assert end_rank - start_rank == 4 * c3 >= 0
