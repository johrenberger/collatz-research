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
