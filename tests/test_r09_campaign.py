"""Tests for the exploratory R09 residual manifest."""

import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("r09_campaign", Path("scripts/r09_campaign.py"))
campaign = importlib.util.module_from_spec(spec)
spec.loader.exec_module(campaign)


def test_exact_r08_residual_partition():
    manifest = campaign.manifest()
    assert [row["residue"] for row in manifest["residual"]] == [3, 7, 11, 15, 23, 27, 31]
    assert all(row["status"] == "unknown" for row in manifest["residual"])
    assert manifest["promoted"] == []


def test_manifest_reproducible():
    assert campaign.encoded() == Path("experiments/r09/small-manifest.json").read_bytes()


def test_refined_residual_is_exact_r08_complement():
    for exponent in range(5, 13):
        result = campaign.manifest(exponent, 12)
        residues = {row["residue"] for row in result["residual"]}
        expected = {n for n in range(1, 2**exponent, 2) if n % 4 != 1 and n % 32 != 19}
        assert residues == expected
        assert all(row["status"] == "unknown" for row in result["residual"])


def test_bounds_rejected():
    import pytest

    for args in [(3, 1), (13, 1), (5, 0), (5, 13)]:
        with pytest.raises(ValueError):
            campaign.manifest(*args)


def test_r05_ascent_family_adversarial_regression():
    # The first L accelerated steps from 2^(L+1)-1 all rise.
    for length in range(1, 13):
        start = 2 ** (length + 1) - 1
        value = start
        for j in range(1, length + 1):
            numerator = 3 * value + 1
            assert numerator % 4 == 2
            value = numerator // 2
            assert value == 3**j * 2 ** (length + 1 - j) - 1
            assert value > start


def test_reported_exact_words_match_independent_integer_trajectories():
    for exponent in range(5, 10):
        modulus = 2**exponent
        for row in campaign.manifest(exponent, 12)["residual"]:
            for n in (row["residue"], row["residue"] + modulus):
                value = n
                for expected in row["word"]:
                    numerator = 3 * value + 1
                    k = 0
                    while numerator % 2 == 0:
                        numerator //= 2
                        k += 1
                    assert k == expected
                    value = numerator


def test_adversarial_corpus_replays():
    import json

    corpus = json.loads(Path("experiments/r09/adversarial-corpus.json").read_text())
    for case in corpus["cases"]:
        prefix = case["prefix"]
        assert len(prefix) == case["L"] + 1
        assert prefix[0] == case["start"] == 2 ** (case["L"] + 1) - 1
        for before, after in zip(prefix, prefix[1:], strict=False):
            assert (3 * before + 1) % 4 == 2
            assert after == (3 * before + 1) // 2 > before


def test_exponent_four_uses_exact_common_refinement():
    assert campaign.manifest(4, 4) == campaign.manifest(5, 4)


def test_promoted_family_and_residual_partition():
    result = campaign.replay_manifest()
    assert [row["residue"] for row in result["promoted"]] == [3, 7, 11, 43]
    assert all(row["exceptions"] == [] for row in result["promoted"])
    assert all(row["status"] == "unknown" for row in result["residual"])
    assert {row["residue"] for row in result["residual"]} | {3, 7, 11, 43} == {
        row["residue"] for row in campaign.manifest(8, 12)["residual"]
    }


def test_replay_manifest_committed_bytes():
    import json

    data = (json.dumps(campaign.replay_manifest(), indent=2, sort_keys=True) + "\n").encode()
    assert data == Path("experiments/r09/replay-manifest.json").read_bytes()


def test_lean_replay_is_generated_from_manifest_and_mutations_detected():
    import copy

    import pytest

    result = campaign.replay_manifest()
    generated = campaign.lean_replay(result)
    assert generated == Path("Lean/CollatzResearch/R09Replay.lean").read_bytes()
    for index in range(len(result["promoted"])):
        for key, replacement in [("word", [1, 3]), ("chain", [[128, 7], [8, 1]])]:
            altered = copy.deepcopy(result)
            altered["promoted"][index][key] = replacement
            assert campaign.lean_replay(altered) != generated
        altered = copy.deepcopy(result)
        altered["promoted"][index]["threshold"] += 1
        with pytest.raises(ValueError):
            campaign.lean_replay(altered)
    altered = copy.deepcopy(result)
    altered["promoted"].pop()
    with pytest.raises(ValueError):
        campaign.lean_replay(altered)


def test_exact_augmented_complement_all_residues_and_representatives():
    result = campaign.replay_manifest()
    residual = [row["residue"] for row in result["residual"]]
    assert len(residual) == len(set(residual)) == 52
    # Exhausts the full period; the predicate depends only on n modulo 256.
    for n in range(1, 256, 2):
        baseline = n % 4 == 1 or n % 32 == 19
        promoted = n % 256 in {3, 7, 11, 43}
        assert (n in residual) == (not baseline and not promoted)
        assert not (baseline and promoted)
        for multiplier in (1, 2, 17):
            value = n + 256 * multiplier
            assert (value % 256 in residual) == (
                value % 4 != 1 and value % 32 != 19 and value % 256 not in {3, 7, 11, 43}
            )


def test_worker_memory_failure_persists_unknown_residual(tmp_path):
    import json
    import subprocess
    import sys

    path = tmp_path / "exhausted.json"
    proc = subprocess.run(
        [sys.executable, "scripts/r09_campaign.py", "--output", str(path), "--memory-bytes", "1"],
        check=False,
    )
    assert proc.returncode != 0
    result = json.loads(path.read_text())
    assert result["promoted"] == []
    assert len(result["residual"]) == 56
    assert all(row["status"] == "unknown" for row in result["residual"])
    assert all(
        row["reason"] in {"budget_exhausted", "worker_terminated_unknown"}
        for row in result["residual"]
    )


def test_committed_range_manifest_is_exact_and_reproducible():
    import json

    data = json.loads(Path("experiments/r09/range-manifest.json").read_text())
    assert set(data) == {str(e) for e in range(4, 13)}
    for exponent in range(4, 13):
        run = data[str(exponent)]
        assert run == campaign.manifest(exponent, 12)
        modulus = 2 ** max(5, exponent)
        assert run["modulus"] == modulus
        expected = {r for r in range(1, modulus, 2) if r % 4 != 1 and r % 32 != 19}
        assert {row["residue"] for row in run["residual"]} == expected
        assert all(row["status"] == "unknown" for row in run["residual"])


def test_worker_respects_inherited_hard_limits_in_subprocess():
    import json
    import resource
    import subprocess
    import sys

    import pytest

    _, cpu_hard = resource.getrlimit(resource.RLIMIT_CPU)
    _, memory_hard = resource.getrlimit(resource.RLIMIT_AS)
    memory_cap = 128 * 1024**2
    if (cpu_hard != resource.RLIM_INFINITY and cpu_hard < 1800) or (
        memory_hard != resource.RLIM_INFINITY and memory_hard < memory_cap
    ):
        pytest.skip("parent hard limits prevent the requested subprocess fixture")

    def limit_child():
        resource.setrlimit(resource.RLIMIT_CPU, (1800, 1800))
        resource.setrlimit(resource.RLIMIT_AS, (memory_cap, memory_cap))

    code = """
import json, resource, runpy
module = runpy.run_path('scripts/r09_campaign.py')
outcome = json.loads(module['worker_output'](1800, 2 * 1024**3))
print(json.dumps({'cpu': resource.getrlimit(resource.RLIMIT_CPU),
                  'memory': resource.getrlimit(resource.RLIMIT_AS),
                  'success': 'range' in outcome}))
"""
    result = subprocess.run(
        [sys.executable, "-c", code],
        capture_output=True,
        text=True,
        preexec_fn=limit_child,
        check=True,
    )
    report = json.loads(result.stdout)
    assert report == {"cpu": [1800, 1800], "memory": [memory_cap, memory_cap], "success": True}


def test_cli_completes_under_lower_inherited_address_space(tmp_path):
    import json
    import resource
    import subprocess
    import sys

    import pytest

    memory_cap = 96 * 1024**2
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY and hard < memory_cap:
        pytest.skip("parent hard limit prevents the subprocess fixture")

    def limit_child():
        resource.setrlimit(resource.RLIMIT_AS, (memory_cap, memory_cap))

    output = tmp_path / "campaign.json"
    result = subprocess.run(
        [sys.executable, "scripts/r09_campaign.py", "--output", str(output)],
        capture_output=True,
        text=True,
        preexec_fn=limit_child,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert json.loads(output.read_text()) == campaign.replay_manifest()


def test_worker_cpu_hard_limit_never_exceeds_requested_budget():
    import json
    import subprocess
    import sys

    code = """
import json, resource, runpy
module = runpy.run_path('scripts/r09_campaign.py')
outcome = json.loads(module['worker_output'](3, 2 * 1024**3))
print(json.dumps({'cpu': resource.getrlimit(resource.RLIMIT_CPU), 'success': 'range' in outcome}))
"""
    result = subprocess.run(
        [sys.executable, "-c", code], capture_output=True, text=True, check=True
    )
    report = json.loads(result.stdout)
    assert report["success"]
    assert 0 < report["cpu"][0] <= report["cpu"][1] <= 3
