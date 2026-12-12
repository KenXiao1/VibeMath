"""Check that the file for LeftToSolve is reproducible from the local proof."""

from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
SUBMISSION = ROOT / "research" / "mo352563" / "submission"


def assemble(out, *options):
    subprocess.run(
        [sys.executable, SUBMISSION / "assemble.py", ROOT, out, *options],
        check=True,
    )
    return out.read_bytes()


def test_full_submission(tmp_path):
    proof = assemble(tmp_path / "full.lean")
    assert proof == (SUBMISSION / "mo-352563.lean").read_bytes()
    text = proof.decode()
    assert [line for line in text.splitlines() if line.startswith("import ")] == [
        "import OMAStatements.S_mo_352563"
    ]
    assert "theorem maximizingPair_optimal" in text
    assert "theorem optimal_hulls" in text
    assert text.endswith("  VibeMath.disproof_of_solution\n")


def test_compact_disproof(tmp_path):
    proof = assemble(tmp_path / "short.lean", "--disproof-only").decode()
    assert "through half the angle at a vertex" in proof
    assert "vertex by `θ / 2`" in proof
    assert "theorem maximizingPair_optimal" not in proof
    assert proof.endswith("  VibeMath.disproof\n")
