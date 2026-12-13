"""Isolated Mathematica bridge. All real decisions live in FLINT or Wolfram."""

import json
import os
import shutil
import signal
import subprocess
import tempfile
from pathlib import Path

from ..solver import Q, rational, triangle
from .bounds import replay, search
from .inputs import encode, expression

SCRIPT = Path(__file__).with_name("Run.wls")


class KernelUnavailable(RuntimeError):
    pass


class ComputationFailed(RuntimeError):
    pass


def kernel():
    """Find the local kernel without starting a notebook or contacting the cloud."""
    for path in (
        os.getenv("VIBEMATH_KERNEL"),
        os.getenv("WolframKernel"),
        shutil.which("WolframKernel"),
        shutil.which("MathKernel"),
        "/Applications/Wolfram.app/Contents/MacOS/WolframKernel",
        "/Applications/Mathematica.app/Contents/MacOS/WolframKernel",
    ):
        if path and Path(path).is_file() and os.access(path, os.X_OK):
            return [path, "-noinit", "-script"]
    if script := shutil.which("wolframscript"):
        return [script, "-file"]
    return None


def _invoke(request, runtime):
    cmd = kernel()
    if not cmd:
        raise KernelUnavailable("No local Wolfram kernel. Set VIBEMATH_KERNEL to its executable.")
    runtime.check()
    with tempfile.TemporaryDirectory(prefix="vibemath-") as d:
        folder = Path(d)
        request["seconds"] = max(1, int(runtime.remaining() + 1))
        (folder / "input.json").write_text(json.dumps(request), encoding="utf-8")
        with (folder / "console.txt").open("wb") as log:
            try:
                process = subprocess.Popen(
                    [*cmd, str(SCRIPT)],
                    cwd=d,
                    env={**os.environ, "VIBEMATH_JOB": d},
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    stdin=subprocess.DEVNULL,
                    start_new_session=True,
                )
            except OSError as exc:
                raise KernelUnavailable(f"Could not start Wolfram. {exc.strerror}") from exc
            try:
                while process.poll() is None:
                    runtime.check()
                    try:
                        process.wait(timeout=min(0.1, max(0.001, runtime.remaining())))
                    except subprocess.TimeoutExpired:
                        try:
                            update = json.loads((folder / "progress.json").read_text())
                        except (OSError, json.JSONDecodeError):
                            continue
                        runtime.progress(**update)
            finally:
                if process.poll() is None:
                    try:
                        if os.name == "posix":
                            os.killpg(process.pid, signal.SIGKILL)
                        else:
                            process.kill()
                    except ProcessLookupError:
                        pass
                    process.wait()
        runtime.check()
        path = folder / "result.json"
        if not path.is_file():
            raise KernelUnavailable(
                "Wolfram exited without a result. Check kernel activation and VIBEMATH_KERNEL."
            )
        try:
            result = json.loads(path.read_text(encoding="utf-8"))
        except (UnicodeError, json.JSONDecodeError) as exc:
            raise ComputationFailed("The kernel did not return valid exact data.") from exc
        if result.get("timeout"):
            raise TimeoutError("CAD timed out. No exact result was issued.")
        if "error" in result:
            raise ComputationFailed(result["error"])
        return result


def exact(vertices, frame, algebraic, *, runtime, budget, all_faces=False, transcript=None):
    """Preselect by a rational cover, then solve *all* surviving charts by QE."""
    encoded = algebraic or [[encode(expression(x)) for x in p] for p in vertices]
    if frame is None:
        runtime.progress(stage="normalizing")
        proxy = _invoke({"action": "normalize", "vertices": encoded}, runtime)
        tri = triangle(*proxy["proxy"])
        epsilon = rational(proxy["epsilon"])
    else:
        tri, epsilon = frame.tri, Q(0)
    runtime.progress(stage="pruning")
    if transcript is None:
        _, transcript = search(
            tri,
            cad=True,
            epsilon=epsilon,
            budget=budget,
            check=runtime.check,
            progress=runtime.progress,
        )
    else:
        if transcript["proxy"] != list(map(str, tri[2])) or transcript["epsilon"] != str(epsilon):
            raise ValueError("The certificate uses a different proxy triangle.")
        replay(tri, transcript, cad=True, check=runtime.check)
    runtime.progress(
        stage="launching", boxes=transcript["boxes"], regions=len(transcript["regions"])
    )
    cover = {k: transcript[k] for k in ("proxy", "epsilon", "regions", "lower")}
    result = _invoke(
        {"action": "solve", "vertices": encoded, "cover": cover, "allFaces": all_faces}, runtime
    )
    if not all(
        k in result for k in ("geometry", "exact", "cad", "roots", "faceStates", "strategySigns")
    ):
        raise ComputationFailed("Incomplete exact output. No optimum was accepted.")
    result["certificate"] = {"kind": "bernstein-cad", "cover": transcript, "allFaces": all_faces}
    return result
