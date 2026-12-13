"""Launch VibeMath, solve offline or replay a certificate."""

import argparse
import json
import sys
from pathlib import Path

from .engine import EXAMPLE, solve, verify_export


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command")
    web = commands.add_parser("serve", help="Start the local app")
    web.add_argument("--port", default=8765, type=int)
    run = commands.add_parser("solve", help="Return a complete JSON solution")
    run.add_argument("--vertices", nargs=6, metavar=("Ax", "Ay", "Bx", "By", "Cx", "Cy"))
    run.add_argument("--mode", choices=["fast", "interval", "exact"], default="fast")
    run.add_argument("--gap", default="1e-6")
    run.add_argument("--budget", type=int, default=5000)
    run.add_argument("--seconds", type=float, default=60)
    run.add_argument(
        "--all-faces", action="store_true", help="Disable the dominant-face simplification"
    )
    run.add_argument("-o", "--output", type=Path)
    sweep = commands.add_parser("sweep", help="Run a sequence of positive heights at one abscissa")
    sweep.add_argument(
        "--t", default="limit", help="Normalized t, or 'limit' for the limiting abscissa"
    )
    sweep.add_argument("--mode", choices=["fast", "interval", "exact"], default="fast")
    sweep.add_argument("--steps", type=int, default=5, help="Number of heights, from 2 to 8")
    sweep.add_argument("--seconds", type=float, default=300, help="Time limit for the entire sweep")
    sweep.add_argument("-o", "--output", type=Path)
    verify = commands.add_parser(
        "verify", help="Replay an exported solution, including CAD if applicable"
    )
    verify.add_argument("file", type=Path)
    verify.add_argument("--seconds", type=float, default=300)
    opts = parser.parse_args()
    try:
        if opts.command == "solve":
            pts = [opts.vertices[i : i + 2] for i in (0, 2, 4)] if opts.vertices else EXAMPLE
            report = solve(
                pts,
                mode=opts.mode,
                gap=opts.gap,
                budget=opts.budget,
                seconds=opts.seconds,
                all_faces=opts.all_faces,
            )
        elif opts.command == "sweep":
            from .explore import experiment

            report = experiment(opts.t, opts.mode, opts.steps, seconds=opts.seconds)
        if opts.command in ("solve", "sweep"):
            data = json.dumps(report, indent=2, allow_nan=False) + "\n"
            if opts.output:
                opts.output.write_text(data, encoding="utf-8")
            else:
                print(data, end="")
            if opts.command == "sweep" and report["stop"] != "complete":
                print(f"Partial sweep — {report['message']}", file=sys.stderr)
                return 2
        elif opts.command == "verify":
            report = json.loads(opts.file.read_text(encoding="utf-8"))
            print("Passed", verify_export(report, seconds=opts.seconds))
        else:
            from .web import serve

            serve(getattr(opts, "port", 8765))
    except (
        OSError,
        ValueError,
        ArithmeticError,
        RuntimeError,
        KeyError,
        TypeError,
        IndexError,
    ) as exc:
        print(f"VibeMath failed — {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
