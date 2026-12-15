"""Compile the switch proofs from scratch and audit the named axiom reports."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {"SwitchNet." + s for s in (
    "pivot", "mobile_stable", "mobile_free", "access", "connect_free",
    "necessary", "sufficient", "reach_iff", "forest_reach_iff", "round_eq",
    "test_correct", "canonical_linear", "linear_route", "Sharp.join_free", "sharp_route",
    "Star.compatible", "Star.marked", "Star.same", "Star.progress", "Star.lower", "Star.tight",
)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Lean executable, defaults to LEAN or lean on PATH")
    args = parser.parse_args()
    lean = shutil.which(args.lean or os.environ.get("LEAN") or "lean")
    if not lean:
        parser.error("Supply --lean with a path to Lean 4.36.0.")
    lean = str(Path(lean).absolute())
    required = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf-8")
    print(version, end="", flush=True)
    if f"version {required}," not in version:
        parser.error(f"Expected Lean {required} in this project.")
    seen = set()
    with TemporaryDirectory() as build:
        modules = ("Pivot", "SwitchCore", "SwitchReach", "SwitchLinear", "SwitchSharp", "SwitchStar")
        for module in modules:
            options = [] if module in {"SwitchLinear", "SwitchStar"} else [
                "-o", str(Path(build) / (module + ".olean"))]
            run = subprocess.run(
                [lean, *options, module + ".lean"], cwd=ROOT,
                env=dict(os.environ, LEAN_PATH=build), encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if "warning:" in run.stdout:
                raise SystemExit(f"Lean reported a warning in {module}.")
            for name, deps in re.findall(
                r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",
                run.stdout, re.M,
            ):
                if name in seen:
                    raise SystemExit(f"Duplicate report for {name}.")
                seen.add(name)
                unexpected = set(deps.split(", ")) - ALLOWED if deps else set()
                if unexpected:
                    raise SystemExit(f"Unexpected axioms in {name}: {unexpected}")
    if seen != NAMES:
        raise SystemExit(f"Report names differ by {seen ^ NAMES}")
    print(f"All {len(seen)} reports passed.")


if __name__ == "__main__":
    main()
