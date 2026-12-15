"""Compile local proofs in a fresh directory and check their printed dependencies."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SWITCH_MODULES = (
    "SwitchData", "SwitchGeometry", "SwitchRoutes", "SwitchPlacement",
    "SwitchBoards", "SwitchLocality", "SwitchBits", "SwitchInterior",
    "SwitchAction", "SwitchCounts", "Switches",
)
REACH_MODULES = (
    "ReachBase", "ReachEdges", "ReachNormal", "ReachFinite",
    "ReachLower", "ReachUpper", "ReachCounts", "ReachCoordinates",
    "ReachGridLines", "ReachOne", "ReachIncidence", "ReachMetric",
    "ReachOrdinary", "ReachOtherEdges", "ReachProduct", "ReachIndex",
    "ReachCross", "ReachCrossChanges", "ReachDiagonal", "ReachMatch",
    "ReachSupport", "ReachLift", "ReachClassification",
    "ReachCycleBase", "ReachDegree", "ReachCycle", "Reachability", "ReachExamples",
    "ComponentSums", "ComponentLift", "ComponentTransfer", "ComponentSize",
    "ComponentResults", "RunCount", "IsolatedCount",
    "RunBridgeBase", "RunLayout", "RunBarriers", "RunGaps", "RunLocal",
    "RunEncode", "RunForward", "RunEquality", "RunDecode", "RunGrid",
)


def run(lean, build, file, count, *options):
    result = subprocess.run(
        [lean, *options, file.name], cwd=file.parent, env=dict(os.environ, LEAN_PATH=build),
        encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if "warning:" in result.stdout:
        raise SystemExit(f"Lean reported a warning in {file.name}")
    reports = re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$", result.stdout, re.M)
    if len({name for name, _ in reports}) != count:
        raise SystemExit(f"Expected {count} different axiom reports from {file.name}")
    for name, deps in reports:
        unexpected = set(deps.split(", ")) - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms in {name}: {unexpected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="path to Lean, defaults to LEAN or the command on PATH")
    parser.add_argument("--algebra-only", action="store_true")
    args = parser.parse_args()
    lean = shutil.which(args.lean or os.environ.get("LEAN") or "lean")
    if not lean:
        parser.error("Supply --lean with the path to the Lean executable.")
    lean = str(Path(lean).absolute())
    required = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf-8")
    print(version, end="", flush=True)
    if f"version {required}," not in version:
        parser.error(f"Expected Lean {required} in this project.")
    scratch = ROOT.parents[1] / "work"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as build:
        run(lean, build, ROOT / "CoefficientAlgebra.lean", 9)
        if not args.algebra_only:
            prior = ROOT / "previous"
            run(lean, build, prior / "DiagonalGrid.lean", 10,
                "-o", str(Path(build) / "DiagonalGrid.olean"))
            run(lean, build, prior / "Review403080.lean", 5,
                "-o", str(Path(build) / "Review403080.olean"))
            for module in SWITCH_MODULES:
                run(lean, build, ROOT / f"{module}.lean", 0,
                    "-o", str(Path(build) / f"{module}.olean"))
            run(lean, build, ROOT / "ReviewSwitches.lean", 31)
            for module in REACH_MODULES:
                run(lean, build, ROOT / f"{module}.lean", 0,
                    "-o", str(Path(build) / f"{module}.olean"))
            run(lean, build, ROOT / "ReviewReachability.lean", 33,
                "-o", str(Path(build) / "ReviewReachability.olean"))
            run(lean, build, ROOT / "AuditComponents.lean", 12)
            run(lean, build, ROOT / "AuditFast.lean", 24)
            run(lean, build, ROOT / "ReviewComponents.lean", 4)
    print("All requested files compiled. Only allowed axioms appeared in the reports.")


if __name__ == "__main__":
    main()
