"""Replay the eight Lean modules and audit their public theorem dependencies."""
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN", "lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "FuelSchedulesAndEndpoint": 10,
    "HollowTerminalInterpolation": 20,
    "StabilityAndApplications": 23,
    "SequelRegularityAndProducts": 12,
    "SharpTriangleRecords": 4,
    "CoherentOptimizationAndApplications": 13,
    "EvenDimensionalSkeletonAndJoins": 6,
    "JoinObstructions": 12,
}


def replay(module, count):
    source = HERE / (module + ".lean")
    names = re.findall(r"^theorem (\S+)", source.read_text(encoding="utf-8"), re.M)
    expected = {"PlanarTriangulation.MixedSubdivision." + module + "." + name
                for name in names}
    if len(expected) != count:
        raise SystemExit(f"Expected {count} public theorem declarations in {module}.")
    proc = subprocess.run(
        [LEAN, "-R", str(HERE), "-DwarningAsError=true", str(source)],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
    )
    if proc.returncode:
        raise SystemExit(proc.stdout)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout)
    if {name for name, _ in reports} != expected:
        raise SystemExit(f"Unexpected axiom report for {module}\n{proc.stdout}")
    for name, deps in reports:
        extra = {item.strip() for item in deps.split(",")} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"{source.name}: {count} public theorems checked", flush=True)


if __name__ == "__main__":
    subprocess.run([LEAN, "--version"], check=True)
    for name, total in MODULES.items():
        replay(name, total)
    print(f"Checked the axiom reports of {sum(MODULES.values())} public theorems.")
