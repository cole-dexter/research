"""Check the finite-range theorem in a Lake environment with the pinned Mathlib."""
# Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

import generate_primes
import generate_windows


def verify(build):
    source = Path(__file__).resolve().parent
    certificates = json.loads((source / "certificates.json").read_text())
    factors = certificates["repunit_factors"]
    generate_primes.generate(certificates, build)
    windows = generate_windows.generate(factors, build)
    modules = ["WindowCore", "WindowSearch", "PrimeCertificates", "RangeCriterion", "Results"]
    for module in modules:
        source_file = (
            source.parent / "OEIS-A402459-ternary-finite-range.lean"
            if module == "Results" else source / f"{module}.lean"
        )
        shutil.copyfile(source_file, build / f"{module}.lean")

    # Lake can report relative paths. Resolve them before changing directory.
    lake_paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    paths = [str(build)] + [str(Path(p).resolve()) for p in lake_paths if p]
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    primes = [f"Primes{length}" for length in sorted(map(int, factors))]
    for module in [*modules[:-1], *primes, *windows, "Results"]:
        print(f"Checking {module}", flush=True)
        subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"],
            cwd=build, env=environment, check=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="retain all generated proofs and checked modules")
    arguments = parser.parse_args()
    if arguments.build_dir:
        build = arguments.build_dir.resolve()
        build.mkdir(exist_ok=True, parents=True)
        verify(build)
    else:
        with tempfile.TemporaryDirectory(prefix="ternary-square-range-") as directory:
            verify(Path(directory))
