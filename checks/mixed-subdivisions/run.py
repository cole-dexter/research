"""Run the twelve checks for Papers I–IV with assertions enabled."""
from pathlib import Path
import subprocess
import sys

CHECKS = (
    ("I", ("terminal-check", "staircase")),
    ("II", ("seven-points", "table-nine", "check_triangle_records")),
    ("III", ("two-paths", "verify_oriented_cells", "root-branches")),
    ("IV", ("even_obstruction", "projective_examples", "four-dimensional", "flag-examples")),
)


if __name__ == "__main__":
    for paper, names in CHECKS:
        for name in names:
            path = Path(__file__).with_name(name + ".py")
            print(f"\nPaper {paper} · {path.name}", flush=True)
            subprocess.run([sys.executable, "-I", "-B", str(path)], check=True)
    print(f"\nAll {sum(len(names) for _, names in CHECKS)} checks passed.")
