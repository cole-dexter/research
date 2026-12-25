"""Check the two Left to Solve manifests against the committed research tree."""

import json
import posixpath
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def git(*args):
    return subprocess.check_output(["git", "-C", str(HERE), *args])


def manifest(name):
    return json.loads(git("show", f"HEAD:left-to-solve/{name}"))


def main():
    tree = {}
    for item in git("ls-tree", "-rz", "--full-tree", "HEAD").split(b"\0"):
        if item:
            fields, path = item.split(b"\t", 1)
            tree[path.decode()] = fields.split()[2].decode()

    errors = []
    lean = set()

    def check(record, expected):
        path = posixpath.normpath("left-to-solve/" + record["mirror"])
        actual = tree.get(path)
        if actual != expected:
            errors.append(f"{path} expected {expected}, found {actual or 'missing'}")
        if path.endswith(".lean"):
            lean.add(expected)

    prs = manifest("submissions.json")["pull_requests"]
    versions = manifest("history/versions.json")["files"]
    for pr in prs:
        for file in pr["files"]:
            check(file, file["git_blob"])
    for version in versions:
        if "edited_blob" in version and not version["original"].endswith(".md"):
            errors.append(f"Unexpected edit to {version['original']}")
        check(version, version.get("edited_blob", version["blob"]))

    if len({pr["number"] for pr in prs}) != len(prs):
        errors.append("Repeated PR number")
    if len({v["blob"] for v in versions}) != len(versions):
        errors.append("Repeated fork version")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Verified {sum(len(pr['files']) for pr in prs)} files from {len(prs)} PRs")
    print(f"Verified {len(versions)} fork versions including "
          f"{sum('edited_blob' in v for v in versions)} edited Markdown files")
    print(f"Found {len(lean)} distinct Lean blobs across both manifests")


if __name__ == "__main__":
    main()
