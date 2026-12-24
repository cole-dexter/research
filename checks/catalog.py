"""Check first-party Markdown paths and the published manuscript inventory.

Run with python3 -I checks/catalog.py from any checkout. No network required.
"""
from collections import Counter
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
SNAPSHOTS = ROOT / "physics/aklt-square/research/src"
CATALOG = PAPERS / "README.md"


def local_links(page):
    # Inline references in this repository use relative paths without spaces.
    # Ignore code fences, math expressions and third-party source snapshots.
    text = re.sub(r"(?ms)^ *(\x60{3}|~~~).*?^\1.*?$", "", page.read_text())
    text = re.sub(r"\$\$.*?\$\$|\$[^$\n]+\$|\x60[^\x60\n]+\x60", "", text, flags=re.S)
    for ref in re.findall(r"\[[^\[\]\n]+\]\(([^()\s]+)\)", text):
        url = urlsplit(ref)
        if not (url.scheme or url.netloc) and url.path:
            yield unquote(url.path)


def main():
    errors = []
    pages = links = 0
    for page in ROOT.rglob("*.md"):
        if SNAPSHOTS in page.parents or any(part.startswith(".")
                                            for part in page.relative_to(ROOT).parts):
            continue
        pages += 1
        for ref in local_links(page):
            links += 1
            target = (page.parent / ref).resolve()
            if not target.is_relative_to(ROOT) or not target.exists():
                errors.append(f"{page.relative_to(ROOT)} links to missing path {ref}")

    catalog = CATALOG.read_text()
    refs = set(local_links(CATALOG))
    completed = catalog.split("## Published Papers\n", 1)[1].split(
        "## Other repository manuscripts\n", 1)[0]
    titles = re.findall(r"^\| \*\*\[.*?\]\(([\w-]+)\.pdf\)\*\*", completed, re.M)
    slugs = {p.stem for folder in (PAPERS, PAPERS / "arxiv")
             for ext in ("*.pdf", "*.tex") for p in folder.glob(ext)}
    for slug in sorted(slugs):
        for edition in ("", "arxiv/"):
            for ext in ("tex", "pdf"):
                path = f"{edition}{slug}.{ext}"
                file = PAPERS / path
                if path not in refs or not file.is_file():
                    errors.append(f"Unlisted or absent edition {path}")
                elif ext == "pdf" and not file.read_bytes().startswith(b"%PDF-"):
                    errors.append(f"Invalid PDF header {path}")
    for title, count in Counter(titles).items():
        if count != 1 or title not in slugs:
            errors.append(f"Unexpected title entry {title} ({count})")

    published = catalog.split("## Published Papers\n", 1)[1].split("## Verification and rebuilds\n", 1)[0]
    records = re.findall(r"\[alphaXiv\]\((https://www\.alphaxiv\.org/abs/[^)]+)\)", published)
    rows = [line for line in published.splitlines() if line.startswith("| **[")]
    if (len(records) != len(slugs) or len(records) != len(set(records)) or len(records) != len(rows)
            or any(row.count("[alphaXiv](") != 1 for row in rows)):
        errors.append("Check alphaXiv records for missing or duplicate links")
    counts = (len(slugs), len(titles), len(records))
    for count, phrase in zip(counts, ("manuscripts", "papers.", "have a [public alphaXiv")):
        if f"{count} {phrase}" not in catalog:
            errors.append(f"Update the catalog introduction for {count} {phrase}")
    overview = (ROOT / "README.md").read_text()
    if f"**{len(records)} manuscripts on alphaXiv**" not in overview:
        errors.append("Update the alphaXiv count in README.md")
    if f"**{len(titles)} completed answers**" not in overview:
        errors.append("Update the completed paper count in README.md")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"{pages} first-party Markdown documents, {links} local link paths")
    print(f"{len(slugs)} manuscripts in two editions, {len(titles)} completed answers, "
          f"{len(records)} distinct alphaXiv records")


if __name__ == "__main__":
    main()
