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
# Explicit sole-author submissions retained in their research directories.
# Do not fabricate a second edition or duplicate the publication files.
SINGLE_EDITIONS = {
    "../physics/multiplane-lens-images/paper/lens_images.pdf":
        ("../physics/multiplane-lens-images/paper/lens_images_arxiv_source.tar.gz",
         "../physics/multiplane-lens-images/lens_images_data.zip"),
    "../preprints/noaa-daily-rain-errors/cpc_unified_rain.pdf": (
        "../preprints/noaa-daily-rain-errors/cpc_unified_rain_arxiv_source.tar.gz",
        "../preprints/noaa-daily-rain-errors/cpc_unified_rain_data.zip",
    ),
    "../preprints/noaa-daily-temperature-errors/cpc_temperature_errors.pdf": (
        "../preprints/noaa-daily-temperature-errors/cpc_temperature_errors_arxiv_source.tar.gz",
        "../preprints/noaa-daily-temperature-errors/cpc_temperature_errors_reproduction.zip",
    ),
    "../preprints/noaa-monthly-temperature-break/ghcn_cams_break.pdf": (
        "../preprints/noaa-monthly-temperature-break/ghcn_cams_break_arxiv_source.tar.gz",
        "../preprints/noaa-monthly-temperature-break/ghcn_cams_break_replication.zip",
    ),
    "../preprints/fao-dr-congo-crops/dr_congo_crops.pdf": (
        "../preprints/fao-dr-congo-crops/dr_congo_crops_arxiv_source.tar.gz",
        "../preprints/fao-dr-congo-crops/dr_congo_crops_replication.zip",
    ),
    "../preprints/gbif-taxonomy-change/gbif_taxonomy_switch.pdf": (
        "../preprints/gbif-taxonomy-change/gbif_taxonomy_switch_arxiv_source.tar.gz",
        "../preprints/gbif-taxonomy-change/gbif_taxonomy_switch_reproducibility.zip",
    ),
    "../preprints/pulsar-glitch-sizes/pulsar_glitch_sizes.pdf": (
        "../preprints/pulsar-glitch-sizes/pulsar_glitch_sizes_arxiv_source.tar.gz",
        "../preprints/pulsar-glitch-sizes/pulsar_glitch_sizes_replication.zip",
    ),
    "../preprints/relativistic-three-body-orbits/relativistic_orbits.pdf": (
        "../preprints/relativistic-three-body-orbits/relativistic_orbits_arxiv_source.tar.gz",
        "../preprints/relativistic-three-body-orbits/relativistic_orbits_reproduction.zip",
    ),
    "../preprints/noaa-tidal-flood-baseline/tidal_baseline_flood_days.pdf": (
        "../preprints/noaa-tidal-flood-baseline/tidal_baseline_flood_days_arxiv_source.tar.gz",
        "../preprints/noaa-tidal-flood-baseline/tidal_baseline_flood_days_reproduction.zip",
    ),
    "../preprints/usgs-aftershock-forecasts/aftershock_forecast_archive.pdf": (
        "../preprints/usgs-aftershock-forecasts/aftershock_forecast_archive_arxiv_source.tar.gz",
        "../preprints/usgs-aftershock-forecasts/aftershock_forecast_archive_replication.zip",
    ),
}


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
        "## Verification and rebuilds\n", 1)[0]
    titles = re.findall(r"^\| \*\*\[.*?\]\(([^)]+\.pdf)\)\*\*", completed, re.M)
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
    for pdf, supporting_files in SINGLE_EDITIONS.items():
        for path in (pdf, *supporting_files):
            file = PAPERS / path
            if path not in refs or not file.is_file():
                errors.append(f"Unlisted or absent single edition {path}")
            elif path.endswith(".pdf") and not file.read_bytes().startswith(b"%PDF-"):
                errors.append(f"Invalid PDF header {path}")
    expected_titles = {f"{slug}.pdf" for slug in slugs} | SINGLE_EDITIONS.keys()
    for title, count in Counter(titles).items():
        if count != 1 or title not in expected_titles:
            errors.append(f"Unexpected title entry {title} ({count})")
    for title in sorted(expected_titles - set(titles)):
        errors.append(f"Missing title entry {title}")

    records = re.findall(r"\[alphaXiv\]\((https://www\.alphaxiv\.org/abs/[^)]+)\)", completed)
    rows = [line for line in completed.splitlines() if line.startswith("| **[")]
    if (len(records) != len(expected_titles) or len(records) != len(set(records)) or len(records) != len(rows)
            or any(row.count("[alphaXiv](") != 1 for row in rows)):
        errors.append("Check alphaXiv records for missing or duplicate links")
    counts = (len(expected_titles), len(titles), len(records))
    for count, phrase in zip(counts, ("manuscripts", "papers.", "have a [public alphaXiv")):
        if f"{count} {phrase}" not in catalog:
            errors.append(f"Update the catalog introduction for {count} {phrase}")
    doi_records = re.findall(r"\[DOI \(v\d+\)\]\((https://doi\.org/10\.5281/zenodo\.\d+)\)", completed)
    if len(doi_records) != len(set(doi_records)) or f"For {len(doi_records)} preprints" not in catalog:
        errors.append("Check Zenodo DOI records and catalog count")
    overview = (ROOT / "README.md").read_text()
    if f"[{len(doi_records)} of these preprints]" not in overview:
        errors.append("Update the Zenodo preprint count in README.md")
    if f"**{len(records)} manuscripts on alphaXiv**" not in overview:
        errors.append("Update the alphaXiv count in README.md")
    if f"**{len(titles)} completed manuscripts**" not in overview:
        errors.append("Update the completed paper count in README.md")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"{pages} first-party Markdown documents, {links} local link paths")
    print(f"{len(slugs)} manuscripts in two editions, {len(SINGLE_EDITIONS)} sole-author submission(s), "
          f"{len(titles)} completed manuscripts, {len(records)} distinct alphaXiv records, "
          f"{len(doi_records)} version-specific Zenodo DOIs")


if __name__ == "__main__":
    main()
