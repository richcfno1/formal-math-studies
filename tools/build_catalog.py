#!/usr/bin/env python3
"""Generate catalog/index.json, catalog/index.csv, and update the README.md catalog section.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import collections
import csv
import io
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
STUDIES_DIR = REPO_ROOT / "studies"
CATALOG_DIR = REPO_ROOT / "catalog"
README_PATH = REPO_ROOT / "README.md"

START_MARKER = "<!-- CATALOG:START -->"
END_MARKER = "<!-- CATALOG:END -->"


def collect_studies() -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    if not STUDIES_DIR.is_dir():
        return records

    for entry in sorted(STUDIES_DIR.iterdir(), key=lambda p: p.name):
        if not entry.is_dir():
            continue
        meta_path = entry / "metadata.json"
        if not meta_path.is_file():
            continue
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        records.append(meta)
    return records


def build_index_json(records: list[dict[str, Any]]) -> str:
    by_verdict = collections.Counter(r.get("verdict", "unknown") for r in records)
    by_kind = collections.Counter(r.get("kind", "unknown") for r in records)
    by_novelty = collections.Counter(r.get("novelty_status", "unknown") for r in records)
    by_model = collections.Counter(
        m for r in records for m in r.get("ai_research", {}).get("models", [])
    )

    payload = {
        "schema_version": 1,
        "stats": {
            "total": len(records),
            "by_verdict": dict(sorted(by_verdict.items())),
            "by_kind": dict(sorted(by_kind.items())),
            "by_novelty_status": dict(sorted(by_novelty.items())),
            "by_ai_model": dict(sorted(by_model.items())),
        },
        "studies": records,
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def build_index_csv(records: list[dict[str, Any]]) -> str:
    buf = io.StringIO()
    fieldnames = [
        "slug",
        "title",
        "kind",
        "verdict",
        "novelty_status",
        "ai_models",
        "source_authors",
        "source_venue",
        "source_reference",
        "source_url",
        "entry_file",
        "main_theorems",
        "nanoda_checked",
        "last_verified",
        "tags",
    ]
    writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator="\n")
    writer.writeheader()
    for r in records:
        src = r.get("source", {})
        lean = r.get("lean", {})
        ver = r.get("verification", {})
        writer.writerow(
            {
                "slug": r.get("slug", ""),
                "title": r.get("title", ""),
                "kind": r.get("kind", ""),
                "verdict": r.get("verdict", ""),
                "novelty_status": r.get("novelty_status", ""),
                "ai_models": ";".join(r.get("ai_research", {}).get("models", [])),
                "source_authors": "; ".join(src.get("authors", [])),
                "source_venue": src.get("venue", ""),
                "source_reference": src.get("reference", ""),
                "source_url": src.get("url", ""),
                "entry_file": lean.get("entry_file", ""),
                "main_theorems": ";".join(lean.get("main_theorems", [])),
                "nanoda_checked": str(bool(ver.get("nanoda_checked", False))).lower(),
                "last_verified": ver.get("last_verified", ""),
                "tags": ";".join(r.get("tags", [])),
            }
        )
    return buf.getvalue()


def build_readme_block(records: list[dict[str, Any]]) -> str:
    if not records:
        return (
            "_No studies have been merged yet. "
            "Run `python tools/build_catalog.py` after adding studies under `studies/<slug>/`._"
        )

    by_verdict = collections.Counter(r.get("verdict", "unknown") for r in records)
    summary_parts = [f"**{len(records)}** total"]
    for verdict in ("proved", "disproved", "disproved-with-nuance", "nuanced", "resolved", "partial"):
        if by_verdict.get(verdict):
            summary_parts.append(f"{by_verdict[verdict]} `{verdict}`")

    lines = [
        " · ".join(summary_parts) + " — browse interactively in [docs/index.html](docs/index.html) or [catalog/index.json](catalog/index.json).",
        "",
        "| Study | Verdict | Novelty | Primary Source | AI Models | Lean & Notes |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for r in records:
        slug = r["slug"]
        label = r.get("title", slug)
        verdict = f"`{r.get('verdict', '')}`"
        novelty = f"`{r.get('novelty_status', '')}`"
        src = r.get("source", {})
        authors = ", ".join(src.get("authors", [])[:2])
        if len(src.get("authors", [])) > 2:
            authors += " et al."
        src_text = f"[{authors}, {src.get('reference', '')}]({src.get('url', '')})"
        models = ", ".join(r.get("ai_research", {}).get("models", []))
        entry = r.get("lean", {}).get("entry_file", "lean/Audit.lean")
        links = f"[Lean](studies/{slug}/{entry}) · [Audit](studies/{slug}/verification/audit.txt)"
        if (STUDIES_DIR / slug / "writeup" / "main.md").is_file():
            links += f" · [Notes](studies/{slug}/writeup/main.md)"
        lines.append(f"| [{label}](studies/{slug}/README.md) | {verdict} | {novelty} | {src_text} | {models} | {links} |")
    return "\n".join(lines)


def update_readme(readme_text: str, block: str) -> str:
    if START_MARKER not in readme_text or END_MARKER not in readme_text:
        raise SystemExit(f"README.md must contain both {START_MARKER} and {END_MARKER}.")
    before, rest = readme_text.split(START_MARKER, 1)
    _, after = rest.split(END_MARKER, 1)
    return f"{before}{START_MARKER}\n{block}\n{END_MARKER}{after}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Build catalog JSON/CSV and update README.md table.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check whether catalog files and README.md are up to date without modifying them (for CI).",
    )
    args = parser.parse_args()

    records = collect_studies()
    index_json_text = build_index_json(records)
    index_csv_text = build_index_csv(records)
    readme_old = README_PATH.read_text(encoding="utf-8")
    readme_new = update_readme(readme_old, build_readme_block(records))

    CATALOG_DIR.mkdir(exist_ok=True)
    json_path = CATALOG_DIR / "index.json"
    csv_path = CATALOG_DIR / "index.csv"

    if args.check:
        stale: list[str] = []
        if not json_path.is_file() or json_path.read_text(encoding="utf-8") != index_json_text:
            stale.append("catalog/index.json")
        if not csv_path.is_file() or csv_path.read_text(encoding="utf-8") != index_csv_text:
            stale.append("catalog/index.csv")
        if readme_old != readme_new:
            stale.append("README.md")
        if stale:
            print(f"ERROR: out-of-date generated catalog files: {', '.join(stale)}", file=sys.stderr)
            print("Run: python tools/build_catalog.py", file=sys.stderr)
            return 1
        print(f"OK: catalog is up to date ({len(records)} study/studies).")
        return 0

    json_path.write_text(index_json_text, encoding="utf-8", newline="\n")
    csv_path.write_text(index_csv_text, encoding="utf-8", newline="\n")
    README_PATH.write_text(readme_new, encoding="utf-8", newline="\n")
    print(f"Built catalog/index.json, catalog/index.csv, and updated README.md ({len(records)} study/studies).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
