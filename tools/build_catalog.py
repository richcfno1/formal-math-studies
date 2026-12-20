#!/usr/bin/env python3
"""Build the static GitHub Pages catalog site (index.html, catalog.json, catalog.csv).

Outputs to --out-dir (default: _site/), leaving tracked repository files untouched
so concurrent study PRs never conflict on shared generated files.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import collections
import csv
import io
import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
STUDIES_DIR = REPO_ROOT / "studies"
DOCS_INDEX = REPO_ROOT / "docs" / "index.html"
DEFAULT_REPO_URL = "https://github.com/richcfno1/formal-math-studies"


def detect_repo_url(explicit: str | None) -> str:
    if explicit:
        return explicit.rstrip("/")
    gh_repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if gh_repo and "/" in gh_repo:
        server = os.environ.get("GITHUB_SERVER_URL", "https://github.com").rstrip("/")
        return f"{server}/{gh_repo}"
    try:
        out = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "remote", "get-url", "origin"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if out.startswith("git@github.com:"):
            out = "https://github.com/" + out[len("git@github.com:") :]
        if out.endswith(".git"):
            out = out[:-4]
        if out.startswith("https://") or out.startswith("http://"):
            return out.rstrip("/")
    except Exception:
        pass
    return DEFAULT_REPO_URL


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


def build_index_json(records: list[dict[str, Any]], repo_url: str, default_branch: str) -> str:
    by_verdict = collections.Counter(r.get("verdict", "unknown") for r in records)
    by_kind = collections.Counter(r.get("kind", "unknown") for r in records)
    by_novelty = collections.Counter(r.get("novelty_status", "unknown") for r in records)
    by_model = collections.Counter(
        m for r in records for m in r.get("ai_research", {}).get("models", [])
    )

    payload = {
        "schema_version": 1,
        "repo_url": repo_url,
        "default_branch": default_branch,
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


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Build the static catalog site (index.html, catalog.json, catalog.csv) into --out-dir."
    )
    parser.add_argument(
        "--out-dir",
        default="_site",
        help="Output directory for generated site files (default: _site, git-ignored).",
    )
    parser.add_argument(
        "--repo-url",
        default=None,
        help="GitHub repository base URL embedded in catalog.json for source links.",
    )
    parser.add_argument(
        "--branch",
        default="main",
        help="Default branch name used for GitHub blob links (default: main).",
    )
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = REPO_ROOT / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    repo_url = detect_repo_url(args.repo_url)
    records = collect_studies()

    (out_dir / "catalog.json").write_text(
        build_index_json(records, repo_url=repo_url, default_branch=args.branch),
        encoding="utf-8",
        newline="\n",
    )
    (out_dir / "catalog.csv").write_text(
        build_index_csv(records),
        encoding="utf-8",
        newline="\n",
    )
    if DOCS_INDEX.is_file():
        shutil.copy2(DOCS_INDEX, out_dir / "index.html")
    (out_dir / ".nojekyll").write_text("", encoding="utf-8", newline="\n")

    print(f"Built static catalog site in {out_dir} ({len(records)} study/studies).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
