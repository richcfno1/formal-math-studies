#!/usr/bin/env python3
"""Scaffold a new self-contained study directory under studies/<slug>/."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import shutil
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TEMPLATE_DIR = REPO_ROOT / "templates" / "study-template"
STUDIES_DIR = REPO_ROOT / "studies"
SLUG_RE = re.compile(r"^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$")


def validate_slug(slug: str) -> None:
    if not (3 <= len(slug) <= 64) or not SLUG_RE.match(slug):
        raise SystemExit(
            f"Invalid slug '{slug}'.\n"
            "Rules: lowercase ASCII kebab-case, 3-64 chars, must start with a letter "
            "(regex: ^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$). Numeric prefixes like '01-foo' are forbidden."
        )


def slug_to_namespace(slug: str) -> str:
    return "".join(part.capitalize() for part in slug.split("-"))


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Create a new study skeleton under studies/<slug>/ from templates/study-template/."
    )
    parser.add_argument("slug", help="Descriptive lowercase kebab-case slug (no leading numbers).")
    parser.add_argument("--title", default=None, help="Concise English title for metadata.json and README.md.")
    parser.add_argument(
        "--model",
        action="append",
        choices=["gemini", "chatgpt", "claude", "other"],
        help="AI model family used (repeatable; defaults to gemini).",
    )
    args = parser.parse_args()

    slug = args.slug.strip()
    validate_slug(slug)

    if not TEMPLATE_DIR.is_dir():
        raise SystemExit(f"Template directory not found: {TEMPLATE_DIR}")

    target_dir = STUDIES_DIR / slug
    if target_dir.exists():
        raise SystemExit(f"Study directory already exists: {target_dir}")

    shutil.copytree(TEMPLATE_DIR, target_dir)

    # Remove .gitkeep placeholders copied from the template.
    for keep in target_dir.rglob(".gitkeep"):
        keep.unlink()

    today = dt.date.today().isoformat()
    namespace = slug_to_namespace(slug)
    title = args.title or " ".join(w.capitalize() for w in slug.split("-"))
    models = sorted(set(args.model)) if args.model else ["gemini"]

    # Update metadata.json
    meta_path = target_dir / "metadata.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    meta["slug"] = slug
    meta["title"] = title
    meta["ai_research"]["models"] = models
    meta["lean"]["main_theorems"] = [f"{namespace}.main_theorem"]
    meta["literature_search"]["checked_date"] = today
    meta["verification"]["last_verified"] = today
    meta_path.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")

    # Update README.md
    readme_path = target_dir / "README.md"
    readme = readme_path.read_text(encoding="utf-8")
    readme = readme.replace("<Study Title>", title)
    readme = readme.replace("<slug>", slug)
    readme = readme.replace("YYYY-MM-DD", today)
    readme_path.write_text(readme, encoding="utf-8", newline="\n")

    # Update template Lean files with namespace derived from slug
    for lean_name in ("Main.lean", "Audit.lean"):
        lean_path = target_dir / "lean" / lean_name
        if lean_path.is_file():
            text = lean_path.read_text(encoding="utf-8").replace("StudyName", namespace)
            lean_path.write_text(text, encoding="utf-8", newline="\n")

    # Update writeup heading
    main_md = target_dir / "writeup" / "main.md"
    if main_md.is_file():
        main_md.write_text(
            main_md.read_text(encoding="utf-8").replace("<Study Title>", title),
            encoding="utf-8",
            newline="\n",
        )

    print(f"Created study skeleton at: {target_dir.relative_to(REPO_ROOT).as_posix()}")
    print("Next steps:")
    print(f"  1. Write your complete Lean 4 formalization in studies/{slug}/lean/ (no drafts or sorry).")
    print(f"  2. Complete studies/{slug}/metadata.json, README.md, and writeup/*.md (Markdown only, no PDFs).")
    print(f"  3. Run: python -B tools/verify_study.py studies/{slug}")
    print("  4. Run: python -B tools/validate_repo.py --strict-clean")
    print("  5. Commit only studies/<slug>/ (do not edit root README.md or commit _site/ or catalog/).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
