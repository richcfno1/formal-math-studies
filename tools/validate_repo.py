#!/usr/bin/env python3
"""Validate repository layout, metadata schema, Lean soundness rules, and SHA-256 checksums.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
STUDIES_DIR = REPO_ROOT / "studies"

SLUG_RE = re.compile(r"^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
URL_RE = re.compile(r"^https?://\S+$")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")
TAG_RE = re.compile(r"^[a-z][a-z0-9-]*$")
SHA256_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")

FORBIDDEN_TOP_DIRS = {"drafts", "appendices"}
ALLOWED_STUDY_SUBDIRS = {"lean", "writeup", "verification", "scripts", "data", "notes"}
IGNORED_WALK_DIRS = {".git", ".tools", "__pycache__"}
FORBIDDEN_BUILD_DIRS = {".lake", ".build", "tmp", "_site", "catalog"}
FORBIDDEN_EXTENSIONS = {".pdf", ".zip", ".7z", ".olean", ".ilean", ".ndjson", ".trace", ".hash"}
FORBIDDEN_DOUBLE_EXTENSIONS = (".tar.gz", ".tar.xz", ".tar.bz2")
MAX_FILE_BYTES = 20 * 1024 * 1024  # 20 MB ceiling for any file in studies/

ALLOWED_KINDS = {"conjecture", "open-problem", "definition-audit", "known-theorem"}
ALLOWED_VERDICTS = {"proved", "disproved", "disproved-with-nuance", "nuanced", "resolved", "partial"}
ALLOWED_NOVELTY = {"unverified-novel", "prior-art-found", "reproof"}
ALLOWED_MODELS = {"gemini", "chatgpt", "claude", "other"}
ALLOWED_BUILD_MODES = {"direct", "lake", "custom"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_LEAN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by)\b"
)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
STD_IMPORT_ROOTS = {"Init", "Std", "Lean", "Lake"}
MATHLIB_IMPORT_ROOTS = {
    "Mathlib",
    "Aesop",
    "Batteries",
    "Qq",
    "ProofWidgets",
    "ImportGraph",
    "Plausible",
}

REQUIRED_META_KEYS = {
    "slug",
    "title",
    "kind",
    "verdict",
    "novelty_status",
    "source",
    "ai_research",
    "lean",
    "verification",
    "tags",
}
ALLOWED_META_KEYS = REQUIRED_META_KEYS | {
    "$schema",
    "summary",
    "prior_art",
    "literature_search",
    "related_studies",
    "audit_notes",
}


class ValidationReport:
    def __init__(self) -> None:
        self.errors: list[str] = []
        self.warnings: list[str] = []

    def error(self, msg: str) -> None:
        self.errors.append(msg)

    def warn(self, msg: str) -> None:
        self.warnings.append(msg)


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean line comments (--), nested block comments (/- ... -/), and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            # Line comment until newline
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def check_root_policies(report: ValidationReport, strict_clean: bool) -> None:
    license_path = REPO_ROOT / "LICENSE"
    if not license_path.is_file():
        report.error("Missing root LICENSE file (must be Apache-2.0).")
    else:
        lic = license_path.read_text(encoding="utf-8", errors="replace")
        if "Apache License" not in lic or "Version 2.0" not in lic:
            report.error("Root LICENSE must be Apache License Version 2.0.")

    for forbidden_dir in FORBIDDEN_TOP_DIRS:
        if (REPO_ROOT / forbidden_dir).exists():
            report.error(
                f"Forbidden top-level directory '{forbidden_dir}/' exists. "
                "All completed studies must live in studies/<slug>/; drafts and appendices are disallowed."
            )

    if not STUDIES_DIR.is_dir():
        report.error("Missing required top-level directory 'studies/'.")

    # Walk repository to catch forbidden artifacts (PDFs, ZIPs, build caches, etc.)
    for path in REPO_ROOT.rglob("*"):
        rel = path.relative_to(REPO_ROOT)
        parts = rel.parts
        if any(p in IGNORED_WALK_DIRS for p in parts):
            continue

        if path.is_dir():
            if path.name in FORBIDDEN_BUILD_DIRS:
                msg = f"Build/temporary directory should not be in repository: {rel.as_posix()}/"
                if strict_clean:
                    report.error(msg)
                else:
                    report.warn(msg)
            continue

        if any(p in FORBIDDEN_BUILD_DIRS for p in parts[:-1]):
            continue

        lower_name = path.name.lower()
        if path.suffix.lower() in FORBIDDEN_EXTENSIONS or any(
            lower_name.endswith(ext) for ext in FORBIDDEN_DOUBLE_EXTENSIONS
        ):
            report.error(f"Forbidden file type in repository: {rel.as_posix()}")

        if parts and parts[0] == "studies":
            size = path.stat().st_size
            if size > MAX_FILE_BYTES:
                report.error(
                    f"File exceeds {MAX_FILE_BYTES // (1024 * 1024)} MB limit: "
                    f"{rel.as_posix()} ({size / (1024 * 1024):.2f} MB)"
                )


def _check_str(val: Any, ctx: str, report: ValidationReport, min_len: int = 1) -> bool:
    if not isinstance(val, str) or len(val) < min_len:
        report.error(f"{ctx}: must be a string with length >= {min_len}.")
        return False
    return True


def validate_metadata(study_dir: Path, meta_path: Path, report: ValidationReport) -> dict[str, Any] | None:
    slug_dir = study_dir.name
    ctx = f"studies/{slug_dir}/metadata.json"
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
    except Exception as exc:
        report.error(f"{ctx}: invalid JSON ({exc}).")
        return None

    if not isinstance(meta, dict):
        report.error(f"{ctx}: root JSON value must be an object.")
        return None

    missing = REQUIRED_META_KEYS - set(meta.keys())
    if missing:
        report.error(f"{ctx}: missing required fields: {sorted(missing)}")
    unknown = set(meta.keys()) - ALLOWED_META_KEYS
    if unknown:
        report.error(f"{ctx}: unknown top-level fields: {sorted(unknown)}")

    slug = meta.get("slug")
    if slug != slug_dir:
        report.error(f"{ctx}: 'slug' ({slug!r}) must match directory name ({slug_dir!r}).")

    # title & summary
    _check_str(meta.get("title"), f"{ctx}.title", report, min_len=3)
    if "summary" in meta:
        _check_str(meta["summary"], f"{ctx}.summary", report, min_len=10)

    # enums
    if meta.get("kind") not in ALLOWED_KINDS:
        report.error(f"{ctx}: 'kind' must be one of {sorted(ALLOWED_KINDS)}.")
    if meta.get("verdict") not in ALLOWED_VERDICTS:
        report.error(f"{ctx}: 'verdict' must be one of {sorted(ALLOWED_VERDICTS)} (drafts are forbidden).")
    if meta.get("novelty_status") not in ALLOWED_NOVELTY:
        report.error(f"{ctx}: 'novelty_status' must be one of {sorted(ALLOWED_NOVELTY)}.")

    # prior_art
    prior_art = meta.get("prior_art", [])
    if not isinstance(prior_art, list):
        report.error(f"{ctx}: 'prior_art' must be an array.")
    else:
        if meta.get("novelty_status") == "prior-art-found" and len(prior_art) == 0:
            report.error(f"{ctx}: 'prior_art' must be non-empty when novelty_status is 'prior-art-found'.")
        if (
            meta.get("novelty_status") == "reproof"
            and len(prior_art) == 0
            and len(meta.get("related_studies", []) if isinstance(meta.get("related_studies"), list) else []) == 0
        ):
            report.error(
                f"{ctx}: when novelty_status is 'reproof', at least one of 'prior_art' or 'related_studies' must be non-empty."
            )
        for idx, item in enumerate(prior_art):
            if not isinstance(item, dict) or (set(item.keys()) - {"citation", "url", "note"}):
                report.error(f"{ctx}.prior_art[{idx}]: invalid object shape.")
                continue
            _check_str(item.get("citation"), f"{ctx}.prior_art[{idx}].citation", report, min_len=3)
            url = item.get("url")
            if not isinstance(url, str) or not URL_RE.match(url):
                report.error(f"{ctx}.prior_art[{idx}].url: must be an http(s) URL.")

    # source
    src = meta.get("source")
    if not isinstance(src, dict):
        report.error(f"{ctx}: 'source' must be an object.")
    else:
        if set(src.keys()) - {"authors", "venue", "reference", "url", "doi"}:
            report.error(f"{ctx}.source: contains unknown keys.")
        authors = src.get("authors")
        if not isinstance(authors, list) or not authors or not all(isinstance(a, str) and a for a in authors):
            report.error(f"{ctx}.source.authors: must be a non-empty list of non-empty strings.")
        _check_str(src.get("venue"), f"{ctx}.source.venue", report, min_len=2)
        _check_str(src.get("reference"), f"{ctx}.source.reference", report, min_len=2)
        url = src.get("url")
        if not isinstance(url, str) or not URL_RE.match(url):
            report.error(f"{ctx}.source.url: must be a valid http(s) URL.")

    # literature_search (optional)
    if "literature_search" in meta:
        ls = meta["literature_search"]
        if not isinstance(ls, dict) or set(ls.keys()) != {"checked_date", "notes"}:
            report.error(f"{ctx}.literature_search: must have exact keys 'checked_date' and 'notes'.")
        else:
            if not isinstance(ls.get("checked_date"), str) or not DATE_RE.match(ls["checked_date"]):
                report.error(f"{ctx}.literature_search.checked_date: must match YYYY-MM-DD.")
            _check_str(ls.get("notes"), f"{ctx}.literature_search.notes", report, min_len=5)

    # ai_research
    ai = meta.get("ai_research")
    if not isinstance(ai, dict):
        report.error(f"{ctx}: 'ai_research' must be an object.")
    else:
        if set(ai.keys()) - {"models", "details"}:
            report.error(f"{ctx}.ai_research: allows only 'models' and 'details'.")
        models = ai.get("models")
        if (
            not isinstance(models, list)
            or not models
            or len(set(models)) != len(models)
            or not all(m in ALLOWED_MODELS for m in models)
        ):
            report.error(f"{ctx}.ai_research.models: non-empty unique subset of {sorted(ALLOWED_MODELS)}.")

    # lean
    lean = meta.get("lean")
    if not isinstance(lean, dict):
        report.error(f"{ctx}: 'lean' must be an object.")
    else:
        req_lean = {
            "toolchain",
            "build_mode",
            "uses_mathlib",
            "modules",
            "entry_file",
            "audit_file",
            "main_theorems",
            "allowed_axioms",
        }
        allow_lean = req_lean | {"mathlib_rev"}
        if req_lean - set(lean.keys()):
            report.error(f"{ctx}.lean: missing keys {sorted(req_lean - set(lean.keys()))}.")
        if set(lean.keys()) - allow_lean:
            report.error(f"{ctx}.lean: unknown keys {sorted(set(lean.keys()) - allow_lean)}.")
        _check_str(lean.get("toolchain"), f"{ctx}.lean.toolchain", report, min_len=3)
        if lean.get("build_mode") not in ALLOWED_BUILD_MODES:
            report.error(f"{ctx}.lean.build_mode: must be one of {sorted(ALLOWED_BUILD_MODES)}.")
        if not isinstance(lean.get("uses_mathlib"), bool):
            report.error(f"{ctx}.lean.uses_mathlib: must be a boolean.")
        elif lean["uses_mathlib"] and not lean.get("mathlib_rev"):
            report.error(f"{ctx}.lean.mathlib_rev: must specify pinned Mathlib commit when uses_mathlib is true.")
        modules = lean.get("modules")
        if (
            not isinstance(modules, list)
            or not modules
            or len(set(modules)) != len(modules)
            or not all(isinstance(m, str) and MODULE_RE.match(m) for m in modules)
        ):
            report.error(f"{ctx}.lean.modules: must be a non-empty list of unique Lean module names.")
        for key in ("entry_file", "audit_file"):
            val = lean.get(key)
            if not isinstance(val, str) or not val.startswith("lean/") or not val.endswith(".lean"):
                report.error(f"{ctx}.lean.{key}: must be a relative path like 'lean/Foo.lean'.")
        thms = lean.get("main_theorems")
        if (
            not isinstance(thms, list)
            or not thms
            or len(set(thms)) != len(thms)
            or not all(isinstance(t, str) and t.strip() for t in thms)
        ):
            report.error(f"{ctx}.lean.main_theorems: must be a non-empty unique list of Lean theorem names.")
        axioms = lean.get("allowed_axioms")
        if (
            not isinstance(axioms, list)
            or len(set(axioms)) != len(axioms)
            or not all(a in ALLOWED_AXIOMS for a in axioms)
        ):
            report.error(f"{ctx}.lean.allowed_axioms: must be a unique subset of {sorted(ALLOWED_AXIOMS)}.")

    # verification
    ver = meta.get("verification")
    if not isinstance(ver, dict):
        report.error(f"{ctx}: 'verification' must be an object.")
    else:
        allow_ver = {
            "leanchecker_replayed",
            "nanoda_checked",
            "nanoda_targets",
            "data_certificates",
            "last_verified",
        }
        if set(ver.keys()) - allow_ver:
            report.error(f"{ctx}.verification: unknown keys {sorted(set(ver.keys()) - allow_ver)}.")
        if ver.get("leanchecker_replayed") is not True:
            report.error(f"{ctx}.verification.leanchecker_replayed: must be true (unreplayed drafts forbidden).")
        lv = ver.get("last_verified")
        if not isinstance(lv, str) or not DATE_RE.match(lv):
            report.error(f"{ctx}.verification.last_verified: must match YYYY-MM-DD.")
        certs = ver.get("data_certificates", [])
        if not isinstance(certs, list) or not all(isinstance(c, str) and c.startswith("data/") for c in certs):
            report.error(f"{ctx}.verification.data_certificates: must be a list of 'data/...' relative paths.")
        else:
            for c in certs:
                if not (study_dir / c).is_file():
                    report.error(f"{ctx}: listed data certificate does not exist: studies/{slug_dir}/{c}")

    # tags
    tags = meta.get("tags")
    if (
        not isinstance(tags, list)
        or not tags
        or len(set(tags)) != len(tags)
        or not all(isinstance(t, str) and TAG_RE.match(t) for t in tags)
    ):
        report.error(f"{ctx}.tags: must be a non-empty unique list of lowercase kebab-case tags.")

    # related_studies
    if "related_studies" in meta:
        rs = meta["related_studies"]
        if not isinstance(rs, list) or not all(isinstance(s, str) and SLUG_RE.match(s) for s in rs):
            report.error(f"{ctx}.related_studies: must be a list of valid study slugs.")

    # audit_notes
    if "audit_notes" in meta:
        notes = meta["audit_notes"]
        if not isinstance(notes, list):
            report.error(f"{ctx}.audit_notes: must be an array.")
        else:
            for idx, entry in enumerate(notes):
                if not isinstance(entry, dict) or (set(entry.keys()) - {"date", "auditor", "summary"}):
                    report.error(f"{ctx}.audit_notes[{idx}]: invalid keys.")
                    continue
                if not isinstance(entry.get("date"), str) or not DATE_RE.match(entry["date"]):
                    report.error(f"{ctx}.audit_notes[{idx}].date: must match YYYY-MM-DD.")
                _check_str(entry.get("summary"), f"{ctx}.audit_notes[{idx}].summary", report, min_len=5)

    return meta


def validate_study(study_dir: Path, report: ValidationReport) -> dict[str, Any] | None:
    slug = study_dir.name
    prefix = f"studies/{slug}"

    if not (3 <= len(slug) <= 64) or not SLUG_RE.match(slug):
        report.error(
            f"{prefix}: invalid directory slug. Use lowercase kebab-case starting with a letter "
            "(no numeric prefixes)."
        )

    # Check top-level entries inside studies/<slug>/
    for entry in sorted(study_dir.iterdir()):
        if entry.name in IGNORED_WALK_DIRS or entry.name in FORBIDDEN_BUILD_DIRS:
            continue
        if entry.is_dir():
            if entry.name not in ALLOWED_STUDY_SUBDIRS:
                report.error(
                    f"{prefix}/{entry.name}/: unexpected subdirectory. "
                    f"Allowed subdirectories: {sorted(ALLOWED_STUDY_SUBDIRS)}"
                )
        else:
            if entry.name not in {"README.md", "metadata.json", ".gitignore"}:
                report.error(
                    f"{prefix}/{entry.name}: unexpected file at study root. "
                    "Place Lean files in lean/, Markdown notes in writeup/, logs in verification/, scripts in scripts/."
                )

    readme_path = study_dir / "README.md"
    meta_path = study_dir / "metadata.json"
    lean_dir = study_dir / "lean"
    writeup_dir = study_dir / "writeup"
    ver_dir = study_dir / "verification"

    if not readme_path.is_file():
        report.error(f"{prefix}: missing required README.md.")
    if not meta_path.is_file():
        report.error(f"{prefix}: missing required metadata.json.")
        return None

    meta = validate_metadata(study_dir, meta_path, report)
    if meta is None:
        return None

    # writeup/ checks (English Markdown only, no PDFs)
    if not writeup_dir.is_dir():
        report.error(f"{prefix}: missing required writeup/ directory.")
    else:
        if not (writeup_dir / "main.md").is_file():
            report.error(f"{prefix}/writeup/main.md: missing required English Markdown write-up.")
        for wf in writeup_dir.rglob("*"):
            if wf.is_file() and wf.suffix.lower() == ".pdf":
                report.error(f"{prefix}: PDF files are forbidden ({wf.relative_to(study_dir).as_posix()}).")

    # lean/ checks
    if not lean_dir.is_dir():
        report.error(f"{prefix}: missing required lean/ directory.")
    else:
        tc_path = lean_dir / "lean-toolchain"
        if not tc_path.is_file():
            report.error(f"{prefix}/lean/lean-toolchain: missing required toolchain file.")
        else:
            tc_val = tc_path.read_text(encoding="utf-8").strip()
            expected_tc = meta.get("lean", {}).get("toolchain")
            if expected_tc and tc_val != expected_tc:
                report.error(
                    f"{prefix}/lean/lean-toolchain ({tc_val!r}) does not match metadata.json lean.toolchain ({expected_tc!r})."
                )

        lean_cfg = meta.get("lean", {})
        entry_rel = lean_cfg.get("entry_file", "")
        audit_rel = lean_cfg.get("audit_file", "")
        if entry_rel and not (study_dir / entry_rel).is_file():
            report.error(f"{prefix}: entry_file not found: {entry_rel}")
        if audit_rel and not (study_dir / audit_rel).is_file():
            report.error(f"{prefix}: audit_file not found: {audit_rel}")

        modules = lean_cfg.get("modules", []) if isinstance(lean_cfg.get("modules"), list) else []
        local_module_roots = set()
        for mod in modules:
            mod_path = lean_dir / (mod.replace(".", "/") + ".lean")
            if not mod_path.is_file():
                report.error(f"{prefix}: listed Lean module missing: lean/{mod.replace('.', '/')}.lean")
            local_module_roots.add(mod.split(".")[0])

        # Also collect all .lean files present in lean/
        all_lean_files = sorted(
            p for p in lean_dir.rglob("*.lean") if not any(part in FORBIDDEN_BUILD_DIRS for part in p.parts)
        )
        for lf in all_lean_files:
            rel_lf = lf.relative_to(lean_dir)
            local_module_roots.add(rel_lf.with_suffix("").parts[0])

        allowed_import_roots = local_module_roots | STD_IMPORT_ROOTS
        if lean_cfg.get("uses_mathlib"):
            allowed_import_roots |= MATHLIB_IMPORT_ROOTS

        for lf in all_lean_files:
            src = lf.read_text(encoding="utf-8", errors="replace")
            cleaned = strip_lean_comments_and_strings(src)
            hit = BANNED_LEAN_RE.search(cleaned)
            if hit:
                report.error(
                    f"{prefix}/{lf.relative_to(study_dir).as_posix()}: forbidden Lean keyword '{hit.group(1)}'."
                )
            for imp in IMPORT_RE.findall(cleaned):
                root_mod = imp.split(".")[0]
                if root_mod not in allowed_import_roots:
                    report.error(
                        f"{prefix}/{lf.relative_to(study_dir).as_posix()}: import '{imp}' is outside local lean/ "
                        f"and allowed libraries (violates self-containment or missing uses_mathlib=true)."
                    )

        # Check Audit.lean mentions #print axioms for each main theorem
        audit_path = study_dir / audit_rel if audit_rel else lean_dir / "Audit.lean"
        if audit_path.is_file():
            audit_cleaned = strip_lean_comments_and_strings(audit_path.read_text(encoding="utf-8"))
            printed_axioms = set(re.findall(r"#print\s+axioms\s+(\S+)", audit_cleaned))
            for thm in lean_cfg.get("main_theorems", []):
                if thm not in printed_axioms:
                    report.error(
                        f"{prefix}/{audit_rel}: missing '#print axioms {thm}' for main theorem."
                    )

        if lean_cfg.get("build_mode") == "custom" and not (study_dir / "scripts" / "verify.py").is_file():
            report.error(f"{prefix}: build_mode is 'custom' but scripts/verify.py is missing.")

    # verification/ checks
    if not ver_dir.is_dir():
        report.error(f"{prefix}: missing required verification/ directory.")
    else:
        v_log = ver_dir / "verification.txt"
        a_log = ver_dir / "audit.txt"
        sums = ver_dir / "SHA256SUMS.txt"
        for req in (v_log, a_log, sums):
            if not req.is_file():
                report.error(f"{prefix}/verification/{req.name}: missing required verification artifact.")

        if v_log.is_file():
            v_text = v_log.read_text(encoding="utf-8", errors="replace")
            if "PASS" not in v_text:
                report.error(f"{prefix}/verification/verification.txt: missing PASS marker.")

        if a_log.is_file():
            a_text = a_log.read_text(encoding="utf-8", errors="replace")
            if "sorryAx" in a_text:
                report.error(f"{prefix}/verification/audit.txt: contains 'sorryAx'.")
            allowed_set = set(meta.get("lean", {}).get("allowed_axioms", []))
            for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", a_text):
                thm_name = m.group(1)
                used = {x.strip() for x in m.group(2).split(",") if x.strip()}
                extra = used - allowed_set
                if extra:
                    report.error(
                        f"{prefix}/verification/audit.txt: '{thm_name}' depends on disallowed axioms {sorted(extra)}."
                    )

        if sums.is_file():
            validate_sha256sums(study_dir, sums, report)

    return meta


def validate_sha256sums(study_dir: Path, sums_path: Path, report: ValidationReport) -> None:
    prefix = f"studies/{study_dir.name}"
    recorded: dict[str, str] = {}
    for lineno, raw in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        m = SHA256_LINE_RE.match(line)
        if not m:
            report.error(f"{prefix}/verification/SHA256SUMS.txt:{lineno}: invalid format (expected '<sha256>  <path>').")
            continue
        digest, rel_str = m.group(1), m.group(2)
        if "\\" in rel_str or rel_str.startswith("/") or ".." in Path(rel_str).parts:
            report.error(f"{prefix}/verification/SHA256SUMS.txt:{lineno}: path must be normalized relative POSIX path: {rel_str}")
            continue
        recorded[rel_str] = digest
        fp = study_dir / rel_str
        if not fp.is_file():
            report.error(f"{prefix}/verification/SHA256SUMS.txt:{lineno}: hashed file missing: {rel_str}")
            continue
        actual = sha256_file(fp)
        if actual != digest:
            report.error(
                f"{prefix}/verification/SHA256SUMS.txt:{lineno}: checksum mismatch for {rel_str} "
                f"(recorded {digest[:12]}..., actual {actual[:12]}...)."
            )

    # Ensure all non-ignored files in the study are covered by SHA256SUMS.txt
    expected_files: set[str] = set()
    for fp in study_dir.rglob("*"):
        if not fp.is_file():
            continue
        rel = fp.relative_to(study_dir)
        if any(part in IGNORED_WALK_DIRS or part in FORBIDDEN_BUILD_DIRS for part in rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix in {"verification/SHA256SUMS.txt", ".gitignore"}:
            continue
        expected_files.add(rel_posix)

    uncovered = sorted(expected_files - set(recorded.keys()))
    if uncovered:
        report.error(
            f"{prefix}/verification/SHA256SUMS.txt: missing checksums for files: {uncovered[:10]}"
            + (f" (+{len(uncovered) - 10} more)" if len(uncovered) > 10 else "")
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate formal-math-studies repository structure and studies.")
    parser.add_argument(
        "--strict-clean",
        action="store_true",
        help="Treat local build/tmp folders (.lake, .build, tmp) as errors (recommended in CI).",
    )
    parser.add_argument(
        "--study",
        action="append",
        help="Validate only specific study slug(s) in addition to repo-level checks.",
    )
    args = parser.parse_args()

    report = ValidationReport()
    check_root_policies(report, strict_clean=args.strict_clean)

    metas: dict[str, dict[str, Any]] = {}
    if STUDIES_DIR.is_dir():
        selected = set(args.study) if args.study else None
        for entry in sorted(STUDIES_DIR.iterdir()):
            if entry.is_file():
                if entry.name not in {".gitkeep", "README.md"}:
                    report.error(f"studies/{entry.name}: loose file not allowed directly under studies/.")
                continue
            if entry.name in IGNORED_WALK_DIRS:
                continue
            if selected is not None and entry.name not in selected:
                continue
            meta = validate_study(entry, report)
            if meta is not None:
                metas[entry.name] = meta

        # Check related_studies cross-references if validating all studies
        if selected is None:
            all_slugs = set(metas.keys())
            for slug, meta in metas.items():
                for rel_slug in meta.get("related_studies", []):
                    if rel_slug not in all_slugs:
                        report.warn(f"studies/{slug}/metadata.json: related_studies references unknown slug '{rel_slug}'.")

    for w in report.warnings:
        print(f"WARN: {w}")
    for e in report.errors:
        print(f"ERROR: {e}")

    if report.errors:
        print(f"\nFAILED: {len(report.errors)} error(s), {len(report.warnings)} warning(s) across {len(metas)} study/studies.")
        return 1

    print(f"OK: validated repository and {len(metas)} study/studies ({len(report.warnings)} warning(s)).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
