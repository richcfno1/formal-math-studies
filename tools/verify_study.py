#!/usr/bin/env python3
"""Universal verification runner for any self-contained study under studies/<slug>/.

Compiles Lean modules with -DwarningAsError=true, bans unsafe escape hatches,
audits #print axioms in lean/Audit.lean, replays modules with leanchecker,
and writes verification/verification.txt, verification/audit.txt, and
verification/SHA256SUMS.txt.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from validate_repo import (
    ALLOWED_AXIOMS,
    BANNED_LEAN_RE,
    FORBIDDEN_BUILD_DIRS,
    IGNORED_WALK_DIRS,
    sha256_file,
    strip_lean_comments_and_strings,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def resolve_lean_bin() -> Path | None:
    candidates: list[Path] = []
    if os.environ.get("LEAN_BIN_DIR"):
        candidates.append(Path(os.environ["LEAN_BIN_DIR"]))
    candidates.extend(
        [
            REPO_ROOT / ".tools" / "lean-4.37.1-windows" / "bin",
            REPO_ROOT.parent / ".tools" / "lean-4.37.1-windows" / "bin",
        ]
    )
    for c in candidates:
        if (c / "lean.exe").is_file() or (c / "lean").is_file():
            return c.resolve()
    return None


def resolve_mathlib_dir() -> Path | None:
    candidates: list[Path] = []
    if os.environ.get("MATHLIB_DIR"):
        candidates.append(Path(os.environ["MATHLIB_DIR"]))
    candidates.extend(
        [
            REPO_ROOT / ".tools" / "ma",
            REPO_ROOT.parent / ".tools" / "ma",
        ]
    )
    for c in candidates:
        if c.is_dir():
            return c.resolve()
    return None


def run_cmd(args: list[str], cwd: Path, env: dict[str, str]) -> str:
    resolved = shutil.which(args[0], path=env.get("PATH"))
    cmd = [resolved if resolved else args[0], *args[1:]]
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        print(combined, file=sys.stderr, flush=True)
        raise SystemExit(f"Command failed (exit {proc.returncode}): {' '.join(args)}")
    return combined


def run_cmd_streaming(args: list[str], cwd: Path, env: dict[str, str]) -> None:
    resolved = shutil.which(args[0], path=env.get("PATH"))
    cmd = [resolved if resolved else args[0], *args[1:]]
    proc = subprocess.run(cmd, cwd=str(cwd), env=env)
    if proc.returncode != 0:
        raise SystemExit(f"Command failed (exit {proc.returncode}): {' '.join(args)}")


def run_cmd_tee(args: list[str], cwd: Path, env: dict[str, str]) -> str:
    resolved = shutil.which(args[0], path=env.get("PATH"))
    cmd = [resolved if resolved else args[0], *args[1:]]
    lines: list[str] = []
    with subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
    ) as proc:
        assert proc.stdout is not None
        for line in proc.stdout:
            print(line, end="", flush=True)
            lines.append(line)
        rc = proc.wait()
    if rc != 0:
        raise SystemExit(f"Command failed (exit {rc}): {' '.join(args)}")
    return "".join(lines)


def extract_declared_theorems(src: str) -> list[str]:
    """Best-effort extraction of top-level / namespaced theorem and lemma declarations."""
    cleaned = strip_lean_comments_and_strings(src)
    ns: list[str] = []
    out: list[str] = []
    for line in cleaned.splitlines():
        stripped = line.strip()
        if stripped.startswith("namespace "):
            parts = stripped.split()
            if len(parts) >= 2:
                ns.append(parts[1])
        elif stripped.startswith("end "):
            parts = stripped.split()
            if len(parts) >= 2 and ns and ns[-1] == parts[1]:
                ns.pop()
        m = re.match(r"^(?:@\[.*?\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", stripped)
        if m:
            name = m.group(1)
            out.append(".".join(ns + [name]))
    return out


def check_axioms_output(audit_text: str, required_theorems: list[str], allowed: set[str]) -> list[str]:
    audited: list[str] = []
    no_axiom_re = re.compile(r"'([^']+)' does not depend on any axioms")
    dep_axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")

    for m in no_axiom_re.finditer(audit_text):
        audited.append(m.group(1))
    for m in dep_axiom_re.finditer(audit_text):
        thm = m.group(1)
        used = {x.strip() for x in m.group(2).split(",") if x.strip()}
        disallowed = used - allowed
        if disallowed:
            raise SystemExit(f"Axiom audit failed for '{thm}': disallowed axioms {sorted(disallowed)}")
        audited.append(thm)

    audited_set = set(audited)
    missing = [t for t in required_theorems if t not in audited_set]
    if missing:
        raise SystemExit(f"Audit.lean output did not report axioms for required main theorem(s): {missing}")

    if "sorryAx" in audit_text:
        raise SystemExit("Audit output references 'sorryAx'.")

    return audited


def write_sha256sums(study_dir: Path) -> Path:
    sums_path = study_dir / "verification" / "SHA256SUMS.txt"
    entries: list[tuple[str, str]] = []
    for fp in sorted(study_dir.rglob("*")):
        if not fp.is_file():
            continue
        rel = fp.relative_to(study_dir)
        if any(part in IGNORED_WALK_DIRS or part in FORBIDDEN_BUILD_DIRS for part in rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix in {"verification/SHA256SUMS.txt", ".gitignore"}:
            continue
        entries.append((sha256_file(fp), rel_posix))

    entries.sort(key=lambda x: x[1])
    content = "\n".join(f"{digest}  {path}" for digest, path in entries) + "\n"
    sums_path.write_text(content, encoding="utf-8", newline="\n")
    return sums_path


def verify_direct(study_dir: Path, meta: dict, env: dict[str, str], keep_build: bool) -> None:
    lean_dir = study_dir / "lean"
    ver_dir = study_dir / "verification"
    ver_dir.mkdir(exist_ok=True)
    lean_cfg = meta["lean"]
    modules: list[str] = lean_cfg["modules"]
    audit_rel = Path(lean_cfg["audit_file"]).relative_to("lean")
    allowed = set(lean_cfg["allowed_axioms"])
    if not allowed <= ALLOWED_AXIOMS:
        raise SystemExit(f"Disallowed axioms configured in metadata.json: {sorted(allowed - ALLOWED_AXIOMS)}")

    log_lines: list[str] = []

    def record(msg: str) -> None:
        for line in msg.splitlines():
            clean = line.rstrip()
            log_lines.append(clean)
            print(clean, flush=True)

    version = run_cmd(["lean", "--version"], cwd=lean_dir, env=env).strip()
    record(version)

    extra_lean_paths: list[str] = []
    if lean_cfg["uses_mathlib"]:
        mathlib_dir = resolve_mathlib_dir()
        if mathlib_dir is None:
            raise SystemExit(
                "Study requires Mathlib, but MATHLIB_DIR was not found. "
                "Set MATHLIB_DIR to a built Mathlib checkout matching mathlib_rev."
            )
        commit = run_cmd(["git", "rev-parse", "HEAD"], cwd=mathlib_dir, env=env).strip()
        pinned = lean_cfg.get("mathlib_rev")
        if pinned and commit != pinned:
            raise SystemExit(f"Mathlib commit mismatch: expected {pinned}, got {commit} in {mathlib_dir}")
        record(f"Mathlib revision {commit}")
        lp_out = run_cmd(
            ["lake", "env", sys.executable, "-c", "import os; print('LEAN_PATH=' + os.environ.get('LEAN_PATH', ''))"],
            cwd=mathlib_dir,
            env=env,
        )
        lp_line = next((s[10:] for s in lp_out.splitlines() if s.startswith("LEAN_PATH=")), "")
        extra_lean_paths = [str((mathlib_dir / p).resolve()) for p in lp_line.split(os.pathsep) if p]

    # Pre-scan all Lean sources for banned tokens
    for lf in sorted(lean_dir.rglob("*.lean")):
        if any(part in FORBIDDEN_BUILD_DIRS for part in lf.parts):
            continue
        cleaned = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        hit = BANNED_LEAN_RE.search(cleaned)
        if hit:
            raise SystemExit(f"Forbidden Lean keyword '{hit.group(1)}' in {lf.relative_to(study_dir).as_posix()}")

    tmp_ctx = None
    if keep_build:
        build_dir = study_dir / ".build"
        build_dir.mkdir(exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix=f"lean-verify-{study_dir.name}-")
        build_dir = Path(tmp_ctx.name)

    try:
        build_env = env.copy()
        build_env["LEAN_PATH"] = os.pathsep.join([str(build_dir), *extra_lean_paths])

        for mod in modules:
            src_file = lean_dir / (mod.replace(".", "/") + ".lean")
            if not src_file.is_file():
                raise SystemExit(f"Missing Lean module file: {src_file}")
            out_olean = build_dir / (mod.replace(".", "/") + ".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            run_cmd(["lean", "-DwarningAsError=true", "-o", str(out_olean), str(src_file.relative_to(lean_dir))], cwd=lean_dir, env=build_env)
            record(f"{mod} compiled  {sha256_file(src_file)}")

        audit_file = lean_dir / audit_rel
        audit_text = run_cmd(
            ["lean", "-DwarningAsError=true", str(audit_rel)],
            cwd=lean_dir,
            env=build_env,
        )
        record(f"Audit compiled  {sha256_file(audit_file)}")

        audited = check_axioms_output(audit_text, lean_cfg["main_theorems"], allowed)
        record(
            f"{len(set(audited))} audited declaration(s) checked. "
            f"Allowed axioms: {', '.join(sorted(allowed))}."
        )

        record("Checking all proof modules by kernel replay.")
        replay = run_cmd(["leanchecker", "-v", *modules], cwd=lean_dir, env=build_env)
        replayed = set(re.findall(r"^replaying (\S+)", replay, re.MULTILINE))
        if replayed != set(modules):
            raise SystemExit(f"Unexpected replay module set: expected {sorted(modules)}, got {sorted(replayed)}")
        record(replay)
        record("PASS: replay exit code 0.")

        (ver_dir / "audit.txt").write_text(audit_text, encoding="utf-8", newline="\n")
        (ver_dir / "verification.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8", newline="\n")
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()

    write_sha256sums(study_dir)
    print(f"Updated verification logs and SHA256SUMS.txt for studies/{study_dir.name}")


def verify_lake(study_dir: Path, meta: dict, env: dict[str, str]) -> None:
    lean_dir = study_dir / "lean"
    ver_dir = study_dir / "verification"
    ver_dir.mkdir(exist_ok=True)
    lean_cfg = meta["lean"]
    modules: list[str] = lean_cfg["modules"]
    audit_rel = Path(lean_cfg["audit_file"]).relative_to("lean")
    allowed = set(lean_cfg["allowed_axioms"])

    log_lines: list[str] = []

    def record(msg: str) -> None:
        for line in msg.splitlines():
            clean = line.rstrip()
            log_lines.append(clean)
            print(clean, flush=True)

    for lf in sorted(lean_dir.rglob("*.lean")):
        if any(part in FORBIDDEN_BUILD_DIRS for part in lf.parts):
            continue
        cleaned = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        hit = BANNED_LEAN_RE.search(cleaned)
        if hit:
            raise SystemExit(f"Forbidden Lean keyword '{hit.group(1)}' in {lf.relative_to(study_dir).as_posix()}")

    record(run_cmd(["lake", "env", "lean", "--version"], cwd=lean_dir, env=env).strip())
    build_out = run_cmd_tee(["lake", "build"], cwd=lean_dir, env=env)
    for line in build_out.splitlines():
        log_lines.append(line.rstrip())
    audit_text = run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(audit_rel)], cwd=lean_dir, env=env)
    audited = check_axioms_output(audit_text, lean_cfg["main_theorems"], allowed)
    record(f"{len(set(audited))} audited declaration(s) checked. Allowed axioms: {', '.join(sorted(allowed))}.")
    replay = run_cmd_tee(["lake", "env", "leanchecker", "-v", *modules], cwd=lean_dir, env=env)
    replayed = set(re.findall(r"^replaying (\S+)", replay, re.MULTILINE))
    if not set(modules) <= replayed:
        raise SystemExit(f"Missing replayed modules: {sorted(set(modules) - replayed)}")
    for line in replay.splitlines():
        log_lines.append(line.rstrip())
    record("PASS: replay exit code 0.")

    (ver_dir / "audit.txt").write_text(audit_text, encoding="utf-8", newline="\n")
    (ver_dir / "verification.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8", newline="\n")
    write_sha256sums(study_dir)
    print(f"Updated verification logs and SHA256SUMS.txt for studies/{study_dir.name}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Build, audit, and replay a study under studies/<slug>/.")
    parser.add_argument("study", help="Path to study directory (e.g. studies/grid-words) or bare slug.")
    parser.add_argument(
        "--keep-build",
        action="store_true",
        help="Keep .build/ .olean files inside the study directory (ignored by git) instead of using a temp dir.",
    )
    parser.add_argument(
        "--update-date",
        action="store_true",
        help="Update verification.last_verified in metadata.json to today's date before hashing.",
    )
    args = parser.parse_args()

    study_dir = Path(args.study)
    if not study_dir.is_dir():
        study_dir = REPO_ROOT / "studies" / args.study
    study_dir = study_dir.resolve()
    if not study_dir.is_dir():
        raise SystemExit(f"Study directory not found: {args.study}")

    meta_path = study_dir / "metadata.json"
    if not meta_path.is_file():
        raise SystemExit(f"Missing metadata.json in {study_dir}")
    meta = json.loads(meta_path.read_text(encoding="utf-8"))

    if args.update_date:
        meta["verification"]["last_verified"] = dt.date.today().isoformat()
        meta_path.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")

    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "1")
    env["PYTHONUTF8"] = "1"
    env["PYTHONUNBUFFERED"] = "1"

    lean_bin = resolve_lean_bin()
    if lean_bin is not None:
        env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
        os.environ["PATH"] = env["PATH"]

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")

    mode = meta["lean"]["build_mode"]
    if mode == "custom":
        custom_script = study_dir / "scripts" / "verify.py"
        if not custom_script.is_file():
            raise SystemExit(f"Custom build_mode specified, but {custom_script} does not exist.")
        run_cmd_streaming([sys.executable, "-u", "-B", str(custom_script)], cwd=study_dir, env=env)
        write_sha256sums(study_dir)
        return 0

    if not shutil.which("lean", path=env["PATH"]):
        raise SystemExit("Lean executable not found. Install Lean via elan or set LEAN_BIN_DIR.")

    if mode == "direct":
        verify_direct(study_dir, meta, env, keep_build=args.keep_build)
    elif mode == "lake":
        verify_lake(study_dir, meta, env)
    else:
        raise SystemExit(f"Unsupported build_mode: {mode}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
