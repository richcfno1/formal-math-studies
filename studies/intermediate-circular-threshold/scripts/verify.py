#!/usr/bin/env python3
"""Parallel DAG verifier for studies/intermediate-circular-threshold.

Compiles all 168 Lean 4 proof modules with -DwarningAsError=true against the
pinned Mathlib checkout, checks lean/Audit.lean and transitive axiom usage,
replays all 168 modules through leanchecker, and writes
verification/audit.txt and verification/verification.txt.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

STUDY_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = STUDY_DIR.parent.parent
LEAN_DIR = STUDY_DIR / "lean"
VER_DIR = STUDY_DIR / "verification"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_BUILD_DIRS = {".lake", ".build", "tmp"}
BANNED_LEAN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by)\b"
)
IMPORT_HEADER_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)")
LIBS = ("Circular", "Intermediate", "Repetition")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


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
        raise RuntimeError(f"Command failed (exit {proc.returncode}): {' '.join(args)}")
    return combined


def extract_local_deps(modules: list[str]) -> dict[str, set[str]]:
    mod_set = set(modules)
    deps: dict[str, set[str]] = {m: set() for m in modules}
    for mod in modules:
        src = LEAN_DIR / (mod.replace(".", "/") + ".lean")
        if not src.is_file():
            raise SystemExit(f"Missing Lean module file: {src}")
        with src.open("r", encoding="utf-8") as f:
            for idx, line in enumerate(f):
                if idx > 150:
                    break
                match = IMPORT_HEADER_RE.match(line)
                if match:
                    imp = match.group(1)
                    if imp in mod_set:
                        deps[mod].add(imp)
    return deps


def compile_dag(
    modules: list[str],
    build_dir: Path,
    build_env: dict[str, str],
    jobs: int,
) -> dict[str, str]:
    deps = extract_local_deps(modules)
    rdeps: dict[str, list[str]] = collections.defaultdict(list)
    indeg: dict[str, int] = {}
    sizes: dict[str, int] = {}

    for mod in modules:
        src = LEAN_DIR / (mod.replace(".", "/") + ".lean")
        sizes[mod] = src.stat().st_size
        indeg[mod] = len(deps[mod])
        for d in deps[mod]:
            rdeps[d].append(mod)

    worker_env = build_env.copy()
    worker_env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_WORKER_THREADS", "1")

    def build_one(mod: str) -> tuple[str, str]:
        src_file = LEAN_DIR / (mod.replace(".", "/") + ".lean")
        out_olean = build_dir / (mod.replace(".", "/") + ".olean")
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        run_cmd(
            ["lean", "-DwarningAsError=true", "-o", str(out_olean), str(src_file.relative_to(LEAN_DIR))],
            cwd=LEAN_DIR,
            env=worker_env,
        )
        return mod, sha256_file(src_file)

    ready = [m for m in modules if indeg[m] == 0]
    ready.sort(key=lambda m: (-sizes[m], m))

    digests: dict[str, str] = {}
    completed = 0
    total = len(modules)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        in_flight: dict[concurrent.futures.Future[tuple[str, str]], str] = {}

        def submit_ready() -> None:
            while ready and len(in_flight) < jobs:
                mod = ready.pop(0)
                fut = pool.submit(build_one, mod)
                in_flight[fut] = mod

        submit_ready()
        while in_flight:
            done, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done:
                in_flight.pop(fut)
                mod, digest = fut.result()
                digests[mod] = digest
                completed += 1
                print(f"[{completed}/{total}] {mod} compiled  {digest}", flush=True)
                for nxt in rdeps[mod]:
                    indeg[nxt] -= 1
                    if indeg[nxt] == 0:
                        ready.append(nxt)
            ready.sort(key=lambda m: (-sizes[m], m))
            submit_ready()

    if len(digests) != total:
        raise SystemExit(f"Dependency cycle or unbuilt modules: built {len(digests)} of {total}")

    return digests


def check_axioms_output(
    audit_src: str,
    audit_text: str,
    required_theorems: list[str],
    allowed: set[str],
) -> list[str]:
    declared_audits = re.findall(r"^#print\s+axioms\s+(\S+)", audit_src, re.MULTILINE)
    if not declared_audits or len(declared_audits) != len(set(declared_audits)):
        raise SystemExit("Audit.lean must contain a non-empty, duplicate-free list of '#print axioms' targets.")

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
    missing_declared = [t for t in declared_audits if t not in audited_set]
    if missing_declared:
        raise SystemExit(f"Audit.lean output missing axiom reports for: {missing_declared}")

    missing_required = [t for t in required_theorems if t not in audited_set]
    if missing_required:
        raise SystemExit(f"Audit.lean output missing axiom reports for main_theorems: {missing_required}")

    if "sorryAx" in audit_text:
        raise SystemExit("Audit output references 'sorryAx'.")

    return audited


def main() -> int:
    default_jobs = int(os.environ.get("LEAN_JOBS", str(min(3, os.cpu_count() or 1))))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs",
        type=int,
        default=default_jobs,
        help="Parallel Lean worker count for independent DAG modules (default: LEAN_JOBS or min(3, cpu_count)).",
    )
    parser.add_argument(
        "--keep-build",
        action="store_true",
        help="Keep .build/ .olean files inside the study directory (ignored by git) instead of using a temp dir.",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")

    meta = json.loads((STUDY_DIR / "metadata.json").read_text(encoding="utf-8"))
    lean_cfg = meta["lean"]
    modules: list[str] = lean_cfg["modules"]
    audit_rel = Path(lean_cfg["audit_file"]).relative_to("lean")
    allowed = set(lean_cfg["allowed_axioms"])
    if not allowed <= ALLOWED_AXIOMS:
        raise SystemExit(f"Disallowed axioms configured in metadata.json: {sorted(allowed - ALLOWED_AXIOMS)}")

    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env["PYTHONUTF8"] = "1"

    lean_bin = resolve_lean_bin()
    if lean_bin is not None:
        env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")

    if not shutil.which("lean", path=env.get("PATH")):
        raise SystemExit("Lean executable not found. Install Lean via elan or set LEAN_BIN_DIR.")

    mathlib_dir = resolve_mathlib_dir()
    if mathlib_dir is None:
        raise SystemExit(
            "Study requires Mathlib, but MATHLIB_DIR was not found. "
            "Set MATHLIB_DIR to a built Mathlib checkout matching mathlib_rev."
        )

    log_lines: list[str] = []

    def record(msg: str) -> None:
        for line in msg.splitlines():
            clean = line.rstrip()
            log_lines.append(clean)
            print(clean, flush=True)

    version = run_cmd(["lean", "--version"], cwd=LEAN_DIR, env=env).strip()
    record(version)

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
    for lf in sorted(LEAN_DIR.rglob("*.lean")):
        if any(part in FORBIDDEN_BUILD_DIRS for part in lf.parts):
            continue
        cleaned = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        hit = BANNED_LEAN_RE.search(cleaned)
        if hit:
            raise SystemExit(f"Forbidden Lean keyword '{hit.group(1)}' in {lf.relative_to(STUDY_DIR).as_posix()}")

    VER_DIR.mkdir(exist_ok=True)
    tmp_ctx = None
    if args.keep_build:
        build_dir = STUDY_DIR / ".build"
        build_dir.mkdir(exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix=f"lean-verify-{STUDY_DIR.name}-")
        build_dir = Path(tmp_ctx.name)

    try:
        build_env = env.copy()
        build_env["LEAN_PATH"] = os.pathsep.join([str(build_dir), *extra_lean_paths])

        digests = compile_dag(modules, build_dir, build_env, jobs=args.jobs)
        for mod in modules:
            log_lines.append(f"{mod} compiled  {digests[mod]}")

        audit_file = LEAN_DIR / audit_rel
        audit_text = run_cmd(
            ["lean", "-DwarningAsError=true", str(audit_rel)],
            cwd=LEAN_DIR,
            env=build_env,
        )
        record(f"Audit compiled  {sha256_file(audit_file)}")

        audited = check_axioms_output(
            audit_file.read_text(encoding="utf-8"),
            audit_text,
            lean_cfg["main_theorems"],
            allowed,
        )
        record(
            f"{len(set(audited))} audited declaration(s) checked. "
            f"Allowed axioms: {', '.join(sorted(allowed))}."
        )

        record("Checking all proof modules by kernel replay.")
        replay = run_cmd(["leanchecker", "-v", *LIBS], cwd=LEAN_DIR, env=build_env)
        replayed = set(re.findall(r"^replaying (\S+)", replay, re.MULTILINE))
        expected = set(modules)
        if replayed != expected:
            raise SystemExit(
                f"Unexpected replay module set: diff={sorted(replayed ^ expected)}"
            )
        record(replay)
        record(f"PASS: replay exit code 0 ({len(replayed)} project modules).")

        (VER_DIR / "audit.txt").write_text(audit_text, encoding="utf-8", newline="\n")
        (VER_DIR / "verification.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8", newline="\n")
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
