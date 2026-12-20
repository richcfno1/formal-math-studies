"""Verify the complete local import graph, including the vendored CSlib subset."""

import concurrent.futures as cf
import graphlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

STUDY = Path(__file__).resolve().parents[1]
ROOT = STUDY.parents[1]
LEAN = STUDY / "lean"
OUT = STUDY / "verification"
sys.path.insert(0, str(ROOT / "tools"))
from verify_study import (ALLOWED_AXIOMS, BANNED_LEAN_RE, check_axioms_output,
                          resolve_mathlib_dir, run_cmd, sha256_file,
                          strip_lean_comments_and_strings)


def source(name):
    return Path(*name.split(".")).with_suffix(".lean")


def graph(modules):
    all_files = {p.relative_to(LEAN) for p in LEAN.rglob("*.lean")}
    if all_files != {source(m) for m in modules} | {Path("Audit.lean")}:
        raise SystemExit("Source tree does not agree with the metadata module list")
    imports = re.compile(r"^\s*(?:public |meta |all |private )*import (?:all |meta )*([\w.]+)", re.M)
    deps = {}
    for path in sorted(all_files):
        text = strip_lean_comments_and_strings((LEAN / path).read_text(encoding="utf-8"))
        if hit := BANNED_LEAN_RE.search(text):
            raise SystemExit(f"Forbidden keyword {hit[0]} in {path}")
        if path != Path("Audit.lean"):
            name = ".".join(path.with_suffix("").parts)
            deps[name] = set(imports.findall(text)).intersection(modules)
    return deps


def build(deps, dst, env, jobs):
    def compile_module(name):
        path = source(name)
        output = (dst / path).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        options = ["-DautoImplicit=false"] if name.startswith("CslibFrontier.") else []
        run_cmd(["lean", "-DwarningAsError=true", *options, "-o", str(output), str(path)], LEAN, env)
        print("Compiled", name, flush=True)

    order = graphlib.TopologicalSorter(deps)
    order.prepare()
    running = {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                running[pool.submit(compile_module, name)] = name
            for task in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                task.result()
                order.done(running.pop(task))


def independent_check(names, dst, env):
    if not all(shutil.which(exe) for exe in ("nanoda_bin", "leanexport")):
        return
    import subprocess
    export = dst / "proof.ndjson"
    with export.open("wb") as f:
        subprocess.run(["leanexport", "Main", "--", *names], cwd=LEAN, env=env, stdout=f, check=True)
    config = {
        "export_file_path": export.name,
        "num_threads": 2,
        "stack_size_bytes": 134217728,
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }
    (dst / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
    output = run_cmd(["nanoda_bin", "nanoda.json"], dst, env).strip()
    result = output.splitlines()[-1]
    if not re.fullmatch(r"Checked \d+ declarations with no errors", result):
        raise SystemExit(output)
    print(result)
    report = {"config": config, "targets": names, "result": result}
    (OUT / "nanoda.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")


def verify(dst):
    cfg = json.loads((STUDY / "metadata.json").read_text(encoding="utf-8"))["lean"]
    modules = cfg["modules"]
    if not set(cfg["allowed_axioms"]) <= ALLOWED_AXIOMS:
        raise SystemExit("Invalid axiom allowlist")
    deps = graph(modules)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    mathlib = resolve_mathlib_dir()
    if mathlib is None:
        raise SystemExit("Set MATHLIB_DIR to the pinned Mathlib checkout")
    rev = run_cmd(["git", "rev-parse", "HEAD"], mathlib, env).strip()
    if rev != cfg["mathlib_rev"] or rev != (ROOT / "mathlib-pin.txt").read_text().strip():
        raise SystemExit("Wrong Mathlib revision")
    raw = run_cmd(["lake", "env", sys.executable, "-c",
                   "import os; print('LP=' + os.environ['LEAN_PATH'])"], mathlib, env)
    paths = next(s[3:] for s in raw.splitlines() if s.startswith("LP="))
    env["LEAN_PATH"] = os.pathsep.join([str(dst)] + [
        str((mathlib / p).resolve()) for p in paths.split(os.pathsep) if p])
    version = run_cmd(["lean", "--version"], LEAN, env).strip()
    if "version " + cfg["toolchain"].split(":v")[-1] + "," not in version:
        raise SystemExit("Wrong Lean version")
    log = [version, "Mathlib revision " + rev, "Compiled with -DwarningAsError=true"]
    jobs = max(1, int(os.environ.get("LEAN_JOBS", "2")))
    build(deps, dst, env, jobs)
    log.extend(f"{m} compiled  {sha256_file(LEAN / source(m))}" for m in modules)
    print("Checking definitions and theorem dependencies", flush=True)
    audit = run_cmd(["lean", "-DwarningAsError=true", "Audit.lean"], LEAN, env)
    audited = check_axioms_output(audit, cfg["main_theorems"], set(cfg["allowed_axioms"]))
    targets = sorted({name for name in audited if name.startswith("SUSP.")})
    log.append("Audit compiled  " + sha256_file(LEAN / "Audit.lean"))
    log.append(f"{len(targets)} SUSP theorems checked. Allowed axioms: " +
               ", ".join(sorted(cfg["allowed_axioms"])))
    print(log[-1], flush=True)
    independent_check(targets, dst, env)
    print("Replaying all proof modules in the kernel", flush=True)
    # Pass module roots to avoid command-line length limits on Windows.
    roots = sorted({m.split(".")[0] for m in modules})
    replay = run_cmd(["leanchecker", "-v", *roots], LEAN, env)
    seen = set(re.findall(r"^replaying (\S+)", replay, re.M))
    if seen != set(modules):
        raise SystemExit(f"Unexpected module set in replay: {seen.symmetric_difference(modules)}")
    log.extend(replay.splitlines())
    log.append(f"PASS: replay exit code 0 for all {len(seen)} modules.")
    (OUT / "audit.txt").write_text(audit, encoding="utf-8", newline="\n")
    (OUT / "verification.txt").write_text("\n".join(log) + "\n", encoding="utf-8", newline="\n")
    print(log[-1])


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="susp-") as build_dir:
        verify(Path(build_dir))
