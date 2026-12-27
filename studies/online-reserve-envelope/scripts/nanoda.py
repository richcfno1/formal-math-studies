"""Optional independent replay. Set LEAN_PATH to a built Mathlib's search path.

Run after the standard study verifier. The JSON report goes to standard output.
No export or compiled module is left in the study.
"""
import hashlib
import json
import os
from pathlib import Path
import re
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

STUDY = Path(__file__).resolve().parents[1]
LEAN = STUDY / "lean"
CONFIG = {
    "export_file_path": "proof.ndjson", "use_stdin": False,
    "num_threads": 2, "stack_size_bytes": 67108864,
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True, "nat_extension": True,
    "string_extension": True, "pp_to_stdout": True, "print_success_message": True,
}


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def replay(work):
    tools = {name: which(name) for name in ("lean", "leanexport", "nanoda_bin")}
    if not all(tools.values()):
        raise SystemExit("Add lean, leanexport and nanoda_bin to PATH.")
    metadata = json.loads((STUDY / "metadata.json").read_text(encoding="utf-8"))
    search = [str(work)] + [str(Path(p).resolve())
                            for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS="2")
    for module in metadata["lean"]["modules"]:
        run([tools["lean"], "-DwarningAsError=true", "-o", work / (module + ".olean"),
             module + ".lean"], env=env, cwd=LEAN, check=True)
    audit = (LEAN / "Audit.lean").read_text(encoding="utf-8")
    targets = re.findall(r"^#print axioms (Reserve\.\w+)$", audit, re.M)
    if not targets or len(targets) != len(set(targets)):
        raise ValueError("Missing or duplicate targets")
    proof = work / CONFIG["export_file_path"]
    (work / "config.json").write_text(json.dumps(CONFIG), encoding="utf-8")
    with proof.open("wb") as f:
        export = run([tools["leanexport"], "Main", "--", *targets],
                     cwd=work, env=env, stdout=f, check=True)
    check = run([tools["nanoda_bin"], "config.json"], cwd=work, env=env,
                capture_output=True, encoding="utf-8", check=True)
    output = (check.stdout + check.stderr).strip()
    match = re.search(r"Checked (\d+) declarations with no errors", output)
    if not match:
        raise ValueError(output)
    return {
        "module": "Main", "targets": targets, "config": CONFIG,
        "tool_sha256": {k: digest(tools[k]) for k in ("leanexport", "nanoda_bin")},
        "export_sha256": digest(proof), "export_bytes": proof.stat().st_size,
        "exit": [export.returncode, check.returncode],
        "declarations": int(match.group(1)), "output": output,
    }


if __name__ == "__main__":
    with TemporaryDirectory(prefix="reserve-replay-") as folder:
        print(json.dumps(replay(Path(folder)), indent=2))
