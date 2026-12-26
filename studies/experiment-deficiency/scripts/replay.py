"""Optional independent check using an existing --keep-build verification.

Run with leanexport and nanoda_bin on PATH and the pinned Mathlib on LEAN_PATH.
The proof export is temporary. The JSON report is printed to standard output.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def replay():
    study = Path(__file__).resolve().parents[1]
    build = study / ".build"
    if not (build / "Main.olean").is_file():
        raise SystemExit("Run tools/verify_study.py with --keep-build first.")
    tools = {}
    for name in ("leanexport", "nanoda_bin"):
        path = shutil.which(name)
        if not path:
            raise SystemExit(f"{name} is missing from PATH")
        tools[name] = Path(path).resolve()
    targets = re.findall(
        r"^#print axioms\s+(\S+)",
        (study / "lean/Audit.lean").read_text(encoding="utf8"),
        re.MULTILINE,
    )
    if not targets or len(set(targets)) != len(targets):
        raise SystemExit("Missing or duplicated audit targets.")
    config = {
        "export_file_path": "proof.ndjson",
        "use_stdin": False,
        "num_threads": 2,
        "stack_size_bytes": 67108864,
        "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }
    env = os.environ.copy()
    # Lake can provide relative paths. Resolve before switching to the temp directory.
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(build), *paths])
    with TemporaryDirectory() as tmp:
        export = Path(tmp) / config["export_file_path"]
        with export.open("wb") as out:
            subprocess.run(
                [tools["leanexport"], "Main", "--", *targets],
                cwd=tmp, env=env, stdout=out, check=True,
            )
        (Path(tmp) / "config.json").write_text(json.dumps(config), encoding="utf8")
        proc = subprocess.run(
            [tools["nanoda_bin"], "config.json"], cwd=tmp,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            encoding="utf8", errors="replace",
        )
        message = proc.stdout.strip()
        counts = re.findall(r"^Checked (\d+) declarations with no errors$", message, re.MULTILINE)
        if proc.returncode or len(counts) != 1 or int(counts[0]) < len(targets):
            raise SystemExit(message or f"Nanoda exited with status {proc.returncode}")
        return {
            "module": "Main",
            "targets": targets,
            "sources": {p.name: digest(p) for p in sorted((study / "lean").glob("*.lean"))},
            "tools": {name: digest(path) for name, path in tools.items()},
            "config": config,
            "export_bytes": export.stat().st_size,
            "export_sha256": digest(export),
            "declarations": int(counts[0]),
            "output": message,
        }


if __name__ == "__main__":
    print(json.dumps(replay(), ensure_ascii=False, indent=2))
