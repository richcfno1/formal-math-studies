"""Replay the compiled targets independently using leanexport and Nanoda.

Run in an environment in which LEAN_PATH points to the freshly built study and
Mathlib modules. The script writes a JSON record to stdout. Large proof exports
stay in a temporary directory. No local or remote proof source is modified.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def digest(path):
    d = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            d.update(block)
    return d.hexdigest()


def replay():
    study = Path(__file__).resolve().parents[1]
    audit = (study / "lean" / "Audit.lean").read_text("utf8")
    targets = re.findall(r"^#print axioms\s+(\S+)", audit, re.M)
    assert targets and len(targets) == len(set(targets))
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
    tools = {key: Path(shutil.which(key)).resolve() for key in ("leanexport", "nanoda_bin")}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        proof = work / "proof.ndjson"
        with proof.open("wb") as stream:
            a = subprocess.run([tools["leanexport"], "Main", "--", *targets],
                               cwd=work, stdout=stream, check=True)
        (work / "config.json").write_text(json.dumps(config), "utf8")
        b = subprocess.run([tools["nanoda_bin"], "config.json"], cwd=work, check=True,
                           capture_output=True, encoding="utf8")
        log = (b.stdout + b.stderr).strip()
        counts = re.findall(r"^Checked (\d+) declarations with no errors$", log, re.M)
        assert len(counts) == 1 and int(counts[0]) >= len(targets), log[-800:]
        return dict(module="Main", targets=targets, config=config,
                    tool_sha256={k: digest(v) for k, v in tools.items()},
                    export_sha256=digest(proof), export_bytes=proof.stat().st_size,
                    exit=[a.returncode, b.returncode], declarations=int(counts[0]), output=log)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
