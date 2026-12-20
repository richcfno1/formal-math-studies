"""Prepare the four masks and run the repository's direct Lean verifier."""

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import zlib

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY.parents[1] / "tools"))
from verify_study import verify_direct

DIGEST = "db80c30f1d9e0f27b52e8a83f8b096dc42898abc88302a57c1fc628fcd33c3d7"
SIZE = 1 << 25


def prepare_reverse(raw, directory):
    """Propose the second projection of the reverse loop for each color.

    These values are untrusted hints. Lean checks each one against the
    original loop and uses it only through the corresponding equality.
    """
    planes = [int.from_bytes(raw[i*SIZE:(i+1)*SIZE], "little") for i in range(4)]
    union = planes[0] | planes[1] | planes[2] | planes[3]
    for g in range(11):
        target = union
        for j, plane in enumerate(planes):
            target &= plane if (g + 1) & (1 << j) else union ^ plane
        front = seen = 0
        for i in reversed(range(27)):
            step = 1 << i
            mask = (1 << step) - 1
            for j in range(26 - i):
                mask |= mask << (step << (j + 2))
            front = ((target | front) << step) & (mask << (2 * step))
            seen |= front
        (directory / f"cert{4 + g}.bin").write_bytes(seen.to_bytes(SIZE, "little"))


def main():
    meta = json.loads((STUDY / "metadata.json").read_text(encoding="utf-8"))
    packed = (STUDY / "data" / "planes.zlib").read_bytes()
    if hashlib.sha256(packed).hexdigest() != DIGEST:
        raise SystemExit("Unexpected digest for planes.zlib")
    raw = zlib.decompress(packed)
    if len(raw) != 4 * SIZE:
        raise SystemExit("Unexpected size for the four masks")
    print(f"Checked data/planes.zlib  {DIGEST}")
    with tempfile.TemporaryDirectory(prefix="pyramid-") as tmp:
        for i in range(4):
            (Path(tmp) / f"cert{i}.bin").write_bytes(raw[i * SIZE:(i + 1) * SIZE])
        prepare_reverse(raw, Path(tmp))
        del raw
        env = dict(os.environ, PYRAMID_MASK_DIR=tmp, LEAN_NUM_THREADS="1")
        verify_direct(STUDY, meta, env, keep_build=False)


if __name__ == "__main__":
    main()
