#!/usr/bin/env python3
"""Replay one module in a fresh Lean kernel using Lake's exact module resolution."""
import errno
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def replay(module):
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module):
        raise ValueError(f"invalid module name {module!r}")
    path = Path(*module.split("."))
    build = ROOT / ".lake/build"
    setup = json.loads((build / "ir" / path.with_suffix(".setup.json")).read_text())
    # EthLib's base and RLP modules come from distinct packages. select the
    # olean for each module exactly as Lake did when elaborating the root.
    artifacts = {name: Path(paths[0]) for name, paths in setup["importArts"].items()}
    artifacts[module] = build / "lib/lean" / path.with_suffix(".olean")
    with tempfile.TemporaryDirectory(prefix="rlp-lean-replay-", dir=build) as merged:
        for name, olean in artifacts.items():
            if olean.suffix != ".olean" or not olean.is_file():
                raise ValueError(f"missing public olean for {name}: {olean}")
            dst = Path(merged, *name.split(".")).with_suffix(".olean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            for suffix in ("", ".server", ".private", ".ir"):
                src = olean.with_suffix(".ir") if suffix == ".ir" else Path(str(olean) + suffix)
                dest = dst.with_suffix(".ir") if suffix == ".ir" else Path(str(dst) + suffix)
                if src.is_file():
                    try:
                        os.link(src, dest)
                    except OSError as exc:
                        if exc.errno != errno.EXDEV:
                            raise
                        shutil.copyfile(src, dest)
        subprocess.run(["leanchecker", "--fresh", module], cwd=ROOT, check=True,
                       env={**os.environ, "LEAN_PATH": merged})


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: replay_lean.py MODULE")
    replay(sys.argv[1])
