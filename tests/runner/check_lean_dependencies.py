#!/usr/bin/env python3
"""Check the exact Lean dependency revisions and the imported RLP source closure."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def check_models(repo, gitlinks):
    for path, revision in gitlinks.items():
        expected = ["160000", revision, "0", path]
        if git(repo, "ls-files", "--stage", "--", path).split() != expected:
            raise ValueError(f"{path} differs from its pinned gitlink")
        model = repo / path
        if git(model, "rev-parse", "HEAD") != revision or git(model, "status", "--porcelain"):
            raise ValueError(f"{path} checkout differs from its pinned revision")
    subprocess.run([sys.executable, "-I", str(repo / "tests/runner/prepare_riscv64_sail_profile.py"),
                    "--check"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", action="store_true", help="also verify the initialized ISA submodules")
    args = parser.parse_args()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
    packages = ROOT / manifest["packagesDir"]
    for p in manifest["packages"]:
        repo = packages / p["name"].strip("«»")
        if p["type"] != "git" or not re.fullmatch("[0-9a-f]{40}", p["rev"]):
            raise ValueError(f"{repo.name} has no exact revision")
        if git(repo, "rev-parse", "HEAD") != p["rev"] or git(repo, "status", "--porcelain"):
            raise ValueError(f"{repo.name} differs from its pin")
    models = packages / scope["models"]["package"]
    if git(models, "rev-parse", "HEAD") != scope["models"]["commit"]:
        raise ValueError("ISA model dependency differs from its pin")
    if args.models:
        check_models(models, scope["models"]["gitlinks"])
    ref = scope["reference"]
    directory = ROOT / ref["path"]
    entries = list(directory.rglob("*"))
    if directory.is_symlink() or any(p.is_symlink() for p in entries):
        raise ValueError("symlink in imported reference")
    files = {p.relative_to(directory).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
             for p in entries if p.is_file()}
    if files != ref["sha256"]:
        raise ValueError("EthLib source closure differs from recorded SHA-256 digests")
    for path in files:
        if path.endswith(".lean") and (models / "lean/Imports/ethlib" / path).exists():
            raise ValueError(f"ambiguous imported module {path}")
    print(f"{len(manifest['packages'])} Git pins and {len(files)} imported files checked")


if __name__ == "__main__":
    main()
