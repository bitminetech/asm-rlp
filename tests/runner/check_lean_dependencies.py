#!/usr/bin/env python3
"""Check the exact Lean dependency revisions and the imported RLP source closure."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def main():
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
