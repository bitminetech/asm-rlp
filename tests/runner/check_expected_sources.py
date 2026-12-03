#!/usr/bin/env python3
"""Check each registered statement against an externally selected Git tree."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


SEMANTICS = ("lean/Reference", "lean/Models", "lean/Imports", "docs/models")
FIXED_FILES = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "lean/verification-scope.json",
    "docs/reference/rlp.md", "tests/runner/check_lean_dependencies.py",
    "tests/runner/replay_lean.py", "tests/runner/lean/RlpAxiomAudit.lean",
    "tests/runner/check_arm64_linked_image.py", "tests/runner/check_x86_64_linked_image.py",
    "tests/runner/check_riscv64_linked_image.py",
)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def regular(root, relative):
    path = root / relative
    if path.resolve() != path or not path.is_file():
        raise ValueError(f"missing or redirected source: {relative}")
    return path


def providers(candidate, root_module):
    package_manifest = json.loads((candidate / "lake-manifest.json").read_text())
    local = (candidate / ".lake/build/lib/lean").resolve()
    directories = {local: "asm-rlp"}
    for pkg in package_manifest["packages"]:
        name = pkg["name"].strip("«»")
        directory = candidate / package_manifest["packagesDir"] / name / ".lake/build/lib/lean"
        directories[directory.resolve()] = name
    module_path = Path(*root_module.split("."))
    setup = json.loads((candidate / ".lake/build/ir" / module_path.with_suffix(".setup.json")).read_text())
    selected = {root_module: "asm-rlp"}
    for module, products in setup["importArts"].items():
        module_file = Path(*module.split(".")).with_suffix(".olean")
        artifact = (candidate / products[0]).resolve(strict=True)
        if artifact.parts[-len(module_file.parts):] != module_file.parts:
            raise ValueError(f"unexpected module file: {module}")
        directory = artifact.parents[len(module_file.parts) - 1]
        if directory not in directories:
            raise ValueError(f"unknown module provider: {module}: {directory}")
        selected[module] = directories[directory]
    encoded = json.dumps(selected, sort_keys=True, separators=(",", ":")).encode()
    proof_modules = {m for m, pkg in selected.items() if pkg == "asm-rlp" and m.startswith("RlpProofs.")}
    return proof_modules, hashlib.sha256(encoded).hexdigest()


def expected_tree(trusted, revision, suite):
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("a full external Git commit is required")
    if git(trusted, "rev-parse", "HEAD").decode().strip() != revision:
        raise ValueError("validator checkout differs from the externally selected commit")
    scope = json.loads(git(trusted, "show", revision + ":lean/verification-scope.json"))
    claims = [c for c in scope["claims"] if c["isa"] == suite]
    modules = set(scope["statementModules"][suite])
    root_module = f"RlpProofs.{suite}.Expected"
    if root_module not in modules or not claims:
        raise ValueError(f"missing expected statements for {suite}")
    if {(c["proof"], c["expected"], c["theorem"]) for c in claims} != {
        ("equal", f"Rlp.{suite}.Expected.{c['function']}", f"Rlp.{suite}.{c['function']}.equal")
        for c in claims
    }:
        raise ValueError(f"ambiguous statement registration for {suite}")
    paths = list(SEMANTICS) + list(FIXED_FILES)
    for module in modules:
        if not re.fullmatch(r"RlpProofs(?:\.[A-Za-z0-9_]+)+", module):
            raise ValueError(f"invalid module name: {module}")
        paths.append("lean/Proofs/" + module.replace(".", "/") + ".lean")
    result = {}
    for entry in git(trusted, "ls-tree", "-rz", revision, "--", *paths).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, blob = header.split()
        if mode not in (b"100644", b"100755") or kind != b"blob":
            raise ValueError(f"unexpected Git tree entry: {name!r}")
        result[name.decode()] = blob.decode()
    missing = set(paths) - set(SEMANTICS) - result.keys()
    if missing:
        raise ValueError(f"trusted statement lacks sources: {sorted(missing)}")
    return result, modules, root_module, scope["providerSHA256"][suite]


def requirement_bytes(name, content):
    if name != "docs/reference/rlp.md":
        return content
    # Only the ticks in CI-generated Results rows are mutable. The function
    # headings, table dimensions, remaining prose and all earlier requirements
    # are still compared byte for byte.
    marker = b"## Results\n\n<!-- CI generates the tick table for each function here. -->\n"
    prefix, sep, generated = content.partition(marker)
    rows, end, suffix = generated.partition(b"\n## ")
    tick = "✅".encode()
    pattern = rb"^\| (x86-64|ARM64|RISC-V) \|(?: (?:" + tick + rb")? \|){4}$"
    rows = re.sub(pattern, rb"| \1 |  |  |  |  |", rows, flags=re.MULTILINE)
    return prefix + sep + rows + end + suffix


def check(candidate, trusted, revision, suite):
    if candidate == trusted or trusted.is_relative_to(candidate) or candidate.is_relative_to(trusted):
        raise ValueError("the validator needs a separate trusted checkout")
    expected, modules, root_module, digest = expected_tree(trusted, revision, suite)
    for directory in SEMANTICS:
        root = candidate / directory
        if root.resolve() != root or not root.is_dir():
            raise ValueError(f"missing or redirected directory: {directory}")
        paths = set()
        for f in root.rglob("*"):
            if f.is_symlink():
                raise ValueError(f"symlink in {directory}: {f}")
            if f.is_file():
                paths.add(f.relative_to(candidate).as_posix())
        if paths != {p for p in expected if p.startswith(directory + "/")}:
            raise ValueError(f"{directory} contents differ from the trusted tree")
    for name, obj in expected.items():
        if requirement_bytes(name, regular(candidate, name).read_bytes()) != requirement_bytes(name, git(trusted, "cat-file", "blob", obj)):
            raise ValueError(f"source differs from the externally selected statement: {name}")

    # Lake records the transitive imports actually selected by the compiler.
    # Optional imports and alternate sources must not change the trusted closure.
    found, actual_digest = providers(candidate, root_module)
    if found != modules or actual_digest != digest:
        raise ValueError(f"compiled semantic module closure differs from the trusted tree for {suite}")
    print(f"{suite}: {len(expected)} trusted files and {len(modules)} statement modules at {revision}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--trusted", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--suite", choices=("ARM64", "RISCV64", "X86_64"), required=True)
    args = parser.parse_args()
    check(args.candidate.resolve(), args.trusted.resolve(), args.revision, args.suite)
