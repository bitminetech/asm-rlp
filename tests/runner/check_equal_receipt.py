#!/usr/bin/env python3
"""Issue build-specific receipts after statement, axiom, kernel and linked-image checks."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess


TARGETS = {"ARM64": "arm64", "X86_64": "x86_64", "RISCV64": "riscv64"}
WORKFLOW = ".github/workflows/ci.yml"


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args])


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def verify_builds(trusted, build, suite):
    # Use the externally selected comparison tools, image, build recipe and
    # linker. The container sees both source and downloaded artifacts read-only.
    platform = trusted / "platform/linux"
    image_id = subprocess.check_output([
        "docker", "build", "--quiet", "-f", str(platform / "Dockerfile"), str(platform)
    ], text=True).strip().splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image_id):
        raise ValueError(f"unexpected build image identifier {image_id!r}")
    docker = ["docker", "run", "--rm", "--network", "none", "--workdir", "/trusted",
              "-v", f"{trusted}:/trusted:ro", "-v", f"{build}:/build:ro", image_id]
    python = docker + ["python3", "-I"]
    if suite == "ARM64":
        subprocess.run(python + ["tests/runner/check_arm64_linked_image.py", "--build", "/build"], check=True)
    elif suite == "X86_64":
        subprocess.run(python + ["tests/runner/check_x86_64_linked_image.py",
                                 "--linux", "/build/linux-x86_64/runner", "--macos", "/build/macos-x86_64/runner",
                                 "--windows", "/build/windows-x86_64/runner.exe"], check=True)
        subprocess.run(python + ["tests/runner/check_x86_64_archive.py", "--build", "/build"], check=True)
    else:
        checker = python + ["tests/runner/check_riscv64_linked_image.py", "--runner", "/build/linux-riscv64/runner"]
        subprocess.run(checker + ["--archive", "/build/linux-riscv64/libasm-rlp.a"], check=True)
        for routine in ("decode", "measure", "encodeSize", "encode"):
            subprocess.run(checker + ["--certificate", routine], check=True)
    return image_id


def issue(args):
    candidate = args.candidate.resolve()
    trusted = args.trusted.resolve()
    build = args.build.resolve()
    checker = Path(__file__).resolve()
    if checker != trusted / "tests/runner/check_equal_receipt.py":
        raise ValueError("run the receipt checker from the externally selected checkout")
    if not re.fullmatch(r"[0-9a-f]{40}", args.commit) or git(candidate, "rev-parse", "HEAD").decode().strip() != args.commit:
        raise ValueError("candidate checkout differs from the requested CI commit")
    if not re.fullmatch(r"[1-9][0-9]*", args.run) or not re.fullmatch(r"[1-9][0-9]*", args.attempt):
        raise ValueError("a CI run and attempt are required")
    subprocess.run(["git", "-C", str(candidate), "diff", "--quiet", "HEAD", "--"], check=True)
    if git(candidate, "ls-files", "--others", "--exclude-standard", "--", "lean", "tests/runner/lean"):
        raise ValueError("untracked sources in a proof directory")
    if git(trusted, "rev-parse", "HEAD").decode().strip() != args.revision:
        raise ValueError("trusted checkout differs from the expected statement revision")
    if git(candidate, "show", args.commit + ":" + WORKFLOW) != git(trusted, "show", args.revision + ":" + WORKFLOW):
        raise ValueError("CI workflow differs from the externally selected workflow")
    scope = json.loads(git(trusted, "show", args.revision + ":lean/verification-scope.json"))
    if not args.function or len(set(args.function)) != len(args.function):
        raise ValueError("supply each required registered function once")
    type_check = runpy.run_path(str(checker.with_name("check_equal_type.py")))["check_claim"]
    claims = []
    for function in args.function:
        type_check(candidate, trusted, args.revision, args.suite, function)
        claim, = (c for c in scope["claims"] if (c["isa"], c["function"], c["proof"]) == (args.suite, function, "equal"))
        claims.append(claim)
    module = f"RlpProofs.{args.suite}.Supporting"
    # check_claim verified these candidate replay bytes against the external pin.
    subprocess.run(["python3", "-I", str(candidate / "tests/runner/replay_lean.py"), module], cwd=candidate, check=True)
    image_id = verify_builds(trusted, build, args.suite)
    records = []
    for claim in claims:
        artifacts = {}
        for os_name in claim["os"]:
            target = os_name + "-" + TARGETS[args.suite]
            directory = build / target
            runner = "runner.exe" if os_name == "windows" else "runner"
            artifacts[target] = {name: sha256(directory / name) for name in ("libasm-rlp.a", runner)}
        records.append({**claim, "artifacts": artifacts})
    receipt = {
        "standard": scope["standard"], "candidate": args.commit, "expectedCommit": args.revision,
        "ciRun": args.run, "ciAttempt": args.attempt, "workflowSHA256": sha256(trusted / WORKFLOW),
        "toolchain": (trusted / "lean-toolchain").read_text().strip(),
        "freshKernelModule": module, "imageComparisonToolchain": image_id,
        "permittedAxioms": ["propext", "Classical.choice", "Quot.sound"], "checked": records,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Checked {len(records)} equal claims for {args.suite} at {args.commit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("candidate", "trusted", "build", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("revision", "commit", "run", "attempt"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--suite", choices=sorted(TARGETS), required=True)
    parser.add_argument("--function", action="append", required=True)
    issue(parser.parse_args())
