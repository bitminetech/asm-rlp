"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>.txt: the runner output of each target.
  Its "FUNCTION <name> PASS" lines give the functions whose vectors all passed.
- BUILD_DIR holds linux-<isa>/calls.txt from platform/check.py: the calls
  each function makes.

An OS cell gets a tick when that target's runner printed PASS for the
function. A function with no vectors of its own (an L0 helper) is tested
through the functions that call it: it gets a tick when every L2 function
that reaches it passed on that target. A missing results file leaves the
cells of its target empty. An equal tick requires a checked receipt from this
CI run covering every supported build of the ISA.
"""

import argparse
import glob
import json
from pathlib import Path
import os
import re
import sys

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


def documented():
    """[(path, [(function, role)])] in document order."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8", errors="replace") as f:
        return {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", f.read(), re.M)}


def callers(build_dir, isa):
    """{callee: {callers}} from calls.txt."""
    graph = {}
    path = os.path.join(build_dir, f"linux-{isa}", "calls.txt")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                caller, callee = line.split()
                graph.setdefault(callee, set()).add(caller)
    return graph


def reaching_l2(function, graph, roles):
    """The L2 functions that call function, directly or through others."""
    seen, todo, found = set(), [function], set()
    while todo:
        for caller in graph.get(todo.pop(), ()):
            if caller in seen:
                continue
            seen.add(caller)
            if roles.get(caller) == "L2":
                found.add(caller)
            todo.append(caller)
    return found


def tick(function, role, os_name, isa, results_dir, graph, roles):
    if (os_name, isa) not in SUPPORTED:
        return False
    ok = passed(results_dir, os_name, isa)
    if function in ok:
        return True
    if role == "L2":
        return False
    tested_by = reaching_l2(function, graph, roles)
    return bool(tested_by) and tested_by <= ok


def checked_proofs(proof_dir, commit, run, revision):
    if proof_dir is None:
        return set()
    registry = json.loads(Path("lean/verification-scope.json").read_text())["claims"]
    selected = {(c["isa"], c["function"]): c for c in registry}
    proofs = set()
    for path in sorted(proof_dir.glob("equal-*.json")):
        receipt = json.loads(path.read_text())
        if (receipt["candidate"], receipt["ciRun"], receipt["expectedCommit"]) != (commit, run, revision):
            raise ValueError(f"{path}: proof belongs to another candidate, run or statement revision")
        for claim in receipt["checked"]:
            isa, function = claim["isa"], claim["function"]
            expected = selected[(isa, function)]
            target = isa.lower()
            if any(claim.get(key) != value for key, value in expected.items()) or claim["proof"] != "equal":
                raise ValueError(f"{path}: unregistered proof")
            artifacts = claim["artifacts"]
            if set(artifacts) != {o + "-" + target for o in expected["os"]}:
                raise ValueError(f"{path}: incomplete build coverage for {function}")
            for platform, files in artifacts.items():
                runner = "runner.exe" if platform.startswith("windows-") else "runner"
                if set(files) != {"libasm-rlp.a", runner} or not all(
                    re.fullmatch("[0-9a-f]{64}", sha) for sha in files.values()
                ):
                    raise ValueError(f"{path}: missing build digest for {platform}")
            if (function, target) in proofs:
                raise ValueError(f"{path}: duplicate receipt for {isa}.{function}")
            proofs.add((function, target))
    return proofs


def table(function, role, results_dir, graphs, roles, proofs):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if tick(function, role, o, isa, results_dir, graphs[isa], roles) else "" for o in OSES]
        lines.append("| " + " | ".join([label] + cells + [TICK if (function, isa) in proofs else ""]) + " |")
    return "\n".join(lines)


def main(results_dir, build_dir, proofs):
    docs = documented()
    roles = {f: r for _, functions in docs for f, r in functions}
    graphs = {isa: callers(build_dir, isa) for isa, _ in ISAS}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, r, results_dir, graphs, roles, proofs) for f, r in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results_dir")
    parser.add_argument("build_dir")
    parser.add_argument("--proofs", type=Path)
    parser.add_argument("--commit")
    parser.add_argument("--run")
    parser.add_argument("--revision")
    args = parser.parse_args()
    if args.proofs is not None and not all((args.commit, args.run, args.revision)):
        parser.error("receipt input requires --commit, --run and --revision")
    main(args.results_dir, args.build_dir, checked_proofs(args.proofs, args.commit, args.run, args.revision))
