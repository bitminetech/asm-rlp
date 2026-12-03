#!/usr/bin/env python3
"""Check one registered equal theorem and its axioms in the pinned Lean environment."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

import runpy

# Python isolated mode excludes the script directory from sys.path. Resolve
# the companion checker relative to this trusted script.
check = runpy.run_path(str(Path(__file__).with_name("check_expected_sources.py")))["check"]


COMMAND = """
open Lean Elab Command Meta in
elab "check_registered_rlp_type " proof:ident " against " expected:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo proof
  let obligation ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo expected
  liftTermElabM do
    let .thmInfo info ← getConstInfo declaration
      | throwError "{declaration} must be a theorem"
    let expectedInfo ← getConstInfo obligation
    unless expectedInfo.levelParams.isEmpty && info.levelParams.isEmpty do
      throwError "registered RLP claims must have a concrete target"
    unless ← isDefEq expectedInfo.type (.sort .zero) do
      throwError "{obligation} is not a proposition"
    unless ← withTransparency .all <| isDefEq info.type (mkConst obligation) do
      throwError "type of {declaration} differs from {obligation}"
"""


def audit_source(suite, claim):
    # Inputs come from the externally selected git tree. Check identifiers so
    # a registry typo cannot introduce extra Lean source into this command.
    for name in (claim["theorem"], claim["expected"]):
        if not re.fullmatch(r"(?:[A-Za-z][A-Za-z0-9_]*\.)+[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError(f"invalid Lean declaration name {name!r}")
    return (
        f"import RlpProofs.{suite}.Supporting\nimport RlpAxiomAudit\n"
        + COMMAND
        + f"\ncheck_registered_rlp_type {claim['theorem']} against {claim['expected']}\n"
        + f"audit_rlp_axioms {claim['theorem']}\n"
    )


def check_audit_imports(candidate, suite, audit_setup):
    # The statement, theorem audit and replay must resolve every shared
    # semantic module to the same compiled artifact.
    build = candidate / ".lake/build"
    expected_module = f"RlpProofs.{suite}.Expected"
    supporting_module = f"RlpProofs.{suite}.Supporting"

    def imports(setup):
        return {name: (candidate / paths[0]).resolve(strict=True)
                for name, paths in json.loads(setup.read_text())["importArts"].items()}

    def local(module, directory, suffix):
        return build / directory / Path(*module.split(".")).with_suffix(suffix)

    expected = imports(local(expected_module, "ir", ".setup.json"))
    expected[expected_module] = local(expected_module, "lib/lean", ".olean").resolve(strict=True)
    supporting = imports(local(supporting_module, "ir", ".setup.json"))
    for name, artifact in expected.items():
        if supporting.get(name) != artifact:
            raise ValueError(f"proof replay selected a different semantic module: {name}")
    supporting[supporting_module] = local(supporting_module, "lib/lean", ".olean").resolve(strict=True)
    supporting["RlpAxiomAudit"] = local("RlpAxiomAudit", "lib/lean", ".olean").resolve(strict=True)
    audit = imports(audit_setup)
    for name, artifact in supporting.items():
        if audit.get(name) != artifact:
            raise ValueError(f"the type audit and kernel replay disagree on {name}")


def check_claim(candidate, trusted, revision, suite, function):
    check(candidate, trusted, revision, suite)
    content = subprocess.check_output([
        "git", "-C", str(trusted), "show", revision + ":lean/verification-scope.json"
    ])
    claims = [c for c in json.loads(content)["claims"]
              if c["isa"] == suite and c["function"] == function and c["proof"] == "equal"]
    if len(claims) != 1:
        raise ValueError(f"expected one equal registration for {suite}.{function}")
    setup = candidate / ".lake/build/ir" / f"Rlp{suite}Audit.setup.json"
    if not setup.is_file():
        raise ValueError(f"build the {suite} proof audit first")
    check_audit_imports(candidate, suite, setup)
    with tempfile.TemporaryDirectory(prefix="rlp-type-check-") as directory:
        source = Path(directory, "Registered.lean")
        source.write_text(audit_source(suite, claims[0]))
        subprocess.run(["lake", "env", "lean", "--setup", str(setup), str(source)], cwd=candidate, check=True)
    print(f"{claims[0]['theorem']} matches {claims[0]['expected']} at {revision}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--trusted", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--suite", choices=("ARM64", "RISCV64", "X86_64"), required=True)
    parser.add_argument("--function", choices=("rlp_decode", "rlp_measure", "rlp_encode_size", "rlp_encode"), required=True)
    args = parser.parse_args()
    check_claim(args.candidate.resolve(), args.trusted.resolve(), args.revision, args.suite, args.function)
