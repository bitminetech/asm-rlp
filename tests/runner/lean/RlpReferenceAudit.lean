import RlpProofs.Baseline
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let names := #[``Rlp.Reference.decode_sufficient, ``Rlp.Reference.encode_size_exact,
    ``Rlp.Reference.measure_short, ``Rlp.Reference.measure_sufficient, ``Rlp.Reference.lengths_recurrence,
    ``Rlp.Reference.subtree_le_root, ``Rlp.Reference.rlp_encode_canonical]
  for name in names do
    let deps ← collectAxioms name
    let extra := deps.filter fun dep => !#[``propext, ``Classical.choice, ``Quot.sound].contains dep
    unless extra.isEmpty do throwError "Forbidden axioms in {name}: {extra}"
    logInfo m!"{name}: {deps}"
