import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
elab "audit_rlp_axioms " names:ident+ : command => do
  for name in names do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
    let deps ← collectAxioms decl
    let extra := deps.filter fun dep => !#[``propext, ``Classical.choice, ``Quot.sound].contains dep
    unless extra.isEmpty do throwError "Forbidden axioms in {decl}: {extra}"
    logInfo m!"{decl}: {deps}"
