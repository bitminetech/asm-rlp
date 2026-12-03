import RlpProofs.RISCV64.Supporting
import RlpAxiomAudit

audit_rlp_axioms Rlp.RISCV64.Routine.certified
  Rlp.RISCV64.Routine.stepSail
  Rlp.RISCV64.Scheduled.toSail
  Rlp.RISCV64.ReturnPath.runSail
  Rlp.RISCV64.measure_prelude_effect
  Rlp.RISCV64.MeasureExit.returnPath
