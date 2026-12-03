import RlpProofs.ARM64.Supporting
import RlpAxiomAudit

audit_rlp_axioms Rlp.ARM64.HeaderSite.execute
  Rlp.ARM64.CarrySite.step
  Rlp.ARM64.image_decodes
  Rlp.ARM64.runToReturn_sound
  Rlp.ARM64.measure_insufficient_scratch
  Rlp.ARM64.measure_child_sum
  Rlp.ARM64.measure_store
  Rlp.ARM64.measure_record_dispatch
  Rlp.ARM64.measure_singleton
  Rlp.ARM64.measure_list_payload
  Rlp.ARM64.scratch_suffix_store
  Rlp.ARM64.measure_return_when_done
  Rlp.ARM64.measure_success_of_entry
  Rlp.ARM64.measure_serial_of_entry
  Rlp.ARM64.DecodeExit.returns
  Rlp.ARM64.decode_empty_scheduled
  Rlp.ARM64.ProtectedPath.scheduled
