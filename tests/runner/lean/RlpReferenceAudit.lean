import RlpProofs.ReferenceFacts
import RlpAxiomAudit

audit_rlp_axioms Rlp.Reference.decode_sufficient
  Rlp.Reference.encode_size_exact
  Rlp.Reference.measure_short
  Rlp.Reference.measure_sufficient
  Rlp.Reference.lengths_recurrence
  Rlp.Reference.subtree_le_root
  Rlp.Reference.encode_itemAt
  Rlp.Reference.encode_complete
  Rlp.Reference.rlp_encode_canonical
  Rlp.Reference.child_add_fits
  Rlp.Reference.recover_list_payload
  Rlp.Reference.readHeader_sound
  Rlp.Reference.decode_accepted
  Rlp.Reference.readHeader_complete
  Rlp.Reference.decode_acceptance_iff
  Rlp.Reference.total_child_iterations
  Rlp.Reference.DecoderRecords.result
  Rlp.Layout.public_measure
  Rlp.Layout.public_encode_size
  Rlp.Layout.public_encode_observation
