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
  Rlp.Reference.DecoderStack.pop
  Rlp.Reference.DecoderStack.complete
  Rlp.Reference.DecoderStack.link_sentinel
  Rlp.Reference.decode_records_fit
  Rlp.Reference.readLengthWord_toNat
  Rlp.Layout.Call.resultAt_transport
  Rlp.Reference.encode_stream
  Rlp.Reference.encode_subtree_span
  Rlp.Reference.wirePiece_list
