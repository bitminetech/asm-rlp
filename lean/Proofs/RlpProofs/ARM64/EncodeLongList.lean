import RlpProofs.ARM64.EncodeMove
import RlpProofs.ARM64.EncodeListInfer
import RlpProofs.ARM64.EncodeLongPrefix

namespace Rlp.ARM64
open Rlp.Reference Crypto.ARM64.Imported
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

def encodeLongListEvents (base sp out : Addr) (payload : Nat) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x4b8#64) sp] ++ encodeListInferEvents base sp payload 1 ++
    EncodeLengthSite.list.longPrefixEvents base sp out payload

set_option maxRecDepth 16384 in
/-- The long-list route starts at the native width initializer, recovers the
payload from its scratch length, and emits the canonical list header. -/
theorem encode_long_list {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {payload : Nat}
    (long : 56 ≤ payload) (totalFits : prefixSize payload + payload < wordLimit)
    (total : s.readReg64 .x4 = BitVec.ofNat 64 (prefixSize payload + payload))
    (pc : s.pc = base + 0x4b8#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (writable : ∀ i, i < 1+byteLength payload → s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true)
    (owned : ∀ i, i < 1+byteLength payload → P (s.readReg64 .x11 + BitVec.ofNat 64 i)) :
    let header : ByteArray := ⟨#[UInt8.ofNat (247 + byteLength payload)]⟩ ++ bigEndian payload
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 108 ∧
      after.pc = base + 0x4fc#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ ByteDelta s.mem after.mem (s.readReg64 .x11) header ∧
      after.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (1 + byteLength payload) ∧
      CopyKeepsLoop s after ∧ (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeLongListEvents base s.sp (s.readReg64 .x11) payload := by
  let first := (s.writeReg64 .x5 1#64).advancePC
  have lead : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] first :=
    encode_movz 5 1#16 (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped live code
  have begin : first.pc = base + 0x4bc#64 := by simp [first, pc, BitVec.add_assoc]
  have guess : first.readReg64 .x5 = 1#64 := by simp [first, Arm64.Reg.x5]
  have size : first.readReg64 .x4 = s.readReg64 .x4 := by simp [first, Arm64.Reg.x4, Arm64.Reg.x5]
  have payloadFits : payload < wordLimit := by omega
  have least : 1 ≤ byteLength payload := byteLength_pos (by omega)
  obtain ⟨widthState, search, inferred, count, ready, memory, active, width, amount, heldCursor, keptLoop, searchEvents⟩ :=
    encode_list_infer (ret := ret) (guess := 1) long totalFits (by decide) least
      (size.trans total) guess begin mapped live code
  -- The search modifies only the width and payload temporaries.
  have cursor : widthState.readReg64 .x11 = s.readReg64 .x11 :=
    by
      have same : first.readReg64 .x11 = s.readReg64 .x11 := by
        simp [first, Arm64.Reg.x11, Arm64.Reg.x5]
      exact heldCursor.trans same
  obtain ⟨after, bytes, body, bodyCount, done, finished, codeLoaded, endCursor, delta, _, _, writePerms, readPerms, keptAfter, prefixEvents⟩ :=
    EncodeLengthSite.list.long_prefix (ret := ret) long payloadFits width amount ready
      (memory.symm ▸ mapped) active code
      (fun i h => by rw [cursor, memory]; exact writable i h)
      (fun i h => by rw [cursor]; exact owned i h)
  have bound : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from payloadFits)
  have keptFirst : CopyKeepsLoop s first :=
    (copy_loop_write_kept s 5 _ (by decide)).trans (copy_loop_advance_kept _)
  refine ⟨after, _, (lead.append inferred).append body, ?_, done, finished, codeLoaded, ?_, ?_,
    (keptFirst.trans keptLoop).trans keptAfter, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, bodyCount]
    omega
  · simpa only [memory, cursor, EncodeLengthSite.kind, PayloadKind.offset] using delta
  · simpa only [cursor] using endCursor
  · intro a n
    rw [writePerms, memory]
    rfl
  · intro a n read
    apply readPerms
    rw [memory]
    exact read
  · rw [searchEvents, prefixEvents, keptLoop.stack, keptFirst.stack, cursor, pc]
    rfl

end Rlp.ARM64
