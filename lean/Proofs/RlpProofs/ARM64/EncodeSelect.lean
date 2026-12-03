import RlpProofs.Region
import RlpProofs.ARM64.EncodeTraversal
import RlpProofs.ARM64.EncodeCopyState

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def encodeSelectEvents (base sp row : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3f8#64) sp, measureEvent (base+0x3fc#64) sp,
    measureEvent (base+0x400#64) sp, measureEvent (base+0x404#64) sp
      (measureByteRange row 8 ++ measureByteRange (row+8#64) 8)]

set_option maxRecDepth 16384 in
/-- The next table row is read using the actual shifted record counter.
Both read words are tied to the portable item table. -/
theorem encode_select_record {P : Addr → Prop} {base ret : Addr} {items data scratch output : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray} {i : Nat}
    {before state : Arm64.State}
    (next : i < records.size)
    (cursor : EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before state i)
    (code : CodeProtected P base)
    (readable : ∀ a, (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Contains a → state.mem.canRead a 1 = true)
    (owned : ∀ a, items.Contains a → P a) :
    let row := records[i]
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 4 ∧
      after.pc = base + 0x408#64 ∧ (program base).CodeLoaded after.mem ∧ after.status = .Running ∧
      after.readReg64 .x17 = items.base + BitVec.ofNat 64 (itemsOffset + 32*i) ∧
      after.readReg64 .x2 = BitVec.ofNat 64 (if row.kind = .bytes then 1 else 2) ∧
      after.readReg64 .x3 = BitVec.ofNat 64 row.offset ∧ after.mem = state.mem ∧
      after.readReg64 .x11 = state.readReg64 .x11 ∧ CopyKeepsLoop state after ∧ trace = encodeSelectEvents base state.sp
        (items.base+BitVec.ofNat 64 (itemsOffset+32*i)) := by
  let row := records[i]
  let checked := (comparedState state 16 (.reg 13)).setPC (base + 0x400#64)
  have extent := cursor.sourceTable.1.2.2.2.1
  have itemsValid := cursor.sourceTable.1.1.1
  have capacity := cursor.sourceTable.1.1.2.2.2.1
  have countFits : records.size < 2^64 := by
    change items.bytes < wordLimit at capacity
    unfold wordLimit at capacity
    omega
  have iFits : i < 2^64 := by omega
  have lowIndex : (state.readReg64 .x16).toNat < (state.readReg64 .x13).toNat := by
    rw [cursor.index, cursor.count, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt iFits, Nat.mod_eq_of_lt countFits]
    exact next
  have guard := encode_record_check (ret := ret) cursor.pc cursor.codeLoaded cursor.live code
  rw [if_neg (Nat.not_le_of_gt lowIndex)] at guard
  have addressPath := encode_record_address (s := checked) (ret := ret)
    rfl cursor.codeLoaded cursor.live code
  let addrState := (checked.writeReg64 .x17
    (checked.readReg64 .x12 + (checked.readReg64 .x16 <<< (5 : Nat)))).advancePC
  have indexShift : (BitVec.ofNat 64 i <<< (5 : Nat)) = BitVec.ofNat 64 (32*i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have addr : addrState.readReg64 .x17 = items.base + BitVec.ofNat 64 (itemsOffset + 32*i) := by
    change ((checked.writeReg64 .x17 _).advancePC).readReg64 .x17 = _
    rw [reg_advance]
    have table : checked.readReg64 .x12 = items.base + BitVec.ofNat 64 itemsOffset := cursor.table
    have idx : checked.readReg64 .x16 = BitVec.ofNat 64 i := cursor.index
    simp [Arm64.Reg.x17, table, idx, indexShift, BitVec.ofNat_add, BitVec.add_assoc]
  have tableRow := cursor.sourceTable.2 ⟨i, next⟩
  let index := itemsOffset + 32*i
  let kind := BitVec.ofNat 64 (if row.kind = .bytes then 1 else 2)
  let payload := BitVec.ofNat 64 row.offset
  have row0 : addrState.mem.read64 (addrState.readReg64 .x17) = kind := by
    rw [addr]
    exact read_word_at tableRow.1
  have row8 : addrState.mem.read64 (addrState.readReg64 .x17 + 8#64) = payload := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_word_at tableRow.2.1
  have canRead (off : Nat) (fits : off + 8 ≤ 32) :
      addrState.mem.canRead (items.base + BitVec.ofNat 64 (index + off)) 8 = true :=
    by
      have valid : (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Valid :=
        (subregion itemsValid extent (by omega)).1
      have read := caller_region_read state.mem _ valid readable (32*i+off) 8 (by change 32*i+off+8 ≤ 32*records.size; omega)
      simpa only [Region.base, index, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc] using read
  have can0 : addrState.mem.canRead (addrState.readReg64 .x17) 8 = true := by
    rw [addr]
    simpa only [Nat.add_zero, index] using canRead 0 (by decide)
  have can8 : addrState.mem.canRead (addrState.readReg64 .x17 + 8#64) 8 = true := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact canRead 8 (by decide)
  have grant (lane : Nat) (fits : lane < 16) :
      P (addrState.readReg64 .x17 + BitVec.ofNat 64 lane) := by
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact owned _ (caller_region_contains_offset items itemsValid _ (by omega))
  have atLoad : addrState.pc = base + 0x404#64 := by
    simp [addrState, checked, Arm64.State.setPC, BitVec.add_assoc]
  have loads := encode_record_kind_offset (s := addrState) (ret := ret) atLoad
    cursor.codeLoaded cursor.live code kind payload row0 row8 can0 can8 grant
  have guardKeeps : CopyKeepsLoop state checked :=
    (copy_loop_flags_kept state _).trans (copy_loop_pc_kept _ _)
  have addressKeeps : CopyKeepsLoop checked addrState :=
    (copy_loop_write_kept checked 17 _ (by decide)).trans (copy_loop_advance_kept _)
  have loadsKeep : CopyKeepsLoop addrState ((addrState.writeReg64 .x2 kind).writeReg64 .x3 payload).advancePC :=
    ((copy_loop_write_kept addrState 2 _ (by decide)).trans (copy_loop_write_kept _ 3 _ (by decide))).trans
      (copy_loop_advance_kept _)
  refine ⟨_, _, (guard.append addressPath).append loads, rfl, ?_, cursor.codeLoaded,
    cursor.live, ?_, ?_, ?_, rfl, ?_, (guardKeeps.trans addressKeeps).trans loadsKeep, ?_⟩
  · simp [atLoad, BitVec.add_assoc]
  · simpa [Arm64.Reg.x17, Arm64.Reg.x2, Arm64.Reg.x3] using addr
  · simp [Arm64.Reg.x2, Arm64.Reg.x3]
    rfl
  · simp [Arm64.Reg.x2, Arm64.Reg.x3]
    rfl
  · have same : checked.readReg64 .x11 = state.readReg64 .x11 := rfl
    simp [addrState, Arm64.Reg.x11, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x17]
    exact same
  · have checkedPC : checked.pc = base+0x400#64 := rfl
    simp only [encodeSelectEvents, cursor.pc, checkedPC, atLoad, guardKeeps.stack, addressKeeps.stack, addr,
      List.cons_append, List.nil_append, BitVec.add_assoc] <;> rfl

end Rlp.ARM64
