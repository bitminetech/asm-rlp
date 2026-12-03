import RlpProofs.ARM64.DecodeTable
import RlpProofs.ARM64.DecodeCloseGuard

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout Crypto.ARM64.Imported

set_option maxRecDepth 16384

theorem parent_address {s : Arm64.State} {items : Addr} {i : Nat}
    (table : s.readReg64 .x4 = items + 24) (parent : s.readReg64 .x9 = BitVec.ofNat 64 i) :
    s.readReg64 .x4 + (s.readReg64 .x9 <<< 5) = items + BitVec.ofNat 64 (slotOffset i) := by
  rw [table,parent,BitVec.shiftLeft_eq_mul_twoPow]
  change items+BitVec.ofNat 64 24+(BitVec.ofNat 64 i*BitVec.ofNat 64 32) = _
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add,Nat.mul_comm i]
  rfl

/-- Both close paths recover the selected record address by multiplying the
parent index by the 32-byte slot stride. -/
theorem decode_index_parent {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (afterPop : Bool)
    (pc : s.pc = base+(if afterPop then 0x1e4 else 0x1c8)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let t := (s.writeReg64 .x17 (s.readReg64 .x4 + (s.readReg64 .x9 <<< 5))).advancePC
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] t ∧
      t.pc = base+(if afterPop then 0x1e8 else 0x1cc) := by
  let off : Nat := if afterPop then 0x1e4 else 0x1c8
  let i := Arm64.Instr.addSubShift .W64 .ADD .x17 .x4 .x9 .LSL 5
  let t := (s.writeReg64 .x17 (s.readReg64 .x4 + (s.readReg64 .x9 <<< 5))).advancePC
  have start : s.pc = base+BitVec.ofNat 64 off := by cases afterPop <;> exact pc
  have site : imageInstruction off = some i := by cases afterPop <;> decide +kernel
  have h := step_loaded (by cases afterPop <;> decide) site start mapped live
  have step : Arm64.Step (program base) s t := by
    simpa [t,i,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.evalAddSub,Arm64.shiftVal,
      Arm64.shift64,Arm64.State.readReg,Arm64.State.writeReg,unsigned_add_result] using h
  have checked := ProtectedRetirement.of_step (s := s) (t := t) (by cases afterPop <;> decide) site start mapped
    live live step rfl (fetch_protected code (by cases afterPop <;> decide) start)
    (by simp [ProtectedAccesses,dataAccesses,i])
  refine ⟨.next checked rfl (.empty _),?_⟩
  cases afterPop <;> simp [pc,BitVec.add_assoc]

private def readLink := Arm64.Instr.ldr .W64 .X64 false .x12 (.Offset .x17 24)
private def saveCount := Arm64.Instr.str .X64 .x14 (.Offset .x17 24)

/-- A close reads the temporary parent link before overwriting that word. -/
theorem decode_read_link {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x1cc) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (read : s.mem.canRead (s.readReg64 .x17+24) 8 = true)
    (own : ∀ lane, lane < 8 → P (s.readReg64 .x17+24+BitVec.ofNat 64 lane)) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x17+24) 8)]
      (readWordResult s 12 17 24) := by
  have site : imageInstruction 0x1cc = some readLink := by decide +kernel
  have step := readWord_step (by decide) site pc mapped live read
  have checked := ProtectedRetirement.of_step (s := s) (t := readWordResult s 12 17 24)
    (by decide) site pc mapped live live step rfl (fetch_protected code (by decide) pc)
    (by simpa [ProtectedAccesses,dataAccesses,readLink,Arm64.evalAddrMode,Arm64.MemWidth.bytes] using own)
  exact .next checked rfl (.empty _)

/-- STR replaces the backlink with the final count and reports exactly its
eight written bytes. No other memory or CPU register changes. -/
theorem decode_save_count {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x1d4) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (write : s.mem.canWrite (s.readReg64 .x17+24) 8 = true)
    (own : ∀ lane, lane < 8 → P (s.readReg64 .x17+24+BitVec.ofNat 64 lane)) :
    let addr := s.readReg64 .x17+24
    let mem := s.mem.write64 addr (s.readReg64 .x14)
    ProtectedPrefix P base ret s [{ measureEvent s.pc s.sp with writes := measureByteRange addr 8 }]
      (s.setMem mem).advancePC ∧ (program base).CodeLoaded mem := by
  let t := (s.setMem (s.mem.write64 (s.readReg64 .x17+24) (s.readReg64 .x14))).advancePC
  have site : imageInstruction 0x1d4 = some saveCount := by decide +kernel
  have actual := step_loaded (by decide) site pc mapped live
  have ok : s.mem.canWrite (s.readReg64 .x17 + 24#64) 8 = true := write
  have step : Arm64.Step (program base) s t := by
    simpa [t,saveCount,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized,ok] using actual
  have check := ProtectedRetirement.of_step (s := s) (t := t) (by decide) site pc mapped live live step rfl
    (fetch_protected code (by decide) pc)
    (by simpa [ProtectedAccesses,dataAccesses,saveCount,Arm64.evalAddrMode,Arm64.MemWidth.bytes] using own)
  exact ⟨.next check rfl (.empty _),codeLoaded_writeSized mapped .X64 _ _ write⟩

end Rlp.ARM64
