import RlpProofs.ARM64.DecodeRecordMemory

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

def recordStoresAt : Kind → Nat | .bytes => 0x178 | .list => 0x19c
def recordCountReg : Kind → BitVec 5 | .bytes => 14 | .list => 9

private theorem pair_sites (k : Kind) :
    imageInstruction (recordStoresAt k) = some (.stp .W64 .x12 .x15 (.Offset .x17 0)) ∧
    imageInstruction (recordStoresAt k+4) = some (.stp .W64 .x13 (.gpr (recordCountReg k)) (.Offset .x17 16)) := by
  cases k <;> decide +kernel

/-- Both record paths store kind, payload offset, length, and the live subtree
count or parent backlink with the same two fetched STP instructions. -/
theorem decode_record_stores {P : Addr → Prop} {base ret items : Addr} {s : Arm64.State}
    (off : Nat) (r : Record) (pc : s.pc = base+BitVec.ofNat 64 (recordStoresAt r.kind))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (ptr : s.readReg64 .x17 = items+BitVec.ofNat 64 off)
    (rkind : s.readReg64 .x12 = if r.kind = .bytes then 1 else 2)
    (start : s.readReg64 .x15 = BitVec.ofNat 64 r.offset)
    (length : s.readReg64 .x13 = BitVec.ofNat 64 r.length)
    (count : s.readReg64 (.gpr (recordCountReg r.kind)) = BitVec.ofNat 64 r.items)
    (writable : ∀ i ∈ [0,8,16,24], s.mem.canWrite ((items+BitVec.ofNat 64 off)+i) 8 = true)
    (own : ∀ i ∈ [0,8,16,24], ∀ lane, lane < 8 → P (((items+BitVec.ofNat 64 off)+i)+BitVec.ofNat 64 lane)) :
    let addr := items+BitVec.ofNat 64 off
    let mem := storeRecord s.mem items off r
    ∃ t, ProtectedPrefix P base ret s [pairStoreEvent s.pc s.sp addr,
        pairStoreEvent (s.pc+4) s.sp (addr+16)] t ∧
      t.pc = base+BitVec.ofNat 64 (recordStoresAt r.kind+8) ∧ t.mem = mem ∧
      t.regs = s.regs ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status ∧
      (program base).CodeLoaded t.mem := by
  have inside : recordStoresAt r.kind+8 ≤ imageBytes := by cases r.kind <;> decide
  have ⟨low,high⟩ := pair_sites r.kind
  let addr := items+BitVec.ofNat 64 off
  let m := writePair s.mem addr (s.readReg64 .x12) (s.readReg64 .x15)
  let a := (s.setMem m).advancePC
  have aPC : a.pc = base+BitVec.ofNat 64 (recordStoresAt r.kind+4) := by
    simp [a,Arm64.State.setMem,pc,BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨first,mappedA⟩ := decode_pair_store (s := s) (ret := ret) 12 15 17 0 (by omega)
    low pc mapped live code (by
      intro shift member
      change s.mem.canWrite ((s.readReg64 .x17+0)+shift) 8 = true
      simpa [ptr] using writable shift (by simp at member ⊢; tauto)) (by
      intro shift member lane bound
      change P (((s.readReg64 .x17+0)+shift)+BitVec.ofNat 64 lane)
      simpa [ptr] using own shift (by simp at member ⊢; tauto) lane bound)
  have address : s.readReg64 (.gpr 17) + 0 = addr := by simpa using ptr
  rw [address] at first mappedA
  change ProtectedPrefix P base ret s [pairStoreEvent s.pc s.sp addr] a at first
  have aPtr : a.readReg64 (.gpr 17) = addr := ptr
  have laterWrite (shift : Addr) (member : shift ∈ [0,8]) :
      a.mem.canWrite (a.readReg64 (.gpr 17)+16+shift) 8 = true := by
    rw [aPtr]
    change (writePair _ _ _ _).canWrite _ _ = true
    simp only [writePair,canWrite_write64,BitVec.add_assoc]
    apply writable
    rcases List.mem_cons.mp member with rfl | next
    · decide
    · have h : shift = 8 := List.mem_singleton.mp next
      subst shift; decide
  have laterOwn (shift : Addr) (member : shift ∈ [0,8]) (lane : Nat) (bound : lane < 8) :
      P ((a.readReg64 (.gpr 17)+16+shift)+BitVec.ofNat 64 lane) := by
    rw [aPtr,BitVec.add_assoc addr 16 shift]
    apply own _ _ lane bound
    rcases List.mem_cons.mp member with rfl | next
    · decide
    · have h : shift = 8 := List.mem_singleton.mp next
      subst shift; decide
  obtain ⟨second,mappedT⟩ := decode_pair_store (s := a) (ret := ret) 13 (recordCountReg r.kind) 17 16
    (by omega) high aPC mappedA live code laterWrite laterOwn
  rw [aPtr] at second mappedT
  have path := first.append second
  refine ⟨_,path,?_,?_,rfl,rfl,rfl,rfl,mappedT⟩
  · change (a.pc+4) = _
    rw [aPC]
    cases r.kind <;> simp [recordStoresAt,BitVec.add_assoc]
  · rw [storeRecord_pairs]
    change writePair m (addr+16) (s.readReg64 .x13) (s.readReg64 (.gpr _)) = _
    simp only [m,addr,rkind,start,length,count]

end Rlp.ARM64
