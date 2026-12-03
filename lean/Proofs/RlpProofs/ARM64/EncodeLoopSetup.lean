import RlpProofs.Region
import RlpProofs.ARM64.EncodeTraversal
import RlpProofs.ARM64.EncodeWordLoad
import RlpProofs.ARM64.EncodeMove

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

private def writeNext (s : Arm64.State) (r : BitVec 5) (value : Addr) : Arm64.State :=
  (s.writeReg64 (.gpr r) value).advancePC

private theorem writeNext_facts (s : Arm64.State) (r : BitVec 5) (value : Addr) :
    (writeNext s r value).mem = s.mem ∧ (writeNext s r value).status = s.status ∧
      (writeNext s r value).pc = s.pc + 4#64 := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem writeNext_frame (s : Arm64.State) (r : BitVec 5) (value : Addr) (low : r.toNat < 18) :
    (writeNext s r value).sp = s.sp ∧ (writeNext s r value).vregs = s.vregs ∧
      nonvolatile (writeNext s r value) = nonvolatile s :=
  ⟨rfl, rfl, (nv_advance _).trans (nv_write_gpr _ r _ low)⟩

private theorem writeNext_reg (s : Arm64.State) (r : BitVec 5) (bits : Addr) (real : r ≠ 31#5) :
    (writeNext s r bits).readReg64 (.gpr r) = bits := by
  simp [writeNext, real]

private theorem writeNext_other (s : Arm64.State) (r i : BitVec 5) (bits : Addr) (distinct : i ≠ r) :
    (writeNext s r bits).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases z : i = 31#5
  · subst i
    rfl
  · simp [writeNext, z, distinct]

private theorem load_known {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (r src : BitVec 5) (offset : Addr) (val : Addr)
    (within : off+4 ≤ imageBytes)
    (decoded : imageInstruction off = some (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr src) offset)))
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (data : s.mem.read64 (s.readReg64 (.gpr src) + offset) = val)
    (read : s.mem.canRead (s.readReg64 (.gpr src) + offset) 8 = true)
    (owns : ∀ i, i < 8 → P (s.readReg64 (.gpr src) + offset + BitVec.ofNat 64 i)) :
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp (measureByteRange (s.readReg64 (.gpr src) + offset) 8)]
      (writeNext s r val) := by
  have actual := encode_offset_word (ret := ret) r src offset mapped live code within decoded pc read owns
  change ProtectedPrefix _ _ _ _ _ (writeNext s r (s.mem.read64 (s.readReg64 (.gpr src)+offset))) at actual
  rw [data] at actual
  exact actual

def encodeSetupEvents (base sp items data : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3d8#64) sp,
    measureEvent (base+0x3dc#64) sp (measureByteRange (items+8#64) 8),
    measureEvent (base+0x3e0#64) sp,
    measureEvent (base+0x3e4#64) sp (measureByteRange (items+16#64) 8),
    measureEvent (base+0x3e8#64) sp (measureByteRange (data+8#64) 8),
    measureEvent (base+0x3ec#64) sp, measureEvent (base+0x3f0#64) sp,
    measureEvent (base+0x3f4#64) sp]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
/-- The eight actual loop setup instructions read only the ABI's offset and
count fields, then establish the initial preorder record cursor. -/
theorem encode_loop_setup {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {items data scratch out : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    (itemPtr : s.readReg64 .x19 = items.base) (dataPtr : s.readReg64 .x20 = data.base)
    (scratchPtr : s.readReg64 .x21 = scratch.base) (outPtr : s.readReg64 .x22 = out.base)
    (table : ItemsAt (machineMemory s) items itemsOffset records)
    (payload : ByteListAt (machineMemory s) data dataOffset bytes)
    (measured : ScratchSuffix s.mem scratch records bytes 0)
    (pc : s.pc = base + 0x3d8#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (readItemsHeader : ∀ a, (Region.mk items.base 24).Contains a → s.mem.canRead a 1 = true)
    (readItems : ∀ a, (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Contains a → s.mem.canRead a 1 = true)
    (readDataHeader : ∀ a, (Region.mk data.base 24).Contains a → s.mem.canRead a 1 = true)
    (readData : ∀ a, (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Contains a → s.mem.canRead a 1 = true)
    (readScratch : ∀ a, scratch.Contains a → s.mem.canRead a 1 = true)
    (writeOut : ∀ a, out.Contains a → s.mem.canWrite a 1 = true)
    (ownItems : ∀ a, items.Contains a → P a) (ownData : ∀ a, data.Contains a → P a) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 8 ∧
      after.mem = s.mem ∧ EncodeRecordCursor base items data scratch out itemsOffset dataOffset
        records bytes s after 0 ∧ trace = encodeSetupEvents base s.sp items.base data.base := by
  let s1 := writeNext s 11 (out.base+24#64)
  have p1 : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] s1 := by
    have actual := scalar_imm (ret := ret) false 11 22 24#12
      (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped live code
    have raw : s.readReg64 (.gpr (22#5)) = out.base := outPtr
    change ProtectedPrefix _ _ _ _ _ (writeNext s 11 (s.readReg64 (.gpr (22#5))+24#64)) at actual
    rw [raw] at actual
    exact actual
  obtain ⟨m1, l1, pc1⟩ := writeNext_facts s 11 (out.base+24#64)
  have at1 : s1.pc = base+0x3dc#64 := by rw [show s1.pc = _ from pc1, pc, BitVec.add_assoc]; rfl
  have i1 : s1.readReg64 (.gpr (19#5)) = items.base :=
    (writeNext_other s 11 19 _ (by decide)).trans itemPtr
  have itemWord : s1.mem.read64 (s1.readReg64 (.gpr (19#5)) + 8#64) = BitVec.ofNat 64 itemsOffset := by
    rw [i1, show s1.mem = s.mem from m1]
    exact read_word_at table.1.2.2.2.2.1
  have itemHeader (off : Nat) (fits : off+8 ≤ 24) :
      s.mem.canRead (items.base+BitVec.ofNat 64 off) 8 = true := by
    have valid := (subregion (start := 0) (len := 24) table.1.1.1
      (by have := table.1.2.1; have := table.1.2.2.2.1; omega) (by decide)).1
    have hdr : (Region.mk items.base 24).Valid := by simpa using valid
    exact caller_region_read _ _ hdr readItemsHeader off 8 fits
  have itemGrant (off k : Nat) (fits : off+8 ≤ 24) (small : k < 8) :
      P (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ownItems _ (caller_region_contains_offset items table.1.1.1 _ (by have := table.1.2.1; have := table.1.2.2.2.1; omega))
  let s2 := writeNext s1 12 (BitVec.ofNat 64 itemsOffset)
  have p2 := load_known (s := s1) (ret := ret) 12#5 19#5 8#64 (BitVec.ofNat 64 itemsOffset)
    (by rw [imageBytes_eq]; decide) (by decide +kernel) at1 (m1.symm ▸ mapped) (l1.trans live)
    code itemWord (by rw [i1,m1]; exact itemHeader 8 (by decide)) (by intro i hi; rw [i1]; exact itemGrant 8 i (by decide) hi)
  obtain ⟨m2', l2', pc2⟩ := writeNext_facts s1 12 (BitVec.ofNat 64 itemsOffset)
  have m2 : s2.mem = s.mem := m2'.trans m1
  have l2 : s2.status = .Running := l2'.trans (l1.trans live)
  have at2 : s2.pc = base+0x3e0#64 := by rw [show s2.pc = _ from pc2, at1, BitVec.add_assoc]; rfl
  have i2 : s2.readReg64 (.gpr (19#5)) = items.base :=
    (writeNext_other s1 12 19 _ (by decide)).trans i1
  have off2 : s2.readReg64 (.gpr (12#5)) = BitVec.ofNat 64 itemsOffset :=
    writeNext_reg s1 12 _ (by decide)
  let s3 := writeNext s2 12 (items.base+BitVec.ofNat 64 itemsOffset)
  have p3 : ProtectedPrefix P base ret s2 [measureEvent s2.pc s2.sp] s3 := by
    have actual := scalar_add (s := s2) (ret := ret) 12 19 12
      (by rw [imageBytes_eq]; decide) (by decide +kernel) at2 (m2.symm ▸ mapped) l2 code
    change ProtectedPrefix _ _ _ _ _ (writeNext s2 12
      (s2.readReg64 (.gpr (19#5)) + s2.readReg64 (.gpr (12#5)))) at actual
    rw [i2,off2] at actual
    exact actual
  obtain ⟨m3', l3', pc3⟩ := writeNext_facts s2 12 (items.base+BitVec.ofNat 64 itemsOffset)
  have m3 : s3.mem = s.mem := m3'.trans m2
  have l3 : s3.status = .Running := l3'.trans l2
  have at3 : s3.pc = base+0x3e4#64 := by rw [show s3.pc = _ from pc3, at2, BitVec.add_assoc]; rfl
  have i3 : s3.readReg64 (.gpr (19#5)) = items.base :=
    (writeNext_other s2 12 19 _ (by decide)).trans i2
  have itemCount : s3.mem.read64 (s3.readReg64 (.gpr (19#5)) + 16#64) = BitVec.ofNat 64 records.size := by
    rw [i3, m3]
    exact read_word_at table.1.2.2.2.2.2
  let s4 := writeNext s3 13 (BitVec.ofNat 64 records.size)
  have p4 := load_known (s := s3) (ret := ret) 13#5 19#5 16#64 (BitVec.ofNat 64 records.size)
    (by rw [imageBytes_eq]; decide) (by decide +kernel) at3 (m3.symm ▸ mapped) l3 code itemCount
    (by rw [i3,m3]; exact itemHeader 16 (by decide)) (by intro i hi; rw [i3]; exact itemGrant 16 i (by decide) hi)
  obtain ⟨m4', l4', pc4⟩ := writeNext_facts s3 13 (BitVec.ofNat 64 records.size)
  have m4 : s4.mem = s.mem := m4'.trans m3
  have l4 : s4.status = .Running := l4'.trans l3
  have at4 : s4.pc = base+0x3e8#64 := by rw [show s4.pc = _ from pc4, at3, BitVec.add_assoc]; rfl
  have d4 : s4.readReg64 (.gpr (20#5)) = data.base :=
    (writeNext_other s3 13 20 _ (by decide)).trans
      ((writeNext_other s2 12 20 _ (by decide)).trans
        ((writeNext_other s1 12 20 _ (by decide)).trans
          ((writeNext_other s 11 20 _ (by decide)).trans dataPtr)))
  have dataWord : s4.mem.read64 (s4.readReg64 (.gpr (20#5))+8#64) = BitVec.ofNat 64 dataOffset := by
    rw [d4,m4]
    exact read_word_at payload.1.2.2.2.2.1
  let s5 := writeNext s4 14 (BitVec.ofNat 64 dataOffset)
  have p5 := load_known (s := s4) (ret := ret) 14#5 20#5 8#64 (BitVec.ofNat 64 dataOffset)
    (by rw [imageBytes_eq]; decide) (by decide +kernel) at4 (m4.symm ▸ mapped) l4 code dataWord
    (by
      rw [d4,m4]
      have valid := (subregion (start := 0) (len := 24) payload.1.1.1
        (by have := payload.1.2.1; have := payload.1.2.2.2.1; omega) (by decide)).1
      have hdr : (Region.mk data.base 24).Valid := by simpa using valid
      exact caller_region_read _ _ hdr readDataHeader 8 8 (by change 8+8 ≤ 24; decide))
    (by
      intro i small
      rw [d4, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ownData _ (caller_region_contains_offset data payload.1.1.1 _ (by have := payload.1.2.1; have := payload.1.2.2.2.1; omega)))
  obtain ⟨m5', l5', pc5⟩ := writeNext_facts s4 14 (BitVec.ofNat 64 dataOffset)
  have m5 : s5.mem = s.mem := m5'.trans m4
  have l5 : s5.status = .Running := l5'.trans l4
  have at5 : s5.pc = base+0x3ec#64 := by rw [show s5.pc = _ from pc5, at4, BitVec.add_assoc]; rfl
  have d5 : s5.readReg64 (.gpr (20#5)) = data.base := (writeNext_other s4 14 20 _ (by decide)).trans d4
  have off5 : s5.readReg64 (.gpr (14#5)) = BitVec.ofNat 64 dataOffset := writeNext_reg s4 14 _ (by decide)
  let s6 := writeNext s5 14 (data.base+BitVec.ofNat 64 dataOffset)
  have p6 : ProtectedPrefix P base ret s5 [measureEvent s5.pc s5.sp] s6 := by
    have actual := scalar_add (s := s5) (ret := ret) 14 20 14
      (by rw [imageBytes_eq]; decide) (by decide +kernel) at5 (m5.symm ▸ mapped) l5 code
    change ProtectedPrefix _ _ _ _ _ (writeNext s5 14
      (s5.readReg64 (.gpr (20#5)) + s5.readReg64 (.gpr (14#5)))) at actual
    rw [d5,off5] at actual
    exact actual
  obtain ⟨m6', l6', pc6⟩ := writeNext_facts s5 14 (data.base+BitVec.ofNat 64 dataOffset)
  have m6 : s6.mem = s.mem := m6'.trans m5
  have l6 : s6.status = .Running := l6'.trans l5
  have at6 : s6.pc = base+0x3f0#64 := by rw [show s6.pc = _ from pc6, at5, BitVec.add_assoc]; rfl
  have scratch6 : s6.readReg64 (.gpr (21#5)) = scratch.base := by
    simp [s6,s5,s4,s3,s2,s1,writeNext,scratchPtr,Arm64.Reg.x21]
  let s7 := writeNext s6 15 (scratch.base+8#64)
  have p7 : ProtectedPrefix P base ret s6 [measureEvent s6.pc s6.sp] s7 := by
    have actual := scalar_imm (s := s6) (ret := ret) false 15 21 8#12
      (by rw [imageBytes_eq]; decide) (by decide +kernel) at6 (m6.symm ▸ mapped) l6 code
    change ProtectedPrefix _ _ _ _ _ (writeNext s6 15 (s6.readReg64 (.gpr (21#5))+8#64)) at actual
    rw [scratch6] at actual
    exact actual
  obtain ⟨m7', l7', pc7⟩ := writeNext_facts s6 15 (scratch.base+8#64)
  have m7 : s7.mem = s.mem := m7'.trans m6
  have l7 : s7.status = .Running := l7'.trans l6
  have at7 : s7.pc = base+0x3f4#64 := by rw [show s7.pc = _ from pc7, at6, BitVec.add_assoc]; rfl
  let after := writeNext s7 16 0#64
  have p8 : ProtectedPrefix P base ret s7 [measureEvent s7.pc s7.sp] after :=
    encode_movz 16 0#16 (by rw [imageBytes_eq]; decide) (by decide +kernel) at7 (m7.symm ▸ mapped) l7 code
  obtain ⟨mf', lf', pcf⟩ := writeNext_facts s7 16 0#64
  have mf : after.mem = s.mem := mf'.trans m7
  have lf : after.status = .Running := lf'.trans l7
  have atEnd : after.pc = base+0x3f8#64 := by rw [show after.pc = _ from pcf, at7, BitVec.add_assoc]; rfl
  have noWrite : machineMemory after = machineMemory s := congrArg Arm64.Memory.read8 mf
  have initial : EncodedPrefix (machineMemory s) (machineMemory after) out records bytes 0 := by
    rw [noWrite]
    exact EncodedPrefix.start _ _ _ _
  have f1 := writeNext_frame s 11 (out.base+24#64) (by decide)
  have f2 := writeNext_frame s1 12 (BitVec.ofNat 64 itemsOffset) (by decide)
  have f3 := writeNext_frame s2 12 (items.base+BitVec.ofNat 64 itemsOffset) (by decide)
  have f4 := writeNext_frame s3 13 (BitVec.ofNat 64 records.size) (by decide)
  have f5 := writeNext_frame s4 14 (BitVec.ofNat 64 dataOffset) (by decide)
  have f6 := writeNext_frame s5 14 (data.base+BitVec.ofNat 64 dataOffset) (by decide)
  have f7 := writeNext_frame s6 15 (scratch.base+8#64) (by decide)
  have f8 := writeNext_frame s7 16 0#64 (by decide)
  refine ⟨after, _, ((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8,
    rfl, mf, ⟨atEnd, writeNext_reg s7 16 _ (by decide), ?_, ?_, ?_, ?_, ?_,
      noWrite.symm ▸ table, noWrite.symm ▸ payload, mf.symm ▸ measured,
      initial, mf.symm ▸ mapped, lf, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [after,s7,s6,s5,s4,writeNext,Arm64.Reg.x13]
  · simp [after,s7,s6,s5,s4,s3,writeNext,Arm64.Reg.x12]
  · simp [after,s7,s6,writeNext,Arm64.Reg.x14]
  · simp [after,s7,writeNext,Arm64.Reg.x15]
  · simp [after,s7,s6,s5,s4,s3,s2,s1,writeNext,Arm64.Reg.x11,wireSpan]
  · intro a inside
    rw [mf]
    exact inside.elim (readItems a) (fun h => h.elim (readData a) (readScratch a))
  · intro a h
    rw [mf]
    exact writeOut a h
  · exact f8.1.trans (f7.1.trans (f6.1.trans (f5.1.trans (f4.1.trans (f3.1.trans (f2.1.trans f1.1))))))
  · exact f8.2.1.trans (f7.2.1.trans (f6.2.1.trans (f5.2.1.trans (f4.2.1.trans (f3.2.1.trans (f2.2.1.trans f1.2.1))))))
  · exact f8.2.2.trans (f7.2.2.trans (f6.2.2.trans (f5.2.2.trans (f4.2.2.trans (f3.2.2.trans (f2.2.2.trans f1.2.2))))))
  · have sp1 : s1.sp = s.sp := rfl
    have sp2 : s2.sp = s.sp := rfl
    have sp3 : s3.sp = s.sp := rfl
    have sp4 : s4.sp = s.sp := rfl
    have sp5 : s5.sp = s.sp := rfl
    have sp6 : s6.sp = s.sp := rfl
    have sp7 : s7.sp = s.sp := rfl
    simp only [encodeSetupEvents, pc, at1, at2, at3, at4, at5, at6, at7, sp1, sp2, sp3, sp4, sp5, sp6, sp7,
      i1, i3, d4, List.cons_append, List.nil_append]

end Rlp.ARM64
