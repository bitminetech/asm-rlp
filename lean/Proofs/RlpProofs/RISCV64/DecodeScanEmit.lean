import RlpProofs.RISCV64.DecodeScanState

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Reference Rlp.Layout
open Rlp.ARM64 (linkedRecord)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem ScanPosition.emit {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (head : Head pos stop) (here : pos < stop) (bound : stop ≤ w.input.size)
    (parsed : readHeader w.input pos stop here bound fs.isEmpty = .ok head)
    (fields : DecodeHeadAt w.base s (.item head.kind head.start head.length))
    (fit : b.size < recordsThatFit w.output.bytes) :
    let path := decodeRecordParts head.kind true
    let t := decodeWalk s path
    let row := linkedRecord head fs
    let logical := a.push ⟨head.kind,head.start,head.length,1⟩
    let physical := b.push row
    DecodeWalkReady w.base s path ∧ t.mem = ARM64.storeRecord s.mem w.output.base (slotOffset b.size) row ∧
      match head.kind with
      | .bytes => ScanPosition w t (head.start+head.length) stop fs logical physical ∧
          DecodeScanMode w t (head.start+head.length) stop fs physical false
      | .list => ScanPosition w t head.start (head.start+head.length) (⟨a.size,stop,bound⟩::fs) logical physical ∧
          DecodeScanMode w t head.start (head.start+head.length) (⟨a.size,stop,bound⟩::fs) physical false := by
  let t := decodeWalk s (decodeRecordParts head.kind true)
  obtain ⟨ready,executed⟩ := decode_record_stored head.kind fit h.frame.capacityBound fields.1 h.frame.capacity h.count
    h.frame.tableReg fields.2.1 fields.2.2.1 h.parent h.endReg fields.2.2.2
  suffices step : ∀ (u : CPU), DecodeRecordAfter w.base w.output.base s u head.kind b.size head.start head.length stop (parentLink fs) →
      let row := linkedRecord head fs
      let logical := a.push ⟨head.kind,head.start,head.length,1⟩
      let physical := b.push row
      match head.kind with
      | .bytes => ScanPosition w u (head.start+head.length) stop fs logical physical ∧
          DecodeScanMode w u (head.start+head.length) stop fs physical false
      | .list => ScanPosition w u head.start (head.start+head.length) (⟨a.size,stop,bound⟩::fs) logical physical ∧
          DecodeScanMode w u head.start (head.start+head.length) (⟨a.size,stop,bound⟩::fs) physical false from
    ⟨ready,executed.memory,step t executed⟩
  intro t after
  let row := linkedRecord head fs
  have memory : t.mem = ARM64.storeRecord s.mem w.output.base (slotOffset b.size) row := after.memory
  have room : slotOffset (b.size+1) ≤ w.output.bytes := positive_slots_fit (by omega) (by omega)
  have word : w.output.bytes < 2^64 := h.frame.arena.size.2.2.2.1
  have contents : row.items < 2^64 := by
    change (if head.kind = .bytes then 1 else parentLink fs) < 2^64
    split
    · decide
    · exact h.parentBound
  have span := head.inside
  have size := w.wireSize
  have table : ARM64.StoredRecords t.mem w.output.base (b.push row) := memory.symm ▸ h.table.append row (by omega)
    (by change head.start < 2^64; omega) (by change head.length < 2^64; omega) contents
  have frame : ScanFrame w t := ⟨memory.symm ▸ h.frame.arena.store row room,
    (after.saved 12 (by decide)).trans h.frame.wireReg,(after.saved 14 (by decide)).trans h.frame.tableReg,
    (after.saved 15 (by decide)).trans h.frame.capacity⟩
  have space : (b.push row).size ≤ recordsThatFit w.output.bytes := by simp; omega
  have count : t.reg 16#5 = BitVec.ofNat 64 (b.push row).size := by simpa using after.count
  have positive : 0 < (b.push row).size := by simp
  have cur := after.cursor
  have lim := after.limit
  have parent := after.link
  dsimp only
  cases k : head.kind with
  | bytes =>
    simp only [k,ite_true] at cur lim parent
    have rowEq : row = ⟨.bytes,head.start,head.length,1⟩ := by simp [row,linkedRecord,k]
    have nested (more : head.start+head.length < stop) : fs ≠ [] := by
      rintro rfl
      have := readHeader_root_end parsed
      omega
    change ScanPosition w t _ _ fs _ (b.push row) ∧ DecodeScanMode w t _ _ fs (b.push row) false
    exact ⟨⟨frame,by rw [rowEq]; exact h.stack.pushBytes head.start head.length,
      h.nested,table,space,count,cur,lim,parent⟩,after.pc,after.root,positive,nested⟩
  | list =>
    simp only [k,reduceCtorEq,ite_false] at cur lim parent
    have rowEq : row = ⟨.list,head.start,head.length,parentLink fs⟩ := by simp [row,linkedRecord,k]
    have up : t.reg 6#5 = BitVec.ofNat 64 (parentLink (⟨a.size,stop,bound⟩::fs)) := by
      change t.reg 6#5 = BitVec.ofNat 64 a.size
      rw [←h.stack.size]; exact parent
    change ScanPosition w t _ _ _ _ (b.push row) ∧ DecodeScanMode w t _ _ _ (b.push row) false
    exact ⟨⟨frame,by rw [rowEq]; exact h.stack.pushList head.start head.length bound,
      h.nested.push parsed,table,space,count,cur,lim,up⟩,after.pc,after.root,positive,fun _ => by simp⟩

end Rlp.RISCV64
