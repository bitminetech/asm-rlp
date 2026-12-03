import RlpProofs.RISCV64.DecodeScanOutcome
import RlpProofs.RISCV64.DecodeParentGuard

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Reference Rlp.Layout
open Rlp.ARM64 (DecodeWrite)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def closedRecords (rows : Array Record) (i : Nat) :=
  rows.modify i fun r => {r with items := rows.size - i}

theorem ScanPosition.close {w s pos stop f fs logical physical} (h : ScanPosition w s pos stop (f::fs) logical physical)
    (pc : s.pc = decodeAt w.base 0x17c) (zero : s.reg 7#5 = 0#64) :
    let path := [DecodePart.loadParent,.closeParent,.outerCheck]
    let a := closedRecords logical f.index
    let b := closedRecords physical f.index
    let edit := DecodeWrite.close f.index physical.size
    if fs = [] then DecodeScanResult w s (path++[.publish]) (.ok a) [edit,.publish physical.size]
    else
      let p := path++[.restoreParent]
      let t := decodeWalk s p
      DecodeWalkReady w.base s p ∧ t.mem = edit.apply w.output.base s.mem ∧
        ScanPosition w t pos f.stop fs a b ∧ DecodeScanMode w t pos f.stop fs b false := by
  let rows := closedRecords physical f.index
  let refs := closedRecords logical f.index
  have size : rows.size = physical.size := by simp [rows,closedRecords]
  have index : f.index < physical.size := by rw [h.stack.size]; exact h.stack.ordered.1
  have room := h.room (by omega)
  have cell : slotOffset f.index+24+8 ≤ w.output.bytes := by unfold slotOffset at *; omega
  have word : w.output.bytes < 2^64 := h.frame.arena.size.2.2.2.1
  obtain ⟨⟨record,found,_,back,_⟩,stack⟩ := h.stack.pop
  have stored : physical[f.index] = record := by simpa [Array.getElem?_eq_getElem index] using found
  have prev := (h.table f.index index).2.2.2
  rw [stored,back] at prev
  let first := [DecodePart.loadParent,.closeParent]
  let u := decodeWalk s first
  obtain ⟨ready,upc,um,ul,uk⟩ := decode_close_row index pc h.frame.tableReg h.parent h.count prev
  have U : ScanFrame w u := ⟨um.symm ▸ h.frame.arena.put _ (by unfold slotOffset; omega) cell,
    (uk 12 (by decide)).trans h.frame.wireReg,(uk 14 (by decide)).trans h.frame.tableReg,
    (uk 15 (by decide)).trans h.frame.capacity⟩
  have ucount : u.reg 16#5 = BitVec.ofNat 64 rows.size := by rw [size]; exact (uk 16 (by decide)).trans h.count
  have table : ARM64.StoredRecords u.mem w.output.base rows := um.symm ▸ h.table.close _ index (by omega)
  have space : rows.size ≤ recordsThatFit w.output.bytes := by rw [size]; exact h.space
  have fits : slotOffset rows.size ≤ w.output.bytes := by rwa [size]
  have good : DecoderStack refs rows f.stop fs := stack
  let v := DecodePart.outerCheck.after u
  have finish (flag : Bool) (sentinel : u.reg 6#5 = -1#64 ↔ flag = true) :=
    decode_parent_guard true flag upc sentinel
  cases fs with
  | nil =>
    dsimp only [if_pos rfl]
    have flag : u.reg 6#5 = -1#64 := ul
    obtain ⟨vpc,saved⟩ := finish true (iff_of_true flag rfl)
    have V : ScanFrame w v := U.header saved
    have count : v.reg 16#5 = BitVec.ofNat 64 rows.size := (saved.registers 16 (by unfold DecodeHeaderSaved; decide)).trans ucount
    have publicRows := V.publish rows vpc count (saved.memory.symm ▸ table) fits
    have same : rows = refs := good.complete
    have head : DecodeWalkReady w.base s (first++[.outerCheck]) := ready.append ⟨upc,trivial⟩
    have memory : (decodeWalk s (first++[.outerCheck])).mem =
        ARM64.applyDecodeWrites w.output.base s.mem [.close f.index physical.size] := saved.memory.trans um
    rw [same] at publicRows
    have n : refs.size = physical.size := same ▸ size
    rw [n] at publicRows
    exact DecodeScanResult.prepend head memory publicRows
  | cons g rest =>
    dsimp only [List.cons_ne_nil,if_false]
    have gi : g.index < rows.size := by rw [good.size]; exact good.ordered.1
    have small := Nat.lt_trans gi (stored_index_bound space word)
    have nflag : u.reg 6#5 ≠ -1#64 := by
      intro hit
      have eq := congrArg BitVec.toNat (ul.symm.trans hit)
      change g.index % 2^64 = 18446744073709551615 at eq
      unfold wordLimit at small
      rw [Nat.mod_eq_of_lt (by omega)] at eq
      omega
    obtain ⟨vpc,saved⟩ := finish false (by simpa using nflag)
    have V : ScanFrame w v := U.header saved
    have link : v.reg 6#5 = BitVec.ofNat 64 g.index := (saved.registers 6 (by unfold DecodeHeaderSaved; decide)).trans ul
    have vt : ARM64.StoredRecords v.mem w.output.base rows := saved.memory.symm ▸ table
    obtain ⟨r,atParent,span⟩ := good.parentEnd
    have actual : rows[g.index] = r := by simpa [Array.getElem?_eq_getElem gi] using atParent
    have layout := vt g.index gi
    rw [actual] at layout
    obtain ⟨tpc,tm,limit,keep⟩ := decode_restore_end vpc V.tableReg link layout.2.1 layout.2.2.1
    let t := DecodePart.restoreParent.after v
    have frame : ScanFrame w t := ⟨tm.symm ▸ V.arena,(keep 12 (by decide)).trans V.wireReg,
      (keep 14 (by decide)).trans V.tableReg,(keep 15 (by decide)).trans V.capacity⟩
    have preserve (r : Reg) (kt : r ∉ [5,29,30]) (kv : DecodeHeaderSaved r) (ku : r ∉ [6,29,30,31]) :
        t.reg r = s.reg r := (keep r kt).trans ((saved.registers r kv).trans (uk r ku))
    have count := (keep 16 (by decide)).trans ((saved.registers 16 (by unfold DecodeHeaderSaved; decide)).trans ucount)
    have cursor := (preserve 17 (by decide) (by unfold DecodeHeaderSaved; decide) (by decide)).trans h.cursor
    have tflag := (preserve 7 (by decide) (by unfold DecodeHeaderSaved; decide) (by decide)).trans zero
    obtain ⟨_,_,nested⟩ := h.nested.pop
    exact ⟨ready.append ⟨upc,vpc,trivial⟩,tm.trans (saved.memory.trans um),
      ⟨frame,good,nested,tm.symm ▸ vt,space,count,cursor,span ▸ limit,(keep 6 (by decide)).trans link⟩,
      tpc,tflag,by rw [size]; omega,fun _ => List.cons_ne_nil _ _⟩

end Rlp.RISCV64
