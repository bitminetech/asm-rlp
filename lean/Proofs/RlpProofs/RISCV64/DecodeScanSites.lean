import RlpProofs.RISCV64.DecodeScanTrace
import RlpProofs.RISCV64.DecodeHeaderRanges
import RlpProofs.RISCV64.DecodeScan

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)
open Rlp.ARM64 (linkedRecord)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

theorem ScanPosition.close_sites {w s pos stop f fs logical physical} (h : ScanPosition w s pos stop (f::fs) logical physical)
    (pc : s.pc = decodeAt w.base 0x17c) (zero : s.reg 7#5 = 0#64) :
    let path := [DecodePart.loadParent,.closeParent,.outerCheck]
    let u := decodeWalk s path
    decodeSites s path = tableTrace w.base w.output.base f.index path ∧
      u.reg 6#5 = BitVec.ofNat 64 (parentLink fs) ∧ u.reg 14#5 = w.output.base+24#64 := by
  have index : f.index < physical.size := by rw [h.stack.size]; exact h.stack.ordered.1
  obtain ⟨⟨record,found,_,back,_⟩,_⟩ := h.stack.pop
  have actual : physical[f.index] = record := by simpa [Array.getElem?_eq_getElem index] using found
  have link := (h.table f.index index).2.2.2
  rw [actual,back] at link
  let t := decodeWalk s [.loadParent,.closeParent]
  obtain ⟨pre,tp,_,up,keep⟩ := decode_close_row index pc h.frame.tableReg h.parent h.count link
  have ready : DecodeWalkReady w.base s ([.loadParent,.closeParent]++[.outerCheck]) := pre.append ⟨tp,trivial⟩
  have prev : t.reg 14#5 = w.output.base+24#64 := (keep 14 (by decide)).trans h.frame.tableReg
  let u := DecodePart.outerCheck.after t
  exact ⟨decode_close_trace ready h.frame.tableReg h.parent,
    (show u.reg 6#5 = t.reg 6#5 by simp [u,DecodePart.after_reg,DecodePart.summary,decodeRegister]).trans up,
    (show u.reg 14#5 = t.reg 14#5 by simp [u,DecodePart.after_reg,DecodePart.summary,decodeRegister]).trans prev⟩

/-- Replacing the original registers and uninitialized backing bytes by any
other admitted values with the same public arguments gives the same native
branch and address sequence. -/
theorem decode_scan_sites (w : DecodeWorld) (s : CPU) (pos stop : Nat) (bound : stop ≤ w.input.size)
    (within : pos ≤ stop) (fs : List (Frame w.input.size)) (logical physical : Array Record) (atTag : Bool)
    (h : ScanPosition w s pos stop fs logical physical) (mode : DecodeScanMode w s pos stop fs physical atTag) :
    decodeSites s (decodeScanParts w.input (recordsThatFit w.output.bytes) pos stop bound fs logical.size atTag) =
      scanTrace w.base w.source w.output.base w.input (recordsThatFit w.output.bytes) pos stop bound fs logical.size atTag := by
  let check := if atTag then [] else [DecodePart.nextOrClose]
  let a := decodeWalk s check
  obtain ⟨r1,A,m1,loc⟩ := h.approach mode bound within
  have checkTrace : decodeSites s check = tableTrace w.base w.output.base 0 check :=
    decode_test_trace _ _ _ (by cases atTag <;> simp [check]) r1
  have ready := (decode_scan w s pos stop bound within fs logical physical atTag h mode).ready
  rw [decodeScanParts.eq_def] at ready ⊢
  rw [scanTrace.eq_def]
  dsimp only at ready ⊢
  by_cases here : pos < stop
  · simp only [dif_pos here,if_pos here] at loc ready ⊢
    let hd := decodeHeaderParts w.input pos stop here bound fs.isEmpty
    let b := decodeWalk a hd
    obtain ⟨r2,fields,f⟩ := decode_header here bound w.wireSize fs.isEmpty loc.1 A.frame.wireReg A.cursor A.endReg A.frame.arena.wire loc.2
    have ht := decode_header_trace (decode_header_is_header w.input here bound fs.isEmpty)
      (decode_header_ranges w.input here bound fs.isEmpty) r2 A.frame.wireReg A.cursor (by simp)
    have B : ScanPosition w b pos stop fs logical physical := A.header f
    rw [List.append_assoc,decode_sites_append,checkTrace,decode_sites_append,ht]
    apply congrArg (List.append _)
    apply congrArg (List.append _)
    have rest := ready.split.2
    rw [decode_walk_append] at rest
    cases parsed : readHeader w.input pos stop here bound fs.isEmpty with
    | error e => rfl
    | ok head =>
      have values : DecodeHeadAt w.base b (.item head.kind head.start head.length) := by simpa only [parsed,headerResult] using fields
      simp only [parsed] at rest
      dsimp only
      by_cases enough : logical.size < recordsThatFit w.output.bytes
      · simp only [if_pos enough] at rest ⊢
        have room : physical.size < recordsThatFit w.output.bytes := h.stack.size ▸ enough
        let path := decodeRecordParts head.kind true
        let t := decodeWalk b path
        obtain ⟨r3,m3,step⟩ := B.emit head here bound parsed values room
        have ev := decode_record_trace head.kind true r3 B.frame.tableReg (h.stack.size ▸ B.count)
        rw [decode_sites_append,ev]
        apply congrArg (List.append _)
        change decodeSites t _ = _
        change (match head.kind with
          | .bytes => ScanPosition w t (head.start+head.length) stop fs (logical.push ⟨head.kind,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) ∧
              DecodeScanMode w t (head.start+head.length) stop fs (physical.push (linkedRecord head fs)) false
          | .list => ScanPosition w t head.start (head.start+head.length) (⟨logical.size,stop,bound⟩::fs)
              (logical.push ⟨head.kind,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) ∧
              DecodeScanMode w t head.start (head.start+head.length) (⟨logical.size,stop,bound⟩::fs) (physical.push (linkedRecord head fs)) false) at step
        cases k : head.kind with
        | bytes =>
          simp only [k] at step
          have progress := head.progress
          have extent := head.inside
          simpa only [Array.size_push] using decode_scan_sites w t (head.start+head.length) stop bound head.inside fs
            (logical.push ⟨.bytes,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) false step.1 step.2
        | list =>
          simp only [k] at step
          have progress := head.listProgress k
          have extent := head.inside
          simpa only [Array.size_push] using decode_scan_sites w t head.start (head.start+head.length) (head.inside.trans bound)
            (by omega) (⟨logical.size,stop,bound⟩::fs) (logical.push ⟨.list,head.start,head.length,1⟩)
            (physical.push (linkedRecord head fs)) false step.1 step.2
      · simp only [if_neg enough] at rest ⊢
        exact decode_record_trace head.kind false rest B.frame.tableReg (h.stack.size ▸ B.count)
  · simp only [dif_neg here,if_neg here] at loc ready ⊢
    let b := DecodePart.parentCheck.after a
    obtain ⟨bp,f⟩ := decode_parent_guard false fs.isEmpty loc.1 A.parentSentinel
    have B : ScanPosition w b pos stop fs logical physical := A.header f
    have guard : decodeSites a [.parentCheck] = tableTrace w.base w.output.base 0 [.parentCheck] :=
      decode_test_trace _ _ _ (Or.inr (Or.inr rfl)) ⟨loc.1,trivial⟩
    rw [List.append_assoc,decode_sites_append,checkTrace,decode_sites_append,guard]
    apply congrArg (List.append _)
    apply congrArg (List.append _)
    have rest := ready.split.2
    rw [decode_walk_append] at rest
    cases fs with
    | nil => exact decode_publish_trace rest B.frame.tableReg
    | cons frame parents =>
      have zero := (f.registers 7 (by unfold DecodeHeaderSaved; decide)).trans loc.2.2
      obtain ⟨close,up,table⟩ := B.close_sites bp zero
      change decodeSites b ([.loadParent,.closeParent,.outerCheck] ++ _) = _
      rw [decode_sites_append,close]
      apply congrArg (List.append _)
      have tail := rest.split.2
      cases parents with
      | nil => exact decode_publish_trace tail table
      | cons g gs =>
        have run := B.close bp zero
        simp only [List.cons_ne_nil,if_false] at run
        obtain ⟨r3,_,T,entry⟩ := run
        have restore := decode_restore_trace tail.split.1 table up
        simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
        rw [decode_sites_append]
        apply congrArg₂ List.append restore
        have le := B.nested.pop.1
        have go := decode_scan_sites w _ pos frame.stop frame.bound (by omega) (g::gs)
          (closedRecords logical frame.index) (closedRecords physical frame.index) false T entry
        simpa only [decode_walk_append,closedRecords,Array.size_modify] using go
termination_by (w.input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; subst_vars; simp
    | apply Prod.Lex.left; omega

end Rlp.RISCV64
