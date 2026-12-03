import RlpProofs.RISCV64.DecodeHeader
import RlpProofs.RISCV64.DecodeScanStart
import RlpProofs.RISCV64.DecodeScanEmit
import RlpProofs.RISCV64.DecodeScanPop
import RlpProofs.RISCV64.DecodeScanPlan

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Rlp.Reference Rlp.Layout
open Rlp.ARM64 (scanWrites linkedRecord)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Simulation of the recursive RLP parser by the linked RISC-V loop.
The physical output table holds the pending parent links. Every memory
update, including on a refusal, agrees with the reference write sequence. -/
theorem decode_scan (w : DecodeWorld) (s : CPU) (pos stop : Nat) (bound : stop ≤ w.input.size)
    (within : pos ≤ stop) (fs : List (Frame w.input.size)) (logical physical : Array Record) (atTag : Bool)
    (h : ScanPosition w s pos stop fs logical physical) (mode : DecodeScanMode w s pos stop fs physical atTag) :
    DecodeScanResult w s (decodeScanParts w.input (recordsThatFit w.output.bytes) pos stop bound fs logical.size atTag)
      (scan w.input (recordsThatFit w.output.bytes) pos stop bound fs logical)
      (scanWrites w.input (recordsThatFit w.output.bytes) pos stop bound fs logical.size) := by
  let check := if atTag then [] else [DecodePart.nextOrClose]
  let a := decodeWalk s check
  obtain ⟨r1,A,m1,loc⟩ := h.approach mode bound within
  rw [decodeScanParts.eq_def,scan.eq_def,scanWrites.eq_def]
  dsimp only
  by_cases here : pos < stop
  · simp only [dif_pos here,if_pos here] at loc ⊢
    let hd := decodeHeaderParts w.input pos stop here bound fs.isEmpty
    let b := decodeWalk a hd
    obtain ⟨r2,fields,f⟩ := decode_header here bound w.wireSize fs.isEmpty loc.1 A.frame.wireReg A.cursor A.endReg A.frame.arena.wire loc.2
    have B : ScanPosition w b pos stop fs logical physical := A.header f
    have headReady : DecodeWalkReady w.base s (check++hd) := r1.append r2
    have mem : (decodeWalk s (check++hd)).mem = s.mem := by rw [decode_walk_append]; exact f.memory.trans m1
    have walk : decodeWalk s (check++hd) = b := decode_walk_append _ _ _
    cases parsed : readHeader w.input pos stop here bound fs.isEmpty with
    | error err =>
      have e : b.pc = decodeAt w.base (DecodeHeaderExit err).offset := by simpa only [parsed,headerResult] using fields
      simp only [List.append_nil]
      exact ⟨headReady,mem,DecodeHeaderExit err,walk ▸ e,decode_error_exit err⟩
    | ok head =>
      have values : DecodeHeadAt w.base b (.item head.kind head.start head.length) := by simpa only [parsed,headerResult] using fields
      dsimp only
      apply DecodeScanResult.readonly headReady mem
      rw [walk]
      by_cases enough : logical.size < recordsThatFit w.output.bytes
      · have nf : ¬logical.size ≥ recordsThatFit w.output.bytes := by omega
        simp only [if_pos enough,if_neg nf]
        have room : physical.size < recordsThatFit w.output.bytes := h.stack.size ▸ enough
        let recPath := decodeRecordParts head.kind true
        let t := decodeWalk b recPath
        obtain ⟨r3,m3,step⟩ := B.emit head here bound parsed values room
        have memory : t.mem = ARM64.applyDecodeWrites w.output.base b.mem [.record logical.size (linkedRecord head fs)] := by
          rw [←h.stack.size]; exact m3
        change (match head.kind with
          | .bytes => ScanPosition w t (head.start+head.length) stop fs (logical.push ⟨head.kind,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) ∧
              DecodeScanMode w t (head.start+head.length) stop fs (physical.push (linkedRecord head fs)) false
          | .list => ScanPosition w t head.start (head.start+head.length) (⟨logical.size,stop,bound⟩::fs)
              (logical.push ⟨head.kind,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) ∧
              DecodeScanMode w t head.start (head.start+head.length) (⟨logical.size,stop,bound⟩::fs) (physical.push (linkedRecord head fs)) false) at step
        cases k : head.kind with
        | bytes =>
          simp only [k] at step
          have advances := head.progress
          have inRange := head.inside
          have go := decode_scan w t (head.start+head.length) stop bound head.inside fs
            (logical.push ⟨.bytes,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) false step.1 step.2
          simpa only [k,Array.size_push,List.singleton_append] using (DecodeScanResult.prepend (left:=[.record logical.size (linkedRecord head fs)]) r3 memory go)
        | list =>
          simp only [k] at step
          have advances := head.listProgress k
          have inRange := head.inside
          have go := decode_scan w t head.start (head.start+head.length) (head.inside.trans bound) (by omega)
            (⟨logical.size,stop,bound⟩::fs) (logical.push ⟨.list,head.start,head.length,1⟩)
            (physical.push (linkedRecord head fs)) false step.1 step.2
          simpa only [k,Array.size_push,List.singleton_append] using (DecodeScanResult.prepend (left:=[.record logical.size (linkedRecord head fs)]) r3 memory go)
      · have full : logical.size ≥ recordsThatFit w.output.bytes := by omega
        simp only [if_neg enough,if_pos full]
        have word := h.indexBound
        obtain ⟨ready,pc,m,_⟩ := decode_record_refused head.kind (h.stack.size ▸ full) (by unfold wordLimit at word; omega)
          B.frame.capacityBound values.1 B.count B.frame.capacity
        exact ⟨ready,m,.short,pc,rfl⟩
  · simp only [dif_neg here,if_neg here] at loc ⊢
    have atStop : pos = stop := by omega
    let b := DecodePart.parentCheck.after a
    obtain ⟨bp,f⟩ := decode_parent_guard false fs.isEmpty loc.1 A.parentSentinel
    have B : ScanPosition w b pos stop fs logical physical := A.header f
    have headReady : DecodeWalkReady w.base s (check++[.parentCheck]) := r1.append ⟨loc.1,trivial⟩
    have mem : (decodeWalk s (check++[.parentCheck])).mem = s.mem := by rw [decode_walk_append]; exact f.memory.trans m1
    have walk : decodeWalk s (check++[.parentCheck]) = b := decode_walk_append _ _ _
    apply DecodeScanResult.readonly headReady mem
    rw [walk]
    cases fs with
    | nil =>
      have go := B.frame.publish physical bp B.count B.table (B.room loc.2.1)
      have same := h.stack.complete
      simpa only [same] using go
    | cons frame rest =>
      have zero : b.reg 7#5 = 0#64 := (f.registers 7 (by unfold DecodeHeaderSaved; decide)).trans loc.2.2
      have step := B.close bp zero
      have outer := B.nested.pop
      cases rest with
      | nil =>
        simp only [if_pos rfl] at step
        have same : pos = frame.stop := atStop.trans (outer.2.1 rfl)
        have stopScan (rs : Array Record) : scan w.input (recordsThatFit w.output.bytes) pos frame.stop frame.bound [] rs = .ok rs := by
          rw [scan.eq_def,dif_neg (by omega : ¬pos < frame.stop)]
        have stopWrites : scanWrites w.input (recordsThatFit w.output.bytes) pos frame.stop frame.bound [] logical.size = [.publish logical.size] := by
          rw [scanWrites.eq_def,dif_neg (by omega : ¬pos < frame.stop)]
        simp only [List.isEmpty_nil,if_true,stopScan,stopWrites]
        rw [h.stack.size] at step
        exact step
      | cons g gs =>
        simp only [List.cons_ne_nil,if_false] at step
        obtain ⟨r3,m3,T,entry⟩ := step
        let t := decodeWalk b ([.loadParent,.closeParent,.outerCheck]++[.restoreParent])
        have go := decode_scan w t pos frame.stop frame.bound (by omega) (g::gs)
          (closedRecords logical frame.index) (closedRecords physical frame.index) false T entry
        have memory : t.mem = ARM64.applyDecodeWrites w.output.base b.mem [.close frame.index logical.size] := by
          rw [←h.stack.size]; exact m3
        have joined := DecodeScanResult.prepend (left:=[.close frame.index logical.size]) r3 memory go
        simpa only [closedRecords,Array.size_modify,List.isEmpty_cons,Bool.false_eq_true,if_false,List.append_assoc,List.singleton_append] using joined
termination_by (w.input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; subst_vars; simp
    | apply Prod.Lex.left; omega

end Rlp.RISCV64
