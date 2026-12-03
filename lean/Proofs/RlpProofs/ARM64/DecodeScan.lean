import RlpProofs.ARM64.DecodeScanNext

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Well-founded simulation of the whole cursor/parent loop. Each parse
advances the cursor, or the closing path removes one open frame. -/
theorem decode_scan (w : DecodeWorld) (s : Arm64.State) (pos stop : Nat) (span : stop ≤ w.input.size)
    (within : pos ≤ stop) (fs : List (Frame w.input.size)) (logical physical : Array Record)
    (h : ScanPosition w s pos stop fs logical physical) (mode : ScanStart w s pos stop fs physical) :
    ScanExecution w s (scan w.input (recordsThatFit w.output.bytes) pos stop span fs logical)
      (scanBudget w pos fs.length) (scanWrites w.input (recordsThatFit w.output.bytes) pos stop span fs logical.size)
      (scanApproach w.addresses s.pc ++ scanEvents w.addresses w.input (recordsThatFit w.output.bytes) pos stop span fs logical.size) := by
  rw [scan.eq_def,scanWrites.eq_def,scanEvents.eq_def]
  split
  next here =>
    simp only [dif_pos here]
    obtain ⟨a,tr1,p1,n1,q1,m1,pc1,A,root⟩ := h.prepare mode here span
    obtain ⟨b,tr2,p2,n2,q2,result,saved⟩ := decode_header (ret := w.ret) here span w.wireSize fs.isEmpty
      A.frame.arena pc1 A.frame.mapped A.frame.live w.code A.frame.wireReg A.cursor A.endReg root
    rw [A.frame.stack] at q2
    have B := A.header saved
    have headPath := p1.append p2
    have m2 := saved.memory.trans m1
    have headLen : (tr1++tr2).length ≤ 78 := by simp; omega
    cases parsed : readHeader w.input pos stop here span fs.isEmpty with
    | error err =>
      have bad : DecodedHead w.base b (.error err) := by simpa only [parsed,headerResult] using result
      exact ⟨b,_,headPath,by unfold scanBudget; omega,by simp only [q1,q2,DecodeWorld.addresses,List.append_nil],m2,B.frame.headerError err bad⟩
    | ok head =>
      have fields : DecodedHead w.base b (.item head.kind head.start head.length) := by
        simpa only [parsed,headerResult] using result
      by_cases full : logical.size ≥ recordsThatFit w.output.bytes
      · simp only [if_pos full]
        obtain ⟨t,tr3,p3,n3,q3,m3,exit,T⟩ := B.noSlot head.kind fields.1 (by rw [h.stack.size]; exact full)
        exact ⟨t,_,headPath.append p3,by unfold scanBudget; simp; omega,by simp only [q1,q2,q3,fields.1,B.frame.stack,DecodeWorld.addresses,List.append_assoc],m3.trans m2,T.rejected .short exit⟩
      simp only [if_neg full]
      have space : physical.size < recordsThatFit w.output.bytes := by rw [h.stack.size]; omega
      have step := B.nextItem head here span parsed fields space
      cases hk : head.kind with
      | bytes =>
        simp only [hk] at step
        obtain ⟨t,tr3,p3,n3,q3,nextPC,m3,H,beginAt⟩ := step
        have fit := head.inside
        have progress := head.progress
        have recur := decode_scan w t (head.start+head.length) stop span fit fs
          (logical.push ⟨.bytes,head.start,head.length,1⟩) (physical.push (linkedRecord head fs)) H beginAt
        rw [m2,h.stack.size] at m3
        have approach : scanApproach w.addresses t.pc = checkEvents w.addresses := by
          rw [nextPC]; exact scanApproach_check _
        simp only [Array.size_push,approach] at recur
        apply ScanExecution.prepend (first := [.record logical.size (linkedRecord head fs)]) (headPath.append p3) m3 recur
          (by simp only [q1,q2,q3,h.stack.size,hk,DecodeWorld.addresses,List.append_assoc])
        unfold scanBudget
        simp
        omega
      | list =>
        simp only [hk] at step
        obtain ⟨t,tr3,p3,n3,q3,nextPC,m3,H,beginAt⟩ := step
        have fit := head.inside
        have progress := head.listProgress hk
        have recur := decode_scan w t head.start (head.start+head.length) (by omega) (by omega)
          (⟨logical.size,stop,span⟩::fs) (logical.push ⟨.list,head.start,head.length,1⟩)
          (physical.push (linkedRecord head fs)) H beginAt
        rw [m2,h.stack.size] at m3
        have approach : scanApproach w.addresses t.pc = checkEvents w.addresses := by
          rw [nextPC]; exact scanApproach_check _
        simp only [Array.size_push,approach] at recur
        apply ScanExecution.prepend (first := [.record logical.size (linkedRecord head fs)]) (headPath.append p3) m3 recur
          (by simp only [q1,q2,q3,h.stack.size,hk,DecodeWorld.addresses,List.append_assoc])
        unfold scanBudget
        simp
        omega
  next ended =>
    simp only [dif_neg ended]
    have equal : pos = stop := by omega
    obtain ⟨a,tr1,p1,n1,q1,m1,pc1,A,count,zero⟩ := h.atEnd mode equal
    obtain ⟨b,tr2,p2,n2,q2,m2,pc2,B,root⟩ := A.parentTest pc1
    have headPath := p1.append p2
    have n : (tr1++tr2).length = 4 := by simp [n1,n2]
    cases fs with
    | nil =>
      have close := B.frame.publish physical (by simpa using pc2) B.count B.table (B.room count)
      have done : physical = logical := B.stack.complete
      rw [done] at close
      exact close.prepend_readonly headPath (m2.trans m1) (by simp only [q1,q2,DecodeWorld.addresses,List.append_assoc]) (by unfold scanBudget; simp; omega)
    | cons f rest =>
      have step := B.closeList (by simpa using pc2)
      have room := h.nested.pop
      by_cases outer : rest = []
      · subst rest
        dsimp only at step
        have last : pos = f.stop := equal.trans (room.2.1 rfl)
        have result : scan w.input (recordsThatFit w.output.bytes) pos f.stop f.bound []
            (closeRow logical f.index) = .ok (closeRow logical f.index) := by
          rw [scan.eq_def,dif_neg (by omega : ¬pos < f.stop)]
        have effects : scanWrites w.input (recordsThatFit w.output.bytes) pos f.stop f.bound [] logical.size =
            [.publish logical.size] := by rw [scanWrites.eq_def,dif_neg (by omega : ¬pos < f.stop)]
        change ScanExecution w s (scan w.input _ pos f.stop f.bound [] (closeRow logical f.index)) _
          (.close f.index logical.size :: scanWrites w.input _ pos f.stop f.bound [] logical.size) _
        rw [result,effects]
        rw [h.stack.size] at step
        exact step.prepend_readonly headPath (m2.trans m1) (by simp only [q1,q2,DecodeWorld.addresses,List.append_assoc]) (by unfold scanBudget; simp; omega)
      · simp only [if_neg outer] at step
        obtain ⟨t,tr3,p3,n3,q3,m3,pc3,z,H⟩ := step
        have posWithin : pos ≤ f.stop := by omega
        have floor : 0 < (closeRow physical f.index).size := by simpa [closeRow] using count
        have recur := decode_scan w t pos f.stop f.bound posWithin rest (closeRow logical f.index)
          (closeRow physical f.index) H (.check pc3 (z.trans (root.trans zero)) floor (fun _ => outer))
        rw [m2,m1,h.stack.size] at m3
        simp only [closeRow,Array.size_modify] at recur
        have approach : scanApproach w.addresses t.pc = checkEvents w.addresses := by rw [pc3]; exact scanApproach_check _
        rw [approach] at recur
        cases rest with
        | nil => contradiction
        | cons g gs =>
          apply ScanExecution.prepend (first := [.close f.index logical.size]) (headPath.append p3) m3 recur
            (by simp only [q1,q2,q3,approach,parentLink,DecodeWorld.addresses,List.append_assoc])
          unfold scanBudget
          simp [n1,n2,n3]
          omega
termination_by (w.input.size-pos, fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp_all
    | apply Prod.Lex.left; omega

end Rlp.ARM64
