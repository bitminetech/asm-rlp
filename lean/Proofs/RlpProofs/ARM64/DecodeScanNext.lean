import RlpProofs.ARM64.DecodeScanStart

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

def ScanStep (w : DecodeWorld) (s : Arm64.State) (pos stop : Nat) (frames : List (Frame w.input.size))
    (logical physical : Array Record) (effect : DecodeWrite) (events : List Rlp.Baseline.Event) : Prop :=
  ∃ t tr, ProtectedPrefix w.footprint w.base w.ret s tr t ∧ tr.length ≤ 12 ∧ tr = events ∧ t.pc = w.base+0x1b8 ∧ t.mem = effect.apply w.output.base s.mem ∧
    ScanPosition w t pos stop frames logical physical ∧ ScanStart w t pos stop frames physical

/-- The logical recursive arguments of scan are exactly the state after the
native record store and the MOV that clears the root flag. -/
theorem ScanPosition.nextItem {w s pos stop fs logical physical} (h : ScanPosition w s pos stop fs logical physical)
    (head : Head pos stop) (here : pos < stop) (bound : stop ≤ w.input.size)
    (parsed : readHeader w.input pos stop here bound fs.isEmpty = .ok head)
    (fields : DecodedHead w.base s (.item head.kind head.start head.length))
    (available : physical.size < recordsThatFit w.output.bytes) :
    let logical' := logical.push ⟨head.kind,head.start,head.length,1⟩
    let physical' := physical.push (linkedRecord head fs)
    match head.kind with
    | .bytes => ScanStep w s (head.start+head.length) stop fs logical' physical' (.record physical.size (linkedRecord head fs))
        (storeEvents w.addresses head.kind physical.size)
    | .list => ScanStep w s head.start (head.start+head.length) (⟨logical.size,stop,bound⟩::fs) logical' physical' (.record physical.size (linkedRecord head fs))
        (storeEvents w.addresses head.kind physical.size) := by
  obtain ⟨t,trace,path,n,shape,mem,pc,cleared,frame,table,count,cursor,finish,parent⟩ := h.emit head bound fields available
  have publicShape : trace = storeEvents w.addresses head.kind physical.size := by simpa only [storeEvents,DecodeWorld.addresses,h.frame.stack] using shape
  have space : (physical.push (linkedRecord head fs)).size ≤ recordsThatFit w.output.bytes := by simp; omega
  have nonempty : 0 < (physical.push (linkedRecord head fs)).size := by simp
  have total : t.readReg64 .x6 = BitVec.ofNat 64 (physical.push (linkedRecord head fs)).size := by simpa using count
  cases hk : head.kind with
  | bytes =>
    simp only [hk,ite_true] at cursor finish parent
    have typed : linkedRecord head fs = ⟨.bytes,head.start,head.length,1⟩ := by simp [linkedRecord,hk]
    have stack := h.stack.pushBytes head.start head.length
    rw [←typed] at stack
    have nested (later : head.start+head.length < stop) : fs ≠ [] := by
      rintro rfl
      have all := readHeader_root_end parsed
      omega
    refine ⟨t,trace,path,n,by simpa only [hk] using publicShape,pc,mem,⟨frame,?_,h.nested,table,space,total,cursor,finish,parent⟩,
      .check pc cleared nonempty nested⟩
    simpa only [hk,typed] using stack
  | list =>
    simp only [hk,reduceCtorEq,ite_false] at cursor finish parent
    have typed : linkedRecord head fs = ⟨.list,head.start,head.length,parentLink fs⟩ := by simp [linkedRecord,hk]
    have stack := h.stack.pushList head.start head.length bound
    have endReg : t.readReg64 .x9 = BitVec.ofNat 64 (parentLink (⟨logical.size,stop,bound⟩::fs)) := by
      change t.readReg64 .x9 = BitVec.ofNat 64 logical.size
      rw [parent,h.stack.size]
    exact ⟨t,trace,path,n,by simpa only [hk] using publicShape,pc,mem,⟨frame,by simpa only [hk,typed] using stack,h.nested.push parsed,table,space,total,
      cursor,finish,endReg⟩,.check pc cleared nonempty (fun _ => by simp)⟩

end Rlp.ARM64
