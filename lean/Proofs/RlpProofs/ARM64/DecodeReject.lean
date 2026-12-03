import RlpProofs.ARM64.DecodeWire
import RlpProofs.ARM64.DecodeDispatch
import RlpProofs.ARM64.DecodeLiteral

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement Event)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported

/-- Lifts a read-only refusal through its linked status/return instructions and
arbitrary concurrent changes outside the call's protected footprint. -/
theorem decode_reject_scheduled {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s u : Arm64.State} {events : List Event} (exit : DecodeExit)
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s)
    (answer : rlp_decode bytes items.bytes = .error exit.status)
    (head : ProtectedPrefix (p.footprint (.decode encoded items off bytes)) p.code.base p.returnAddress s events u)
    (fuel : events.length+2 ≤ (Call.decode encoded items off bytes).instructionBound)
    (atExit : u.pc = p.code.base + BitVec.ofNat 64 exit.offset) (live : u.status = .Running)
    (mem : u.mem = s.mem) (stack : u.sp = s.sp) (saved : nonvolatile u = nonvolatile s)
    (vec : u.vregs = s.vregs) {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves (p.footprint (.decode encoded items off bytes)) external) :
    ∃ out trace, target.run p auth external (Call.decode encoded items off bytes).instructionBound s =
      some (out,trace) ∧ trace.length = events.length+2 ∧ target.returned p s out ∧
      (Call.decode encoded items off bytes).resultAt (machineMemory out) (target.status out) ∧
      ∀ a, p.footprint (.decode encoded items off bytes) a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨_,_,place,_,native⟩ := entry
  have code : CodeProtected (p.footprint (.decode encoded items off bytes)) p.code.base := fun i hi =>
    ⟨p.code,by simp,caller_region_contains_offset p.code place.1 i (by rw [native.codeSize]; exact hi)⟩
  obtain ⟨serial,tail,ends⟩ := exit.returns atExit (mem.symm ▸ native.loaded) live code
  have link : u.readReg64 .x30 = p.returnAddress :=
    (show u.readReg64 .x30 = s.readReg64 .x30 from congrFun saved ⟨12,by decide⟩).trans native.savedLink
  have tailPath := ends.path
  rw [link] at tailPath
  have len : (events++tail).length = events.length+2 := by simp [ends.steps]
  obtain ⟨out,run,cpu,cells⟩ := (head.close tailPath).scheduled preserves 0 _ (len ▸ fuel) s rfl (fun _ _ => rfl)
  have regs := locality_state_of_CPU serial out cpu
  refine ⟨out,_,run,len,?_,?_,?_⟩
  · change returned p s out
    rw [regs]
    exact ⟨ends.status,ends.pc.trans link,ends.stack.trans stack,ends.saved.trans saved,ends.vectors.trans vec⟩
  · change (Call.decode encoded items off bytes).resultAt (machineMemory out) (out.readReg64 .x0).toNat
    rw [regs]
    simp only [Call.resultAt,answer]
    change (serial.readReg64 .x0).toNat = exit.status.code
    rw [ends.code]
    cases exit <;> rfl
  · intro a inside
    rw [←cells a inside,ends.memory,mem]

/-- A literal with trailing data at top level receives the upstream negative-length
status, even if the output can hold no records. No borrowed byte changes. -/
theorem decode_root_literal_error {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s)
    (longer : 1 < bytes.size) (literal : bytes[0]'(by omega) < 128)
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves (p.footprint (.decode encoded items off bytes)) external) :
    ∃ out trace, target.run p auth external (Call.decode encoded items off bytes).instructionBound s =
      some (out,trace) ∧ trace.length ≤ 23 ∧ target.returned p s out ∧
      (Call.decode encoded items off bytes).resultAt (machineMemory out) (target.status out) ∧
      ∀ a, p.footprint (.decode encoded items off bytes) a → out.mem.cells a = s.mem.cells a := by
  have E := entry
  obtain ⟨_,⟨input,_⟩,place,_,native⟩ := E
  obtain ⟨a,pre,prePath,preLen,_,apc,alive,_,src,_,_,_,_,pos,limit,_,root,amem,asp,areg,avec⟩ :=
    decode_nonempty_entry entry (by omega)
  have ⟨values,perm⟩ := decode_wire_of_entry entry
  have ⟨own,read,_⟩ := perm 0 (by omega)
  have code : CodeProtected (p.footprint (.decode encoded items off bytes)) p.code.base := fun i hi =>
    ⟨p.code,by simp,caller_region_contains_offset p.code place.1 i (by rw [native.codeSize]; exact hi)⟩
  have zero : a.readReg64 .x2 + a.readReg64 .x7 = encoded.base+BitVec.ofNat 64 off := by simp [pos,src]
  have byte : a.mem.read8 (a.readReg64 .x2+a.readReg64 .x7) = (bytes[0]'(by omega)).toBitVec := by
    rw [zero,amem]
    simpa using values ⟨0,by omega⟩
  obtain ⟨b,choose,bpc,left,_,bmem,blive,bsp,bvec,breg,kept⟩ :=
    decode_dispatch (ret := p.returnAddress) apc (amem.symm ▸ native.loaded) alive code
      (by simpa [zero] using own) (by simpa [amem,zero] using read)
  have low : (a.mem.read8 (a.readReg64 .x2+a.readReg64 .x7)).toNat < 128 := by rw [byte]; exact literal
  rw [if_pos low] at bpc
  obtain ⟨u,check,guardPath,guardLen,_,upc,uregs,umem,ulive,usp,uvec⟩ :=
    literal_guard (ret := p.returnAddress) bpc ((bmem.trans amem).symm ▸ native.loaded) blive code
  have root1 : b.readReg64 .x10 = 1 := (kept 10 (by decide)).trans root
  have enough : bytes.size < 2^64 := input.1.2.2.2.2.2.1
  have multiple : b.readReg64 .x11 ≠ 1 := by
    rw [left,limit,pos]
    change BitVec.ofNat 64 bytes.size - 0#64 ≠ 1#64
    rw [BitVec.sub_zero]
    intro same
    have h := congrArg BitVec.toNat same
    change bytes.size % (2^64) = 1 at h
    rw [Nat.mod_eq_of_lt enough] at h
    omega
  have failure : b.readReg64 .x10 ≠ 0 ∧ b.readReg64 .x11 ≠ 1 := ⟨by rw [root1]; decide,multiple⟩
  rw [if_pos failure] at upc
  have answer : rlp_decode bytes items.bytes = .error DecodeExit.negative.status := by
    rw [rlp_decode,if_neg (by omega),scan.eq_def,dif_pos (by omega)]
    simp [readHeader,literal,show 1 ≠ bytes.size by omega,HeaderError.status,DecodeExit.status]
  let selected := [measureEvent (p.code.base+0x38) a.sp,
    measureEvent (p.code.base+0x3c) a.sp [a.readReg64 .x2+a.readReg64 .x7],
    measureEvent (p.code.base+0x40) a.sp,measureEvent (p.code.base+0x44) a.sp]
  change ProtectedPrefix _ _ _ a selected b at choose
  have head := (prePath.append choose).append guardPath
  have bound : (pre++selected++check).length+2 ≤ 23 := by
    simp [selected,preLen]; omega
  have budget : 23 ≤ (Call.decode encoded items off bytes).instructionBound := by simp [Call.instructionBound]; omega
  have unv : nonvolatile u = nonvolatile b := by funext i; simp [nonvolatile,Arm64.State.readReg64,uregs]
  obtain ⟨out,trace,run,length,returned,result,frame⟩ := decode_reject_scheduled .negative entry answer head
    (Nat.le_trans bound budget) upc (ulive.trans blive) (umem.trans (bmem.trans amem))
    (usp.trans (bsp.trans asp)) (unv.trans (breg.trans areg)) (uvec.trans (bvec.trans avec)) preserves
  exact ⟨out,trace,run,length ▸ bound,returned,result,frame⟩

end Rlp.ARM64
