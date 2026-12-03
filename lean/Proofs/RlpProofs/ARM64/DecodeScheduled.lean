import RlpProofs.ARM64.DecodeScanEntry
import RlpProofs.ARM64.DecodeEmpty
import RlpProofs.LayoutTransport

namespace Rlp.ARM64
open Crypto.ARM64.Imported Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement Event)
open Crypto.Baseline (Region Authority Preserves)

private theorem exitCode (exit : DecodeExit) : (BitVec.ofNat 64 exit.status.code).toNat = exit.status.code := by
  cases exit <;> decide

def decodeWrites (input : ByteArray) (capacity : Nat) : List DecodeWrite :=
  if input.size = 0 then []
  else scanWrites input (recordsThatFit capacity) 0 input.size (by rfl) [] 0

private def decoderExitOffset : Status → Nat
  | .ok => DecodeExit.ok.offset
  | .empty => DecodeExit.empty.offset
  | .bufferTooSmall => DecodeExit.short.offset
  | .truncated => DecodeExit.truncated.offset
  | .trailingBytes => DecodeExit.trailing.offset
  | .negativeLength => DecodeExit.negative.offset
  | .nonCanonical => DecodeExit.nonCanonical.offset
  | .lengthOverflow => 0

def resultOffset : Result (Array Record) → Nat
  | .ok _ => DecodeExit.ok.offset
  | .error status => decoderExitOffset status

theorem resultOffset_fits (result : Result (Array Record)) : resultOffset result + 8 ≤ 0x234 := by
  cases result with
  | ok _ => change 0x1fc+8 ≤ 0x234; decide
  | error status => cases status <;> decide

def decoderEvents (base sp : Addr) (encoded items : Region) (offset : Nat) (bytes : ByteArray) :=
  if bytes.size = 0 then startEvents base sp encoded.base ++ decodeStraight (base+0x204) sp 2
  else
    let a : DecodeAddresses := ⟨base,sp,encoded.base+BitVec.ofNat 64 offset,items.base⟩
    (entryEvents base sp encoded.base items.base ++ scanEvents a bytes (recordsThatFit items.bytes)
      0 bytes.size (by rfl) [] 0) ++ decodeStraight (base+BitVec.ofNat 64 (resultOffset (rlp_decode bytes items.bytes))) sp 2

/-- Every input and output capacity, including error exits after partial table
writes, returns to the caller with the reference result and bounded trace. -/
theorem decode_scheduled {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s)
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Preserves (p.footprint (.decode encoded items off bytes)) external) :
    ∃ out trace, target.run p auth external (Call.decode encoded items off bytes).instructionBound s =
      some (out,trace) ∧ trace = decoderEvents p.code.base s.sp encoded items off bytes ∧
      trace.length ≤ (Call.decode encoded items off bytes).instructionBound ∧
      target.timing s trace ∧ target.returned p s out ∧ (Call.decode encoded items off bytes).resultAt (machineMemory out) (target.status out) ∧
      (∀ addr, p.footprint (.decode encoded items off bytes) addr → ¬items.Contains addr →
        out.mem.read8 addr = s.mem.read8 addr) ∧
      (external = (fun _ m => m) → ∀ addr, ¬items.Contains addr → out.mem.read8 addr = s.mem.read8 addr) ∧
      (∀ addr, items.Contains addr → out.mem.read8 addr =
        (applyDecodeWrites items.base s.mem (decodeWrites bytes items.bytes)).read8 addr) := by
  by_cases empty : bytes.size = 0
  · obtain ⟨out,tr,run,len,shape,timed,abi,value,frame,allMem⟩ := decode_empty_scheduled_frame entry empty preserves
    refine ⟨out,tr,run,by simpa [decoderEvents,empty] using shape,by simp [len,Call.instructionBound,empty],timed,abi,value,
      (fun addr inside _ => by simp only [Arm64.Memory.read8,frame addr inside]),
      (fun id addr _ => by rw [allMem id]),?_⟩
    intro addr inside
    have owned : p.footprint (.decode encoded items off bytes) addr :=
      ⟨items,by simp [Call.inputs,Call.mutableRegions],inside⟩
    simp only [decodeWrites,if_pos empty,applyDecodeWrites,List.foldl_nil,Arm64.Memory.read8,frame addr owned]
  let w := decodeWorld entry
  obtain ⟨t,tr,path,steps,shape,stores,final⟩ := decode_nonempty_scan entry (by omega)
  obtain ⟨exit,pc,status⟩ := final.exit
  obtain ⟨serial,tail,ends⟩ := exit.returns pc final.mapped final.live w.code
  have link : t.readReg64 .x30 = p.returnAddress :=
    (show t.readReg64 .x30 = s.readReg64 .x30 from congrFun final.saved ⟨12,by decide⟩).trans entry.2.2.2.2.savedLink
  have tailPath := ends.path
  rw [link] at tailPath
  have bound : (tr++tail).length ≤ (Call.decode encoded items off bytes).instructionBound := by
    simp [Call.instructionBound,ends.steps]; omega
  have closed := path.close tailPath
  obtain ⟨out,run,cpu,cells⟩ := closed.scheduled preserves 0 _ bound s rfl (fun _ _ => rfl)
  have regs := locality_state_of_CPU serial out cpu
  have chosen : exit.offset = resultOffset (rlp_decode bytes items.bytes) := by
    cases res : rlp_decode bytes items.bytes with
    | ok rows =>
      simp only [res] at status
      rw [status.1]; rfl
    | error reason =>
      simp only [res] at status
      rw [←status]
      cases exit <;> rfl
  have actualEvents : (tr++tail) = decoderEvents p.code.base s.sp encoded items off bytes := by
    rw [shape,ends.events,final.stack,chosen]
    simp only [decoderEvents,if_neg empty]; rfl
  refine ⟨out,_,run,actualEvents,bound,closed.linked_timing entry.2.2.2.2.loaded,?_,?_,?_,?_,?_⟩
  · change returned p s out
    rw [regs]
    exact ⟨ends.status,ends.pc.trans link,ends.stack.trans final.stack,ends.saved.trans final.saved,
      ends.vectors.trans final.vectors⟩
  · have returnCode : target.status out = exit.status.code := by
      change (out.readReg64 .x0).toNat = _
      rw [regs]
      change (serial.readReg64 .x0).toNat = _
      rw [ends.code,exitCode]
    rw [returnCode]
    cases result : rlp_decode bytes items.bytes with
    | error e =>
      simp only [result] at status
      simp only [Call.resultAt,result]
      exact congrArg Status.code status
    | ok rs =>
      simp only [result] at status
      obtain ⟨rfl,layout⟩ := status
      simp only [Call.resultAt,result]
      refine ⟨rfl,layout.transport (fun addr inside => ?_)⟩
      have owned : p.footprint (.decode encoded items off bytes) addr :=
        ⟨items,by simp [Call.inputs,Call.mutableRegions],inside⟩
      change t.mem.read8 addr = out.mem.read8 addr
      rw [←ends.memory]
      simp only [Arm64.Memory.read8,cells addr owned]
  · intro addr inside outside
    calc out.mem.read8 addr = serial.mem.read8 addr := by simp only [Arm64.Memory.read8,cells addr inside]
         _ = t.mem.read8 addr := by rw [ends.memory]
         _ = s.mem.read8 addr := final.outside addr outside

  · rintro rfl addr outside
    have same : out = serial := congrArg Prod.fst (Option.some.inj
      (run.symm.trans (closed.identity 0 _ bound)))
    rw [same,ends.memory]
    exact final.outside addr outside

  · intro addr inside
    have owned : p.footprint (.decode encoded items off bytes) addr :=
      ⟨items,by simp [Call.inputs,Call.mutableRegions],inside⟩
    calc out.mem.read8 addr = serial.mem.read8 addr := by simp only [Arm64.Memory.read8,cells addr owned]
         _ = t.mem.read8 addr := by rw [ends.memory]
         _ = _ := by simp only [decodeWrites,if_neg empty]; rw [stores]; rfl

end Rlp.ARM64
