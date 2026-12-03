import RlpProofs.ARM64.DecodePublicOutput
import RlpProofs.ARM64.DecodeTraceAccess
import RlpProofs.ARM64.Expected

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Rlp.Baseline
open Crypto.Baseline (Region Authority Preserves)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem decode_safety {encoded items : Region} {off : Nat} {bytes : ByteArray} {place : Placement}
    {auth : Authority} {state : Arm64.State} {trace : List Event}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) place auth state)
    (observed : DecodeAccess ⟨place.code.base,state.sp,encoded.base+BitVec.ofNat 64 off,items.base⟩
      (decodeRead (.decode encoded items off bytes)) (decodeWrite items bytes) [] trace) :
    SafeTrace (.decode encoded items off bytes) place auth [] trace ∧
      callsAndEffects .decode state trace := by
  let c := Call.decode encoded items off bytes
  let a : DecodeAddresses := ⟨place.code.base,state.sp,encoded.base+BitVec.ofNat 64 off,items.base⟩
  have native : NativeEntry c place auth state := entry.2.2.2.2
  have zero : place.stack.bytes = 0 := entry.2.2.2.1
  have stack : state.sp = place.stack.base := by simpa [zero] using native.stackTop
  obtain ⟨codeValid,_,_,_,_,_,exec,readGrant,writeGrant⟩ := entry.2.2.1
  have safe {events : List Event} {prior : List Addr}
      (obs : DecodeAccess a (decodeRead c) (decodeWrite items bytes) prior events)
      (written : ∀ x ∈ prior, items.Contains x) : SafeTrace c place auth prior events := by
    induction events generalizing prior with
    | nil => trivial
    | cons e rest ih =>
      obtain ⟨inCode,fetched,sp⟩ := obs.located e List.mem_cons_self
      obtain ⟨reads,writes,later⟩ := obs.grants
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · rw [fetched]; exact List.mem_map.mpr ⟨0,by simp,by simp⟩
      · intro x hx
        rw [fetched] at hx
        let off := (e.pc-place.code.base).toNat
        have pc : e.pc = place.code.base+BitVec.ofNat 64 off := decode_site_pc.symm
        rw [pc] at hx
        obtain ⟨j,h,rfl⟩ := measure_range_member hx
        have room : off+4 ≤ place.code.bytes := by
          rw [native.codeSize,imageBytes_eq]
          change off+4 ≤ 0x234 at inCode
          omega
        have inside := caller_region_contains_offset place.code codeValid (off+j) (by omega)
        exact ⟨inside,exec _ inside⟩
      · intro x hx
        rcases reads x hx with (input | head) | old
        · exact ⟨readGrant x (.inl input),.inl input⟩
        · exact ⟨readGrant x (.inr (.inl head)),.inr (.inl head)⟩
        · exact ⟨(writeGrant x (.inr ⟨items,by simp [c,Call.mutableRegions],written x old⟩)).1,.inr (.inr (.inr old))⟩
      · intro x hx
        have loan : ∃ w ∈ c.mutableRegions, w.Contains x := ⟨items,by simp [c,Call.mutableRegions],(writes x hx).1⟩
        exact ⟨(writeGrant x (.inr loan)).2,.inr loan⟩
      · change e.sp = state.sp at sp
        unfold StackAccess
        rw [sp,stack,BitVec.sub_self,zero]
        refine ⟨by decide,?_⟩
        intro x _ impossible
        unfold Region.Contains at impossible
        rw [zero,Nat.add_zero] at impossible
        omega
      · exact ih ⟨fun x h => obs.located x (List.mem_cons_of_mem _ h),later⟩
          (fun x h => (List.mem_append.mp h).elim (fun w => (writes x w).1) (written x))
  refine ⟨safe observed (by simp),?_⟩
  have start : state.pc = place.code.base := by
    simpa [nativeEntry,Rlp.Baseline.function,c,Rlp.ARM64.Entry.address,Rlp.ARM64.Entry.offset] using native.pc
  intro e member
  left
  have origin : state.pc-BitVec.ofNat 64 (nativeEntry .decode).offset = place.code.base := by
    change state.pc-0#64 = place.code.base
    simpa only [BitVec.sub_zero] using start
  change 0 ≤ _ ∧ (e.pc-(state.pc-BitVec.ofNat 64 (nativeEntry .decode).offset)).toNat < 0x234
  rw [origin]
  have room := (observed.located e member).1
  change (e.pc-place.code.base).toNat+4 ≤ 0x234 at room
  exact ⟨Nat.zero_le _,by omega⟩

private theorem decode_execution_field :
    ∀ c p a s schedule, Rlp.Baseline.Entry target .decode c p a s →
    Preserves (p.footprint c) schedule →
    ∃ out trace, target.run p a schedule c.instructionBound s = some (out,trace) ∧
      target.returned p s out ∧ c.resultAt (target.memory out) (target.status out) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      target.callsAndEffects .decode s trace ∧ target.timing s trace ∧ target.disclosures c s out trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory out addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory out addr = target.memory s addr) := by
  intro c p auth s schedule entry keeps
  obtain ⟨encoded,items,off,bytes,rfl⟩ := decode_call_cases entry.1
  let c := Call.decode encoded items off bytes
  obtain ⟨out,trace,run,shape,count,timed,returned,result,frame,_,_⟩ := decode_scheduled entry keeps
  have access := decoder_access entry
  rw [←shape] at access
  obtain ⟨safe,calls⟩ := decode_safety entry access
  have fixed := entry.2.2.1.2.2.2.2.2.1.2
  have loan : items ∈ p.stack :: c.mutableRegions := by simp [c,Call.mutableRegions]
  refine ⟨out,trace,run,returned,result,count,safe,calls,timed,?_,?_,?_⟩
  · refine ⟨result,returned.2.2.2.1,returned.2.2.2.2,trivial,?_⟩
    intro e member addr wr
    right; left
    have h := (access.grants.writes e member addr wr).2
    change (decodeOutputRegion items (rlp_decode bytes items.bytes)).Contains addr at h
    have permitted (res : Result (Array Record)) (present : (decodeOutputRegion items res).Contains addr) :
        ∃ r ∈ (match res with
          | .ok rows => [Region.mk (items.base+8) (16+32*rows.size)]
          | .error _ => [Region.mk (items.base+24) (32*recordsThatFit items.bytes)]), r.Contains addr := by
      cases res <;> exact ⟨_,List.mem_singleton_self _,present⟩
    exact permitted _ h
  · intro region m addr inside
    exact frame addr ⟨region,by simp [m],inside⟩ (fun overlap => fixed items loan region (List.mem_cons_of_mem _ m) addr ⟨overlap,inside⟩)
  · intro addr inside
    exact frame addr ⟨p.code,by simp,inside⟩ (fun overlap => fixed items loan p.code List.mem_cons_self addr ⟨overlap,inside⟩)

theorem rlp_decode.equal : Expected.rlp_decode :=
  ⟨decode_execution_field,decode_frame_field,decode_public_trace_field,decode_public_output_field⟩

end Rlp.ARM64
