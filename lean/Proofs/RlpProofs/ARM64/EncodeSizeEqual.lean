import RlpProofs.ARM64.EncodeSizeExecution
import RlpProofs.ARM64.Expected
import RlpProofs.PublicSizing

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Function Placement)
open Crypto.Baseline (Region Authority Preserves)

private theorem size_call {call : Call} (f : Rlp.Baseline.function call = .encodeSize) :
    ∃ items data scratch output itemsOffset dataOffset records bytes,
      call = .encodeSize items data scratch output itemsOffset dataOffset records bytes := by
  cases call <;> simp [Rlp.Baseline.function] at f ⊢

theorem encode_size_execution_field :
    ∀ c p a s external, Rlp.Baseline.Entry target .encodeSize c p a s →
      Preserves (p.footprint c) external →
      ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
        target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
        trace.length ≤ c.instructionBound ∧ Rlp.Baseline.SafeTrace c p a [] trace ∧
        target.callsAndEffects .encodeSize s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
        (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
        (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry keep
  obtain ⟨items, data, scratch, output, itemsOffset, dataOffset, records, bytes, rfl⟩ := size_call entry.1
  obtain ⟨final, trace, run, count, _, _, _, result, abi, stable, _, _, _, safe, calls,
    readonly, _, _, _, _, disclosed⟩ := encode_size_scheduled_result entry keep
  exact ⟨final, trace, run, abi, result, count, safe, calls, stable, disclosed,
    fun r h => readonly r (List.mem_cons_of_mem _ h), readonly p.code List.mem_cons_self⟩

theorem encode_size_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .encodeSize c p a s →
      ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
      ∀ addr, ¬p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬w.Contains addr) →
        target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace run addr stack outside
  obtain ⟨items, data, scratch, output, itemsOffset, dataOffset, records, bytes, rfl⟩ := size_call entry.1
  obtain ⟨serial, observed, ran, _, _, _, _, _, _, _, frame, _⟩ :=
    encode_size_scheduled_result (external := fun _ m => m) entry (fun _ _ _ _ => rfl)
  have equal : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans ran))
  rw [equal]
  exact frame rfl addr stack (outside scratch (by simp [Call.mutableRegions]))
    (outside output (by simp [Call.mutableRegions]))

theorem encode_size_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .encodeSize c p a s →
      Rlp.Baseline.Entry target .encodeSize d p a u → c.samePublic d →
      Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
      ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
        target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  obtain ⟨items, data, scratch, output, iOff, dOff, records, leftBytes, rfl⟩ := size_call left.1
  obtain ⟨items', data', scratch', output', iOff', dOff', records', rightBytes, rfl⟩ := size_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, traceX, ranX, _, _, _, _, _, _, _, _, eventsX, codeX, _⟩ :=
    encode_size_scheduled_result left keepLeft
  obtain ⟨finalY, traceY, ranY, _, _, _, _, _, _, _, _, eventsY, codeY, _⟩ :=
    encode_size_scheduled_result right keepRight
  have pairX : (x, tx) = (finalX, traceX) := Option.some.inj (runX.symm.trans ranX)
  have pairY : (y, ty) = (finalY, traceY) := Option.some.inj (runY.symm.trans ranY)
  have traceEqX : tx = traceX := congrArg Prod.snd pairX
  have traceEqY : ty = traceY := congrArg Prod.snd pairY
  have stateEqX : x = finalX := congrArg Prod.fst pairX
  have stateEqY : y = finalY := congrArg Prod.fst pairY
  have leftNative : NativeEntry (.encodeSize items data scratch output iOff dOff records leftBytes) p a s :=
    left.2.2.2.2
  have rightNative : NativeEntry (.encodeSize items data scratch output iOff dOff records rightBytes) p a u :=
    right.2.2.2.2
  constructor
  · rw [traceEqX, traceEqY, eventsX, eventsY,
      leftNative.stackTop, rightNative.stackTop]
    exact encode_size_events_public _ _ _ _ _ _ _ _ _ shape
  · rw [stateEqX, stateEqY]
    change (finalX.readReg64 .x0).toNat = (finalY.readReg64 .x0).toNat
    rw [codeX, codeY, public_encode_size shape]

private theorem size_word_public {output : Region} (capacity : output.bytes = 8) {addr : Addr}
    (inside : output.Contains addr) {x y : Arm64.State} {size : Nat}
    (left : WordAt (machineMemory x) output.base 0 size)
    (right : WordAt (machineMemory y) output.base 0 size) :
    machineMemory x addr = machineMemory y addr := by
  let lane := (addr - output.base).toNat
  have width : lane < 8 := by
    change output.base.toNat ≤ addr.toNat ∧ addr.toNat < output.base.toNat + output.bytes at inside
    rw [capacity] at inside
    change (addr - output.base).toNat < 8
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr inside.1)]
    omega
  have exactAddress : output.base + BitVec.ofNat 64 lane = addr := by
    rw [show BitVec.ofNat 64 lane = addr - output.base by
      simpa only [BitVec.setWidth_eq] using BitVec.ofNat_toNat 64 (addr - output.base),
      BitVec.add_comm, BitVec.sub_add_cancel]
  have a := left.2 ⟨lane, width⟩
  have b := right.2 ⟨lane, width⟩
  simp only [Nat.zero_add] at a b
  exact exactAddress ▸ a.trans b.symm

theorem encode_size_public_output_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .encodeSize c p a s →
      Rlp.Baseline.Entry target .encodeSize d p a u → c.samePublic d →
      Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
      ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
        target.run p a ey d.instructionBound u = some (y, ty) →
        ∀ r ∈ c.mutableRegions, ∀ addr, r.Contains addr → ¬c.permitsSecretOutput addr →
          target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  obtain ⟨items, data, scratch, output, iOff, dOff, records, leftBytes, rfl⟩ := size_call left.1
  obtain ⟨items', data', scratch', output', iOff', dOff', records', rightBytes, rfl⟩ := size_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, traceX, ranX, _, _, _, _, resultX, _, _, _, _, _, _, _, _, outX, midX, _, scratchX, _⟩ :=
    encode_size_scheduled_result left keepLeft
  obtain ⟨finalY, traceY, ranY, _, _, _, _, resultY, _, _, _, _, _, _, _, _, outY, midY, _, scratchY, _⟩ :=
    encode_size_scheduled_result right keepRight
  have sameX : x = finalX := congrArg Prod.fst (Option.some.inj (runX.symm.trans ranX))
  have sameY : y = finalY := congrArg Prod.fst (Option.some.inj (runY.symm.trans ranY))
  intro region member addr inside _ before
  rw [sameX, sameY]
  simp only [Call.mutableRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with scratchMember | outputMember
  · subst region
    have cutoff : measureCallCutoff records leftBytes scratch.bytes =
        measureCallCutoff records rightBytes scratch.bytes := by
      simp only [measureCallCutoff, cutoff_public shape records.size]
    have sameSlots : addr ∈ midX.flatMap (·.writes) ↔ addr ∈ midY.flatMap (·.writes) := by
      rw [scratchX.exactSlots, scratchY.exactSlots, cutoff]
    by_cases wrote : addr ∈ midX.flatMap (·.writes)
    · obtain ⟨i, lane, loc, val⟩ := scratchX.value addr wrote
      obtain ⟨j, lane', loc', val'⟩ := scratchY.value addr (sameSlots.mp wrote)
      have enough : scratchSize records.size ≤ scratch.bytes := by
        by_contra short
        have hs := scratchX.exactSlots addr |>.mp wrote
        rw [measureCallCutoff, if_pos (Nat.lt_of_not_ge short)] at hs
        obtain ⟨k, lo, hi, _⟩ := hs
        omega
      have valid := left.2.1.1.2.2.2.1
      obtain ⟨rfl, rfl⟩ := measure_slot_unique valid enough i j lane lane' (loc.symm.trans loc')
      change finalX.mem.read8 addr = finalY.mem.read8 addr
      rw [val, val']
      simp [subtreeLength, public_lengths shape]
    · exact (scratchX.unchanged addr inside wrote).trans
        (before.trans (scratchY.unchanged addr inside (fun h => wrote (sameSlots.mpr h))).symm)
  · subst region
    have sameSize := public_encode_size shape scratch.bytes
    cases computed : rlp_encode_size records leftBytes scratch.bytes with
    | error kind =>
      exact (outX kind computed addr inside).trans
        (before.trans (outY kind (sameSize.symm.trans computed) addr inside).symm)
    | ok size =>
      have computedY := sameSize.symm.trans computed
      rw [Call.resultAt, computed] at resultX
      rw [Call.resultAt, computedY] at resultY
      exact size_word_public left.2.1.2.2.2 inside resultX.2 resultY.2

theorem rlp_encode_size.equal : Expected.rlp_encode_size :=
  ⟨encode_size_execution_field, encode_size_frame_field,
    encode_size_public_trace_field, encode_size_public_output_field⟩

end Rlp.ARM64
