import RlpProofs.ARM64.EncodePublicTrace
import RlpProofs.ARM64.Expected
import RlpProofs.PublicSizing

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Function Placement)
open Crypto.Baseline (Region Authority Preserves)

private theorem encode_call {call : Call} (f : Rlp.Baseline.function call = .encode) :
    ∃ items data scratch output itemsOffset dataOffset records bytes,
      call = .encode items data scratch output itemsOffset dataOffset records bytes := by
  cases call <;> simp [Rlp.Baseline.function] at f ⊢

set_option maxRecDepth 16384 in
theorem encode_execution_field :
    ∀ c p a s external, Rlp.Baseline.Entry target .encode c p a s →
      Preserves (p.footprint c) external →
      ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
        target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
        trace.length ≤ c.instructionBound ∧ Rlp.Baseline.SafeTrace c p a [] trace ∧
        target.callsAndEffects .encode s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
        (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
        (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry keep
  obtain ⟨items, data, scratch, output, itemsOffset, dataOffset, records, bytes, rfl⟩ := encode_call entry.1
  obtain ⟨final, trace, run, count, abi, result, stable, _, _, safe, calls, disclosure,
    _, readonly, _⟩ := encode_scheduled_result entry keep
  exact ⟨final, trace, run, abi, result, count, safe, calls, stable, disclosure,
    fun r h => readonly r (List.mem_cons_of_mem _ h), readonly p.code List.mem_cons_self⟩

theorem encode_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .encode c p a s →
      ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
      ∀ addr, ¬p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬w.Contains addr) →
        target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace run addr stack outside
  obtain ⟨items, data, scratch, output, itemsOffset, dataOffset, records, bytes, rfl⟩ := encode_call entry.1
  obtain ⟨serial, observed, ran, _, _, _, _, _, frame, _⟩ :=
    encode_scheduled_result (external := fun _ m => m) entry (fun _ _ _ _ => rfl)
  have same : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans ran))
  rw [same]
  exact frame rfl addr stack (outside scratch (by simp [Call.mutableRegions]))
    (outside output (by simp [Call.mutableRegions]))

private theorem publicStatus {items data scratch out : Region} {records : Array Record} {left right : ByteArray}
    {itemsOffset dataOffset statusX statusY : Nat} {x y : Crypto.Baseline.Memory}
    (same : (rlp_encode records left scratch.bytes out.bytes).map ByteArray.size =
      (rlp_encode records right scratch.bytes out.bytes).map ByteArray.size)
    (resultX : (Call.encode items data scratch out itemsOffset dataOffset records left).resultAt x statusX)
    (resultY : (Call.encode items data scratch out itemsOffset dataOffset records right).resultAt y statusY) :
    statusX = statusY := by
  cases eqX : rlp_encode records left scratch.bytes out.bytes <;>
    cases eqY : rlp_encode records right scratch.bytes out.bytes <;>
      simp only [eqX, eqY, Except.map, Except.error.injEq, Except.ok.injEq, reduceCtorEq] at same
  · rw [Call.resultAt, eqX] at resultX
    rw [Call.resultAt, eqY] at resultY
    subst_vars
    rfl
  · rw [Call.resultAt, eqX] at resultX
    rw [Call.resultAt, eqY] at resultY
    exact resultX.1.trans resultY.1.symm

set_option maxRecDepth 16384 in
theorem encode_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .encode c p a s →
      Rlp.Baseline.Entry target .encode d p a u → c.samePublic d →
      Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
      ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
        target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  obtain ⟨items, data, scratch, output, iOff, dOff, records, leftBytes, rfl⟩ := encode_call left.1
  obtain ⟨items', data', scratch', output', iOff', dOff', records', rightBytes, rfl⟩ := encode_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,shape⟩ := same
  obtain ⟨finalX, traceX, ranX, _, _, resultX, _, eventsX, _⟩ := encode_scheduled_result left keepLeft
  obtain ⟨finalY, traceY, ranY, _, _, resultY, _, eventsY, _⟩ := encode_scheduled_result right keepRight
  have pairX : (x,tx) = (finalX,traceX) := Option.some.inj (runX.symm.trans ranX)
  have pairY : (y,ty) = (finalY,traceY) := Option.some.inj (runY.symm.trans ranY)
  have leftNative : NativeEntry (.encode items data scratch output iOff dOff records leftBytes) p a s := left.2.2.2.2
  have rightNative : NativeEntry (.encode items data scratch output iOff dOff records rightBytes) p a u := right.2.2.2.2
  have validA : WellFormed records leftBytes := left.2.1.1.2.2.1
  have validB : WellFormed records rightBytes := right.2.1.1.2.2.1
  have txExact : tx = traceX := congrArg Prod.snd pairX
  have tyExact : ty = traceY := congrArg Prod.snd pairY
  have xExact : x = finalX := congrArg Prod.fst pairX
  have yExact : y = finalY := congrArg Prod.fst pairY
  constructor
  · rw [txExact, tyExact, eventsX, eventsY, leftNative.stackTop, rightNative.stackTop]
    exact encode_events_public _ _ _ _ _ _ _ _ _ shape validA validB
  · rw [xExact, yExact]
    exact publicStatus (public_encode_observation shape validA validB _ _) resultX resultY

private theorem sameWordLane {m n : Crypto.Baseline.Memory} {base : Addr} {off value lane : Nat}
    (valid : lane < 8) {a : Addr} (located : a = base+BitVec.ofNat 64 (off+lane))
    (left : WordAt m base off value) (right : WordAt n base off value) : m a = n a := by
  rw [located]
  exact (left.2 ⟨lane,valid⟩).trans (right.2 ⟨lane,valid⟩).symm

private theorem publicHeader {out : Region} {x y : Crypto.Baseline.Memory} {wire other : ByteArray}
    (left : ByteListAt x out 24 wire) (right : ByteListAt y out 24 other) (size : wire.size = other.size)
    {a : Addr} (inside : (Region.mk (out.base+8#64) (16+wire.size)).Contains a)
    (secret : ¬(Region.mk (out.base+24#64) wire.size).Contains a) : x a = y a := by
  have valid := left.1.1.1
  have capacity := left.1.2.2.2.1
  have outFit : out.base.toNat+out.bytes ≤ 2^64 := valid
  have lane8 : (out.base+8#64).toNat = out.base.toNat+8 :=
    BitVec.toNat_add_of_lt (by change out.base.toNat+8 < 2^64; omega)
  change (out.base+8#64).toNat ≤ a.toNat ∧ a.toNat < (out.base+8#64).toNat+(16+wire.size) at inside
  rw [lane8] at inside
  have header : a.toNat < out.base.toNat+24 := by
    by_cases zero : wire.size = 0
    · omega
    · have lane24 : (out.base+24#64).toNat = out.base.toNat+24 :=
        BitVec.toNat_add_of_lt (by change out.base.toNat+24 < 2^64; omega)
      change ¬((out.base+24#64).toNat ≤ a.toNat ∧ a.toNat < (out.base+24#64).toNat+wire.size) at secret
      rw [lane24] at secret
      omega
  let lane := (a-out.base).toNat
  have laneValue : lane = a.toNat-out.base.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have validLane : 8 ≤ lane ∧ lane < 24 := by omega
  have exactAddress : a = out.base+BitVec.ofNat 64 lane := by
    rw [show BitVec.ofNat 64 lane = a-out.base from BitVec.ofNat_toNat _ _, BitVec.add_comm, BitVec.sub_add_cancel]
  by_cases first : lane < 16
  · exact sameWordLane (lane := lane-8) (by omega)
      (by rw [Nat.add_sub_of_le validLane.1]; exact exactAddress) left.1.2.2.2.2.1 right.1.2.2.2.2.1
  · have field : WordAt y out.base 16 wire.size := size.symm ▸ right.1.2.2.2.2.2
    exact sameWordLane (lane := lane-16) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : 16 ≤ lane)]; exact exactAddress) left.1.2.2.2.2.2 field

set_option maxRecDepth 16384 in
theorem encode_public_output_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .encode c p a s →
      Rlp.Baseline.Entry target .encode d p a u → c.samePublic d →
      Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
      ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
        target.run p a ey d.instructionBound u = some (y, ty) →
        ∀ r ∈ c.mutableRegions, ∀ addr, r.Contains addr → ¬c.permitsSecretOutput addr →
          target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  obtain ⟨items, data, scratch, output, iOff, dOff, records, leftBytes, rfl⟩ := encode_call left.1
  obtain ⟨items', data', scratch', output', iOff', dOff', records', rightBytes, rfl⟩ := encode_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,shape⟩ := same
  obtain ⟨finalX, traceX, ranX, _, _, resultX, _, _, _, _, _, _, outX, _, midX, scratchX⟩ :=
    encode_scheduled_result left keepLeft
  obtain ⟨finalY, traceY, ranY, _, _, resultY, _, _, _, _, _, _, outY, _, midY, scratchY⟩ :=
    encode_scheduled_result right keepRight
  have sameX : x = finalX := congrArg Prod.fst (Option.some.inj (runX.symm.trans ranX))
  have sameY : y = finalY := congrArg Prod.fst (Option.some.inj (runY.symm.trans ranY))
  intro region member addr inside secret before
  rw [sameX, sameY]
  change finalX.mem.read8 addr = finalY.mem.read8 addr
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
        by_cases short : scratch.bytes < scratchSize records.size
        · have hs := (scratchX.exactSlots addr).mp wrote
          rw [measureCallCutoff, if_pos short] at hs
          obtain ⟨k, lo, hi, _⟩ := hs
          omega
        · omega
      have valid := left.2.1.1.2.2.2.1
      obtain ⟨rfl,rfl⟩ := measure_slot_unique valid enough i j lane lane' (loc.symm.trans loc')
      rw [val,val']
      simp [subtreeLength, public_lengths shape]
    · exact (scratchX.unchanged addr inside wrote).trans
        (before.trans (scratchY.unchanged addr inside (fun h => wrote (sameSlots.mpr h))).symm)
  · subst region
    have portable := public_encode_observation shape left.2.1.1.2.2.1 right.2.1.1.2.2.1
      scratch.bytes output.bytes
    have leave (noX : ¬encodeWrittenOutput records leftBytes scratch output addr)
        (noY : ¬encodeWrittenOutput records rightBytes scratch output addr) :
        finalX.mem.read8 addr = finalY.mem.read8 addr :=
      (outX addr inside noX).trans (before.trans (outY addr inside noY).symm)
    cases eqX : rlp_encode records leftBytes scratch.bytes output.bytes with
    | error kind =>
      cases eqY : rlp_encode records rightBytes scratch.bytes output.bytes with
      | error other => exact leave (by simp [encodeWrittenOutput, eqX]) (by simp [encodeWrittenOutput, eqY])
      | ok wire => simp [eqX, eqY, Except.map] at portable
    | ok wire =>
      cases eqY : rlp_encode records rightBytes scratch.bytes output.bytes with
      | error kind => simp [eqX, eqY, Except.map] at portable
      | ok other =>
        have size : wire.size = other.size := by simpa only [eqX, eqY, Except.map, Except.ok.injEq] using portable
        by_cases written : (Region.mk (output.base+8#64) (16+wire.size)).Contains addr
        · have outsidePayload : ¬(Region.mk (output.base+24#64) wire.size).Contains addr :=
            fun h => secret ⟨wire, eqX, h⟩
          rw [Call.resultAt, eqX] at resultX
          rw [Call.resultAt, eqY] at resultY
          exact publicHeader resultX.2 resultY.2 size written outsidePayload
        · exact leave (by simp [encodeWrittenOutput, eqX, written]) (by simp [encodeWrittenOutput, eqY, ← size, written])

/-- The registered ARM64 encoder satisfies the complete portable and
architectural specification under every admitted external memory schedule. -/
theorem rlp_encode.equal : Expected.rlp_encode :=
  ⟨encode_execution_field, encode_frame_field, encode_public_trace_field, encode_public_output_field⟩

end Rlp.ARM64
