import RlpProofs.X86_64.EncodeCallPrep

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

def encodeMeasurePlace (place : Placement) : Placement :=
  let inner := Region.mk place.stack.base 8
  ⟨place.code, inner, place.code.base + 0x3bf, inner⟩

private theorem encodePush_frame
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    (entry : Entry target .encode call place authority before)
    (off width : Nat) (reg : GPR) {delta : Nat} (bounded : delta ≤ 64)
    (sp : state.regs.get .rsp - 8 = before.regs.get .rsp - BitVec.ofNat 64 delta)
    {addr : Val} (outside : ¬ place.stack.Contains addr) :
    (pushed place.code.base off width reg state).mem.read addr = state.mem.read addr := by
  change (state.mem.writeSize .q (state.regs.get .rsp - 8) (state.regs.get reg)).read addr = _
  rw [sp]
  apply writeN_frame
  intro lane inside equality
  exact outside (equality ▸ encode_stack_lane entry delta bounded lane inside)

theorem encode_measure_ready_frame
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode call place authority before)
    {addr : Val} (outside : ¬ place.stack.Contains addr) :
    (encodeMeasureReady place.code.base before).mem.read addr = before.mem.read addr := by
  let base := place.code.base
  let sp := before.regs.get .rsp
  have cursor1 : (encodePushOne base before).regs.get .rsp - 8 = sp - BitVec.ofNat 64 16 := by
    simp [encodePushOne, pushed, Regs.get_set_same, BitVec.sub_sub, sp]
  have cursor2 : (encodePushTwo base before).regs.get .rsp - 8 = sp - BitVec.ofNat 64 24 := by
    simp [encodePushTwo, encodePushOne, pushed, Regs.get_set_same, BitVec.sub_sub, sp]
  have cursor3 : (encodePushThree base before).regs.get .rsp - 8 = sp - BitVec.ofNat 64 32 := by
    simp [encodePushThree, encodePushTwo, encodePushOne, pushed, Regs.get_set_same, BitVec.sub_sub, sp]
  have cursor4 : (encodePushFour base before).regs.get .rsp - 8 = sp - BitVec.ofNat 64 40 := by
    simp [encodePushFour, encodePushThree, encodePushTwo, encodePushOne, pushed,
      Regs.get_set_same, BitVec.sub_sub, sp]
  have cursor5 : (encodePushFive base before).regs.get .rsp - 8 = sp - BitVec.ofNat 64 48 := by
    simp [encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne, pushed,
      Regs.get_set_same, BitVec.sub_sub, sp]
  change (((encodePushSix base before).mem.writeSize .q (sp - 64) (base + 0x3bf)).read addr) = _
  calc
    _ = (encodePushSix base before).mem.read addr := by
      apply writeN_frame
      intro lane inside equality
      exact outside (equality ▸ encode_stack_lane entry 64 (by decide) lane inside)
    _ = (encodePushFive base before).mem.read addr :=
      encodePush_frame entry 0x3a8 2 .r15 (by decide) cursor5 outside
    _ = (encodePushFour base before).mem.read addr :=
      encodePush_frame entry 0x3a6 2 .r14 (by decide) cursor4 outside
    _ = (encodePushThree base before).mem.read addr :=
      encodePush_frame entry 0x3a4 2 .r13 (by decide) cursor3 outside
    _ = (encodePushTwo base before).mem.read addr :=
      encodePush_frame entry 0x3a2 2 .r12 (by decide) cursor2 outside
    _ = (encodePushOne base before).mem.read addr :=
      encodePush_frame entry 0x3a1 1 .rbp (by decide) cursor1 outside
    _ = _ := encodePush_frame entry 0x3a0 1 .rbx (delta := 8) (by decide) rfl outside

theorem encode_measure_ready_stack
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode call place authority before) :
    (encodeMeasureReady place.code.base before).regs.get .rsp = place.stack.base := by
  rw [encode_ready_rsp, encode_stack_pointer entry, BitVec.add_sub_cancel]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1100000 in
theorem encode_measure_core_entry
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode
      (.encode items data scratch output itemOffset dataOffset records bytes) place authority before)
    (loaded : ImageLoaded place.code.base (encodeMeasureReady place.code.base before).mem) :
    MeasureCoreEntry (.measure items data scratch itemOffset dataOffset records bytes)
      (encodeMeasurePlace place) authority (encodeMeasureReady place.code.base before) := by
  let inner := encodeMeasurePlace place
  let ready := encodeMeasureReady place.code.base before
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  obtain ⟨⟨table, wire, wf, sized⟩, _⟩ := entry.2.1
  obtain ⟨codeValid, stackValid, _, _, _, separate, fetch, read, write⟩ := entry.2.2.1
  have native := entry.2.2.2.2
  have stackBytes : place.stack.bytes = 72 := entry.2.2.2.1
  have frameIn {a : Val} (inside : inner.stack.Contains a) : place.stack.Contains a := by
    change place.stack.base.toNat ≤ a.toNat ∧ a.toNat < place.stack.base.toNat + 8 at inside
    exact ⟨inside.1, by rw [stackBytes]; have := inside.2; omega⟩
  have sameMemory (region : Region) (outside : ∀ a, region.Contains a → ¬ place.stack.Contains a) :
      RegionAgrees region before.mem.read ready.mem.read :=
    fun a inside => (encode_measure_ready_frame entry (outside a inside)).symm
  have itemsAgree : RegionAgrees items before.mem.read ready.mem.read :=
    sameMemory items fun a belongs stack => separate.2 place.stack (by simp)
      items (by simp [Call.inputs]) a ⟨stack, belongs⟩
  have dataAgree : RegionAgrees data before.mem.read ready.mem.read :=
    sameMemory data fun a belongs stack => separate.2 place.stack (by simp)
      data (by simp [Call.inputs]) a ⟨stack, belongs⟩
  have stackScratch : place.stack.Disjoint scratch :=
    (List.pairwise_cons.mp separate.1).1 scratch (by simp [Call.mutableRegions])
  have scratchAgree : RegionAgrees scratch before.mem.read ready.mem.read :=
    sameMemory scratch fun a belongs stack => stackScratch a ⟨stack, belongs⟩
  have innerValid : inner.stack.Valid := by
    change place.stack.base.toNat + 8 ≤ 2 ^ 64
    change place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 at stackValid
    omega
  have splitInner : Separated (inner.code :: call.inputs) (inner.stack :: call.mutableRegions) := by
    constructor
    · change List.Pairwise Region.Disjoint [inner.stack, scratch]
      exact List.pairwise_cons.mpr ⟨fun r member a overlap => by
        have eq := List.mem_singleton.mp member
        rw [eq] at overlap
        exact stackScratch a ⟨frameIn overlap.1, overlap.2⟩, List.pairwise_singleton _ _⟩
    · intro w writable r readable a overlap
      simp only [List.mem_cons, List.not_mem_nil, or_false, Call.mutableRegions, call] at writable
      rcases writable with eq | eq
      · rw [eq] at overlap
        exact separate.2 place.stack (by simp) r readable a ⟨frameIn overlap.1, overlap.2⟩
      · rw [eq] at overlap
        exact separate.2 scratch (by simp [Call.mutableRegions]) r readable a overlap
  have stackAddr := encode_measure_ready_stack entry
  have innerArgs : ([GPR.rdi, .rsi, .rdx, .rcx].take call.argumentPointers.length).map ready.regs.get =
      call.argumentPointers := by
    have args : before.regs.get .rdi = items.base ∧ before.regs.get .rsi = data.base ∧
        before.regs.get .rdx = scratch.base ∧ before.regs.get .rcx = output.base := by
      simpa [Call.argumentPointers] using native.arguments
    simp [call, Call.argumentPointers, ready, encode_ready_register (r := .rdi) (by decide) (by decide)
      (by decide) (by decide) (by decide), encode_ready_register (r := .rsi) (by decide) (by decide)
      (by decide) (by decide) (by decide), encode_ready_register (r := .rdx) (by decide) (by decide)
      (by decide) (by decide) (by decide), args]
  refine ⟨⟨table.transport itemsAgree, wire.transport dataAgree, wf, sized.transport scratchAgree⟩,
    codeValid, innerValid, innerValid, (fun _ inside => inside), splitInner, fetch, ?_, ?_, ?_⟩
  · intro a allowed
    rcases allowed with input | header | stack
    · exact read a (.inl input)
    · exact read a (.inr (.inl (.inl header)))
    · exact read a (.inr (.inr (frameIn stack)))
  · intro a allowed
    rcases allowed with stack | ⟨region, member, covered⟩
    · exact write a (.inl (frameIn stack))
    · have eq : region = scratch := by simpa [call, Call.mutableRegions] using member
      rw [eq] at covered
      exact write a (.inr ⟨scratch, by simp [Call.mutableRegions], covered⟩)
  · refine ⟨native.codeSize, loaded, rfl, (encode_ready_live _ _).trans native.live,
      (encode_ready_df _ _).trans native.df, innerArgs, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · change (ready.regs.get .rsp).toNat % 16 = 8
      rw [stackAddr]
      have aligned := native.stackAligned
      rw [encode_stack_pointer entry, BitVec.toNat_add] at aligned
      have noWrap : place.stack.base.toNat + 64 < 2 ^ 64 := by
        change place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 at stackValid
        omega
      change ((place.stack.base.toNat + 64) % 2 ^ 64) % 16 = 8 at aligned
      rw [Nat.mod_eq_of_lt noWrap, Nat.add_mod] at aligned
      simpa using aligned
    · change (ready.regs.get .rsp).toNat + 8 = _
      rw [stackAddr]
      rfl
    · exact stackAddr.symm
    · change (encodeMeasureReady place.code.base before).mem.readSize .q
        ((encodeMeasureReady place.code.base before).regs.get .rsp) = _
      rw [encode_ready_rsp]
      exact encode_ready_word _ _
    · apply native.canonicalFootprint
      exact ⟨place.code, by simp, code_address codeValid (Nat.lt_of_lt_of_le (by decide +kernel) native.codeSize)⟩
    · intro a borrowed
      obtain ⟨region, member, contained⟩ := borrowed
      change region ∈ [inner.code, inner.stack, items, data, scratch] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq | eq | eq | eq
      · rw [eq] at contained
        exact native.canonicalFootprint a ⟨place.code, by simp, contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint a ⟨place.stack, by simp, frameIn contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint a ⟨items, by simp [Call.inputs], contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint a ⟨data, by simp [Call.inputs], contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint a ⟨scratch, by simp [Call.mutableRegions], contained⟩

end Rlp.X86_64
