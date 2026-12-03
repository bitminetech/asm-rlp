import RlpProofs.X86_64.EncodeSizePrologue
import RlpProofs.X86_64.MeasureFragment

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

/-- The nested measure uses the bottom word of the outer frame as its link
slot. The other frame words remain owned by the wrapper. -/
def encodeSizeMeasurePlace (place : Placement) : Placement :=
  let inner := Region.mk place.stack.base 8
  ⟨place.code, inner, place.code.base + 0x371, inner⟩

def encodeSizeSavedMemory (place : Placement) (state : Cpu) : Mem :=
  let stack := state.regs.get .rsp
  ((state.mem.writeSize .q (stack - 8) (state.regs.get .rbx)).writeSize
    .q (stack - 16) (state.regs.get .rbp)).writeSize .q (stack - 32) (place.code.base + 0x371)

theorem encode_size_stack_pointer
    {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .encodeSize call place authority state) :
    state.regs.get .rsp = place.stack.base + 32 := by
  have bytes : place.stack.bytes = 40 := entry.2.2.2.1
  have top := entry.2.2.2.2.stackTop
  have valid := entry.2.2.1.2.1
  change place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 at valid
  apply BitVec.eq_of_toNat_eq
  have noWrap : place.stack.base.toNat + 32 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add]
  change (state.regs.get .rsp).toNat = (place.stack.base.toNat + 32) % 2 ^ 64
  rw [Nat.mod_eq_of_lt noWrap]
  omega

theorem encode_size_saved_lane
    {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .encodeSize call place authority state) (delta : Nat) (listed : delta ∈ [8, 16, 32])
    (lane : Nat) (inside : lane < 8) :
    place.stack.Contains (state.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  have bytes : place.stack.bytes = 40 := entry.2.2.2.1
  have valid := entry.2.2.1.2.1
  have sp := encode_size_stack_pointer entry
  have frameLane (off : Nat) (space : off + 8 ≤ 40) :
      place.stack.Contains (place.stack.base + BitVec.ofNat 64 (off + lane)) :=
    code_address valid (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · rw [sp]
    change place.stack.Contains (place.stack.base + (32 : Val) - 8 + BitVec.ofNat 64 lane)
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc place.stack.base, BitVec.add_assoc place.stack.base]
    change place.stack.Contains (place.stack.base + (BitVec.ofNat 64 24 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact frameLane 24 (by decide)
  · rw [sp]
    change place.stack.Contains (place.stack.base + (32 : Val) - 16 + BitVec.ofNat 64 lane)
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc place.stack.base, BitVec.add_assoc place.stack.base]
    change place.stack.Contains (place.stack.base + (BitVec.ofNat 64 16 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact frameLane 16 (by decide)
  · rw [sp]
    change place.stack.Contains (place.stack.base + (32 : Val) - 32 + BitVec.ofNat 64 lane)
    rw [BitVec.add_sub_cancel]
    simpa only [Nat.zero_add] using frameLane 0 (by decide)

theorem encode_size_frame_preserves
    {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .encodeSize call place authority state)
    {addr : Val} (outside : ¬ place.stack.Contains addr) :
    (encodeSizeSavedMemory place state).read addr = state.mem.read addr := by
  unfold encodeSizeSavedMemory
  simp only [Mem.writeSize]
  have stay (delta : Nat) (listed : delta ∈ [8, 16, 32]) (lane : Nat) (inside : lane < 8) :
      state.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane ≠ addr :=
    fun eq => outside (eq ▸ encode_size_saved_lane entry delta listed lane inside)
  calc
    _ = ((state.mem.writeN (state.regs.get .rsp - 8) (state.regs.get .rbx) 8).writeN
          (state.regs.get .rsp - 16) (state.regs.get .rbp) 8).read addr :=
      writeN_frame _ _ _ _ _ (stay 32 (by simp))
    _ = (state.mem.writeN (state.regs.get .rsp - 8) (state.regs.get .rbx) 8).read addr :=
      writeN_frame _ _ _ _ _ (stay 16 (by simp))
    _ = _ := writeN_frame _ _ _ _ _ (stay 8 (by simp))

private theorem inner_stack_inside {place : Placement} (bytes : place.stack.bytes = 40) {a : Val}
    (within : (encodeSizeMeasurePlace place).stack.Contains a) : place.stack.Contains a := by
  change place.stack.base.toNat ≤ a.toNat ∧ a.toNat < place.stack.base.toNat + 8 at within
  exact ⟨within.1, by rw [bytes]; have := within.2; omega⟩

set_option maxRecDepth 12000 in
/-- The six actual prologue steps establish a genuine internal measure
entry, with a concrete pushed link to the native sizing continuation. -/
theorem encode_size_measure_entry
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before ready : Cpu}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (pc : ready.rip = place.code.base + 0x280) (live : ready.ms = none)
    (loaded : ImageLoaded place.code.base ready.mem)
    (sp : ready.regs.get .rsp = before.regs.get .rsp - 32)
    (kept : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .rbp → ready.regs.get r = before.regs.get r)
    (mem : ready.mem = encodeSizeSavedMemory place before) (df : ready.flags.df = before.flags.df) :
    MeasureCoreEntry (.measure items data scratch itemOffset dataOffset records bytes)
      (encodeSizeMeasurePlace place) authority ready := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  let outer := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
  let inner := encodeSizeMeasurePlace place
  obtain ⟨layout, _, _, _⟩ := entry.2.1
  obtain ⟨table, wire, wf, sized⟩ := layout
  obtain ⟨codeValid, stackValid, _, _, _, separate, fetch, read, write⟩ := entry.2.2.1
  have native := entry.2.2.2.2
  have stackSize : place.stack.bytes = 40 := entry.2.2.2.1
  have frameIn {a : Val} (inside : inner.stack.Contains a) : place.stack.Contains a :=
    inner_stack_inside stackSize inside
  have sameMemory (region : Region) (outside : ∀ a, region.Contains a → ¬ place.stack.Contains a) :
      RegionAgrees region before.mem.read ready.mem.read := by
    intro addr belongs
    rw [mem, encode_size_frame_preserves entry (outside addr belongs)]
  have itemsAgree : RegionAgrees items before.mem.read ready.mem.read :=
    sameMemory items fun addr belongs stack => separate.2 place.stack (by simp)
      items (by simp [outer, Call.inputs]) addr ⟨stack, belongs⟩
  have dataAgree : RegionAgrees data before.mem.read ready.mem.read :=
    sameMemory data fun addr belongs stack => separate.2 place.stack (by simp)
      data (by simp [outer, Call.inputs]) addr ⟨stack, belongs⟩
  have stackScratch : place.stack.Disjoint scratch :=
    (List.pairwise_cons.mp separate.1).1 scratch (by simp [outer, Call.mutableRegions])
  have scratchAgree : RegionAgrees scratch before.mem.read ready.mem.read :=
    sameMemory scratch fun addr belongs stack => stackScratch addr ⟨stack, belongs⟩
  have innerValid : inner.stack.Valid := by
    change place.stack.base.toNat + 8 ≤ 2 ^ 64
    change place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 at stackValid
    omega
  have splitInner : Separated (inner.code :: call.inputs) (inner.stack :: call.mutableRegions) := by
    refine ⟨?_, ?_⟩
    · change List.Pairwise Region.Disjoint [inner.stack, scratch]
      exact List.pairwise_cons.mpr ⟨fun region member a overlap => by
        obtain rfl := List.mem_singleton.mp member
        exact stackScratch a ⟨frameIn overlap.1, overlap.2⟩, List.pairwise_singleton _ _⟩
    · intro w writable r readable a overlap
      simp only [List.mem_cons, List.not_mem_nil, or_false, Call.mutableRegions, call] at writable
      rcases writable with eq | eq
      · rw [eq] at overlap
        exact separate.2 place.stack (by simp) r readable a ⟨frameIn overlap.1, overlap.2⟩
      · rw [eq] at overlap
        exact separate.2 scratch (by simp [outer, Call.mutableRegions]) r readable a overlap
  have stackAddr : ready.regs.get .rsp = place.stack.base := by
    rw [sp, encode_size_stack_pointer entry, BitVec.add_sub_cancel]
  have innerArgs : ([GPR.rdi, .rsi, .rdx, .rcx].take call.argumentPointers.length).map ready.regs.get =
      call.argumentPointers := by
    have args : before.regs.get .rdi = items.base ∧ before.regs.get .rsi = data.base ∧
        before.regs.get .rdx = scratch.base ∧ before.regs.get .rcx = output.base := by
      simpa [Call.argumentPointers] using native.arguments
    simp [call, Call.argumentPointers, kept .rdi (by decide) (by decide) (by decide),
      kept .rsi (by decide) (by decide) (by decide), kept .rdx (by decide) (by decide) (by decide), args]
  refine ⟨⟨table.transport itemsAgree, wire.transport dataAgree, wf, sized.transport scratchAgree⟩,
    codeValid, innerValid, innerValid, (fun _ inside => inside), splitInner, fetch, ?_, ?_, ?_⟩
  · intro addr allowed
    rcases allowed with input | header | stack
    · exact read addr (.inl input)
    · exact read addr (.inr (.inl header))
    · exact read addr (.inr (.inr (frameIn stack)))
  · intro addr allowed
    rcases allowed with stack | ⟨region, member, covered⟩
    · exact write addr (.inl (frameIn stack))
    · have regionEq : region = scratch := by simpa [call, Call.mutableRegions] using member
      subst region
      exact write addr (.inr ⟨scratch, by simp [outer, Call.mutableRegions], covered⟩)
  · refine ⟨native.codeSize, loaded, pc, live, df.trans native.df, innerArgs, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · rw [stackAddr]
      have aligned := native.stackAligned
      rw [encode_size_stack_pointer entry, BitVec.toNat_add] at aligned
      have noWrap : place.stack.base.toNat + 32 < 2 ^ 64 := by
        change place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 at stackValid
        omega
      change ((place.stack.base.toNat + 32) % 2 ^ 64) % 16 = 8 at aligned
      rw [Nat.mod_eq_of_lt noWrap, Nat.add_mod] at aligned
      simpa using aligned
    · rw [stackAddr]
      rfl
    · exact stackAddr.symm
    · rw [sp, mem]
      exact readSize_writeSize_q _ _ _
    · apply native.canonicalFootprint
      exact ⟨place.code, by simp, code_address codeValid (Nat.lt_of_lt_of_le (by decide) native.codeSize)⟩
    · intro addr borrowed
      obtain ⟨region, member, contained⟩ := borrowed
      change region ∈ [inner.code, inner.stack, items, data, scratch] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq | eq | eq | eq
      · rw [eq] at contained
        exact native.canonicalFootprint addr ⟨place.code, by simp [Placement.footprint], contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint addr ⟨place.stack, by simp [Placement.footprint], frameIn contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint addr ⟨items, by simp [Placement.footprint, Call.inputs], contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint addr ⟨data, by simp [Placement.footprint, Call.inputs], contained⟩
      · rw [eq] at contained
        exact native.canonicalFootprint addr ⟨scratch, by simp [Placement.footprint, Call.mutableRegions], contained⟩

theorem encode_size_fetch {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .encodeSize call place authority state) {off size : Nat}
    (within : off + size ≤ image.size) :
    permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 off, size⟩ = true := by
  apply permits_of_lanes
  intro lane bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits := entry.2.2.2.2.codeSize
  exact entry.2.2.1.2.2.2.2.2.2.1 _
    (code_address entry.2.2.1.1 (by omega))

end Rlp.X86_64
