import RlpProofs.X86_64.EncodeSizeBorrow
import RlpProofs.X86_64.EncodeSizeSlots

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

theorem decode_stack_pointer
    {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .decode call place authority state) :
    state.regs.get .rsp = place.stack.base + 48 := by
  have bytes : place.stack.bytes = 56 := entry.2.2.2.1
  have top := entry.2.2.2.2.stackTop
  have valid : place.stack.base.toNat + place.stack.bytes ≤ 2 ^ 64 := entry.2.2.1.2.1
  apply BitVec.eq_of_toNat_eq
  have noWrap : place.stack.base.toNat + 48 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add]
  change (state.regs.get .rsp).toNat = (place.stack.base.toNat + 48) % 2 ^ 64
  rw [Nat.mod_eq_of_lt noWrap]
  omega

theorem decode_stack_offset {stack : Region} (delta : Nat) (bounded : delta ≤ 48) :
    stack.base + (48 : Val) - BitVec.ofNat 64 delta = stack.base + BitVec.ofNat 64 (48 - delta) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply congrArg (stack.base + ·)
  apply BitVec.eq_of_toNat_eq
  have sub : ((48 : Val) + -BitVec.ofNat 64 delta) = (48 : Val) - BitVec.ofNat 64 delta := by
    rw [BitVec.sub_eq_add_neg]
  have small : delta < 2 ^ 64 := by omega
  have frame : BitVec.ofNat 64 delta ≤ (48 : Val) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact bounded
  rw [sub, BitVec.toNat_sub_of_le frame, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 - delta < 2 ^ 64)]
  rfl

theorem decode_stack_lane
    {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .decode call place authority state) (delta : Nat) (bounded : delta ≤ 48)
    (lane : Nat) (inside : lane < 8) :
    place.stack.Contains (state.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  rw [decode_stack_pointer entry, decode_stack_offset delta bounded, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytes : place.stack.bytes = 56 := entry.2.2.2.1
  exact code_address entry.2.2.1.2.1 (by omega)

theorem decode_grants_fetch {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .decode call place authority state) {off width : Nat}
    (inside : off + width ≤ image.size) :
    permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 off, width⟩ = true := by
  refine permits_of_lanes _ .fetch _ _ (fun lane bound => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits := entry.2.2.2.2.codeSize
  exact entry.2.2.1.2.2.2.2.2.2.1 _
    (code_address entry.2.2.1.1 (by omega))

theorem decode_stack_write {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .decode call place authority state) {delta : Nat} (bounded : delta ≤ 48) :
    permits authority ⟨.write, state.regs.get .rsp - BitVec.ofNat 64 delta, 8⟩ = true := by
  apply permits_of_lanes
  intro lane bound
  exact (entry.2.2.1.2.2.2.2.2.2.2.2 _ (.inl (decode_stack_lane entry delta bounded lane bound))).2

theorem decode_stack_disjoint_code {call : Call} {place : Placement} {authority : Authority} {state : Cpu}
    (entry : Entry target .decode call place authority state) {delta : Nat} (bounded : delta ≤ 48)
    {lane : Nat} (inside : lane < 8) :
    ¬ place.code.Contains (state.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  intro code
  exact entry.2.2.1.2.2.2.2.2.1.2 place.stack (by simp) place.code (by simp) _
    ⟨decode_stack_lane entry delta bounded lane inside, code⟩

end Rlp.X86_64
