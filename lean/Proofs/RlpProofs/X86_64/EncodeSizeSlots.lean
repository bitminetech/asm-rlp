import RlpProofs.X86_64.EncodeSizeBorrow

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private theorem lane_disjoint (sp : Val) {left right i j : Nat}
    (hl : left ≤ 32) (hr : right ≤ 32) (hi : i < 8) (hj : j < 8)
    (gap : left + 8 ≤ right ∨ right + 8 ≤ left) :
    sp - BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      sp - BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro eq
  have shifted := congrArg (fun v : Val => v + BitVec.ofNat 64 (left + right) - sp) eq
  simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg] at shifted
  rw [show sp + -BitVec.ofNat 64 left + BitVec.ofNat 64 i +
      (BitVec.ofNat 64 left + BitVec.ofNat 64 right) + -sp =
        (sp + -sp) + (BitVec.ofNat 64 left + -BitVec.ofNat 64 left) +
          (BitVec.ofNat 64 i + BitVec.ofNat 64 right) by ac_rfl,
    show sp + -BitVec.ofNat 64 right + BitVec.ofNat 64 j +
      (BitVec.ofNat 64 left + BitVec.ofNat 64 right) + -sp =
        (sp + -sp) + (BitVec.ofNat 64 right + -BitVec.ofNat 64 right) +
          (BitVec.ofNat 64 j + BitVec.ofNat 64 left) by ac_rfl] at shifted
  have normal : BitVec.ofNat 64 (i + right) = BitVec.ofNat 64 (j + left) := by
    simpa only [BitVec.add_right_neg, BitVec.zero_add, BitVec.ofNat_add] using shifted
  have counts := congrArg BitVec.toNat normal
  simp only [BitVec.toNat_ofNat] at counts
  rw [Nat.mod_eq_of_lt (by omega : i + right < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j + left < 2 ^ 64)] at counts
  omega

private theorem frame_read (mem : Mem) (sp value : Val) {left right : Nat}
    (hl : left ≤ 32) (hr : right ≤ 32)
    (gap : left + 8 ≤ right ∨ right + 8 ≤ left) :
    (mem.writeSize .q (sp - BitVec.ofNat 64 left) value).readSize .q
        (sp - BitVec.ofNat 64 right) = mem.readSize .q (sp - BitVec.ofNat 64 right) := by
  apply Mem.readN_congr
  intro j hj
  apply writeN_frame
  intro i hi
  exact lane_disjoint sp hl hr hi hj gap

theorem encode_size_saved_rbp (place : Placement) (state : Cpu) :
    (encodeSizeSavedMemory place state).readSize .q (state.regs.get .rsp - 16) =
      state.regs.get .rbp := by
  unfold encodeSizeSavedMemory
  calc
    _ = ((state.mem.writeSize .q (state.regs.get .rsp - 8) (state.regs.get .rbx)).writeSize
          .q (state.regs.get .rsp - 16) (state.regs.get .rbp)).readSize .q (state.regs.get .rsp - 16) :=
      frame_read _ _ _ (left := 32) (right := 16) (by decide) (by decide) (by decide)
    _ = _ := readSize_writeSize_q _ _ _

theorem encode_size_saved_rbx (place : Placement) (state : Cpu) :
    (encodeSizeSavedMemory place state).readSize .q (state.regs.get .rsp - 8) =
      state.regs.get .rbx := by
  unfold encodeSizeSavedMemory
  calc
    _ = ((state.mem.writeSize .q (state.regs.get .rsp - 8) (state.regs.get .rbx)).writeSize
          .q (state.regs.get .rsp - 16) (state.regs.get .rbp)).readSize .q (state.regs.get .rsp - 8) :=
      frame_read _ _ _ (left := 32) (right := 8) (by decide) (by decide) (by decide)
    _ = (state.mem.writeSize .q (state.regs.get .rsp - 8) (state.regs.get .rbx)).readSize .q
          (state.regs.get .rsp - 8) :=
      frame_read _ _ _ (left := 16) (right := 8) (by decide) (by decide) (by decide)
    _ = _ := readSize_writeSize_q _ _ _

theorem encode_size_saved_ip (place : Placement) (state : Cpu) :
    (encodeSizeSavedMemory place state).readSize .q (state.regs.get .rsp) =
      state.mem.readSize .q (state.regs.get .rsp) := by
  unfold encodeSizeSavedMemory
  let sp := state.regs.get .rsp
  have untouched (mem : Mem) (v : Val) {n : Nat} (upper : n ≤ 32) (gap : 8 ≤ n) :
      (mem.writeSize .q (sp - BitVec.ofNat 64 n) v).readSize .q sp = mem.readSize .q sp := by
    apply Mem.readN_congr
    intro j hj
    apply writeN_frame
    intro i hi eq
    have rightZero : sp - BitVec.ofNat 64 0 = sp := BitVec.sub_zero sp
    exact lane_disjoint sp upper (right := 0) (by decide) hi hj (.inr gap)
      ((congrArg (fun a => sp - BitVec.ofNat 64 n + BitVec.ofNat 64 i = a)
        (congrArg (fun a => a + BitVec.ofNat 64 j) rightZero)).mpr eq)
  calc
    _ = ((state.mem.writeSize .q (sp - 8) (state.regs.get .rbx)).writeSize
          .q (sp - 16) (state.regs.get .rbp)).readSize .q sp :=
      untouched _ _ (n := 32) (by decide) (by decide)
    _ = (state.mem.writeSize .q (sp - 8) (state.regs.get .rbx)).readSize .q sp :=
      untouched _ _ (n := 16) (by decide) (by decide)
    _ = _ := untouched _ _ (n := 8) (by decide) (by decide)

end Rlp.X86_64
