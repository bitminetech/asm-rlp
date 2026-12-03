import RlpProofs.X86_64.EncodeSizePrologue

namespace Rlp.X86_64

open X86

@[simp] theorem copy_store_accesses (state : Cpu) (width : Nat) (size : Size) (dst : Ea) (src : GPR) :
    (Form.move size (.mem dst) (.reg src)).accesses width state =
      [⟨.write, dst.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := rfl

@[simp] theorem copy_zero_accesses (state : Cpu) (width : Nat) (size : Size) (dst : GPR) (src : Ea) :
    (Form.zeroByte size dst (.mem src)).accesses width state =
      [⟨.read, src.addr state (state.rip + BitVec.ofNat 64 width), 1⟩] := rfl

def wordCopyGate (base : Val) : List Event :=
  [traceMark base 0x4a7 4, traceMark base 0x4ab 2]

def byteCopyGate (base : Val) : List Event :=
  [traceMark base 0x4c1 3, traceMark base 0x4c4 6]

def wordCopyShape (base src dst : Val) : List Event :=
  wordCopyGate base ++
    [traceMark base 0x4ad 3 [⟨.read, src, 8⟩], traceMark base 0x4b0 3 [⟨.write, dst, 8⟩],
     traceMark base 0x4b3 4, traceMark base 0x4b7 4, traceMark base 0x4bb 4, traceMark base 0x4bf 2]

def byteCopyShape (base src dst : Val) : List Event :=
  byteCopyGate base ++
    [traceMark base 0x4ca 3 [⟨.read, src, 1⟩], traceMark base 0x4cd 3 [⟨.write, dst, 1⟩],
     traceMark base 0x4d0 3, traceMark base 0x4d3 3, traceMark base 0x4d6 3, traceMark base 0x4d9 2]

def copyTailShape (base src dst : Val) : Nat → List Event
  | 0 => byteCopyGate base
  | n+1 => byteCopyShape base src dst ++ copyTailShape base (src+1) (dst+1) n

def copyRunShape (base src dst : Val) (remaining : Nat) : List Event :=
  if remaining < 8 then wordCopyGate base ++ copyTailShape base src dst remaining
  else wordCopyShape base src dst ++ copyRunShape base (src+8) (dst+8) (remaining-8)
termination_by remaining
decreasing_by omega

theorem copy_shape_read_range {base src dst a : Val} {remaining : Nat}
    (member : a ∈ traceReads (copyRunShape base src dst remaining)) :
    ∃ i < remaining, a = src + BitVec.ofNat 64 i := by
  have byteTail {src dst : Val} {n : Nat} (read : a ∈ traceReads (copyTailShape base src dst n)) :
      ∃ i < n, a = src + BitVec.ofNat 64 i := by
    induction n generalizing src dst with
    | zero => simp [copyTailShape, byteCopyGate, traceReads, traceMark, Event.public] at read
    | succ n ih =>
      rw [copyTailShape, traceReads_append] at read
      rcases List.mem_append.mp read with now | later
      · have atZero : a = src := by
          simpa [byteCopyShape, byteCopyGate, traceReads, traceMark, Event.public, Access.addresses] using now
        exact ⟨0, by omega, by simpa using atZero⟩
      · obtain ⟨i, hi, eq⟩ := ih later
        exact ⟨1+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
  induction remaining using Nat.strongRecOn generalizing src dst with
  | ind n ih =>
    rw [copyRunShape] at member
    split at member
    · rw [traceReads_append] at member
      rcases List.mem_append.mp member with now | later
      · simp [wordCopyGate, traceReads, traceMark, Event.public] at now
      · exact byteTail later
    · rename_i enough
      rw [traceReads_append] at member
      rcases List.mem_append.mp member with now | later
      · have lanes : a ∈ (Access.mk .read src 8).addresses := by
          simpa [wordCopyShape, wordCopyGate, traceReads, traceMark, Event.public] using now
        obtain ⟨i, hi, eq⟩ := List.mem_map.mp lanes
        have iLt : i < 8 := List.mem_range.mp hi
        exact ⟨i, by omega, eq.symm⟩
      · obtain ⟨i, hi, eq⟩ := ih (n-8) (by omega) later
        exact ⟨8+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩

end Rlp.X86_64
