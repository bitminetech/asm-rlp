import RlpProofs.X86_64.TraceMemory
import RlpProofs.ChildSum
import RlpProofs.PublicSizing

namespace Rlp.X86_64

open X86 Rlp.Reference

@[simp] theorem measure_move_regs (state : Cpu) (width : Nat) (size : Size) (dst src : GPR) :
    (Form.move size (.reg dst) (.reg src)).accesses width state = [] := rfl

@[simp] theorem measure_move_imm (state : Cpu) (width : Nat) (size : Size) (dst : GPR) (value : Val) :
    (Form.move size (.reg dst) (.imm value)).accesses width state = [] := rfl

@[simp] theorem measure_move_load (state : Cpu) (width : Nat) (size : Size) (dst : GPR) (src : Ea) :
    (Form.move size (.reg dst) (.mem src)).accesses width state =
      [⟨.read, src.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := rfl

@[simp] theorem measure_binary_regs (state : Cpu) (width : Nat) (op : BinKind) (size : Size) (dst src : GPR) :
    (Form.binary op size (.reg dst) (.reg src)).accesses width state = [] := by
  cases op <;> rfl

@[simp] theorem measure_binary_imm (state : Cpu) (width : Nat) (op : BinKind) (size : Size)
    (dst : GPR) (value : Val) :
    (Form.binary op size (.reg dst) (.imm value)).accesses width state = [] := by
  cases op <;> rfl

@[simp] theorem measure_binary_load (state : Cpu) (width : Nat) (op : BinKind) (size : Size)
    (dst : GPR) (src : Ea) :
    (Form.binary op size (.reg dst) (.mem src)).accesses width state =
      [⟨.read, src.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := by
  cases op <;> rfl

@[simp] theorem measure_compare_mem_reg (state : Cpu) (width : Nat) (size : Size) (dst : Ea) (src : GPR) :
    (Form.binary .cmp size (.mem dst) (.reg src)).accesses width state =
      [⟨.read, dst.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := rfl

@[simp] theorem measure_compare_mem_imm (state : Cpu) (width : Nat) (size : Size) (dst : Ea) (src : Val) :
    (Form.binary .cmp size (.mem dst) (.imm src)).accesses width state =
      [⟨.read, dst.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := rfl

@[simp] theorem measure_address_accesses (state : Cpu) (width : Nat) (size : Size) (dst : GPR) (address : Ea) :
    (Form.address size dst address).accesses width state = [] := rfl

@[simp] theorem measure_jump_accesses (state : Cpu) (width : Nat) (delta : Val) :
    (Form.jump delta).accesses width state = [] := rfl

@[simp] theorem measure_branch_accesses (state : Cpu) (width : Nat) (cc : Cc) (delta : Val) :
    (Form.branch cc delta).accesses width state = [] := rfl

@[simp] theorem measure_shift_accesses (state : Cpu) (width : Nat) (op : ShiftKind) (size : Size)
    (dst : GPR) (amount : ShiftAmt) :
    (Form.shift op size (.reg dst) amount).accesses width state = [] := rfl

@[simp] theorem measure_scan_accesses (state : Cpu) (width : Nat) (size : Size) (dst src : GPR) :
    (Form.scan size dst (.reg src)).accesses width state = [] := rfl

@[simp] theorem measure_count_accesses (state : Cpu) (width : Nat) (inc : Bool) (size : Size) (dst : GPR) :
    (Form.count inc size (.reg dst)).accesses width state = [] := rfl

@[simp] theorem measure_ret_accesses (state : Cpu) (width : Nat) :
    Form.ret.accesses width state = [⟨.read, state.regs.get .rsp, 8⟩] := rfl

/-- RSP is constant at every observed measure site and checked independently.
The normalized event retains the precise fetch, data accesses and timing operands. -/
def Event.normalized (event : Event) : Event := { event with sp := 0 }

def traceShape (trace : List Event) : List Event := trace.map Event.normalized

theorem traceShape_append (head tail : List Event) :
    traceShape (head ++ tail) = traceShape head ++ traceShape tail := List.map_append

def traceMark (base : Val) (offset width : Nat) (data : List Access := [])
    (timing : List Val := []) : Event :=
  let pc := base + BitVec.ofNat 64 offset
  ⟨pc, 0, width, ⟨.fetch, pc, width⟩ :: data, timing⟩

def measurePreludeShape (base items data scratch : Val) : List Event :=
  [traceMark base 0x280 4 [⟨.read, items + 8, 8⟩], traceMark base 0x284 3,
   traceMark base 0x287 4 [⟨.read, items + 16, 8⟩],
   traceMark base 0x28b 4 [⟨.read, data + 8, 8⟩], traceMark base 0x28f 3,
   traceMark base 0x292 8, traceMark base 0x29a 3 [⟨.read, scratch, 8⟩]]

def measureExitShape (base stack : Val) (offset width : Nat) : List Event :=
  [traceMark base offset width, traceMark base (offset + width) 1 [⟨.read, stack, 8⟩]]

def measureGuardShape (base : Val) : List Event :=
  [traceMark base 0x2a7 3, traceMark base 0x2aa 6]

def measureIndexShape (base : Val) : List Event :=
  [traceMark base 0x2b0 3, traceMark base 0x2b3 3, traceMark base 0x2b6 4, traceMark base 0x2ba 3]

def measureKindShape (base record : Val) : List Event :=
  [traceMark base 0x2bd 4 [⟨.read, record, 8⟩], traceMark base 0x2c1 2]

def childTestShape (base : Val) : List Event :=
  [traceMark base 0x30e 3, traceMark base 0x311 2]

def childAddShape (base slot : Val) : List Event :=
  [traceMark base 0x313 4 [⟨.read, slot, 8⟩], traceMark base 0x317 2]

def childAdvanceShape (base record : Val) : List Event :=
  [traceMark base 0x319 3, traceMark base 0x31c 4, traceMark base 0x320 5 [⟨.read, record + 24, 8⟩],
   traceMark base 0x325 2]

def measureChildrenShape (base items scratch stack : Val) (records : Array Record) (data : ByteArray) :
    List Nat → Nat → List Event
  | [], _ => childTestShape base
  | i :: remaining, accumulated =>
    let total := accumulated + subtreeLength records data i
    childTestShape base ++ childAddShape base (scratch + BitVec.ofNat 64 (8 * i)) ++
      if wordLimit ≤ total then measureExitShape base stack 0x357 5
      else childAdvanceShape base (items + BitVec.ofNat 64 (32 * i)) ++
        measureChildrenShape base items scratch stack records data remaining total

def longHeaderShape (base : Val) (scan length : Nat) : List Event :=
  [traceMark base scan 4 [] [BitVec.ofNat 64 length],
   traceMark base (scan + 4) 4, traceMark base (scan + 8) 4]

def measureHeaderShape (base : Val) (start length : Nat) : List Event :=
  [traceMark base start 7, traceMark base (start + 7) 4, traceMark base (start + 11) 2] ++
    if length < 56 then [] else longHeaderShape base (start + 13) length

def leafLengthShape (base record : Val) : List Event :=
  [traceMark base 0x2c3 4 [⟨.read, record + 16, 8⟩], traceMark base 0x2c7 4,
   traceMark base 0x2cb 2]

def leafProbeShape (base record sample : Val) : List Event :=
  [traceMark base 0x2cd 4 [⟨.read, record + 8, 8⟩], traceMark base 0x2d1 4 [⟨.read, sample, 1⟩],
   traceMark base 0x2d5 2]

def leafRegularShape (base stack : Val) (length : Nat) : List Event :=
  measureHeaderShape base 0x2de length ++ [traceMark base 0x2f7 3, traceMark base 0x2fa 3,
      traceMark base 0x2fd 2] ++
    if wordLimit ≤ prefixSize length + length then measureExitShape base stack 0x357 5
    else [traceMark base 0x2ff 2]

def measureLeafShape (base record input stack : Val) (length offset : Nat) (small : Bool) : List Event :=
  leafLengthShape base record ++
    if length = 1 then leafProbeShape base record (input + BitVec.ofNat 64 offset) ++
      if small then [traceMark base 0x2d7 5, traceMark base 0x2dc 2]
      else leafRegularShape base stack length
    else leafRegularShape base stack length

def listSetupShape (base record : Val) : List Event :=
  [traceMark base 0x301 4 [⟨.read, record + 24, 8⟩], traceMark base 0x305 3,
   traceMark base 0x308 4, traceMark base 0x30c 2]

def measureListShape (base record items scratch stack : Val) (records : Array Record)
    (bytes : ByteArray) (index : Nat) : List Event :=
  let payload := childSum records bytes (index + 1) (index + (recordAt records index).items)
  listSetupShape base record ++
    measureChildrenShape base items scratch stack records bytes (childrenOf records index) 0 ++
    if wordLimit ≤ payload then []
    else measureHeaderShape base 0x327 payload ++ [traceMark base 0x340 3, traceMark base 0x343 2] ++
      if wordLimit ≤ prefixSize payload + payload then measureExitShape base stack 0x357 5 else []

def measureRecordAtShape (base pointer items data scratch stack : Val) (records : Array Record)
    (bytes : ByteArray) (index : Nat) : List Event :=
  let record := recordAt records index
  measureKindShape base pointer ++
    if record.kind = .bytes then
      measureLeafShape base pointer data stack record.length record.offset (decide (bytes[record.offset]! < 0x80))
    else measureListShape base pointer items scratch stack records bytes index

def measureRecordShape (base items data scratch stack : Val) (records : Array Record)
    (bytes : ByteArray) (index : Nat) : List Event :=
  measureRecordAtShape base (items + BitVec.ofNat 64 (32 * index)) items data scratch stack records bytes index

def measureStoreShape (base scratch : Val) (index : Nat) : List Event :=
  [traceMark base 0x345 4 [⟨.write, scratch + BitVec.ofNat 64 (8 * index), 8⟩],
   traceMark base 0x349 5]

def measureReverseShape (base items data scratch stack : Val) (records : Array Record)
    (bytes : ByteArray) : Nat → List Event
  | 0 => measureGuardShape base ++ measureExitShape base stack 0x34e 2
  | index + 1 =>
    measureGuardShape base ++ measureIndexShape base ++
      measureRecordShape base items data scratch stack records bytes index ++
      if wordLimit ≤ subtreeLength records bytes index then []
      else measureStoreShape base scratch index ++ measureReverseShape base items data scratch stack records bytes index

def measureCallShape (base items data scratch stack : Val) (itemOffset dataOffset capacity : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  measurePreludeShape base items data scratch ++ [traceMark base 0x29d 6] ++
    if capacity < scratchSize records.size then measureExitShape base stack 0x351 5
    else traceMark base 0x2a3 4 :: measureReverseShape base (items + BitVec.ofNat 64 itemOffset)
      (data + BitVec.ofNat 64 dataOffset) (scratch + 8) stack records bytes records.size

end Rlp.X86_64
