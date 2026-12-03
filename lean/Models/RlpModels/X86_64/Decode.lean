import X86.Semantics

/-! The x86-64 instruction encodings present in the RLP image. Every accepted
operation is interpreted by the pinned `X86.step`. -/
namespace Rlp.X86_64

open X86

private abbrev Reader := StateT Nat Option

private def byte (bytes : Array UInt8) : Reader Nat := do
  let offset ← get
  let some next := bytes[offset]? | failure
  set (offset + 1)
  return next.toNat

private def immediate (bytes : Array UInt8) (count : Nat) : Reader Val := do
  let mut value := 0
  for i in [:count] do
    value := value + (← byte bytes) * 256 ^ i
  return (BitVec.ofNat (8 * count) value).signExtend 64

private def register (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

private structure Fields where
  extension : Nat
  reg : GPR
  rm : Operand

private def fields (bytes : Array UInt8) (rex : Nat) : Reader Fields := do
  let modrm ← byte bytes
  let mode := modrm / 64
  let extension := modrm / 8 % 8
  let reg := register (extension + rex / 4 % 2 * 8)
  let rm := modrm % 8
  let baseExtension := rex % 2 * 8
  if mode == 3 then
    return ⟨extension, reg, .reg (register (rm + baseExtension))⟩
  if mode == 0 && rm == 5 then
    return ⟨extension, reg, .mem { ripRel := true, disp := ← immediate bytes 4 }⟩
  let (address, absolute) ←
    if rm == 4 then do
      let sib ← byte bytes
      let index := sib / 8 % 8 + rex / 2 % 2 * 8
      let scale := #[Scale.s1, .s2, .s4, .s8][sib / 64]!
      let noBase := mode == 0 && sib % 8 == 5
      let base := if noBase then none else some (register (sib % 8 + baseExtension))
      let indexReg := if index == 4 then none else some (register index)
      pure (({ base, index := indexReg, scale } : Ea), noBase)
    else pure ({ base := some (register (rm + baseExtension)) }, false)
  let count := if mode == 2 || absolute then 4 else if mode == 1 then 1 else 0
  return ⟨extension, reg, .mem { address with disp := ← immediate bytes count }⟩

/-- Each decoded form retains exactly the fields used by the machine operation. -/
inductive Form where
  | move (size : Size) (dst src : Operand)
  | zeroByte (size : Size) (dst : GPR) (src : Operand)
  | address (size : Size) (dst : GPR) (src : Ea)
  | push (src : GPR)
  | pop (dst : GPR)
  | binary (kind : BinKind) (size : Size) (dst src : Operand)
  | count (inc : Bool) (size : Size) (dst : Operand)
  | shift (kind : ShiftKind) (size : Size) (dst : Operand) (amount : ShiftAmt)
  | scan (size : Size) (dst : GPR) (src : Operand)
  | conditionalMove (condition : Cc) (size : Size) (dst : GPR) (src : Operand)
  | call (displacement : Val)
  | jump (displacement : Val)
  | branch (condition : Cc) (displacement : Val)
  | ret
  deriving DecidableEq, Repr

def Form.operation : Form → Op
  | .move size dst src => .mov size dst src
  | .zeroByte size dst src => .movx .zero size .b dst src
  | .address size dst src => .lea size dst src
  | .push src => .push .q (.reg src)
  | .pop dst => .pop .q (.reg dst)
  | .binary kind size dst src => .bin kind size dst src
  | .count inc size dst => .un (if inc then .inc else .dec) size dst
  | .shift kind size dst amount => .shift kind size dst amount
  | .scan size dst src => .bitcnt .bsr size dst src
  | .conditionalMove condition size dst src => .cmov condition size dst src
  | .call displacement => .call (.rel displacement)
  | .jump displacement => .jmp (.rel displacement)
  | .branch condition displacement => .jcc condition displacement
  | .ret => .ret

private def condition (code : Nat) : Cc :=
  #[Cc.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g][code % 16]!

private def extended (bytes : Array UInt8) (rex : Nat) (size : Size) : Reader Form := do
  let opcode ← byte bytes
  if 0x80 ≤ opcode && opcode < 0x90 then
    return .branch (condition opcode) (← immediate bytes 4)
  let operands ← fields bytes rex
  if 0x40 ≤ opcode && opcode < 0x50 then
    return .conditionalMove (condition opcode) size operands.reg operands.rm
  match opcode with
  | 0xb6 =>
    guard operands.rm.isMem
    return .zeroByte size operands.reg operands.rm
  | 0xbd => return .scan size operands.reg operands.rm
  | _ => failure

private def parse (bytes : Array UInt8) : Reader Form := do
  let first ← byte bytes
  let hasRex := 0x40 ≤ first && first < 0x50
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  let size := if rex ≥ 8 then Size.q else .d
  let registerInOpcode := register (opcode % 8 + rex % 2 * 8)
  if 0x50 ≤ opcode && opcode < 0x58 then return .push registerInOpcode
  if 0x58 ≤ opcode && opcode < 0x60 then return .pop registerInOpcode
  if 0xb8 ≤ opcode && opcode < 0xc0 then
    return .move size (.reg registerInOpcode) (.imm (← immediate bytes size.bytes))
  if 0x70 ≤ opcode && opcode < 0x80 then
    return .branch (condition opcode) (← immediate bytes 1)
  match opcode with
  | 0x0f => extended bytes rex size
  | 0x3d => return .binary .cmp size (.reg .rax) (.imm (← immediate bytes 4))
  | 0xc3 => return .ret
  | 0xe8 => return .call (← immediate bytes 4)
  | 0xe9 | 0xeb => return .jump (← immediate bytes (if opcode == 0xeb then 1 else 4))
  | _ =>
    let operands ← fields bytes rex
    let reg := Operand.reg operands.reg
    let rm := operands.rm
    match opcode with
    | 0x01 => return .binary .add size rm reg
    | 0x03 => return .binary .add size reg rm
    | 0x29 => return .binary .sub size rm reg
    | 0x31 => return .binary .xor size rm reg
    | 0x39 => return .binary .cmp size rm reg
    | 0x80 =>
      guard (operands.extension == 7 && rm.isMem)
      return .binary .cmp .b rm (.imm (← immediate bytes 1))
    | 0x81 | 0x83 =>
      let kind ← match operands.extension with
        | 0 => pure BinKind.add
        | 5 => pure .sub
        | 7 => pure .cmp
        | _ => failure
      return .binary kind size rm (.imm (← immediate bytes (if opcode == 0x81 then 4 else 1)))
    | 0x85 => return .binary .test size rm reg
    | 0x88 | 0x8a =>
      guard ((hasRex || operands.extension < 4) && rm.isMem)
      return if opcode == 0x88 then .move .b rm reg else .move .b reg rm
    | 0x89 => return .move size rm reg
    | 0x8b => return .move size reg rm
    | 0x8d =>
      let .mem address := rm | failure
      return .address size operands.reg address
    | 0xc7 =>
      guard (operands.extension == 0)
      return .move size rm (.imm (← immediate bytes 4))
    | 0xc1 | 0xd3 =>
      let kind ← match operands.extension with
        | 4 => pure ShiftKind.shl
        | 5 => pure .shr
        | _ => failure
      let amount ← if opcode == 0xd3 then pure ShiftAmt.cl else
        (byte bytes).map fun n => ShiftAmt.imm8 (BitVec.ofNat 8 n)
      return .shift kind size rm amount
    | 0xff =>
      guard (operands.extension < 2)
      return .count (operands.extension == 0) size rm
    | _ => failure

def decodeForm (bytes : Array UInt8) (offset : Nat) : Option (Form × Nat) := do
  let (form, stop) ← (parse bytes).run offset
  guard (offset < stop && stop - offset ≤ 15)
  return (form, stop - offset)

def decodeAt (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  (decodeForm bytes offset).map fun (form, length) => ⟨form.operation, length⟩

end Rlp.X86_64
