import RlpProofs.RISCV64.DecodeParts
import RlpModels.X86_64.Execution

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

/-- Offset and bytes consumed by a decoded x86 instruction, with its
    operands as actually fetched from the executable image. -/
structure DecodeRow where
  offset : Nat
  width : Nat
  form : Form

def decoderBlock : DecodePart → List DecodeRow
  | .tag =>
    [⟨0x4a, 3, .move .q (.reg .r13) (.reg .rbx)⟩,
     ⟨0x4d, 3, .binary .sub .q (.reg .r13) (.reg .rcx)⟩,
     ⟨0x50, 4, .zeroByte .d .rax (.mem { base := some .rdx, index := some .rcx })⟩,
     ⟨0x54, 5, .binary .cmp .d (.reg .rax) (.imm 0x80)⟩,
     ⟨0x59, 2, .branch .ae 0x21⟩]
  | .literalRoot =>
    [⟨0x5b, 3, .binary .test .q (.reg .r12) (.reg .r12)⟩,
     ⟨0x5e, 2, .branch .e 0xa⟩]
  | .literalLength =>
    [⟨0x60, 4, .binary .cmp .q (.reg .r13) (.imm 0x1)⟩,
     ⟨0x64, 6, .branch .ne 0x1f6⟩]
  | .literal =>
    [⟨0x6a, 6, .move .d (.reg .r14) (.imm 0x1)⟩,
     ⟨0x70, 3, .move .q (.reg .rdi) (.reg .rcx)⟩,
     ⟨0x73, 4, .address .q .r8 { base := some .rcx, disp := 0x1 }⟩,
     ⟨0x77, 5, .jump 0x113⟩]
  | .byteTag =>
    [⟨0x7c, 5, .binary .cmp .d (.reg .rax) (.imm 0xb7)⟩,
     ⟨0x81, 2, .branch .a 0x45⟩]
  | .shortBytes =>
    [⟨0x83, 4, .address .q .r14 { base := some .rax, disp := (-0x80) }⟩,
     ⟨0x87, 3, .binary .cmp .q (.reg .r14) (.reg .r13)⟩,
     ⟨0x8a, 6, .branch .ae 0x1c2⟩]
  | .shortBytesRoot =>
    [⟨0x90, 3, .binary .test .q (.reg .r12) (.reg .r12)⟩,
     ⟨0x93, 2, .branch .e 0xd⟩]
  | .shortBytesTrailing =>
    [⟨0x95, 4, .address .q .r15 { base := some .r14, disp := 0x1 }⟩,
     ⟨0x99, 3, .binary .cmp .q (.reg .r15) (.reg .r13)⟩,
     ⟨0x9c, 6, .branch .b 0x1b7⟩]
  | .singletonLength =>
    [⟨0xa2, 4, .binary .cmp .q (.reg .r14) (.imm 0x1)⟩,
     ⟨0xa6, 2, .branch .ne 0x13⟩]
  | .singletonByte =>
    [⟨0xa8, 6, .zeroByte .d .r15 (.mem { base := some .rdx, index := some .rcx, disp := 0x1 })⟩,
     ⟨0xae, 7, .binary .cmp .d (.reg .r15) (.imm 0x80)⟩,
     ⟨0xb5, 6, .branch .b 0x1ac⟩]
  | .bytePayload =>
    [⟨0xbb, 4, .address .q .rdi { base := some .rcx, disp := 0x1 }⟩,
     ⟨0xbf, 4, .address .q .r8 { base := some .rdi, index := some .r14 }⟩,
     ⟨0xc3, 5, .jump 0xc7⟩]
  | .longBytesTag =>
    [⟨0xc8, 5, .binary .cmp .d (.reg .rax) (.imm 0xbf)⟩,
     ⟨0xcd, 2, .branch .a 0xe⟩]
  | .longBytes =>
    [⟨0xcf, 7, .address .q .r15 { base := some .rax, disp := (-0xb7) }⟩,
     ⟨0xd6, 5, .move .d (.reg .rsi) (.imm 0x1)⟩,
     ⟨0xdb, 2, .jump 0x3e⟩]
  | .listTag =>
    [⟨0xdd, 5, .binary .cmp .d (.reg .rax) (.imm 0xf7)⟩,
     ⟨0xe2, 2, .branch .a 0x2b⟩]
  | .shortList =>
    [⟨0xe4, 7, .address .q .r14 { base := some .rax, disp := (-0xc0) }⟩,
     ⟨0xeb, 3, .binary .cmp .q (.reg .r14) (.reg .r13)⟩,
     ⟨0xee, 6, .branch .ae 0x15e⟩]
  | .shortListRoot =>
    [⟨0xf4, 3, .binary .test .q (.reg .r12) (.reg .r12)⟩,
     ⟨0xf7, 2, .branch .e 0xd⟩]
  | .shortListTrailing =>
    [⟨0xf9, 4, .address .q .r15 { base := some .r14, disp := 0x1 }⟩,
     ⟨0xfd, 3, .binary .cmp .q (.reg .r15) (.reg .r13)⟩,
     ⟨0x100, 6, .branch .b 0x153⟩]
  | .listPayload =>
    [⟨0x106, 4, .address .q .rdi { base := some .rcx, disp := 0x1 }⟩,
     ⟨0x10a, 5, .jump 0xb2⟩]
  | .longList =>
    [⟨0x10f, 7, .address .q .r15 { base := some .rax, disp := (-0xf7) }⟩,
     ⟨0x116, 5, .move .d (.reg .rsi) (.imm 0x2)⟩]
  | .widthGuard =>
    [⟨0x11b, 3, .binary .cmp .q (.reg .r15) (.reg .r13)⟩,
     ⟨0x11e, 6, .branch .ae 0x12e⟩]
  | .leadingLengthByte =>
    [⟨0x124, 4, .address .q .rdi { base := some .rcx, disp := 0x1 }⟩,
     ⟨0x128, 4, .binary .cmp .b (.mem { base := some .rdx, index := some .rdi }) (.imm 0x0)⟩,
     ⟨0x12c, 6, .branch .e 0x135⟩]
  | .lengthStart =>
    [⟨0x132, 4, .address .q .r8 { base := some .rdx, index := some .rdi }⟩,
     ⟨0x136, 4, .address .q .rax { base := some .r8, index := some .r15 }⟩,
     ⟨0x13a, 3, .binary .xor .d (.reg .r14) (.reg .r14)⟩]
  | .lengthDigit =>
    [⟨0x13d, 4, .shift .shl .q (.reg .r14) (.imm8 0x08#8)⟩,
     ⟨0x141, 3, .move .b (.reg .r14) (.mem { base := some .r8 })⟩,
     ⟨0x144, 3, .count true .q (.reg .r8)⟩,
     ⟨0x147, 3, .binary .cmp .q (.reg .r8) (.reg .rax)⟩,
     ⟨0x14a, 2, .branch .ne (-0xf#64)⟩]
  | .longRoot =>
    [⟨0x14c, 3, .binary .add .q (.reg .rdi) (.reg .r15)⟩,
     ⟨0x14f, 3, .binary .test .q (.reg .r12) (.reg .r12)⟩,
     ⟨0x152, 2, .branch .e 0xa⟩]
  | .rootCanonical =>
    [⟨0x154, 4, .binary .cmp .q (.reg .r14) (.imm 0x38)⟩,
     ⟨0x158, 6, .branch .b 0x109⟩]
  | .payloadExtent =>
    [⟨0x15e, 3, .move .q (.reg .r8) (.reg .r13)⟩,
     ⟨0x161, 4, .binary .sub .q (.reg .r8) (.imm 0x1)⟩,
     ⟨0x165, 3, .binary .sub .q (.reg .r8) (.reg .r15)⟩,
     ⟨0x168, 3, .binary .cmp .q (.reg .r14) (.reg .r8)⟩,
     ⟨0x16b, 6, .branch .a 0xe1⟩]
  | .exactExtent =>
    [⟨0x171, 2, .branch .ae 0x9⟩]
  | .longTrailing =>
    [⟨0x173, 3, .binary .test .q (.reg .r12) (.reg .r12)⟩,
     ⟨0x176, 6, .branch .ne 0xdd⟩]
  | .longCanonical =>
    [⟨0x17c, 4, .binary .cmp .q (.reg .r14) (.imm 0x38)⟩,
     ⟨0x180, 6, .branch .b 0xe1⟩]
  | .longKind =>
    [⟨0x186, 3, .binary .cmp .d (.reg .rsi) (.imm 0x2)⟩,
     ⟨0x189, 2, .branch .e 0x36⟩]
  | .longBytePayload =>
    [⟨0x18b, 4, .address .q .r8 { base := some .rdi, index := some .r14 }⟩]
  | .bytesCapacity =>
    [⟨0x18f, 3, .binary .cmp .q (.reg .r11) (.reg .r10)⟩,
     ⟨0x192, 6, .branch .ae 0xb3⟩]
  | .byteSlot =>
    [⟨0x198, 3, .move .q (.reg .rax) (.reg .r11)⟩,
     ⟨0x19b, 4, .shift .shl .q (.reg .rax) (.imm8 0x05#8)⟩,
     ⟨0x19f, 3, .binary .add .q (.reg .rax) (.reg .r9)⟩]
  | .byteStores =>
    [⟨0x1a2, 7, .move .q (.mem { base := some .rax }) (.imm 0x1)⟩,
     ⟨0x1a9, 4, .move .q (.mem { base := some .rax, disp := 0x8 }) (.reg .rdi)⟩,
     ⟨0x1ad, 4, .move .q (.mem { base := some .rax, disp := 0x10 }) (.reg .r14)⟩,
     ⟨0x1b1, 8, .move .q (.mem { base := some .rax, disp := 0x18 }) (.imm 0x1)⟩]
  | .byteNext =>
    [⟨0x1b9, 3, .count true .q (.reg .r11)⟩,
     ⟨0x1bc, 3, .move .q (.reg .rcx) (.reg .r8)⟩,
     ⟨0x1bf, 2, .jump 0x33⟩]
  | .listCapacity =>
    [⟨0x1c1, 3, .binary .cmp .q (.reg .r11) (.reg .r10)⟩,
     ⟨0x1c4, 6, .branch .ae 0x81⟩]
  | .listSlot =>
    [⟨0x1ca, 3, .move .q (.reg .rax) (.reg .r11)⟩,
     ⟨0x1cd, 4, .shift .shl .q (.reg .rax) (.imm8 0x05#8)⟩,
     ⟨0x1d1, 3, .binary .add .q (.reg .rax) (.reg .r9)⟩]
  | .listStores =>
    [⟨0x1d4, 7, .move .q (.mem { base := some .rax }) (.imm 0x2)⟩,
     ⟨0x1db, 4, .move .q (.mem { base := some .rax, disp := 0x8 }) (.reg .rdi)⟩,
     ⟨0x1df, 4, .move .q (.mem { base := some .rax, disp := 0x10 }) (.reg .r14)⟩,
     ⟨0x1e3, 4, .move .q (.mem { base := some .rax, disp := 0x18 }) (.reg .rbp)⟩]
  | .listNext =>
    [⟨0x1e7, 3, .move .q (.reg .rbp) (.reg .r11)⟩,
     ⟨0x1ea, 3, .count true .q (.reg .r11)⟩,
     ⟨0x1ed, 3, .move .q (.reg .rcx) (.reg .rdi)⟩,
     ⟨0x1f0, 4, .address .q .rbx { base := some .rdi, index := some .r14 }⟩]
  | .clearRoot =>
    [⟨0x1f4, 3, .binary .xor .d (.reg .r12) (.reg .r12)⟩]
  | .nextOrClose =>
    [⟨0x1f7, 3, .binary .cmp .q (.reg .rcx) (.reg .rbx)⟩,
     ⟨0x1fa, 6, .branch .ne (-0x1b6#64)⟩]
  | .parentCheck =>
    [⟨0x200, 4, .binary .cmp .q (.reg .rbp) (.imm (-0x1#64))⟩,
     ⟨0x204, 2, .branch .e 0x35⟩]
  | .loadParent =>
    [⟨0x206, 3, .move .q (.reg .rax) (.reg .rbp)⟩,
     ⟨0x209, 4, .shift .shl .q (.reg .rax) (.imm8 0x05#8)⟩,
     ⟨0x20d, 3, .binary .add .q (.reg .rax) (.reg .r9)⟩,
     ⟨0x210, 4, .move .q (.reg .r8) (.mem { base := some .rax, disp := 0x18 })⟩]
  | .closeParent =>
    [⟨0x214, 3, .move .q (.reg .r15) (.reg .r11)⟩,
     ⟨0x217, 3, .binary .sub .q (.reg .r15) (.reg .rbp)⟩,
     ⟨0x21a, 4, .move .q (.mem { base := some .rax, disp := 0x18 }) (.reg .r15)⟩,
     ⟨0x21e, 3, .move .q (.reg .rbp) (.reg .r8)⟩]
  | .outerCheck =>
    [⟨0x221, 4, .binary .cmp .q (.reg .rbp) (.imm (-0x1#64))⟩,
     ⟨0x225, 2, .branch .e 0x14⟩]
  | .restoreParent =>
    [⟨0x227, 3, .move .q (.reg .rax) (.reg .rbp)⟩,
     ⟨0x22a, 4, .shift .shl .q (.reg .rax) (.imm8 0x05#8)⟩,
     ⟨0x22e, 3, .binary .add .q (.reg .rax) (.reg .r9)⟩,
     ⟨0x231, 4, .move .q (.reg .rbx) (.mem { base := some .rax, disp := 0x8 })⟩,
     ⟨0x235, 4, .binary .add .q (.reg .rbx) (.mem { base := some .rax, disp := 0x10 })⟩,
     ⟨0x239, 2, .jump (-0x44#64)⟩]
  | .publish =>
    [⟨0x23b, 8, .move .q (.mem { base := some .r9, disp := (-0x10) }) (.imm 0x18)⟩,
     ⟨0x243, 4, .move .q (.mem { base := some .r9, disp := (-0x8) }) (.reg .r11)⟩]

def DecodeRow.checked (row : DecodeRow) : Bool :=
  decide (imageDecode row.offset = some (row.form, row.width)) &&
  match row.form with
  | .ret | .call _ => false
  | .jump disp | .branch _ disp =>
    decide ((BitVec.ofNat 64 (row.offset + row.width) + disp).toNat < image.size)
  | _ => true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem decoder_block_checked (p : DecodePart) :
    (decoderBlock p).all DecodeRow.checked = true := by
  cases p <;> decide +kernel

end Rlp.X86_64
