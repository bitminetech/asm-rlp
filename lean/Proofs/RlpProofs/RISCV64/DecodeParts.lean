import RlpProofs.RISCV64.DecodeBlock

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Instruction)

/-- Basic blocks of the RISC-V decoding loop, from the first tag through
publication of the completed table. Each row is checked against the linked
instruction image, including precise compressed instruction widths. -/
inductive DecodePart where
  | tag
  | literalRoot
  | literalLength
  | literal
  | byteTag
  | shortBytes
  | shortBytesRoot
  | shortBytesTrailing
  | singletonLength
  | singletonByte
  | bytePayload
  | longBytesTag
  | longBytes
  | listTag
  | shortList
  | shortListRoot
  | shortListTrailing
  | listPayload
  | longList
  | widthGuard
  | leadingLengthByte
  | lengthStart
  | lengthDigit
  | longRoot
  | rootCanonical
  | payloadExtent
  | exactExtent
  | longTrailing
  | longCanonical
  | longKind
  | longBytePayload
  | bytesCapacity
  | byteSlot
  | byteStores
  | byteNext
  | listCapacity
  | listSlot
  | listStores
  | listNext
  | clearRoot
  | nextOrClose
  | parentCheck
  | loadParent
  | closeParent
  | outerCheck
  | restoreParent
  | publish

def DecodePart.offset : DecodePart → Nat
  | .tag => 0x2c
  | .literalRoot => 0x40
  | .literalLength => 0x44
  | .literal => 0x4a
  | .byteTag => 0x54
  | .shortBytes => 0x5c
  | .shortBytesRoot => 0x64
  | .shortBytesTrailing => 0x68
  | .singletonLength => 0x70
  | .singletonByte => 0x76
  | .bytePayload => 0x86
  | .longBytesTag => 0x90
  | .longBytes => 0x98
  | .listTag => 0xa0
  | .shortList => 0xa8
  | .shortListRoot => 0xb0
  | .shortListTrailing => 0xb4
  | .listPayload => 0xbc
  | .longList => 0xc2
  | .widthGuard => 0xc8
  | .leadingLengthByte => 0xcc
  | .lengthStart => 0xda
  | .lengthDigit => 0xe0
  | .longRoot => 0xf0
  | .rootCanonical => 0xfa
  | .payloadExtent => 0x102
  | .exactExtent => 0x10c
  | .longTrailing => 0x110
  | .longCanonical => 0x114
  | .longKind => 0x11c
  | .longBytePayload => 0x122
  | .bytesCapacity => 0x126
  | .byteSlot => 0x12a
  | .byteStores => 0x132
  | .byteNext => 0x144
  | .listCapacity => 0x14a
  | .listSlot => 0x14e
  | .listStores => 0x156
  | .listNext => 0x166
  | .clearRoot => 0x170
  | .nextOrClose => 0x172
  | .parentCheck => 0x176
  | .loadParent => 0x17c
  | .closeParent => 0x186
  | .outerCheck => 0x190
  | .restoreParent => 0x196
  | .publish => 0x1a8

def DecodePart.instructions : DecodePart → List DecodeBlock.WordOp
  | .tag => [.sub 28 5 17, .scalar ⟨.add 29 12 17,4⟩, .scalar ⟨.load .byte 29 29 0x0,4⟩, .scalar ⟨.addi 30 0 0x80,4⟩, .scalar ⟨.branch .geu 29 30 0x18,4⟩]
  | .literalRoot => [.scalar ⟨.branch .eq 7 0 0xa,4⟩]
  | .literalLength => [.scalar ⟨.addi 30 0 0x1,2⟩, .scalar ⟨.branch .ne 28 30 0x180,4⟩]
  | .literal => [.scalar ⟨.addi 30 0 0x1,2⟩, .scalar ⟨.add 13 0 17,2⟩, .scalar ⟨.addi 10 17 0x1,4⟩, .scalar ⟨.jump 0xd4,2⟩]
  | .byteTag => [.scalar ⟨.addi 30 0 0xb7,4⟩, .scalar ⟨.branch .ltu 30 29 0x38,4⟩]
  | .shortBytes => [.scalar ⟨.addi 30 29 (-0x80#64),4⟩, .scalar ⟨.branch .geu 30 28 0x15e,4⟩]
  | .shortBytesRoot => [.scalar ⟨.branch .eq 7 0 0xc,4⟩]
  | .shortBytesTrailing => [.scalar ⟨.addi 31 30 0x1,4⟩, .scalar ⟨.branch .ltu 31 28 0x156,4⟩]
  | .singletonLength => [.scalar ⟨.addi 31 0 0x1,2⟩, .scalar ⟨.branch .ne 30 31 0x14,4⟩]
  | .singletonByte => [.scalar ⟨.add 31 12 17,4⟩, .scalar ⟨.load .byte 31 31 0x1,4⟩, .scalar ⟨.addi 13 0 0x80,4⟩, .scalar ⟨.branch .ltu 31 13 0x148,4⟩]
  | .bytePayload => [.scalar ⟨.addi 13 17 0x1,4⟩, .scalar ⟨.add 10 13 30,4⟩, .scalar ⟨.jump 0x98,2⟩]
  | .longBytesTag => [.scalar ⟨.addi 30 0 0xbf,4⟩, .scalar ⟨.branch .ltu 30 29 0xc,4⟩]
  | .longBytes => [.scalar ⟨.addi 31 29 (-0xb7#64),4⟩, .scalar ⟨.addi 11 0 0x1,2⟩, .scalar ⟨.jump 0x2a,2⟩]
  | .listTag => [.scalar ⟨.addi 30 0 0xf7,4⟩, .scalar ⟨.branch .ltu 30 29 0x1e,4⟩]
  | .shortList => [.scalar ⟨.addi 30 29 (-0xc0#64),4⟩, .scalar ⟨.branch .geu 30 28 0x112,4⟩]
  | .shortListRoot => [.scalar ⟨.branch .eq 7 0 0xc,4⟩]
  | .shortListTrailing => [.scalar ⟨.addi 31 30 0x1,4⟩, .scalar ⟨.branch .ltu 31 28 0x10a,4⟩]
  | .listPayload => [.scalar ⟨.addi 13 17 0x1,4⟩, .scalar ⟨.jump 0x8a,2⟩]
  | .longList => [.scalar ⟨.addi 31 29 (-0xf7#64),4⟩, .scalar ⟨.addi 11 0 0x2,2⟩]
  | .widthGuard => [.scalar ⟨.branch .geu 31 28 0xf6,4⟩]
  | .leadingLengthByte => [.scalar ⟨.add 10 12 17,4⟩, .scalar ⟨.addi 10 10 0x1,2⟩, .scalar ⟨.load .byte 30 10 0x0,4⟩, .scalar ⟨.branch .eq 30 0 0xf4,4⟩]
  | .lengthStart => [.scalar ⟨.add 29 10 31,4⟩, .scalar ⟨.addi 30 0 0x0,2⟩]
  | .lengthDigit => [.scalar ⟨.slli 30 30 0x8,2⟩, .scalar ⟨.load .byte 13 10 0x0,4⟩, .scalar ⟨.or 30 30 13,4⟩, .scalar ⟨.addi 10 10 0x1,2⟩, .scalar ⟨.branch .ne 10 29 (-0xc#64),4⟩]
  | .longRoot => [.scalar ⟨.add 13 17 31,4⟩, .scalar ⟨.addi 13 13 0x1,2⟩, .scalar ⟨.branch .eq 7 0 0xc,4⟩]
  | .rootCanonical => [.scalar ⟨.addi 29 0 0x38,4⟩, .scalar ⟨.branch .ltu 30 29 0xcc,4⟩]
  | .payloadExtent => [.sub 10 28 31, .scalar ⟨.addi 10 10 (-0x1#64),2⟩, .scalar ⟨.branch .ltu 10 30 0xb6,4⟩]
  | .exactExtent => [.scalar ⟨.branch .eq 30 10 0x8,4⟩]
  | .longTrailing => [.scalar ⟨.branch .ne 7 0 0xb2,4⟩]
  | .longCanonical => [.scalar ⟨.addi 29 0 0x38,4⟩, .scalar ⟨.branch .ltu 30 29 0xb2,4⟩]
  | .longKind => [.scalar ⟨.addi 29 0 0x2,2⟩, .scalar ⟨.branch .eq 11 29 0x2c,4⟩]
  | .longBytePayload => [.scalar ⟨.add 10 13 30,4⟩]
  | .bytesCapacity => [.scalar ⟨.branch .geu 16 15 0x94,4⟩]
  | .byteSlot => [.scalar ⟨.slli 29 16 0x5,4⟩, .scalar ⟨.add 29 29 14,2⟩, .scalar ⟨.addi 31 0 0x1,2⟩]
  | .byteStores => [.scalar ⟨.store .double 31 29 0x0,4⟩, .scalar ⟨.store .double 13 29 0x8,4⟩, .scalar ⟨.store .double 30 29 0x10,4⟩, .scalar ⟨.addi 31 0 0x1,2⟩, .scalar ⟨.store .double 31 29 0x18,4⟩]
  | .byteNext => [.scalar ⟨.addi 16 16 0x1,2⟩, .scalar ⟨.add 17 0 10,2⟩, .scalar ⟨.jump 0x28,2⟩]
  | .listCapacity => [.scalar ⟨.branch .geu 16 15 0x70,4⟩]
  | .listSlot => [.scalar ⟨.slli 29 16 0x5,4⟩, .scalar ⟨.add 29 29 14,2⟩, .scalar ⟨.addi 31 0 0x2,2⟩]
  | .listStores => [.scalar ⟨.store .double 31 29 0x0,4⟩, .scalar ⟨.store .double 13 29 0x8,4⟩, .scalar ⟨.store .double 30 29 0x10,4⟩, .scalar ⟨.store .double 6 29 0x18,4⟩]
  | .listNext => [.scalar ⟨.add 6 0 16,2⟩, .scalar ⟨.addi 16 16 0x1,2⟩, .scalar ⟨.add 17 0 13,2⟩, .scalar ⟨.add 5 13 30,4⟩]
  | .clearRoot => [.scalar ⟨.addi 7 0 0x0,2⟩]
  | .nextOrClose => [.scalar ⟨.branch .ne 17 5 (-0x146#64),4⟩]
  | .parentCheck => [.scalar ⟨.addi 29 0 (-0x1#64),2⟩, .scalar ⟨.branch .eq 6 29 0x30,4⟩]
  | .loadParent => [.scalar ⟨.slli 29 6 0x5,4⟩, .scalar ⟨.add 29 29 14,2⟩, .scalar ⟨.load .double 31 29 0x18,4⟩]
  | .closeParent => [.sub 30 16 6, .scalar ⟨.store .double 30 29 0x18,4⟩, .scalar ⟨.add 6 0 31,2⟩]
  | .outerCheck => [.scalar ⟨.addi 29 0 (-0x1#64),2⟩, .scalar ⟨.branch .eq 6 29 0x16,4⟩]
  | .restoreParent => [.scalar ⟨.slli 29 6 0x5,4⟩, .scalar ⟨.add 29 29 14,2⟩, .scalar ⟨.load .double 5 29 0x8,4⟩, .scalar ⟨.load .double 30 29 0x10,4⟩, .scalar ⟨.add 5 5 30,2⟩, .scalar ⟨.jump (-0x34#64),2⟩]
  | .publish => [.scalar ⟨.addi 29 0 0x18,2⟩, .scalar ⟨.store .double 29 14 (-0x10#64),4⟩, .scalar ⟨.store .double 16 14 (-0x8#64),4⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem DecodePart.sites (part : DecodePart) :
    ∀ row ∈ DecodeBlock.sites part.offset part.instructions, Routine.decode.opAt row.1 = some row.2 := by
  have all : (DecodeBlock.sites part.offset part.instructions).all
      (fun row => decide (Routine.decode.opAt row.1 = some row.2)) = true := by
    cases part <;> decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp all row member)

theorem DecodePart.control (part : DecodePart) {base : Addr} (s : CPU)
    (pc : s.pc = Routine.decode.address base + BitVec.ofNat 64 part.offset) :
    let rows := DecodeBlock.sites part.offset part.instructions
    ControlPath .decode base s (positionRows s rows) (applySites s rows) :=
  DecodeBlock.control _ _ _ pc part.sites (by cases part <;> decide)

end Rlp.RISCV64
