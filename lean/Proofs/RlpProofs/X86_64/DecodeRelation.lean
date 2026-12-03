import RlpProofs.X86_64.DecodeEffect
import RlpProofs.RISCV64.DecodeWalkCore
import RlpProofs.RISCV64.DecodeReturn

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)

/-- Program points shared by the two straight-line decompositions of the
    recursive decoder. Each architecture has its own linked addresses. -/
inductive DecodePoint where
  | part (block : DecodePart)
  | exit (out : DecodeExit)

def DecodePoint.rvOffset : DecodePoint → Nat
  | .part p => p.offset
  | .exit e => e.offset

def DecodePoint.x86Offset : DecodePoint → Nat
  | .part .tag => 0x4a
  | .part .literalRoot => 0x5b
  | .part .literalLength => 0x60
  | .part .literal => 0x6a
  | .part .byteTag => 0x7c
  | .part .shortBytes => 0x83
  | .part .shortBytesRoot => 0x90
  | .part .shortBytesTrailing => 0x95
  | .part .singletonLength => 0xa2
  | .part .singletonByte => 0xa8
  | .part .bytePayload => 0xbb
  | .part .longBytesTag => 0xc8
  | .part .longBytes => 0xcf
  | .part .listTag => 0xdd
  | .part .shortList => 0xe4
  | .part .shortListRoot => 0xf4
  | .part .shortListTrailing => 0xf9
  | .part .listPayload => 0x106
  | .part .longList => 0x10f
  | .part .widthGuard => 0x11b
  | .part .leadingLengthByte => 0x124
  | .part .lengthStart => 0x132
  | .part .lengthDigit => 0x13d
  | .part .longRoot => 0x14c
  | .part .rootCanonical => 0x154
  | .part .payloadExtent => 0x15e
  | .part .exactExtent => 0x171
  | .part .longTrailing => 0x173
  | .part .longCanonical => 0x17c
  | .part .longKind => 0x186
  | .part .longBytePayload => 0x18b
  | .part .bytesCapacity => 0x18f
  | .part .byteSlot => 0x198
  | .part .byteStores => 0x1a2
  | .part .byteNext => 0x1b9
  | .part .listCapacity => 0x1c1
  | .part .listSlot => 0x1ca
  | .part .listStores => 0x1d4
  | .part .listNext => 0x1e7
  | .part .clearRoot => 0x1f4
  | .part .nextOrClose => 0x1f7
  | .part .parentCheck => 0x200
  | .part .loadParent => 0x206
  | .part .closeParent => 0x214
  | .part .outerCheck => 0x221
  | .part .restoreParent => 0x227
  | .part .publish => 0x23b
  | .exit .ok => 0x247
  | .exit .empty => 0x26c
  | .exit .short => 0x24b
  | .exit .truncated => 0x252
  | .exit .trailing => 0x259
  | .exit .negative => 0x260
  | .exit .nonCanonical => 0x267

def DecodePoint.ofRV : Nat → Option DecodePoint
  | 0x2c => some (.part .tag)
  | 0x40 => some (.part .literalRoot)
  | 0x44 => some (.part .literalLength)
  | 0x4a => some (.part .literal)
  | 0x54 => some (.part .byteTag)
  | 0x5c => some (.part .shortBytes)
  | 0x64 => some (.part .shortBytesRoot)
  | 0x68 => some (.part .shortBytesTrailing)
  | 0x70 => some (.part .singletonLength)
  | 0x76 => some (.part .singletonByte)
  | 0x86 => some (.part .bytePayload)
  | 0x90 => some (.part .longBytesTag)
  | 0x98 => some (.part .longBytes)
  | 0xa0 => some (.part .listTag)
  | 0xa8 => some (.part .shortList)
  | 0xb0 => some (.part .shortListRoot)
  | 0xb4 => some (.part .shortListTrailing)
  | 0xbc => some (.part .listPayload)
  | 0xc2 => some (.part .longList)
  | 0xc8 => some (.part .widthGuard)
  | 0xcc => some (.part .leadingLengthByte)
  | 0xda => some (.part .lengthStart)
  | 0xe0 => some (.part .lengthDigit)
  | 0xf0 => some (.part .longRoot)
  | 0xfa => some (.part .rootCanonical)
  | 0x102 => some (.part .payloadExtent)
  | 0x10c => some (.part .exactExtent)
  | 0x110 => some (.part .longTrailing)
  | 0x114 => some (.part .longCanonical)
  | 0x11c => some (.part .longKind)
  | 0x122 => some (.part .longBytePayload)
  | 0x126 => some (.part .bytesCapacity)
  | 0x12a => some (.part .byteSlot)
  | 0x132 => some (.part .byteStores)
  | 0x144 => some (.part .byteNext)
  | 0x14a => some (.part .listCapacity)
  | 0x14e => some (.part .listSlot)
  | 0x156 => some (.part .listStores)
  | 0x166 => some (.part .listNext)
  | 0x170 => some (.part .clearRoot)
  | 0x172 => some (.part .nextOrClose)
  | 0x176 => some (.part .parentCheck)
  | 0x17c => some (.part .loadParent)
  | 0x186 => some (.part .closeParent)
  | 0x190 => some (.part .outerCheck)
  | 0x196 => some (.part .restoreParent)
  | 0x1a8 => some (.part .publish)
  | 0x1b2 => some (.exit .ok)
  | 0x1b6 => some (.exit .empty)
  | 0x1ba => some (.exit .short)
  | 0x1be => some (.exit .truncated)
  | 0x1c2 => some (.exit .trailing)
  | 0x1c6 => some (.exit .negative)
  | 0x1ca => some (.exit .nonCanonical)
  | _ => none

theorem DecodePoint.ofRV_offset (p : DecodePoint) : ofRV p.rvOffset = some p := by
  cases p with
  | part p => cases p <;> rfl
  | exit e => cases e <;> rfl

theorem DecodePoint.rvOffset_word (p : DecodePoint) : (BitVec.ofNat 64 p.rvOffset).toNat = p.rvOffset := by
  cases p with
  | part p => cases p <;> rfl
  | exit e => cases e <;> rfl

theorem DecodePoint.rv_injective {p q : DecodePoint} (h : BitVec.ofNat 64 p.rvOffset = BitVec.ofNat 64 q.rvOffset) : p = q := by
  have e := congrArg BitVec.toNat h
  simp only [rvOffset_word] at e
  exact Option.some.inj ((ofRV_offset p).symm.trans ((congrArg ofRV e).trans (ofRV_offset q)))

/-- The scratch registers that are live at a decoder block entry. Register
    equality for the loop's immutable arguments and cursors is independent
    of the block. Only the two consecutive extent branches share x86 flags. -/
def decodeLive (x : GPR → Val) (t : Crypto.RISCV64.Reg → Val) (cf : Bool) : DecodePoint → Prop
  | .part .byteTag => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .shortBytes => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .shortBytesRoot => x .r14 = t 30
  | .part .shortBytesTrailing => x .r14 = t 30
  | .part .singletonLength => x .r14 = t 30
  | .part .singletonByte => x .r14 = t 30
  | .part .bytePayload => x .r14 = t 30
  | .part .longBytesTag => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .longBytes => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .listTag => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .shortList => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .shortListRoot => x .r14 = t 30
  | .part .shortListTrailing => x .r14 = t 30
  | .part .listPayload => x .r14 = t 30
  | .part .longList => x .rax = t 29 ∧ Value.trunc .d (x .rax) = x .rax
  | .part .widthGuard => Value.trunc .d (x .rsi) = x .rsi ∧ x .r15 = t 31
  | .part .leadingLengthByte => Value.trunc .d (x .rsi) = x .rsi ∧ x .r15 = t 31
  | .part .lengthStart => Value.trunc .d (x .rsi) = x .rsi ∧ x .r15 = t 31 ∧ x .rdi = t 17 + 1#64 ∧ x .rdx + x .rdi = t 10
  | .part .lengthDigit => x .rax = t 29 ∧ Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .r15 = t 31 ∧ x .r8 = t 10 ∧ x .rdi = t 17 + 1#64
  | .part .longRoot => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .r15 = t 31 ∧ x .rdi = t 17 + 1#64
  | .part .rootCanonical => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .r15 = t 31 ∧ x .rdi = t 13
  | .part .payloadExtent => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .r15 = t 31 ∧ x .rdi = t 13
  | .part .exactExtent => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .rdi = t 13 ∧ (!cf) = decide (t 30 = t 10)
  | .part .longTrailing => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .rdi = t 13
  | .part .longCanonical => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .rdi = t 13
  | .part .longKind => Value.trunc .d (x .rsi) = x .rsi ∧ x .r14 = t 30 ∧ x .rdi = t 13
  | .part .longBytePayload => x .r14 = t 30 ∧ x .rdi = t 13
  | .part .bytesCapacity => x .r14 = t 30 ∧ x .rdi = t 13 ∧ x .r8 = t 10
  | .part .byteSlot => x .r14 = t 30 ∧ x .rdi = t 13 ∧ x .r8 = t 10
  | .part .byteStores => x .rax = t 29 ∧ x .r14 = t 30 ∧ x .rdi = t 13 ∧ x .r8 = t 10 ∧ t 31 = 1#64
  | .part .byteNext => x .r8 = t 10
  | .part .listCapacity => x .r14 = t 30 ∧ x .rdi = t 13
  | .part .listSlot => x .r14 = t 30 ∧ x .rdi = t 13
  | .part .listStores => x .rax = t 29 ∧ x .r14 = t 30 ∧ x .rdi = t 13 ∧ t 31 = 2#64
  | .part .listNext => x .r14 = t 30 ∧ x .rdi = t 13
  | .part .closeParent => x .rax = t 29 ∧ x .r8 = t 31
  | _ => True

structure DecodeFixed (x : GPR → Val) (t : Crypto.RISCV64.Reg → Val) : Prop where
  endPos : x .rbx = t 5#5
  parent : x .rbp = t 6#5
  root : x .r12 = t 7#5
  wire : x .rdx = t 12#5
  table : x .r9 = t 14#5
  capacity : x .r10 = t 15#5
  count : x .r11 = t 16#5
  pos : x .rcx = t 17#5
  remaining : x .r13 = t 28#5
  kind : x .rsi = t 11#5

/-- Only the byte values are transferred between machines. The permissions
    and six saved stack words remain properties of the actual x86 execution. -/
structure DecodeRelated (p : DecodePoint) (base : Val) (s : Cpu) (t : Crypto.RISCV64.CPU) : Prop where
  atX86 : s.rip = base + BitVec.ofNat 64 p.x86Offset
  atRV : t.pc = BitVec.ofNat 64 p.rvOffset
  memory : decodeBytes s.mem = t.mem
  fixed : DecodeFixed s.regs.get t.reg
  live : decodeLive s.regs.get t.reg s.flags.cf p

end Rlp.X86_64
