import RlpProofs.X86_64.DecodeUpdates
import RlpProofs.X86_64.DecodeFlags

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

structure DecodeMark where
  delta : Nat
  width : Nat
  accesses : List Access

structure DecodeEffect where
  next : Val
  mem : Mem
  changed : List (GPR × Val)
  events : List DecodeMark
  below : Option Bool

def DecodeMark.event (mark : DecodeMark) (s : Cpu) :=
  stackEvent (s.regs.get .rsp) (traceMark s.rip mark.delta mark.width mark.accesses)

def decodeRegValue (s : Cpu) (q : GPR) : List (GPR × Val) → Val
  | [] => s.regs.get q
  | (r,v)::tail => if q = r then v else decodeRegValue s q tail

/-- Register and memory updates and the exact access sequence of each linked
    x86-64 decoder block. Only the consecutive extent branches share a flag. -/
def decoderEffect : DecodePart → Cpu → DecodeEffect
  | .tag, s =>
    let r134a := (s.regs.get .rbx)
    let r134d := (r134a-(s.regs.get .rcx))
    let rax50 := ((s.mem.read ((s.regs.get .rdx)+(s.regs.get .rcx))).zeroExtend 64)
    { next := if (Value.trunc .d 0x80#64) ≤ (Value.trunc .d rax50) then s.rip+0x32#64 else s.rip+0x11#64
      mem := s.mem
      changed := [(.r13,r134d), (.rax,rax50)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,3,[]⟩, ⟨0x6,4,[⟨.read,((s.regs.get .rdx)+(s.regs.get .rcx)),1⟩]⟩, ⟨0xa,5,[]⟩, ⟨0xf,2,[]⟩]
      below := none }
  | .literalRoot, s =>
    { next := if (s.regs.get .r12) = 0 then s.rip+0xf#64 else s.rip+0x5#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,2,[]⟩]
      below := none }
  | .literalLength, s =>
    { next := if (s.regs.get .r13) ≠ 0x1#64 then s.rip+0x200#64 else s.rip+0xa#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,6,[]⟩]
      below := none }
  | .literal, s =>
    let r146a := (Value.trunc .d (Value.trunc .d 0x1#64))
    let rdi70 := (s.regs.get .rcx)
    let r873 := ((s.regs.get .rcx)+0x1#64)
    { next := s.rip+0x125#64
      mem := s.mem
      changed := [(.r14,r146a), (.rdi,rdi70), (.r8,r873)]
      events := [⟨0x0,6,[]⟩, ⟨0x6,3,[]⟩, ⟨0x9,4,[]⟩, ⟨0xd,5,[]⟩]
      below := none }
  | .byteTag, s =>
    { next := if (Value.trunc .d 0xb7#64) < (Value.trunc .d (s.regs.get .rax)) then s.rip+0x4c#64 else s.rip+0x7#64
      mem := s.mem
      changed := []
      events := [⟨0x0,5,[]⟩, ⟨0x5,2,[]⟩]
      below := none }
  | .shortBytes, s =>
    let r1483 := ((s.regs.get .rax)+(-0x80#64))
    { next := if (s.regs.get .r13) ≤ r1483 then s.rip+0x1cf#64 else s.rip+0xd#64
      mem := s.mem
      changed := [(.r14,r1483)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,3,[]⟩, ⟨0x7,6,[]⟩]
      below := none }
  | .shortBytesRoot, s =>
    { next := if (s.regs.get .r12) = 0 then s.rip+0x12#64 else s.rip+0x5#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,2,[]⟩]
      below := none }
  | .shortBytesTrailing, s =>
    let r1595 := ((s.regs.get .r14)+0x1#64)
    { next := if r1595 < (s.regs.get .r13) then s.rip+0x1c4#64 else s.rip+0xd#64
      mem := s.mem
      changed := [(.r15,r1595)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,3,[]⟩, ⟨0x7,6,[]⟩]
      below := none }
  | .singletonLength, s =>
    { next := if (s.regs.get .r14) ≠ 0x1#64 then s.rip+0x19#64 else s.rip+0x6#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,2,[]⟩]
      below := none }
  | .singletonByte, s =>
    let r15a8 := ((s.mem.read (((s.regs.get .rdx)+(s.regs.get .rcx))+0x1#64)).zeroExtend 64)
    { next := if (Value.trunc .d r15a8) < (Value.trunc .d 0x80#64) then s.rip+0x1bf#64 else s.rip+0x13#64
      mem := s.mem
      changed := [(.r15,r15a8)]
      events := [⟨0x0,6,[⟨.read,(((s.regs.get .rdx)+(s.regs.get .rcx))+0x1#64),1⟩]⟩, ⟨0x6,7,[]⟩, ⟨0xd,6,[]⟩]
      below := none }
  | .bytePayload, s =>
    let rdibb := ((s.regs.get .rcx)+0x1#64)
    let r8bf := (rdibb+(s.regs.get .r14))
    { next := s.rip+0xd4#64
      mem := s.mem
      changed := [(.rdi,rdibb), (.r8,r8bf)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,4,[]⟩, ⟨0x8,5,[]⟩]
      below := none }
  | .longBytesTag, s =>
    { next := if (Value.trunc .d 0xbf#64) < (Value.trunc .d (s.regs.get .rax)) then s.rip+0x15#64 else s.rip+0x7#64
      mem := s.mem
      changed := []
      events := [⟨0x0,5,[]⟩, ⟨0x5,2,[]⟩]
      below := none }
  | .longBytes, s =>
    let r15cf := ((s.regs.get .rax)+(-0xb7#64))
    let rsid6 := (Value.trunc .d (Value.trunc .d 0x1#64))
    { next := s.rip+0x4c#64
      mem := s.mem
      changed := [(.r15,r15cf), (.rsi,rsid6)]
      events := [⟨0x0,7,[]⟩, ⟨0x7,5,[]⟩, ⟨0xc,2,[]⟩]
      below := none }
  | .listTag, s =>
    { next := if (Value.trunc .d 0xf7#64) < (Value.trunc .d (s.regs.get .rax)) then s.rip+0x32#64 else s.rip+0x7#64
      mem := s.mem
      changed := []
      events := [⟨0x0,5,[]⟩, ⟨0x5,2,[]⟩]
      below := none }
  | .shortList, s =>
    let r14e4 := ((s.regs.get .rax)+(-0xc0#64))
    { next := if (s.regs.get .r13) ≤ r14e4 then s.rip+0x16e#64 else s.rip+0x10#64
      mem := s.mem
      changed := [(.r14,r14e4)]
      events := [⟨0x0,7,[]⟩, ⟨0x7,3,[]⟩, ⟨0xa,6,[]⟩]
      below := none }
  | .shortListRoot, s =>
    { next := if (s.regs.get .r12) = 0 then s.rip+0x12#64 else s.rip+0x5#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,2,[]⟩]
      below := none }
  | .shortListTrailing, s =>
    let r15f9 := ((s.regs.get .r14)+0x1#64)
    { next := if r15f9 < (s.regs.get .r13) then s.rip+0x160#64 else s.rip+0xd#64
      mem := s.mem
      changed := [(.r15,r15f9)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,3,[]⟩, ⟨0x7,6,[]⟩]
      below := none }
  | .listPayload, s =>
    let rdi106 := ((s.regs.get .rcx)+0x1#64)
    { next := s.rip+0xbb#64
      mem := s.mem
      changed := [(.rdi,rdi106)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,5,[]⟩]
      below := none }
  | .longList, s =>
    let r1510f := ((s.regs.get .rax)+(-0xf7#64))
    let rsi116 := (Value.trunc .d (Value.trunc .d 0x2#64))
    { next := s.rip+0xc#64
      mem := s.mem
      changed := [(.r15,r1510f), (.rsi,rsi116)]
      events := [⟨0x0,7,[]⟩, ⟨0x7,5,[]⟩]
      below := none }
  | .widthGuard, s =>
    { next := if (s.regs.get .r13) ≤ (s.regs.get .r15) then s.rip+0x137#64 else s.rip+0x9#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,6,[]⟩]
      below := none }
  | .leadingLengthByte, s =>
    let rdi124 := ((s.regs.get .rcx)+0x1#64)
    { next := if ((s.mem.read ((s.regs.get .rdx)+rdi124)).zeroExtend 64) = (Value.trunc .b 0x0#64) then s.rip+0x143#64 else s.rip+0xe#64
      mem := s.mem
      changed := [(.rdi,rdi124)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,4,[⟨.read,((s.regs.get .rdx)+rdi124),1⟩]⟩, ⟨0x8,6,[]⟩]
      below := none }
  | .lengthStart, s =>
    let r8132 := ((s.regs.get .rdx)+(s.regs.get .rdi))
    let rax136 := (r8132+(s.regs.get .r15))
    let r1413a := 0#64
    { next := s.rip+0xb#64
      mem := s.mem
      changed := [(.r8,r8132), (.rax,rax136), (.r14,r1413a)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,4,[]⟩, ⟨0x8,3,[]⟩]
      below := none }
  | .lengthDigit, s =>
    let r1413d := ((s.regs.get .r14) <<< 8)
    let r14141 := (Value.writeView .b r1413d ((s.mem.read (s.regs.get .r8)).zeroExtend 64))
    let r8144 := ((s.regs.get .r8)+1#64)
    { next := if r8144 ≠ (s.regs.get .rax) then s.rip+0x0#64 else s.rip+0xf#64
      mem := s.mem
      changed := [(.r14,r14141), (.r8,r8144)]
      events := [⟨0x0,4,[]⟩, ⟨0x4,3,[⟨.read,(s.regs.get .r8),1⟩]⟩, ⟨0x7,3,[]⟩, ⟨0xa,3,[]⟩, ⟨0xd,2,[]⟩]
      below := none }
  | .longRoot, s =>
    let rdi14c := ((s.regs.get .rdi)+(s.regs.get .r15))
    { next := if (s.regs.get .r12) = 0 then s.rip+0x12#64 else s.rip+0x8#64
      mem := s.mem
      changed := [(.rdi,rdi14c)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,3,[]⟩, ⟨0x6,2,[]⟩]
      below := none }
  | .rootCanonical, s =>
    { next := if (s.regs.get .r14) < 0x38#64 then s.rip+0x113#64 else s.rip+0xa#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,6,[]⟩]
      below := none }
  | .payloadExtent, s =>
    let r815e := (s.regs.get .r13)
    let r8161 := (r815e-0x1#64)
    let r8165 := (r8161-(s.regs.get .r15))
    { next := if r8165 < (s.regs.get .r14) then s.rip+0xf4#64 else s.rip+0x13#64
      mem := s.mem
      changed := [(.r8,r8165)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,4,[]⟩, ⟨0x7,3,[]⟩, ⟨0xa,3,[]⟩, ⟨0xd,6,[]⟩]
      below := some (decide ((s.regs.get .r14) < r8165)) }
  | .exactExtent, s =>
    { next := if Cc.ae.eval s.flags = true then s.rip+0xb#64 else s.rip+0x2#64
      mem := s.mem
      changed := []
      events := [⟨0x0,2,[]⟩]
      below := none }
  | .longTrailing, s =>
    { next := if (s.regs.get .r12) ≠ 0 then s.rip+0xe6#64 else s.rip+0x9#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,6,[]⟩]
      below := none }
  | .longCanonical, s =>
    { next := if (s.regs.get .r14) < 0x38#64 then s.rip+0xeb#64 else s.rip+0xa#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,6,[]⟩]
      below := none }
  | .longKind, s =>
    { next := if (Value.trunc .d (s.regs.get .rsi)) = (Value.trunc .d 0x2#64) then s.rip+0x3b#64 else s.rip+0x5#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,2,[]⟩]
      below := none }
  | .longBytePayload, s =>
    let r818b := ((s.regs.get .rdi)+(s.regs.get .r14))
    { next := s.rip+0x4#64
      mem := s.mem
      changed := [(.r8,r818b)]
      events := [⟨0x0,4,[]⟩]
      below := none }
  | .bytesCapacity, s =>
    { next := if (s.regs.get .r10) ≤ (s.regs.get .r11) then s.rip+0xbc#64 else s.rip+0x9#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,6,[]⟩]
      below := none }
  | .byteSlot, s =>
    let rax198 := (s.regs.get .r11)
    let rax19b := (rax198 <<< 5)
    let rax19f := (rax19b+(s.regs.get .r9))
    { next := s.rip+0xa#64
      mem := s.mem
      changed := [(.rax,rax19f)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,4,[]⟩, ⟨0x7,3,[]⟩]
      below := none }
  | .byteStores, s =>
    let mem1a2 := s.mem.writeSize .q (s.regs.get .rax) 0x1#64
    let mem1a9 := mem1a2.writeSize .q ((s.regs.get .rax)+0x8#64) (s.regs.get .rdi)
    let mem1ad := mem1a9.writeSize .q ((s.regs.get .rax)+0x10#64) (s.regs.get .r14)
    let mem1b1 := mem1ad.writeSize .q ((s.regs.get .rax)+0x18#64) 0x1#64
    { next := s.rip+0x17#64
      mem := mem1b1
      changed := []
      events := [⟨0x0,7,[⟨.write,(s.regs.get .rax),8⟩]⟩, ⟨0x7,4,[⟨.write,((s.regs.get .rax)+0x8#64),8⟩]⟩, ⟨0xb,4,[⟨.write,((s.regs.get .rax)+0x10#64),8⟩]⟩, ⟨0xf,8,[⟨.write,((s.regs.get .rax)+0x18#64),8⟩]⟩]
      below := none }
  | .byteNext, s =>
    let r111b9 := ((s.regs.get .r11)+1#64)
    let rcx1bc := (s.regs.get .r8)
    { next := s.rip+0x3b#64
      mem := s.mem
      changed := [(.r11,r111b9), (.rcx,rcx1bc)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,3,[]⟩, ⟨0x6,2,[]⟩]
      below := none }
  | .listCapacity, s =>
    { next := if (s.regs.get .r10) ≤ (s.regs.get .r11) then s.rip+0x8a#64 else s.rip+0x9#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,6,[]⟩]
      below := none }
  | .listSlot, s =>
    let rax1ca := (s.regs.get .r11)
    let rax1cd := (rax1ca <<< 5)
    let rax1d1 := (rax1cd+(s.regs.get .r9))
    { next := s.rip+0xa#64
      mem := s.mem
      changed := [(.rax,rax1d1)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,4,[]⟩, ⟨0x7,3,[]⟩]
      below := none }
  | .listStores, s =>
    let mem1d4 := s.mem.writeSize .q (s.regs.get .rax) 0x2#64
    let mem1db := mem1d4.writeSize .q ((s.regs.get .rax)+0x8#64) (s.regs.get .rdi)
    let mem1df := mem1db.writeSize .q ((s.regs.get .rax)+0x10#64) (s.regs.get .r14)
    let mem1e3 := mem1df.writeSize .q ((s.regs.get .rax)+0x18#64) (s.regs.get .rbp)
    { next := s.rip+0x13#64
      mem := mem1e3
      changed := []
      events := [⟨0x0,7,[⟨.write,(s.regs.get .rax),8⟩]⟩, ⟨0x7,4,[⟨.write,((s.regs.get .rax)+0x8#64),8⟩]⟩, ⟨0xb,4,[⟨.write,((s.regs.get .rax)+0x10#64),8⟩]⟩, ⟨0xf,4,[⟨.write,((s.regs.get .rax)+0x18#64),8⟩]⟩]
      below := none }
  | .listNext, s =>
    let rbp1e7 := (s.regs.get .r11)
    let r111ea := ((s.regs.get .r11)+1#64)
    let rcx1ed := (s.regs.get .rdi)
    let rbx1f0 := ((s.regs.get .rdi)+(s.regs.get .r14))
    { next := s.rip+0xd#64
      mem := s.mem
      changed := [(.rbp,rbp1e7), (.r11,r111ea), (.rcx,rcx1ed), (.rbx,rbx1f0)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,3,[]⟩, ⟨0x6,3,[]⟩, ⟨0x9,4,[]⟩]
      below := none }
  | .clearRoot, s =>
    let r121f4 := 0#64
    { next := s.rip+0x3#64
      mem := s.mem
      changed := [(.r12,r121f4)]
      events := [⟨0x0,3,[]⟩]
      below := none }
  | .nextOrClose, s =>
    { next := if (s.regs.get .rcx) ≠ (s.regs.get .rbx) then s.rip+(-0x1ad#64) else s.rip+0x9#64
      mem := s.mem
      changed := []
      events := [⟨0x0,3,[]⟩, ⟨0x3,6,[]⟩]
      below := none }
  | .parentCheck, s =>
    { next := if (s.regs.get .rbp) = (-0x1#64) then s.rip+0x3b#64 else s.rip+0x6#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,2,[]⟩]
      below := none }
  | .loadParent, s =>
    let rax206 := (s.regs.get .rbp)
    let rax209 := (rax206 <<< 5)
    let rax20d := (rax209+(s.regs.get .r9))
    let r8210 := (s.mem.readSize .q (rax20d+0x18#64))
    { next := s.rip+0xe#64
      mem := s.mem
      changed := [(.rax,rax20d), (.r8,r8210)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,4,[]⟩, ⟨0x7,3,[]⟩, ⟨0xa,4,[⟨.read,(rax20d+0x18#64),8⟩]⟩]
      below := none }
  | .closeParent, s =>
    let r15214 := (s.regs.get .r11)
    let r15217 := (r15214-(s.regs.get .rbp))
    let mem21a := s.mem.writeSize .q ((s.regs.get .rax)+0x18#64) r15217
    let rbp21e := (s.regs.get .r8)
    { next := s.rip+0xd#64
      mem := mem21a
      changed := [(.r15,r15217), (.rbp,rbp21e)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,3,[]⟩, ⟨0x6,4,[⟨.write,((s.regs.get .rax)+0x18#64),8⟩]⟩, ⟨0xa,3,[]⟩]
      below := none }
  | .outerCheck, s =>
    { next := if (s.regs.get .rbp) = (-0x1#64) then s.rip+0x1a#64 else s.rip+0x6#64
      mem := s.mem
      changed := []
      events := [⟨0x0,4,[]⟩, ⟨0x4,2,[]⟩]
      below := none }
  | .restoreParent, s =>
    let rax227 := (s.regs.get .rbp)
    let rax22a := (rax227 <<< 5)
    let rax22e := (rax22a+(s.regs.get .r9))
    let rbx231 := (s.mem.readSize .q (rax22e+0x8#64))
    let rbx235 := (rbx231+(s.mem.readSize .q (rax22e+0x10#64)))
    { next := s.rip+(-0x30#64)
      mem := s.mem
      changed := [(.rax,rax22e), (.rbx,rbx235)]
      events := [⟨0x0,3,[]⟩, ⟨0x3,4,[]⟩, ⟨0x7,3,[]⟩, ⟨0xa,4,[⟨.read,(rax22e+0x8#64),8⟩]⟩, ⟨0xe,4,[⟨.read,(rax22e+0x10#64),8⟩]⟩, ⟨0x12,2,[]⟩]
      below := none }
  | .publish, s =>
    let mem23b := s.mem.writeSize .q ((s.regs.get .r9)+(-0x10#64)) 0x18#64
    let mem243 := mem23b.writeSize .q ((s.regs.get .r9)+(-0x8#64)) (s.regs.get .r11)
    { next := s.rip+0xc#64
      mem := mem243
      changed := []
      events := [⟨0x0,8,[⟨.write,((s.regs.get .r9)+(-0x10#64)),8⟩]⟩, ⟨0x8,4,[⟨.write,((s.regs.get .r9)+(-0x8#64)),8⟩]⟩]
      below := none }

structure DecoderRealizes (p : DecodePart) (s : Cpu) : Prop where
  rip : (decodeUpdates s (decoderBlock p)).rip = (decoderEffect p s).next
  memory : (decodeUpdates s (decoderBlock p)).mem = (decoderEffect p s).mem
  registers : ∀ q, (decodeUpdates s (decoderBlock p)).regs.get q = decodeRegValue s q (decoderEffect p s).changed
  observed : decodeUpdateEvents s (decoderBlock p) = (decoderEffect p s).events.map (fun m => m.event s)
  carry : ∀ b, (decoderEffect p s).below = some b → (decodeUpdates s (decoderBlock p)).flags.cf = b

end Rlp.X86_64
