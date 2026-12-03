import RlpProofs.X86_64.DecodeComparison

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

private def decoderDataOperand : Operand → Bool
  | .mem _ => true
  | _ => false

def DecodeRow.hasData (r : DecodeRow) : Bool :=
  match r.form with
  | .move _ dst src | .binary _ _ dst src => decoderDataOperand dst || decoderDataOperand src
  | .zeroByte _ _ src => decoderDataOperand src
  | _ => false

def decodeTransferAccess (t : DecodeTransfer) : List Access :=
  if t.1.isEmpty then
    if t.2.isEmpty then [] else [⟨.write,t.2.headD 0,t.2.length⟩]
  else [⟨.read,t.1.headD 0,t.1.length⟩]

private theorem decode_transfer_byte (a : Val) :
    decodeTransferAccess (RISCV64.addressSpan a 1,[]) = [⟨.read,a,1⟩] := by
  simp [decodeTransferAccess,RISCV64.addressSpan,show (List.range 8).head? = some 0 from rfl]
private theorem decode_transfer_word (a : Val) :
    decodeTransferAccess (RISCV64.addressSpan a 8,[]) = [⟨.read,a,8⟩] := by
  simp [decodeTransferAccess,RISCV64.addressSpan,show (List.range 8).head? = some 0 from rfl]
private theorem decode_transfer_store (a : Val) :
    decodeTransferAccess ([],RISCV64.addressSpan a 8) = [⟨.write,a,8⟩] := by
  simp [decodeTransferAccess,RISCV64.addressSpan,show (List.range 8).head? = some 0 from rfl]

/-- Reinsert native instruction fetches between the ordered decoder data
    accesses. The linked rows fix the PC, fetch width and position of every
    data operand. The procedure consumes one data transfer for such a row. -/
def decodeScatter (base sp : Val) : List DecodeRow → List DecodeTransfer → List Event × List DecodeTransfer
  | [], transfers => ([],transfers)
  | r::rs, transfers =>
    let (data,remaining) := if r.hasData then
        (decodeTransferAccess (transfers.headD ([],[])), transfers.tail)
      else ([],transfers)
    let (events,extra) := decodeScatter base sp rs remaining
    (stackEvent sp (traceMark base r.offset r.width data) :: events,extra)

theorem decodeScatter_append (base sp : Val) (left right : List DecodeRow) (ts : List DecodeTransfer) :
    decodeScatter base sp (left++right) ts =
      let (first,leftover) := decodeScatter base sp left ts
      let (second,extra) := decodeScatter base sp right leftover
      (first++second,extra) := by
  induction left generalizing ts with
  | nil => rfl
  | cons r rest ih => simp only [List.cons_append,decodeScatter,ih,List.cons_append]

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem decoder_mark_scatter (p : DecodePart) (s : Cpu) (base : Val)
    (atSite : s.rip = base + BitVec.ofNat 64 (DecodePoint.part p).x86Offset) (extra : List DecodeTransfer) :
    decodeScatter base (s.regs.get .rsp) (decoderBlock p) ((decoderEffect p s).events.flatMap DecodeMark.transfers ++ extra) =
      ((decoderEffect p s).events.map (fun m => m.event s),extra) := by
  cases p <;>
    simp only [decoderBlock,decoderEffect,decodeScatter,DecodeRow.hasData,decoderDataOperand,DecodeMark.transfers,
      List.flatMap_cons,List.flatMap_nil,List.map_nil,List.map_cons,List.nil_append,List.cons_append,
      Bool.or_false,Bool.true_or,Bool.false_or,Bool.false_eq_true,if_false,if_true,List.tail_cons,List.headD_cons,
      decode_transfer_byte,decode_transfer_word,decode_transfer_store,DecodeMark.event,traceMark,stackEvent,
      atSite,DecodePoint.x86Offset,BitVec.add_assoc] <;> rfl

theorem decoder_mark_pcs (p : DecodePart) (s : Cpu) (base : Val)
    (atSite : s.rip = base + BitVec.ofNat 64 (DecodePoint.part p).x86Offset) :
    ((decoderEffect p s).events.map (fun m => m.event s)).map (·.pc) =
      (decoderBlock p).map (fun r => base+BitVec.ofNat 64 r.offset) := by
  cases p <;> simp only [decoderBlock,decoderEffect,DecodeMark.event,traceMark,stackEvent,List.map_cons,List.map_nil,
    atSite,DecodePoint.x86Offset,BitVec.add_assoc] <;> rfl

theorem decoder_mark_stack (p : DecodePart) (s : Cpu) :
    decodeRegValue s .rsp (decoderEffect p s).changed = s.regs.get .rsp := by
  cases p <;> rfl

end Rlp.X86_64
