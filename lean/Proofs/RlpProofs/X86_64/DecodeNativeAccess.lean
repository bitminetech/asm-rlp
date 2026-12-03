import RlpProofs.X86_64.DecodePublicRows

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

def decodeEventTransfers (e : Baseline.Event) : List DecodeTransfer :=
  if e.reads.isEmpty && e.writes.isEmpty then [] else [(e.reads,e.writes)]

def decodeRawTransfer (e : Event) := decodeEventTransfers e.public

def decodeDataShape : List Access → Bool
  | [] => true
  | [⟨.read,_,n⟩] | [⟨.write,_,n⟩] => decide (n=1 ∨ n=8)
  | _ => false

def decodeRawShape (e : Event) : Bool :=
  match e.accesses with
  | ⟨.fetch,_,_⟩::rest => decodeDataShape rest
  | _ => false

theorem decoder_native_shapes (p : DecodePart) (s : Cpu) :
    ((decoderEffect p s).events.map (fun m => m.event s)).all decodeRawShape = true := by
  cases p <;> rfl

theorem decoder_native_transfers (p : DecodePart) (s : Cpu) :
    ((decoderEffect p s).events.map (fun m => m.event s)).flatMap decodeRawTransfer =
      (decoderEffect p s).events.flatMap DecodeMark.transfers := by
  cases p <;> rfl

theorem decoder_mark_cursor (s : Cpu) (marks : List DecodeMark) :
    ∀ e ∈ marks.map (fun m => m.event s), e.sp = s.regs.get .rsp := by
  intro e h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
  rfl

end Rlp.X86_64
