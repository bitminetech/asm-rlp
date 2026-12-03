import RlpProofs.X86_64.DecodeScalar

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

set_option maxRecDepth 13000
set_option maxHeartbeats 1200000

def decodeWritable : Operand → Bool
  | .imm _ => false
  | _ => true

def DecodeRow.scalar (r : DecodeRow) : Bool :=
  match r.form with
  | .move _ dst _ | .count true _ dst => decodeWritable dst
  | .binary k _ dst _ =>
    match k with
    | .cmp | .test | .xor | .add | .sub => decodeWritable dst
    | _ => false
  | .branch .. | .jump .. | .address .. | .zeroByte .. | .conditionalMove .. => true
  | .shift _ .q (.reg _ false) (.imm8 imm) => decide (Flags.shiftCount .q imm ≠ 0)
  | _ => false

theorem decoder_scalar (p : DecodePart) : (decoderBlock p).all DecodeRow.scalar = true := by
  cases p <;> decide +kernel

private theorem write_live (s : Cpu) (a : Val) (sz : Size) (dst : Operand) (v : Val)
    (allowed : decodeWritable dst = true) : (s.writeOperand sz a dst v).ms = s.ms := by
  cases dst <;> first | rfl | contradiction

theorem DecodeRow.update_live (r : DecodeRow) (s : Cpu) (simple : r.scalar = true) : (r.update s).ms = s.ms := by
  obtain ⟨off,n,f⟩ := r
  cases f <;> try rfl <;> try simp only [DecodeRow.scalar,Bool.false_eq_true] at simple
  case move => exact write_live _ _ _ _ _ simple
  case binary k sz dst src =>
    cases k <;> first | rfl | contradiction | exact write_live _ _ _ _ _ simple
  case count inc sz dst =>
    cases inc <;> first | contradiction | exact write_live _ _ _ _ _ simple
  case shift k sz dst amt =>
    cases sz <;> cases dst <;> try contradiction
    rename_i reg high
    cases high <;> cases amt <;> try contradiction
    rename_i imm
    have nonzero : Flags.shiftCount .q imm ≠ 0 := of_decide_eq_true simple
    simp only [DecodeRow.update,if_neg nonzero,shiftedReg]
  all_goals exact False.elim (Bool.noConfusion (show false = true from simple))

def decodeUpdates (s : Cpu) : List DecodeRow → Cpu
  | [] => s
  | r::tail => decodeUpdates (r.update s) tail

def decodeUpdateEvents (s : Cpu) : List DecodeRow → List Event
  | [] => []
  | r::tail => r.event s :: decodeUpdateEvents (r.update s) tail

theorem decoder_updates {rows : List DecodeRow} {s : Cpu} (live : s.ms = none)
    (accepted : ∀ r ∈ rows, r.validOperands = true ∧ r.scalar = true) :
    decodeAfter s rows = decodeUpdates s rows ∧ decodeEvents s rows = decodeUpdateEvents s rows := by
  induction rows generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r tail ih =>
    have ⟨valid,simple⟩ := accepted r List.mem_cons_self
    have first := r.after_update live valid
    have rest := ih ((r.update_live s simple).trans live) (fun a h => accepted a (List.mem_cons_of_mem _ h))
    simp only [decodeAfter,decodeEvents,decodeUpdates,decodeUpdateEvents,first,rest.1,rest.2,and_self]

theorem decoder_block_updates (p : DecodePart) (s : Cpu) (live : s.ms = none) :
    decodeAfter s (decoderBlock p) = decodeUpdates s (decoderBlock p) ∧
      decodeEvents s (decoderBlock p) = decodeUpdateEvents s (decoderBlock p) :=
  decoder_updates live fun r h => ⟨List.all_eq_true.mp (decoder_valid_operands p) r h,
    List.all_eq_true.mp (decoder_scalar p) r h⟩

end Rlp.X86_64
