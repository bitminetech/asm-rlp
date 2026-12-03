import RlpProofs.RISCV64.DecodeHeaderState
import RlpProofs.RISCV64.DecodeWalk

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)

theorem DecodePart.header_frame (p : DecodePart) (s : CPU) (header : p.isHeader = true) :
    DecodeHeaderFrame s (p.after s) := by
  constructor
  · rw [show (p.after s).mem = _ from (p.realizes s).memory]
    cases p <;> first | rfl | contradiction
  · intro r saved
    rw [show (p.after s).reg r = _ from (p.realizes s).registers r]
    apply decodeRegister_frame
    simp [DecodeHeaderSaved] at saved
    cases p <;> first | contradiction | simp_all [DecodePart.summary,List.map]

theorem decode_walk_header_frame (s : CPU) (parts : List DecodePart)
    (header : ∀ p ∈ parts, p.isHeader = true) : DecodeHeaderFrame s (decodeWalk s parts) := by
  induction parts generalizing s with
  | nil => exact .refl _
  | cons p _ ih =>
    exact (p.header_frame s (header _ List.mem_cons_self)).trans
      (ih _ (fun q h => header _ (List.mem_cons_of_mem _ h)))

end Rlp.RISCV64
