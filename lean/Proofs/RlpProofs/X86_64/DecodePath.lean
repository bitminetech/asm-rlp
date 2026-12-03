import RlpProofs.X86_64.DecodeNativeAccess
import RlpProofs.RISCV64.DecodeWalk

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
open Crypto.RISCV64 (CPU)

def decodePathRows (ps : List DecodePart) := ps.flatMap decoderBlock

theorem decode_at_transfers (s : RISCV64.MeasureEventSite) (base : Val) :
    decodeEventTransfers (s.atBase base) = decodeSiteTransfers s := rfl

theorem decode_update_append (s : Cpu) (left right : List DecodeRow) :
    decodeUpdates s (left++right) = decodeUpdates (decodeUpdates s left) right ∧
    decodeUpdateEvents s (left++right) = decodeUpdateEvents s left ++ decodeUpdateEvents (decodeUpdates s left) right := by
  induction left generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rest ih =>
    have go := ih (r.update s)
    exact ⟨go.1,congrArg (List.cons (r.event s)) go.2⟩

theorem decode_block_simulation (p : DecodePart) {s : Cpu} {t : CPU} {base : Val}
    (actual : DecoderRealizes p s) (compare : DecodeSimulates p) (related : DecodeRelated (.part p) base s t) :
    ∃ dest, DecodeRelated dest base (decodeUpdates s (decoderBlock p)) (p.after t) ∧
    (decoderEffect p s).events.flatMap DecodeMark.transfers = (p.summary t).sites.flatMap decodeSiteTransfers := by
  obtain ⟨common,dest,pc,next,temps⟩ := compare base s t related
  have symb := p.realizes t
  have rr : (p.after t).reg = (fun r => RISCV64.decodeRegister t r (p.summary t).changed) := funext symb.registers
  have xr := funext actual.registers
  exact ⟨dest,⟨actual.rip.trans pc,symb.next.trans next,
    (congrArg decodeBytes actual.memory).trans (common.memory.trans symb.memory.symm),
    by rw [xr,rr]; exact common.registers,
    by rw [xr,rr]; exact temps _ actual.carry⟩, common.transfers⟩

structure DecodePathResult (base : Val) (s : Cpu) (t : CPU) (ps : List DecodePart) (exitPoint : DecodePoint) : Prop where
  result : DecodeRelated exitPoint base (decodeUpdates s (decodePathRows ps)) (RISCV64.decodeWalk t ps)
  stack : (decodeUpdates s (decodePathRows ps)).regs.get .rsp = s.regs.get .rsp
  pcs : (decodeUpdateEvents s (decodePathRows ps)).map (·.pc) =
    (decodePathRows ps).map (fun r => base + BitVec.ofNat 64 r.offset)
  shapes : (decodeUpdateEvents s (decodePathRows ps)).all decodeRawShape = true
  transfers : (decodeUpdateEvents s (decodePathRows ps)).flatMap decodeRawTransfer =
    (RISCV64.decodeSites t ps).flatMap decodeEventTransfers
  cursors : ∀ e ∈ decodeUpdateEvents s (decodePathRows ps), e.sp = s.regs.get .rsp
  scatter : ∀ extra,
    decodeScatter base (s.regs.get .rsp) (decodePathRows ps) ((RISCV64.decodeSites t ps).flatMap decodeEventTransfers ++ extra) =
    (decodeUpdateEvents s (decodePathRows ps),extra)

/-- Reuse the already-proved recursive walk, including its refusal edges,
    while executing the x86 instruction rows and recovering their exact trace. -/
theorem decode_path_simulation
    (actual : ∀ p s, DecoderRealizes p s) (compare : ∀ p, DecodeSimulates p)
    {base : Val} {exitPoint : DecodePoint} (ps : List DecodePart) (s : Cpu) (t : CPU) (start : DecodePoint)
    (related : DecodeRelated start base s t) (ready : RISCV64.DecodeWalkReady 0 t ps)
    (ends : (RISCV64.decodeWalk t ps).pc = BitVec.ofNat 64 exitPoint.rvOffset) :
    DecodePathResult base s t ps exitPoint := by
  induction ps generalizing s t start with
  | nil =>
    have same := DecodePoint.rv_injective (related.atRV.symm.trans ends)
    subst exitPoint
    exact ⟨related,rfl,rfl,rfl,rfl,by simp [decodePathRows,decodeUpdateEvents],fun _ => rfl⟩
  | cons p rest ih =>
    have origin : t.pc = BitVec.ofNat 64 (DecodePoint.part p).rvOffset := by
      have bodyBase : RISCV64.Routine.decode.address 0 = 0#64 := rfl
      simpa only [bodyBase,BitVec.zero_add,DecodePoint.rvOffset] using ready.1
    have same := DecodePoint.rv_injective (related.atRV.symm.trans origin)
    subst start
    let x := decodeUpdates s (decoderBlock p)
    obtain ⟨dest,linked,transfers⟩ := decode_block_simulation p (actual p s) (compare p) related
    have tail := ih x (p.after t) dest linked ready.2 ends
    have rows := decode_update_append s (decoderBlock p) (decodePathRows rest)
    have here := actual p s
    have sp : x.regs.get .rsp = s.regs.get .rsp := (here.registers .rsp).trans (decoder_mark_stack p s)
    have headPC := decoder_mark_pcs p s base related.atX86
    have paths : decodePathRows (p::rest) = decoderBlock p ++ decodePathRows rest := rfl
    have allSites : (RISCV64.decodeSites t (p::rest)).flatMap decodeEventTransfers =
        (decoderEffect p s).events.flatMap DecodeMark.transfers ++ (RISCV64.decodeSites (p.after t) rest).flatMap decodeEventTransfers := by
      simp only [RISCV64.decodeSites,List.flatMap_append,List.flatMap_map,Function.comp_def,decode_at_transfers,transfers]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [paths,rows.1]; exact tail.result
    · rw [paths,rows.1]; exact tail.stack.trans sp
    · rw [paths,rows.2,List.map_append,List.map_append,here.observed,headPC,tail.pcs]
    · rw [paths,rows.2,List.all_append,here.observed,decoder_native_shapes,tail.shapes]
      rfl
    · rw [paths,rows.2,List.flatMap_append,here.observed,decoder_native_transfers,tail.transfers,allSites]
    · intro e inc
      rw [paths,rows.2,here.observed] at inc
      exact (List.mem_append.mp inc).elim (decoder_mark_cursor s _ e) (fun h => (tail.cursors e h).trans sp)
    · intro extra
      rw [paths,rows.2,allSites,List.append_assoc,decodeScatter_append,decoder_mark_scatter p s base related.atX86]
      dsimp only
      rw [←sp,tail.scatter,here.observed]

end Rlp.X86_64
