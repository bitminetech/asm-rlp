import RlpProofs.X86_64.DecodeBodyArena
import RlpProofs.X86_64.DecodeNativeLoans

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open Rlp.RISCV64 (DecodePart DecodeExit decodeBodyParts decodeBodyWrites DecodeNativeResult)

/-- The unmodified decoder trace is fixed by the exact input bytes, their
    placement and the output capacity. The native row list gives the x86 PCs. -/
def decoderBodyTrace (p : Placement) (encoded items : Region) (off : Nat) (input : ByteArray) : List Event :=
  (decodeScatter p.code.base p.stack.base (decodePathRows (decodeBodyParts input items))
    ((RISCV64.scanTrace 0 (encoded.base+BitVec.ofNat 64 off) items.base input (recordsThatFit items.bytes)
      0 input.size (Nat.le_refl _) [] 0 true).flatMap decodeEventTransfers)).1

structure DecoderScanExecution (c : Call) (input : ByteArray) (items : Region) (p : Placement)
    (a : Authority) (prepared body : Cpu) (exit : DecodeExit) (trace : List Event) (ticks : Nat) : Prop where
  location : body.rip = p.code.base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset
  image : ImageLoaded p.code.base body.mem
  live : body.ms = none
  df : body.flags.df = prepared.flags.df
  sp : body.regs.get .rsp = prepared.regs.get .rsp
  exitPath : exit ≠ .empty
  memory : decodeBytes body.mem = ARM64.applyDecodeWrites items.base (decodeBytes prepared.mem) (decodeBodyWrites input items)
  answer : match rlp_decode input items.bytes with
    | .error status => exit.status = status
    | .ok rs => exit = .ok ∧ ItemsAt body.mem.read items 24 rs
  execute : ∀ fuel tick final tail,
    runUntilReturn p.code.base (permits a) sequential fuel 0 (tick+ticks) body = some (final,tail) →
    runUntilReturn p.code.base (permits a) sequential (fuel+ticks) 0 tick prepared = some (final,trace++tail)
  initialized : TraceInitialized (RISCV64.DecodeReadable c) (fun _ => False) trace
  traceStack : ∀ e ∈ trace, e.sp = p.stack.base
  cost : ticks+32 ≤ c.instructionBound

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem decoder_scan_execution (actual : ∀ p s, DecoderRealizes p s) (compare : ∀ p, DecodeSimulates p)
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {a : Authority} {initial prepared : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a initial)
    (wire : ByteListAt prepared.mem.read encoded off input) (sized : Sized prepared.mem.read items)
    (tag : DecoderTag prepared p.code.base (encoded.base+BitVec.ofNat 64 off) input items)
    (sp : prepared.regs.get .rsp = p.stack.base) (loaded : ImageLoaded p.code.base prepared.mem)
    (live : prepared.ms = none) (nonempty : input.size ≠ 0) :
    ∃ body exit ticks, DecoderScanExecution (.decode encoded items off input) input items p a prepared body exit
      (decoderBodyTrace p encoded items off input) ticks := by
  let source := encoded.base+BitVec.ofNat 64 off
  let call := Call.decode encoded items off input
  let world : RISCV64.DecodeWorld := ⟨0,source,input,items,fun _ => True,wire.1.2.2.2.2.2.1⟩
  let t := decodeSeed prepared
  let ps := decodeBodyParts input items
  let rows := decodePathRows ps
  let body := decodeUpdates prepared rows
  let rv := RISCV64.decodeWalk t ps
  let xs := decodeUpdateEvents prepared rows
  have positive : 0 < input.size := Nat.pos_of_ne_zero nonempty
  obtain ⟨arena,borrow⟩ := decode_wire_arena (s:=prepared) entry wire sized
  obtain ⟨h,mode⟩ := decoder_start_scan world positive tag rfl arena
  have parser := RISCV64.decode_scan world t 0 input.size (Nat.le_refl _) (Nat.zero_le _) [] #[] #[] true h mode
  have reads := RISCV64.decode_scan_sites world t 0 input.size (Nat.le_refl _) (Nat.zero_le _) [] #[] #[] true h mode
  obtain ⟨exit,exitPC,result⟩ := parser.exit
  have pc : rv.pc = BitVec.ofNat 64 (DecodePoint.exit exit).rvOffset := by
    have z : RISCV64.Routine.decode.address 0 = 0#64 := rfl
    simpa only [RISCV64.decodeAt,world,z,BitVec.zero_add,DecodePoint.rvOffset] using exitPC
  have path := decode_path_simulation actual compare ps prepared t (.part .tag)
    (decoder_seed_related tag) parser.ready pc
  have sameTrace : xs = decoderBodyTrace p encoded items off input := by
    have rep := congrArg Prod.fst (path.scatter [])
    simp only [List.append_nil,sp] at rep
    change RISCV64.decodeSites t ps = _ at reads
    rw [reads] at rep
    exact rep.symm
  have authorized := RISCV64.decode_scan_grants 0 source input items (decode_table_arena p sized) borrow
    0 input.size (Nat.le_refl _) (Nat.zero_le _) [] 0 true trivial (Nat.zero_le _) (fun zero => False.elim (nonempty zero.symm))
    (by simp) [] (by intro i hi; omega)
  have rights : decodeGrantedTransfers call [] (xs.flatMap decodeRawTransfer) := by
    change RISCV64.decodeSites t ps = _ at reads
    rw [show xs.flatMap decodeRawTransfer = _ from path.transfers,reads]
    exact decode_granted_transfers authorized
  obtain ⟨grants,history⟩ := decode_native_loans entry xs [] path.shapes rights
  have ok : ∀ r ∈ rows, DecodeRowOK r := by
    intro r member
    obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp member
    exact decode_rows_ok b r hit
  obtain ⟨imageAfter,running,df,run⟩ := decode_rows_retire entry rows prepared ok loaded live path.pcs grants
  refine ⟨body,exit,rows.length,path.result.atX86,imageAfter,running,df,path.stack,?_,?_,?_,?_,?_,?_,decode_scan_margin input items⟩
  · intro err
    have ne := decode_path_nonempty parser.ready (by change (0x2c#64) ≠ 0x1b6#64; decide)
    exact ne (by simpa only [err,DecodePoint.rvOffset] using pc)
  · rw [decodeBodyWrites,if_neg nonempty]
    exact path.result.memory.trans parser.memory
  · rw [rlp_decode,if_neg nonempty]
    change match Rlp.Reference.scan input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] #[] with
      | .error status => exit.status = status
      | .ok rs => exit = .ok ∧ ItemsAt body.mem.read items 24 rs
    change (match Rlp.Reference.scan input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] #[] with
      | .error status => exit.status = status
      | .ok rs => exit = .ok ∧ ItemsAt rv.mem.read8 items 24 rs) at result
    cases answer : Rlp.Reference.scan input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] #[] with
    | error status => simpa only [answer] using result
    | ok rs =>
      simp only [answer] at result
      refine ⟨result.1,?_⟩
      change ItemsAt (decodeBytes body.mem).read8 items 24 rs
      rw [show decodeBytes body.mem = rv.mem from path.result.memory]
      exact result.2
  · simpa only [←sameTrace] using run
  · rw [←sameTrace]
    exact history.mono (fun _ h => List.not_mem_nil h)
  · rw [←sameTrace]
    exact fun e member => (path.cursors e member).trans sp

end Rlp.X86_64
