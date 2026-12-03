import RlpProofs.X86_64.DecodeRelation
import RlpProofs.RISCV64.DecodeBody
import RlpProofs.RISCV64.DecodeScanSites

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Layout Rlp.Reference
open Rlp.RISCV64 (DecodePart DecodeExit DecodeWorld)
open Crypto.RISCV64 (CPU)

/-- Initial register projection for the already-verified parser walk. Its
    memory retains exactly the actual x86 byte values. -/
def decodeSeed (s : Cpu) : CPU :=
  ⟨BitVec.ofNat 64 DecodePart.tag.offset, Vector.ofFn (fun (r : Fin 32) =>
    match r.val with
    | 5 => s.regs.get .rbx | 6 => s.regs.get .rbp | 7 => s.regs.get .r12
    | 11 => s.regs.get .rsi | 12 => s.regs.get .rdx | 14 => s.regs.get .r9
    | 15 => s.regs.get .r10 | 16 => s.regs.get .r11 | 17 => s.regs.get .rcx
    | 28 => s.regs.get .r13 | _ => 0), decodeBytes s.mem⟩

theorem decoder_seed_fixed (s : Cpu) : DecodeFixed s.regs.get (decodeSeed s).reg := by
  constructor <;> simp [decodeSeed,CPU.reg]

structure DecoderTag (s : Cpu) (base source : Val) (bytes : ByteArray) (items : Region) : Prop where
  pc : s.rip = base+0x4a
  wire : s.regs.get .rdx = source
  table : s.regs.get .r9 = items.base + 24
  cap : s.regs.get .r10 = BitVec.ofNat 64 (recordsThatFit items.bytes)
  count : s.regs.get .r11 = 0
  cursor : s.regs.get .rcx = 0
  stop : s.regs.get .rbx = BitVec.ofNat 64 bytes.size
  parent : s.regs.get .rbp = -1
  root : s.regs.get .r12 ≠ 0

theorem decoder_seed_related {s base source bytes items} (tag : DecoderTag s base source bytes items) :
    DecodeRelated (.part .tag) base s (decodeSeed s) := ⟨tag.pc,rfl,rfl,decoder_seed_fixed s,trivial⟩

theorem decoder_start_scan {s : Cpu} {base : Val} (w : DecodeWorld) (positive : 0 < w.input.size)
    (tag : DecoderTag s base w.source w.input w.output) (zero : w.base = 0)
    (arena : ARM64.DecodeArena w.footprint (decodeBytes s.mem) w.source w.input w.output) :
    RISCV64.ScanPosition w (decodeSeed s) 0 w.input.size [] #[] #[] ∧
    RISCV64.DecodeScanMode w (decodeSeed s) 0 w.input.size [] #[] true := by
  have fixed := decoder_seed_fixed s
  have frame : RISCV64.ScanFrame w (decodeSeed s) := ⟨arena,fixed.wire.symm.trans tag.wire,
    fixed.table.symm.trans tag.table,fixed.capacity.symm.trans tag.cap⟩
  constructor
  · exact ⟨frame,DecoderStack.empty _,trivial,by intro i hi; simp at hi,by simp,
      fixed.count.symm.trans tag.count,fixed.pos.symm.trans tag.cursor,fixed.endPos.symm.trans tag.stop,
      fixed.parent.symm.trans tag.parent⟩
  · exact ⟨by rw [zero]; rfl,positive,rfl,fun h => tag.root (fixed.root.trans h)⟩

theorem decode_scalar_cost (ps : List DecodePart) :
    (ps.flatMap decoderBlock).length ≤ 3 * RISCV64.decodeCost ps := by
  have one (p : DecodePart) : (decoderBlock p).length ≤ 3*p.instructions.length := by cases p <;> decide
  induction ps with
  | nil => decide
  | cons p rest ih =>
    simp only [List.flatMap_cons,List.length_append,RISCV64.decodeCost]
    have := one p
    omega

theorem decode_scan_margin (input : ByteArray) (items : Region) :
    ((RISCV64.decodeBodyParts input items).flatMap decoderBlock).length + 32 ≤ 2048*(1 + input.size) := by
  have cost := RISCV64.decode_scan_cost input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] 0 true
  have rows := decode_scalar_cost (RISCV64.decodeBodyParts input items)
  simp only [RISCV64.decodeBodyParts] at rows
  simp only [RISCV64.decodeScanBudget,Nat.sub_zero,List.length_nil,Nat.mul_zero,Nat.add_zero] at cost
  unfold RISCV64.decodeBodyParts
  omega

private theorem decode_nonempty_edge (p : DecodePart) (t : CPU)
    (atRow : t.pc = BitVec.ofNat 64 p.offset) : (p.after t).pc ≠ BitVec.ofNat 64 DecodeExit.empty.offset := by
  change (RISCV64.applySites t p.rows).pc ≠ _
  rw [(p.realizes t).next,DecodeExit.offset]
  cases p <;> simp only [DecodePart.summary,atRow,DecodePart.offset] <;> first | decide | (split <;> decide)

theorem decode_path_nonempty {ps : List DecodePart} {t : CPU}
    (ready : RISCV64.DecodeWalkReady 0 t ps) (initial : t.pc ≠ BitVec.ofNat 64 DecodeExit.empty.offset) :
    (RISCV64.decodeWalk t ps).pc ≠ BitVec.ofNat 64 DecodeExit.empty.offset := by
  induction ps generalizing t with
  | nil => exact initial
  | cons p ps ih =>
    have z : RISCV64.Routine.decode.address 0 = 0#64 := rfl
    exact ih ready.2 (decode_nonempty_edge p t (by simpa only [z,BitVec.zero_add] using ready.1))

end Rlp.X86_64
