import RlpProofs.RISCV64.DecodeSetupBlock
import RlpProofs.RISCV64.DecodeScanState

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem decode_apply_append (s : CPU) (a b : List (Nat × Op)) :
    applySites s (a++b) = applySites (applySites s a) b := List.foldl_append

theorem decode_setup_append {r base s} (a b : List (Nat × Op))
    (first : ControlPath r base s (positionRows s a) (applySites s a))
    (next : ControlPath r base (applySites s a) (positionRows (applySites s a) b) (applySites (applySites s a) b)) :
    ControlPath r base s (positionRows s (a++b)) (applySites s (a++b)) := by
  have grouped (s : CPU) (x y : List (Nat × Op)) :
      positionRows s (x++y) = positionRows s x ++ positionRows (applySites s x) y := by
    induction x generalizing s with
    | nil => rfl
    | cons row tail ih => simp [positionRows,applySites,ih]
  rw [grouped]
  simpa only [applySites,List.foldl_append] using first.append next

theorem decode_setup_capacity {base : Addr} {s : CPU} {bytes : Nat}
    (pc : s.pc = decodeAt base 0xc) (size : WordAt s.mem.read8 (s.reg 11#5) 0 bytes) :
    let ops := decodeBufferTest ++ (if bytes < 24 then [] else decodeBufferCount)
    let t := applySites s ops
    ControlPath .decode base s (positionRows s ops) t ∧ t.pc = decodeAt base 0x24 ∧ t.mem = s.mem ∧
      t.reg 14#5 = s.reg 11#5+24#64 ∧ t.reg 15#5 = BitVec.ofNat 64 (recordsThatFit bytes) ∧
      ∀ r : Reg, r ∉ [14,15,29,30] → t.reg r = s.reg r := by
  let u := applySites s decodeBufferTest
  have path := DecodeSetupBlock.control .capacity pc
  obtain ⟨up,table,value,k,cap,um⟩ := decode_buffer_test_effect s size
  have keep := (decode_prepare_fixed s).1
  by_cases short : bytes < 24
  · simp only [if_pos short,List.append_nil] at up ⊢
    refine ⟨path,?_,um,table,?_,?_⟩
    · simpa only [pc,decodeAt,BitVec.add_assoc] using up
    · simpa only [recordsThatFit,Nat.sub_eq_zero_of_le (by omega : bytes ≤ 24),Nat.zero_div] using cap
    · intro r hk
      exact keep r (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk ⊢; exact ⟨hk.1,hk.2.2.2,hk.2.2.1,hk.2.1⟩)
  · simp only [if_neg short] at up ⊢
    have atSub : u.pc = decodeAt base 0x1c := by simpa only [pc,decodeAt,BitVec.add_assoc] using up
    have last := DecodeSetupBlock.control .subtract atSub
    obtain ⟨vp,finalCap,mem⟩ := decode_buffer_count_effect u value k size.1 (by omega)
    have saved := (decode_prepare_fixed u).2.1
    refine ⟨decode_setup_append decodeBufferTest decodeBufferCount path last,?_⟩
    rw [decode_apply_append]
    change (applySites u decodeBufferCount).pc = _ ∧ _
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [atSub,decodeAt,BitVec.add_assoc] using vp
    · exact (show (applySites u decodeBufferCount).mem = s.mem from mem.trans um)
    · exact (saved 14 (by decide)).trans table
    · exact finalCap
    · intro r hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      have one : r ∉ ([30,15] : List Reg) := by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using And.intro hk.2.2.2 hk.2.1
      have two : r ∉ ([14,30,29,15] : List Reg) := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hk.1,hk.2.2.2,hk.2.2.1,hk.2.1⟩
      exact (saved r one).trans (keep r two)

/-- The RV64 prologue accepts every caller size, including an allocation
too small for the two result-header words. It enters the first tag with the
reference limit, record capacity and empty-parent sentinel. -/
theorem decode_prepare {w : DecodeWorld} {s : CPU} {off : Nat} (pc : s.pc = decodeAt w.base 0)
    (offset : WordAt s.mem.read8 (s.reg 10#5) 8 off)
    (length : WordAt s.mem.read8 (s.reg 10#5) 16 w.input.size) (positive : 0 < w.input.size)
    (source : s.reg 10#5+BitVec.ofNat 64 off = w.source) (output : s.reg 11#5 = w.output.base)
    (arena : ARM64.DecodeArena w.footprint s.mem w.source w.input w.output) :
    let ops := decodePrepareRows w.output.bytes
    let t := applySites s ops
    ControlPath .decode w.base s (positionRows s ops) t ∧ t.mem = s.mem ∧
      ScanPosition w t 0 w.input.size [] #[] #[] ∧ DecodeScanMode w t 0 w.input.size [] #[] true := by
  let a := applySites s decodeOpen
  have first := DecodeSetupBlock.control .input pc
  obtain ⟨ap,wire,limit,outputReg,am,_⟩ := decode_nonempty_open s offset length positive
  have apc : a.pc = decodeAt w.base 0xc := by simpa [pc,decodeAt] using ap
  have oreg : a.reg 11#5 = w.output.base := outputReg.trans output
  have aSize : WordAt a.mem.read8 (a.reg 11#5) 0 w.output.bytes := by rw [oreg,am]; exact arena.size.2.2.2
  let block := decodeBufferTest ++ (if w.output.bytes < 24 then [] else decodeBufferCount)
  let b := applySites a block
  obtain ⟨second,bp,bm,table,cap,keep⟩ := decode_setup_capacity apc aSize
  change b.pc = decodeAt w.base 0x24 at bp
  change b.mem = a.mem at bm
  have last := DecodeSetupBlock.control .initialize bp
  obtain ⟨cp,cm,count,cur,parent,flag⟩ := decode_initialize b
  let t := applySites b decodeInitialize
  change t.pc = b.pc+8#64 at cp
  have kept := (decode_prepare_fixed b).2.2
  have memory : t.mem = s.mem := cm.trans (bm.trans am)
  have done : t.pc = decodeAt w.base 0x2c := by rw [cp,bp]; simp [decodeAt,BitVec.add_assoc]
  have frame : ScanFrame w t := ⟨memory.symm ▸ arena,
    (kept 12 (by decide)).trans ((keep 12 (by decide)).trans (wire.trans source)),
    (kept 14 (by decide)).trans (table.trans (congrArg (·+24#64) oreg)),(kept 15 (by decide)).trans cap⟩
  have stop : t.reg 5#5 = BitVec.ofNat 64 w.input.size := (kept 5 (by decide)).trans ((keep 5 (by decide)).trans limit)
  have scan : ScanPosition w t 0 w.input.size [] #[] #[] :=
    ⟨frame,DecoderStack.empty _,trivial,by intro i hi; simp at hi,by simp,count,cur,stop,parent⟩
  have mode : DecodeScanMode w t 0 w.input.size [] #[] true := ⟨done,positive,rfl,by rw [flag]; decide⟩
  have mid := decode_setup_append block decodeInitialize second last
  have all := decode_setup_append decodeOpen (block++decodeInitialize) first mid
  have same : decodePrepareRows w.output.bytes = decodeOpen++(block++decodeInitialize) := by simp [decodePrepareRows,block,List.append_assoc]
  rw [same]
  refine ⟨all,?_⟩
  rw [decode_apply_append,decode_apply_append]
  exact ⟨memory,scan,mode⟩

end Rlp.RISCV64
