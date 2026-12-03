import RlpProofs.ARM64.DecodeScanState
import RlpProofs.ARM64.DecodePublish
import RlpProofs.ARM64.DecodeWrites
import RlpProofs.ARM64.DecodeScanEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

set_option maxRecDepth 16384

structure ScanOutcome (w : DecodeWorld) (s : Arm64.State) (result : Result (Array Record)) : Prop where
  mapped : (program w.base).CodeLoaded s.mem
  live : s.status = .Running
  stack : s.sp = w.original.sp
  saved : nonvolatile s = nonvolatile w.original
  vectors : s.vregs = w.original.vregs
  outside : ∀ a, ¬w.output.Contains a → s.mem.read8 a = w.original.mem.read8 a
  exit : ∃ e : DecodeExit, s.pc = w.base+BitVec.ofNat 64 e.offset ∧
    match result with
    | .error status => e.status = status
    | .ok records => e = .ok ∧ ItemsAt s.mem.read8 w.output 24 records

def ScanExecution (w : DecodeWorld) (s : Arm64.State) (result : Result (Array Record)) (budget : Nat) (writes : List DecodeWrite) (events : List Event) :=
  ∃ t tr, ProtectedPrefix w.footprint w.base w.ret s tr t ∧ tr.length ≤ budget ∧ tr = events ∧
    t.mem = applyDecodeWrites w.output.base s.mem writes ∧ ScanOutcome w t result

theorem ScanExecution.prepend {w s u result fuel n} {tr : List Event}
    (head : ProtectedPrefix w.footprint w.base w.ret s tr u)
    {first rest : List DecodeWrite} (mem : u.mem = applyDecodeWrites w.output.base s.mem first)
    {tailEvents expected : List Event}
    (tail : ScanExecution w u result n rest tailEvents) (shape : tr ++ tailEvents = expected)
    (enough : tr.length+n ≤ fuel) :
    ScanExecution w s result fuel (first++rest) expected := by
  obtain ⟨t,events,path,length,recorded,endMem,exit⟩ := tail
  refine ⟨t,_,head.append path,by simp; omega,by rwa [recorded],?_,exit⟩
  rw [endMem,mem]
  simp [applyDecodeWrites,List.foldl_append]

theorem ScanExecution.prepend_readonly {w s u result fuel n writes} {tr : List Event}
    (head : ProtectedPrefix w.footprint w.base w.ret s tr u) (mem : u.mem = s.mem)
    {tailEvents expected : List Event}
    (tail : ScanExecution w u result n writes tailEvents) (shape : tr ++ tailEvents = expected)
    (enough : tr.length+n ≤ fuel) :
    ScanExecution w s result fuel writes expected :=
  prepend (first := []) head mem tail shape enough

/-- Each parsed byte pays for its header and record. Each open frame pays
for the bounded close/restore path once. -/
def scanBudget (w : DecodeWorld) (pos depth : Nat) : Nat := 128*(1+(w.input.size-pos))+24*depth

theorem ScanFrame.rejected {w s} (f : ScanFrame w s) (exit : DecodeExit)
    (pc : s.pc = w.base+BitVec.ofNat 64 exit.offset) : ScanOutcome w s (.error exit.status) :=
  ⟨f.mapped,f.live,f.stack,f.saved,f.vectors,f.outside,exit,pc,rfl⟩

theorem ScanFrame.headerError {w s} (f : ScanFrame w s) (err : HeaderError)
    (head : DecodedHead w.base s (.error err)) : ScanOutcome w s (.error err.status) := by
  cases err with
  | nonCanonical => exact f.rejected .nonCanonical head
  | truncated => exact f.rejected .truncated head
  | negativeLength => exact f.rejected .negative head
  | trailingBytes => exact f.rejected .trailing head

/-- Publish the record count and fixed offset after closing the root.
The caller size header, the entire table and outside bytes survive the STP. -/
theorem ScanFrame.publish {w s} (f : ScanFrame w s) (rows : Array Record)
    (pc : s.pc = w.base+0x1f4) (count : s.readReg64 .x6 = BitVec.ofNat 64 rows.size)
    (table : StoredRecords s.mem w.output.base rows) (room : slotOffset rows.size ≤ w.output.bytes) :
    ScanExecution w s (.ok rows) 2 [.publish rows.size] (publishEvents w.base w.original.sp w.output.base) := by
  have capacity : 24 ≤ w.output.bytes := by unfold slotOffset at room; omega
  have write (dst : Addr) (h : dst ∈ [0,8]) : s.mem.canWrite (s.readReg64 .x1+8+dst) 8 = true := by
    rw [f.outputReg]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa using f.arena.writeWord (off := 8) (by omega)
    · simpa [BitVec.add_assoc] using f.arena.writeWord (off := 16) (by omega)
  have own (dst : Addr) (h : dst ∈ [0,8]) (i : Nat) (inside : i < 8) : w.footprint (s.readReg64 .x1+8+dst+BitVec.ofNat 64 i) := by
    rw [f.outputReg]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa using f.arena.ownedWord (off := 8) (by omega) i inside
    · rw [BitVec.add_assoc w.output.base 8 8]
      exact f.arena.ownedWord (off := 16) (by omega) i inside
  obtain ⟨t,tr,path,length,shape,loc,mem,mapped,live,saved,sp,vec⟩ := decode_publish_header (ret := w.ret)
    pc f.mapped f.live w.code write own
  rw [f.outputReg,count] at mem
  have layout : ItemsAt t.mem.read8 w.output 24 rows := mem.symm ▸ table.publish f.arena.size room
  have equiv : t.mem = putWord (putWord s.mem w.output.base 8 24) w.output.base 16 rows.size := by
    rw [mem]; simp [writePair,putWord,BitVec.add_assoc]
  exact ⟨t,tr,path,length.le,by simpa only [f.stack,f.outputReg] using shape,equiv,⟨mapped,live,sp.trans f.stack,saved.trans f.saved,vec.trans f.vectors,
    fun addr outside => by
      rw [equiv,putWord_outside f.arena.size.1 _ _ _ (by omega) outside,putWord_outside f.arena.size.1 _ _ _ (by omega) outside]
      exact f.outside addr outside,
    .ok,loc,rfl,layout⟩⟩

end Rlp.ARM64
