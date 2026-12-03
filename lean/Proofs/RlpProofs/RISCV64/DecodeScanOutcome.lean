import RlpProofs.RISCV64.DecodePopRun

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Layout Rlp.Reference
open Rlp.ARM64 (DecodeWrite applyDecodeWrites)

structure DecodeScanResult (w : DecodeWorld) (s : CPU) (path : List DecodePart)
    (result : Result (Array Record)) (writes : List DecodeWrite) : Prop where
  ready : DecodeWalkReady w.base s path
  memory : (decodeWalk s path).mem = applyDecodeWrites w.output.base s.mem writes
  exit : ∃ e : DecodeExit, (decodeWalk s path).pc = decodeAt w.base e.offset ∧
    match result with
    | .error status => e.status = status
    | .ok rs => e = .ok ∧ ItemsAt (decodeWalk s path).mem.read8 w.output 24 rs

theorem DecodeScanResult.prepend {w s path rest result left right}
    (ready : DecodeWalkReady w.base s path)
    (memory : (decodeWalk s path).mem = applyDecodeWrites w.output.base s.mem left)
    (tail : DecodeScanResult w (decodeWalk s path) rest result right) :
    DecodeScanResult w s (path++rest) result (left++right) := by
  refine ⟨ready.append tail.ready,?_,?_⟩
  · rw [decode_walk_append,tail.memory,memory]
    simp [applyDecodeWrites,List.foldl_append]
  · rw [decode_walk_append]
    exact tail.exit

theorem DecodeScanResult.readonly {w s path rest result writes}
    (ready : DecodeWalkReady w.base s path) (memory : (decodeWalk s path).mem = s.mem)
    (tail : DecodeScanResult w (decodeWalk s path) rest result writes) :
    DecodeScanResult w s (path++rest) result writes := prepend (left:=[]) ready memory tail

theorem ScanFrame.publish {w s} (h : ScanFrame w s) (rows : Array Record)
    (pc : s.pc = decodeAt w.base 0x1a8) (count : s.reg 16#5 = BitVec.ofNat 64 rows.size)
    (table : ARM64.StoredRecords s.mem w.output.base rows) (room : slotOffset rows.size ≤ w.output.bytes) :
    DecodeScanResult w s [.publish] (.ok rows) [.publish rows.size] := by
  obtain ⟨next,stored⟩ := decode_publish_rows pc h.tableReg count
  refine ⟨⟨pc,trivial⟩,stored,.ok,next,rfl,?_⟩
  have layout := table.publish h.arena.size room
  change ItemsAt (DecodePart.publish.after s).mem.read8 w.output 24 rows
  rw [stored]
  simpa [ARM64.DecodeWrite.apply,ARM64.putWord,ARM64.writePair,BitVec.add_assoc] using layout

theorem decode_error_exit (e : HeaderError) : (DecodeHeaderExit e).status = e.status := by cases e <;> rfl

end Rlp.RISCV64
