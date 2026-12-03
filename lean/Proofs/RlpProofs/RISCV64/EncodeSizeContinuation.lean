import RlpProofs.RISCV64.EncodeSizeTail
import RlpProofs.RISCV64.EncodeSizeMeasure
import RlpProofs.RISCV64.MeasureChildOperands
import RlpProofs.RISCV64.MeasureHeaderScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem root_read_authorized {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray}
    (wf : WellFormed rs payload) (room : scratchSize rs.size ≤ scratch.bytes)
    (valid : scratch.Valid) (aligned : scratch.base.toNat % 8 = 0) :
    AccessAuthorized (.encodeSize items data scratch out ioff doff rs payload) p
      (.read (scratch.base + 8#64) .double) := by
  have nested : AccessAuthorized (.measure items data scratch ioff doff rs payload) p
      (.read (scratch.base + 8#64) .double) := by
    simpa [cellAt] using measure_scratch_read_operand wf.nonempty room valid aligned
  refine ⟨nested.1, fun i inByte => ⟨measure_footprint_to_size (nested.2 i inByte).1, ?_⟩⟩
  rcases (nested.2 i inByte).2 with args | header | stack | ⟨r, member, covered⟩
  · exact Or.inl args
  · exact Or.inr (Or.inl header)
  · exact Or.inr (Or.inr (Or.inl stack))
  · exact Or.inr (Or.inr (Or.inr ⟨r, by
      simpa only [Call.mutableRegions, List.mem_cons] using
        (Or.inl (List.mem_singleton.mp member) : r = scratch ∨ r ∈ [out]), covered⟩))

theorem result_write_authorized {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray}
    (valid : out.Valid) (aligned : out.base.toNat % 8 = 0) (size : out.bytes = 8) :
    AccessAuthorized (.encodeSize items data scratch out ioff doff rs payload) p (.write out.base .double) := by
  refine ⟨aligned, fun j inside => Or.inr ⟨out, by simp [Call.mutableRegions], ?_⟩⟩
  exact caller_region_contains_offset out valid j (by change j < 8 at inside; omega)

theorem encode_size_guard_operands {c : Call} {p : Placement} (s : CPU) :
    AuthorizedRows c p [(s,encodeSizeGuard)] := by
  intro row seen a used
  obtain rfl := List.mem_singleton.mp seen
  change a ∈ [Access.fetch s.pc 2] at used
  obtain rfl := List.mem_singleton.mp used
  exact True.intro

theorem encode_size_capacity_operands {c : Call} {p : Placement} (s : CPU) {scratch : Addr}
    (scratchReg : s.reg 9#5 = scratch)
    (allow : AccessAuthorized c p (.read (scratch + 8#64) .double)) :
    AuthorizedRows c p (positionRows s encodeSizeCapacity) := by
  intro row seen a used
  simp only [positionRows, encodeSizeCapacity, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at used
  all_goals try (subst a; exact True.intro)
  rcases used with rfl | rfl
  · exact True.intro
  · rw [scratchReg]
    exact allow

theorem encode_size_store_operand {c : Call} {p : Placement} (s : CPU) {out : Addr}
    (outReg : s.reg 18#5 = out) (allow : AccessAuthorized c p (.write out .double)) :
    AuthorizedRows c p [(s,encodeSizeStore)] := by
  intro row seen a used
  obtain rfl := List.mem_singleton.mp seen
  change a ∈ [Access.fetch s.pc 4, Access.write (s.reg 18#5 + 0#64) .double] at used
  rcases List.mem_cons.mp used with rfl | one
  · exact True.intro
  · obtain rfl := List.mem_singleton.mp one
    simpa [outReg] using allow

theorem encode_size_tail_operands {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {s : CPU}
    {rows : List (CPU × Op)} {mode : EncodeSizeMode}
    (form : EncodeSizeTailForm s (scratchSize rs.size ≤ scratch.bytes) mode rows)
    (scratchPtr : s.reg 9#5 = scratch.base) (outPtr : s.reg 18#5 = out.base)
    (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0)
    (outValid : out.Valid) (outAligned : out.base.toNat % 8 = 0)
    (outSize : out.bytes = 8) (wf : WellFormed rs payload) :
    AuthorizedRows (.encodeSize items data scratch out ioff doff rs payload) p rows := by
  let call := Call.encodeSize items data scratch out ioff doff rs payload
  let guarded := encodeSizeGuard.step s
  have gate := encode_size_guard_effect s
  have preserved (r : Reg) : guarded.reg r = s.reg r := by
    change (encodeSizeGuard.step s).reg r = _
    simp only [CPU.reg, gate.2.1]
  have load (room : scratchSize rs.size ≤ scratch.bytes) :
      AuthorizedRows call p (encodeSizeTailLoadRows s) :=
    (encode_size_guard_operands s).append
      (encode_size_capacity_operands guarded ((preserved 9#5).trans scratchPtr)
        (root_read_authorized wf room scratchValid scratchAligned))
  cases form with
  | forward => exact encode_size_guard_operands s
  | overflow room =>
    exact (load room).append (free_rows [(0,encodeSizeOverflowStatus),(0,encodeSizeOverflowJoin)]
      (encodeSizeTailChecked s) (by decide))
  | store room =>
    have kept : (encodeSizeTailChecked s).reg 18#5 = guarded.reg 18#5 := by
      apply measure_frame_rows
      have checked : encodeSizeCapacity.all
          (fun row => decide (18#5 ∉ measureWrites row.2)) = true := by decide +kernel
      exact fun row seen => of_decide_eq_true (List.all_eq_true.mp checked row seen)
    exact (load room).append (encode_size_store_operand _ (kept.trans ((preserved 18#5).trans outPtr))
      (result_write_authorized outValid outAligned outSize))

#print axioms encode_size_tail_operands

#print axioms root_read_authorized
#print axioms encode_size_capacity_operands

end Rlp.RISCV64
