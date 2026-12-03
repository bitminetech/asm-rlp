import RlpProofs.RISCV64.DecodeABI
import RlpProofs.RISCV64.DecodeBody
import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.CompleteSail

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Authority)
open Rlp.Baseline (Placement Event StackAccess)
open Rlp.Layout Rlp.Reference

theorem decode_return_mask (x : Addr) (even : x.toNat % 2 = 0) : x &&& ~~~(1#64) = x := by
  have bit : x &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.toNat &&& (2^1-1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have all : (1#64 ||| ~~~(1#64)) = BitVec.allOnes 64 := by decide
  calc
    x &&& ~~~(1#64) = (x &&& 1#64) ||| (x &&& ~~~(1#64)) := by rw [bit,BitVec.zero_or]
    _ = x &&& (1#64 ||| ~~~(1#64)) := BitVec.and_or_distrib_left.symm
    _ = x := by rw [all,BitVec.and_allOnes]

theorem ControlPath.decode_effects {p : Placement} {state : State} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .decode p.code.base state.cpu rows out) (entry : state.cpu.pc = Routine.decode.address p.code.base) :
    supportedEffects .decode state (rows.map fun row => observation row.2 row.1) := by
  intro e member
  obtain ⟨row,inPath,rfl⟩ := List.mem_map.mp member
  obtain ⟨off,pc,site⟩ := path.sites row inPath
  have start : state.cpu.pc - BitVec.ofNat 64 (routine .decode).offset = p.code.base := by
    rw [entry]; exact BitVec.add_sub_cancel _ _
  exact ⟨.decode,off,row.2,Or.inl rfl,start.symm ▸ pc,site⟩

theorem ControlPath.decode_stack {c : Call} {p : Placement} {auth : Authority} {state : State} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .decode p.code.base state.cpu rows out) (entry : Entry c p auth state) (noStack : p.stack.bytes = 0) :
    ∀ event rest, rows.map (fun row => observation row.2 row.1) = event::rest ∨
      (∃ pre,rows.map (fun row => observation row.2 row.1) = pre++event::rest) → StackAccess p.stack event rest := by
  intro event rest seen
  have member : event ∈ rows.map (fun row => observation row.2 row.1) := by
    rcases seen with direct | ⟨prev,eq⟩
    · rw [direct]; exact List.mem_cons_self
    · rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  have sp := path.decode_observed_sp _ member
  unfold StackAccess
  constructor
  · rw [sp,entry.sp,noStack]; simp
  · intro addr operand inside
    have h : p.stack.base.toNat ≤ addr.toNat ∧ addr.toNat < p.stack.base.toNat+p.stack.bytes := inside
    omega

theorem decode_exit_before_ret (e : DecodeExit) {base : Addr} {s : CPU} (pc : s.pc = decodeAt base e.offset) :
    (e.resultInstruction.step s).pc = Routine.decode.address base+BitVec.ofNat 64 (e.offset+2) := by
  change s.pc+2#64 = _
  rw [pc,decodeAt,BitVec.ofNat_add,BitVec.add_assoc]

theorem decode_result_at {encoded items : Crypto.Baseline.Region} {off : Nat} {input : ByteArray} {s : CPU} {e : DecodeExit}
    (value : DecodeNativeResult items (rlp_decode input items.bytes) s e) :
    (Call.decode encoded items off input).resultAt s.mem.read8 e.status.code := by
  cases result : rlp_decode input items.bytes with
  | error err =>
    rw [result] at value
    simp only [Call.resultAt,result]
    exact congrArg Status.code value
  | ok rows =>
    rw [result] at value
    simp only [Call.resultAt,result]
    exact ⟨by rw [value.1]; rfl,value.2⟩

end Rlp.RISCV64
