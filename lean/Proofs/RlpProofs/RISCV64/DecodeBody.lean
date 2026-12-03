import RlpProofs.RISCV64.DecodeScan
import RlpProofs.RISCV64.DecodeInit
import RlpProofs.RISCV64.DecodeCallerArena
import RlpProofs.RISCV64.DecodeABI

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Rlp.Baseline (Placement)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def decodeBodyParts (input : ByteArray) (output : Region) :=
  decodeScanParts input (recordsThatFit output.bytes) 0 input.size (Nat.le_refl _) [] 0 true

def decodeBodyRows (s : CPU) (input : ByteArray) (output : Region) :=
  if input.size = 0 then positionRows s decodeOpen else
    let ops := decodePrepareRows output.bytes
    positionRows s ops ++ decodeRows (applySites s ops) (decodeBodyParts input output)

def decodeBodyWrites (input : ByteArray) (output : Region) : List ARM64.DecodeWrite :=
  if input.size = 0 then [] else ARM64.scanWrites input (recordsThatFit output.bytes) 0 input.size (Nat.le_refl _) [] 0

theorem decode_positions_length (s : CPU) (xs : List (Nat × Op)) : (positionRows s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons row rest ih => simp [positionRows,ih]

theorem decode_rows_length (s : CPU) (path : List DecodePart) : (decodeRows s path).length = decodeCost path := by
  have sizes (p : DecodePart) : p.rows.length = p.instructions.length := by cases p <;> rfl
  induction path generalizing s with
  | nil => rfl
  | cons p tail ih => simp [decodeRows,decodeCost,decode_positions_length,sizes,ih]

theorem decode_body_bound (s : CPU) (input : ByteArray) (output : Region) :
    (decodeBodyRows s input output).length+2 ≤ 2048*(1 + input.size) := by
  by_cases empty : input.size = 0
  · simp [decodeBodyRows,empty,decode_positions_length,decodeOpen,decodeEmptyPrefix]
  · have setup : (decodePrepareRows output.bytes).length ≤ 15 := by
      by_cases short : output.bytes < 24 <;> simp [decodePrepareRows,decodeOpen,decodeEmptyPrefix,decodeBufferTest,
        decodeBufferCount,decodeInitialize,short]
    have budget := decode_scan_cost input (recordsThatFit output.bytes) 0 input.size (Nat.le_refl _) [] 0 true
    simp only [decodeBodyRows,if_neg empty,List.length_append,decode_positions_length,decode_rows_length,decodeBodyParts]
    simp [decodeScanBudget] at budget
    omega

def DecodeNativeResult (output : Region) (result : Result (Array Record)) (s : CPU) (e : DecodeExit) : Prop :=
  match result with
  | .error err => e.status = err
  | .ok rs => e = .ok ∧ ItemsAt s.mem.read8 output 24 rs

/-- The ordinary ABI and borrowed bytes establish the whole architectural
decoder body, including the special empty-input path before the output read. -/
theorem decode_body {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {authority : Authority} {initial : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p authority initial) :
    ∃ s e, ControlPath .decode p.code.base initial.cpu (decodeBodyRows initial.cpu input items) s ∧
      s.pc = decodeAt p.code.base e.offset ∧
      s.mem = ARM64.applyDecodeWrites items.base initial.cpu.mem (decodeBodyWrites input items) ∧
      DecodeNativeResult items (rlp_decode input items.bytes) s e := by
  let s := initial.cpu
  have machine : Entry (.decode encoded items off input) p authority initial := entry.2.2.2.2
  have arg0 : s.reg 10#5 = encoded.base := machine.registers ⟨0,by change 0 < 2; decide⟩
  have arg1 : s.reg 11#5 = items.base := machine.registers ⟨1,by change 1 < 2; decide⟩
  have layout : ByteListAt s.mem.read8 encoded off input := entry.2.1.1
  have offset : WordAt s.mem.read8 (s.reg 10#5) 8 off := arg0.symm ▸ layout.1.2.2.2.2.1
  have length : WordAt s.mem.read8 (s.reg 10#5) 16 input.size := arg0.symm ▸ layout.1.2.2.2.2.2
  have pc : s.pc = decodeAt p.code.base 0 := by simpa [decodeAt] using machine.pc
  by_cases empty : input.size = 0
  · have zero : s.mem.read64 (s.reg 10#5+16#64) = 0#64 := by simpa only [empty] using read_word_at length
    obtain ⟨loc,mem⟩ := decode_empty_open s zero
    refine ⟨applySites s decodeOpen,.empty,?_,?_,?_,?_⟩
    · simpa only [decodeBodyRows,if_pos empty] using DecodeSetupBlock.control .input pc
    · simpa only [pc,decodeAt,DecodeExit.offset,BitVec.add_zero] using loc
    · simpa only [decodeBodyWrites,if_pos empty,ARM64.applyDecodeWrites,List.foldl_nil] using mem
    · simp [rlp_decode,empty,DecodeNativeResult,DecodeExit.status]
  · let w : DecodeWorld := ⟨p.code.base,encoded.base+BitVec.ofNat 64 off,input,items,p.footprint (.decode encoded items off input),length.1⟩
    have arena := decode_caller_arena entry
    obtain ⟨first,mem,H,mode⟩ := decode_prepare (w:=w) pc offset length (by change 0 < input.size; omega)
      (congrArg (·+BitVec.ofNat 64 off) arg0) arg1 arena
    let mid := applySites s (decodePrepareRows items.bytes)
    have run := decode_scan w mid 0 input.size (Nat.le_refl _) (Nat.zero_le _) [] #[] #[] true H mode
    obtain ⟨e,atExit,valid⟩ := run.exit
    refine ⟨decodeWalk mid (decodeBodyParts input items),e,?_,atExit,?_,?_⟩
    · rw [decodeBodyRows,if_neg empty]
      exact first.append (decode_walk_control run.ready)
    · change (decodeWalk mid (decodeBodyParts input items)).mem = _
      have effect := run.memory
      rw [decodeBodyWrites,if_neg empty]
      exact effect.trans (congrArg (fun m => ARM64.applyDecodeWrites items.base m _) mem)
    · rw [rlp_decode,if_neg empty]
      exact valid

end Rlp.RISCV64
