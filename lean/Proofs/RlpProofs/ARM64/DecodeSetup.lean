import RlpProofs.ARM64.MeasurePath

namespace Rlp.ARM64
open Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def initOps : List Arm64.Instr := [
  .addSubImm .W64 .SUBS .x5 .x5 24 false,
  .condSelect .W64 .CSEL .x5 .xzr .x5 .CC,
  .bitfield .W64 .UBFM .x5 .x5 5 63,
  .moveWide .W64 .MOVZ .x6 0 0,
  .moveWide .W64 .MOVZ .x7 0 0,
  .logicalShift .W64 .ORR .x8 .xzr .x3 .LSL 0,
  .moveWide .W64 .MOVN .x9 0 0,
  .moveWide .W64 .MOVZ .x10 1 0]

private theorem init_checked : CheckedFragment 0x18 initOps := by
  unfold initOps
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

private theorem lsr5 (dst x : Addr) : Arm64.evalBitfield .W64 .UBFM dst x 5 63 = x >>> 5 := by
  simp (config := {decide := true}) [Arm64.evalBitfield]

private theorem capacity (word : Addr) :
    ((if 24 ≤ word.toNat then word-24 else 0) >>> 5).toNat = recordsThatFit word.toNat := by
  by_cases ample : 24 ≤ word.toNat
  · rw [if_pos ample,BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le (by exact ample)]
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  · simp [ample,recordsThatFit,show word.toNat-24=0 by omega]

structure DecodeInitialized (before after : Arm64.State) : Prop where
  slots : (after.readReg64 .x5).toNat = recordsThatFit (before.readReg64 .x5).toNat
  records : after.readReg64 .x6 = 0
  cursor : after.readReg64 .x7 = 0
  limit : after.readReg64 .x8 = before.readReg64 .x3
  parent : after.readReg64 .x9 = -1
  root : after.readReg64 .x10 = 1
  output : after.readReg64 .x1 = before.readReg64 .x1
  input : after.readReg64 .x2 = before.readReg64 .x2
  bytes : after.readReg64 .x3 = before.readReg64 .x3
  table : after.readReg64 .x4 = before.readReg64 .x4
  stack : after.sp = before.sp
  registers : nonvolatile after = nonvolatile before
  vectors : after.vregs = before.vregs

private theorem init_values (base : Addr) (s : Arm64.State) :
    DecodeInitialized s (executeFragment (program base) s initOps) := by
  have subtract : (Arm64.AddWithCarry64 (s.readReg64 .x5) 18446744073709551591#64 true).1 =
      s.readReg64 .x5-24 := addWithCarry64_sub _ 24#64
  have carry : (Arm64.AddWithCarry64 (s.readReg64 .x5) 18446744073709551591#64 true).2.c =
      decide (24 ≤ (s.readReg64 .x5).toNat) := carry64_sub_ge _ 24#64
  constructor
  · have cap := capacity (s.readReg64 .x5)
    by_cases enough : 24 ≤ (s.readReg64 .x5).toNat
    all_goals
      simp (config := {decide := true}) [executeFragment, initOps, Arm64.Program.evalInst,Arm64.execInstWithSvc,
        Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execCondSelect,Arm64.ConditionHolds,
        Arm64.execBitfield,lsr5,Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,
        Arm64.State.readReg,Arm64.State.writeReg,Arm64.shiftVal,Arm64.shift64,subtract,carry,enough,
        Arm64.Reg.x5,Arm64.Reg.x6,Arm64.Reg.x7,Arm64.Reg.x8,Arm64.Reg.x9,Arm64.Reg.x10] at cap ⊢
      exact cap
  all_goals first
    | rfl
    | simp (config := {decide := true}) [executeFragment,initOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
        Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execCondSelect,Arm64.execBitfield,
        Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
        Arm64.State.readReg,Arm64.State.writeReg,Arm64.Reg.x3,
        Arm64.Reg.x5,Arm64.Reg.x6,Arm64.Reg.x7,Arm64.Reg.x8,Arm64.Reg.x9,Arm64.Reg.x10]

theorem decode_initialize {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x18) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 8 ∧ trace = decodeStraight (base+0x18) s.sp 8 ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.pc = base+0x38 ∧ DecodeInitialized s t := by
  have permitted : ∀ inst ∈ initOps, instructionClass inst = true ∧
      (∀ q, dataAccesses inst q = []) ∧ (∀ q, returnsTo inst q ret = false) := by
    intro inst member
    simp only [initOps,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨trace,path,length,_,shape⟩ := init_checked.trace (by decide +kernel) permitted pc mapped live code
  obtain ⟨_,mem,status,exit⟩ := init_checked.executes pc mapped live
  exact ⟨_,trace,path,length,by rw [shape,←pc]; rfl,mem,status,exit,init_values base s⟩

end Rlp.ARM64
