import RlpProofs.ARM64.Arithmetic
import RlpProofs.ARM64.Fragment
import Proofs.ARM64.ImportedArithmetic
import Proofs.ARM64.ImportedTraceRelation

namespace Rlp.ARM64

inductive HeaderSite where
  | byteString
  | list
  deriving DecidableEq

def HeaderSite.offset : HeaderSite → Nat
  | .byteString => 0x2a8
  | .list => 0x304

def HeaderSite.source : HeaderSite → Arm64.Reg
  | .byteString => .x11
  | .list => .x13

def HeaderSite.instructions (site : HeaderSite) : List Arm64.Instr :=
  [.dataProc1 .W64 .CLZ .x14 site.source,
   .addSubShift .W64 .SUB .x14 .xzr .x14 .LSL 0,
   .addSubImm .W64 .ADD .x14 .x14 71 false,
   .bitfield .W64 .UBFM .x14 .x14 3 63,
   .addSubImm .W64 .ADD .x14 .x14 1 false,
   .addSubImm .W64 .SUBS .xzr site.source 56 false,
   .condSelect .W64 .CSINC .x14 .x14 .xzr .CS]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem HeaderSite.checked (site : HeaderSite) : CheckedFragment site.offset site.instructions := by
  cases site <;> simp only [HeaderSite.offset, HeaderSite.instructions, HeaderSite.source]
  all_goals repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog state; cases state; exact ⟨rfl, rfl, rfl⟩)
    | decide +kernel

private theorem shiftRight3 (dst source : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst source 3 63 = source >>> 3 := by
  simp (config := {decide := true}) [Arm64.evalBitfield]

private theorem header_bias (zeros : BitVec 64) :
    -zeros + 71#64 = 71#64 - zeros := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_comm]

private theorem cmp56_carry (x : BitVec 64) :
    (Arm64.AddWithCarry64 x 18446744073709551559#64 true).2.c = decide (56 ≤ x.toNat) :=
  Crypto.ARM64.Imported.carry64_sub_ge x 56#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem HeaderSite.computes (site : HeaderSite) (base : Addr) (state : Arm64.State) :
    (executeFragment (program base) state site.instructions).readReg64 .x14 =
      headerArithmetic (state.readReg64 site.source) := by
  cases site <;>
    simp (config := {decide := true}) [executeFragment, HeaderSite.instructions, HeaderSite.source,
      Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.execCondSelect,
      Arm64.ConditionHolds, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Crypto.ARM64.Imported.addWithCarry64_sub, unsigned_add_result, headerArithmetic, shiftRight3]
  all_goals simp only [cmp56_carry, decide_eq_true_eq, header_bias, Arm64.Reg.x11, Arm64.Reg.x13]
  all_goals split_ifs <;> first | rfl | omega

private theorem HeaderSite.retains (site : HeaderSite) (base : Addr) (state : Arm64.State) :
    KeepsRegs measureRegs state (executeFragment (program base) state site.instructions) := by
  intro r kept
  simp [measureRegs] at kept
  rcases kept with rfl | rfl | rfl | rfl | rfl <;> cases site <;>
    simp (config := {decide := true}) [executeFragment, HeaderSite.instructions, HeaderSite.source,
      Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.Reg.x14]

theorem HeaderSite.source_preserved (site : HeaderSite) (base : Addr) (state : Arm64.State) :
    (executeFragment (program base) state site.instructions).readReg64 site.source =
      state.readReg64 site.source := by
  cases site <;>
    simp (config := {decide := true}) [executeFragment, HeaderSite.instructions, HeaderSite.source,
      Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.Reg.x11, Arm64.Reg.x13, Arm64.Reg.x14]

/-- Both assembly expansions of HEADER_SIZE retire the exact seven decoded
words, compute the RLP header size, preserve memory, and reach the next instruction. -/
theorem HeaderSite.execute (site : HeaderSite) {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    let after := executeFragment (program base) state site.instructions
    Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.status = .Running ∧
      after.pc = base + BitVec.ofNat 64 (site.offset + 28) ∧ after.sp = state.sp ∧
      KeepsRegs measureRegs state after ∧
      (after.readReg64 .x14).toNat = if (state.readReg64 site.source).toNat < 56 then 1
        else 2 + (state.readReg64 site.source).toNat.log2 / 8 := by
  obtain ⟨steps, memory, status, next⟩ := CheckedFragment.executes site.checked pc loaded running
  have size : site.instructions.length = 7 := by cases site <;> rfl
  rw [size] at next
  have stack : (executeFragment (program base) state site.instructions).sp = state.sp := by
    cases site <;> cases state <;> rfl
  exact ⟨steps, memory, status, next, stack, site.retains base state,
    by rw [site.computes, headerArithmetic_size]⟩

end Rlp.ARM64
