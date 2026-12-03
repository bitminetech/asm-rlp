import RlpProofs.X86_64.MeasureHeader

namespace Rlp.X86_64

open X86

def HeaderSite.addOffset : HeaderSite → Nat
  | .leaf => 0x2fa
  | .list => 0x340

def HeaderSite.addSource : HeaderSite → GPR
  | .leaf => .r11
  | .list => .rax

private def HeaderSite.sumForm (site : HeaderSite) : Form :=
  .binary .add .q (.reg .rdi) (.reg site.addSource)

private def addLength (site : HeaderSite) (base : Val) (state : Cpu) : Cpu :=
  let left := state.regs.get .rdi
  let right := state.regs.get site.addSource
  { state with
    regs := state.regs.set .rdi (left + right)
    flags := Flags.add .q left right state.flags
    rip := base + BitVec.ofNat 64 (site.addOffset + 3) }

set_option maxRecDepth 10000 in
/-- Both actual finishing additions set RDI to the encoded length modulo
the word width and set CF exactly when the full length does not fit. -/
theorem measure_finish_add (site : HeaderSite) {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + BitVec.ofNat 64 site.addOffset) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + BitVec.ofNat 64 site.addOffset, 3⟩ = true) :
    stepLoaded base allowed state = some
      (site.sumForm, observation site.sumForm 3 state, addLength site base state) ∧
      ((addLength site base state).regs.get .rdi).toNat =
        ((state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat) % (2 ^ 64) ∧
      (addLength site base state).flags.cf =
        decide (2 ^ 64 ≤ (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat) := by
  have sem : X86.step ⟨site.sumForm.operation, 3⟩ state = addLength site base state := by
    change X86.step ⟨.bin .add .q (.reg .rdi) (.reg site.addSource), 3⟩ state = _
    rw [step_add_reg_reg .q .rdi site.addSource live, pc]
    simp [addLength, Flags.addResult, Cpu.getReg, BitVec.ofNat_add, BitVec.add_assoc]
  have decode : imageDecode site.addOffset = some (site.sumForm, 3) := by
    cases site <;> decide +kernel
  have actual := stepLoaded_of_image image pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using fetch)
    (by rw [sem]; exact live)
  rw [sem] at actual
  refine ⟨actual, ?_, ?_⟩
  · simp [addLength, BitVec.toNat_add]
  · simp [addLength, Flags.add, Flags.addCF, Value.uval, Size.bits]

end Rlp.X86_64
