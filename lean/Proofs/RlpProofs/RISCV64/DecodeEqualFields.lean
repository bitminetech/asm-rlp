import RlpProofs.RISCV64.DecodePublicTrace
import RlpProofs.RISCV64.DecodeFrame
import RlpProofs.RISCV64.LinkedTraceRecover
import RlpProofs.RISCV64.Expected

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Event)
open Rlp.Layout Rlp.Reference

set_option maxHeartbeats 1200000

private theorem decode_call {c : Call} (f : Rlp.Baseline.function c = .decode) :
    ∃ encoded items offset bytes, c = .decode encoded items offset bytes := by
  cases c <;> simp [Rlp.Baseline.function] at f
  exact ⟨_,_,_,_,rfl⟩

private theorem decode_same {c d : Call} (left : Rlp.Baseline.function c = .decode)
    (right : Rlp.Baseline.function d = .decode) (same : c.samePublic d) : c = d := by
  obtain ⟨_,_,_,_,rfl⟩ := decode_call left
  obtain ⟨_,_,_,_,rfl⟩ := decode_call right
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  rfl

private theorem decode_stack_trace {trace : List Event} {sp : Addr} (constant : ∀ e ∈ trace, e.sp = sp) :
    trace.map Event.sp = List.replicate trace.length sp := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,constant e List.mem_cons_self,
      ih (fun x h => constant x (List.mem_cons_of_mem _ h))]

/-- Refinement of the distributed RV64 decoder, including failure writes,
    temporal memory permissions and the full observed Sail instruction trace. -/
theorem decode_equal_fields
    (runUnder : ∀ {encoded items : Region} {off : Nat} {input : ByteArray} {p : Rlp.Baseline.Placement} {auth : Crypto.Baseline.Authority} {state : State},
      Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth state →
      ∀ {advance : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory},
        Crypto.Baseline.Preserves (p.footprint (.decode encoded items off input)) advance →
        ∃ out events, DecodeRun encoded items off input p auth advance state out events) : Expected.rlp_decode := by
  constructor
  · intro c p auth s schedule entry keep
    obtain ⟨encoded,items,off,bytes,rfl⟩ := decode_call entry.1
    let c := Call.decode encoded items off bytes
    obtain ⟨out,trace,run⟩ := runUnder entry keep
    have sized : Sized s.cpu.mem.read8 items := entry.2.1.2
    have fixed := entry.2.2.1.2.2.2.2.2.1.2
    have mutable : items ∈ p.stack :: c.mutableRegions := by simp [c,Call.mutableRegions]
    have outside {addr} (held : p.footprint c addr) (apart : ¬items.Contains addr) :
        target.memory out addr = target.memory s addr :=
      (run.memory addr held).trans (decode_serial_outside s.cpu.mem bytes sized.1 apart)
    refine ⟨out,trace,run.actual,run.returned,run.result,run.budget,run.safe,run.effects,run.timing,?_,?_,?_⟩
    · refine ⟨run.result,?_⟩
      intro addr header
      have room := sized.2.2.1
      have inside : items.Contains addr := by
        change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat+8 at header
        change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat + items.bytes
        omega
      exact (run.memory addr ⟨items,by simp [c,Call.mutableRegions],inside⟩).trans (decode_serial_size_word _ bytes sized header)
    · intro region member addr inside
      exact outside ⟨region,by simp [c,member],inside⟩
        (fun hit => fixed items mutable region (List.mem_cons_of_mem _ member) addr ⟨hit,inside⟩)
    · intro addr inside
      exact outside ⟨p.code,by simp,inside⟩ (fun hit => fixed items mutable p.code List.mem_cons_self addr ⟨hit,inside⟩)
  · intro c p auth s entry out trace actual addr _ apart
    obtain ⟨encoded,items,off,bytes,rfl⟩ := decode_call entry.1
    obtain ⟨final,_,run⟩ := runUnder entry (advance:=fun _ m => m) (fun _ _ _ _ => rfl)
    have same : out = final := congrArg Prod.fst (Option.some.inj (actual.symm.trans run.actual))
    subst out
    change final.cpu.mem.read8 addr = s.cpu.mem.read8 addr
    rw [run.idle rfl]
    exact decode_serial_outside _ bytes entry.2.1.2.1 (apart items (by simp [Call.mutableRegions]))
  · intro c d p auth s u ex ey left right same keepX keepY x tx y ty runX runY
    obtain rfl := decode_same left.1 right.1 same
    obtain ⟨encoded,items,off,bytes,rfl⟩ := decode_call left.1
    obtain ⟨f,first,rx⟩ := runUnder left keepX
    obtain ⟨g,last,ry⟩ := runUnder right keepY
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (runX.symm.trans rx.actual))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (runY.symm.trans ry.actual))
    have shape := rx.shape.trans ry.shape.symm
    have length : _ := congrArg List.length shape
    simp only [List.length_map] at length
    have leftMachine := left.2.2.2.2
    have rightMachine := right.2.2.2.2
    have sameSP := leftMachine.sp.trans rightMachine.sp.symm
    have stackEquiv := (decode_stack_trace rx.stack).trans ((congrArg₂ List.replicate length sameSP).trans (decode_stack_trace ry.stack).symm)
    refine ⟨linked_events_equal_from_core leftMachine.image rightMachine.image leftMachine.pc rx.effects rx.timing ry.timing stackEquiv shape,?_⟩
    have leftResult := rx.result
    have rightResult := ry.result
    cases ref : rlp_decode bytes items.bytes with
    | error err =>
      simp only [Call.resultAt,ref] at leftResult rightResult
      exact leftResult.trans rightResult.symm
    | ok rows =>
      simp only [Call.resultAt,ref] at leftResult rightResult
      exact leftResult.1.trans rightResult.1.symm
  · intro c d p auth s u ex ey left right same keepX keepY x tx y ty runX runY region member addr inside _ before
    obtain rfl := decode_same left.1 right.1 same
    obtain ⟨encoded,items,off,bytes,rfl⟩ := decode_call left.1
    have isItems : region = items := by simpa [Call.mutableRegions] using member
    subst region
    obtain ⟨f,first,rx⟩ := runUnder left keepX
    obtain ⟨g,last,ry⟩ := runUnder right keepY
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (runX.symm.trans rx.actual))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (runY.symm.trans ry.actual))
    have held : p.footprint (.decode encoded items off bytes) addr := ⟨items,by simp [Call.mutableRegions],inside⟩
    exact (rx.memory addr held).trans ((ARM64.applyDecodeWrites_sameByte items.base (decodeBodyWrites bytes items) before).trans (ry.memory addr held).symm)

end Rlp.RISCV64
