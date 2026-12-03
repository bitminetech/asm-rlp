import RlpProofs.X86_64.DecodeRows
import RlpProofs.X86_64.DecodeStack
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64
open X86
open Crypto.Baseline (Authority)
open Rlp.Baseline (Entry Placement)
open Rlp.Layout (Call)

def DecodeRow.after (row : DecodeRow) (s : Cpu) : Cpu :=
  match row.form with
  | .branch _ _ | .jump _ => {s with rip := targetRip s row.width row.form}
  | _ => X86.step ⟨row.form.operation,row.width⟩ s

def DecodeRow.event (row : DecodeRow) (s : Cpu) := observation row.form row.width s

/-- A checked relative target lands inside the caller's canonical mapped
    executable image at the same load address used for the instruction fetch. -/
theorem DecodeRow.semantic {c : Call} {p : Placement} {auth : Authority} {entryCPU s : Cpu}
    (entry : Entry target .decode c p auth entryCPU) (row : DecodeRow)
    (checked : row.checked = true) (pc : s.rip = p.code.base + BitVec.ofNat 64 row.offset) (running : s.ms = none) :
    X86.step ⟨row.form.operation,row.width⟩ s = row.after s := by
  obtain ⟨off,width,form⟩ := row
  have targetOK (disp : Val) (inside : (BitVec.ofNat 64 (off+width)+disp).toNat < image.size) :
      canonical (s.rip+BitVec.ofNat 64 width+disp) = true := by
    let n := (BitVec.ofNat 64 (off+width)+disp).toNat
    have eq : s.rip+BitVec.ofNat 64 width+disp = p.code.base+BitVec.ofNat 64 n := by
      change s.rip = p.code.base+BitVec.ofNat 64 off at pc
      simp only [n,BitVec.ofNat_toNat,BitVec.setWidth_eq,pc,BitVec.ofNat_add,BitVec.add_assoc]
    rw [eq]
    exact entry.2.2.2.2.canonicalFootprint _ ⟨p.code,by simp,
      code_address entry.2.2.1.1 (inside.trans_le entry.2.2.2.2.codeSize)⟩
  cases form <;> try rfl
  case jump disp =>
    simp only [DecodeRow.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact step_jmp_rel disp running (targetOK disp checked.2)
  case branch cc disp =>
    simp only [DecodeRow.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
    apply step_jcc cc disp running
    exact fun _ => targetOK disp checked.2

theorem DecodeRow.step {c : Call} {p : Placement} {auth : Authority} {entryCPU s : Cpu}
    (entry : Entry target .decode c p auth entryCPU) (row : DecodeRow)
    (checked : row.checked = true) (pc : s.rip = p.code.base + BitVec.ofNat 64 row.offset)
    (loaded : ImageLoaded p.code.base s.mem) (running : s.ms = none) (retired : (row.after s).ms = none)
    (grants : (row.event s).accesses.all (permits auth) = true) :
    stepLoaded p.code.base (permits auth) s = some (row.form,row.event s,row.after s) := by
  have actual := row.semantic entry checked pc running
  simp only [DecodeRow.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
  have decoded := checked.1
  simpa only [actual,DecodeRow.event] using stepLoaded_of_image loaded pc decoded running grants (actual.symm ▸ retired)

def decodeAfter (s : Cpu) : List DecodeRow → Cpu
  | [] => s
  | row::rows => decodeAfter (row.after s) rows

def decodeEvents (s : Cpu) : List DecodeRow → List Event
  | [] => []
  | row::rows => row.event s :: decodeEvents (row.after s) rows

theorem decodeAfter_append (s : Cpu) (left right : List DecodeRow) :
    decodeAfter s (left++right) = decodeAfter (decodeAfter s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons row rows ih => exact ih (row.after s)

theorem decodeEvents_append (s : Cpu) (left right : List DecodeRow) :
    decodeEvents s (left++right) = decodeEvents s left ++ decodeEvents (decodeAfter s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons row rows ih => exact congrArg (row.event s :: ·) (ih (row.after s))

end Rlp.X86_64
