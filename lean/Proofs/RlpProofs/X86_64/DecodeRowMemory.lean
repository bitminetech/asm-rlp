import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

/-- The only decoder instructions that modify memory are explicit MOV
    stores. The certificate checks this for every row of the linked loop. -/
def DecodeRow.storeForm (r : DecodeRow) : Bool :=
  match r.form with
  | .move _ (.imm _) _ => false
  | .move .. | .address .. | .zeroByte .. | .branch .. | .jump .. => true
  | .binary .cmp .. | .binary .test .. => true
  | .binary .add _ (.reg ..) _ | .binary .sub _ (.reg ..) _ | .binary .xor _ (.reg ..) _ => true
  | .count true _ (.reg ..) => true
  | .shift _ .q (.reg _ false) (.imm8 n) => decide (Flags.shiftCount .q n ≠ 0)
  | _ => false

def DecodeRow.writtenMem (r : DecodeRow) (s : Cpu) : Mem :=
  match r.form with
  | .move sz (.mem ea) src =>
    let next := s.rip + BitVec.ofNat 64 r.width
    s.mem.writeSize sz (ea.addr s next) (s.readOperand sz next src)
  | _ => s.mem

theorem decoder_store_forms (p : DecodePart) : (decoderBlock p).all DecodeRow.storeForm = true := by
  cases p <;> decide +kernel

theorem DecodeRow.updated_memory (r : DecodeRow) (s : Cpu) (known : r.storeForm = true) :
    (r.update s).mem = r.writtenMem s := by
  obtain ⟨off,n,f⟩ := r
  cases f <;> first | rfl | contradiction | skip
  case move sz dst src => cases dst <;> first | rfl | contradiction
  case binary k sz dst src =>
    cases k <;> cases dst <;> first | rfl | contradiction
  case count inc sz dst =>
    cases inc <;> cases dst <;> first | rfl | contradiction
  case shift k sz dst amt =>
    cases sz <;> cases dst <;> try contradiction
    rename_i reg hi
    cases hi <;> cases amt <;> try contradiction
    rename_i imm
    have nz : Flags.shiftCount .q imm ≠ 0 := of_decide_eq_true known
    simp only [DecodeRow.update,if_neg nz,shiftedReg,DecodeRow.writtenMem]

theorem DecodeRow.memory_outside (r : DecodeRow) (s : Cpu) (known : r.storeForm = true)
    (a : Val) (away : ∀ acc ∈ (r.event s).accesses, acc.kind = .write → a ∉ acc.addresses) :
    (r.update s).mem.read a = s.mem.read a := by
  rw [r.updated_memory s known]
  obtain ⟨off,n,f⟩ := r
  cases f <;> try rfl
  case move sz dst src =>
    cases dst <;> try rfl
    rename_i ea
    let addr := ea.addr s (s.rip+BitVec.ofNat 64 n)
    have store : Access.mk .write addr sz.bytes ∈ (observation (.move sz (.mem ea) src) n s).accesses := by
      simp [observation,decode_move_access,decoderOperand,addr]
    have absent := away _ store rfl
    apply writeN_frame
    intro j range eq
    exact absent (List.mem_map.mpr ⟨j,List.mem_range.mpr range,eq⟩)

end Rlp.X86_64
