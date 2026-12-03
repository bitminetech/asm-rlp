import RlpProofs.RISCV64.ScopedControl

import RlpProofs.RISCV64.NestedGrants
import RlpProofs.RISCV64.CompleteSail

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Preserves Memory)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Placement Event)

private theorem onlyFirstFetch (op : Op) (s : CPU) (a : Access) (seen : a ∈ op.accesses s)
    (code : a.isData = false) : a = Access.fetch s.pc op.width := by
  cases op with
  | shiftRight d x y =>
    exact List.mem_singleton.mp seen
  | core poly =>
    cases poly with
    | core chacha =>
      cases chacha with
      | core hmac =>
        cases hmac with
        | scalar i =>
          cases i with
          | mk i width =>
            cases i <;> simp [Op.accesses, Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
              Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
              Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
              Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses] at seen ⊢
            all_goals
              first
              | exact seen
              | rcases seen with rfl | rfl
                · rfl
                · cases code
        | _ => all_goals exact List.mem_singleton.mp seen
      | _ => all_goals exact List.mem_singleton.mp seen
    | _ => all_goals exact List.mem_singleton.mp seen

private theorem rowScope {c : Rlp.Layout.Call} {p : Placement} {row : CPU × Op}
    (instruction : ∀ i < 4, p.code.Contains (row.1.pc + BitVec.ofNat 64 i))
    (width : row.2.width ≤ 4)
    (data : ∀ a ∈ row.2.accesses row.1, a.isData = true → a.Within (p.footprint c))
    (a : Access) (seen : a ∈ row.2.accesses row.1) : a.Within (p.footprint c) := by
  cases h : a.isData with
  | true => exact data a seen h
  | false =>
    rw [onlyFirstFetch row.2 row.1 a seen h]
    intro i inside
    exact ⟨p.code, List.mem_cons_self, instruction i (Nat.lt_of_lt_of_le inside width)⟩

private theorem data_of_observation {P : Addr → Prop} {op : Op} {s : CPU}
    (scope : ∀ a ∈ op.accesses s, a.Within P) :
    ∀ q ∈ (observation op s).reads ++ (observation op s).writes, P q := by
  intro q seen
  simp only [observation, List.mem_append, List.mem_flatMap] at seen
  rcases seen with ⟨a, source, byte⟩ | ⟨a, source, byte⟩
  · cases a with
    | read base width =>
      obtain ⟨i, inside, rfl⟩ := List.mem_map.mp byte
      exact scope _ source i (List.mem_range.mp inside)
    | _ => cases byte
  · cases a with
    | write base width =>
      obtain ⟨i, inside, rfl⟩ := List.mem_map.mp byte
      exact scope _ source i (List.mem_range.mp inside)
    | _ => cases byte

/-- Facts needed to replay an architectural linked prefix in a larger call.
The final PC may be the internal continuation of a nested RET. -/
structure PrefixReadiness (c : Rlp.Layout.Call) (p : Placement) (rows : List (CPU × Op)) : Prop where
  safe : ∀ row ∈ rows, row.1.pc.toNat % 2 = 0 ∧
    (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
    (∀ a ∈ row.2.accesses row.1, a.Within (p.footprint c)) ∧
    (Access.fetch row.1.pc 2).Within (p.footprint c) ∧
    atCallerReturn p row.2 (row.2.step row.1) = false

theorem PrefixReadiness.footprint {c : Rlp.Layout.Call} {p : Placement} {rows : List (CPU × Op)}
    (ready : PrefixReadiness c p rows) :
    ∀ e ∈ rows.map (fun row => observation row.2 row.1), ∀ a ∈ e.reads ++ e.writes, p.footprint c a := by
  intro e observed
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp observed
  exact data_of_observation (ready.safe row member).2.2.1

theorem PrefixReadiness.allowed {c : Rlp.Layout.Call} {p : Placement} {rows : List (CPU × Op)}
    (ready : PrefixReadiness c p rows) :
    ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true :=
  fun row member => (ready.safe row member).2.1

theorem ControlPath.prefix_readiness {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {auth : Authority} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (image : LinkedImage p.code.base s)
    (grants : OperandGrants c p auth s)
    (place : p.valid c auth)
    (aligned : p.code.base.toNat % 4 = 0)
    (codeHeld : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
      p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j))
    (outside : p.code.Contains out.pc) (authorized : AuthorizedRows c p rows) :
    PrefixReadiness c p rows := by
  have code := path.code_permissions image aligned (codeHeld r)
  have data := path.data_grants_from grants place authorized
  have goes := path.noCallerReturn codeHeld outside place.2.2.2.1
  constructor
  intro row seen
  have here := code row seen
  have inside : ∀ a ∈ row.2.accesses row.1, a.Within (p.footprint c) :=
    rowScope here.2.2 (path.widths row seen) (fun a observed kind => (data row seen a observed kind).2)
  refine ⟨here.1, ?_, inside, ?_, goes row seen⟩
  · apply List.all_eq_true.mpr
    intro a observed
    cases isData : a.isData with
    | true => exact (data row seen a observed isData).1
    | false => simpa only [onlyFirstFetch row.2 row.1 a observed isData] using here.2.1
  · intro i smaller
    exact ⟨p.code, List.mem_cons_self, here.2.2 i (by change i < 2 at smaller; omega)⟩

/-- Close the outer call, taking a fresh environment step before the actual
retirement of RET and preserving the result on the original borrow. -/
theorem borrowed_last_return {r : Routine} {p : Placement} {P : Addr → Prop}
    {advance : Nat → Memory → Memory} (preserve : Preserves P advance)
    {tick : Nat} {before t : CPU} (related : BorrowAgreement P before t)
    {off : Nat} (atRet : before.pc = r.address p.code.base + BitVec.ofNat 64 off)
    (retSite : r.opAt off = some measureRet) (even : before.pc.toNat % 2 = 0)
    (permitted : (Access.fetch before.pc 2).permitted before.mem = true)
    (scope : (Access.fetch before.pc 2).Within P) (returns : (measureRet.step before).pc = p.returnAddress) :
    ∃ final, ReturnPath p advance tick t [observation measureRet before] final ∧
      BorrowAgreement P (measureRet.step before) final := by
  let live := resumedCPU advance tick t
  have related' : BorrowAgreement P before live := resumeAgreement preserve related tick
  have ready : Ready p.code.base live measureRet := by
    refine ⟨⟨r, off, related'.pc.symm.trans atRet, retSite⟩, related'.pc ▸ even, ?_⟩
    change ([Access.fetch live.pc 2].all (Access.permitted live.mem)) = true
    have granted : (Access.fetch live.pc 2).permitted live.mem = true := by
      rw [← related'.pc, ← Access.permitted_agrees _ _ _ P related'.memory scope]
      exact permitted
    simp [granted]
  have agreement := measureRet.step_agree related' (fun a seen => by
    change a ∈ [Access.fetch before.pc 2] at seen
    simpa [List.mem_singleton.mp seen] using scope)
  have nextPC : (measureRet.step live).pc = p.returnAddress := agreement.pc.symm.trans returns
  have finished : atCallerReturn p measureRet (measureRet.step live) = true := by
    change (true && ((measureRet.step live).pc == p.returnAddress)) = true
    simp [nextPC]
  have sameEvent := observation_agree measureRet related' scope
  refine ⟨measureRet.step live, ?_, agreement⟩
  rw [sameEvent]
  exact .last ready finished

#print axioms ControlPath.prefix_readiness
#print axioms borrowed_last_return

end Rlp.RISCV64
