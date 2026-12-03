import RlpProofs.RISCV64.BorrowReplay
import RlpProofs.RISCV64.ControlCode
import RlpProofs.RISCV64.MeasureReturn

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Preserves Memory)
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

private theorem site_width {r : Routine} {off : Nat} {op : Op}
    (parsed : r.opAt off = some op) : op.width ≤ 4 := by
  obtain ⟨loc⟩ := Routine.site parsed
  have member : loc.bytes ∈ r.instructions :=
    (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have shape := r.packed loc.bytes member
  rw [← loc.size]
  unfold ChunkPacked at shape
  split at shape <;> omega

theorem ControlPath.widths {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out) : ∀ row ∈ rows, row.2.width ≤ 4 := by
  induction path with
  | nil => simp
  | cons pc parsed rest ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact site_width parsed
    · exact ih row later

/-- Keep the arithmetic trace and the final result related to the actual Sail
    run under an arbitrary schedule preserving the call's footprint. Code
    alignment, execute grants and fetch padding follow from the linked image. -/
theorem ControlPath.runArchSail {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {authority : Authority} {state : State} {before out : CPU} {rows : List (CPU × Op)}
    (entry : Entry c p authority state)
    (path : ControlPath r p.code.base state.cpu rows before)
    {retAt : Nat} (retSite : r.opAt retAt = some measureRet)
    (atRet : before.pc = r.address p.code.base + BitVec.ofNat 64 retAt)
    (callerOutside : ¬p.code.Contains p.returnAddress)
    (outState : measureRet.step before = out) (returned : out.pc = p.returnAddress)
    (data : ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, a.isData = true →
      a.permitted row.1.mem = true ∧ a.Within (p.footprint c))
    {advance : Nat → Memory → Memory} (preserve : Preserves (p.footprint c) advance)
    {fuel : Nat} (budget : rows.length + 1 ≤ fuel) :
    let trace := (rows.map fun row => observation row.2 row.1) ++ [observation measureRet before]
    ∃ final, target.run p authority advance fuel state = some (final, trace) ∧
      BorrowAgreement (p.footprint c) out final.cpu ∧ StateAgrees final.machine final.cpu := by
  let P := p.footprint c
  have complete := path.append (ControlPath.cons atRet retSite (.nil _))
  have code := complete.code_permissions entry.image entry.baseAligned (entry.code r)
  have prefixes (row : CPU × Op) (member : row ∈ rows) := code row (List.mem_append_left _ member)
  have retCode := code (before, measureRet) (List.mem_append_right _ List.mem_cons_self)
  have ending : p.code.Contains before.pc := by rw [atRet]; exact entry.code r retAt (Routine.offset_bound retSite)
  have noEarly := path.noCallerReturn entry.code ending callerOutside
  have inside (row : CPU × Op) (member : row ∈ rows) : ∀ a ∈ row.2.accesses row.1, a.Within P := by
    exact rowScope (prefixes row member).2.2 (path.widths row member) (fun a h kind => (data row member a h kind).2)
  have safe (row : CPU × Op) (member : row ∈ rows) :
      row.1.pc.toNat % 2 = 0 ∧
      (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
      (∀ a ∈ row.2.accesses row.1, a.Within P) ∧
      (Access.fetch row.1.pc 2).Within P ∧
      atCallerReturn p row.2 (row.2.step row.1) = false := by
    have fetch := prefixes row member
    refine ⟨fetch.1, ?_, inside row member, ?_, noEarly row member⟩
    · apply List.all_eq_true.mpr
      intro a seen
      cases h : a.isData with
      | true => exact (data row member a seen h).1
      | false => simpa only [onlyFirstFetch row.2 row.1 a seen h] using fetch.2.1
    · intro i within
      exact ⟨p.code, List.mem_cons_self, fetch.2.2 i (by change i < 2 at within; omega)⟩
  have lastScope : (Access.fetch before.pc 2).Within P := by
    intro i within
    exact ⟨p.code, List.mem_cons_self, retCode.2.2 i (by change i < 2 at within; omega)⟩
  have lastValid (tick : Nat) (t : CPU) (related : BorrowAgreement P before t) :
      ∃ final, ReturnPath p advance tick t [observation measureRet before] final ∧
        BorrowAgreement P out final := by
    let live := resumedCPU advance tick t
    have related' : BorrowAgreement P before live := resumeAgreement preserve related tick
    have ready : Ready p.code.base live measureRet := by
      refine ⟨⟨r, retAt, related'.pc.symm.trans atRet, retSite⟩, related'.pc ▸ retCode.1, ?_⟩
      change ([Access.fetch live.pc 2].all (Access.permitted live.mem)) = true
      have granted : (Access.fetch live.pc 2).permitted live.mem = true := by
        rw [← related'.pc, ← Access.permitted_agrees _ _ _ P related'.memory lastScope]
        exact retCode.2.1
      simp [granted]
    have agreement := measureRet.step_agree related' (fun a seen => by
      change a ∈ [Access.fetch before.pc 2] at seen
      simpa [List.mem_singleton.mp seen] using lastScope)
    have nextPC : (measureRet.step live).pc = p.returnAddress := agreement.pc.symm.trans (outState ▸ returned)
    have finished : atCallerReturn p measureRet (measureRet.step live) = true := by
      change (true && ((measureRet.step live).pc == p.returnAddress)) = true
      simp [nextPC]
    have sameEvent := observation_agree measureRet related' lastScope
    refine ⟨measureRet.step live, ?_, outState ▸ agreement⟩
    rw [sameEvent]
    exact .last ready finished
  obtain ⟨expected, symbolic, result⟩ :=
    path.borrowed_return preserve safe (BorrowAgreement.refl P state.cpu) lastValid
  have footprints : ∀ e ∈ ((rows.map fun row => observation row.2 row.1) ++ [observation measureRet before]),
      ∀ a ∈ e.reads ++ e.writes, P a := by
    intro e member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨row, rowMember, rfl⟩ := List.mem_map.mp earlier
      exact data_of_observation (inside row rowMember)
    · obtain rfl := List.mem_singleton.mp later
      exact data_of_observation (fun a seen => by
        change a ∈ [Access.fetch before.pc 2] at seen
        simpa [List.mem_singleton.mp seen] using lastScope)
  obtain ⟨machine, executed, stateMatches⟩ := symbolic.runSail preserve entry.placement entry.image
    footprints entry.board entry.view (by simpa using budget)
  exact ⟨⟨expected, machine⟩, executed, result, stateMatches⟩

#print axioms ControlPath.runArchSail


/-- For an idle external schedule the exact linked serial CPU state is
    preserved as well as its architectural observations. -/
theorem ControlPath.runIdleSail {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {authority : Authority} {state : State} {before out : CPU} {rows : List (CPU × Op)}
    (entry : Entry c p authority state)
    (path : ControlPath r p.code.base state.cpu rows before)
    {retAt : Nat} (retSite : r.opAt retAt = some measureRet)
    (atRet : before.pc = r.address p.code.base + BitVec.ofNat 64 retAt)
    (callerOutside : ¬p.code.Contains p.returnAddress)
    (outState : measureRet.step before = out) (returned : out.pc = p.returnAddress)
    (data : ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, a.isData = true →
      a.permitted row.1.mem = true ∧ a.Within (p.footprint c))
    {fuel : Nat} (budget : rows.length + 1 ≤ fuel) :
    let trace := (rows.map fun row => observation row.2 row.1) ++ [observation measureRet before]
    ∃ m, target.run p authority (fun _ bytes => bytes) fuel state = some (⟨out, m⟩, trace) ∧
      StateAgrees m out := by
  let P := p.footprint c
  have complete := path.append (ControlPath.cons atRet retSite (.nil _))
  have code := complete.code_permissions entry.image entry.baseAligned (entry.code r)
  have prefixInfo (row : CPU × Op) (member : row ∈ rows) := code row (List.mem_append_left _ member)
  have retCode := code (before, measureRet) (List.mem_append_right _ List.mem_cons_self)
  have ending : p.code.Contains before.pc := by rw [atRet]; exact entry.code r retAt (Routine.offset_bound retSite)
  have noEarly := path.noCallerReturn entry.code ending callerOutside
  have inside (row : CPU × Op) (member : row ∈ rows) : ∀ a ∈ row.2.accesses row.1, a.Within P :=
    rowScope (prefixInfo row member).2.2 (path.widths row member) (fun a h kind => (data row member a h kind).2)
  have safe (row : CPU × Op) (member : row ∈ rows) :
      row.1.pc.toNat % 2 = 0 ∧
      (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
      atCallerReturn p row.2 (row.2.step row.1) = false := by
    have fetch := prefixInfo row member
    refine ⟨fetch.1, ?_, noEarly row member⟩
    apply List.all_eq_true.mpr
    intro a seen
    cases h : a.isData with
    | true => exact (data row member a seen h).1
    | false => simpa only [onlyFirstFetch row.2 row.1 a seen h] using fetch.2.1
  have lastScope : (Access.fetch before.pc 2).Within P := by
    intro i within
    exact ⟨p.code, List.mem_cons_self, retCode.2.2 i (by change i < 2 at within; omega)⟩
  have ready : Ready p.code.base before measureRet := by
    refine ⟨⟨r, retAt, atRet, retSite⟩, retCode.1, ?_⟩
    change ([Access.fetch before.pc 2].all (Access.permitted before.mem)) = true
    simp [show (Access.fetch before.pc 2).permitted before.mem = true from retCode.2.1]
  have returns : atCallerReturn p measureRet (measureRet.step before) = true := by
    change (true && ((measureRet.step before).pc == p.returnAddress)) = true
    simp [outState, returned]
  have last := ReturnPath.last (p := p) (advance := fun _ bytes => bytes) (tick := rows.length)
    (s := before) (op := measureRet) (by simpa only [resumeIdle] using ready)
    (by simpa only [resumeIdle] using returns)
  have symbolic := path.prependReturn 0 safe (by simpa only [resumeIdle, Nat.zero_add] using last)
  have footprints : ∀ e ∈ ((rows.map fun row => observation row.2 row.1) ++ [observation measureRet before]),
      ∀ a ∈ e.reads ++ e.writes, P a := by
    intro e member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨row, rowMember, rfl⟩ := List.mem_map.mp earlier
      exact data_of_observation (inside row rowMember)
    · obtain rfl := List.mem_singleton.mp later
      exact data_of_observation (fun a seen => by
        change a ∈ [Access.fetch before.pc 2] at seen
        simpa [List.mem_singleton.mp seen] using lastScope)
  obtain ⟨actual, executed, agree⟩ := symbolic.runSail (fun _ _ _ _ => rfl) entry.placement entry.image
    footprints entry.board entry.view (by simpa using budget)
  exact ⟨actual, by simpa only [outState] using executed, outState ▸ agree⟩

#print axioms ControlPath.runIdleSail


theorem ControlPath.all_grants {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {authority : Authority} {state : State} {out : CPU} {rows : List (CPU × Op)}
    (entry : Entry c p authority state)
    (path : ControlPath r p.code.base state.cpu rows out)
    (data : ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, a.isData = true →
      a.permitted row.1.mem = true) :
    ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true := by
  have image := path.code_permissions entry.image entry.baseAligned (entry.code r)
  intro row seen
  have fetch := (image row seen).2.1
  apply List.all_eq_true.mpr
  intro a member
  cases h : a.isData with
  | true => exact data row seen a member h
  | false => simpa only [onlyFirstFetch row.2 row.1 a member h] using fetch

#print axioms ControlPath.all_grants

end Rlp.RISCV64
