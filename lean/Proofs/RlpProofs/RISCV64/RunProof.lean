import RlpProofs.RISCV64.Target
import RlpProofs.RISCV64.Images

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Preserves Memory)
open Rlp.Baseline (Event Placement)
open LeanRV64D (instruction FetchResult)

private theorem decodedWidth {bits : FetchResult} {m : Machine} {n : Nat} {res : DecodeResult}
    (decoded : decodeFetched m bits = some (n, res)) : fetchedBytes bits = n := by
  cases bits <;> simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at decoded
  all_goals exact decoded.1

/-- The symbolic instruction is at a checked linked site and every access
    is allowed in the resumed memory. -/
structure Ready (base : Addr) (s : CPU) (op : Op) : Prop where
  site : ∃ r : Routine, ∃ offset,
    s.pc = r.address base + BitVec.ofNat 64 offset ∧ r.opAt offset = some op
  aligned : s.pc.toNat % 2 = 0
  allowed : (op.accesses s).all (Access.permitted s.mem) = true

abbrev resumedCPU (advance : Nat → Memory → Memory) (tick : Nat) (s : CPU) : CPU :=
  s.write (overlayBytes (advance tick s.mem.read8) s.mem)

inductive ReturnPath (p : Placement) (advance : Nat → Memory → Memory) :
    Nat → CPU → List Event → CPU → Prop where
  | last {tick : Nat} {s : CPU} {op : Op}
      (ready : Ready p.code.base (resumedCPU advance tick s) op)
      (returned : atCallerReturn p op (op.step (resumedCPU advance tick s)) = true) :
      ReturnPath p advance tick s [observation op (resumedCPU advance tick s)]
        (op.step (resumedCPU advance tick s))
  | next {tick : Nat} {s out : CPU} {op : Op} {events : List Event}
      (ready : Ready p.code.base (resumedCPU advance tick s) op)
      (continues : atCallerReturn p op (op.step (resumedCPU advance tick s)) = false)
      (tail : ReturnPath p advance (tick + 1) (op.step (resumedCPU advance tick s)) events out) :
      ReturnPath p advance tick s (observation op (resumedCPU advance tick s) :: events) out

/-- Physical conditions on the linked text and on data accesses. Code
    padding is covered by the borrow and preserved by the memory schedule. -/
structure PlacementProof (p : Placement) (P : Addr → Prop) : Prop where
  held : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
    P (r.address p.code.base + BitVec.ofNat 64 j)
  window : ∀ r : Routine, RAMWindow (r.address p.code.base) (byteLength r.instructions + 2)
  ram : ∀ a, P a → RAMWindow a 1

theorem Entry.placement {c : Rlp.Layout.Call} {p : Placement} {authority : Crypto.Baseline.Authority}
    {state : State} (entry : Entry c p authority state) :
    PlacementProof p (p.footprint c) := by
  have held (r : Routine) (j : Nat) (inside : j < byteLength r.instructions + 2) :
      p.footprint c (r.address p.code.base + BitVec.ofNat 64 j) :=
    ⟨p.code, List.mem_cons_self, entry.code r j inside⟩
  refine ⟨held, ?_, entry.ram⟩
  intro r
  let base := r.address p.code.base
  let size := byteLength r.instructions + 2
  have first := entry.ram _ (held r 0 (by change 0 < size; omega))
  change RAMWindow (base + 0#64) 1 at first
  rw [BitVec.add_zero] at first
  change RAMWindow base size
  refine ⟨first.1, ?_⟩
  by_contra stop
  have start := first.2
  let atEdge := 0x100000000 - base.toNat
  have inside : atEdge < size := by omega
  have edge := (entry.ram _ (held r atEdge inside)).2
  change (base + BitVec.ofNat 64 atEdge).toNat + 1 ≤ 0x100000000 at edge
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show atEdge < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + atEdge < 2^64 by omega)] at edge
  omega

private theorem dataSpan {P : Addr → Prop} {a : Access} (kind : a.isData = true)
    (bytes : a.Within P) (ram : ∀ q, P q → RAMWindow q 1) :
    RAMWindow a.span.1 a.span.2 := by
  cases a with
  | fetch => cases kind
  | read | write =>
    apply RAMWindow.of_bytes
    exact fun j hj => ram _ (bytes j hj)

private theorem Ready.realize {p : Placement} {advance : Nat → Memory → Memory}
    {P : Addr → Prop} (protectedBytes : Preserves P advance) (placement : PlacementProof p P)
    {tick : Nat} {s : CPU} {op : Op}
    (ready : Ready p.code.base (resumedCPU advance tick s) op)
    (image : LinkedImage p.code.base s)
    (within : ∀ a ∈ op.accesses (resumedCPU advance tick s), a.isData = true → a.Within P)
    {m : Machine} (board : ScalarBoard m) (related : StateAgrees m s) :
    let live := resumedCPU advance tick s
    let resumed := resumeRAM m live.mem
    ∃ (ast : instruction) (next : Machine),
      project (fetchedBytes (instructionBits live.mem live.pc), ast) = some op ∧
      stepScalar.run resumed = .ok (some ast) next ∧
      StateAgrees next (op.step live) ∧ ScalarBoard next ∧ LinkedImage p.code.base (op.step live) := by
  change ∃ ast next, _ ∧ _ ∧ _ ∧ _ ∧ _
  let live := resumedCPU advance tick s
  let resumed := resumeRAM m live.mem
  have image' : LinkedImage p.code.base live :=
    image.resume (externalSchedule advance protectedBytes) tick placement.held
  have view := resumeRAM_registers m s live.mem related.regs
  have board' : ScalarBoard resumed := board.replaceRAM _
  obtain ⟨r, offset, pc, parsed⟩ := ready.site
  have permit : OperandMemory live (op.accesses live) :=
    ⟨ready.allowed, fun a seen kind => dataSpan kind (within a seen kind) placement.ram⟩
  have code : ChunkCodePlacement r.instructions (r.address p.code.base) live.mem :=
    ⟨placement.window r, image'.executable r, r.packed⟩
  obtain ⟨ast, next, decoded, projected, stepped, state, system⟩ :=
    r.stepSail parsed pc ready.aligned (image'.loaded r) code r.certified r.valid board' view permit
  exact ⟨ast, next, (decodedWidth decoded).symm ▸ projected, stepped, state,
    board'.of_system system, image'.keep op ready.allowed⟩

private theorem observation_within {P : Addr → Prop} {op : Op} {s : CPU}
    (data : ∀ a ∈ (observation op s).reads ++ (observation op s).writes, P a) :
    ∀ a ∈ op.accesses s, a.isData = true → a.Within P := by
  intro a member kind j hj
  apply data
  cases a with
  | fetch => cases kind
  | read =>
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨_, member, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  | write =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨_, member, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- A completed path of the linked program realizes the actual fetched Sail
    run within any sufficient instruction budget. -/
theorem ReturnPath.runSail {p : Placement} {advance : Nat → Memory → Memory}
    {P : Addr → Prop} (protectedBytes : Preserves P advance) (placement : PlacementProof p P)
    {tick : Nat} {s out : CPU} {events : List Event} (path : ReturnPath p advance tick s events out)
    (image : LinkedImage p.code.base s)
    (safeData : ∀ e ∈ events, ∀ a ∈ e.reads ++ e.writes, P a)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m s)
    {fuel : Nat} (enough : events.length ≤ fuel) :
    ∃ actual, runFrom p advance fuel tick ⟨s, m⟩ = some (⟨out, actual⟩, events) ∧
      StateAgrees actual out := by
  induction path generalizing m fuel with
  | @last tick s op ready returned =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have within := observation_within (safeData _ List.mem_cons_self)
      obtain ⟨ast, next, projected, stepped, corresponds, _, _⟩ :=
        ready.realize protectedBytes placement image within board state
      refine ⟨next, ?_, corresponds⟩
      rw [runFrom]
      dsimp only
      erw [stepped]
      dsimp only
      erw [projected]
      simp only [Bind.bind, Option.bind, guard, ready.allowed, if_true, returned]
  | @next tick s out op events ready continues tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have within := observation_within (safeData _ List.mem_cons_self)
      obtain ⟨ast, next, projected, stepped, corresponds, board', image'⟩ :=
        ready.realize protectedBytes placement image within board state
      obtain ⟨actual, executed, related⟩ := ih image'
        (fun e mem => safeData e (List.mem_cons_of_mem _ mem)) board' corresponds (by simpa using enough)
      refine ⟨actual, ?_, related⟩
      rw [runFrom]
      dsimp only
      erw [stepped]
      dsimp only
      erw [projected]
      simp only [Bind.bind, Option.bind, guard, ready.allowed, if_true, continues, Bool.false_eq_true,
        if_false, executed, pure, Pure.pure]

#print axioms ReturnPath.runSail

end Rlp.RISCV64
