import RlpProofs.X86_64.EncodeRecordSelect
import RlpProofs.X86_64.EncodeListPiece
import RlpProofs.X86_64.EncodeLeafPiece

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

def encodeRecordWork (record : Record) : Nat :=
  160 + if record.kind = .bytes then 8 * record.length else 0

def encodeRecordShape (base table source scratch dest : Val) (records : Array Record)
    (data : ByteArray) (index : Nat) : List Event :=
  let row := table + BitVec.ofNat 64 (32*index)
  recordSelectShape base row ++
    if (recordAt records index).kind = .bytes then
      encodeLeafPieceShape base row source dest (recordAt records index) data
    else listPieceShape base (scratch + BitVec.ofNat 64 (8*index)) dest (subtreeLength records data index)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- Dispatch a concrete native record to its byte-string or list writer. -/
theorem encode_record_piece
    {code : Region} {authority : Authority} {state : Cpu} {records : Array Record} {data : ByteArray}
    {fuel tick index : Nat} {post : Cpu → List Event → Prop}
    (inside : index < records.size) (wf : WellFormed records data)
    (pc : state.rip = code.base + 0x424) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (counter : state.regs.get .r15 = BitVec.ofNat 64 index)
    (row : RecordAt state.mem.read (state.regs.get .r12) (32*index) (recordAt records index))
    (word : WordAt state.mem.read (state.regs.get .rbp) (8*index) (subtreeLength records data index))
    (rowRead : ∀ i < 24, authority.readable (state.regs.get .r12 + BitVec.ofNat 64 (32*index+i)))
    (wordRead : permits authority ⟨.read, state.regs.get .rbp + BitVec.ofNat 64 (8*index), 8⟩ = true)
    (source : BytesAt state.mem.read (state.regs.get .rbx) 0 data)
    (fits : (wirePiece records data index).size < wordLimit)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (readable : ∀ i < data.size, authority.readable (state.regs.get .rbx + BitVec.ofNat 64 i))
    (writable : ∀ i < (wirePiece records data index).size, authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < (wirePiece records data index).size, ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (disjoint : ∀ i < data.size, ∀ j < (wirePiece records data index).size,
      state.regs.get .rbx + BitVec.ofNat 64 i ≠ state.regs.get .r14 + BitVec.ofNat 64 j)
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (wirePiece records data index).size →
      (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (wirePiece records data index) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (encodeRecordShape code.base (state.regs.get .r12)
      (state.regs.get .rbx) (state.regs.get .rbp) (state.regs.get .r14) records data index).map
      (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential
      (fuel + encodeRecordWork (recordAt records index) + 5) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  let work := encodeRecordWork (recordAt records index)
  let a := permits authority
  let rowAddress := state.regs.get .r12 + BitVec.ofNat 64 (32*index)
  let shape := if (recordAt records index).kind = .bytes then
      encodeLeafPieceShape code.base rowAddress (state.regs.get .rbx) (state.regs.get .r14) (recordAt records index) data
    else listPieceShape code.base (state.regs.get .rbp + BitVec.ofNat 64 (8*index))
      (state.regs.get .r14) (subtreeLength records data index)
  let attached := fun out events => ∃ head tail, head = shape.map (stackEvent (state.regs.get .rsp)) ∧
    events = head ++ tail ∧ post out tail
  have fetch : ∀ p ∈ [(0x424, 3), (0x427, 4), (0x42b, 3), (0x42e, 4), (0x432, 6)],
      a ⟨.fetch, code.base + BitVec.ofNat 64 p.1, p.2⟩ = true := by
    intro p member
    apply permits_of_lanes
    intro i lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply executable
    apply code_address valid
    have full : p.1 + p.2 ≤ Rlp.X86_64.image.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    omega
  have r0 : a ⟨.read, state.regs.get .r12 + BitVec.ofNat 64 (32*index), 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rowRead i (by omega)
  obtain ⟨out, dispatch, rest, _, dispatchShape, run, result⟩ :=
    encode_record_select (post := attached) (fuel := fuel+work) (tick := tick)
      pc live image counter row.1 (safe _ (by decide +kernel)) fetch r0 (by
        intro branch hit live mem ptr stable df
        have dest := stable .r14 (by decide)
        have src := stable .rbx (by decide)
        have done : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
            next.regs.get .r14 = branch.regs.get .r14 + BitVec.ofNat 64 (wirePiece records data index).size →
            (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = branch.regs.get r) →
            PieceMemory (branch.regs.get .r14) branch.mem next.mem (wirePiece records data index) →
            next.flags.df = branch.flags.df → ImageLoaded code.base next.mem →
            ∃ out tail, runUntilReturn code.base a sequential fuel 0 t next = some (out, tail) ∧ post out tail := by
          intro next t pc nl np kept written nd im
          rw [dest] at np
          rw [dest, mem] at written
          apply continues next t pc nl np _ written (nd.trans df) im
          intro r member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (kept _ (by simp)).trans (stable _ (by decide))
        cases kind : (recordAt records index).kind with
        | bytes =>
          rw [if_pos kind] at hit
          have rowShape := wf.record index inside
          dsimp only at rowShape
          simp only [kind] at rowShape
          have range := rowShape.2.2.2
          have addr (off : Nat) : branch.regs.get .r10 + BitVec.ofNat 64 off =
              state.regs.get .r12 + BitVec.ofNat 64 (32*index+off) := by
            rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
          have field {off n : Nat} (old : WordAt state.mem.read (state.regs.get .r12) (32*index+off) n) :
              WordAt branch.mem.read (branch.regs.get .r10) off n := by
            refine ⟨old.1, ?_⟩
            intro k
            rw [mem, addr, ← Nat.add_assoc]
            exact old.2 k
          have read {off : Nat} (inside : off + 8 ≤ 24) :
              a ⟨.read, branch.regs.get .r10 + BitVec.ofNat 64 off, 8⟩ = true := by
            apply permits_of_lanes
            intro j lane
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr, ← Nat.add_assoc]
            simpa only [Nat.add_assoc] using rowRead (off+j) (by omega)
          obtain ⟨out, head, tail, headShape, run, result⟩ := encode_leaf_piece (post := post) (fuel := fuel)
            (tick := tick+5) kind range hit live (mem.symm ▸ image) valid codeFits (field row.2.2.1) (field row.2.1)
            (by rwa [mem, src]) fits (read (off := 16) (by decide)) (read (off := 8) (by decide))
            safe executable (by rwa [src]) (by rwa [dest]) (by rwa [dest]) (by rwa [src, dest]) done
          have eq : fuel + 8*(recordAt records index).length + 80 + 80 = fuel+work := by
            simp [work, encodeRecordWork, kind]
            omega
          rw [ptr, src, dest, stable .rsp (by decide)] at headShape
          exact ⟨out, head++tail, eq ▸ runUntilReturn_moreFuel _ _ _ run 80, head, tail,
            by simpa only [shape, kind, if_true] using headShape, rfl, result⟩
        | list =>
          rw [if_neg (by rw [kind]; decide : (recordAt records index).kind ≠ .bytes)] at hit
          have scratch := stable .rbp (by decide)
          obtain ⟨out, head, tail, headShape, run, result⟩ := encode_list_piece (post := post) (fuel := fuel) (tick := tick+5)
            inside kind hit live (mem.symm ▸ image) valid codeFits ((stable .r15 (by decide)).trans counter)
            (by rwa [mem, scratch]) (by rwa [scratch]) safe executable (by rwa [dest]) (by rwa [dest]) done
          have eq : work = 160 := by simp [work, encodeRecordWork, kind]
          rw [scratch, dest, stable .rsp (by decide)] at headShape
          have list : (recordAt records index).kind ≠ .bytes := by rw [kind]; decide
          exact ⟨out, head++tail, eq.symm ▸ run, head, tail,
            by simpa only [shape, if_neg list] using headShape, rfl, result⟩)
  obtain ⟨head, tail, headShape, rfl, result⟩ := result
  exact ⟨out, dispatch++head, tail, by rw [encodeRecordShape, List.map_append, ← dispatchShape, headShape],
    by simpa only [List.append_assoc] using run, result⟩

end Rlp.X86_64
