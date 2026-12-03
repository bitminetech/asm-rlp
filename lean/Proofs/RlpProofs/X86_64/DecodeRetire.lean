import RlpProofs.X86_64.DecodeRowMemory
import RlpProofs.X86_64.MeasureFrame
import RlpProofs.X86_64.DecodeSites

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout
open Rlp.RISCV64 (DecodePart)

structure DecodeRowOK (r : DecodeRow) : Prop where
  checked : r.checked = true
  valid : r.validOperands = true
  scalar : r.scalar = true
  store : r.storeForm = true
  inImage : r.offset + r.width ≤ image.size

theorem decode_rows_ok (p : DecodePart) : ∀ r ∈ decoderBlock p, DecodeRowOK r := by
  have bounds : (decoderBlock p).all (fun r => decide (r.offset+r.width ≤ image.size)) = true := by
    cases p <;> decide +kernel
  intro r h
  exact ⟨List.all_eq_true.mp (decoder_block_checked p) r h, List.all_eq_true.mp (decoder_valid_operands p) r h,
    List.all_eq_true.mp (decoder_scalar p) r h,List.all_eq_true.mp (decoder_store_forms p) r h,
    of_decide_eq_true (List.all_eq_true.mp bounds r h)⟩

theorem DecodeRowOK.no_call {r : DecodeRow} (ok : DecodeRowOK r) :
    r.form ≠ .ret ∧ r.form.depthAfter 0 = 0 := by
  constructor
  · intro h
    have bad := ok.checked
    simp only [DecodeRow.checked,h,Bool.and_false,Bool.false_eq_true] at bad
  · cases h : r.form <;> try rfl
    have bad := ok.checked
    simp only [DecodeRow.checked,h,Bool.and_false,Bool.false_eq_true] at bad

def DecodeEventGranted (a : Authority) (p : Placement) (e : Event) : Prop :=
  ∀ access ∈ e.accesses, access.kind ≠ .fetch →
    permits a access = true ∧ (access.kind = .write → ∀ ptr ∈ access.addresses, ¬ p.code.Contains ptr)

private theorem decode_keep_image {code : Region} {before after : Mem}
    (valid : code.Valid) (fits : image.size ≤ code.bytes) (imageBefore : ImageLoaded code.base before)
    (frame : ∀ addr, code.Contains addr → after.read addr = before.read addr) : ImageLoaded code.base after := by
  intro site member
  rw [←imageBefore site member]
  obtain ⟨routine,_,belongs⟩ := List.mem_flatMap.mp member
  have inside := (site_checked belongs).1
  unfold Site.next at inside
  apply Array.ext
  · simp [readBytes]
  · intro i left right
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply frame
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    have lane : i < site.length := by simpa [readBytes] using left
    exact code_address valid (by omega)

theorem DecodeRow.retire {c : Call} {p : Placement} {a : Authority} {initial s : Cpu}
    (entry : Entry target .decode c p a initial) (r : DecodeRow) (ok : DecodeRowOK r)
    (pc : s.rip = p.code.base+BitVec.ofNat 64 r.offset) (imageBefore : ImageLoaded p.code.base s.mem)
    (live : s.ms = none) (allowed : DecodeEventGranted a p (r.event s)) :
    stepLoaded p.code.base (permits a) s = some (r.form,r.event s,r.update s) ∧
    ImageLoaded p.code.base (r.update s).mem ∧ (r.update s).ms = none ∧ (r.update s).flags.df = s.flags.df := by
  classical
  have updated := r.after_update live ok.valid
  have running := (r.update_live s ok.scalar).trans live
  have fetch := decode_grants_fetch entry ok.inImage
  have grants : (r.event s).accesses.all (permits a) = true := by
    apply List.all_eq_true.mpr
    intro ac included
    by_cases isFetch : ac.kind = .fetch
    · have lanes : ∀ ptr ∈ (Access.mk .fetch (p.code.base+BitVec.ofNat 64 r.offset) r.width).addresses,
          a.executable ptr := of_decide_eq_true fetch
      unfold permits
      apply decide_eq_true
      intro ptr h
      have seen : ptr ∈ (observation r.form r.width s).public.fetched :=
        List.mem_flatMap.mpr ⟨ac,List.mem_filter.mpr ⟨included,decide_eq_true isFetch⟩,h⟩
      rw [encoder_observation_fetch,pc] at seen
      simpa only [isFetch] using lanes ptr seen
    · exact (allowed ac included isFetch).1
  have actual := r.step entry ok.checked pc imageBefore live (updated.symm ▸ running) grants
  refine ⟨by simpa only [updated] using actual,?_,running,?_⟩
  · apply decode_keep_image entry.2.2.1.1 entry.2.2.2.2.codeSize imageBefore
    intro ptr inCode
    apply r.memory_outside s ok.store
    intro ac member wr lane
    exact (allowed ac member (by simp [wr])).2 wr ptr lane inCode
  · have noLock : r.form.operation.lockIllegal = false := by
      have v := ok.valid
      simp only [DecodeRow.validOperands,Bool.and_eq_true,Bool.not_eq_true'] at v
      exact v.1
    have native := (r.semantic entry ok.checked pc live).trans updated
    rw [←native]
    exact step_preserves_df (by simp [Cpu.stopped,live]) noLock

def decodeRowPCs (base : Val) (rs : List DecodeRow) := rs.map (fun r => base+BitVec.ofNat 64 r.offset)

theorem decode_rows_retire {c : Call} {p : Placement} {a : Authority} {initial : Cpu}
    (entry : Entry target .decode c p a initial) (rows : List DecodeRow) (s : Cpu)
    (valid : ∀ r ∈ rows, DecodeRowOK r) (imageBefore : ImageLoaded p.code.base s.mem) (live : s.ms = none)
    (pcs : (decodeUpdateEvents s rows).map (·.pc) = decodeRowPCs p.code.base rows)
    (allows : ∀ e ∈ decodeUpdateEvents s rows, DecodeEventGranted a p e) :
    let out := decodeUpdates s rows
    ImageLoaded p.code.base out.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
    ∀ fuel tick final tail, runUntilReturn p.code.base (permits a) sequential fuel 0 (tick+rows.length) out = some (final,tail) →
      runUntilReturn p.code.base (permits a) sequential (fuel+rows.length) 0 tick s =
        some (final,decodeUpdateEvents s rows++tail) := by
  induction rows generalizing s with
  | nil => exact ⟨imageBefore,live,rfl,fun _ _ _ _ run => run⟩
  | cons r rows ih =>
    obtain ⟨hp,rest⟩ := List.cons.inj pcs
    have ok := valid r List.mem_cons_self
    obtain ⟨step,kept,nextLive,df⟩ := r.retire entry ok hp imageBefore live (allows _ List.mem_cons_self)
    obtain ⟨im,awake,flags,proceed⟩ := ih (r.update s) (fun q h => valid q (List.mem_cons_of_mem _ h)) kept nextLive rest
      (fun e h => allows e (List.mem_cons_of_mem _ h))
    refine ⟨im,awake,flags.trans df,?_⟩
    intro fuel tick final tail ends
    have sub := proceed fuel (tick+1) final tail (by simpa only [List.length_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using ends)
    exact runUntilReturn_prepend step (.inl ok.no_call.1) (ok.no_call.2.symm ▸ sub)

end Rlp.X86_64
