import RlpProofs.ARM64.DecodeScanEvents
import RlpProofs.ARM64.DecodeWrites
import RlpProofs.ARM64.DecodeEventAccess

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

def DecodeByte (base : Addr) (off width : Nat) (x : Addr) : Prop :=
  ∃ lane, lane < width ∧ x = base + BitVec.ofNat 64 (off+lane)

def DecodeWrite.touches (base : Addr) : DecodeWrite → Addr → Prop
  | .record i _ => DecodeByte base (slotOffset i) 32
  | .close i _ => DecodeByte base (slotOffset i+24) 8
  | .publish _ => DecodeByte base 8 16

theorem decode_range_iff {base x : Addr} {off width : Nat} :
    x ∈ measureByteRange (base+BitVec.ofNat 64 off) width ↔ DecodeByte base off width x := by
  refine ⟨measure_range_member,?_⟩
  rintro ⟨lane,small,rfl⟩
  exact List.mem_map.mpr ⟨lane,List.mem_range.mpr small,by rw [BitVec.add_assoc,←BitVec.ofNat_add]⟩

theorem DecodeByte.slice {base x : Addr} {off delta n size : Nat}
    (room : delta+n ≤ size) (b : DecodeByte base (off+delta) n x) : DecodeByte base off size x := by
  obtain ⟨lane,h,rfl⟩ := b
  exact ⟨delta+lane,by omega,by rw [Nat.add_assoc]⟩

private theorem adjacent_bytes {base x : Addr} {off n m : Nat} :
    (DecodeByte base off n x ∨ DecodeByte base (off+n) m x) ↔ DecodeByte base off (n+m) x := by
  constructor
  · rintro (⟨lane,fit,rfl⟩ | right)
    · exact ⟨lane,by omega,rfl⟩
    · exact right.slice (Nat.le_refl _)
  · rintro ⟨lane,fit,rfl⟩
    by_cases left : lane < n
    · exact .inl ⟨lane,left,rfl⟩
    · exact .inr ⟨lane-n,by omega,by rw [show off+n+(lane-n) = off+lane by omega]⟩

private theorem pair_writes {base pc sp x : Addr} {off : Nat} :
    x ∈ (pairStoreEvent pc sp (base+BitVec.ofNat 64 off)).writes ↔ DecodeByte base off 16 x := by
  change x ∈ measureByteRange (base+BitVec.ofNat 64 off) 8 ++ measureByteRange ((base+BitVec.ofNat 64 off)+8) 8 ↔ _
  rw [show base+BitVec.ofNat 64 off+8 = base+BitVec.ofNat 64 (off+8) by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl,
    List.mem_append,decode_range_iff,decode_range_iff]
  exact adjacent_bytes

private theorem pair_block {base sp items pc read write} {off : Nat}
    (place : (pc-base).toNat+4 ≤ 0x234) (owned : ∀ x, DecodeByte items off 16 x → write x) :
    DecodeBlock base sp read write [pairStoreEvent pc sp (items+BitVec.ofNat 64 off)] := by
  apply DecodeBlock.single place (by simp)
  intro x h
  exact owned x ((pair_writes (pc := pc) (sp := sp)).mp h)

theorem emit_block (a : DecodeAddresses) (k : Kind) (i : Nat) {read write : Addr → Prop}
    (writeRow : ∀ x, DecodeByte a.table (slotOffset i) 32 x → write x) :
    DecodeBlock a.base a.sp read write (storeEvents a k i) := by
  unfold storeEvents emitEvents
  dsimp only
  apply DecodeBlock.append
  · apply DecodeBlock.append
    · apply DecodeBlock.append
      · apply DecodeBlock.append
        · apply DecodeBlock.straight; cases k <;> simp [slotGuardAt]
        · apply DecodeBlock.straight; cases k <;> simp [slotGuardAt]
      · apply DecodeBlock.cons
        · apply pair_block
          · cases k <;> simp [recordStoresAt]
          · intro x h; exact writeRow _ (adjacent_bytes.mp (.inl h : DecodeByte a.table (slotOffset i) 16 x ∨ DecodeByte a.table (slotOffset i+16) 16 x))
        · rw [show a.table+BitVec.ofNat 64 (slotOffset i)+16 = a.table+BitVec.ofNat 64 (slotOffset i+16) by
              rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl]
          apply pair_block
          · cases k <;> simp [recordStoresAt,BitVec.add_assoc]
          · exact fun x h => writeRow x (h.slice (by decide))
    · apply DecodeBlock.straight; cases k <;> simp [recordStoresAt]
  · apply DecodeBlock.scalar; simp

/-- Both STP instructions execute before any attempt to read a backlink from
this slot. Together they initialize all thirty-two bytes of the record. -/
theorem emit_initializes (a : DecodeAddresses) (k : Kind) (i : Nat) {x : Addr}
    (byte : DecodeByte a.table (slotOffset i) 32 x) :
    x ∈ (storeEvents a k i).flatMap (·.writes) := by
  let p := a.base+BitVec.ofNat 64 (recordStoresAt k)
  let d := a.table+BitVec.ofNat 64 (slotOffset i)
  have stores : ∀ e ∈ [pairStoreEvent p a.sp d,pairStoreEvent (p+4) a.sp (d+16)], e ∈ storeEvents a k i := by
    intro e he
    rcases List.mem_cons.mp he with rfl | rest
    · simp [storeEvents,emitEvents,p,d]
    · obtain rfl := List.mem_singleton.mp rest
      simp [storeEvents,emitEvents,p,d]
  rcases (adjacent_bytes (n := 16) (m := 16)).mpr byte with lo | hi
  · exact List.mem_flatMap.mpr ⟨_,stores _ (List.mem_cons_self),pair_writes.mpr lo⟩
  · have ptr : d+16 = a.table+BitVec.ofNat 64 (slotOffset i+16) := by
      dsimp [d]; rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact List.mem_flatMap.mpr ⟨pairStoreEvent (p+4) a.sp (d+16),stores _ (by simp),by rw [ptr]; exact pair_writes.mpr hi⟩

theorem pop_block (a : DecodeAddresses) (idx : Nat) {read write : Addr → Prop}
    (ready : ∀ x, DecodeByte a.table (slotOffset idx) 32 x → read x)
    (allowed : ∀ x, DecodeByte a.table (slotOffset idx+24) 8 x → write x) :
    DecodeBlock a.base a.sp read write (closeEvents a idx) := by
  unfold closeEvents popEvents
  apply DecodeBlock.append
  · apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
    apply DecodeBlock.cons (DecodeBlock.load (by simp) (fun x h => ready x ((decode_range_iff.mp h).slice (by decide))))
    apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
    apply DecodeBlock.cons (DecodeBlock.single (by simp) (by simp) (fun x h => allowed x (decode_range_iff.mp h)))
    apply DecodeBlock.scalar; simp
  · apply DecodeBlock.straight; simp

theorem restore_block (a : DecodeAddresses) (idx : Nat) {read write : Addr → Prop}
    (ready : ∀ x, DecodeByte a.table (slotOffset idx) 32 x → read x) :
    DecodeBlock a.base a.sp read write (restoreEvents a.base a.sp a.table idx) := by
  unfold restoreEvents
  apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
  apply DecodeBlock.cons
  · apply DecodeBlock.load (by simp)
    intro x member
    rcases List.mem_append.mp member with h | h
    all_goals exact ready x ((decode_range_iff.mp h).slice (by decide))
  · apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
    apply DecodeBlock.scalar; simp

theorem publish_block (a : DecodeAddresses) {read write : Addr → Prop}
    (allowed : ∀ x, DecodeByte a.table 8 16 x → write x) :
    DecodeBlock a.base a.sp read write (publishEvents a.base a.sp a.table) := by
  unfold publishEvents
  apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
  exact pair_block (off := 8) (by simp) allowed

end Rlp.ARM64
