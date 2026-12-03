import RlpProofs.X86_64.EncodeMeasurePrefix
import RlpProofs.X86_64.EncodeReturnFrame

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

structure EncodeMeasuredMemory (place : Placement) (before measured : Cpu)
    (items data scratch output : Region) (itemOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray) : Prop where
  code : ImageLoaded place.code.base measured.mem
  stack : ∀ a, place.stack.Contains a → measured.mem.read a = (encodeMeasureReady place.code.base before).mem.read a
  items : ItemsAt measured.mem.read items itemOffset records
  data : ByteListAt measured.mem.read data dataOffset bytes
  outputSized : Sized measured.mem.read output
  outputFrame : ∀ a, output.Contains a → measured.mem.read a = before.mem.read a
  inputFrame : ∀ a, ¬ place.stack.Contains a → ¬ scratch.Contains a → measured.mem.read a = before.mem.read a

private theorem image_follows_code {region : Region} {first other : Mem}
    (valid : region.Valid) (fits : image.size ≤ region.bytes)
    (imageIn : ImageLoaded region.base first)
    (agree : ∀ a, region.Contains a → other.read a = first.read a) :
    ImageLoaded region.base other := by
  intro s membership
  rw [← imageIn s membership]
  obtain ⟨routine, _, belongs⟩ := List.mem_flatMap.mp membership
  have available := (site_checked belongs).1
  unfold Site.next at available
  apply Array.ext
  · simp [readBytes]
  · intro i within _
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply agree
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have lower : i < s.length := by simpa [readBytes] using within
    exact code_address valid (by omega)

theorem encode_measured_memory
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before measured : Cpu}
    (entry : Entry target .encode (.encode items data scratch output itemOffset dataOffset records bytes)
      place authority before)
    (measuredFields : EncodeMeasured place before measured items data scratch output itemOffset dataOffset records bytes) :
    EncodeMeasuredMemory place before measured items data scratch output itemOffset dataOffset records bytes := by
  have sep := entry.2.2.1.2.2.2.2.2.1
  have stable (a : Val) (outsideStack : ¬ place.stack.Contains a) (outsideScratch : ¬ scratch.Contains a) :
      measured.mem.read a = before.mem.read a :=
    (measuredFields.frame a outsideScratch).trans (encode_measure_ready_frame entry outsideStack)
  have const (r : Region)
      (disjointStack : place.stack.Disjoint r) (disjointScratch : scratch.Disjoint r) :
      RegionAgrees r before.mem.read measured.mem.read := by
    intro a contained
    exact (stable a (fun stack => disjointStack a ⟨stack, contained⟩)
      (fun scratchByte => disjointScratch a ⟨scratchByte, contained⟩)).symm
  have imageStable : ImageLoaded place.code.base measured.mem := by
    apply image_follows_code entry.2.2.1.1 entry.2.2.2.2.codeSize entry.2.2.2.2.loaded
    intro a inside
    exact (const place.code (sep.2 place.stack (by simp) place.code (by simp))
      (sep.2 scratch (by simp [Call.mutableRegions]) place.code (by simp)) a inside).symm
  have outputSame := const output
    ((List.pairwise_cons.mp sep.1).1 output (by simp [Call.mutableRegions]))
    ((List.pairwise_cons.mp (List.pairwise_cons.mp sep.1).2).1 output (by simp))
  exact ⟨imageStable,
    (fun a covered => measuredFields.frame a (fun overlaps =>
      (List.pairwise_cons.mp sep.1).1 scratch (by simp [Call.mutableRegions]) a ⟨covered, overlaps⟩)),
    entry.2.1.1.1.transport (const items (sep.2 place.stack (by simp) items (by simp [Call.inputs]))
      (sep.2 scratch (by simp [Call.mutableRegions]) items (by simp [Call.inputs]))),
    entry.2.1.1.2.1.transport (const data (sep.2 place.stack (by simp) data (by simp [Call.inputs]))
      (sep.2 scratch (by simp [Call.mutableRegions]) data (by simp [Call.inputs]))),
    entry.2.1.2.transport outputSame,
    (fun a inside => (outputSame a inside).symm), stable⟩

end Rlp.X86_64
