import RlpProofs.ARM64.DecodeScan
import RlpProofs.ARM64.DecodeEntry

namespace Rlp.ARM64
open Crypto.ARM64.Imported Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

def decodeWorld {encoded items : Region} {off : Nat} {bytes : ByteArray} {p : Placement} {a : Authority}
    {s : Arm64.State} (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p a s) :
    DecodeWorld where
  footprint := p.footprint (.decode encoded items off bytes)
  base := p.code.base
  ret := p.returnAddress
  source := encoded.base+BitVec.ofNat 64 off
  input := bytes
  output := items
  original := s
  code := fun i hi => ⟨p.code,by simp,caller_region_contains_offset p.code entry.2.2.1.1 i
    (by rw [entry.2.2.2.2.codeSize]; exact hi)⟩
  wireSize := entry.2.1.1.1.2.2.2.2.2.1

/-- The public entry establishes an empty physical and logical stack and then
executes the whole nonempty decoder through the selected status epilogue. -/
theorem decode_nonempty_scan {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s)
    (positive : 0 < bytes.size) :
    ScanExecution (decodeWorld entry) s (rlp_decode bytes items.bytes) (14+128*(1+bytes.size))
      (scanWrites bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] 0)
      (entryEvents p.code.base s.sp encoded.base items.base ++
       scanEvents (decodeWorld entry).addresses bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] 0) := by
  let w := decodeWorld entry
  obtain ⟨t,tr,path,steps,shape,pc,live,out,source,_,table,cap,count,cursor,stop,parent,first,mem,sp,saved,vectors⟩ :=
    decode_nonempty_entry entry positive
  have frame : ScanFrame w t := ⟨mem.symm ▸ decode_arena_of_entry entry,
    mem.symm ▸ entry.2.2.2.2.loaded,live,out,source,table,cap,sp,saved,vectors,
    fun _ _ => congrArg (fun m : Arm64.Memory => m.read8 _) mem⟩
  have pos : ScanPosition w t 0 bytes.size [] #[] #[] := ⟨frame,DecoderStack.empty _,trivial,
    RecordsAt.empty _ _,Nat.zero_le _,count,cursor,stop,parent⟩
  have mode : ScanStart w t 0 bytes.size [] #[] := .start pc positive (by simp [first])
  have run := decode_scan w t 0 bytes.size (by rfl) (Nat.zero_le _) [] #[] #[] pos mode
  rw [rlp_decode,if_neg (by omega)]
  have approach : scanApproach w.addresses t.pc = [] := by rw [pc]; exact scanApproach_start _
  simp only [approach,List.nil_append] at run
  apply run.prepend_readonly path mem (by rw [shape]; rfl)
  simp [steps,scanBudget,w,decodeWorld]

end Rlp.ARM64
