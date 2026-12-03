import RlpProofs.RISCV64.DecodeHeaderTrace
import RlpProofs.RISCV64.DecodePopRun

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def decodeLocatedSites (base : Addr) (s : CPU) : List DecodePart → List Event
  | [] => []
  | p::ps => (p.summary s).sites.map (MeasureEventSite.atBase (decodeAt base p.offset)) ++ decodeLocatedSites base (p.after s) ps

theorem decode_sites_located {base s ps} (ready : DecodeWalkReady base s ps) :
    decodeSites s ps = decodeLocatedSites base s ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [decodeSites,decodeLocatedSites,ih ready.2,ready.1,decodeAt]

/-- Public table index for the four stores, the backlink load/patch, and
the parent-extent loads. Only the last two instructions in publish touch
the result header. Offsets are relative to the linked decoder entry. -/
def tableSite (dest : Addr) (i off : Nat) : MeasureEventSite :=
  let slot := dest+BitVec.ofNat 64 (slotOffset i)
  match off with
  | 0x132 | 0x156 => writeSite off slot
  | 0x136 | 0x15a => writeSite off (slot+8)
  | 0x13a | 0x15e => writeSite off (slot+16)
  | 0x140 | 0x162 | 0x18a => writeSite off (slot+24)
  | 0x182 => readSite off (slot+24)
  | 0x19c => readSite off (slot+8)
  | 0x1a0 => readSite off (slot+16)
  | 0x1aa => writeSite off (dest+8)
  | 0x1ae => writeSite off (dest+16)
  | _ => ⟨off,[],[]⟩

def tableTrace (base dest : Addr) (i : Nat) (parts : List DecodePart) :=
  parts.flatMap fun p => p.rows.map fun x => (tableSite dest i x.1).atBase (Routine.decode.address base)

private theorem slot_field (dest : Addr) (i : Nat) (f : Addr) :
    (BitVec.ofNat 64 i <<< 5)+(dest+(24#64+f)) = dest+(BitVec.ofNat 64 (slotOffset i)+f) := by
  rw [←BitVec.add_assoc dest,←BitVec.add_assoc,decode_slot_address,BitVec.add_assoc]

local macro "table_events" : tactic => `(tactic|
  simp [*,tableTrace,tableSite,DecodePart.rows,DecodeBlock.sites,DecodePart.instructions,DecodePart.offset,
    decodeLocatedSites,DecodePart.summary,DecodePart.after_reg,decodeRegister,decodeAt,MeasureEventSite.atBase,
    Crypto.HMACSHA256.RISCV64.Op.width,readSite,writeSite,BitVec.add_assoc])

theorem decode_record_trace {base dest : Addr} {s : CPU} {i : Nat} (kind : Kind) (fits : Bool)
    (ready : DecodeWalkReady base s (decodeRecordParts kind fits)) (table : s.reg 14#5 = dest+24#64)
    (count : s.reg 16#5 = BitVec.ofNat 64 i) :
    decodeSites s (decodeRecordParts kind fits) = tableTrace base dest i (decodeRecordParts kind fits) := by
  rw [decode_sites_located ready]
  have slot := decode_slot_address dest i
  have f8 := slot_field dest i 8
  have f16 := slot_field dest i 16
  have f24 := slot_field dest i 24
  cases kind <;> cases fits <;> simp only [decodeRecordParts,if_true,if_false,Bool.false_eq_true,List.append_nil,List.singleton_append] <;> table_events

theorem decode_close_trace {base dest : Addr} {s : CPU} {i : Nat}
    (ready : DecodeWalkReady base s [.loadParent,.closeParent,.outerCheck])
    (table : s.reg 14#5 = dest+24#64) (parent : s.reg 6#5 = BitVec.ofNat 64 i) :
    decodeSites s [.loadParent,.closeParent,.outerCheck] = tableTrace base dest i [.loadParent,.closeParent,.outerCheck] := by
  rw [decode_sites_located ready]
  have f24 := slot_field dest i 24
  table_events
  exact congrArg (fun x => addressSpan x 8) f24

theorem decode_restore_trace {base dest : Addr} {s : CPU} {i : Nat} (ready : DecodeWalkReady base s [.restoreParent])
    (table : s.reg 14#5 = dest+24#64) (parent : s.reg 6#5 = BitVec.ofNat 64 i) :
    decodeSites s [.restoreParent] = tableTrace base dest i [.restoreParent] := by
  rw [decode_sites_located ready]
  have f8 := slot_field dest i 8
  have f16 := slot_field dest i 16
  table_events
  exact ⟨congrArg (fun x => addressSpan x 8) f8,congrArg (fun x => addressSpan x 8) f16⟩

theorem decode_publish_trace {base dest : Addr} {s : CPU} (ready : DecodeWalkReady base s [.publish])
    (table : s.reg 14#5 = dest+24#64) :
    decodeSites s [.publish] = tableTrace base dest 0 [.publish] := by
  rw [decode_sites_located ready]
  table_events

theorem decode_test_trace {base : Addr} (dest : Addr) (s : CPU) (ps : List DecodePart)
    (choices : ps = [] ∨ ps = [.nextOrClose] ∨ ps = [.parentCheck]) (ready : DecodeWalkReady base s ps) :
    decodeSites s ps = tableTrace base dest 0 ps := by
  rw [decode_sites_located ready]
  rcases choices with rfl | rfl | rfl <;> table_events

end Rlp.RISCV64
