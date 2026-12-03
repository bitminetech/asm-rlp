import RlpProofs.RISCV64.MeasureNativeShort
import RlpProofs.PublicSizing
import RlpProofs.MeasureWrittenRange
import RlpProofs.RISCV64.MeasurePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)

open Rlp.Baseline (Event)
open Rlp.Reference Rlp.Layout

structure MeasureEventSite where
  offset : Nat
  reads : List Addr := []
  writes : List Addr := []

def bareSites (offsets : List Nat) : List MeasureEventSite :=
  offsets.map fun off => ⟨off,[],[]⟩

def readSite (offset : Nat) (addr : Addr) (n : Nat := 8) : MeasureEventSite :=
  ⟨offset, addressSpan addr n, []⟩

def writeSite (offset : Nat) (addr : Addr) : MeasureEventSite :=
  ⟨offset, [], addressSpan addr 8⟩

def MeasureExit.eventSites (e : MeasureExit) : List MeasureEventSite :=
  bareSites [e.offset, e.offset + 2]

def measurePreludeEvents (items data scratch : Addr) : List MeasureEventSite :=
  [readSite 0 (items + 8#64)] ++ bareSites [2] ++
  [readSite 4 (items + 16#64), readSite 6 (data + 8#64)] ++ bareSites [8] ++
  [readSite 0xa scratch] ++ bareSites [0xe,0x12,0x14]

def measureSelectEvents (row : Addr) : List MeasureEventSite :=
  bareSites [0x1c,0x1e,0x20,0x24] ++ [readSite 0x26 row] ++ bareSites [0x2a,0x2c]

def measureLeafPrefixEvents (row payload : Addr) (length : Nat) (low : Bool) : List MeasureEventSite :=
  [readSite 0x30 (row + 16#64)] ++ bareSites [0x34] ++
  if length = 1 then
    [readSite 0x38 (row + 8#64)] ++ bareSites [0x3c] ++
      [readSite 0x3e payload 1] ++ bareSites [0x42,0x46] ++
      if low then bareSites [0x4a,0x4c] else []
  else []

def HeaderLoop.eventSites (h : HeaderLoop) (value : Nat) : List MeasureEventSite :=
  bareSites [h.prepareOffset, h.prepareOffset + 2, h.prepareOffset + 6] ++
  (if value < 56 then [] else
    bareSites [h.prepareOffset + 10] ++
      (List.replicate (1 + value.log2 / 8)
        (bareSites [h.offset, h.offset + 4, h.offset + 6])).flatten) ++
  bareSites [h.prepareOffset + 22, h.prepareOffset + 24]

def measureLeafEvents (row payload : Addr) (length : Nat) (low : Bool) : List MeasureEventSite :=
  measureLeafPrefixEvents row payload length low ++
  if decide (length = 1) && low then []
  else HeaderLoop.leaf.eventSites length ++
    if wordLimit ≤ prefixSize length + length then [] else bareSites [0x6a]

def measureChildEvents (items scratch : Addr) (records : Array Record) (bytes : ByteArray) :
    List Nat → Nat → List MeasureEventSite
  | [], _ => bareSites [0x78]
  | i :: later, sum =>
    let next := sum + subtreeLength records bytes i
    bareSites [0x78,0x7c,0x80] ++ [readSite 0x82 (cellAt scratch i)] ++ bareSites [0x86,0x88] ++
      if wordLimit ≤ next then [] else
        bareSites [0x8c,0x90] ++ [readSite 0x92 (items + BitVec.ofNat 64 (32 * i + 24))] ++
          bareSites [0x96,0x98] ++ measureChildEvents items scratch records bytes later next

def measureListEvents (items scratch row : Addr) (records : Array Record) (bytes : ByteArray)
    (i : Nat) : List MeasureEventSite :=
  let payload := childSum records bytes (i+1) (i+(recordAt records i).items)
  [readSite 0x6c (row + 24#64)] ++ bareSites [0x70,0x72,0x76] ++
    measureChildEvents items scratch records bytes (childrenOf records i) 0 ++
    if payload < wordLimit then HeaderLoop.list.eventSites payload else []

def measureRecordEvents (items data scratch : Addr) (records : Array Record) (bytes : ByteArray)
    (i : Nat) : List MeasureEventSite :=
  let row := items + BitVec.ofNat 64 (32 * i)
  let r := recordAt records i
  measureSelectEvents row ++
    match r.kind with
    | .bytes => measureLeafEvents row (data + BitVec.ofNat 64 r.offset) r.length
        (decide (bytes[r.offset]! < 0x80))
    | .list => measureListEvents items scratch row records bytes i

def measureStoreEvents (scratch : Addr) (i : Nat) : List MeasureEventSite :=
  bareSites [0xb6,0xba] ++ [writeSite 0xbc (cellAt scratch i)] ++ bareSites [0xc0]

def measureLoopEvents (items data scratch : Addr) (records : Array Record) (bytes : ByteArray) :
    Nat → List MeasureEventSite
  | 0 => bareSites [0x1c]
  | n+1 => measureRecordEvents items data scratch records bytes n ++
      if subtreeLength records bytes n < wordLimit then
        measureStoreEvents scratch n ++ measureLoopEvents items data scratch records bytes n
      else []

def measureCallEvents (items data scratch : Region) (itemOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List MeasureEventSite :=
  measurePreludeEvents items.base data.base scratch.base ++
    if scratch.bytes < scratchSize records.size then MeasureExit.capacity.eventSites else
      bareSites [0x18] ++ measureLoopEvents (items.base + BitVec.ofNat 64 itemOffset)
        (data.base + BitVec.ofNat 64 dataOffset) scratch.base records bytes records.size ++
      (if measureStoreCutoff records bytes records.size = 0 then
        MeasureExit.success else MeasureExit.lengthOverflow).eventSites

private theorem measure_children_events_public (items scratch : Addr)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (indices : List Nat) (sum : Nat) :
    measureChildEvents items scratch records left indices sum =
      measureChildEvents items scratch records right indices sum := by
  induction indices generalizing sum with
  | nil => rfl
  | cons j rest ih =>
    have eq : subtreeLength records left j = subtreeLength records right j := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureChildEvents, eq, ih]

private theorem measure_record_events_public (items data scratch : Addr) (index : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (inside : index < records.size) :
    measureRecordEvents items data scratch records left index =
      measureRecordEvents items data scratch records right index := by
  dsimp only [measureRecordEvents]
  cases kind : (recordAt records index).kind with
  | bytes =>
    simp only [kind]
    by_cases one : (recordAt records index).length = 1
    · have member : recordAt records index ∈ records := by
        simpa [recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := records) inside
      have low := shape.2 _ member kind one
      have eq : decide (left[(recordAt records index).offset]! < 0x80) =
          decide (right[(recordAt records index).offset]! < 0x80) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact low)
      rw [eq]
    · simp [measureLeafEvents, measureLeafPrefixEvents, one]
  | list =>
    simp only [kind, measureListEvents, measure_children_events_public items scratch shape]
    have all : subtreeLength records left = subtreeLength records right := by
      funext j
      simp only [subtreeLength, public_lengths shape]
    rw [childSum, childSum, all]

private theorem measure_loop_events_public (items data scratch : Addr) (n : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (bound : n ≤ records.size) :
    measureLoopEvents items data scratch records left n =
      measureLoopEvents items data scratch records right n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := measure_record_events_public items data scratch n shape (by omega)
    have observed : subtreeLength records left n = subtreeLength records right n := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureLoopEvents, eq, observed, ih (by omega)]

theorem measure_call_events_public (items data scratch : Region) (itemsOff dataOff : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right) :
    measureCallEvents items data scratch itemsOff dataOff records left =
      measureCallEvents items data scratch itemsOff dataOff records right := by
  unfold measureCallEvents
  rw [measure_loop_events_public _ _ _ records.size shape (Nat.le_refl _), cutoff_public shape]

#print axioms measure_call_events_public

end Rlp.RISCV64
