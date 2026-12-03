import RlpProofs.RISCV64.EncodeOutputHeader
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 18000
set_option maxHeartbeats 950000

def encoderHeaderTraceSites (out : Addr) : List MeasureEventSite :=
  [⟨0x3a, [], addressSpan (out + 8#64) 8⟩, ⟨0x3e, [], addressSpan (out + 16#64) 8⟩]

def encoderPrepareTraceSites (items data : Addr) : List MeasureEventSite :=
  bareSites [0x42] ++ [readSite 0x46 (items + 16#64), readSite 0x48 (items + 8#64)] ++
    bareSites [0x4c] ++ [readSite 0x4e (data + 8#64)] ++ bareSites [0x52, 0x54, 0x56]

def encoderSetupTraceSites (items data out : Addr) : List MeasureEventSite :=
  encoderHeaderTraceSites out ++ encoderPrepareTraceSites items data

theorem encode_output_header_trace (s : CPU) {base output : Addr}
    (pc : s.pc = Routine.encode.address base + 0x3a#64)
    (dest : s.reg 20#5 = output) :
    blockObservations (positionRows s encodeOutputHeader) =
      (encoderHeaderTraceSites output).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  have destReg : s.regs[20] = output := dest
  simp [blockObservations, encoderHeaderTraceSites, encodeOutputHeader, positionRows, stripEvent,
    observation, MeasureEventSite.atBase, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes,
    CPU.advance, CPU.write, CPU.reg, pc, destReg, BitVec.add_assoc]

theorem encode_prepare_records_trace (s : CPU) {base items data : Addr}
    (pc : s.pc = Routine.encode.address base + 0x42#64)
    (table : s.reg 9#5 = items) (wire : s.reg 18#5 = data) :
    blockObservations (positionRows s encodePrepareRecords) =
      (encoderPrepareTraceSites items data).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  have tableReg : s.regs[9] = items := table
  have wireReg : s.regs[18] = data := wire
  simp [blockObservations, encoderPrepareTraceSites, encodePrepareRecords, positionRows, stripEvent,
    observation, MeasureEventSite.atBase, bareSites, readSite, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes,
    CPU.put, CPU.advance, CPU.reg, pc, tableReg, wireReg, BitVec.add_assoc]

/-- The actual successful setup publishes the two result words and reads
only the three caller-header words needed to begin the record loop. -/
theorem encode_start_forward_trace (s : CPU) {base items data output : Addr}
    (pc : s.pc = Routine.encode.address base + 0x3a#64) (offset : s.reg 7#5 = 24#64)
    (table : s.reg 9#5 = items) (wire : s.reg 18#5 = data) (dest : s.reg 20#5 = output) :
    let head := applySites s encodeOutputHeader
    blockObservations (positionRows s encodeOutputHeader ++ positionRows head encodePrepareRecords) =
      (encoderSetupTraceSites items data output).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  obtain ⟨_, next, regs, _⟩ := encode_output_header_effect s pc offset
  let head := applySites s encodeOutputHeader
  have readReg (r : Crypto.RISCV64.Reg) : head.reg r = s.reg r := by
    change (applySites s encodeOutputHeader).reg r = s.reg r
    simp only [CPU.reg, regs]
  change blockObservations (positionRows s encodeOutputHeader ++ positionRows head encodePrepareRecords) = _
  have split (first tail : List (CPU × Op)) :
      blockObservations (first ++ tail) = blockObservations first ++ blockObservations tail := List.map_append
  rw [split, encode_output_header_trace s pc dest,
    encode_prepare_records_trace head next ((readReg _).trans table) ((readReg _).trans wire)]
  rfl

theorem encoder_setup_trace_reads (items data out : Addr) :
    (encoderSetupTraceSites items data out).flatMap MeasureEventSite.reads =
      addressSpan (items + 16#64) 8 ++ addressSpan (items + 8#64) 8 ++ addressSpan (data + 8#64) 8 := by
  simp [encoderSetupTraceSites, encoderHeaderTraceSites, encoderPrepareTraceSites, bareSites, readSite,
    List.append_assoc]

private theorem setup_header_word {region : Crypto.Baseline.Region}
    (valid : region.Valid) (header : 24 ≤ region.bytes) {k : Nat} (word : k + 8 ≤ 24)
    {ptr : Addr} (read : ptr ∈ addressSpan (region.base + BitVec.ofNat 64 k) 8) :
    (Crypto.Baseline.Region.mk region.base 24).Contains ptr := by
  obtain ⟨lane, hl, rfl⟩ := List.mem_map.mp read
  have within : lane < 8 := List.mem_range.mp hl
  have bounds : region.base.toNat + region.bytes ≤ 2 ^ 64 := valid
  have headerValid : (Crypto.Baseline.Region.mk region.base 24).Valid := by
    change region.base.toNat + 24 ≤ 2 ^ 64
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ headerValid (k + lane) (by change k + lane < 24; omega)

theorem encoder_setup_trace_input {items data scratch out : Crypto.Baseline.Region} {io bo : Nat}
    {rs : Array Rlp.Reference.Record} {bytes : ByteArray} {mem : Crypto.Baseline.Memory}
    (table : Rlp.Layout.ItemsAt mem items io rs) (wire : Rlp.Layout.ByteListAt mem data bo bytes)
    {ptr : Addr} (seen : ptr ∈ (encoderSetupTraceSites items.base data.base out.base).flatMap MeasureEventSite.reads) :
    (Rlp.Layout.Call.encode items data scratch out io bo rs bytes).inputReadable ptr := by
  have itemsHeader : 24 ≤ items.bytes := by have := table.1.2.1; have := table.1.2.2.2.1; omega
  have dataHeader : 24 ≤ data.bytes := by have := wire.1.2.1; have := wire.1.2.2.2.1; omega
  rw [encoder_setup_trace_reads] at seen
  rcases List.mem_append.mp seen with tableRead | dataRead
  · rcases List.mem_append.mp tableRead with count | offset
    · exact .inl (.inl (setup_header_word table.1.1.1 itemsHeader (k := 16) (by decide) count))
    · exact .inl (.inl (setup_header_word table.1.1.1 itemsHeader (k := 8) (by decide) offset))
  · exact .inr (.inl (setup_header_word wire.1.1.1 dataHeader (k := 8) (by decide) dataRead))

#print axioms encode_start_forward_trace

end Rlp.RISCV64
