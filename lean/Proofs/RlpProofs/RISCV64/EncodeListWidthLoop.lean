import RlpProofs.RISCV64.EncodeListWidthEffects
import RlpProofs.RISCV64.EncodeSitesMembership

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open EthLib.Base.ByteOrder
open Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

private theorem list_candidate_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xfe#64) :
    ControlPath .encode base s (positionRows s encodeListWidthCandidate)
      (applySites s encodeListWidthCandidate) := by
  apply ControlPath.of_rows _
  · intro row member
    apply encode_list_width_sites
    simp only [List.mem_append]
    tauto
  · intro j bound
    change j < 4 at bound
    interval_cases j <;> simp only [encodeListWidthCandidate, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

private theorem list_test_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x10a#64) :
    ControlPath .encode base s (positionRows s encodeListWidthTest) (applySites s encodeListWidthTest) := by
  apply ControlPath.of_rows _
  · intro row member
    apply encode_list_width_sites
    simp only [List.mem_append]
    tauto
  · intro j bound
    change j < 3 at bound
    interval_cases j <;> simp only [encodeListWidthTest, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

private theorem list_increment_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x116#64) :
    ControlPath .encode base s (positionRows s encodeListWidthAdvance)
      (applySites s encodeListWidthAdvance) := by
  apply ControlPath.of_rows _
  · intro row member
    apply encode_list_width_sites
    simp only [List.mem_append]
    tauto
  · intro j bound
    change j < 2 at bound
    interval_cases j <;> simp only [encodeListWidthAdvance, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

def encodeListWidthSites : List (Nat × Op) :=
  encodeListWidthCandidate ++ encodeListWidthTest ++ encodeListWidthAdvance

private theorem candidate_sites (s : CPU) (row : CPU × Op)
    (seen : row ∈ positionRows s encodeListWidthCandidate) :
    row.2 ∈ encodeListWidthSites.map Prod.snd := by
  simp only [encodeListWidthSites, List.map_append, List.mem_append]
  exact Or.inl (Or.inl (position_row_sites seen))

private theorem test_sites (s : CPU) (row : CPU × Op)
    (seen : row ∈ positionRows s encodeListWidthTest) :
    row.2 ∈ encodeListWidthSites.map Prod.snd := by
  simp only [encodeListWidthSites, List.map_append, List.mem_append]
  exact Or.inl (Or.inr (position_row_sites seen))

private theorem advance_sites (s : CPU) (row : CPU × Op)
    (seen : row ∈ positionRows s encodeListWidthAdvance) :
    row.2 ∈ encodeListWidthSites.map Prod.snd := by
  simp only [encodeListWidthSites, List.map_append, List.mem_append]
  exact Or.inr (position_row_sites seen)

theorem encode_list_width_loop (s : CPU) {base : Addr} {payload guess : Nat}
    (long : 56 ≤ payload) (totalFits : prefixSize payload + payload < wordLimit)
    (positive : 0 < guess) (guessBound : guess ≤ byteLength payload)
    (pc : s.pc = Routine.encode.address base + 0xfe#64)
    (length : s.reg 14#5 = BitVec.ofNat 64 (prefixSize payload + payload))
    (width : s.reg 7#5 = BitVec.ofNat 64 guess) :
    ∃ rows out, ControlPath .encode base s rows out ∧
      rows.length ≤ 9 * (byteLength payload - guess + 1) ∧
      out.pc = Routine.encode.address base + 0x11a#64 ∧
      out.reg 7#5 = BitVec.ofNat 64 (byteLength payload) ∧
      out.reg 28#5 = BitVec.ofNat 64 payload ∧ out.mem = s.mem ∧
      (∀ row ∈ rows, row.2 ∈ encodeListWidthSites.map Prod.snd) := by
  let total := prefixSize payload + payload
  have fits : payload < wordLimit := by omega
  have maxWidth : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from fits)
  have totalEq : total = 1 + byteLength payload + payload := by
    dsimp only [total]
    rw [prefix_long long]
  have enough : guess + 1 ≤ total := by omega
  let cand := applySites s encodeListWidthCandidate
  have lead := list_candidate_control s pc
  obtain ⟨candPC, candValue, candWidth, candTotal, candMem⟩ :=
    encode_list_candidate_effect s (by omega : guess ≤ 8) enough length width
  have doneIff : (1 + guess ≤ total ∧ (guess = 8 ∨ total - 1 - guess < 256^guess)) ↔
      guess = byteLength payload := list_width_candidate_fits long fits positive guessBound
  by_cases lastWidth : guess = 8
  · have finalWidth := doneIff.mp ⟨by omega,Or.inl lastWidth⟩
    refine ⟨_, cand, lead, ?_, ?_, candWidth.trans (width.trans (congrArg (BitVec.ofNat 64) finalWidth)), ?_, candMem, candidate_sites s⟩
    · change 4 ≤ _
      omega
    · change (applySites s encodeListWidthCandidate).pc = _
      rw [candPC, if_pos lastWidth, pc, BitVec.add_assoc] <;> rfl
    · change (applySites s encodeListWidthCandidate).reg 28#5 = _
      exact candValue.trans (congrArg (BitVec.ofNat 64) (by omega))
  have testPC : cand.pc = Routine.encode.address base + 0x10a#64 := by
    change (applySites s encodeListWidthCandidate).pc = _
    rw [candPC, if_neg lastWidth, pc, BitVec.add_assoc] <;> rfl
  let tested := applySites cand encodeListWidthTest
  have leadTest := lead.append (list_test_control cand testPC)
  obtain ⟨reach, value, sameWidth, sameTotal, memory⟩ := encode_list_test_effect cand
    (by omega : guess < 8) (show total-1-guess < 2^64 by exact Nat.lt_of_le_of_lt (by omega) totalFits)
    candValue (candWidth.trans width)
  by_cases good : total - 1 - guess < 256^guess
  · have finalWidth := doneIff.mp ⟨by omega,Or.inr good⟩
    refine ⟨_, tested, leadTest, ?_, ?_, ?_, ?_, memory.trans candMem, ?_⟩
    · change 7 ≤ _
      omega
    · change (applySites cand encodeListWidthTest).pc = _
      rw [reach, if_pos good, testPC, BitVec.add_assoc] <;> rfl
    · exact sameWidth.trans (candWidth.trans (width.trans (congrArg (BitVec.ofNat 64) finalWidth)))
    · exact value.trans (candValue.trans (congrArg (BitVec.ofNat 64) (by omega)))
    · intro row seen
      rcases List.mem_append.mp seen with early | later
      · exact candidate_sites s row early
      · exact test_sites cand row later
  have advancePC : tested.pc = Routine.encode.address base + 0x116#64 := by
    change (applySites cand encodeListWidthTest).pc = _
    rw [reach, if_neg good, testPC, BitVec.add_assoc] <;> rfl
  let inc := applySites tested encodeListWidthAdvance
  have leadInc := leadTest.append (list_increment_control tested advancePC)
  obtain ⟨again, incr, stillTotal, stillMem⟩ :=
    encode_list_increment_effect tested (sameWidth.trans (candWidth.trans width))
  have againPC : inc.pc = Routine.encode.address base + 0xfe#64 := by
    change (applySites tested encodeListWidthAdvance).pc = _
    rw [again, advancePC, BitVec.add_assoc] <;> rfl
  have below : guess < byteLength payload := by
    by_contra no
    have equality : guess = byteLength payload := by omega
    rcases (doneIff.mpr equality).2 with top | enough
    · exact lastWidth top
    · exact good enough
  obtain ⟨rest,done,following,work,finish,width,value,mem,site⟩ :=
    encode_list_width_loop inc long totalFits (by omega : 0 < guess+1) (by omega : guess+1 ≤ byteLength payload)
      againPC (stillTotal.trans (sameTotal.trans (candTotal.trans length))) incr
  refine ⟨_, done, leadInc.append following, ?_, finish, width, value,
    mem.trans (stillMem.trans (memory.trans candMem)), ?_⟩
  · simp only [List.length_append]
    have before : (positionRows s encodeListWidthCandidate).length = 4 := rfl
    have checks : (positionRows cand encodeListWidthTest).length = 3 := rfl
    have step : (positionRows tested encodeListWidthAdvance).length = 2 := rfl
    omega
  · intro row seen
    rcases List.mem_append.mp seen with previous | later
    · rcases List.mem_append.mp previous with front | next
      · rcases List.mem_append.mp front with first | test
        · exact candidate_sites s row first
        · exact test_sites cand row test
      · exact advance_sites tested row next
    · exact site row later
termination_by byteLength payload - guess
decreasing_by omega

#print axioms encode_list_width_loop

end Rlp.RISCV64
