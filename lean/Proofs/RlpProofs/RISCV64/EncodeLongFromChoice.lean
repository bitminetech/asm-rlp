import RlpProofs.RISCV64.EncodeLongPieces
import RlpProofs.RISCV64.EncodeWidthPrepare
import RlpProofs.RISCV64.EncodeLeafChoice

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def EncodePiecePath.widen {c : Call} {p : Placement} {s : CPU} {bytes : ByteArray} {exit low high : Nat}
    (path : EncodePiecePath c p s bytes exit low) (bound : low ≤ high) :
    EncodePiecePath c p s bytes exit high :=
  { path with within := Nat.le_trans path.within bound }

private theorem width_prelude_keeps (s : CPU) (r : Reg) (stable : r ∉ [5#5,7#5]) :
    (applySites s encodeByteWidthEnter).reg r = s.reg r := by
  apply encode_frame_rows
  have known : encodeByteWidthEnter.all (fun row =>
      (encodeWrites row.2).all fun j => decide (j ∈ [5#5,7#5])) = true := by decide
  intro row member wrote
  exact stable (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp known row member) r wrote))

theorem encode_long_byte_branch (s : CPU) {c : Call} {p : Placement} {data : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + 0x9e#64)
    (long : 56 ≤ data.size) (fits : 1 + byteLength data.size + data.size < wordLimit)
    (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separated : ∀ i < data.size, ∀ j < 1 + byteLength data.size + data.size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < 1 + byteLength data.size + data.size,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s ((encodeBytes data).toOption.getD ByteArray.empty)
      0x138 (72 + 6 * data.size)) := by
  change 1 + byteLength data.size + data.size < 2^64 at fits
  let discovered := applySites s encodeByteWidthEnter
  let n := byteLength data.size
  let next := encodeWidthRun n discovered
  obtain ⟨enter, reached, loaded, clear, beforeMem⟩ := encode_byte_width_enter s pc
  obtain ⟨scan, finished, _, digits, afterMem⟩ :=
    encode_width_run discovered reached (loaded.trans length) (by omega) (by omega)
  have code := enter.append scan
  have checked : encodeWidthUnit.all (fun row =>
      (encodeWrites row.2).all fun j => decide (j ∈ [5#5,7#5])) = true := by decide
  have saved (r : Reg) (keep : r ∉ [5#5,7#5]) : next.reg r = s.reg r :=
    (encoder_rows_supported_registers scan (encode_byte_width_sites n discovered) checked r keep).trans
      (width_prelude_keeps s r keep)
  have mem : next.mem = s.mem := afterMem.trans beforeMem
  have count : next.reg 7#5 = BitVec.ofNat 64 n := by rw [digits, clear, BitVec.zero_add]
  have ptr : next.reg 15#5 = s.reg 15#5 := saved _ (by decide)
  have dst : next.reg 10#5 = s.reg 10#5 := saved _ (by decide)
  obtain ⟨piece⟩ := encode_long_bytes_piece next (c := c) (p := p) finished long fits
    ((saved _ (by decide)).trans length) count (by rw [mem,ptr]; exact input)
    (by rw [ptr,dst]; exact separated) (by rw [ptr]; exact read) (by rw [dst]; exact write)
  have grant1 : AuthorizedRows c p (positionRows s encodeByteWidthEnter) :=
    encoder_fetch_rows s _ (by decide)
  have grant2 : AuthorizedRows c p (encodeWidthSteps n discovered) :=
    encoder_rows_supported_scope (encode_byte_width_sites n discovered) (by decide)
  have amount : (positionRows s encodeByteWidthEnter ++ encodeWidthSteps n discovered).length ≤ 2 + 3 * n := by
    have exactly : (positionRows s encodeByteWidthEnter).length = 2 := rfl
    rw [List.length_append,exactly,encode_width_steps_count]
  have result := piece.prepend code amount (grant1.append grant2) mem (fun r keep =>
    saved r (fun wrote => keep (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wrote ⊢
      tauto)))
  have nFits : n ≤ 8 := byteLength_le_of_lt (show data.size < 256^8 by omega)
  exact ⟨result.widen (by omega)⟩

theorem encode_long_list_branch (s : CPU) {c : Call} {p : Placement} {payload : Nat}
    (pc : s.pc = Routine.encode.address p.code.base + 0xfc#64)
    (large : 56 ≤ payload) (fits : prefixSize payload + payload < wordLimit)
    (length : s.reg 14#5 = BitVec.ofNat 64 (prefixSize payload + payload))
    (write : ∀ i < 1 + byteLength payload,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s ((lengthPrefix .list payload).toOption.getD ByteArray.empty)
      0x138 117) := by
  change prefixSize payload + payload < 2^64 at fits
  let initialized := applySites s encodeListWidthEnter
  obtain ⟨lead, nextPC, first, leadMem⟩ := encode_list_width_enter s pc
  have initialKeep (r : Reg) (keep : r ≠ 7#5) : initialized.reg r = s.reg r := by
    apply encode_frame_rows
    have check : encodeListWidthEnter.all (fun row =>
        (encodeWrites row.2).all (fun j => decide (j = 7#5))) = true := by decide
    intro row member wrote
    exact keep (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row member) r wrote))
  have widthPos : 1 ≤ byteLength payload := byteLength_pos (by omega)
  obtain ⟨rows,ready,scan,fuel,marker,bits,value,same,sites⟩ :=
    encode_list_width_loop initialized large fits (by decide : 0 < 1) widthPos nextPC
      ((initialKeep _ (by decide)).trans length) first
  have code := lead.append scan
  have mem : ready.mem = s.mem := same.trans leadMem
  have checked : encodeListWidthSites.all (fun row =>
      (encodeWrites row.2).all fun j => decide (j ∈ [6#5,7#5,28#5,29#5,30#5])) = true := by decide
  have kept (r : Reg) (unchanged : r ∉ [6#5,7#5,28#5,29#5,30#5]) : ready.reg r = s.reg r :=
    (encoder_rows_supported_registers scan sites checked r unchanged).trans
      (initialKeep r (fun eq => unchanged (by simp [eq])))
  obtain ⟨headerPath,_⟩ := EncodeDigitStream.list.long_prefix_scope ready (c := c) (p := p) large
    (show payload < wordLimit from (show payload < 2^64 by omega)) marker value bits (by rw [kept 10#5 (by decide)]; exact write)
  have grant1 : AuthorizedRows c p (positionRows s encodeListWidthEnter) :=
    encoder_fetch_rows s _ (by decide)
  have grant2 : AuthorizedRows c p rows := encoder_rows_supported_scope sites (by decide)
  have amount : (positionRows s encodeListWidthEnter ++ rows).length ≤ 1 + 9 * byteLength payload := by
    have firstLen : (positionRows s encodeListWidthEnter).length = 1 := rfl
    rw [List.length_append,firstLen]
    omega
  have result := headerPath.prepend code amount (grant1.append grant2) mem (fun r unchanged =>
    kept r (fun wrote => unchanged (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wrote ⊢
      tauto)))
  have count : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 by omega)
  exact ⟨result.widen (by omega)⟩

#print axioms encode_long_byte_branch
#print axioms encode_long_list_branch

end Rlp.RISCV64
