import RlpProofs.RISCV64.EncodeAdmissionScope
import RlpProofs.RISCV64.EncodeSitesMembership

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)

private def admissionSites : List (Nat × Op) :=
  [(0x18,encodeNestedGuard)] ++ encodeRootCheck ++ encodeReadCapacity ++ encodeCheckPayloadCapacity ++
    [(0x140,encodeShortStatus),(0x142,encodeShortJoin),(0x144,encodeOverflowStatus)]

private theorem admission_sites_reached (s : CPU) (root cap : Nat) :
    ∀ entry ∈ encodeAdmissionTrace s root cap, entry.2 ∈ admissionSites.map Prod.snd := by
  let next := encodeNestedGuard.step s
  let tested := applySites next encodeRootCheck
  let checked := applySites tested encodeReadCapacity
  let done := applySites checked encodeCheckPayloadCapacity
  have guard (row : CPU × Op) (same : row ∈ [(s,encodeNestedGuard)]) :
      row.2 ∈ admissionSites.map Prod.snd := by
    have operation := congrArg Prod.snd (List.mem_singleton.mp same)
    rw [operation]
    simp only [admissionSites,List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false,true_or]
  have rootRows (row : CPU × Op) (seen : row ∈ positionRows next encodeRootCheck) :
      row.2 ∈ admissionSites.map Prod.snd := by
    have h := position_row_sites seen
    simp only [admissionSites,List.map_append,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  have capRows (row : CPU × Op) (seen : row ∈ positionRows tested encodeReadCapacity) :
      row.2 ∈ admissionSites.map Prod.snd := by
    have h := position_row_sites seen
    simp only [admissionSites,List.map_append,List.mem_append]
    exact Or.inl (Or.inl (Or.inr h))
  have subRows (row : CPU × Op) (seen : row ∈ positionRows checked encodeCheckPayloadCapacity) :
      row.2 ∈ admissionSites.map Prod.snd := by
    have h := position_row_sites seen
    simp only [admissionSites,List.map_append,List.mem_append]
    exact Or.inl (Or.inr h)
  have overflow (row : CPU × Op) (seen : row ∈ [(tested,encodeOverflowStatus)]) :
      row.2 ∈ admissionSites.map Prod.snd := by
    have operation := congrArg Prod.snd (List.mem_singleton.mp seen)
    rw [operation]
    simp only [admissionSites,List.map_append,List.mem_append]
    exact Or.inr (by simp)
  have capacity (s : CPU) (row : CPU × Op)
      (seen : row ∈ [(s,encodeShortStatus),(encodeShortStatus.step s,encodeShortJoin)]) :
      row.2 ∈ admissionSites.map Prod.snd := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with first | second
    · rw [congrArg Prod.snd first]
      simp only [admissionSites,List.map_append,List.mem_append]
      exact Or.inr (by simp)
    · rw [congrArg Prod.snd second]
      simp only [admissionSites,List.map_append,List.mem_append]
      exact Or.inr (by simp)
  unfold encodeAdmissionTrace
  split
  · intro row seen
    rcases List.mem_append.mp seen with first | last
    · rcases List.mem_append.mp first with a | b
      · exact guard row a
      · exact rootRows row b
    · exact overflow row last
  split
  · intro row seen
    rcases List.mem_append.mp seen with first | last
    · rcases List.mem_append.mp first with past | reads
      · rcases List.mem_append.mp past with a | b
        · exact guard row a
        · exact rootRows row b
      · exact capRows row reads
    · exact capacity checked row last
  have head (row : CPU × Op) (seen : row ∈ [(s,encodeNestedGuard)] ++ positionRows next encodeRootCheck ++
      positionRows tested encodeReadCapacity ++ positionRows checked encodeCheckPayloadCapacity) :
      row.2 ∈ admissionSites.map Prod.snd := by
    rcases List.mem_append.mp seen with head | foot
    · rcases List.mem_append.mp head with a | b
      · rcases List.mem_append.mp a with first | second
        · exact guard row first
        · exact rootRows row second
      · exact capRows row b
    · exact subRows row foot
  split
  · intro row seen
    rcases List.mem_append.mp seen with a | b
    · exact head row a
    · exact capacity done row b
  · exact head

theorem encode_admission_frame (s last : CPU) {base : Addr} {root cap : Nat}
    (execution : ControlPath .encode base s (encodeAdmissionTrace s root cap) last)
    (r : Reg) (unchanged : r ∉ [5#5,6#5,7#5,10#5]) :
    last.reg r = s.reg r :=
  encoder_rows_supported_registers execution (admission_sites_reached s root cap) (by decide) r unchanged

#print axioms encode_admission_frame

end Rlp.RISCV64
