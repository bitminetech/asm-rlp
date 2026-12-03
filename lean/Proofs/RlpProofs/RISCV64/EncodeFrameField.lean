import RlpProofs.RISCV64.EncodePublicOutput

namespace Rlp.RISCV64

open Rlp.Layout

theorem encode_frame_field : ∀ c p a s, Rlp.Baseline.Entry target .encode c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬w.Contains addr) →
      target.memory final addr = target.memory s addr := by
  intro c p auth s entry final trace actual addr outsideStack outside
  obtain ⟨items,data,scratch,out,io,bo,rs,bytes,rfl⟩ := encode_call entry.1
  obtain ⟨other,observed,done,_,_,_,_,_,_,frame,_⟩ :=
    encode_functional entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1
      (advance := fun _ m => m) (fun _ _ _ _ => rfl)
  have equal : final = other := congrArg Prod.fst (Option.some.inj (actual.symm.trans done))
  rw [equal]
  exact frame rfl addr outsideStack (outside scratch (by simp [Call.mutableRegions]))
    (outside out (by simp [Call.mutableRegions]))

#print axioms encode_frame_field

end Rlp.RISCV64
