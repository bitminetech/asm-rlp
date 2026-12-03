import RlpProofs.ARM64.DecodeScheduled

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Preserves)

theorem decode_call_cases {c : Call} (f : Rlp.Baseline.function c = .decode) :
    ∃ encoded items offset bytes, c = .decode encoded items offset bytes := by
  cases c <;> simp [Rlp.Baseline.function] at f
  exact ⟨_,_,_,_,rfl⟩

/-- The decoder can only mutate its output loan, including on a partial failure. -/
theorem decode_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .decode c p a s →
    ∀ out trace, target.run p a (fun _ m => m) c.instructionBound s = some (out,trace) →
    ∀ addr, ¬p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬w.Contains addr) →
      target.memory out addr = target.memory s addr := by
  intro c p a s entry out trace actual addr _ outside
  obtain ⟨e,i,k,b,rfl⟩ := decode_call_cases entry.1
  obtain ⟨final,_,run,_,_,_,_,_,_,frame,_⟩ := decode_scheduled entry (external := fun _ m => m) (fun _ _ _ _ => rfl)
  have same : out = final := congrArg Prod.fst (Option.some.inj (actual.symm.trans run))
  exact same ▸ frame rfl addr (outside i (by simp [Call.mutableRegions]))

private theorem decode_calls_eq {c d : Call} (lc : Rlp.Baseline.function c = .decode)
    (rc : Rlp.Baseline.function d = .decode) (same : c.samePublic d) : c = d := by
  obtain ⟨e,i,k,b,rfl⟩ := decode_call_cases lc
  obtain ⟨e',i',k',b',rfl⟩ := decode_call_cases rc
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  rfl

theorem decode_public_status {c d : Call} {p a s u ex ey x tx y ty}
    (left : Rlp.Baseline.Entry target .decode c p a s) (right : Rlp.Baseline.Entry target .decode d p a u)
    (same : c.samePublic d) (keepX : Preserves (p.footprint c) ex) (keepY : Preserves (p.footprint d) ey)
    (runX : target.run p a ex c.instructionBound s = some (x,tx))
    (runY : target.run p a ey d.instructionBound u = some (y,ty)) : target.status x = target.status y := by
  obtain rfl := decode_calls_eq left.1 right.1 same
  obtain ⟨e,i,k,b,rfl⟩ := decode_call_cases left.1
  obtain ⟨f,_,fr,_,_,_,_,valueF,_,_,_⟩ := decode_scheduled left keepX
  obtain ⟨g,_,gr,_,_,_,_,valueG,_,_,_⟩ := decode_scheduled right keepY
  have fx : f = x := congrArg Prod.fst (Option.some.inj (fr.symm.trans runX))
  have gy : g = y := congrArg Prod.fst (Option.some.inj (gr.symm.trans runY))
  subst f; subst g
  cases ref : rlp_decode b i.bytes with
  | error z =>
    simp only [Call.resultAt,ref] at valueF valueG
    exact (show target.status x = z.code from valueF).trans (show target.status y = z.code from valueG).symm
  | ok rows =>
    simp only [Call.resultAt,ref] at valueF valueG
    exact (show target.status x = 0 ∧ ItemsAt _ i 24 rows from valueF).1.trans
      (show target.status y = 0 ∧ ItemsAt _ i 24 rows from valueG).1.symm

/-- Public decoder inputs fix each linked retirement, memory access and
observed stack pointer under arbitrary independent preserving schedules. -/
theorem decode_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .decode c p a s → Rlp.Baseline.Entry target .decode d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x,tx) →
      target.run p a ey d.instructionBound u = some (y,ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepX keepY x tx y ty runX runY
  have status := decode_public_status left right same keepX keepY runX runY
  obtain rfl := decode_calls_eq left.1 right.1 same
  obtain ⟨e,i,k,b,rfl⟩ := decode_call_cases left.1
  obtain ⟨f,first,fr,shapeF,_⟩ := decode_scheduled left keepX
  obtain ⟨g,last,gr,shapeG,_⟩ := decode_scheduled right keepY
  have fx : tx = first := congrArg Prod.snd (Option.some.inj (runX.symm.trans fr))
  have gy : ty = last := congrArg Prod.snd (Option.some.inj (runY.symm.trans gr))
  have sp : s.sp = u.sp := left.2.2.2.2.stackTop.trans right.2.2.2.2.stackTop.symm
  exact ⟨by rw [fx,gy,shapeF,shapeG,sp],status⟩

/-- For arbitrary preserving schedules, public input fixes every table write.
This also covers open-list links on errors and untouched output padding. -/
theorem decode_public_output_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .decode c p a s → Rlp.Baseline.Entry target .decode d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x,tx) →
      target.run p a ey d.instructionBound u = some (y,ty) →
      ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬c.permitsSecretOutput addr →
        target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p a s u ex ey left right same keepX keepY x tx y ty runX runY region borrowed addr inside _ before
  obtain rfl := decode_calls_eq left.1 right.1 same
  obtain ⟨e,i,k,b,rfl⟩ := decode_call_cases left.1
  have ri : region = i := by simpa [Call.mutableRegions] using borrowed
  subst region
  obtain ⟨f,_,fr,_,_,_,_,_,_,_,writeF⟩ := decode_scheduled left keepX
  obtain ⟨g,_,gr,_,_,_,_,_,_,_,writeG⟩ := decode_scheduled right keepY
  have fx : f = x := congrArg Prod.fst (Option.some.inj (fr.symm.trans runX))
  have gy : g = y := congrArg Prod.fst (Option.some.inj (gr.symm.trans runY))
  subst f; subst g
  exact (writeF addr inside).trans ((applyDecodeWrites_sameByte i.base (decodeWrites b i.bytes) before).trans
    (writeG addr inside).symm)

end Rlp.ARM64
