import RlpModels.X86_64.Execution

namespace Rlp.X86_64

open X86

private theorem depthAfter_succ {form : Form} {depth : Nat}
    (continues : ¬ (form = .ret ∧ depth = 0)) :
    form.depthAfter (depth + 1) = form.depthAfter depth + 1 := by
  by_cases returns : form = .ret
  · subst form
    have nonzero : depth ≠ 0 := fun h => continues ⟨rfl, h⟩
    change depth + 1 - 1 = depth - 1 + 1
    omega
  · cases form <;> first | rfl | contradiction

set_option maxRecDepth 12000 in
/-- A terminating native fragment can execute one level deeper and then
continue at its caller. The enclosing run uses the same actual instructions
and observations, including the callee's return. -/
theorem runUntilReturn_attach {base : Val} {allowed : Access → Bool} {schedule : Schedule}
    {fuel tailFuel depth tick : Nat} {state middle final : Cpu} {head tail : List Event}
    (callee : runUntilReturn base allowed schedule fuel depth tick state = some (middle, head))
    (resumeCaller : runUntilReturn base allowed schedule tailFuel 0 (tick + head.length) middle =
      some (final, tail)) :
    runUntilReturn base allowed schedule (fuel + tailFuel) (depth + 1) tick state =
      some (final, head ++ tail) := by
  induction fuel generalizing depth tick state middle head with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at callee
    rw [show fuel + 1 + tailFuel = fuel + tailFuel + 1 by omega, runUntilReturn.eq_2]
    cases step : stepLoaded base allowed {state with mem := schedule tick state} with
    | none => rw [step] at callee; contradiction
    | some retired =>
      obtain ⟨form, event, next⟩ := retired
      try rw [step] at callee
      try rw [step]
      simp only [Bind.bind, Option.bind] at callee ⊢
      rw [if_neg (fun h : form = .ret ∧ depth + 1 = 0 => by omega)]
      by_cases done : form = .ret ∧ depth = 0
      · rw [if_pos done] at callee
        have same : (next, [event]) = (middle, head) := Option.some.inj callee
        have returned : next = middle := congrArg Prod.fst same
        have observed : [event] = head := congrArg Prod.snd same
        obtain ⟨rfl, rfl⟩ := done
        subst middle
        subst head
        have longer := runUntilReturn_moreFuel base allowed schedule resumeCaller fuel
        rw [Nat.add_comm tailFuel fuel, List.length_singleton] at longer
        rw [show Form.ret.depthAfter (0 + 1) = 0 by rfl, longer]
        rfl
      · rw [if_neg done] at callee
        cases more : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [more] at callee; contradiction
        | some result =>
          obtain ⟨localFinal, localTrace⟩ := result
          rw [more] at callee
          change some (localFinal, event :: localTrace) = some (middle, head) at callee
          have same : (localFinal, event :: localTrace) = (middle, head) := Option.some.inj callee
          have reached : localFinal = middle := congrArg Prod.fst same
          have observed : event :: localTrace = head := congrArg Prod.snd same
          subst middle
          subst head
          have resumeAt : runUntilReturn base allowed schedule tailFuel 0 ((tick + 1) + localTrace.length)
              localFinal = some (final, tail) := by
            rw [show tick + 1 + localTrace.length = tick + (event :: localTrace).length by simp; omega]
            exact resumeCaller
          rw [depthAfter_succ done, ih more resumeAt]
          rfl

set_option maxRecDepth 12000 in
/-- A first-returning execution takes exactly the number of instructions in
its observation list, independently of unused fuel. -/
theorem runUntilReturn_exactFuel {base : Val} {allowed : Access → Bool} {schedule : Schedule}
    {fuel depth tick : Nat} {state out : Cpu} {trace : List Event}
    (actual : runUntilReturn base allowed schedule fuel depth tick state = some (out, trace)) :
    runUntilReturn base allowed schedule trace.length depth tick state = some (out, trace) := by
  induction fuel generalizing depth tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at actual
    cases step : stepLoaded base allowed {state with mem := schedule tick state} with
    | none => rw [step] at actual; contradiction
    | some retired =>
      obtain ⟨form, event, next⟩ := retired
      rw [step] at actual
      simp only [Bind.bind, Option.bind] at actual
      by_cases done : form = .ret ∧ depth = 0
      · rw [if_pos done] at actual
        have seen : [event] = trace := congrArg Prod.snd (Option.some.inj actual)
        subst trace
        change runUntilReturn base allowed schedule (0 + 1) depth tick state = some (out, [event])
        rw [runUntilReturn.eq_2, step]
        simpa only [Bind.bind, Option.bind, if_pos done] using actual
      · rw [if_neg done] at actual
        cases rest : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [rest] at actual; contradiction
        | some result =>
          obtain ⟨final, later⟩ := result
          rw [rest] at actual
          change some (final, event :: later) = some (out, trace) at actual
          have seen : event :: later = trace := congrArg Prod.snd (Option.some.inj actual)
          subst trace
          rw [List.length_cons, runUntilReturn.eq_2, step]
          simp only [Bind.bind, Option.bind, if_neg done]
          rw [ih rest]
          exact actual

/-- A sequential fragment has no dependence on the enclosing schedule tick. -/
theorem runUntilReturn_sequential_tick (base : Val) (allowed : Access → Bool)
    (fuel depth tick otherTick : Nat) (state : Cpu) :
    runUntilReturn base allowed sequential fuel depth tick state =
      runUntilReturn base allowed sequential fuel depth otherTick state := by
  induction fuel generalizing depth tick otherTick state with
  | zero => rfl
  | succ fuel ih =>
    simp only [runUntilReturn.eq_2, sequential]
    cases stepLoaded base allowed state with
    | none => rfl
    | some retired =>
      obtain ⟨form, event, next⟩ := retired
      simp only [Bind.bind, Option.bind]
      rw [ih (form.depthAfter depth) (tick + 1) (otherTick + 1) next]

theorem runUntilReturn_length {base : Val} {allowed : Access → Bool} {schedule : Schedule}
    {fuel depth tick : Nat} {state out : Cpu} {trace : List Event}
    (actual : runUntilReturn base allowed schedule fuel depth tick state = some (out, trace)) :
    trace.length ≤ fuel := by
  induction fuel generalizing depth tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at actual
    cases step : stepLoaded base allowed {state with mem := schedule tick state} with
    | none => rw [step] at actual; contradiction
    | some retired =>
      obtain ⟨form, event, next⟩ := retired
      rw [step] at actual
      simp only [Bind.bind, Option.bind] at actual
      by_cases done : form = .ret ∧ depth = 0
      · rw [if_pos done] at actual
        have seen : [event] = trace := congrArg Prod.snd (Option.some.inj actual)
        simp [← seen]
      · rw [if_neg done] at actual
        cases rest : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [rest] at actual; contradiction
        | some result =>
          obtain ⟨final, later⟩ := result
          rw [rest] at actual
          change some (final, event :: later) = some (out, trace) at actual
          have seen : event :: later = trace := congrArg Prod.snd (Option.some.inj actual)
          rw [← seen, List.length_cons]
          exact Nat.succ_le_succ (ih rest)

end Rlp.X86_64
