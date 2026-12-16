/-
  LeanSVM.Compiler.ParGuard
  Guarded sequencing with an overlapped runtime form (`aeyakovenko/lean-svm#91`).

  `guarded check rest` is the pure specification: run `check`, fail with its diagnostic if it
  reports one, otherwise return `rest`. `guardedPar` is the runtime form: it spawns `check` on a
  worker thread, evaluates `rest` on the calling thread while the worker runs, and only then
  joins. The join inspects `check` first, so a `check` diagnostic still wins over any failure of
  `rest` and the reported error is the one the sequential specification reports.

  `Task.spawn fn` is definitionally `⟨fn ()⟩` in the logic, so the two forms are equal by `rfl`.
  Callers install `guardedPar` behind `@[csimp]` equations, which leaves every specification
  and every theorem about it untouched.
-/
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ParGuard

/-- Sequential specification: the `check` diagnostic has priority over the outcome of `rest`. -/
def guarded {ε α : Type} (check : Unit → Option ε) (rest : Unit → Except ε α) : Except ε α :=
  match check () with
  | some e => .error e
  | none => rest ()

/-- Join a running check with an already evaluated continuation result. Kept out of line so the
    compiler cannot sink the evaluation of `r` below the blocking `Task.get`. -/
@[noinline] def join {ε α : Type} (t : Task (Option ε)) (r : Except ε α) : Except ε α :=
  match t.get with
  | some e => .error e
  | none => r

/-- Runtime form of `guarded`: `check` runs on a worker thread while `rest` is evaluated on the
    calling thread. Both always run to completion, which keeps the error priority exact. -/
@[noinline] def guardedPar {ε α : Type} (check : Unit → Option ε) (rest : Unit → Except ε α) :
    Except ε α :=
  let t := Task.spawn check
  join t (rest ())

/-- The joined result is the sequential match on the task value. -/
theorem join_eq {ε α : Type} (t : Task (Option ε)) (r : Except ε α) :
    join t r = (match t.get with
      | some e => .error e
      | none => r) := rfl

/-- The overlapped runtime form computes exactly the sequential specification. -/
theorem guardedPar_eq {ε α : Type} (check : Unit → Option ε) (rest : Unit → Except ε α) :
    guardedPar check rest = guarded check rest := rfl

/-- A reported check diagnostic is the result, whatever `rest` evaluates to. -/
theorem guardedPar_check_error {ε α : Type} (check : Unit → Option ε) (rest : Unit → Except ε α)
    (e : ε) (h : check () = some e) : guardedPar check rest = .error e := by
  rw [guardedPar_eq]
  unfold guarded
  rw [h]

/-- A passing check leaves exactly the continuation result. -/
theorem guardedPar_check_ok {ε α : Type} (check : Unit → Option ε) (rest : Unit → Except ε α)
    (h : check () = none) : guardedPar check rest = rest () := by
  rw [guardedPar_eq]
  unfold guarded
  rw [h]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ParGuard."

end LeanSVM.Compiler.ParGuard
