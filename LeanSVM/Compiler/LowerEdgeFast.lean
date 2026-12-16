/-
  LeanSVM.Compiler.LowerEdgeFast
  One-pass join-point protection for IR jump edges (`aeyakovenko/lean-svm#91`).

  `LowerControl.edgeCheck` requires `jpProtected ctx pr s.jpMap` for every block parameter `pr`
  of the jump target. Decided parameter by parameter, each parameter recomputes the join-point
  closure of `s.jpMap`, rebuilds its membership set and rewalks every closure node. Only the
  `avoids pr` test depends on the parameter, so `jpProtectedAllBool` computes the closure and its
  membership set once and walks the closure nodes once, testing all parameters at each captured
  representation. `jpProtectedAllBool_eq` proves it equal to the per-parameter decision, which
  lets `LowerControl` install it behind a `@[csimp]` equation without changing `edgeCheck`.
-/
import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerEdgeFast

open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate

/-- Membership test for a closure: one `Std.HashSet` built up front for long closures, a linear
    scan for short ones (the same threshold as `jpProtectedBool`). -/
def closureMem (ids : List Nat) : Nat → Bool :=
  if ids.length > 16 then
    let s : Std.HashSet Nat := Std.HashSet.ofList ids
    fun j => s.contains j
  else
    fun j => ids.contains j

theorem closureMem_iff (ids : List Nat) (j : Nat) : closureMem ids j = true ↔ j ∈ ids := by
  unfold closureMem
  split
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
  · exact List.contains_iff_mem

/-- Protection of all `params` against the closed join set `ids`, in one walk over `ids`. -/
def protectedAllFor (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) : Bool :=
  let mem := closureMem ids
  roots.all (fun q => mem q.2) &&
    ids.all (fun i => match ctx.cert.nodes[i]? with
      | none => false
      | some n =>
        n.varMap.all (fun p => params.all (fun r => avoids r p.2)) &&
          n.jpMap.all (fun q => mem q.2))

theorem protectedAllFor_iff (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) :
    protectedAllFor ctx params roots ids = true ↔
      (∀ q ∈ roots, q.2 ∈ ids) ∧ ∀ i ∈ ids, ∃ n, ctx.cert.nodes[i]? = some n ∧
        (∀ p ∈ n.varMap, ∀ r ∈ params, avoids r p.2 = true) ∧ ∀ q ∈ n.jpMap, q.2 ∈ ids := by
  unfold protectedAllFor
  simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff]
  constructor
  · rintro ⟨hroots, hids⟩
    refine ⟨hroots, ?_⟩
    intro i hi
    have hi' := hids i hi
    cases hnode : ctx.cert.nodes[i]? with
    | none =>
      rw [hnode] at hi'
      exact absurd hi' (by simp)
    | some n =>
      rw [hnode] at hi'
      simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff] at hi'
      exact ⟨n, rfl, hi'.1, hi'.2⟩
  · rintro ⟨hroots, hids⟩
    refine ⟨hroots, ?_⟩
    intro i hi
    obtain ⟨n, hnode, hvar, hjp⟩ := hids i hi
    rw [hnode]
    simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff]
    exact ⟨hvar, hjp⟩

/-- One-pass decision of `jpProtected ctx pr roots` for every `pr ∈ params`. With no parameters
    nothing is computed, exactly like the per-parameter decision. -/
def jpProtectedAllBool (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat)) :
    Bool :=
  params.isEmpty || protectedAllFor ctx params roots (jpClosure ctx roots)

theorem jpProtectedAllBool_iff (ctx : LowerCtx) (params : List VReg)
    (roots : List (MonoVar × Nat)) :
    jpProtectedAllBool ctx params roots = true ↔ ∀ pr ∈ params, jpProtected ctx pr roots := by
  unfold jpProtectedAllBool
  cases params with
  | nil => simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_or, protectedAllFor_iff]
    unfold jpProtected
    constructor
    · rintro ⟨hroots, hids⟩ pr hpr
      refine ⟨hroots, ?_⟩
      intro i hi
      obtain ⟨n, hnode, hvar, hjp⟩ := hids i hi
      exact ⟨n, hnode, fun p hp => hvar p hp pr hpr, hjp⟩
    · intro h
      have h0 := h a List.mem_cons_self
      refine ⟨h0.1, ?_⟩
      intro i hi
      obtain ⟨n, hnode, _, hjp⟩ := h0.2 i hi
      refine ⟨n, hnode, ?_, hjp⟩
      intro p hp r hr
      obtain ⟨n', hnode', hvar', _⟩ := (h r hr).2 i hi
      have hn : n' = n := Option.some.inj (hnode'.symm.trans hnode)
      subst hn
      exact hvar' p hp

/-- The one-pass decision equals the per-parameter decision used by `edgeCheck`. -/
theorem jpProtectedAllBool_eq (ctx : LowerCtx) (params : List VReg)
    (roots : List (MonoVar × Nat)) :
    jpProtectedAllBool ctx params roots =
      params.all (fun pr => decide (jpProtected ctx pr roots)) := by
  rw [Bool.eq_iff_iff, jpProtectedAllBool_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerEdgeFast."

end LeanSVM.Compiler.LowerEdgeFast
