/-
  LeanSVM.Verify.MonoTransportTactic
  Tier-2 reusable SDK abstraction implementing:
    1. Generic preorder & monotone transport primitives (no Mathlib dependency):
       `ReflTransGen`, `TracePreorder` (instances for `Eq`, `Nat`/`UInt64` `LE.le`,
       `ModifiesOnly`, `ReflTransGen`, `ChainTrace`, `ProgramAgaveTrace`, `Star`, `RelTrace`,
       `ProdPreorder`, `ConjPreorder`), `FrozenAcross`, `MonoNatAcross`, `PersistentAcross`.
    2. Pure `TacticM` tactic `svm_mono_bfs` (0 macros, `focus`-wrapped, early-return, memoized
       `mdata`/`letE`/`fvar` DAG stripping, multi-hypothesis backtracking) closing `R s₀ sₖ`,
       `f s₀ = f sₖ`, `f s₀ ≤ f sₖ`, `P sₖ`, and conjunctions via BFS over local edges.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.SeparationFrameTactic
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.MetaTacticCore

set_option autoImplicit false

namespace LeanSVM.Verify.MonoTransportTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SeparationFrameTactic

/-! ### 1. Reflexive-Transitive Closure & `TracePreorder` Typeclass -/

section PreorderCore
universe u v

/-- Reflexive-transitive closure of a single-step transition relation `step`. -/
inductive ReflTransGen {α : Type u} (step : α → α → Prop) : α → α → Prop where
  | refl (a : α) : ReflTransGen step a a
  | tail {a b c : α} (hab : ReflTransGen step a b) (hbc : step b c) : ReflTransGen step a c

theorem ReflTransGen.single {α : Type u} {step : α → α → Prop} {a b : α} (h : step a b) :
    ReflTransGen step a b := ReflTransGen.tail (ReflTransGen.refl a) h
theorem ReflTransGen.trans {α : Type u} {step : α → α → Prop} {a b c : α}
    (hab : ReflTransGen step a b) (hbc : ReflTransGen step b c) : ReflTransGen step a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hstep ih => exact ReflTransGen.tail ih hstep
theorem ReflTransGen.head {α : Type u} {step : α → α → Prop} {a b c : α}
    (hab : step a b) (hbc : ReflTransGen step b c) : ReflTransGen step a c :=
  ReflTransGen.trans (ReflTransGen.single hab) hbc

/-- Lightweight reflexive-transitive preorder over trace states. -/
class TracePreorder {α : Type u} (R : α → α → Prop) : Prop where
  refl : ∀ a : α, R a a
  trans : ∀ {a b c : α}, R a b → R b c → R a c

theorem tracePreorder_of_eq {α : Type u} {R : α → α → Prop} [TracePreorder R]
    {a b : α} (h : a = b) : R a b := h ▸ TracePreorder.refl a
theorem tracePreorder_of_eq_symm {α : Type u} {R : α → α → Prop} [TracePreorder R]
    {a b : α} (h : a = b) : R b a := h ▸ TracePreorder.refl a
/-- Product preorder on pairs `α × β`. -/
def ProdPreorder {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop) :
    α × β → α × β → Prop := fun p q => R₁ p.1 q.1 ∧ R₂ p.2 q.2
/-- Conjunction preorder combining two preorders on the same state type `α`. -/
def ConjPreorder {α : Type u} (R₁ R₂ : α → α → Prop) : α → α → Prop :=
  fun a b => R₁ a b ∧ R₂ a b

instance instTracePreorderEq {α : Type u} : TracePreorder (Eq (α := α)) where
  refl _ := rfl
  trans h1 h2 := h1.trans h2
instance instTracePreorderNatLe : TracePreorder (LE.le : Nat → Nat → Prop) where
  refl := Nat.le_refl
  trans := Nat.le_trans
instance instTracePreorderUInt64Le : TracePreorder (LE.le : UInt64 → UInt64 → Prop) where
  refl _ := UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  trans h1 h2 := UInt64.le_iff_toNat_le.mpr
    (Nat.le_trans (UInt64.le_iff_toNat_le.mp h1) (UInt64.le_iff_toNat_le.mp h2))
instance instTracePreorderModifiesOnly (W : List Pubkey) : TracePreorder (ModifiesOnly W) where
  refl _ _ _ := rfl
  trans h1 h2 k hk := (h2 k hk).trans (h1 k hk)
instance instTracePreorderReflTransGen {α : Type u} (step : α → α → Prop) :
    TracePreorder (ReflTransGen step) where
  refl := ReflTransGen.refl
  trans := ReflTransGen.trans
instance instTracePreorderChainTrace (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    TracePreorder (ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners) where
  refl := ChainTrace.refl
  trans := ChainTrace.trans
instance instTracePreorderProgramAgaveTrace (progId : Pubkey) (prog : SvmProgram)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop) :
    TracePreorder
      (ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas) where
  refl := ProgramAgaveTrace.refl
  trans := ProgramAgaveTrace.trans
instance instTracePreorderStar {C : Type} (step : C → C → Prop) : TracePreorder (Star step) where
  refl := Star.refl
  trans h1 h2 := by
    induction h2 with
    | refl => exact h1
    | snoc _ hs ih => exact Star.snoc ih hs
instance instTracePreorderRelTrace {S L : Type} (step : S → S → L → Prop) :
    TracePreorder (RelTrace step) where
  refl := RelTrace.nil
  trans h1 h2 := by
    induction h2 with
    | nil => exact h1
    | snoc _ hs ih => exact RelTrace.snoc ih hs
instance instTracePreorderProd {α : Type u} {β : Type v}
    (R₁ : α → α → Prop) (R₂ : β → β → Prop) [TracePreorder R₁] [TracePreorder R₂] :
    TracePreorder (ProdPreorder R₁ R₂) where
  refl p := ⟨TracePreorder.refl p.1, TracePreorder.refl p.2⟩
  trans h1 h2 := ⟨TracePreorder.trans h1.1 h2.1, TracePreorder.trans h1.2 h2.2⟩
instance instTracePreorderConj {α : Type u}
    (R₁ R₂ : α → α → Prop) [TracePreorder R₁] [TracePreorder R₂] :
    TracePreorder (ConjPreorder R₁ R₂) where
  refl a := ⟨TracePreorder.refl a, TracePreorder.refl a⟩
  trans h1 h2 := ⟨TracePreorder.trans h1.1 h2.1, TracePreorder.trans h1.2 h2.2⟩

end PreorderCore

/-! ### 2. `FrozenAcross`, `MonoNatAcross`, and `PersistentAcross` Combinators -/

section TransportCombinators
universe u v w

/-- Observable `f : α → β` is frozen (invariant) across every `R`-transition. -/
def FrozenAcross {α : Type u} {β : Type v} (R : α → α → Prop) (f : α → β) : Prop :=
  ∀ ⦃a b : α⦄, R a b → f a = f b

/-- Numeric observable `f : α → Nat` is monotonically non-decreasing across `R`. -/
def MonoNatAcross {α : Type u} (R : α → α → Prop) (f : α → Nat) : Prop :=
  ∀ ⦃a b : α⦄, R a b → f a ≤ f b

/-- State predicate `P : α → Prop` is persistent (irreversible) across `R`. -/
def PersistentAcross {α : Type u} (R : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, R a b → P a → P b

variable {α : Type u} {β : Type v} {γ : Type w}

theorem frozen_refl (f : α → β) : FrozenAcross Eq f := fun _ _ h => congrArg f h
theorem frozen_const (R : α → α → Prop) (c : β) : FrozenAcross R (fun _ => c) := fun _ _ _ => rfl
theorem frozen_apply {R : α → α → Prop} {f : α → β} (hf : FrozenAcross R f) {a b : α}
    (hab : R a b) : f a = f b := hf hab
theorem frozen_apply_symm {R : α → α → Prop} {f : α → β} (hf : FrozenAcross R f) {a b : α}
    (hab : R a b) : f b = f a := (hf hab).symm
theorem frozen_trans {R : α → α → Prop} {f : α → β} (hf : FrozenAcross R f) {a b c : α}
    (hab : R a b) (hbc : R b c) : f a = f c := (hf hab).trans (hf hbc)
theorem frozen_comp {R : α → α → Prop} {f : α → β} (g : β → γ) (hf : FrozenAcross R f) :
    FrozenAcross R (fun a => g (f a)) := fun _ _ h => congrArg g (hf h)
theorem frozen_pair {R : α → α → Prop} {f : α → β} {g : α → γ}
    (hf : FrozenAcross R f) (hg : FrozenAcross R g) : FrozenAcross R (fun a => (f a, g a)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)
theorem frozen_of_step {step : α → α → Prop} {f : α → β} (hf : FrozenAcross step f) :
    FrozenAcross (ReflTransGen step) f := by
  intro a b h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hf hstep)
theorem frozen_of_star {C : Type} {step : C → C → Prop} {f : C → β} (hf : FrozenAcross step f) :
    FrozenAcross (Star step) f := by
  intro a b h
  induction h with
  | refl => rfl
  | snoc _ hstep ih => exact ih.trans (hf hstep)
theorem frozen_of_modifiesOnly {W : List Pubkey} {k : Pubkey} (hk : k ∉ W) :
    FrozenAcross (ModifiesOnly W) (fun c => c.accts k) := fun _ _ hMod => (hMod k hk).symm

theorem mono_refl (f : α → Nat) : MonoNatAcross Eq f := fun _ _ h => h ▸ Nat.le_refl _
theorem mono_const (R : α → α → Prop) (c : Nat) : MonoNatAcross R (fun _ => c) :=
  fun _ _ _ => Nat.le_refl c
theorem mono_of_frozen {R : α → α → Prop} {f : α → Nat} (hf : FrozenAcross R f) :
    MonoNatAcross R f := fun _ _ h => (hf h) ▸ Nat.le_refl _
theorem mono_apply {R : α → α → Prop} {f : α → Nat} (hf : MonoNatAcross R f) {a b : α}
    (hab : R a b) : f a ≤ f b := hf hab
theorem mono_trans {R : α → α → Prop} {f : α → Nat} (hf : MonoNatAcross R f) {a b c : α}
    (hab : R a b) (hbc : R b c) : f a ≤ f c := Nat.le_trans (hf hab) (hf hbc)
theorem mono_of_step {step : α → α → Prop} {f : α → Nat} (hf : MonoNatAcross step f) :
    MonoNatAcross (ReflTransGen step) f := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => exact Nat.le_trans ih (hf hstep)
theorem mono_add {R : α → α → Prop} {f g : α → Nat}
    (hf : MonoNatAcross R f) (hg : MonoNatAcross R g) : MonoNatAcross R (fun a => f a + g a) :=
  fun _ _ h => Nat.add_le_add (hf h) (hg h)
theorem mono_mul_const {R : α → α → Prop} {f : α → Nat} (hf : MonoNatAcross R f) (k : Nat) :
    MonoNatAcross R (fun a => f a * k) := fun _ _ h => Nat.mul_le_mul_right k (hf h)
theorem mono_const_mul {R : α → α → Prop} {f : α → Nat} (k : Nat) (hf : MonoNatAcross R f) :
    MonoNatAcross R (fun a => k * f a) := fun _ _ h => Nat.mul_le_mul_left k (hf h)
theorem mono_max {R : α → α → Prop} {f g : α → Nat}
    (hf : MonoNatAcross R f) (hg : MonoNatAcross R g) :
    MonoNatAcross R (fun a => max (f a) (g a)) := by
  intro a b h
  have h1 := hf h
  have h2 := hg h
  dsimp only
  omega
theorem mono_min {R : α → α → Prop} {f g : α → Nat}
    (hf : MonoNatAcross R f) (hg : MonoNatAcross R g) :
    MonoNatAcross R (fun a => min (f a) (g a)) := by
  intro a b h
  have h1 := hf h
  have h2 := hg h
  dsimp only
  omega

theorem persistent_refl (P : α → Prop) : PersistentAcross Eq P := fun _ _ h hp => h ▸ hp
theorem persistent_apply {R : α → α → Prop} {P : α → Prop} (hP : PersistentAcross R P)
    {a b : α} (hab : R a b) (ha : P a) : P b := hP hab ha
theorem persistent_trans {R : α → α → Prop} {P : α → Prop} (hP : PersistentAcross R P)
    {a b c : α} (hab : R a b) (hbc : R b c) (ha : P a) : P c := hP hbc (hP hab ha)
theorem persistent_of_step {step : α → α → Prop} {P : α → Prop} (hP : PersistentAcross step P) :
    PersistentAcross (ReflTransGen step) P := by
  intro a b h ha
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact hP hstep ih
theorem persistent_and {R : α → α → Prop} {P Q : α → Prop}
    (hP : PersistentAcross R P) (hQ : PersistentAcross R Q) :
    PersistentAcross R (fun a => P a ∧ Q a) := fun _ _ h hpq => ⟨hP h hpq.1, hQ h hpq.2⟩
theorem persistent_or {R : α → α → Prop} {P Q : α → Prop}
    (hP : PersistentAcross R P) (hQ : PersistentAcross R Q) :
    PersistentAcross R (fun a => P a ∨ Q a) :=
  fun _ _ h hpq => hpq.elim (fun hp => Or.inl (hP h hp)) (fun hq => Or.inr (hQ h hq))
theorem persistent_forall {ι : Sort v} {R : α → α → Prop} {P : ι → α → Prop}
    (hP : ∀ i : ι, PersistentAcross R (P i)) :
    PersistentAcross R (fun a => ∀ i : ι, P i a) := fun _ _ h hall i => hP i h (hall i)
theorem persistent_of_mono_ge {R : α → α → Prop} {f : α → Nat} (hf : MonoNatAcross R f) (k : Nat) :
    PersistentAcross R (fun a => k ≤ f a) := fun _ _ h hk => Nat.le_trans hk (hf h)
theorem persistent_of_frozen_eq {R : α → α → Prop} {f : α → β} (hf : FrozenAcross R f) (v : β) :
    PersistentAcross R (fun a => f a = v) := fun _ _ h hv => (hf h).symm.trans hv

end TransportCombinators

/-! ### 3. Pure `TacticM` Tactic `svm_mono_bfs` -/

section Tactics
open Lean Elab Tactic Meta
open LeanSVM.Verify.MetaTacticCore

private partial def resolveEnv (env : Array Expr) : Expr → Expr
  | .mdata _ e => resolveEnv env e
  | .bvar i =>
    if i < env.size then resolveEnv (env.extract 0 (env.size - 1 - i)) env[env.size - 1 - i]!
    else .bvar i
  | e => e

private def isOffTopicLeaf (env : Array Expr) (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isConstOf ``True then true
  else match e.eq? with
    | some (ty, _, _) => (resolveEnv env ty).consumeMData.isConstOf ``String
    | none => false

private structure DagState where
  bvarCache : Std.HashMap (Nat × Expr) Bool := {}
  fvarCache : Std.HashMap FVarId Bool := {}
  seenExpr : Std.HashSet Expr := {}

private partial def checkMonoTargetM (hasPersist : Bool) (env : Array Expr) (e : Expr) :
    StateT DagState MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .letE _ _ v b _ => checkMonoTargetM hasPersist (env.push v) b
  | .bvar i =>
    if i < env.size then
      let idx := env.size - 1 - i
      let key := (idx, env[idx]!)
      if let some b := (← get).bvarCache.get? key then return b
      let res ← checkMonoTargetM hasPersist (env.extract 0 idx) env[idx]!
      modify fun s => { s with bvarCache := s.bvarCache.insert key res }
      return res
    else return false
  | .fvar fv =>
    if let some b := (← get).fvarCache.get? fv then return b
    if let some d := (← getLCtx).find? fv then
      if let some v := d.value? then
        let res ← checkMonoTargetM hasPersist #[] v
        modify fun s => { s with fvarCache := s.fvarCache.insert fv res }
        return res
    return hasPersist
  | _ =>
    if (← get).seenExpr.contains e then return true
    if e.isAppOfArity ``And 2 then
      if ← checkMonoTargetM hasPersist env e.appFn!.appArg! then
        if ← checkMonoTargetM hasPersist env e.appArg! then
          modify fun s => { s with seenExpr := s.seenExpr.insert e }
          return true
      return false
    if isOffTopicLeaf env e then return false
    let ok := e.isAppOf ``Eq || e.isAppOf ``LE.le || e.isAppOf ``GE.ge || e.getAppNumArgs ≥ 2 || hasPersist
    if ok then modify fun s => { s with seenExpr := s.seenExpr.insert e }
    return ok

private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)
private partial def flattenAndHyps (depth : Nat) (pf ty : Expr) : MetaM (Array (Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  if depth > 0 && ty.isAppOfArity ``And 2 then
    return (← flattenAndHyps (depth - 1) (mkProj ``And 0 pf) ty.appFn!.appArg!) ++
      (← flattenAndHyps (depth - 1) (mkProj ``And 1 pf) ty.appArg!)
  return #[(pf, ty)]
private def collectLocalHyps : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then out := out ++ (← flattenAndHyps 6 d.toExpr d.type)
  return out
private def tryMetaOpt {α : Type} (act : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  try
    if let some v ← act then return some v
    restoreState saved
    return none
  catch _ => restoreState saved
             return none
private def findPreorderInst? (rel : Expr) : MetaM (Option Expr) := tryMetaOpt do
  let tpTy ← mkAppM ``TracePreorder #[rel]
  if let some inst ← synthInstance? tpTy then return some inst
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← eqRed d.type tpTy then return some d.toExpr
  return none
private def findOrAddNode (nodes : Array Expr) (x : Expr) : MetaM (Nat × Array Expr) := do
  for i in [:nodes.size] do
    if ← eqRed nodes[i]! x then return (i, nodes)
  return (nodes.size, nodes.push x)
private def addEdge (nodes : Array Expr) (adj : Array (Array (Nat × Expr)))
    (u v pf : Expr) : MetaM (Array Expr × Array (Array (Nat × Expr))) := do
  let (ui, nodes) ← findOrAddNode nodes u
  let (vi, nodes) ← findOrAddNode nodes v
  let mut adj := adj
  while adj.size < nodes.size do adj := adj.push #[]
  return (nodes, adj.set! ui (adj[ui]!.push (vi, pf)))

private def collectGraph (rel inst : Expr) (hyps : Array (Expr × Expr)) :
    MetaM (Array Expr × Array (Array (Nat × Expr))) := do
  let mut (nodes, adj) : Array Expr × Array (Array (Nat × Expr)) := (#[], #[])
  let dom? ← match ← whnf (← inferType rel) with
    | .forallE _ dom _ _ => pure (some dom)
    | _ => pure none
  let (isEqRel, isLeRel) := (rel.isAppOf ``Eq, rel.isAppOf ``LE.le)
  let stepRtg? := if rel.isAppOfArity ``ReflTransGen 2 then some rel.appArg! else none
  let stepStar? := if rel.isAppOfArity ``Star 2 then some rel.appArg! else none
  let isChainTr := rel.isAppOfArity ``ChainTrace 5
  for (pf, ty) in hyps do
    if ty.isApp && ty.appFn!.isApp then
      let (rHy, u, v) := (ty.appFn!.appFn!, ty.appFn!.appArg!, ty.appArg!)
      if ← eqRed rHy rel then
        (nodes, adj) ← addEdge nodes adj u v pf
        if isEqRel then (nodes, adj) ← addEdge nodes adj v u (← mkAppM ``Eq.symm #[pf])
        continue
      if isLeRel && ty.isAppOfArity ``GE.ge 4 then
        let leRel := mkApp2 (mkConst ``LE.le [0]) ty.appFn!.appFn!.appFn!.appArg! ty.appFn!.appFn!.appArg!
        if ← eqRed leRel rel then
          (nodes, adj) ← addEdge nodes adj v u pf
          continue
      if let some st := stepRtg? then
        if ← eqRed rHy st then
          (nodes, adj) ← addEdge nodes adj u v (← mkAppM ``ReflTransGen.single #[pf])
          continue
      if let some st := stepStar? then
        if ← eqRed rHy st then
          (nodes, adj) ← addEdge nodes adj u v (← mkAppM ``Star.snoc #[← mkAppM ``Star.refl #[u], pf])
          continue
      if isChainTr && ty.isAppOfArity ``ChainStep 7 then
        if let some lpf ← (try some <$> mkAppM ``ChainTrace.single #[pf] catch _ => pure none) then
          if ← eqRed (← inferType lpf) (mkApp2 rel u v) then
            (nodes, adj) ← addEdge nodes adj u v lpf
            continue
    if !isEqRel then
      if let some (eqTy, u, v) := ty.eq? then
        if let some dom := dom? then
          if ← eqRed eqTy dom then
            let pfFwd ← mkAppOptM ``tracePreorder_of_eq #[none, rel, inst, u, v, pf]
            let pfRev ← mkAppOptM ``tracePreorder_of_eq_symm #[none, rel, inst, u, v, pf]
            (nodes, adj) ← addEdge nodes adj u v pfFwd
            (nodes, adj) ← addEdge nodes adj v u pfRev
  return (nodes, adj)

private def bfsPath? (rel inst : Expr) (hyps : Array (Expr × Expr)) (src dst : Expr) :
    MetaM (Option Expr) := do
  if ← eqRed src dst then return some (← mkAppOptM ``TracePreorder.refl #[none, rel, inst, src])
  let (nodes, adj) ← collectGraph rel inst hyps
  let (srcIdx, nodes) ← findOrAddNode nodes src
  let (dstIdx, nodes) ← findOrAddNode nodes dst
  let mut adj := adj
  while adj.size < nodes.size do adj := adj.push #[]
  let mut parent : Array (Option (Nat × Expr)) := Array.replicate nodes.size none
  let mut visited : Array Bool := (Array.replicate nodes.size false).set! srcIdx true
  let mut (queue, qHead, found) := (#[srcIdx], 0, false)
  while qHead < queue.size && !found do
    let u := queue[qHead]!
    qHead := qHead + 1
    for (v, edgePf) in adj[u]! do
      if !visited[v]! then
        visited := visited.set! v true
        parent := parent.set! v (some (u, edgePf))
        if v == dstIdx then
          found := true
          break
        queue := queue.push v
  if !found then return none
  let mut (cur, edges) := (dstIdx, (#[] : Array Expr))
  while cur != srcIdx do
    let some (prev, epf) := parent[cur]! | return none
    edges := edges.push epf
    cur := prev
  if edges.isEmpty then return none
  let mut (acc, idx) := (edges[edges.size - 1]!, edges.size - 1)
  while idx > 0 do
    idx := idx - 1
    acc ← mkAppOptM ``TracePreorder.trans #[none, rel, inst, none, none, none, acc, edges[idx]!]
  return some acc

private def matchApp1? (fn target : Expr) : MetaM (Option Expr) := tryMetaOpt do
  if target.isApp then
    if ← eqRed target.appFn! fn then return some target.appArg!
  if let .forallE _ dom _ _ ← whnf (← inferType fn) then
    let mv ← mkFreshExprMVar dom
    if ← withTransparency .reducible (isDefEq (mkApp fn mv) target) then
      let val ← instantiateMVars mv
      if !val.hasMVar then return some val
  return none
private def preorderOrLift? (rel : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  if let some inst ← findPreorderInst? rel then return some (rel, inst, false)
  tryMetaOpt do
    let rtg ← mkAppM ``ReflTransGen #[rel]
    if let some inst ← findPreorderInst? rtg then return some (rtg, inst, true)
    return none
private def tryWithBacktrack (act : TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  try
    if ← act then return true
    restoreState saved
    return false
  catch _ => restoreState saved
             return false
private def assignIfDefEq (pf tgt : Expr) : TacticM Bool := tryWithBacktrack do
  if ← isDefEq (← inferType pf) tgt then
    (← getMainGoal).assign pf
    replaceMainGoal []
    return true
  return false

private def tryClosePreorder (hyps : Array (Expr × Expr)) (tgt : Expr) : TacticM Bool := do
  let (rel, src, dst) ←
    if tgt.isAppOfArity ``GE.ge 4 then
      let leRel := mkApp2 (mkConst ``LE.le [0]) tgt.appFn!.appFn!.appFn!.appArg! tgt.appFn!.appFn!.appArg!
      pure (leRel, tgt.appArg!, tgt.appFn!.appArg!)
    else if tgt.isApp && tgt.appFn!.isApp then pure (tgt.appFn!.appFn!, tgt.appFn!.appArg!, tgt.appArg!)
    else return false
  let some inst ← findPreorderInst? rel | return false
  let some pf ← bfsPath? rel inst hyps src dst | return false
  assignIfDefEq pf tgt
private def tryCloseFrozen (hyps : Array (Expr × Expr)) (tgt : Expr) : TacticM Bool := do
  let some (_, lhs, rhs) := tgt.eq? | return false
  for (hF, hTy) in hyps do
    unless hTy.isAppOfArity ``FrozenAcross 4 do continue
    if ← tryWithBacktrack do
      let (rel, fn) := (hTy.appFn!.appArg!, hTy.appArg!)
      let some s0 ← matchApp1? fn lhs | return false
      let some sk ← matchApp1? fn rhs | return false
      let some (useRel, inst, lifted) ← preorderOrLift? rel | return false
      let useHF ← if lifted then mkAppM ``frozen_of_step #[hF] else pure hF
      if let some hPath ← bfsPath? useRel inst hyps s0 sk then
        if ← assignIfDefEq (← mkAppM ``frozen_apply #[useHF, hPath]) tgt then return true
      if let some hPath ← bfsPath? useRel inst hyps sk s0 then
        if ← assignIfDefEq (← mkAppM ``frozen_apply_symm #[useHF, hPath]) tgt then return true
      return false
    then return true
  return false
private def tryCloseMono (hyps : Array (Expr × Expr)) (tgt : Expr) : TacticM Bool := do
  let (lhs, rhs) ←
    if tgt.isAppOfArity ``LE.le 4 then pure (tgt.appFn!.appArg!, tgt.appArg!)
    else if tgt.isAppOfArity ``GE.ge 4 then pure (tgt.appArg!, tgt.appFn!.appArg!)
    else return false
  for (hM, hTy) in hyps do
    let (isMono, isFrz) := (hTy.isAppOfArity ``MonoNatAcross 3, hTy.isAppOfArity ``FrozenAcross 4)
    unless isMono || isFrz do continue
    if ← tryWithBacktrack do
      let (rel, fn) := (hTy.appFn!.appArg!, hTy.appArg!)
      let some s0 ← matchApp1? fn lhs | return false
      let some sk ← matchApp1? fn rhs | return false
      let baseHM ← if isMono then pure hM else mkAppM ``mono_of_frozen #[hM]
      let some (useRel, inst, lifted) ← preorderOrLift? rel | return false
      let useHM ← if lifted then mkAppM ``mono_of_step #[baseHM] else pure baseHM
      let some hPath ← bfsPath? useRel inst hyps s0 sk | return false
      assignIfDefEq (← mkAppM ``mono_apply #[useHM, hPath]) tgt
    then return true
  return false
private def tryClosePersistent (hyps : Array (Expr × Expr)) (tgt : Expr) : TacticM Bool := do
  for (hP, hTy) in hyps do
    unless hTy.isAppOfArity ``PersistentAcross 3 do continue
    if ← tryWithBacktrack do
      let (rel, pred) := (hTy.appFn!.appArg!, hTy.appArg!)
      let some sk ← matchApp1? pred tgt | return false
      let some (useRel, inst, lifted) ← preorderOrLift? rel | return false
      let useHP ← if lifted then mkAppM ``persistent_of_step #[hP] else pure hP
      for (hInit, hInitTy) in hyps do
        if ← tryWithBacktrack do
          let some s0 ← matchApp1? pred hInitTy | return false
          let some hPath ← bfsPath? useRel inst hyps s0 sk | return false
          assignIfDefEq (← mkAppM ``persistent_apply #[useHP, hPath, hInit]) tgt
        then return true
      return false
    then return true
  return false
private def isMonoTargetOk : TacticM Bool := withMainContext do
  let tgt0 ← instantiateMVars (← getMainTarget)
  let hasP := (← collectLocalHyps).any fun (_, ty) => ty.isAppOf ``PersistentAcross
  (checkMonoTargetM hasP #[] tgt0).run' {}
private def runMonoAtom (tgt : Expr) : TacticM Bool := withMainContext do
  let hyps ← collectLocalHyps
  if ← tryClosePreorder hyps tgt then return true
  if ← tryCloseFrozen hyps tgt then return true
  if ← tryCloseMono hyps tgt then return true
  tryClosePersistent hyps tgt
private partial def runMonoConj : TacticM Bool := tryWithBacktrack do
  if (← getGoals).isEmpty then return true
  unless ← isMonoTargetOk do return false
  let mut go := true
  while go && !(← getGoals).isEmpty do
    go := false
    if let .letE _ ty v b _ := (← instantiateMVars (← getMainTarget)).consumeMData then
      let g ← getMainGoal
      if ← isProp ty then
        replaceMainGoal [(← g.intro1).2]
        go := true
      else if b.consumeMData.isLet then
        replaceMainGoal [← g.replaceTargetDefEq (b.instantiate1 v).headBeta]
        go := true
      else
        match ← dsimpTargetOnly? g with
        | none => replaceMainGoal []
        | some g' =>
          replaceMainGoal [g']
          go := g' != g
  if (← getGoals).isEmpty then return true
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  if tgt.isAppOfArity ``And 2 then
    for g in ← applyConstR (← getMainGoal) ``And.intro do
      setGoals [g]
      unless ← runMonoConj do return false
    setGoals []
    return true
  runMonoAtom tgt

/-- Close multi-hop preorder transitivity (`R s₀ sₖ`), frozen observables (`f s₀ = f sₖ`),
    monotone `Nat` bounds (`f s₀ ≤ f sₖ`), persistent state predicates (`P sₖ`), and
    conjunctions thereof by BFS over local preorder/step edges. -/
elab "svm_mono_bfs" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  unless ← isMonoTargetOk do
    restoreState saved
    throwError "svm_mono_bfs: goal is not a preorder or monotone transport target"
  unless ← runMonoConj do
    restoreState saved
    throwError "svm_mono_bfs: could not find a monotone transport path in local context"

end Tactics

/-! ### 4. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_mono_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private theorem bench_six_hop_frozen_mono_persistent
    {S C : Type} (R : S → S → Prop) [TracePreorder R]
    (cfg : S → C) (slot : S → Nat) (resolved : S → Prop)
    (s0 s1 s2 s3 s4 s5 s6 : S)
    (h01 : R s0 s1) (h12 : R s1 s2) (h23 : R s2 s3)
    (h34 : R s3 s4) (h45 : R s4 s5) (h56 : R s5 s6)
    (hCfg : FrozenAcross R cfg) (hSlot : MonoNatAcross R slot)
    (hRes : PersistentAcross R resolved) (hInit : resolved s0) :
    R s0 s6 ∧ cfg s0 = cfg s6 ∧ slot s0 ≤ slot s6 ∧ resolved s6 := by
  check_mono_budget "Benchmark 1: 6-hop preorder + frozen + mono + persistent (svm_mono_bfs)" svm_mono_bfs

private theorem bench_mixed_step_lift_and_modifiesOnly
    {S C : Type} (step : S → S → Prop) (cfg : S → C) (slot : S → Nat) (done : S → Prop)
    (s0 s1 s2 s3 : S) (h01 : step s0 s1) (h12 : ReflTransGen step s1 s2) (h23 : step s2 s3)
    (hCfg : FrozenAcross step cfg) (hSlot : MonoNatAcross step slot)
    (hDone : PersistentAcross step done) (hInit : done s0)
    (W : List Pubkey) (c0 c1 c2 : Chain) (hM01 : ModifiesOnly W c0 c1) (hM12 : ModifiesOnly W c1 c2) :
    ReflTransGen step s0 s3 ∧ cfg s0 = cfg s3 ∧ slot s0 ≤ slot s3 ∧ done s3 ∧ ModifiesOnly W c0 c2 := by
  check_mono_budget "Benchmark 2: Mixed step-lift + ModifiesOnly (svm_mono_bfs)" svm_mono_bfs

example (_s1 _s2 : String) (hEq : _s1 = _s2) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    a ≤ c ∧ _s1 = _s2 := by
  fail_if_success (have _ : True := by svm_mono_bfs)
  fail_if_success (have _ : _s1 = _s2 := by svm_mono_bfs)
  fail_if_success (have _ : c ≤ a := by svm_mono_bfs)
  constructor
  · svm_mono_bfs
  · guard_target = _s1 = _s2
    exact hEq

example {S : Type} (R : S → S → Prop) [TracePreorder R] (s0 s1 s2 : S)
    (h01 : R s0 s1) (h12 : R s1 s2) :
    let pair := (s0, s2)
    let pick := true
    (match pick with | true => R pair.1 pair.2 | false => R pair.2 pair.1) ∧
      (let f := fun p : S × S => p.1
       R (f pair) pair.2) := by
  svm_mono_bfs

example (a b c : Nat) (hab : a < b) (hbc : b ≤ c) :
    let x := a
    have _hle : x ≤ b := Nat.le_of_lt hab
    x ≤ c := by
  svm_mono_bfs

end SelfTest

end LeanSVM.Verify.MonoTransportTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.MonoTransportTactic."
