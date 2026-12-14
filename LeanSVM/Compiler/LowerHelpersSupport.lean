import LeanSVM.Compiler.LowerLayout
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerHelpers.Support

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Symbolic parallel bindings use the same last-binding-wins convention as both machines. -/
def bindReps : VarMap → List Nat → List VarRep → Option VarMap
  | m, [], [] => some m
  | m, p :: ps, r :: rs => bindReps ((p, r) :: m) ps rs
  | _, _, _ => none

def word (st : IRState) : VarRep → UInt64
  | .reg r => st.vregs r
  | .constScalar c => c
  | _ => 0

mutual
def value (st : IRState) : VarRep → MonoVal
  | .erased => .erased
  | .ctorTag t fs => .ctor t (valueList st fs)
  | r => .scalar (word st r)
def valueList (st : IRState) : List VarRep → List MonoVal
  | [] => []
  | r :: rs => value st r :: valueList st rs
end

mutual
/-- Consume the flattened scalar registers of a representation from the front of `regs`. -/
def consumeRegs? : VarRep → List VReg → Option (List VReg)
  | .erased, regs => some regs
  | .reg r, r' :: regs => if r == r' then some regs else none
  | .ctorTag _ fs, regs => consumeRegsList? fs regs
  | _, _ => none

def consumeRegsList? : List VarRep → List VReg → Option (List VReg)
  | [], regs => some regs
  | f :: fs, regs => (consumeRegs? f regs).bind (consumeRegsList? fs)
end

theorem consumeRegs_value (st : IRState) (rep : VarRep) :
    ∀ regs rest v, consumeRegs? rep regs = some rest → rep.Matches st v → v = value st rep := by
  induction rep using VarRep.rec
    (motive_2 := fun fs => ∀ regs rest vs, consumeRegsList? fs regs = some rest →
      VarRep.MatchesList st fs vs → vs = valueList st fs)
  case reg r =>
    intro regs rest v hc hm
    cases regs with
    | nil => simp [consumeRegs?] at hc
    | cons r' regs' =>
      cases v
      all_goals simp_all [VarRep.Matches, value, word]
  case erased =>
    intro regs rest v hc hm
    cases v
    all_goals simp_all [VarRep.Matches, value]
  case ctorTag t fs ih =>
    intro regs rest v hc hm
    cases v with
    | ctor t' vs =>
      obtain ⟨rfl, hms⟩ := hm
      simp only [value, ih regs rest vs hc hms]
    | _ => simp [VarRep.Matches] at hm
  case nil =>
    rename_i regs rest vs hc hm
    cases vs with
    | nil => rfl
    | cons _ _ => simp [VarRep.MatchesList] at hm
  case cons =>
    rename_i head tail ihf ihfs regs rest vs hc hm
    cases vs with
    | nil => simp [VarRep.MatchesList] at hm
    | cons v vs =>
      simp only [consumeRegsList?, Option.bind_eq_some_iff] at hc
      obtain ⟨mid, h1, h2⟩ := hc
      obtain ⟨hm1, hm2⟩ := hm
      simp only [valueList, ihf regs mid v h1 hm1, ihfs mid rest vs h2 hm2]
  all_goals intro regs rest v hc hm
  all_goals simp [consumeRegs?] at hc

mutual
/-- Verify that callee representation `cr` matches caller representation `sr` under the
    callee-to-caller register map `im`. -/
def repMatchesMap (im : VarMap) : VarRep → VarRep → Bool
  | .erased, .erased => true
  | .reg r, .reg s => decide (im.lookup? r = some (.reg s))
  | .ctorTag t fs, .ctorTag t' gs => t == t' && repMatchesMapList im fs gs
  | _, _ => false

def repMatchesMapList (im : VarMap) : List VarRep → List VarRep → Bool
  | [], [] => true
  | f :: fs, g :: gs => repMatchesMap im f g && repMatchesMapList im fs gs
  | _, _ => false
end

theorem repMatchesMap_sound {im : VarMap} {st st' : IRState}
    (hbound : ∀ r s, im.lookup? r = some (.reg s) → st'.vregs r = st.vregs s)
    (cr : VarRep) :
    ∀ sr, repMatchesMap im cr sr = true → cr.Matches st' (value st sr) := by
  induction cr using VarRep.rec
    (motive_2 := fun fs => ∀ gs, repMatchesMapList im fs gs = true →
      VarRep.MatchesList st' fs (valueList st gs))
  case erased =>
    intro sr h
    cases sr
    all_goals simp_all [repMatchesMap, value, VarRep.Matches]
  case reg r =>
    intro sr h
    cases sr with
    | reg s =>
      simp only [repMatchesMap, decide_eq_true_eq] at h
      simp only [value, word, VarRep.Matches]
      exact hbound r s h
    | _ => simp [repMatchesMap] at h
  case ctorTag t fs ih =>
    intro sr h
    cases sr with
    | ctorTag t' gs =>
      simp only [repMatchesMap, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hlist⟩ := h
      exact ⟨rfl, ih gs hlist⟩
    | _ => simp [repMatchesMap] at h
  case nil =>
    rename_i gs h
    cases gs
    · exact True.intro
    · simp [repMatchesMapList] at h
  case cons =>
    rename_i head tail ihf ihfs gs h
    cases gs with
    | nil => simp [repMatchesMapList] at h
    | cons g gs =>
      simp only [repMatchesMapList, Bool.and_eq_true] at h
      exact ⟨ihf g h.1, ihfs gs h.2⟩
  all_goals intro sr h
  all_goals cases sr
  all_goals simp [repMatchesMap] at h

mutual
/-- Rebind every leaf register of a representation positionally from `regs`. -/
def rebindFlat : VarRep → List VReg → Option (VarRep × List VReg)
  | .erased, regs => some (.erased, regs)
  | .reg _, r :: regs => some (.reg r, regs)
  | .ctorTag t fs, regs =>
    (rebindFlatList fs regs).map fun (fs', rest) => (.ctorTag t fs', rest)
  | _, _ => none

def rebindFlatList : List VarRep → List VReg → Option (List VarRep × List VReg)
  | [], regs => some ([], regs)
  | f :: fs, regs => do
    let (f', rest1) ← rebindFlat f regs
    let (fs', rest2) ← rebindFlatList fs rest1
    some (f' :: fs', rest2)
end

/-- Rebind a whole list of argument representations consuming `regs` exactly. -/
def rebindFlatAll (rs : List VarRep) (regs : List VReg) : Option (List VarRep) :=
  match rebindFlatList rs regs with
  | some (hs, []) => some hs
  | _ => none

theorem bindReps_reg_sound {st st' : IRState} :
    ∀ {m : VarMap} {ps rs : List VReg} {im : VarMap},
      (∀ r s, m.lookup? r = some (.reg s) → st'.vregs r = st.vregs s) →
      (∀ i, i < ps.length → ∀ p r, ps[i]? = some p → rs[i]? = some r → st'.vregs p = st.vregs r) →
      bindReps m ps (rs.map VarRep.reg) = some im →
      ∀ r s, im.lookup? r = some (.reg s) → st'.vregs r = st.vregs s := by
  intro m ps
  induction ps generalizing m with
  | nil =>
    intro rs im hm _ hb
    cases rs with
    | nil =>
      cases hb
      exact hm
    | cons _ _ => simp [bindReps] at hb
  | cons p ps ih =>
    intro rs im hm hidx hb
    cases rs with
    | nil => simp [bindReps] at hb
    | cons r rs =>
      apply ih (m := (p, .reg r) :: m) (rs := rs) ?_ ?_ hb
      · intro x s hx
        by_cases he : x = p
        · subst he
          simp only [VarMap.lookup?, List.find?, beq_self_eq_true, Option.map_some,
            Option.some.injEq] at hx
          cases hx
          exact hidx 0 (Nat.zero_lt_succ _) x r rfl rfl
        · have hne : (p == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
          simp only [VarMap.lookup?, List.find?, hne] at hx
          exact hm x s hx
      · intro i hi p' r' hp hr
        exact hidx (i + 1) (Nat.succ_lt_succ hi) p' r' hp hr

def symbolicEnv (st : IRState) (m : VarMap) : MonoEnv :=
  ⟨fun v => (m.lookup? v).map (value st), []⟩

theorem symbolic_bind (st : IRState) (m : VarMap) (p : Nat) (r : VarRep) :
    (symbolicEnv st m).bind p (value st r) = symbolicEnv st ((p, r) :: m) := by
  unfold symbolicEnv MonoEnv.bind
  congr 1
  funext v
  by_cases h : v = p
  · simp [VarMap.lookup?, h]
  · simp [VarMap.lookup?, h, Ne.symm h]

theorem bind_source (st : IRState) {m ps rs bs}
    (h : bindReps m ps rs = some bs) :
    bindAll (symbolicEnv st m) ps (rs.map (value st)) = some (symbolicEnv st bs) := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      rfl
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simpa only [List.map_cons, bindAll, symbolic_bind] using ih h

theorem bind_regs (st base : IRState) {m ps rs bs}
    (hm : ∀ r, base.vregs r = word st ((m.lookup? r).getD (.constScalar 0)))
    (h : bindReps m ps rs = some bs) :
    ∀ r, (bindParallelVals base (ps.zip (rs.map (word st)))).vregs r =
      word st ((bs.lookup? r).getD (.constScalar 0)) := by
  induction ps generalizing m rs base with
  | nil =>
    cases rs
    · cases h
      exact hm
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      apply ih (base := base.setVReg p (word st a)) (m := (p, a) :: m) ?_ h
      intro r
      by_cases he : r = p
      · simp [IRState.setVReg, VarMap.lookup?, he]
      · simp [IRState.setVReg, VarMap.lookup?, he, Ne.symm he, hm]

/-- An erased argument consumes a source parameter only. Scalar arguments consume one IR parameter.
    Flattened constructor arguments consume their leaf scalar registers in positional order. -/
def argumentReps (m : VarMap) : List MonoAtom → List VReg → Option (List VarRep)
  | [], [] => some []
  | a :: args, regs =>
    if ValueRel m a .erased then
      (argumentReps m args regs).map (.erased :: ·)
    else match regs with
      | r :: regs' =>
        if ValueRel m a (.reg r) then
          (argumentReps m args regs').map (.reg r :: ·)
        else match a with
          | .var v =>
            match m.lookup? v with
            | some (.ctorTag t fs) =>
              match consumeRegs? (.ctorTag t fs) (r :: regs') with
              | some rest => (argumentReps m args rest).map (.ctorTag t fs :: ·)
              | none => none
            | _ => none
          | _ => none
      | [] =>
        match a with
        | .var v =>
          match m.lookup? v with
          | some (.ctorTag t fs) =>
            match consumeRegs? (.ctorTag t fs) [] with
            | some rest => (argumentReps m args rest).map (.ctorTag t fs :: ·)
            | none => none
          | _ => none
        | _ => none
  | _, _ => none

private theorem lookup_mem_pair {m : VarMap} {v : MonoVar} {rep : VarRep}
    (h : m.lookup? v = some rep) : (v, rep) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hpred := List.find?_some hp
  have heq : p.1 = v := beq_iff_eq.mp hpred
  have hpair : p = (v, p.2) := Prod.ext heq rfl
  exact hpair ▸ hmem

theorem arguments_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args regs rs} (h : argumentReps m args regs = some rs) :
    evalAtoms env args = some (rs.map (value st)) := by
  induction args generalizing regs rs with
  | nil =>
    cases regs
    · cases h
      rfl
    · contradiction
  | cons a args ih =>
    simp only [argumentReps] at h
    split at h
    next he =>
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, hv'⟩ := value_sound hm he
      have heq : v = .erased := by
        cases v
        all_goals simp_all [VarRep.Matches]
      simp [evalAtoms, hv, heq, ih ht, value]
    next =>
      split at h
      next r regs' =>
        split at h
        next he =>
          obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨v, hv, hv'⟩ := value_sound hm he
          have heq : v = .scalar (st.vregs r) := by
            cases v
            all_goals simp_all [VarRep.Matches]
          simp [evalAtoms, hv, heq, ih ht, value, word]
        next =>
          cases a with
          | var x =>
            cases hl : m.lookup? x with
            | none => simp [hl] at h
            | some rep =>
              cases rep with
              | ctorTag t fs =>
                simp only [hl] at h
                cases hc : consumeRegs? (.ctorTag t fs) (r :: regs') with
                | none => simp [hc] at h
                | some rest =>
                  simp only [hc] at h
                  obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                  obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag t fs) (lookup_mem_pair hl)
                  have heq := consumeRegs_value st (.ctorTag t fs) (r :: regs') rest v hc hmv
                  simp [evalAtoms, evalAtom, hv, heq, ih ht]
              | _ => simp [hl] at h
          | _ => simp at h
      next =>
        cases a with
        | var x =>
          cases hl : m.lookup? x with
          | none => simp [hl] at h
          | some rep =>
            cases rep with
            | ctorTag t fs =>
              simp only [hl] at h
              cases hc : consumeRegs? (.ctorTag t fs) [] with
              | none => simp [hc] at h
              | some rest =>
                simp only [hc] at h
                obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag t fs) (lookup_mem_pair hl)
                have heq := consumeRegs_value st (.ctorTag t fs) [] rest v hc hmv
                simp [evalAtoms, evalAtom, hv, heq, ih ht]
            | _ => simp [hl] at h
        | _ => simp at h

theorem matches_mem (st : IRState) (m : UInt64 → UInt8) (rep : VarRep) :
    ∀ v, rep.Matches st v → rep.Matches (st.setMem m) v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList st rs vs →
      VarRep.MatchesList (st.setMem m) rs vs)
  case unitAny =>
    intro v h
    exact h
  case joinedStruct t okRep e ih =>
    intro v h
    simp only [VarRep.Matches, IRState.setMem] at h ⊢
    split at h
    · rename_i hz
      simp only [hz, ite_true]
      obtain ⟨payload, hv, hok⟩ := h
      exact ⟨payload, hv, ih payload hok⟩
    · rename_i hnz
      simp only [hnz, ite_false]
      exact h
  all_goals intros
  all_goals rename_i v h
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList, IRState.setMem]
  all_goals rfl

theorem jp_mem {ctx : LowerCtx} {roots} {jps} {st : IRState}
    (h : JpEnvRel ctx roots jps st) (m : UInt64 → UInt8) : JpEnvRel ctx roots jps (st.setMem m) := by
  induction h with
  | mk hv hj ih =>
    refine .mk ?_ ih
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hp he
    obtain ⟨v, hv, hr⟩ := hm p hp he
    exact ⟨v, hv, matches_mem _ m p.2 v hr⟩

end LeanSVM.Compiler.LowerHelpers.Support

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelpers.Support."
