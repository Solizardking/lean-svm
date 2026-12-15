/-
  LeanSVM.Verify.LVarDataflow
  Monotone lattice dataflow solver over `LVarWorklist` (`UInt16` LVar + CSR predecessors +
  generation-stamped `O(1)`-clear Briggs-Torczon worklist) with antisymmetry least-fixpoint
  soundness proofs (`lvar_fixpoint_least`, `lvar_worklist_sound`, `lvar_fixpoint_unique`)
  and a `decide +kernel` concrete sBPF/IR liveness witness.
-/
import LeanSVM.Verify.LVarWorklist

set_option autoImplicit false

namespace LeanSVM.Verify.LVarDataflow

/-! ### 1. Monotone Lattice Dataflow Solver & Least-Fixpoint Soundness -/

structure DataflowLattice (α : Type) where
  bot : α
  le : α → α → Bool
  join : α → α → α
  bot_le : ∀ x, le bot x = true
  le_refl : ∀ x, le x x = true
  le_trans : ∀ x y z, le x y = true → le y z = true → le x z = true
  le_antisym : ∀ x y, le x y = true → le y x = true → x = y
  le_join_left : ∀ x y, le x (join x y) = true
  le_join_right : ∀ x y, le y (join x y) = true
  join_least : ∀ x y z, le x z = true → le y z = true → le (join x y) z = true

structure DataflowProblem (α : Type) where
  lat : DataflowLattice α
  graph : CsrGraph
  seed : Array α
  transfer : Nat → Array α → α
  deps : Nat → List Nat
  seed_size : seed.size = graph.numNodes
  transfer_mono : ∀ u (a b : Array α) (hA : a.size = graph.numNodes) (hB : b.size = graph.numNodes),
    (∀ i (hi : i < graph.numNodes), lat.le (a[i]'(hA ▸ hi)) (b[i]'(hB ▸ hi)) = true) →
    lat.le (transfer u a) (transfer u b) = true
  deps_sound : ∀ u v (a : Array α) (nv : α)
    (hu : u < graph.numNodes) (_hv : v < graph.numNodes) (hA : a.size = graph.numNodes),
    v ∉ deps u →
    lat.le (a[u]'(hA ▸ hu)) nv = true →
    lat.le (transfer v (a.set u nv (hA ▸ hu))) (transfer v a) = true

structure SolverState (α : Type) where
  facts : Array α
  worklist : Worklist

def SolverState.init {α : Type} (P : DataflowProblem α) : SolverState α :=
  { facts := P.seed
    worklist := (Worklist.empty P.graph.numNodes).pushList P.graph.numNodes (List.range P.graph.numNodes) }

def worklistStep {α : Type} (P : DataflowProblem α) [DecidableEq α] (st : SolverState α) : SolverState α :=
  match st.worklist.pop? with
  | none => st
  | some (u, wl1) =>
    if hU : u < st.facts.size then
      let oldV := st.facts[u]
      let nextV := P.lat.join oldV (P.transfer u st.facts)
      if nextV == oldV then { facts := st.facts, worklist := wl1 }
      else { facts := st.facts.set u nextV hU, worklist := wl1.pushList P.graph.numNodes (P.deps u) }
    else { facts := st.facts, worklist := wl1 }

def solveLVarWorklist {α : Type} (P : DataflowProblem α) [DecidableEq α] :
    Nat → SolverState α → SolverState α
  | 0, st => st
  | fuel + 1, st => if st.worklist.isEmpty then st else solveLVarWorklist P fuel (worklistStep P st)

def IsPostFixpoint {α : Type} (P : DataflowProblem α) (G : Array α) : Prop :=
  ∃ hG : G.size = P.graph.numNodes,
    (∀ i (hi : i < P.graph.numNodes), P.lat.le (P.seed[i]'(P.seed_size ▸ hi)) (G[i]'(hG ▸ hi)) = true) ∧
    (∀ i (hi : i < P.graph.numNodes), P.lat.le (P.transfer i G) (G[i]'(hG ▸ hi)) = true)

def IsLeastFixpoint {α : Type} (P : DataflowProblem α) (F : Array α) : Prop :=
  IsPostFixpoint P F ∧ ∀ G, IsPostFixpoint P G →
    ∀ i (hi : i < P.graph.numNodes) (hF : F.size = P.graph.numNodes) (hG : G.size = P.graph.numNodes),
      P.lat.le (F[i]'(hF ▸ hi)) (G[i]'(hG ▸ hi)) = true

def SolverInv {α : Type} (P : DataflowProblem α) (st : SolverState α) : Prop :=
  ∃ hSz : st.facts.size = P.graph.numNodes,
    Worklist.WellFormed P.graph.numNodes st.worklist ∧
    (∀ i (hi : i < P.graph.numNodes), P.lat.le (P.seed[i]'(P.seed_size ▸ hi)) (st.facts[i]'(hSz ▸ hi)) = true) ∧
    (∀ i (hi : i < P.graph.numNodes),
      P.lat.le (P.transfer i st.facts) (st.facts[i]'(hSz ▸ hi)) = false → i ∈ st.worklist.queue.toList)

theorem SolverInv_init {α : Type} (P : DataflowProblem α) : SolverInv P (SolverState.init P) := by
  have hPush := Worklist.pushList_spec (List.range P.graph.numNodes) (Worklist.wellFormed_empty P.graph.numNodes)
  exact ⟨P.seed_size, hPush.1, fun _ _ => P.lat.le_refl _, fun i hi _ => hPush.2.2 i (List.mem_range.mpr hi) hi⟩

theorem worklistStep_inv {α : Type} (P : DataflowProblem α) [DecidableEq α] {st : SolverState α}
    (hInv : SolverInv P st) : SolverInv P (worklistStep P st) := by
  rcases hInv with ⟨hSz, hWf, hSeed, hCov⟩
  unfold worklistStep
  cases hPop : st.worklist.pop? with
  | none => exact ⟨hSz, hWf, hSeed, hCov⟩
  | some uw =>
    rcases uw with ⟨u, wl1⟩
    dsimp only
    rcases Worklist.pop_spec hWf hPop with ⟨hWf1, _, hSplit⟩
    by_cases hU : u < st.facts.size
    · simp only [hU, ↓reduceDIte]
      have hUG : u < P.graph.numNodes := hSz ▸ hU
      let oldV := st.facts[u]
      let cand := P.transfer u st.facts
      let nextV := P.lat.join oldV cand
      split
      · next hEq =>
        refine ⟨hSz, hWf1, hSeed, fun i hi hNotLe => ?_⟩
        rcases hSplit i (hCov i hi hNotLe) with rfl | hIn1
        · have hJ := P.lat.le_join_right oldV cand
          rw [beq_iff_eq.mp hEq] at hJ
          rw [hJ] at hNotLe
          cases hNotLe
        · exact hIn1
      · next _ =>
        have hSz' : (st.facts.set u nextV hU).size = P.graph.numNodes := by simp [hSz]
        have hGrow : P.lat.le oldV nextV = true := P.lat.le_join_left oldV cand
        have hPush := Worklist.pushList_spec (P.deps u) hWf1
        refine ⟨hSz', hPush.1, ?_, ?_⟩
        · intro i hi
          by_cases hIU : i = u
          · subst hIU
            simp only [Array.getElem_set_self]
            exact P.lat.le_trans _ _ _ (hSeed i hi) hGrow
          · rw [Array.getElem_set_ne _ _ (Ne.symm hIU)]
            exact hSeed i hi
        · intro i hi hNotLe
          by_cases hMemDep : i ∈ P.deps u
          · exact hPush.2.2 i hMemDep hi
          · have hStable := P.deps_sound u i st.facts nextV hUG hi hSz hMemDep hGrow
            by_cases hIU : i = u
            · subst hIU
              simp only [Array.getElem_set_self] at hNotLe
              rw [P.lat.le_trans _ _ _ hStable (P.lat.le_join_right oldV cand)] at hNotLe
              cases hNotLe
            · rw [Array.getElem_set_ne _ (hSz ▸ hi) (Ne.symm hIU)] at hNotLe
              have hOldFalse : P.lat.le (P.transfer i st.facts) (st.facts[i]'(hSz ▸ hi)) = false := by
                cases hT : P.lat.le (P.transfer i st.facts) (st.facts[i]'(hSz ▸ hi)) with
                | false => rfl
                | true =>
                  rw [P.lat.le_trans _ _ _ hStable hT] at hNotLe
                  cases hNotLe
              rcases hSplit i (hCov i hi hOldFalse) with rfl | hIn1
              · exact absurd rfl hIU
              · exact hPush.2.1 i hIn1
    · simp only [hU, ↓reduceDIte]
      refine ⟨hSz, hWf1, hSeed, fun i hi hNotLe => ?_⟩
      rcases hSplit i (hCov i hi hNotLe) with rfl | hIn1
      · exact absurd (hSz ▸ hi) hU
      · exact hIn1

private theorem worklistStep_size {α : Type} (P : DataflowProblem α) [DecidableEq α] {st : SolverState α}
    (hSz : st.facts.size = P.graph.numNodes) : (worklistStep P st).facts.size = P.graph.numNodes := by
  unfold worklistStep
  cases st.worklist.pop? with
  | none => exact hSz
  | some _ =>
    dsimp only
    split
    · split
      · exact hSz
      · simp [hSz]
    · exact hSz

theorem worklistStep_below_post {α : Type} (P : DataflowProblem α) [DecidableEq α] {G : Array α}
    (hG : IsPostFixpoint P G) {st : SolverState α} (hSz : st.facts.size = P.graph.numNodes)
    (hBelow : ∀ i (hi : i < P.graph.numNodes), P.lat.le (st.facts[i]'(hSz ▸ hi)) (G[i]'(hG.1 ▸ hi)) = true) :
    ∀ i (hi : i < P.graph.numNodes),
      P.lat.le ((worklistStep P st).facts[i]'((worklistStep_size P hSz) ▸ hi)) (G[i]'(hG.1 ▸ hi)) = true := by
  intro i hi
  suffices ∀ (out : SolverState α) (hOut : out = worklistStep P st) (hSz' : out.facts.size = P.graph.numNodes),
      P.lat.le (out.facts[i]'(hSz' ▸ hi)) (G[i]'(hG.1 ▸ hi)) = true from
    this (worklistStep P st) rfl (worklistStep_size P hSz)
  intro out hOut hSz'
  unfold worklistStep at hOut
  cases hPop : st.worklist.pop? with
  | none =>
    simp only [hPop] at hOut
    subst hOut
    exact hBelow i hi
  | some uw =>
    rcases uw with ⟨u, wl1⟩
    simp only [hPop] at hOut
    by_cases hU : u < st.facts.size
    · simp only [hU, ↓reduceDIte] at hOut
      split at hOut
      · subst hOut
        exact hBelow i hi
      · subst hOut
        by_cases hIU : i = u
        · subst hIU
          simp only [Array.getElem_set_self]
          exact P.lat.join_least _ _ _ (hBelow i hi)
            (P.lat.le_trans _ _ _ (P.transfer_mono i st.facts G hSz hG.1 hBelow) (hG.2.2 i hi))
        · rw [Array.getElem_set_ne _ _ (Ne.symm hIU)]
          exact hBelow i hi
    · simp only [hU, ↓reduceDIte] at hOut
      subst hOut
      exact hBelow i hi

theorem solveLVarWorklist_inv {α : Type} (P : DataflowProblem α) [DecidableEq α] (k : Nat)
    {st : SolverState α} (hInv : SolverInv P st) : SolverInv P (solveLVarWorklist P k st) := by
  induction k generalizing st with
  | zero => exact hInv
  | succ _ ih =>
    unfold solveLVarWorklist
    by_cases hEmp : st.worklist.isEmpty = true
    · simp only [hEmp]
      exact hInv
    · simp only [hEmp]
      exact ih (worklistStep_inv P hInv)

theorem lvar_fixpoint_least {α : Type} (P : DataflowProblem α) [DecidableEq α] {fuel : Nat}
    {st : SolverState α} (hInv : SolverInv P st) {G : Array α} (hG : IsPostFixpoint P G)
    (hBelow : ∀ i (hi : i < P.graph.numNodes), P.lat.le (st.facts[i]'(hInv.1 ▸ hi)) (G[i]'(hG.1 ▸ hi)) = true) :
    ∀ i (hi : i < P.graph.numNodes),
      P.lat.le ((solveLVarWorklist P fuel st).facts[i]'((solveLVarWorklist_inv P fuel hInv).1 ▸ hi))
        (G[i]'(hG.1 ▸ hi)) = true := by
  induction fuel generalizing st with
  | zero => exact hBelow
  | succ _ ih =>
    unfold solveLVarWorklist
    by_cases hEmp : st.worklist.isEmpty = true
    · simp only [hEmp]
      exact hBelow
    · simp only [hEmp]
      exact ih (worklistStep_inv P hInv) (worklistStep_below_post P hG hInv.1 hBelow)

theorem lvar_worklist_sound {α : Type} (P : DataflowProblem α) [DecidableEq α] (fuel : Nat)
    (hEmpty : (solveLVarWorklist P fuel (SolverState.init P)).worklist.isEmpty = true) :
    IsLeastFixpoint P (solveLVarWorklist P fuel (SolverState.init P)).facts := by
  let out := solveLVarWorklist P fuel (SolverState.init P)
  have hInv : SolverInv P out := solveLVarWorklist_inv P fuel (SolverInv_init P)
  refine ⟨⟨hInv.1, hInv.2.2.1, fun i hi => ?_⟩, fun G hG i hi _ _ => ?_⟩
  · cases hLe : P.lat.le (P.transfer i out.facts) (out.facts[i]'(hInv.1 ▸ hi)) with
    | true => rfl
    | false =>
      have hIn := hInv.2.2.2 i hi hLe
      have hNil : out.worklist.queue.toList = [] := by simpa [Worklist.isEmpty, Array.isEmpty_iff] using hEmpty
      rw [hNil] at hIn
      cases hIn
  · exact lvar_fixpoint_least P (SolverInv_init P) hG (fun j hj => hG.2.1 j hj) i hi

theorem lvar_fixpoint_unique {α : Type} (P : DataflowProblem α) [DecidableEq α] {F G : Array α}
    (hF : IsLeastFixpoint P F) (hG : IsLeastFixpoint P G) :
    ∀ i (hi : i < P.graph.numNodes), F[i]'(hF.1.1 ▸ hi) = G[i]'(hG.1.1 ▸ hi) := fun i hi =>
  P.lat.le_antisym _ _ (hF.2 G hG.1 i hi hF.1.1 hG.1.1) (hG.2 F hF.1 i hi hG.1.1 hF.1.1)

/-! ### 2. Concrete `LVar : UInt16` Liveness Witness (`decide +kernel`) -/

private theorem u64_le_iff (a b : UInt64) :
    ((a &&& b) == a) = true ↔ ∀ i : Nat, (hi : i < 64) → a.toBitVec[i] = true → b.toBitVec[i] = true := by
  rw [beq_iff_eq]
  constructor
  · intro h i hi ha
    have hv := congrArg (fun bv : BitVec 64 => bv[i]) (UInt64.toBitVec_inj.mpr h)
    simp only [UInt64.toBitVec_and, BitVec.getElem_and, ha] at hv
    simpa using hv
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    ext i hi
    simp only [UInt64.toBitVec_and, BitVec.getElem_and]
    cases ha : a.toBitVec[i]
    · simp
    · simp [h i hi ha]

def maskLattice : DataflowLattice UInt64 where
  bot := 0
  le a b := (a &&& b) == a
  join a b := a ||| b
  bot_le x := (u64_le_iff 0 x).mpr (fun _ _ h0 => by simp at h0)
  le_refl _ := (u64_le_iff _ _).mpr (fun _ _ h => h)
  le_trans _ _ _ hxy hyz :=
    (u64_le_iff _ _).mpr (fun i hi hx => (u64_le_iff _ _).mp hyz i hi ((u64_le_iff _ _).mp hxy i hi hx))
  le_antisym x y hxy hyx := UInt64.eq_of_toBitVec_eq (by
    ext i hi
    cases hx : x.toBitVec[i]
    · cases hy : y.toBitVec[i]
      · rfl
      · rw [(u64_le_iff y x).mp hyx i hi hy] at hx
        cases hx
    · exact ((u64_le_iff x y).mp hxy i hi hx).symm)
  le_join_left _ _ := (u64_le_iff _ _).mpr (fun _ _ hx => by simp [hx])
  le_join_right _ _ := (u64_le_iff _ _).mpr (fun _ _ hy => by simp [hy])
  join_least _ _ _ hxz hyz := (u64_le_iff _ _).mpr (fun i hi hxy => by
    simp only [UInt64.toBitVec_or, BitVec.getElem_or, Bool.or_eq_true] at hxy
    rcases hxy with hx | hy
    · exact (u64_le_iff _ _).mp hxz i hi hx
    · exact (u64_le_iff _ _).mp hyz i hi hy)

def livenessCfg4 : CsrGraph := CsrGraph.ofEdges 4 #[(0, 1), (0, 2), (1, 3), (2, 3), (3, 1)]
def lvarBit (v : LVar) : UInt64 := (1 : UInt64) <<< UInt64.ofNat v.toNat
def witnessUse4 : Array UInt64 := #[lvarBit 0, lvarBit 1, lvarBit 2, lvarBit 0 ||| lvarBit 3]
def witnessDef4 : Array UInt64 := #[lvarBit 1 ||| lvarBit 2, lvarBit 3, lvarBit 3, lvarBit 2]

def liveTransfer4 (u : Nat) (facts : Array UInt64) : UInt64 :=
  let outU := (livenessCfg4.succsOf u).foldl (fun acc s => acc ||| facts[s]?.getD 0) 0
  (witnessUse4[u]?.getD 0) ||| (outU &&& ~~~(witnessDef4[u]?.getD 0))

private theorem cfg4_deps_ok :
    ∀ u < 4, ∀ s ∈ livenessCfg4.succsOf u, u ∈ livenessCfg4.predsOf s := by
  decide +kernel

private theorem foldl_or_mono (ns : List Nat) (a b : Array UInt64) (hA : a.size = 4) (hB : b.size = 4)
    (hLe : ∀ i (hi : i < 4), maskLattice.le (a[i]'(hA ▸ hi)) (b[i]'(hB ▸ hi)) = true)
    (ia ib : UInt64) (hI : maskLattice.le ia ib = true) :
    maskLattice.le (ns.foldl (fun acc s => acc ||| a[s]?.getD 0) ia)
      (ns.foldl (fun acc s => acc ||| b[s]?.getD 0) ib) = true := by
  induction ns generalizing ia ib with
  | nil => exact hI
  | cons s _ ih =>
    apply ih
    have hs : maskLattice.le (a[s]?.getD 0) (b[s]?.getD 0) = true := by
      by_cases hLt : s < 4
      · simp [hA ▸ hLt, hB ▸ hLt, hLe s hLt]
      · simp [Array.getElem?_eq_none (by omega : s ≥ a.size),
              Array.getElem?_eq_none (by omega : s ≥ b.size), maskLattice.le_refl]
    exact maskLattice.join_least _ _ _ (maskLattice.le_trans _ _ _ hI (maskLattice.le_join_left _ _))
      (maskLattice.le_trans _ _ _ hs (maskLattice.le_join_right _ _))

private theorem foldl_or_set_ne (ns : List Nat) (a : Array UInt64) (u : Nat) (nv : UInt64) (hU : u < a.size)
    (hNotIn : u ∉ ns) (init : UInt64) :
    ns.foldl (fun acc s => acc ||| (a.set u nv hU)[s]?.getD 0) init =
      ns.foldl (fun acc s => acc ||| a[s]?.getD 0) init := by
  induction ns generalizing init with
  | nil => rfl
  | cons s _ ih =>
    have hNe : u ≠ s := fun h => hNotIn (h ▸ List.mem_cons_self)
    have hEl : (a.set u nv hU)[s]? = a[s]? := by simp [hNe]
    dsimp only [List.foldl]
    rw [hEl]
    exact ih (fun hm => hNotIn (List.mem_cons_of_mem s hm)) _

private theorem liveTransfer4_mono (u : Nat) (a b : Array UInt64) (hA : a.size = 4) (hB : b.size = 4)
    (hLe : ∀ i (hi : i < 4), maskLattice.le (a[i]'(hA ▸ hi)) (b[i]'(hB ▸ hi)) = true) :
    maskLattice.le (liveTransfer4 u a) (liveTransfer4 u b) = true := by
  unfold liveTransfer4
  have hOut := foldl_or_mono (livenessCfg4.succsOf u) a b hA hB hLe 0 0 (maskLattice.bot_le 0)
  have hAnd : maskLattice.le
      ((livenessCfg4.succsOf u).foldl (fun acc s => acc ||| a[s]?.getD 0) 0 &&& ~~~(witnessDef4[u]?.getD 0))
      ((livenessCfg4.succsOf u).foldl (fun acc s => acc ||| b[s]?.getD 0) 0 &&& ~~~(witnessDef4[u]?.getD 0)) =
      true := (u64_le_iff _ _).mpr (fun i hi hx => by
    simp only [UInt64.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at hx ⊢
    exact ⟨(u64_le_iff _ _).mp hOut i hi hx.1, hx.2⟩)
  exact maskLattice.join_least _ _ _ (maskLattice.le_join_left _ _)
    (maskLattice.le_trans _ _ _ hAnd (maskLattice.le_join_right _ _))

def liveProb4 : DataflowProblem UInt64 where
  lat := maskLattice
  graph := livenessCfg4
  seed := witnessUse4
  transfer := liveTransfer4
  deps := livenessCfg4.predsOf
  seed_size := rfl
  transfer_mono := liveTransfer4_mono
  deps_sound := fun u v a nv hu hv hSz hNotMem _ => by
    have hNotSucc : u ∉ livenessCfg4.succsOf v := fun hs => hNotMem (cfg4_deps_ok v hv u hs)
    unfold liveTransfer4
    rw [foldl_or_set_ne (livenessCfg4.succsOf v) a u nv (hSz ▸ hu) hNotSucc 0]
    exact maskLattice.le_refl _

theorem witness_csr4_preds_and_gentable :
    livenessCfg4.predsOf 1 = [0, 3] ∧ livenessCfg4.predsOf 3 = [1, 2] ∧
    let t := (GenTable.empty 4).insert 2
    t.contains 2 = true ∧ t.clear.contains 2 = false ∧ t.clear.gen = 2 := by
  decide +kernel

theorem witness_liveness4_decide :
    let out := solveLVarWorklist liveProb4 16 (SolverState.init liveProb4)
    out.worklist.isEmpty = true ∧ out.facts = #[1, 3, 7, 11] := by
  decide +kernel

theorem witness_liveness4_least_fixpoint :
    IsLeastFixpoint liveProb4 (solveLVarWorklist liveProb4 16 (SolverState.init liveProb4)).facts :=
  lvar_worklist_sound liveProb4 16 (by decide +kernel)

end LeanSVM.Verify.LVarDataflow

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LVarDataflow.")
