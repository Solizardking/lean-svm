/-
  LeanSVM.Verify.LVarWorklist
  Flat `LVar` (`UInt16`), generation-stamped `O(1)`-clear table (`GenTable`),
  Compressed Sparse Row (`CsrGraph`) predecessor/successor CFG, and
  Briggs-Torczon deduplicated sparse `Worklist` with verified invariants.
-/
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.LVarDataflow

/-! ### 1. Flat `LVar` Index & Generation-Stamped `O(1)`-Clear Table -/

abbrev LVar := UInt16

structure GenTable where
  gen : UInt32
  marks : Array UInt32
  deriving Repr, BEq

def GenTable.empty (cap : Nat) : GenTable :=
  { gen := 1, marks := Array.replicate cap 0 }

def GenTable.clear (t : GenTable) : GenTable :=
  match t with
  | ⟨g, m⟩ =>
    if g.toNat + 1 < 4294967296 then { gen := g + 1, marks := m }
    else { gen := 1, marks := Array.replicate m.size 0 }

def GenTable.contains (t : GenTable) (idx : Nat) : Bool :=
  match t.marks[idx]? with
  | some v => t.gen != 0 && v == t.gen
  | none => false

def GenTable.setMark (t : GenTable) (idx : Nat) (v : UInt32) : GenTable :=
  match t with
  | ⟨g, m⟩ => if h : idx < m.size then { gen := g, marks := m.set idx v h } else { gen := g, marks := m }

def GenTable.insert (t : GenTable) (idx : Nat) : GenTable := t.setMark idx t.gen
def GenTable.erase (t : GenTable) (idx : Nat) : GenTable := t.setMark idx 0

def GenTable.FreshBelow (t : GenTable) : Prop :=
  t.gen ≠ 0 ∧ ∀ i (hi : i < t.marks.size), t.marks[i] ≤ t.gen

theorem GenTable.clear_contains_false (t : GenTable) (hFresh : t.FreshBelow) (idx : Nat) :
    t.clear.contains idx = false := by
  rcases hFresh with ⟨_, hLe⟩
  rcases t with ⟨g, m⟩
  dsimp only at hLe
  unfold GenTable.clear GenTable.contains
  dsimp only
  by_cases hLt : g.toNat + 1 < 4294967296
  · simp only [hLt, ↓reduceIte]
    cases hGet : m[idx]? with
    | none => rfl
    | some v =>
      rcases Array.getElem?_eq_some_iff.mp hGet with ⟨hIdx, hvEq⟩
      have hVm : v.toNat ≤ g.toNat := hvEq ▸ UInt32.le_iff_toNat_le.mp (hLe idx hIdx)
      have hGt : g.toNat < (g + 1).toNat := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      have hNe : (v == g + 1) = false := beq_false_of_ne (fun hEq => by
        subst hEq
        omega)
      simp [hNe]
  · simp only [hLt, ↓reduceIte]
    cases hGet : (Array.replicate m.size (0 : UInt32))[idx]? with
    | none => rfl
    | some v =>
      rcases Array.getElem?_eq_some_iff.mp hGet with ⟨_, hEq⟩
      rw [Array.getElem_replicate] at hEq
      subst hEq
      rfl

theorem GenTable.setMark_contains_ne (t : GenTable) {i j : Nat} (v : UInt32) (hNe : i ≠ j) :
    (t.setMark i v).contains j = t.contains j := by
  rcases t with ⟨g, m⟩
  unfold GenTable.setMark GenTable.contains
  dsimp only
  by_cases hLt : i < m.size
  · simp [hLt, hNe]
  · simp [hLt]

theorem GenTable.insert_contains_self (t : GenTable) (hNz : t.gen ≠ 0) {idx : Nat}
    (hLt : idx < t.marks.size) : (t.insert idx).contains idx = true := by
  rcases t with ⟨g, m⟩
  dsimp only at hNz hLt
  unfold GenTable.insert GenTable.setMark GenTable.contains
  simp only [hLt, ↓reduceDIte, Array.getElem?_set_self, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨hNz, trivial⟩

theorem GenTable.erase_contains_self (t : GenTable) {idx : Nat} (hLt : idx < t.marks.size) :
    (t.erase idx).contains idx = false := by
  rcases t with ⟨g, m⟩
  dsimp only at hLt
  unfold GenTable.erase GenTable.setMark GenTable.contains
  simp only [hLt, ↓reduceDIte, Array.getElem?_set_self, Bool.and_eq_false_iff, bne_eq_false_iff_eq]
  by_cases hg : g = 0
  · exact Or.inl hg
  · exact Or.inr (beq_false_of_ne (Ne.symm hg))

/-! ### 2. Compressed Sparse Row (CSR) Predecessor/Successor CFG -/

structure CsrGraph where
  numNodes : Nat
  (predOffsets preds succOffsets succs : Array Nat)
  deriving Repr, BEq

private def buildCsrSlices (n : Nat) (adj : Array (List Nat)) : Array Nat × Array Nat :=
  Id.run do
    let mut offsets := (Array.emptyWithCapacity (n + 1)).push 0
    let mut flat : Array Nat := #[]
    for u in List.range n do
      for v in adj[u]?.getD [] do
        flat := flat.push v
      offsets := offsets.push flat.size
    return (offsets, flat)

def CsrGraph.ofEdges (n : Nat) (edges : Array (Nat × Nat)) : CsrGraph :=
  Id.run do
    let mut predAdj : Array (List Nat) := Array.replicate n []
    let mut succAdj : Array (List Nat) := Array.replicate n []
    for (u, v) in edges do
      if u < n && v < n then
        succAdj := succAdj.modify u (fun xs => xs ++ [v])
        predAdj := predAdj.modify v (fun xs => xs ++ [u])
    let (po, ps) := buildCsrSlices n predAdj
    let (so, ss) := buildCsrSlices n succAdj
    return { numNodes := n, predOffsets := po, preds := ps, succOffsets := so, succs := ss }

def CsrGraph.sliceAt (offsets flat : Array Nat) (u : Nat) : List Nat :=
  let lo := offsets[u]?.getD 0
  let hi := offsets[u + 1]?.getD lo
  if lo ≤ hi then (List.range (hi - lo)).filterMap (fun k => flat[lo + k]?) else []

def CsrGraph.predsOf (g : CsrGraph) (u : Nat) : List Nat := CsrGraph.sliceAt g.predOffsets g.preds u
def CsrGraph.succsOf (g : CsrGraph) (u : Nat) : List Nat := CsrGraph.sliceAt g.succOffsets g.succs u

/-! ### 3. Briggs-Torczon Deduplicated Worklist -/

structure Worklist where
  queue : Array Nat
  inWork : GenTable
  deriving Repr, BEq

def Worklist.empty (cap : Nat) : Worklist := { queue := #[], inWork := GenTable.empty cap }
def Worklist.isEmpty (wl : Worklist) : Bool := wl.queue.isEmpty

def Worklist.push (wl : Worklist) (cap u : Nat) : Worklist :=
  if u < cap && !wl.inWork.contains u then
    match wl with
    | ⟨q, iw⟩ => { queue := q.push u, inWork := iw.insert u }
  else wl

def Worklist.pushList (wl : Worklist) (cap : Nat) (us : List Nat) : Worklist :=
  us.foldl (fun w u => w.push cap u) wl

def Worklist.pop? (wl : Worklist) : Option (Nat × Worklist) :=
  match wl with
  | ⟨q, iw⟩ =>
    if h : 0 < q.size then
      let u := q[q.size - 1]
      some (u, { queue := q.pop, inWork := iw.erase u })
    else none

def Worklist.WellFormed (cap : Nat) (wl : Worklist) : Prop :=
  wl.inWork.gen ≠ 0 ∧ wl.inWork.marks.size = cap ∧ wl.queue.toList.Nodup ∧
  ∀ x, x ∈ wl.queue.toList ↔ (x < cap ∧ wl.inWork.contains x = true)

theorem Worklist.wellFormed_empty (cap : Nat) : Worklist.WellFormed cap (Worklist.empty cap) := by
  refine ⟨by simp [Worklist.empty, GenTable.empty], by simp [Worklist.empty, GenTable.empty],
    by simp [Worklist.empty], fun x => ?_⟩
  simp only [Worklist.empty, Array.toList_empty, List.not_mem_nil, false_iff, not_and]
  intro _
  unfold GenTable.contains GenTable.empty
  dsimp only
  cases hGet : (Array.replicate cap (0 : UInt32))[x]? with
  | none => decide
  | some v =>
    rcases Array.getElem?_eq_some_iff.mp hGet with ⟨_, he⟩
    rw [Array.getElem_replicate] at he
    subst he
    decide

theorem Worklist.push_wellFormed {cap u : Nat} {wl : Worklist} (hWf : Worklist.WellFormed cap wl) :
    Worklist.WellFormed cap (wl.push cap u) := by
  rcases hWf with ⟨hNz, hSz, hNodup, hIff⟩
  rcases wl with ⟨q, ⟨g, m⟩⟩
  dsimp only at hNz hSz hNodup hIff
  unfold Worklist.push
  by_cases hCond : (u < cap && !GenTable.contains ⟨g, m⟩ u) = true
  · simp only [hCond, ↓reduceIte]
    have hULt : u < cap := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hCond).1
    have hNotIn : GenTable.contains ⟨g, m⟩ u = false := by
      simpa [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hCond).2
    have hNotMem : u ∉ q.toList := fun hm => by
      have hr := (hIff u).mp hm
      rw [hNotIn] at hr
      cases hr.2
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · simp [GenTable.insert, GenTable.setMark, hULt, hSz, hNz]
    · simp [GenTable.insert, GenTable.setMark, hULt, hSz]
    · rw [Array.toList_push, List.nodup_append]
      exact ⟨hNodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun x hx y hy hEq => by
          subst hEq
          rw [List.mem_singleton.mp hy] at hx
          exact hNotMem hx⟩
    · rw [Array.toList_push, List.mem_append, List.mem_singleton]
      by_cases hEq : x = u
      · subst hEq
        simp [GenTable.insert_contains_self ⟨g, m⟩ hNz (hSz ▸ hULt), hULt]
      · simp only [hEq, or_false]
        rw [GenTable.insert, GenTable.setMark_contains_ne ⟨g, m⟩ _ (Ne.symm hEq)]
        exact hIff x
  · simp only [hCond]
    exact ⟨hNz, hSz, hNodup, hIff⟩

theorem Worklist.push_mem {cap u : Nat} {wl : Worklist} (hWf : Worklist.WellFormed cap wl) (hLt : u < cap) :
    u ∈ (wl.push cap u).queue.toList := by
  rcases hWf with ⟨_, _, _, hIff⟩
  unfold Worklist.push
  by_cases hIn : wl.inWork.contains u = true
  · have hCondF : (u < cap && !wl.inWork.contains u) = false := by simp [hIn]
    simp only [hCondF]
    exact (hIff u).mpr ⟨hLt, hIn⟩
  · have hInF : wl.inWork.contains u = false := Bool.eq_false_iff.mpr hIn
    have hCondT : (u < cap && !wl.inWork.contains u) = true := by simp [hLt, hInF]
    simp only [hCondT, ↓reduceIte]
    rcases wl with ⟨q, iw⟩
    rw [Array.toList_push, List.mem_append, List.mem_singleton]
    exact Or.inr rfl

theorem Worklist.push_preserves_mem {cap u x : Nat} {wl : Worklist} (hMem : x ∈ wl.queue.toList) :
    x ∈ (wl.push cap u).queue.toList := by
  unfold Worklist.push
  split
  · rcases wl with ⟨q, iw⟩
    rw [Array.toList_push, List.mem_append]
    exact Or.inl hMem
  · exact hMem

theorem Worklist.pushList_spec {cap : Nat} (us : List Nat) {wl : Worklist} (hWf : Worklist.WellFormed cap wl) :
    Worklist.WellFormed cap (wl.pushList cap us) ∧
    (∀ x, x ∈ wl.queue.toList → x ∈ (wl.pushList cap us).queue.toList) ∧
    (∀ x, x ∈ us → x < cap → x ∈ (wl.pushList cap us).queue.toList) := by
  induction us generalizing wl with
  | nil => exact ⟨hWf, fun _ hx => hx, fun _ hx => False.elim (List.not_mem_nil hx)⟩
  | cons u us ih =>
    have h1 := ih (Worklist.push_wellFormed (u := u) hWf)
    refine ⟨h1.1, fun x hx => h1.2.1 x (Worklist.push_preserves_mem hx), fun x hx hLt => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hRest
    · exact h1.2.1 x (Worklist.push_mem hWf hLt)
    · exact h1.2.2 x hRest hLt

private theorem list_dropLast_last (a : Nat) (l : List Nat) :
    (a :: l).dropLast ++ [(a :: l)[l.length]] = a :: l := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (a :: ·) (ih b)

theorem Worklist.pop_spec {cap u : Nat} {wl wl' : Worklist}
    (hWf : Worklist.WellFormed cap wl) (hPop : wl.pop? = some (u, wl')) :
    Worklist.WellFormed cap wl' ∧ (u ∈ wl.queue.toList) ∧
      (∀ x, x ∈ wl.queue.toList → x = u ∨ x ∈ wl'.queue.toList) := by
  rcases hWf with ⟨hNz, hSz, hNodup, hIff⟩
  rcases wl with ⟨q, ⟨g, m⟩⟩
  dsimp only at hNz hSz hNodup hIff
  unfold Worklist.pop? at hPop
  dsimp only at hPop
  by_cases hPos : 0 < q.size
  · simp only [hPos, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hPop
    rcases hPop with ⟨rfl, rfl⟩
    have hSplit : q.toList = q.pop.toList ++ [q[q.size - 1]] := by
      rcases q with ⟨l⟩
      cases l with
      | nil => cases hPos
      | cons a tl => exact (list_dropLast_last a tl).symm
    have hUMem : q[q.size - 1] ∈ q.toList := by
      rw [hSplit, List.mem_append, List.mem_singleton]
      exact Or.inr rfl
    have hULt : q[q.size - 1] < cap := ((hIff _).mp hUMem).1
    rcases List.nodup_append.mp (hSplit ▸ hNodup) with ⟨hPopNodup, _, hDisj⟩
    have hUNotInPop : q[q.size - 1] ∉ q.pop.toList := fun hm =>
      hDisj _ hm _ (List.mem_singleton.mpr rfl) rfl
    refine ⟨⟨?_, ?_, hPopNodup, fun x => ?_⟩, hUMem, fun x hx => ?_⟩
    · simp [GenTable.erase, GenTable.setMark, hULt, hSz, hNz]
    · simp [GenTable.erase, GenTable.setMark, hULt, hSz]
    · by_cases hEq : x = q[q.size - 1]
      · subst hEq
        simp [Array.toList_pop] at hUNotInPop ⊢
        simp [hUNotInPop, GenTable.erase_contains_self ⟨g, m⟩ (hSz ▸ hULt)]
      · have hMemIff : x ∈ q.pop.toList ↔ x ∈ q.toList := by
          rw [hSplit, List.mem_append, List.mem_singleton]
          exact ⟨Or.inl, fun ho => ho.resolve_right hEq⟩
        rw [hMemIff, GenTable.erase, GenTable.setMark_contains_ne ⟨g, m⟩ _ (Ne.symm hEq)]
        exact hIff x
    · rw [hSplit, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxPop | rfl
      · exact Or.inr hxPop
      · exact Or.inl rfl
  · simp only [hPos, ↓reduceDIte] at hPop
    cases hPop

end LeanSVM.Verify.LVarDataflow

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LVarDataflow.")
