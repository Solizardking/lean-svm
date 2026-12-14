/-
  LeanSVM.Verify.LinkedCpiAuto
  Reusable linked-CPI swap combinators (`SwapCpiFree`) and serialized-input skeleton
  preservation helpers (`WallFrame`) for `lean-svm` Solana programs:
    1. `serializeTxWithLinkedCpi` and `swapCpi` transport lemmas connecting `serializeTx`,
       `serializeTxWithCpi`, and `serializeTxWithLinkedCpi`.
    2. `SwapCpiFree`: generic combinators proving CPI-free `SolanaM` computations produce
       identical `.ok`/`.err` results when swapping `(cpiHandler, linkedCalleeProgs)`,
       automatically preserving both fields and implying `CpiHandlerFree`.
    3. `WallFrame`: generic serialized-input header, `nextCursor`, `numAccs`, `ixLen`, and
       `progId` preservation helpers (`spec_stride_ge_data`, `data_slot_disjoint_hdr`,
       `data_slot_outside_pt`, `nextCursor_of_hdr_agree`, `inFieldSpans_bounds`,
       `readU64_numAccs_of_outside_slots`, `readPubkey_progId_of_outside_slots`, and the
       one-call bundle `wallFrame_preserves_serialized_skeleton`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.HandlerFootprint
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.LinkedCpiAuto

open LeanSVM LeanSVM.Verify

/-! ### 1. Linked-CPI Transaction Serialization & `swapCpi` -/

/-- Replace `(cpiHandler, linkedCalleeProgs)` on an `SvmState` while leaving every other field intact. -/
def swapCpi (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) : SvmState :=
  { s with cpiHandler := hCpi, linkedCalleeProgs := linked }

/-- Serialize transaction `(c, metas, signers, ix)` with an explicit CPI handler `hCpi`
    and linked-callee program list `linked`. -/
def serializeTxWithLinkedCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (linked : List (List UInt8)) : SvmState :=
  { serializeTxWithCpi c metas signers ix progId hCpi with linkedCalleeProgs := linked }

theorem swapCpi_self (s : SvmState) :
    swapCpi s.cpiHandler s.linkedCalleeProgs s = s := by
  cases s
  rfl

theorem swapCpi_swapCpi (h1 h2 : VerifyCpiHandler) (l1 l2 : List (List UInt8)) (s : SvmState) :
    swapCpi h2 l2 (swapCpi h1 l1 s) = swapCpi h2 l2 s := rfl

theorem swapCpi_mem (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) :
    (swapCpi hCpi linked s).mem = s.mem := rfl

theorem swapCpi_readU8 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) (p : Ptr) :
    (swapCpi hCpi linked s).readU8 p = s.readU8 p := rfl

theorem swapCpi_readU16 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) (p : Ptr) :
    (swapCpi hCpi linked s).readU16 p = s.readU16 p := rfl

theorem swapCpi_readU32 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) (p : Ptr) :
    (swapCpi hCpi linked s).readU32 p = s.readU32 p := rfl

theorem swapCpi_readU64 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState) (p : Ptr) :
    (swapCpi hCpi linked s).readU64 p = s.readU64 p := rfl

theorem swapCpi_writeU8 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState)
    (p : Ptr) (v : UInt8) :
    (swapCpi hCpi linked s).writeU8 p v = swapCpi hCpi linked (s.writeU8 p v) := rfl

theorem swapCpi_writeU16 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState)
    (p : Ptr) (v : UInt16) :
    (swapCpi hCpi linked s).writeU16 p v = swapCpi hCpi linked (s.writeU16 p v) := rfl

theorem swapCpi_writeU32 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState)
    (p : Ptr) (v : UInt32) :
    (swapCpi hCpi linked s).writeU32 p v = swapCpi hCpi linked (s.writeU32 p v) := rfl

theorem swapCpi_writeU64 (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState)
    (p : Ptr) (v : UInt64) :
    (swapCpi hCpi linked s).writeU64 p v = swapCpi hCpi linked (s.writeU64 p v) := rfl

theorem swapCpi_serializeTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    swapCpi hCpi linked (serializeTx c metas signers ix progId) =
      serializeTxWithLinkedCpi c metas signers ix progId hCpi linked := rfl

theorem swapCpi_serializeTxWithCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (h1 h2 : VerifyCpiHandler) (linked : List (List UInt8)) :
    swapCpi h2 linked (serializeTxWithCpi c metas signers ix progId h1) =
      serializeTxWithLinkedCpi c metas signers ix progId h2 linked := rfl

theorem swapCpi_serializeTxWithLinkedCpi (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (h1 h2 : VerifyCpiHandler) (l1 l2 : List (List UInt8)) :
    swapCpi h2 l2 (serializeTxWithLinkedCpi c metas signers ix progId h1 l1) =
      serializeTxWithLinkedCpi c metas signers ix progId h2 l2 := rfl

theorem serializeTxWithLinkedCpi_nil (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    serializeTxWithLinkedCpi c metas signers ix progId hCpi [] =
      serializeTxWithCpi c metas signers ix progId hCpi := rfl

theorem serializeTxWithLinkedCpi_default (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) :
    serializeTxWithLinkedCpi c metas signers ix progId defaultCpiHandler [] =
      serializeTx c metas signers ix progId :=
  serializeTxWithCpi_default c metas signers ix progId

theorem serializeTxWithLinkedCpi_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked).mem =
      (serializeTx c metas signers ix progId).mem := rfl

/-- Transport `ValidSerializedInput` across any two states with identical `mem`. -/
theorem validSerializedInput_of_mem_eq {s0 s1 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s1.mem = s0.mem) (hv : ValidSerializedInput s0 input accs ixLen) :
    ValidSerializedInput s1 input accs ixLen := by
  have hR8 (p : Ptr) : s1.readU8 p = s0.readU8 p := congrFun hMem p
  have hR64 (p : Ptr) : s1.readU64 p = s0.readU64 p :=
    readU64_eq_of_mem_eq (fun k _ => congrFun hMem (p + UInt64.ofNat k))
  have hRPk (p : Ptr) : readPubkey s1 p = readPubkey s0 p := by
    unfold readPubkey
    rw [hR64, hR64, hR64, hR64]
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, (hR64 _).trans hv.numAccsEq, ?_, (hR64 _).trans hv.ixLenEq⟩
  intro k hk
  have hS := hv.slotsValid k hk
  unfold ValidAccSlot at hS ⊢
  cases hDup : (accs[k]'hk).isDup with
  | true =>
    simp only [hDup, ↓reduceIte] at hS ⊢
    exact ⟨(hR8 _).trans hS.1, hS.2⟩
  | false =>
    simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hS ⊢
    exact ⟨(hR8 _).trans hS.1, (hR8 _).trans hS.2.1, (hR8 _).trans hS.2.2.1,
      (hR8 _).trans hS.2.2.2.1, (hRPk _).trans hS.2.2.2.2.1, (hRPk _).trans hS.2.2.2.2.2.1,
      (hR64 _).trans hS.2.2.2.2.2.2.1, (hR64 _).trans hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2⟩

theorem serializeTxWithLinkedCpi_valid_input_of_bounds (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    (hB : AgaveTxBounds c metas signers ix) :
    ValidSerializedInput (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  validSerializedInput_of_mem_eq
    (s0 := serializeTxWithCpi c metas signers ix progId hCpi) rfl
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB)

/-! ### 2. `SwapCpiFree` Combinators & Primitives -/

/-- A `SolanaM` computation is `SwapCpiFree` when swapping `(cpiHandler, linkedCalleeProgs)`
    commutes with execution on both `.ok` and `.err` outcomes. -/
def SwapCpiFree {α : Type} (m : SolanaM α) : Prop :=
  ∀ (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState),
    m (swapCpi hCpi linked s) =
      match m s with
      | .ok a s' => .ok a (swapCpi hCpi linked s')
      | .err e s' => .err e (swapCpi hCpi linked s')

namespace SwapCpiFree

theorem ok {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    m (swapCpi hCpi linked s) = .ok a (swapCpi hCpi linked s') := by
  rw [hm hCpi linked s, h]

theorem err {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    {s s' : SvmState} {e : UInt64} (h : m s = .err e s') :
    m (swapCpi hCpi linked s) = .err e (swapCpi hCpi linked s') := by
  rw [hm hCpi linked s, h]

theorem preserves_cfg {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  have h1 := hm s.cpiHandler s.linkedCalleeProgs s
  rw [swapCpi_self, h] at h1
  have hEq : s' = swapCpi s.cpiHandler s.linkedCalleeProgs s' := (SvmStep.ok.inj h1).2
  have hC : s'.cpiHandler = (swapCpi s.cpiHandler s.linkedCalleeProgs s').cpiHandler :=
    congrArg SvmState.cpiHandler hEq
  have hL : s'.linkedCalleeProgs = (swapCpi s.cpiHandler s.linkedCalleeProgs s').linkedCalleeProgs :=
    congrArg SvmState.linkedCalleeProgs hEq
  exact ⟨hC, hL⟩

theorem to_cpiHandlerFree {α : Type} {m : SolanaM α} (hm : SwapCpiFree m) :
    CpiHandlerFree m := by
  intro h2 s s' a h
  have hLk := (hm.preserves_cfg h).2
  have hSw := hm.ok h2 s.linkedCalleeProgs h
  have hS : swapCpi h2 s.linkedCalleeProgs s = { s with cpiHandler := h2 } := by
    cases s
    rfl
  have hS' : swapCpi h2 s.linkedCalleeProgs s' = { s' with cpiHandler := h2 } := by
    cases s'
    dsimp only at hLk
    unfold swapCpi
    rw [hLk]
  rw [hS, hS'] at hSw
  exact hSw

theorem transport_default_to_linked {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) {a : α} {s' : SvmState}
    (h : m (serializeTx c metas signers ix progId) = .ok a s') :
    m (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked) =
      .ok a (swapCpi hCpi linked s') := by
  rw [← swapCpi_serializeTx]
  exact hm.ok hCpi linked h

theorem transport_linked_to_default {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {linked : List (List UInt8)} {a : α} {s' : SvmState}
    (h : m (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked) = .ok a s') :
    m (serializeTx c metas signers ix progId) = .ok a (swapCpi defaultCpiHandler [] s') := by
  have hSw := hm.ok defaultCpiHandler [] h
  rw [swapCpi_serializeTxWithLinkedCpi, serializeTxWithLinkedCpi_default] at hSw
  exact hSw

theorem transport_cpi_to_linked {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {h1 : VerifyCpiHandler} (h2 : VerifyCpiHandler) (linked : List (List UInt8))
    {a : α} {s' : SvmState}
    (h : m (serializeTxWithCpi c metas signers ix progId h1) = .ok a s') :
    m (serializeTxWithLinkedCpi c metas signers ix progId h2 linked) =
      .ok a (swapCpi h2 linked s') := by
  rw [← swapCpi_serializeTxWithCpi (h1 := h1)]
  exact hm.ok h2 linked h

theorem transport_linked_to_cpi {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {h1 : VerifyCpiHandler} {linked : List (List UInt8)} (h2 : VerifyCpiHandler)
    {a : α} {s' : SvmState}
    (h : m (serializeTxWithLinkedCpi c metas signers ix progId h1 linked) = .ok a s') :
    m (serializeTxWithCpi c metas signers ix progId h2) = .ok a (swapCpi h2 [] s') := by
  have hSw := hm.ok h2 [] h
  rw [swapCpi_serializeTxWithLinkedCpi, serializeTxWithLinkedCpi_nil] at hSw
  exact hSw

/-! #### 2.1 Core Combinators -/

theorem pure {α : Type} (a : α) : SwapCpiFree (Pure.pure a : SolanaM α) :=
  fun _ _ _ => rfl

theorem solanaPure {α : Type} (a : α) : SwapCpiFree (SolanaM.pure a) :=
  fun _ _ _ => rfl

theorem fail {α : Type} (e : UInt64) : SwapCpiFree (SolanaM.fail e : SolanaM α) :=
  fun _ _ _ => rfl

theorem require (c : Bool) (e : UInt64) : SwapCpiFree (SolanaM.require c e) := by
  intro hCpi linked s
  unfold SolanaM.require
  cases c with
  | false => rfl
  | true => rfl

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SwapCpiFree m) (hf : ∀ a, SwapCpiFree (f a)) : SwapCpiFree (m >>= f) := by
  intro hCpi linked s
  change SolanaM.bind m f (swapCpi hCpi linked s) =
    match SolanaM.bind m f s with
    | .ok b s' => .ok b (swapCpi hCpi linked s')
    | .err e s' => .err e (swapCpi hCpi linked s')
  unfold SolanaM.bind
  rw [hm hCpi linked s]
  cases m s with
  | err e s1 => rfl
  | ok a s1 => exact hf a hCpi linked s1

theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : SwapCpiFree m) (hn : SwapCpiFree n) : SwapCpiFree (m >>= fun _ => n) :=
  bind hm (fun _ => hn)

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → SwapCpiFree t) (he : ¬ c → SwapCpiFree e) :
    SwapCpiFree (if c then t else e) := by
  intro hCpi linked s
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht hc hCpi linked s
  · simp only [hc, ↓reduceIte]
    exact he hc hCpi linked s

theorem dite {α : Type} (c : Prop) [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, SwapCpiFree (t hc)) (he : ∀ hnc, SwapCpiFree (e hnc)) :
    SwapCpiFree (if hc : c then t hc else e hc) := by
  intro hCpi linked s
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]
    exact ht hc hCpi linked s
  · simp only [hc, ↓reduceDIte]
    exact he hc hCpi linked s

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → SwapCpiFree t) (he : b = false → SwapCpiFree e) :
    SwapCpiFree (if b then t else e) :=
  ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

theorem natLoop {α : Type} (step : Nat → α → SolanaM α) (hStep : ∀ i a, SwapCpiFree (step i a)) :
    ∀ (n : Nat) (init : α), SwapCpiFree (Nat.rec (motive := fun _ => α → SolanaM α)
      (fun a => SolanaM.pure a)
      (fun k ih a => step k a >>= ih) n init)
  | 0, init => solanaPure init
  | k + 1, init => bind (hStep k init) (fun a' => natLoop step hStep k a')

/-! #### 2.2 Memory Load/Store & Stack Primitives -/

theorem rawLoadU8 (p : Ptr) : SwapCpiFree (LeanSVM.rawLoadU8 p) := fun _ _ _ => rfl
theorem rawLoadU16 (p : Ptr) : SwapCpiFree (LeanSVM.rawLoadU16 p) := fun _ _ _ => rfl
theorem rawLoadU32 (p : Ptr) : SwapCpiFree (LeanSVM.rawLoadU32 p) := fun _ _ _ => rfl
theorem rawLoadU64 (p : Ptr) : SwapCpiFree (LeanSVM.rawLoadU64 p) := fun _ _ _ => rfl
theorem loadU8 (p o : UInt64) : SwapCpiFree (LeanSVM.loadU8 p o) := rawLoadU8 (p + o)
theorem loadU16 (p o : UInt64) : SwapCpiFree (LeanSVM.loadU16 p o) := rawLoadU16 (p + o)
theorem loadU32 (p o : UInt64) : SwapCpiFree (LeanSVM.loadU32 p o) := rawLoadU32 (p + o)
theorem loadU64 (p o : UInt64) : SwapCpiFree (LeanSVM.loadU64 p o) := rawLoadU64 (p + o)

theorem rawStoreU8 (p : Ptr) (v : UInt8) : SwapCpiFree (LeanSVM.rawStoreU8 p v) :=
  fun hCpi linked s => congrArg (SvmStep.ok ()) (swapCpi_writeU8 hCpi linked s p v)
theorem rawStoreU16 (p : Ptr) (v : UInt16) : SwapCpiFree (LeanSVM.rawStoreU16 p v) :=
  fun hCpi linked s => congrArg (SvmStep.ok ()) (swapCpi_writeU16 hCpi linked s p v)
theorem rawStoreU32 (p : Ptr) (v : UInt32) : SwapCpiFree (LeanSVM.rawStoreU32 p v) :=
  fun hCpi linked s => congrArg (SvmStep.ok ()) (swapCpi_writeU32 hCpi linked s p v)
theorem rawStoreU64 (p : Ptr) (v : UInt64) : SwapCpiFree (LeanSVM.rawStoreU64 p v) :=
  fun hCpi linked s => congrArg (SvmStep.ok ()) (swapCpi_writeU64 hCpi linked s p v)
theorem storeU8 (p o : UInt64) (v : UInt8) : SwapCpiFree (LeanSVM.storeU8 p o v) := rawStoreU8 (p + o) v
theorem storeU16 (p o : UInt64) (v : UInt16) : SwapCpiFree (LeanSVM.storeU16 p o v) := rawStoreU16 (p + o) v
theorem storeU32 (p o : UInt64) (v : UInt32) : SwapCpiFree (LeanSVM.storeU32 p o v) := rawStoreU32 (p + o) v
theorem storeU64 (p o v : UInt64) : SwapCpiFree (LeanSVM.storeU64 p o v) := rawStoreU64 (p + o) v

theorem stackAlloc (n : UInt64) : SwapCpiFree (LeanSVM.stackAlloc n) := fun _ _ _ => rfl

theorem zeroWords (base off nWords : UInt64) : SwapCpiFree (CPI.zeroWords base off nWords) := by
  suffices ∀ n : Nat, ∀ (w o : UInt64), w.toNat = n → SwapCpiFree (CPI.zeroWords base o w) from
    this nWords.toNat nWords off rfl
  intro n
  induction n with
  | zero =>
    intro w o hw
    have hw0 : w = 0 := UInt64.toNat_inj.mp hw
    subst hw0
    intro hCpi linked s
    unfold CPI.zeroWords
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro w o hw
    have hne : ¬ (w == 0) = true := by
      intro h0
      have hEq : w = 0 := beq_iff_eq.mp h0
      subst hEq
      cases hw
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (w - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    intro hCpi linked s
    unfold CPI.zeroWords
    simp only [hne]
    exact bind (storeU64 base o 0) (fun _ => ih (w - 1) (o + 8) hSub) hCpi linked s

/-! #### 2.3 Arithmetic, Pubkey, Sysvar, `AccountView`, and `Input` Primitives -/

theorem checkedAdd64 (a b : UInt64) : SwapCpiFree (LeanSVM.checkedAdd64 a b) :=
  bind (require _ _) (fun _ => pure _)

theorem checkedSub64 (a b : UInt64) (errCode : UInt64 := Err.arithmeticOverflow) :
    SwapCpiFree (LeanSVM.checkedSub64 a b errCode) :=
  bind (require _ _) (fun _ => pure _)

theorem checkedMul64 (a b : UInt64) : SwapCpiFree (LeanSVM.checkedMul64 a b) := by
  unfold LeanSVM.checkedMul64
  exact cond _ (fun _ => pure _) (fun _ => bind (require _ _) (fun _ => pure _))

theorem addU64At (ptr off delta : UInt64) : SwapCpiFree (LeanSVM.addU64At ptr off delta) :=
  bind (loadU64 ptr off) fun _ =>
  bind (checkedAdd64 _ delta) fun _ =>
  bind (storeU64 ptr off _) fun _ => pure _

theorem subU64At (ptr off delta : UInt64) (errCode : UInt64 := Err.arithmeticOverflow) :
    SwapCpiFree (LeanSVM.subU64At ptr off delta errCode) :=
  bind (loadU64 ptr off) fun _ =>
  bind (checkedSub64 _ delta errCode) fun _ =>
  bind (storeU64 ptr off _) fun _ => pure _

private theorem bool_rec_swapCpiFree {P : Prop} {b : Bool} (hRefl : b.Reflects P)
    (fFalse : Bool.Reflects false P → SolanaM Unit)
    (fTrue : Bool.Reflects true P → SolanaM Unit)
    (hF : ∀ h, SwapCpiFree (fFalse h)) (hT : ∀ h, SwapCpiFree (fTrue h)) :
    SwapCpiFree (Bool.rec (motive := fun x => x.Reflects P → SolanaM Unit) fFalse fTrue b hRefl) := by
  cases b with
  | false => exact hF hRefl
  | true => exact hT hRefl

theorem mulDiv64 (a b denom : UInt64) : SwapCpiFree (Math.mulDiv64 a b denom) := by
  unfold Math.mulDiv64
  refine bind (require _ _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    ite _ (fun _ => pure _) fun _ =>
    bind (stackAlloc 8) fun outBuf =>
    bind ?_ fun _ => rawLoadU64 outBuf
  conv =>
    arg 1
    whnf
  exact bool_rec_swapCpiFree _ _ _
    (fun _ => bind (require _ _) (fun _ => rawStoreU64 outBuf _))
    (fun _ => rawStoreU64 outBuf _)

theorem mulDiv64Ceil (a b denom : UInt64) : SwapCpiFree (Math.mulDiv64Ceil a b denom) := by
  unfold Math.mulDiv64Ceil
  refine bind (require _ _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (mulDiv64 a b denom) fun q =>
    ite _ (fun _ => cond _ (fun _ => pure q) (fun _ => checkedAdd64 q 1))
      (fun _ => cond _ (fun _ => pure q) (fun _ => checkedAdd64 q 1))

theorem pubkeyEq (p1 p2 : Ptr) : SwapCpiFree (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem pubkeyCopy (dst src : Ptr) : SwapCpiFree (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData) :
    SwapCpiFree (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require _ _)

theorem requireKeyNe (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData) :
    SwapCpiFree (LeanSVM.requireKeyNe p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require _ _)

theorem sysGetClock (outPtr : UInt64) : SwapCpiFree (LeanSVM.sysGetClock outPtr) := by
  intro hCpi linked s
  unfold LeanSVM.sysGetClock
  split
  · rfl
  · split
    · rfl
    · change SvmStep.ok 0
        ((((((swapCpi hCpi linked s).writeU64 outPtr s.slot).writeU64 (outPtr + 8)
          s.epochStartTimestamp).writeU64 (outPtr + 16) s.epoch).writeU64 (outPtr + 24)
          s.leaderScheduleEpoch).writeU64 (outPtr + 32) s.unixTimestamp) = _
      rw [swapCpi_writeU64, swapCpi_writeU64, swapCpi_writeU64, swapCpi_writeU64, swapCpi_writeU64]

theorem getClock (outPtr : UInt64) : SwapCpiFree (LeanSVM.getClock outPtr) :=
  sysGetClock outPtr

theorem getClockSlot : SwapCpiFree LeanSVM.getClockSlot :=
  bind (stackAlloc 40) fun _ =>
  bind (getClock _) fun _ =>
  bind (require _ _) fun _ => rawLoadU64 _

theorem isSigner (acc : AccountView) : SwapCpiFree (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : SwapCpiFree (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isExecutable (acc : AccountView) : SwapCpiFree (AccountView.isExecutable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem lamports (acc : AccountView) : SwapCpiFree (AccountView.lamports acc) :=
  rawLoadU64 _

theorem dataLen (acc : AccountView) : SwapCpiFree (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem readDataU8 (acc : AccountView) (off : UInt64) :
    SwapCpiFree (AccountView.readDataU8 acc off) :=
  rawLoadU8 _

theorem readDataU32 (acc : AccountView) (off : UInt64) :
    SwapCpiFree (AccountView.readDataU32 acc off) :=
  rawLoadU32 _

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    SwapCpiFree (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem requireSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) :
    SwapCpiFree (LeanSVM.requireSigner acc err) :=
  bind (isSigner acc) (fun _ => require _ _)

theorem requireWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    SwapCpiFree (LeanSVM.requireWritable acc err) :=
  bind (isWritable acc) (fun _ => require _ _)

theorem requireNonDup (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    SwapCpiFree (LeanSVM.requireNonDup acc err) :=
  bind (rawLoadU8 _) (fun _ => require _ _)

theorem resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64 := Err.invalidAccountData) :
    SwapCpiFree (AccountView.resolveDup acc prevIdx prevAcc err) :=
  bind (rawLoadU8 _) fun _ => cond _ (fun _ => pure _) (fun _ => bind (require _ _) fun _ => pure _)

theorem nextCursor (acc : AccountView) : SwapCpiFree (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ => cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem numAccounts (input : Ptr) : SwapCpiFree (Input.numAccounts input) :=
  rawLoadU64 input

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    SwapCpiFree (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      SwapCpiFree (Input.skipAccounts c r) from
    this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    intro hCpi linked s
    unfold Input.skipAccounts
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by
      subst h0
      cases hr
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    intro hCpi linked s
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    exact bind (nextCursor c) (fun nxt => ih (r - 1) nxt hSub) hCpi linked s

theorem instructionDataAt (after : Ptr) : SwapCpiFree (Input.instructionDataAt after) :=
  bind (rawLoadU64 _) (fun _ => pure _)

theorem programIdAt (after : Ptr) : SwapCpiFree (Input.programIdAt after) :=
  bind (rawLoadU64 _) (fun _ => pure _)

theorem parseIxOnly (input : Ptr) : SwapCpiFree (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly
  refine bind (numAccounts input) fun _ =>
    bind (skipAccounts _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => pure _

end SwapCpiFree

/-! ### 3. `WallFrame`: Serialized-Input Header, Cursor, `numAccs`, `ixLen`, and `progId` Preservation -/

theorem nextCursor_of_hdr_agree {acc ts : Ptr} {s0 s1 : SvmState}
    (hDup : s1.mem acc = s0.mem acc)
    (hLen : s0.mem acc = ABI.nonDupMarker →
      s1.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset))
    (hNc : AccountView.nextCursor acc s0 = .ok ts s0) :
    AccountView.nextCursor acc s1 = .ok ts s1 := by
  rw [nextCursor_ok_iff] at hNc ⊢
  refine ⟨rfl, ?_⟩
  have hR8 : s1.readU8 acc = s0.readU8 acc := hDup
  rw [hR8]
  by_cases hEq : s0.readU8 acc = ABI.nonDupMarker
  · have hT : (s0.readU8 acc == ABI.nonDupMarker) = true := beq_iff_eq.mpr hEq
    have hL := hLen hEq
    simpa only [hT, ↓reduceIte, hL] using hNc.2
  · have hF : (s0.readU8 acc == ABI.nonDupMarker) = false := beq_false_of_ne hEq
    simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hNc.2

theorem spec_stride_ge_data {spec : SerializedAccSpec} (hNd : spec.isDup = false)
    (hNo : spec.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    88 + spec.dataLen.toNat ≤ spec.stride.toNat := by
  unfold SerializedAccSpec.stride
  simp only [hNd, Bool.false_eq_true, ↓reduceIte]
  have hB := (accStride_bounds spec.dataLen hNo).1
  omega

theorem data_slot_disjoint_hdr {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {a j : Nat} (ha : a < accs.length) (hj : j < accs.length)
    (hNd : (accs[a]'ha).isDup = false) {sz : Nat} (hSz : sz ≤ (accs[a]'ha).dataLen.toNat)
    {off : Nat} (hOff : off < 88) (hOffStr : off < (accs[j]'hj).stride.toNat) :
    let d := AccountView.dataPtr (accPtr input accs a)
    let x := accPtr input accs j + UInt64.ofNat off
    ¬ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + sz) := by
  dsimp only
  have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
  have hpj := hv.accPtr_toNat (Nat.le_of_lt hj)
  have hleA := accOffsetNat_add_stride_le_total ha
  have hleJ := accOffsetNat_add_stride_le_total hj
  have hSlotA := hv.slotsValid a ha
  unfold ValidAccSlot at hSlotA
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlotA
  have hStrA := spec_stride_ge_data hNd hSlotA.2.2.2.2.2.2.2.2
  have hNo := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hd : (AccountView.dataPtr (accPtr input accs a)).toNat = (accPtr input accs a).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hOffNat : (UInt64.ofNat off).toNat = off :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_trans hOff (by decide))
  have hx : (accPtr input accs j + UInt64.ofNat off).toNat = (accPtr input accs j).toNat + off := by
    rw [u64_add_toNat_noWrap (by omega), hOffNat]
  by_cases hlt : j ≤ a
  · have hMono := accOffsetNat_mono hlt (Nat.le_of_lt ha)
    omega
  · have hSucc := accOffsetNat_succ ha
    have hMono := accOffsetNat_mono (show a + 1 ≤ j by omega) (Nat.le_of_lt hj)
    omega

theorem data_slot_outside_pt {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {a : Nat} (ha : a < accs.length) (hNd : (accs[a]'ha).isDup = false)
    {sz : Nat} (hSz : sz ≤ (accs[a]'ha).dataLen.toNat)
    {x : Ptr} (hOut : x.toNat < input.toNat + 8 ∨ input.toNat + 8 + totalAccsBytes accs ≤ x.toNat) :
    let d := AccountView.dataPtr (accPtr input accs a)
    ¬ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + sz) := by
  dsimp only
  have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
  have hleA := accOffsetNat_add_stride_le_total ha
  have hSlotA := hv.slotsValid a ha
  unfold ValidAccSlot at hSlotA
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlotA
  have hStrA := spec_stride_ge_data hNd hSlotA.2.2.2.2.2.2.2.2
  have hNo := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hd : (AccountView.dataPtr (accPtr input accs a)).toNat = (accPtr input accs a).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  omega

theorem inFieldSpans_bounds {base sz : Ptr} {fs : List FieldSpan} {x : Ptr}
    (hv : SpanValid base sz)
    (hFit : fs.all (fun f => decide (f.off.toNat + f.size.toNat ≤ sz.toNat)) = true)
    (hx : inFieldSpans base fs x) : base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + sz.toNat := by
  obtain ⟨f, hf, hIn⟩ := hx
  have hF := of_decide_eq_true ((List.all_eq_true.mp hFit) f hf)
  have hV2 := hv.2
  have hBaseOff : (base + f.off).toNat = base.toNat + f.off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h1 := hIn.1
  have h2 := hIn.2
  rw [hBaseOff] at h1 h2
  omega

/-- Any state agreeing with `s0` on `[input, input + 8)` preserves `numAccs`. -/
theorem readU64_numAccs_of_outside_slots {s0 s1 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input accs ixLen)
    (hAgree : ∀ x : Ptr, input.toNat ≤ x.toNat → x.toNat < input.toNat + 8 → s1.mem x = s0.mem x) :
    s1.readU64 input = s0.readU64 input := by
  have hNo := hv.noWrap
  apply readU64_eq_of_mem_eq
  intro k hk
  have hkNat : (UInt64.ofNat k).toNat = k :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))
  have hAdd : (input + UInt64.ofNat k).toNat = input.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), hkNat]
  exact hAgree _ (by omega) (by omega)

/-- Any state agreeing with `s0` on `[afterAccsPtr, afterAccsPtr + 8)` preserves `ixLen`. -/
theorem readU64_ixLen_of_outside_slots {s0 s1 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input accs ixLen)
    (hAgree : ∀ x : Ptr, input.toNat + 8 + totalAccsBytes accs ≤ x.toNat → s1.mem x = s0.mem x) :
    s1.readU64 (afterAccsPtr input accs) = s0.readU64 (afterAccsPtr input accs) := by
  have hNo := hv.noWrap
  have hAfter : (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
    hv.accPtr_toNat (Nat.le_refl accs.length)
  apply readU64_eq_of_mem_eq
  intro k hk
  have hkNat : (UInt64.ofNat k).toNat = k :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))
  have hAdd : (afterAccsPtr input accs + UInt64.ofNat k).toNat =
      (afterAccsPtr input accs).toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), hkNat]
  exact hAgree _ (by omega)

/-- Any state agreeing with `s0` on all bytes at/after `afterAccsPtr` preserves `program_id`. -/
theorem readPubkey_progId_of_outside_slots {s0 s1 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input accs ixLen)
    (hAgree : ∀ x : Ptr, input.toNat + 8 + totalAccsBytes accs ≤ x.toNat → s1.mem x = s0.mem x) :
    readPubkey s1 (afterAccsPtr input accs + 8 + ixLen) =
      readPubkey s0 (afterAccsPtr input accs + 8 + ixLen) := by
  have hNo := hv.noWrap
  have hAfter : (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
    hv.accPtr_toNat (Nat.le_refl accs.length)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr input accs + 8).toNat = (afterAccsPtr input accs).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hPid : (afterAccsPtr input accs + 8 + ixLen).toNat =
      (afterAccsPtr input accs).toNat + 8 + ixLen.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hA8]
  have hWord (off : UInt64) (hOff : off.toNat + 8 ≤ 32) :
      s1.readU64 (afterAccsPtr input accs + 8 + ixLen + off) =
        s0.readU64 (afterAccsPtr input accs + 8 + ixLen + off) := by
    apply readU64_eq_of_mem_eq
    intro k hk
    have hkNat : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))
    have hP1 : (afterAccsPtr input accs + 8 + ixLen + off).toNat =
        (afterAccsPtr input accs + 8 + ixLen).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hP2 : (afterAccsPtr input accs + 8 + ixLen + off + UInt64.ofNat k).toNat =
        (afterAccsPtr input accs + 8 + ixLen + off).toNat + k := by
      rw [u64_add_toNat_noWrap (by omega), hkNat]
    exact hAgree _ (by omega)
  unfold readPubkey
  have h0 := hWord 0 (by decide)
  rw [u64_add_0] at h0
  rw [h0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide)]

/-- Predicate: `x` lies inside the data region `[dataPtr a, dataPtr a + dataLen a)` of some
    non-duplicate account slot `a < accs.length`. -/
def InNonDupDataSlots (input : Ptr) (accs : List SerializedAccSpec) (x : Ptr) : Prop :=
  ∃ a, ∃ ha : a < accs.length, (accs[a]'ha).isDup = false ∧
    inSpanNat (AccountView.dataPtr (accPtr input accs a)) (accs[a]'ha).dataLen.toNat x

/-- **One-Call Serialized-Skeleton Preservation (`wallFrame_preserves_serialized_skeleton`)**:
    Any `MemStackOr s0 s1 W` whose write footprint `W` is confined to non-duplicate account data
    regions automatically preserves:
    1. Every byte of every account slot header (`off < 88`, `off < stride`),
    2. `AccountView.nextCursor` at every slot `j < accs.length`,
    3. `numAccs` at `input`,
    4. `ixLen` at `afterAccsPtr input accs`, and
    5. `program_id` at `afterAccsPtr input accs + 8 + ixLen`. -/
theorem wallFrame_preserves_serialized_skeleton {s0 s1 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} {W : Ptr → Prop}
    (hv : ValidSerializedInput s0 input accs ixLen)
    (hMem : MemStackOr s0 s1 W)
    (hConf : ∀ x, W x → InNonDupDataSlots input accs x) :
    (∀ j (hj : j < accs.length) (off : Nat), off < 88 → off < (accs[j]'hj).stride.toNat →
      s1.mem (accPtr input accs j + UInt64.ofNat off) =
        s0.mem (accPtr input accs j + UInt64.ofNat off)) ∧
    (∀ j (_hj : j < accs.length),
      AccountView.nextCursor (accPtr input accs j) s1 = .ok (accPtr input accs (j + 1)) s1) ∧
    s1.readU64 input = s0.readU64 input ∧
    s1.readU64 (afterAccsPtr input accs) = s0.readU64 (afterAccsPtr input accs) ∧
    readPubkey s1 (afterAccsPtr input accs + 8 + ixLen) =
      readPubkey s0 (afterAccsPtr input accs + 8 + ixLen) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAbove := hv.aboveAccLo
  have hNo := hv.noWrap
  have hHdr : ∀ j (hj : j < accs.length) (off : Nat), off < 88 → off < (accs[j]'hj).stride.toNat →
      s1.mem (accPtr input accs j + UInt64.ofNat off) =
        s0.mem (accPtr input accs j + UInt64.ofNat off) := by
    intro j hj off hOff hOffStr
    have hpj := hv.accPtr_toNat (Nat.le_of_lt hj)
    have hleJ := accOffsetNat_add_stride_le_total hj
    have hOffNat : (UInt64.ofNat off).toNat = off :=
      UInt64.toNat_ofNat_of_lt (Nat.lt_trans hOff (by decide))
    have hx : (accPtr input accs j + UInt64.ofNat off).toNat = (accPtr input accs j).toNat + off := by
      rw [u64_add_toNat_noWrap (by omega), hOffNat]
    apply hMem
    intro hBad
    rcases hBad with hStk | hW
    · omega
    · obtain ⟨a, ha, hNd, hIn⟩ := hConf _ hW
      exact data_slot_disjoint_hdr hv ha hj hNd (Nat.le_refl _) hOff hOffStr hIn
  have hOutAgree : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      (x.toNat < input.toNat + 8 ∨ input.toNat + 8 + totalAccsBytes accs ≤ x.toNat) →
      s1.mem x = s0.mem x := by
    intro x hLo hOut
    apply hMem
    intro hBad
    rcases hBad with hStk | hW
    · omega
    · obtain ⟨a, ha, hNd, hIn⟩ := hConf _ hW
      exact data_slot_outside_pt hv ha hNd (Nat.le_refl _) hOut hIn
  refine ⟨hHdr, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hSlot := hv.slotsValid j hj
    have hStrPos : 0 < (accs[j]'hj).stride.toNat := by
      cases hDup : (accs[j]'hj).isDup with
      | true =>
        unfold SerializedAccSpec.stride
        simp only [hDup, ↓reduceIte]
        decide
      | false =>
        unfold ValidAccSlot at hSlot
        simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
        have hGe := spec_stride_ge_data hDup hSlot.2.2.2.2.2.2.2.2
        omega
    have h0 := hHdr j hj 0 (by decide) hStrPos
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    apply nextCursor_of_hdr_agree h0 _ (hv.nextCursor_at hj)
    intro hNonDup
    have hNd : (accs[j]'hj).isDup = false := by
      cases hDup : (accs[j]'hj).isDup with
      | false => rfl
      | true =>
        unfold ValidAccSlot at hSlot
        simp only [hDup, ↓reduceIte] at hSlot
        exact absurd (hSlot.1.symm.trans hNonDup) hSlot.2
    unfold ValidAccSlot at hSlot
    simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
    have hGe := spec_stride_ge_data hNd hSlot.2.2.2.2.2.2.2.2
    apply readU64_eq_of_mem_eq
    intro k hk
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hkNat : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))
    have h80k : (UInt64.ofNat (80 + k)).toNat = 80 + k :=
      UInt64.toNat_ofNat_of_lt (by
        change 80 + k < 2 ^ 64
        omega)
    have hAdd : accPtr input accs j + ABI.accDataLenOffset + UInt64.ofNat k =
        accPtr input accs j + UInt64.ofNat (80 + k) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by rw [h80, hkNat]
                                   omega), h80, hkNat, h80k]
    rw [hAdd]
    exact hHdr j hj (80 + k) (by omega) (by omega)
  · exact readU64_numAccs_of_outside_slots hv
      (fun x hx1 hx2 => hOutAgree x (by omega) (Or.inl hx2))
  · exact readU64_ixLen_of_outside_slots hv
      (fun x hx => hOutAgree x (by omega) (Or.inr hx))
  · exact readPubkey_progId_of_outside_slots hv
      (fun x hx => hOutAgree x (by omega) (Or.inr hx))

end LeanSVM.Verify.LinkedCpiAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LinkedCpiAuto."
