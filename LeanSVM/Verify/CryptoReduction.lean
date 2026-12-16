/-
  LeanSVM.Verify.CryptoReduction
  Items 3 & 4 of `lean-svm#79`:
  1. Constructive Trace-Specific SHA-256 Collision Reduction over `LeanSVM.Verify.sha256`:
     eliminates per-step `VaultScopedTrace` boilerplate WITHOUT any vacuous `sha256_injective`
     axiom (`(DomainScopedPdaUnique ∧ ProtocolSafe) ∨ TraceSha256Collision derivations`).
  2. Genesis / `BookMarginFits` (`size * markPrice < 2^64` & `u128` widening), Supply &
     Saturation (`satAddU64` / `satSubU64`), Layer-2 `HandlerKRate` / `HandlerInsDeposit`
     arithmetic preservation, and Clock bounds with `decide +kernel` witnesses.
-/
import LeanSVM.Verify.ScopedPda
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.CryptoReduction

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ScopedPda LeanSVM.Verify.MathSpecs

/-! ### 1. Constructive Trace-Specific SHA-256 Collision Reduction -/

/-- Canonical `ByteArray` wrapper over kernel-verified FIPS 180-4 `LeanSVM.Verify.sha256`. -/
def sha256Bytes (m : ByteArray) : ByteArray :=
  ByteArray.mk (sha256 m.data.toList).toArray

/-- Exact Solana PDA SHA-256 preimage `seeds || pubkeyToBytes progId || "ProgramDerivedAddress"`. -/
def pdaPreimageList (seeds : List UInt8) (progId : Pubkey) : List UInt8 :=
  seeds ++ pubkeyToBytes progId ++ pdaMarkerBytes

/-- `pdaPreimageList` as a `ByteArray`. -/
def pdaPreimage (seeds : List UInt8) (progId : Pubkey) : ByteArray :=
  ByteArray.mk (pdaPreimageList seeds progId).toArray

/-- Concrete PDA derivation record `(seeds, progId)` recorded during trace execution. -/
structure PdaDerivation where
  seeds  : List UInt8
  progId : Pubkey
  deriving DecidableEq, Repr

def PdaDerivation.preimage (d : PdaDerivation) : ByteArray :=
  pdaPreimage d.seeds d.progId

def PdaDerivation.preimageList (d : PdaDerivation) : List UInt8 :=
  pdaPreimageList d.seeds d.progId

private theorem PdaDerivation.preimage_toList (d : PdaDerivation) :
    d.preimage.data.toList = d.preimageList := rfl

private theorem PdaDerivation.sha256Bytes_preimage_toList (d : PdaDerivation) :
    (sha256Bytes d.preimage).data.toList = sha256 d.preimageList := rfl

/-- Trace-specific SHA-256 collision witness: two actual PDA derivations in `derivations`
    whose distinct preimages hash to the same 32-byte digest (not provable by pigeonhole on
    small finite traces). -/
def TraceSha256Collision (derivations : List PdaDerivation) : Prop :=
  ∃ d₁ ∈ derivations, ∃ d₂ ∈ derivations,
    d₁.preimage ≠ d₂.preimage ∧ sha256Bytes d₁.preimage = sha256Bytes d₂.preimage

def traceSha256CollisionB (derivations : List PdaDerivation) : Bool :=
  derivations.any fun d₁ =>
    derivations.any fun d₂ =>
      (d₁.preimage.data.toList != d₂.preimage.data.toList) &&
        ((sha256Bytes d₁.preimage).data.toList == (sha256Bytes d₂.preimage).data.toList)

/-- `traceSha256CollisionB` scan: `seen` maps each digest to its first preimage, so every derivation is
    hashed once and a collision is an unequal preimage at an already-seen digest. -/
def traceSha256CollisionGo (seen : Std.HashMap (List UInt8) (List UInt8)) : List PdaDerivation → Bool
  | [] => false
  | d :: rest =>
    let pre := d.preimageList
    let dig := sha256 pre
    match seen[dig]? with
    | some first => first != pre || traceSha256CollisionGo seen rest
    | none => traceSha256CollisionGo (seen.insert dig pre) rest

/-- `traceSha256CollisionB` with `O(D)` SHA-256 evaluations (the list spec re-hashes per pair). -/
def traceSha256CollisionBFast (derivations : List PdaDerivation) : Bool :=
  traceSha256CollisionGo {} derivations

private theorem traceSha256CollisionB_cons (d : PdaDerivation) (rest : List PdaDerivation) :
    traceSha256CollisionB (d :: rest) = true ↔
      (∃ d' ∈ rest, d.preimageList ≠ d'.preimageList ∧ sha256 d.preimageList = sha256 d'.preimageList) ∨
      traceSha256CollisionB rest = true := by
  simp only [traceSha256CollisionB, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    PdaDerivation.preimage_toList, PdaDerivation.sha256Bytes_preimage_toList]
  constructor
  · rintro ⟨d₁, h1, d₂, h2, hNe, hEq⟩
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact absurd rfl hNe
      · exact .inl ⟨d₂, h2, hNe, hEq⟩
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact .inl ⟨d₁, h1', Ne.symm hNe, hEq.symm⟩
      · exact .inr ⟨d₁, h1', d₂, h2, hNe, hEq⟩
  · rintro (⟨d', h, hNe, hEq⟩ | ⟨d₁, h1, d₂, h2, hNe, hEq⟩)
    · exact ⟨d, List.mem_cons_self, d', List.mem_cons_of_mem _ h, hNe, hEq⟩
    · exact ⟨d₁, List.mem_cons_of_mem _ h1, d₂, List.mem_cons_of_mem _ h2, hNe, hEq⟩

private theorem traceSha256CollisionGo_iff :
    ∀ (ds : List PdaDerivation) (seen : Std.HashMap (List UInt8) (List UInt8)),
      traceSha256CollisionGo seen ds = true ↔
        (∃ d ∈ ds, ∃ p, seen[sha256 d.preimageList]? = some p ∧ p ≠ d.preimageList) ∨
        traceSha256CollisionB ds = true
  | [], _ => by simp [traceSha256CollisionGo, traceSha256CollisionB]
  | d :: rest, seen => by
    rw [traceSha256CollisionB_cons]
    simp only [traceSha256CollisionGo]
    split
    next first hSeen =>
      rw [Bool.or_eq_true, bne_iff_ne, traceSha256CollisionGo_iff rest]
      constructor
      · rintro (hNe | ⟨d', hd', p, hp, hpne⟩ | hC)
        · exact .inl ⟨d, List.mem_cons_self, first, hSeen, hNe⟩
        · exact .inl ⟨d', List.mem_cons_of_mem _ hd', p, hp, hpne⟩
        · exact .inr (.inr hC)
      · rintro (⟨d', hd', p, hp, hpne⟩ | ⟨d', hd', hNe, hEq⟩ | hC)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · exact .inl (Option.some.inj (hSeen.symm.trans hp) ▸ hpne)
          · exact .inr (.inl ⟨d', hd', p, hp, hpne⟩)
        · by_cases hF : first = d.preimageList
          · exact .inr (.inl ⟨d', hd', first, hEq ▸ hSeen, hF ▸ hNe⟩)
          · exact .inl hF
        · exact .inr (.inr hC)
    next hSeen =>
      rw [traceSha256CollisionGo_iff rest]
      constructor
      · rintro (⟨d', hd', p, hp, hpne⟩ | hC)
        · rw [Std.HashMap.getElem?_insert] at hp
          split at hp
          next hK => exact .inr (.inl ⟨d', hd', Option.some.inj hp ▸ hpne, eq_of_beq hK⟩)
          next => exact .inl ⟨d', List.mem_cons_of_mem _ hd', p, hp, hpne⟩
        · exact .inr (.inr hC)
      · rintro (⟨d', hd', p, hp, hpne⟩ | ⟨d', hd', hNe, hEq⟩ | hC)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · cases hSeen.symm.trans hp
          · refine .inl ⟨d', hd', p, ?_, hpne⟩
            rw [Std.HashMap.getElem?_insert]
            split
            next hK =>
              rw [← eq_of_beq hK, hSeen] at hp
              cases hp
            next => exact hp
        · exact .inl ⟨d', hd', d.preimageList,
            (congrArg ((seen.insert _ _)[·]?) hEq.symm).trans Std.HashMap.getElem?_insert_self, hNe⟩
        · exact .inr hC

@[csimp] theorem traceSha256CollisionB_eq_fast : @traceSha256CollisionB = @traceSha256CollisionBFast := by
  funext ds
  refine Bool.eq_iff_iff.mpr ((traceSha256CollisionGo_iff ds {}).trans ?_).symm
  simp
theorem traceSha256Collision_mono {ds₁ ds₂ : List PdaDerivation}
    (hSub : ∀ d ∈ ds₁, d ∈ ds₂) (hCol : TraceSha256Collision ds₁) :
    TraceSha256Collision ds₂ := by
  rcases hCol with ⟨d₁, h1, d₂, h2, hNe, hEq⟩
  exact ⟨d₁, hSub d₁ h1, d₂, hSub d₂ h2, hNe, hEq⟩

theorem no_traceSha256Collision_of_bool_false {derivations : List PdaDerivation}
    (hFalse : traceSha256CollisionB derivations = false) :
    ¬ TraceSha256Collision derivations := by
  rintro ⟨d₁, h1, d₂, h2, hNe, hEq⟩
  have hTrue : traceSha256CollisionB derivations = true := by
    unfold traceSha256CollisionB
    refine List.any_eq_true.mpr ⟨d₁, h1, List.any_eq_true.mpr ⟨d₂, h2, ?_⟩⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨fun hL => hNe (by
      unfold PdaDerivation.preimage pdaPreimage at hL ⊢
      exact congrArg ByteArray.mk (Array.toList_inj.mp hL)), congrArg (fun b => b.data.toList) hEq⟩
  rw [hFalse] at hTrue
  cases hTrue

private theorem byteArray_mk_inj {a b : Array UInt8} (h : ByteArray.mk a = ByteArray.mk b) : a = b := by
  cases h
  rfl

private theorem list_append_right_inj {α : Type} {a b c d : List α}
    (h : a ++ c = b ++ d) (hlen : c.length = d.length) : a = b ∧ c = d := by
  have hRev := congrArg List.reverse h
  simp only [List.reverse_append] at hRev
  have hSplit := List.append_inj hRev (by simp [hlen])
  exact ⟨List.reverse_inj.mp hSplit.2, List.reverse_inj.mp hSplit.1⟩

theorem sha256Bytes_pdaPreimage (seeds : List UInt8) (progId : Pubkey) :
    sha256Bytes (pdaPreimage seeds progId) =
      ByteArray.mk (pdaDerive seeds (pubkeyToBytes progId)).toArray := by
  unfold sha256Bytes pdaPreimage pdaPreimageList
  rw [pdaDerive_eq_createProgramAddressBytes, createProgramAddressBytes]

theorem pdaPreimage_injective {s₁ s₂ : List UInt8} {p₁ p₂ : Pubkey}
    (h : pdaPreimage s₁ p₁ = pdaPreimage s₂ p₂) : s₁ = s₂ ∧ p₁ = p₂ := by
  unfold pdaPreimage at h
  have hList := Array.toList_inj.mpr (byteArray_mk_inj h)
  have hSplit1 := list_append_right_inj hList rfl
  have hLen1 : (pubkeyToBytes p₁).length = 32 := rfl
  have hLen2 : (pubkeyToBytes p₂).length = 32 := rfl
  have hSplit2 := list_append_right_inj hSplit1.1 (hLen1.trans hLen2.symm)
  exact ⟨hSplit2.1, pubkeyToBytes_injective hSplit2.2⟩

/-- **CONSTRUCTIVE PDA COLLISION REDUCTION (`pdaDerive_constructive_reduction`)**:
    For ANY distinct `(s₁, p₁) ≠ (s₂, p₂)`, either their derived Solana PDAs are distinct OR we
    constructively extract a trace-specific SHA-256 collision on `[⟨s₁, p₁⟩, ⟨s₂, p₂⟩]`. -/
theorem pdaDerive_constructive_reduction (s₁ s₂ : List UInt8) (p₁ p₂ : Pubkey)
    (hNe : s₁ ≠ s₂ ∨ p₁ ≠ p₂) :
    pdaDerive s₁ (pubkeyToBytes p₁) ≠ pdaDerive s₂ (pubkeyToBytes p₂) ∨
    TraceSha256Collision [⟨s₁, p₁⟩, ⟨s₂, p₂⟩] := by
  by_cases hEq : pdaDerive s₁ (pubkeyToBytes p₁) = pdaDerive s₂ (pubkeyToBytes p₂)
  · right
    refine ⟨⟨s₁, p₁⟩, by simp, ⟨s₂, p₂⟩, by simp, ?_, ?_⟩
    · intro hPre
      obtain ⟨hs, hp⟩ := pdaPreimage_injective hPre
      rcases hNe with h | h
      · exact h hs
      · exact h hp
    · unfold PdaDerivation.preimage
      rw [sha256Bytes_pdaPreimage, sha256Bytes_pdaPreimage, hEq]
  · exact Or.inl hEq

/-- Tagged 3-seed PDA invocation `(tag, keySeed, bump)` under `pda3SeedsBytes`. -/
structure TaggedPda3 where
  tag     : UInt32
  keySeed : Pubkey
  bump    : UInt8
  deriving DecidableEq, Repr

def TaggedPda3.toSeeds (t : TaggedPda3) : List UInt8 :=
  pda3SeedsBytes t.tag t.keySeed t.bump

theorem taggedPda3_toSeeds_injective {a b : TaggedPda3} (h : a.toSeeds = b.toSeeds) : a = b := by
  obtain ⟨ht, hk, hb⟩ := pda3SeedsBytes_injective h
  cases a
  cases b
  simp only at ht hk hb
  subst ht hk hb
  rfl

/-- Syntactically distinct domain tags `(t₁.tag ≠ t₂.tag)` force distinct PDAs modulo
    trace-specific collision between `t₁` and `t₂`. -/
theorem distinct_tags_pda3_reduction (progId : Pubkey) (t₁ t₂ : TaggedPda3)
    (hTagNe : t₁.tag ≠ t₂.tag) :
    pdaDerive t₁.toSeeds (pubkeyToBytes progId) ≠ pdaDerive t₂.toSeeds (pubkeyToBytes progId) ∨
    TraceSha256Collision [⟨t₁.toSeeds, progId⟩, ⟨t₂.toSeeds, progId⟩] := by
  apply pdaDerive_constructive_reduction t₁.toSeeds t₂.toSeeds progId progId
  left
  intro hEq
  have hT := congrArg TaggedPda3.tag (taggedPda3_toSeeds_injective hEq)
  exact hTagNe hT

def traceDerivations (progId : Pubkey) (targetSeeds : List UInt8)
    (trace : List (List UInt8)) : List PdaDerivation :=
  ⟨targetSeeds, progId⟩ :: trace.map (fun s => ⟨s, progId⟩)

private theorem trace_pda_scan_reduction (progId : Pubkey) (targetSeeds : List UInt8)
    (targetKey : Pubkey)
    (hDerTarget : pdaDerive targetSeeds (pubkeyToBytes progId) = pubkeyToBytes targetKey) :
    ∀ trace : List (List UInt8),
      (∀ s ∈ trace, s ≠ targetSeeds → pdaDerive s (pubkeyToBytes progId) ≠ pubkeyToBytes targetKey) ∨
      TraceSha256Collision (traceDerivations progId targetSeeds trace)
  | [] => Or.inl (fun _ hMem => by cases hMem)
  | s :: rest => by
    rcases trace_pda_scan_reduction progId targetSeeds targetKey hDerTarget rest with hRest | hCol
    · by_cases hs : s = targetSeeds
      · left
        intro x hx hNe
        rcases List.mem_cons.mp hx with rfl | hMemRest
        · exact absurd hs hNe
        · exact hRest x hMemRest hNe
      · rcases pdaDerive_constructive_reduction s targetSeeds progId progId (Or.inl hs) with hNeDig | hCol
        · left
          intro x hx hNe
          rcases List.mem_cons.mp hx with rfl | hMemRest
          · rw [← hDerTarget]
            exact hNeDig
          · exact hRest x hMemRest hNe
        · right
          refine traceSha256Collision_mono (fun d hd => ?_) hCol
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self
    · right
      refine traceSha256Collision_mono (fun d hd => ?_) hCol
      rcases List.mem_cons.mp hd with rfl | hM
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM)

/-- **FINITE-TRACE `DomainScopedPdaUnique` CONSTRUCTIVE REDUCTION (`trace_domainScoped_reduction`)**:
    For ANY finite trace `trace` and target PDA `(targetSeeds, targetKey)` under `progId`, EITHER
    `DomainScopedPdaUnique (traceDomain trace) progId targetSeeds targetKey` holds, OR
    constructively two derivations in `traceDerivations progId targetSeeds trace` collide! -/
theorem trace_domainScoped_reduction (trace : List (List UInt8)) (progId : Pubkey)
    (targetSeeds : List UInt8) (targetKey : Pubkey)
    (hDerTarget : pdaDerive targetSeeds (pubkeyToBytes progId) = pubkeyToBytes targetKey) :
    DomainScopedPdaUnique (traceDomain trace) progId targetSeeds targetKey ∨
    TraceSha256Collision (traceDerivations progId targetSeeds trace) := by
  rcases trace_pda_scan_reduction progId targetSeeds targetKey hDerTarget trace with hOk | hCol
  · left
    intro s hs hDer
    by_cases hEq : s = targetSeeds
    · exact hEq
    · exact False.elim (hOk s hs hEq hDer)
  · exact Or.inr hCol

/-- **TOP-LEVEL PROTOCOL SAFETY REDUCTION (`protocolSafe_of_tagged_trace_reduction`)**:
    On a tagged trace, EVERY finite trace satisfies `(DomainScopedPdaUnique ∧ ProtocolSafe)` OR
    `TraceSha256Collision (traceDerivations progId target.toSeeds trace)`. -/
theorem protocolSafe_of_tagged_trace_reduction
    {ProtocolSafe : List (List UInt8) → Prop}
    (trace : List (List UInt8)) (progId : Pubkey) (target : TaggedPda3) (targetKey : Pubkey)
    (hDerTarget : pdaDerive target.toSeeds (pubkeyToBytes progId) = pubkeyToBytes targetKey)
    (hTagged : ∀ s ∈ trace, s = target.toSeeds ∨ ∃ t : TaggedPda3, s = t.toSeeds ∧ t.tag ≠ target.tag)
    (hSafe : DomainScopedPdaUnique (traceDomain trace) progId target.toSeeds targetKey →
      ProtocolSafe trace) :
    (DomainScopedPdaUnique (traceDomain trace) progId target.toSeeds targetKey ∧
      (∀ s ∈ trace, s = target.toSeeds ∨
        pdaDerive s (pubkeyToBytes progId) ≠ pubkeyToBytes targetKey ∨
        TraceSha256Collision (traceDerivations progId target.toSeeds trace)) ∧
      ProtocolSafe trace) ∨
    TraceSha256Collision (traceDerivations progId target.toSeeds trace) := by
  rcases trace_domainScoped_reduction trace progId target.toSeeds targetKey hDerTarget with hUniq | hCol
  · left
    refine ⟨hUniq, fun s hs => ?_, hSafe hUniq⟩
    rcases hTagged s hs with rfl | ⟨t, rfl, hTagNe⟩
    · exact Or.inl rfl
    · rcases distinct_tags_pda3_reduction progId t target hTagNe with hNe | hC
      · exact Or.inr (Or.inl (by
          rw [← hDerTarget]
          exact hNe))
      · right
        right
        refine traceSha256Collision_mono (fun d hd => ?_) hC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t.toSeeds, hs, rfl⟩)
        · exact List.mem_cons_self
  · exact Or.inr hCol

/-! ### 2. Genesis / `BookMarginFits` / Supply / Saturation / Layer-2 & Clock Bounds (#79 Item 4) -/

/-- Exact 64-bit unsigned modulus `2^64`. -/
abbrev U64_MOD : Nat := 2 ^ 64

/-- Maximum `UInt64` value `2^64 - 1`. -/
abbrev U64_MAX : Nat := 2 ^ 64 - 1

/-- Exact 128-bit unsigned modulus `2^128`. -/
abbrev U128_MOD : Nat := 2 ^ 128

/-- `BookMarginFits`: product `size * markPrice` fits in a single `u64` (`< 2^64`). -/
def BookMarginFits (size markPrice : Nat) : Prop :=
  size * markPrice < U64_MOD

/-- Executable `Bool` boundary check for `BookMarginFits`. -/
def bookMarginFitsB (size markPrice : UInt64) : Bool :=
  decide (size.toNat * markPrice.toNat < U64_MOD)

/-- Genesis cap guaranteeing every notional `size ≤ maxSize`, `price ≤ maxPrice` fits in `u64`. -/
def GenesisBookBounds (maxSize maxMarkPrice : Nat) : Prop :=
  maxSize * maxMarkPrice < U64_MOD

theorem bookMarginFits_of_genesis {maxSize maxPrice size price : Nat}
    (hGen : GenesisBookBounds maxSize maxPrice) (hs : size ≤ maxSize) (hp : price ≤ maxPrice) :
    BookMarginFits size price :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hs hp) hGen

/-- ADL (auto-deleveraging) only reduces position size (`size' ≤ size`), preserving `BookMarginFits`. -/
theorem bookMarginFits_after_adl {size size' price : Nat}
    (hPre : BookMarginFits size price) (hAdl : size' ≤ size) :
    BookMarginFits size' price :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right price hAdl) hPre

/-- Widening `UInt64 × UInt64` intermediate products to `u128` NEVER overflows (`a * b < 2^128`). -/
theorem u128_wide_product_noOverflow (a b : UInt64) : a.toNat * b.toNat < U128_MOD := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h1 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  simpa [U128_MOD] using h1

/-- Rust-exact saturating `u64::saturating_add`. -/
def satAddU64 (a b : UInt64) : UInt64 :=
  if a.toNat + b.toNat ≤ U64_MAX then UInt64.ofNat (a.toNat + b.toNat) else UInt64.ofNat U64_MAX

/-- Rust-exact saturating `u64::saturating_sub`. -/
def satSubU64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat - b.toNat)

theorem satAddU64_toNat (a b : UInt64) :
    (satAddU64 a b).toNat = min (a.toNat + b.toNat) U64_MAX := by
  unfold satAddU64
  dsimp only [U64_MAX]
  by_cases h : a.toNat + b.toNat ≤ 2 ^ 64 - 1
  · have hLt : a.toNat + b.toNat < 2 ^ 64 := by omega
    simp only [h, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    omega
  · simp only [h, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64)]
    omega

theorem satSubU64_toNat (a b : UInt64) :
    (satSubU64 a b).toNat = a.toNat - b.toNat := by
  have ha := a.toNat_lt
  unfold satSubU64
  simp only [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem satAddU64_noOverflow_eq {a b : UInt64} (h : a.toNat + b.toNat < U64_MOD) :
    (satAddU64 a b).toNat = a.toNat + b.toNat := by
  rw [satAddU64_toNat]
  dsimp only [U64_MAX, U64_MOD] at h ⊢
  omega

/-- Genesis supply conservation: circulating + vault supply never exceeds `maxSupply < 2^64`. -/
def SupplyBounded (maxSupply circulating vault : Nat) : Prop :=
  circulating + vault ≤ maxSupply ∧ maxSupply < U64_MOD

theorem supply_deposit_preserves {maxSupply circulating vault amt : Nat}
    (hSup : SupplyBounded maxSupply circulating vault) (hAmt : amt ≤ circulating) :
    SupplyBounded maxSupply (circulating - amt) (vault + amt) ∧ vault + amt < U64_MOD := by
  have hMax := hSup.1
  have hMod := hSup.2
  dsimp only [U64_MOD] at hMod ⊢
  refine ⟨⟨by omega, hMod⟩, by omega⟩

/-- **Layer-2 `HandlerKRate` Arithmetic Preservation**:
    Bounded `kRate` accumulator update `kRate' = satAddU64 kRate delta` (with `delta ≤ maxK - kRate`)
    preserves `kRate ≤ kRate' ≤ maxK < 2^64` and non-negative share accrual. -/
theorem handlerKRate_step_preserves {kRate delta : UInt64} {maxK shares scale : Nat}
    (hPre : kRate.toNat ≤ maxK) (hMax : maxK < U64_MOD)
    (hDelta : delta.toNat ≤ maxK - kRate.toNat) (hScale : 0 < scale) :
    let kRate' := satAddU64 kRate delta
    kRate.toNat ≤ kRate'.toNat ∧
    kRate'.toNat ≤ maxK ∧
    kRate'.toNat = kRate.toNat + delta.toNat ∧
    floorMulDiv shares delta.toNat scale * scale ≤ shares * delta.toNat := by
  have hNoOv : kRate.toNat + delta.toNat < U64_MOD := by
    dsimp only [U64_MOD] at hMax ⊢
    omega
  have hEq := satAddU64_noOverflow_eq hNoOv
  exact ⟨by omega, by omega, hEq, floorMulDiv_mul_le shares delta.toNat scale hScale⟩

/-- **Layer-2 `HandlerInsDeposit` Arithmetic Preservation**:
    Depositing `amt` into insurance fund (`ins' = ins + amt`, `vault' = vault + amt`) from a
    supply-bounded circulating source preserves solvency (`ins ≤ vault → ins' ≤ vault'`),
    `SupplyBounded`, no `UInt64` wrap, and exact net equity `vault' - ins' = vault - ins`. -/
theorem handlerInsDeposit_step_preserves
    {maxSupply circulating ins vault amt : Nat}
    (hSup : SupplyBounded maxSupply circulating vault)
    (hAmt : amt ≤ circulating) (hSolv : ins ≤ vault) :
    SupplyBounded maxSupply (circulating - amt) (vault + amt) ∧
    ins + amt ≤ vault + amt ∧
    ins + amt < U64_MOD ∧
    vault + amt < U64_MOD ∧
    (vault + amt) - (ins + amt) = vault - ins := by
  obtain ⟨hSup', hVlt⟩ := supply_deposit_preserves hSup hAmt
  exact ⟨hSup', by omega, by omega, hVlt, by omega⟩

/-- Clock / slot / timestamp monotonicity with bounded horizon `maxDelta`. -/
def ClockStepValid (slot0 slot1 ts0 ts1 maxDelta : Nat) : Prop :=
  slot0 ≤ slot1 ∧ slot1 - slot0 ≤ maxDelta ∧ ts0 ≤ ts1 ∧ slot1 < U64_MOD ∧ ts1 < U64_MOD

theorem clock_trace_bounded {s0 s1 s2 t0 t1 t2 d1 d2 : Nat}
    (h1 : ClockStepValid s0 s1 t0 t1 d1) (h2 : ClockStepValid s1 s2 t1 t2 d2) :
    ClockStepValid s0 s2 t0 t2 (d1 + d2) := by
  rcases h1 with ⟨hs01, hd1, ht01, _, _⟩
  rcases h2 with ⟨hs12, hd2, ht12, hs2lt, ht2lt⟩
  exact ⟨Nat.le_trans hs01 hs12, by omega, Nat.le_trans ht01 ht12, hs2lt, ht2lt⟩

/-! ### 3. Concrete `decide +kernel` Witnesses (Items 3 & 4) -/

def TAG_DEX_VAULT : UInt32 := 0x746C7664
def TAG_MARKET    : UInt32 := 0x746B726D
def TAG_INSURANCE : UInt32 := 0x72757369
def TAG_ORACLE    : UInt32 := 0x6361726F

private def crProg : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def crDex : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def crVault : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩

/-- Kernel witness (`decide +kernel`) covering:
    1. Syntactically distinct PDA tags + `traceSha256CollisionB ... = false` over 4-tag trace,
    2. Constructive trace separation over real `createProgramAddress` digests (`vault` vs `market`),
    3. `bookMarginFitsB` (`100_000 * 1_000_000 < 2^64`) + saturation (`satAddU64`, `satSubU64`). -/
theorem witness_crypto_reduction_and_bounds_decide :
    let ds4 : List PdaDerivation :=
      [ ⟨(⟨TAG_DEX_VAULT, crDex, 255⟩ : TaggedPda3).toSeeds, crProg⟩,
        ⟨(⟨TAG_MARKET, crDex, 255⟩ : TaggedPda3).toSeeds, crProg⟩,
        ⟨(⟨TAG_INSURANCE, crDex, 255⟩ : TaggedPda3).toSeeds, crProg⟩,
        ⟨(⟨TAG_ORACLE, crDex, 255⟩ : TaggedPda3).toSeeds, crProg⟩ ]
    (TAG_DEX_VAULT != TAG_MARKET &&
     TAG_MARKET != TAG_INSURANCE &&
     TAG_INSURANCE != TAG_ORACLE &&
     !traceSha256CollisionB ds4 &&
     (createProgramAddress (pda3SeedsBytes TAG_DEX_VAULT crDex 255) crProg == crVault) &&
     (createProgramAddress (pda3SeedsBytes TAG_MARKET crDex 255) crProg != crVault) &&
     bookMarginFitsB 100000 1000000 &&
     !bookMarginFitsB (UInt64.ofNat (2 ^ 32)) (UInt64.ofNat (2 ^ 32)) &&
     (satAddU64 (UInt64.ofNat (U64_MAX - 10)) 25 == UInt64.ofNat U64_MAX) &&
     (satSubU64 5 20 == 0)) = true := by
  decide +kernel

/-- Concrete non-vacuous finite-trace witness: proves `¬ TraceSha256Collision` by
    `decide +kernel` and derives `DomainScopedPdaUnique` via `trace_domainScoped_reduction`. -/
theorem witness_tagged_trace_pda_safe :
    let vaultT : TaggedPda3 := ⟨TAG_DEX_VAULT, crDex, 255⟩
    let marketT : TaggedPda3 := ⟨TAG_MARKET, crDex, 255⟩
    let trace := [vaultT.toSeeds, marketT.toSeeds]
    ¬ TraceSha256Collision (traceDerivations crProg vaultT.toSeeds trace) ∧
    DomainScopedPdaUnique (traceDomain trace) crProg vaultT.toSeeds crVault ∧
    BookMarginFits 100000 1000000 := by
  intro vaultT marketT trace
  have hNoCol : ¬ TraceSha256Collision (traceDerivations crProg vaultT.toSeeds trace) :=
    no_traceSha256Collision_of_bool_false (by decide +kernel)
  have hDerTarget : pdaDerive vaultT.toSeeds (pubkeyToBytes crProg) = pubkeyToBytes crVault := by
    rw [pdaDerive_eq_createProgramAddressBytes]
    decide +kernel
  have hUniq : DomainScopedPdaUnique (traceDomain trace) crProg vaultT.toSeeds crVault := by
    rcases trace_domainScoped_reduction trace crProg vaultT.toSeeds crVault hDerTarget with hOk | hCol
    · exact hOk
    · exact False.elim (hNoCol hCol)
  refine ⟨hNoCol, hUniq, ?_⟩
  unfold BookMarginFits U64_MOD
  decide +kernel

end LeanSVM.Verify.CryptoReduction

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CryptoReduction.")
