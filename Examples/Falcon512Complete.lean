import Examples.Falcon512EndToEnd

/-!
# Falcon-512: the on-chain verifier decides exactly the spec

`Examples/Falcon512EndToEnd.lean` proves soundness: when the entrypoint accepts, the spec
accepts. This file proves the converse and combines the two.

- `NF_arithPhase`: the arithmetic tail (twiddle tables, both NTTs, the pointwise product, the
  inverse butterflies and the norm loop) never fails.
- `verify_inv`: what `Falcon512.verify = true` says about the bytes: the key and signature
  headers, the key decodes with every field below `q`, `s₂` decodes, HashToPoint succeeds and
  the norm bound holds.
- `verifyCore_complete`: the core accepts whenever the spec does.
- `entrypoint_iff`: once the account and instruction checks pass, `entrypoint` succeeds if and
  only if `Falcon512.verify` accepts the key, message and signature bytes.

One hypothesis is not about memory layout: HashToPoint must finish within the machine's 64
SHAKE256 blocks (the spec allows 1024). Each block is 136 bytes, so 64 blocks give 4352
two-byte candidates; 512 must fall below `5·q = 61445` out of 65536, which happens with
overwhelming probability, but the bound is a hypothesis here, not a theorem.
-/
open LeanSVM LeanSVM.Verify Examples.Falcon512Verify Examples.Falcon512Refine Examples.Falcon512KeccakRefine
  Examples.Falcon512ShakeRefine Examples.Falcon512SqueezeRefine Examples.Falcon512EntryRefine
  Examples.Falcon512EndToEnd

set_option maxRecDepth 8000

namespace Examples.Falcon512Complete

/-- A computation that never fails. -/
def NF {α : Type} (m : SolanaM α) : Prop := ∀ s, ∃ a s', m s = .ok a s'

theorem bind_step {α β : Type} {m : SolanaM α} {s s1 : SvmState} {a : α} (f : α → SolanaM β)
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem NF_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (hm : NF m) (hf : ∀ a, NF (f a)) :
    NF (m >>= f) := by
  intro s
  obtain ⟨a, s1, h1⟩ := hm s
  rw [bind_step f h1]; exact hf a s1

theorem NF_pure {α : Type} (a : α) : NF (pure a : SolanaM α) := fun s => ⟨a, s, rfl⟩
theorem NF_load64 (p : Ptr) : NF (rawLoadU64 p) := fun s => ⟨_, s, rfl⟩
theorem NF_store64 (p v : UInt64) : NF (rawStoreU64 p v) := fun s => ⟨(), _, rfl⟩

macro "nf_tac" : tactic => `(tactic| repeat (any_goals first
  | exact NF_pure _ | exact NF_load64 _ | exact NF_store64 _ _
  | refine NF_bind _ _ ?_ (fun _ => ?_) | (dsimp only) | split))

theorem lt_meas {i b : UInt64} (h : i < b) (k : Nat) (hk : b.toNat - i.toNat ≤ k + 1) :
    b.toNat - (i + 1).toNat ≤ k := by
  have := stepUp h; omega

theorem lt_meas0 {i b : UInt64} (h : i < b) (hk : b.toNat - i.toNat ≤ 0) : False := by
  have := stepUp h; omega

theorem NF_powTable (scr : UInt64) : ∀ k i cur, N.toNat - i.toNat ≤ k → NF (powTable scr i cur) := by
  intro k; induction k with
  | zero => intro i cur hk; rw [powTable]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih => intro i cur hk; rw [powTable]; split
                 · nf_tac; exact ih _ _ (lt_meas ‹_› k hk)
                 · exact NF_pure _

theorem NF_tables (scr : UInt64) : ∀ k i, N.toNat - i.toNat ≤ k → NF (tables scr i) := by
  intro k; induction k with
  | zero => intro i hk; rw [tables]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [tables]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk)
    · exact NF_pure _

theorem NF_ctInner (scr base z start len : UInt64) :
    ∀ k i, len.toNat - i.toNat ≤ k → NF (ctInner scr base z start len i) := by
  intro k; induction k with
  | zero => intro i hk; rw [ctInner]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [ctInner]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk)
    · exact NF_pure _

theorem NF_gsInner (scr base z start len : UInt64) :
    ∀ k i, len.toNat - i.toNat ≤ k → NF (gsInner scr base z start len i) := by
  intro k; induction k with
  | zero => intro i hk; rw [gsInner]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [gsInner]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk)
    · exact NF_pure _

theorem NF_ctBlocks (scr base len nb : UInt64) :
    ∀ k i, nb.toNat - i.toNat ≤ k → NF (ctBlocks scr base len nb i) := by
  intro k; induction k with
  | zero => intro i hk; rw [ctBlocks]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [ctBlocks]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk) | exact NF_ctInner _ _ _ _ _ _ _ (Nat.le_refl _)
    · exact NF_pure _

theorem NF_gsBlocks (scr base len nb : UInt64) :
    ∀ k i, nb.toNat - i.toNat ≤ k → NF (gsBlocks scr base len nb i) := by
  intro k; induction k with
  | zero => intro i hk; rw [gsBlocks]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [gsBlocks]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk) | exact NF_gsInner _ _ _ _ _ _ _ (Nat.le_refl _)
    · exact NF_pure _

theorem NF_nttLevels (scr base : UInt64) :
    ∀ k i, (9 : UInt64).toNat - i.toNat ≤ k → NF (nttLevels scr base i) := by
  intro k; induction k with
  | zero => intro i hk; rw [nttLevels]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [nttLevels]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk) | exact NF_ctBlocks _ _ _ _ _ _ (Nat.le_refl _)
    · exact NF_pure _

theorem NF_inttLevels (scr base : UInt64) :
    ∀ k i, (9 : UInt64).toNat - i.toNat ≤ k → NF (inttLevels scr base i) := by
  intro k; induction k with
  | zero => intro i hk; rw [inttLevels]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [inttLevels]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk) | exact NF_gsBlocks _ _ _ _ _ _ (Nat.le_refl _)
    · exact NF_pure _

theorem NF_pointwise (scr : UInt64) : ∀ k i, N.toNat - i.toNat ≤ k → NF (pointwise scr i) := by
  intro k; induction k with
  | zero => intro i hk; rw [pointwise]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [pointwise]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk)
    · exact NF_pure _

theorem NF_normS1 (scr : UInt64) : ∀ k i, N.toNat - i.toNat ≤ k → NF (normS1 scr i) := by
  intro k; induction k with
  | zero => intro i hk; rw [normS1]; split
            · exact (lt_meas0 ‹_› hk).elim
            · exact NF_pure _
  | succ k ih =>
    intro i hk; rw [normS1]; split
    · nf_tac
      all_goals first | exact ih _ (lt_meas ‹_› k hk)
    · exact NF_pure _

theorem NF_arithPhase (scr : UInt64) : NF (arithPhase scr) := by
  unfold arithPhase
  nf_tac
  all_goals first
    | exact NF_powTable _ _ _ _ (Nat.le_refl _) | exact NF_tables _ _ _ (Nat.le_refl _)
    | exact NF_nttLevels _ _ _ _ (Nat.le_refl _) | exact NF_inttLevels _ _ _ _ (Nat.le_refl _)
    | exact NF_pointwise _ _ _ (Nat.le_refl _) | exact NF_normS1 _ _ _ (Nat.le_refl _)

open LeanSVM.Falcon512 in
theorem verify_inv (hdr sh : UInt8) (body rest msg : List UInt8)
    (h : verify (hdr :: body) msg (sh :: rest) = true) :
    hdr = 0x09 ∧ body.length = 896 ∧ (pkFields body).all (· < q) = true ∧ sh = 0x39 ∧ 40 ≤ rest.length ∧
    ∃ arr carr, decodeS2 (rest.drop 40) (rest.length + 1 == 666) = some arr ∧
      hashToPointLoop (LeanSVM.Shake256.absorb (rest.take 40 ++ msg)) [] 1024 = some carr ∧
      sqNorm ((List.range 512).map fun i => center (modq (((carr[i]! : Nat) : Int) -
        (((mulNtt (arr.map modq) (pkFields body).toArray)[i]! : Nat) : Int)))) + sqNorm arr.toList ≤ sigBound := by
  unfold verify verifyWith at h
  split at h
  · rename_i hh nonce s2 hpk hsg
    simp only [LeanSVM.Falcon512.decodePk, pkHeader] at hpk
    simp only [LeanSVM.Falcon512.decodeSig, sigHeader, nonceLen, paddedSigLen, List.length_cons] at hsg
    have hh9 : hdr = 9 := Classical.byContradiction fun hne => by simp [hne] at hpk
    have hbl : body.length = 896 := Classical.byContradiction fun hne => by simp [hne] at hpk
    have hall : ((pkFields body).all fun x => decide (x < q)) = true :=
      Classical.byContradiction fun hne => by simp [hh9, hbl, hne] at hpk
    have hpk' : (pkFields body).toArray = hh := by simp [hh9, hbl, hall] at hpk; exact hpk
    have hs57 : sh = 57 := Classical.byContradiction fun hne => by simp [hne] at hsg
    have hrl : 40 ≤ rest.length := Classical.byContradiction fun hne => by
      simp [hs57, Nat.lt_of_not_le hne] at hsg
    have hrl' : ¬ rest.length < 40 := by omega
    simp only [hs57, hrl', bne_self_eq_false, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsg
    cases hdec : Falcon512.decodeS2 (List.drop 40 rest) (rest.length + 1 == 666) with
    | none => rw [hdec] at hsg; cases hsg
    | some arr =>
      rw [hdec] at hsg
      simp only [Option.some.injEq, Prod.mk.injEq] at hsg
      obtain ⟨hn, hs⟩ := hsg
      rw [← hpk', ← hn, ← hs] at h
      unfold hashToPoint at h
      cases hc : hashToPointLoop (LeanSVM.Shake256.absorb (List.take 40 rest ++ msg)) [] 1024 with
      | none => rw [hc] at h; cases h
      | some carr =>
        rw [hc] at h
        exact ⟨hh9, hbl, hall, hs57, hrl, arr, carr, rfl, rfl, of_decide_eq_true h⟩
  · cases h
theorem require_ok (c : Bool) (e : UInt64) (s : SvmState) (h : c = true) :
    SolanaM.require c e s = .ok () s := by
  subst h; rfl

set_option maxHeartbeats 4000000 in
/-- **`verifyCore` accepts what the spec accepts**, provided HashToPoint finishes within the
    machine's 64 SHAKE256 blocks (the spec allows 1024). -/
theorem verifyCore_complete (scr pk sig sigLen msgLen : UInt64) (s : SvmState)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hpk : pk.toNat + 897 < 2 ^ 64) (hpkd : pk.toNat + 897 ≤ scr.toNat ∨ scr.toNat + 27904 ≤ pk.toNat)
    (hsl : 41 ≤ sigLen.toNat) (hsl2 : sigLen.toNat < 65536) (hml : msgLen.toNat + 40 ≤ 2048)
    (hsig : sig.toNat + sigLen.toNat + msgLen.toNat < 2 ^ 64)
    (hsd : sig.toNat + sigLen.toNat + msgLen.toNat ≤ scr.toNat ∨ scr.toNat + 27904 ≤ sig.toNat)
    (hv : Falcon512.verify (bytesAt s pk 897) (bytesAt s (sig + sigLen) msgLen.toNat)
      (bytesAt s sig sigLen.toNat) = true)
    (h64 : ∃ c64, Falcon512.hashToPointLoop (LeanSVM.Shake256.absorb
      (bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat)) [] 64 = some c64) :
    ∃ s', verifyCore scr pk sig sigLen msgLen s = .ok () s' := by
  have hFH : Fits scr H_OFF := by unfold Fits; show scr.toNat + 0 + 4096 ≤ _; omega
  have hFC : Fits scr C_OFF := by unfold Fits; show scr.toNat + 8192 + 4096 ≤ _; omega
  -- address facts
  have ePk1 : (pk + 1).toNat = pk.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show pk.toNat + 1 < _; omega)
  have eS41 : (sig + 41).toNat = sig.toNat + 41 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show sig.toNat + 41 < _; omega)
  have eH : (scr + H_OFF).toNat = scr.toNat := by
    rw [UInt64.toNat_add]; show (scr.toNat + 0) % _ = _; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  -- 0. what the spec's acceptance says
  obtain ⟨L, hL⟩ : ∃ L, sigLen.toNat = L + 1 := ⟨sigLen.toNat - 1, by omega⟩
  have hpkb : bytesAt s pk 897 = s.mem pk :: bytesAt s (pk + 1) 896 := by
    rw [show (897 : Nat) = 896 + 1 from rfl, bytesAt_cons]
  have hsigb : bytesAt s sig sigLen.toNat = s.mem sig :: bytesAt s (sig + 1) L := by
    rw [hL, bytesAt_cons]
  rw [hpkb, hsigb] at hv
  generalize hbody : bytesAt s (pk + 1) 896 = body at hv
  have hbl : body.length = 896 := by rw [← hbody, bytesAt_length]
  obtain ⟨hh9, _, hall, hs57, _, arr, carr, hdec0, hc0, hnorm⟩ := verify_inv _ _ _ _ _ hv
  have hrl : (bytesAt s (sig + 1) L).length = L := bytesAt_length _ _ _
  have hdec : Falcon512.decodeS2 (bytesAt s (sig + 41) (sigLen.toNat - 41)) (sigLen == 666) = some arr := by
    rw [hrl, bytesAt_drop _ _ _ _ (by omega)] at hdec0
    have e1 : sig + 1 + UInt64.ofNat 40 = sig + 41 := by rw [UInt64.add_assoc]; rfl
    have e2 : L - 40 = sigLen.toNat - 41 := by omega
    have e3 : (L + 1 == 666) = (sigLen == 666) := by
      rw [← hL]; cases hh : sigLen == 666
      · simp at hh ⊢; intro h'; exact hh (UInt64.toNat_inj.mp (by rw [h']; rfl))
      · simp at hh ⊢; rw [hh]; rfl
    rw [e1, e2, e3] at hdec0; exact hdec0
  rw [bytesAt_take _ _ _ _ (by omega)] at hc0
  generalize hsb : bytesAt s (sig + 41) (sigLen.toNat - 41) = sbody at hdec
  unfold verifyCore
  -- 1. RESULT := 0
  have e1 : storeU64 scr (META_OFF + RESULT) 0 s = .ok () (s.writeU64 (scr + (META_OFF + RESULT)) 0) := rfl
  rw [bind_step _ e1]
  have hR8 : (scr + (META_OFF + RESULT)).toNat + 8 ≤ 2 ^ 64 := by
    have h0 : (META_OFF + RESULT).toNat = 21544 := rfl
    rw [UInt64.toNat_add, h0, Nat.mod_eq_of_lt (by omega)]; omega
  have c1 : Sc s (s.writeU64 (scr + (META_OFF + RESULT)) 0) scr :=
    Sc_of_Out _ _ scr _ 8 hm (by decide) (by decide) (wr8_Out s scr _ 0 hR8)
  generalize s.writeU64 (scr + (META_OFF + RESULT)) 0 = s1 at c1 ⊢
  -- 2. public-key header
  have e2 : loadU8 pk 0 s1 = .ok (s1.mem (pk + 0)) s1 := rfl
  rw [bind_step _ e2]
  rw [bind_step _ (require_ok _ E_PK s1 (by rw [c1 _ (by simp; omega)]; simp [hh9]))]
  -- 3. public key
  have hmem : Examples.Falcon512DecodeRefine.BodyMem s1 (pk + 1) body := by
    intro j hj
    rw [← hbody, bytesAt_get _ _ _ _ hj]
    show s1.mem _ = _
    apply c1; rw [addN _ _ (by omega), ePk1]; omega
  have hD := Examples.Falcon512DecodeRefine.decodePk_refines scr (pk + 1) body hFH hbl
    (by rw [ePk1]; omega) (by rw [eH, ePk1]; omega) s1 hmem
  obtain ⟨s4, e4⟩ := hD.2 hall
  rw [bind_step _ e4]
  obtain ⟨_, hHv⟩ := hD.1 _ s4 e4
  have o4 := decodePk_frame scr (pk + 1) hFH _ 0 rfl (by simp) s1 _ s4 e4
  have c4 : Sc s s4 scr := Sc_trans _ _ _ _ c1 (Sc_of_Out _ _ scr H_OFF 4096 hm (by decide) (by decide) o4)
  -- 4. signature header
  have e5 : loadU8 sig 0 s4 = .ok (s4.mem (sig + 0)) s4 := rfl
  rw [bind_step _ e5]
  rw [bind_step _ (require_ok _ E_SIG s4 (by rw [c4 _ (by simp; omega)]; simp [hs57]))]
  -- 5. signature body
  have hsbl : sbody.length = sigLen.toNat - 41 := by rw [← hsb, bytesAt_length]
  have hsmem : Examples.Falcon512SigRefine.SigMem s4 (sig + 41) sbody := by
    intro j hj
    rw [hsbl] at hj
    rw [← hsb, bytesAt_get _ _ _ _ hj]
    show s4.mem _ = _
    apply c4; rw [addN _ _ (by omega), eS41]; omega
  have htb : ((sigLen - 41) * 8).toNat = 8 * sbody.length := by
    rw [hsbl, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hsl)]
    show ((sigLen.toNat - 41) * 8) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hSg := Examples.Falcon512SigRefine.sigPhase_refines scr (sig + 41)
    ((sigLen - 41) * 8) sbody (sigLen == 666) htb (by omega) hm (by rw [eS41]; omega)
    (by rw [eS41]; omega) s4 hsmem
  obtain ⟨s7, e7⟩ := hSg.2 ⟨arr, hdec⟩
  rw [bind_step _ e7]
  obtain ⟨arr', hdec', hS7, hNS7, hfr7⟩ := hSg.1 _ s7 e7
  have harr : arr' = arr := Option.some.inj (hdec'.symm.trans hdec)
  rw [harr] at hS7 hNS7
  have h4096 : (4096 : UInt64).toNat = 4096 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have eS2 : (scr + S2_OFF).toNat = scr.toNat + 4096 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 4096 < _; omega)
  have eMP : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21504 < _; omega)
  have c7 : Sc s s7 scr := by
    refine Sc_trans _ _ _ _ c4 (fun y hy => hfr7 y ?_ ?_)
    · unfold inSpan; rw [eS2, h4096]; omega
    · unfold inSpan; rw [eMP, h24]; omega
  -- more address facts
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 8192 < _; omega)
  have eST : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 20480 < _; omega)
  have eCNT : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21528 < _; omega)
  have eBUF : (scr + BUF_OFF).toNat = scr.toNat + 21760 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21760 < _; omega)
  have eZ : (scr + Z_OFF).toNat = scr.toNat + 12288 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 12288 < _; omega)
  have eP : (scr + P_OFF).toNat = scr.toNat + 23808 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 23808 < _; omega)
  have eACC : (scr + (META_OFF + M_ACC)).toNat = scr.toNat + 21536 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21536 < _; omega)
  have eNS : (scr + (META_OFF + M_NS2)).toNat = scr.toNat + 21520 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21520 < _; omega)
  have eSig1 : (sig + 1).toNat = sig.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show sig.toNat + 1 < _; omega)
  have eSL : (sig + sigLen).toNat = sig.toNat + sigLen.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  -- frames as plain-address facts
  have hHFk : ∀ (a b : SvmState), HFrame a b scr → ∀ x : UInt64,
      (x.toNat < scr.toNat + 8192 ∨ (scr.toNat + 12288 ≤ x.toNat ∧ x.toNat < scr.toNat + 20480) ∨
        (scr.toNat + 21504 ≤ x.toNat ∧ x.toNat < scr.toNat + 21528)) → b.mem x = a.mem x := by
    intro a b hf x hx
    refine hf x ?_ ?_ ?_ ?_
    · intro hc; unfold inSpanNat at hc; rw [eC] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eST] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eCNT] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eBUF] at hc; omega
  have hTFk : ∀ (a b : SvmState), TFrame a b scr → ∀ x : UInt64,
      (scr.toNat + 21504 ≤ x.toNat ∧ x.toNat < scr.toNat + 21536) → b.mem x = a.mem x := by
    intro a b hf x hx
    refine hf x ?_ ?_ ?_ ?_
    · intro hc; unfold inSpanNat at hc; rw [eH] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eZ] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eP] at hc; omega
    · intro hc; unfold inSpanNat at hc; rw [eACC] at hc; omega
  have hSPk : ∀ x : UInt64, (x.toNat < scr.toNat + 4096) → s7.mem x = s4.mem x := by
    intro x hx; refine hfr7 x ?_ ?_
    · intro hc; unfold inSpan at hc; rw [eS2, h4096] at hc; omega
    · intro hc; unfold inSpan at hc; rw [eMP, h24] at hc; omega
  -- 6. HashToPoint
  have hpre : bytesAt s7 (sig + 1) 40 ++ bytesAt s7 (sig + sigLen) msgLen.toNat
      = bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat := by
    have a1 := Sc_bytes _ _ scr (sig + 1) 40 c7 (by rw [eSig1]; omega) (by rw [eSig1]; omega)
    have a2 := Sc_bytes _ _ scr (sig + sigLen) msgLen.toNat c7 (by rw [eSL]; omega) (by rw [eSL]; omega)
    rw [a1, a2]
  obtain ⟨hp1, _⟩ := hashPhase_spec scr sig sigLen msgLen s7 hm hml hsl hsig hsd
  rw [hpre] at hp1
  obtain ⟨c64, hloop⟩ := h64
  obtain ⟨h1024, s8, e8, hC, hHF⟩ := hp1 c64 hloop
  rw [bind_step _ e8]
  have hcc : c64 = carr := Option.some.inj (h1024.symm.trans hc0)
  rw [hcc] at hC
  obtain ⟨_, hclt⟩ := hashToPointLoop_lt 1024 _ [] carr (by simp) hc0
  -- 7. arithmetic
  obtain ⟨⟨⟩, s9, e9⟩ := NF_arithPhase scr s8
  rw [bind_step _ e9]
  have hHv8 : ∀ n, n < 512 → A s8 scr H_OFF n = (Falcon512.pkFields body)[n]! := by
    intro n hn
    rw [A_keep s7 s8 scr H_OFF hFH n hn (fun x h1 h2 => hHFk _ _ hHF x (by
          left; have : H_OFF.toNat = 0 := rfl; omega)),
        A_keep s4 s7 scr H_OFF hFH n hn (fun x h1 h2 => hSPk x (by
          have : H_OFF.toNat = 0 := rfl; omega))]
    exact hHv n hn
  have hFS : Fits scr S2_OFF := by unfold Fits; show scr.toNat + 4096 + 4096 ≤ _; omega
  have hSv8 : ∀ n, n < 512 → A s8 scr S2_OFF n = Falcon512.modq arr[n]! := by
    intro n hn
    rw [A_keep s7 s8 scr S2_OFF hFS n hn (fun x h1 h2 => hHFk _ _ hHF x (by
          left; have : S2_OFF.toNat = 4096 := rfl; omega))]
    exact hS7 n hn
  have hpkl : (Falcon512.pkFields body).length = 512 := by simp [Falcon512.pkFields, LeanSVM.Falcon512.n]
  have harrs : arr.size = 512 := decodeS2_size _ _ _ hdec
  obtain ⟨hacc, hT⟩ := arithPhase_spec scr hm s8 s9 (Falcon512.pkFields body).toArray (arr.map Falcon512.modq)
    ⟨by simp [hpkl], fun n hn => by rw [hHv8 n hn]; simp⟩
    (fun n hn => by
      rw [hHv8 n hn]
      have hn' : n < (Falcon512.pkFields body).length := by omega
      have := List.all_eq_true.mp hall _ (List.getElem_mem hn')
      rw [getElem!_pos (Falcon512.pkFields body) n hn']
      simpa [LeanSVM.Falcon512.q] using of_decide_eq_true this)
    ⟨by simp [harrs], fun n hn => by
      rw [hSv8 n hn]
      have hn' : n < arr.size := by omega
      rw [getElem!_pos (arr.map Falcon512.modq) n (by simp; omega), getElem!_pos arr n hn']
      simp⟩
    (fun n hn => by rw [hSv8 n hn]; exact modq_lt' _)
    (fun n hn => by rw [hC n hn]; exact hclt n hn)
    e9
  -- 8. norm check
  have e10 : loadU64 scr (META_OFF + M_ACC) s9 = .ok (s9.readU64 (scr + (META_OFF + M_ACC))) s9 := rfl
  rw [bind_step _ e10]
  have e11 : loadU64 scr (META_OFF + M_NS2) s9 = .ok (s9.readU64 (scr + (META_OFF + M_NS2))) s9 := rfl
  rw [bind_step _ e11]
  have hn2v : (s9.readU64 (scr + (META_OFF + M_NS2))).toNat = Examples.Falcon512SigRefine.sumsq arr.toList := by
    rw [← hNS7]
    have r1 : s9.readU64 (scr + (META_OFF + M_NS2)) = s8.readU64 (scr + (META_OFF + M_NS2)) :=
      readU64_eq_of_memEqRange (by rw [eNS]; omega) (fun x hx => by
        unfold inSpan at hx; rw [eNS] at hx; have : (8 : UInt64).toNat = 8 := rfl
        exact hTFk _ _ hT x (by omega))
    have r2 : s8.readU64 (scr + (META_OFF + M_NS2)) = s7.readU64 (scr + (META_OFF + M_NS2)) :=
      readU64_eq_of_memEqRange (by rw [eNS]; omega) (fun x hx => by
        unfold inSpan at hx; rw [eNS] at hx; have : (8 : UInt64).toNat = 8 := rfl
        exact hHFk _ _ hHF x (by omega))
    rw [r1, r2]
  have hcong : ((List.range 512).map fun i => Falcon512.center (Falcon512.modq (((carr[i]! : Nat) : Int) -
      (((Falcon512.mulNtt (arr.map Falcon512.modq) (Falcon512.pkFields body).toArray)[i]! : Nat) : Int))))
      = ((List.range 512).map fun i => Falcon512.center (Falcon512.modq ((A s8 scr C_OFF i : Int) -
      ((Falcon512.mulNtt (arr.map Falcon512.modq) (Falcon512.pkFields body).toArray)[i]! : Int)))) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; rw [hC i hi]
  rw [hcong, ← hacc, sqNorm_sumsq arr.toList, ← hn2v] at hnorm
  have hsg : LeanSVM.Falcon512.sigBound = 34034726 := rfl
  rw [hsg] at hnorm
  have ha : accAddr scr = scr + (META_OFF + M_ACC) := rfl
  rw [ha] at hnorm
  have hle : (s9.readU64 (scr + (META_OFF + M_ACC)) + s9.readU64 (scr + (META_OFF + M_NS2)) ≤ BOUND) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact hnorm
  rw [bind_step _ (require_ok _ E_NORM s9 (decide_eq_true hle))]
  exact ⟨_, rfl⟩

/-- **The on-chain Falcon-512 verifier decides exactly the spec.** Once the account and
    instruction checks pass (`checks` returns the parsed pointers and lengths), under the
    loader's memory-layout facts and the 64-block HashToPoint bound, `entrypoint` succeeds if
    and only if `Falcon512.verify` accepts the key, message and signature bytes. -/
theorem entrypoint_iff (input : Ptr) (s : SvmState) (scr pk sig sigLen msgLen : UInt64)
    (hck : checks input s = .ok (scr, pk, sig, sigLen, msgLen) s)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hpk : pk.toNat + 897 < 2 ^ 64) (hpkd : pk.toNat + 897 ≤ scr.toNat ∨ scr.toNat + 27904 ≤ pk.toNat)
    (hsig : sig.toNat + sigLen.toNat + msgLen.toNat < 2 ^ 64)
    (hsd : sig.toNat + sigLen.toNat + msgLen.toNat ≤ scr.toNat ∨ scr.toNat + 27904 ≤ sig.toNat)
    (h64 : ∃ c64, Falcon512.hashToPointLoop (LeanSVM.Shake256.absorb
      (bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat)) [] 64 = some c64) :
    (∃ s', entrypoint input s = .ok () s') ↔
      Falcon512.verify (bytesAt s pk 897) (bytesAt s (sig + sigLen) msgLen.toNat)
        (bytesAt s sig sigLen.toNat) = true := by
  obtain ⟨hsl, hsl2, hml⟩ := checks_bounds input s s scr pk sig sigLen msgLen hck
  have hml' : msgLen.toNat + 40 ≤ 2048 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by show msgLen.toNat + 40 < _; omega)] at hml
    exact hml
  rw [entrypoint_split]
  constructor
  · rintro ⟨s', h⟩
    rw [bind_step _ hck] at h
    exact verifyCore_sound scr pk sig sigLen msgLen s s' hm hpk hpkd hsl hsl2 hml' hsig hsd h
  · intro hv
    rw [bind_step _ hck]
    exact verifyCore_complete scr pk sig sigLen msgLen s hm hpk hpkd hsl hsl2 hml' hsig hsd hv h64

end Examples.Falcon512Complete

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512Complete.")
